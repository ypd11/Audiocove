package main

import (
	"bufio"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
	"unicode/utf8"
)

func TestSanitizeSubdomain(t *testing.T) {
	ok := map[string]string{
		"marcus":  "marcus",
		"  Ana  ": "ana",
		"a-b-9":   "a-b-9",
		"x":       "x",
	}
	for in, want := range ok {
		got, valid := sanitizeSubdomain(in)
		if !valid || got != want {
			t.Errorf("sanitizeSubdomain(%q) = %q,%v want %q,true", in, got, valid, want)
		}
	}
	bad := []string{
		"", " ", "-lead", "trail-", "under_score", "dot.dot", "UPPER!",
		strings.Repeat("a", 64), "a/b", "a b", `a"b`, "emoji🎵",
	}
	for _, in := range bad {
		if got, valid := sanitizeSubdomain(in); valid {
			t.Errorf("sanitizeSubdomain(%q) = %q,true want invalid", in, got)
		}
	}
}

func TestRenderFrpcConfigEscapesToken(t *testing.T) {
	// A token containing a quote must not be able to break out of the TOML
	// string and inject a second proxy.
	got := renderFrpcConfig("10.0.0.1", `tok"en`, "ana", 8085)
	if strings.Contains(got, `tok"en`) {
		t.Error("token was not escaped")
	}
	if !strings.Contains(got, "localPort = 8085") {
		t.Error("missing localPort")
	}
	if n := strings.Count(got, "[[proxies]]"); n != 1 {
		t.Errorf("expected exactly one proxy block, got %d", n)
	}
}

func TestRequiresPassword(t *testing.T) {
	cases := []struct {
		name       string
		remoteAddr string
		headers    map[string]string
		want       bool
	}{
		{"desktop loopback", "127.0.0.1:5555", nil, false},
		{"lan private", "192.168.1.40:5555", nil, false},
		{"lan 10.x", "10.0.0.5:5555", nil, false},
		{"lan 172.16", "172.16.3.9:5555", nil, false},
		{"tunnel via frp", "127.0.0.1:5555", map[string]string{"X-Forwarded-For": "203.0.113.9"}, true},
		{"tunnel proto only", "127.0.0.1:5555", map[string]string{"X-Forwarded-Proto": "https"}, true},
		{"tunnel real ip", "127.0.0.1:5555", map[string]string{"X-Real-IP": "203.0.113.9"}, true},
		{"direct public ip", "203.0.113.9:5555", nil, true},
		{"unparseable remote", "not-an-ip", nil, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			r := httptest.NewRequest("GET", "/api/songs", nil)
			r.RemoteAddr = tc.remoteAddr
			for k, v := range tc.headers {
				r.Header.Set(k, v)
			}
			if got := requiresPassword(r); got != tc.want {
				t.Errorf("requiresPassword = %v want %v", got, tc.want)
			}
		})
	}
}

func TestSessionLifecycle(t *testing.T) {
	tok, err := newSession()
	if err != nil {
		t.Fatalf("newSession: %v", err)
	}
	if len(tok) < 32 {
		t.Errorf("session token too short: %d", len(tok))
	}
	if !validSession(tok) {
		t.Error("fresh session should be valid")
	}
	if validSession("garbage") {
		t.Error("bogus session should be invalid")
	}
	dropSession(tok)
	if validSession(tok) {
		t.Error("dropped session should be invalid")
	}
}

func TestSessionExpiry(t *testing.T) {
	tok, err := newSession()
	if err != nil {
		t.Fatalf("newSession: %v", err)
	}
	sessionMu.Lock()
	sessions[hashToken(tok)] = time.Now().Add(-time.Minute)
	sessionMu.Unlock()
	if validSession(tok) {
		t.Error("expired session should be invalid")
	}
}

// resetSessions clears the session, host-session and pairing state so each test
// starts from a known place. These are process-wide maps.
func resetSessions() {
	sessionMu.Lock()
	sessions = map[string]time.Time{}
	hostSessions = map[string]int{}
	pairCodeVal = ""
	pairCodeHash = ""
	pairCodeGen = 0
	sessionMu.Unlock()
}

func withHostToken(tok string) {
	cfgMu.Lock()
	cfg.HostToken = tok
	cfgMu.Unlock()
}

// remoteRequest is a request as it arrives through the relay: frpc connects
// from loopback, but nginx's forwarding headers mark it as internet traffic.
func remoteRequest(path string) *http.Request {
	r := httptest.NewRequest(http.MethodGet, "http://box.audiocove.space"+path, nil)
	r.RemoteAddr = "127.0.0.1:51234"
	r.Header.Set("X-Forwarded-For", "203.0.113.9")
	r.Header.Set("X-Real-IP", "203.0.113.9")
	return r
}

// The owner must stay the owner when reaching the server through its own public
// address. Those requests carry nginx's forwarding headers, so isLocal says no,
// and only a host token or a claimed host session can say yes.
func TestIsHostAcceptsTheTokenFromAnywhere(t *testing.T) {
	resetSessions()
	withHostToken("host-secret-token")
	t.Cleanup(func() { withHostToken("") })

	tok, err := newSession()
	if err != nil {
		t.Fatalf("newSession: %v", err)
	}

	// A remote visitor holding only a share-password session is a guest.
	if isHost(remoteRequest("/api/party/start")) {
		t.Fatal("a plain remote session must not count as host")
	}

	// The same visitor with the host token is the owner.
	withToken := remoteRequest("/api/party/start")
	withToken.Header.Set("X-Audiocove-Host", "host-secret-token")
	if !isHost(withToken) {
		t.Fatal("the host token must identify the owner over the public address")
	}

	// A wrong token, and a prefix of the right one, are both still guests.
	for _, bad := range []string{"", "wrong-token", "host-secret"} {
		r := remoteRequest("/api/party/start")
		if bad != "" {
			r.Header.Set("X-Audiocove-Host", bad)
		}
		if isHost(r) {
			t.Fatalf("token %q must not be accepted as host", bad)
		}
	}

	// Redeeming a pairing code promotes the session itself, which is what makes
	// the party event stream work: EventSource sends cookies but no headers.
	setHostSession(tok)
	r := remoteRequest("/api/party/stream")
	r.AddCookie(&http.Cookie{Name: sessionCookie, Value: tok})
	if !isHost(r) {
		t.Fatal("a claimed host session must identify the owner over the public address")
	}

	// Dropping the session must take the host claim with it.
	dropSession(tok)
	r2 := remoteRequest("/api/party/stream")
	r2.AddCookie(&http.Cookie{Name: sessionCookie, Value: tok})
	if isHost(r2) {
		t.Fatal("a dropped session must not keep its host claim")
	}
}

func TestPairCodeStaysValidUntilRotated(t *testing.T) {
	resetSessions()
	code, _ := currentPairCode()
	if code == "" {
		t.Fatal("currentPairCode returned nothing")
	}
	if consumePairCode("not-the-code") {
		t.Fatal("a wrong code must not be accepted")
	}
	if !consumePairCode(code) {
		t.Fatal("the code in force must be accepted")
	}
	// A pairing code is not single-use: the owner types it on several devices
	// from the same screen, so it stays valid until a new one is generated.
	if !consumePairCode(code) {
		t.Fatal("the code in force must still be accepted before rotation")
	}

	fresh, _ := rotatePairCode()
	if fresh == "" || fresh == code {
		t.Fatalf("rotatePairCode must mint a new code, got %q", fresh)
	}
	if consumePairCode(code) {
		t.Fatal("a rotated-out code must not be accepted")
	}
	if !consumePairCode(fresh) {
		t.Fatal("the new code must be accepted")
	}
}

// Guests must never be handed the host token, or they could become the host just
// by reloading the page through the public address.
func TestOnlyLocalRequestsGetTheHostTokenInThePage(t *testing.T) {
	resetSessions()
	withHostToken("page-token")
	t.Cleanup(func() { withHostToken("") })

	local := httptest.NewRequest(http.MethodGet, "http://127.0.0.1:8085/", nil)
	local.RemoteAddr = "127.0.0.1:5000"
	if got := hostTokenForPage(local); got != "page-token" {
		t.Fatalf("a local page load must carry the token, got %q", got)
	}

	if got := hostTokenForPage(remoteRequest("/")); got != "" {
		t.Fatalf("a remote page load must not carry the token, got %q", got)
	}
}

func TestAuthMiddleware(t *testing.T) {
	cfgMu.Lock()
	cfg.SharePassword = "hunter2"
	cfgMu.Unlock()
	t.Cleanup(func() {
		cfgMu.Lock()
		cfg.SharePassword = ""
		cfgMu.Unlock()
	})

	inner := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusOK)
	})
	h := authMiddleware(inner)

	t.Run("lan not challenged", func(t *testing.T) {
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("GET", "/api/songs", nil)
		r.RemoteAddr = "192.168.1.40:5555"
		h.ServeHTTP(rec, r)
		if rec.Code != http.StatusOK {
			t.Errorf("LAN should pass, got %d", rec.Code)
		}
	})

	t.Run("tunnel api challenged", func(t *testing.T) {
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("GET", "/api/songs", nil)
		r.RemoteAddr = "127.0.0.1:5555"
		r.Header.Set("X-Forwarded-For", "203.0.113.9")
		h.ServeHTTP(rec, r)
		if rec.Code != http.StatusUnauthorized {
			t.Errorf("tunnel API should be 401, got %d", rec.Code)
		}
	})

	t.Run("audio challenged", func(t *testing.T) {
		// The music itself must not leak without a password.
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("GET", "/audio/song.mp3", nil)
		r.RemoteAddr = "127.0.0.1:5555"
		r.Header.Set("X-Forwarded-For", "203.0.113.9")
		h.ServeHTTP(rec, r)
		if rec.Code != http.StatusUnauthorized {
			t.Errorf("audio should be 401, got %d", rec.Code)
		}
	})

	t.Run("valid cookie passes", func(t *testing.T) {
		tok, _ := newSession()
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("GET", "/api/songs", nil)
		r.RemoteAddr = "127.0.0.1:5555"
		r.Header.Set("X-Forwarded-For", "203.0.113.9")
		r.AddCookie(&http.Cookie{Name: sessionCookie, Value: tok})
		h.ServeHTTP(rec, r)
		if rec.Code != http.StatusOK {
			t.Errorf("session should pass, got %d", rec.Code)
		}
	})

	t.Run("login endpoint reachable", func(t *testing.T) {
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("POST", "/api/auth/login", nil)
		r.RemoteAddr = "127.0.0.1:5555"
		r.Header.Set("X-Forwarded-For", "203.0.113.9")
		h.ServeHTTP(rec, r)
		if rec.Code == http.StatusUnauthorized {
			t.Error("login endpoint must be reachable by visitors")
		}
	})

	t.Run("help page reachable", func(t *testing.T) {
		// The help page is static documentation, so it is readable even on a
		// shared server before anyone signs in.
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("GET", "/help", nil)
		r.RemoteAddr = "127.0.0.1:5555"
		r.Header.Set("X-Forwarded-For", "203.0.113.9")
		h.ServeHTTP(rec, r)
		if rec.Code == http.StatusUnauthorized {
			t.Error("the help page must not require a password")
		}
	})

	t.Run("no password means open", func(t *testing.T) {
		cfgMu.Lock()
		cfg.SharePassword = ""
		cfgMu.Unlock()
		rec := httptest.NewRecorder()
		r := httptest.NewRequest("GET", "/api/songs", nil)
		r.RemoteAddr = "127.0.0.1:5555"
		r.Header.Set("X-Forwarded-For", "203.0.113.9")
		h.ServeHTTP(rec, r)
		if rec.Code != http.StatusOK {
			t.Errorf("no password set should allow, got %d", rec.Code)
		}
	})
}

func TestAuthRateLimit(t *testing.T) {
	failMu.Lock()
	failures = map[string]*failRecord{}
	failMu.Unlock()

	ip := "198.51.100.7"
	for i := 0; i < lockAfter; i++ {
		if authLockedOut(ip) {
			t.Fatalf("locked out too early at attempt %d", i)
		}
		authRecordFailure(ip)
	}
	if !authLockedOut(ip) {
		t.Error("should be locked out after repeated failures")
	}
	authClearFailures(ip)
	if authLockedOut(ip) {
		t.Error("clearing failures should unlock")
	}
}

func TestTunnelStatusShape(t *testing.T) {
	st := tunnel.Status()
	for _, k := range []string{"running", "online", "subdomain", "url", "error", "nameTaken"} {
		if _, ok := st[k]; !ok {
			t.Errorf("status missing key %q", k)
		}
	}
	if st["running"] != false {
		t.Error("tunnel should not be running in tests")
	}
}

// A "name taken" verdict belongs to one name only. Once the host picks a
// different one the stale failure must not survive, or the old error keeps
// on screen and the new name is never actually tried.
func TestTunnelClearsTakenNameWhenNameChanges(t *testing.T) {
	tc := &tunnelService{sub: "dev", takenName: true, lastError: "dev is already taken", logTail: "[dev] conflict"}

	// same name: the failure still stands, nothing is silently swallowed
	tc.clearFailureIfChanged("dev")
	if !tc.takenName {
		t.Error("re-saving the same name must keep the failure visible")
	}

	tc.clearFailureIfChanged("hola")
	if tc.takenName {
		t.Error("changing the name must clear the old taken verdict")
	}
	if tc.lastError != "" {
		t.Errorf("changing the name must clear the stale error, got %q", tc.lastError)
	}
	if tc.logTail != "" {
		t.Errorf("changing the name must clear the stale log, got %q", tc.logTail)
	}
	if tc.sub != "dev" {
		t.Error("clearFailureIfChanged must not rewrite the recorded name")
	}
}

// A taken subdomain must be terminal. frpc retries a conflicting name every
// ~33s and would silently claim the address once the other user goes offline,
// so watch has to latch the state instead of leaving it in "connecting".
func TestTunnelTreatsTakenNameAsTerminal(t *testing.T) {
	tc := &tunnelService{sub: "james"}
	feed := strings.Join([]string{
		"[I] login to server success, get run id [abc]",
		"[W] [james] start error: router config conflict",
		// A real frpc keeps talking after the conflict; none of it may
		// flip the service back to online.
		"[W] [james] start error: router config conflict",
		"[W] [james] start error: router config conflict",
	}, "\n")
	tc.watch(io.NopCloser(strings.NewReader(feed)))

	st := tc.Status()
	if st["online"] != false {
		t.Error("a taken name must never report online")
	}
	if st["nameTaken"] != true {
		t.Error("nameTaken should be latched after a router config conflict")
	}
	msg, _ := st["error"].(string)
	if !strings.Contains(msg, "already taken") {
		t.Errorf("error should tell the host the name is taken, got %q", msg)
	}
	if !strings.Contains(msg, "different") {
		t.Errorf("error should tell the host to pick another name, got %q", msg)
	}
	// The generic "frpc exited" note must not bury the explanation.
	if strings.Contains(msg, "frpc exited") {
		t.Errorf("generic exit note overwrote the name-taken message: %q", msg)
	}
}

func TestTunnelGoesOnlineOnSuccess(t *testing.T) {
	tc := &tunnelService{sub: "marcus"}
	// Use a pipe so the stream stays open the way a live frpc process keeps
	// it open; a finite reader hits EOF and the deferred cleanup would
	// correctly report offline before we could observe the success.
	pr, pw := io.Pipe()
	done := make(chan struct{})
	go func() { tc.watch(pr); close(done) }()

	_, _ = pw.Write([]byte("[I] login to server success, get run id [abc]\n"))
	_, _ = pw.Write([]byte("[I] [marcus] start proxy success\n"))

	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if tc.Status()["online"] == true {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	st := tc.Status()
	_ = pw.Close()
	<-done

	if st["online"] != true {
		t.Error("start proxy success should mark the tunnel online")
	}
	if st["nameTaken"] != false {
		t.Error("a successful registration must clear nameTaken")
	}
	if st["error"] != "" {
		t.Errorf("a successful registration should clear the error, got %v", st["error"])
	}
}

func TestConcurrentConfigAccess(t *testing.T) {
	// The auth middleware reads SharePassword on every request while
	// /api/config writes it. Run both under -race to catch regressions.
	var wg sync.WaitGroup
	for i := 0; i < 8; i++ {
		wg.Add(2)
		go func() { defer wg.Done(); setSharePassword("x") }()
		go func() { defer wg.Done(); _ = cfgSnapshot() }()
	}
	wg.Wait()
	cfgMu.Lock()
	cfg.SharePassword = ""
	cfgMu.Unlock()
}

// The album year is shown to the host as a release date, so a file that has no
// real date must not be labelled with one. 1970 is the Unix epoch and is what
// several taggers write when they have nothing, which would otherwise put a
// bogus year on every untagged album.
func TestTagYearRejectsPlaceholder(t *testing.T) {
	cases := []struct {
		in   int
		want int
	}{
		{1997, 1997},
		{2026, 2026},
		{1970, 0},
		{1, 0},
		{999, 0},
		{0, 0},
		{10000, 0},
		{-1, 0},
	}
	for _, c := range cases {
		if got := tagYear(c.in); got != c.want {
			t.Errorf("tagYear(%d) = %d, want %d", c.in, got, c.want)
		}
	}
}

// writeLibrary makes a folder with n empty audio files so the scanner has
// something to walk. The files carry no tags, which is fine: the scanner is
// meant to cope with untagged files and that is worth exercising anyway.
func writeLibrary(t *testing.T, dir string, n int) {
	t.Helper()
	for i := 0; i < n; i++ {
		sub := filepath.Join(dir, fmt.Sprintf("Artist %02d", i%5))
		if err := os.MkdirAll(sub, 0755); err != nil {
			t.Fatal(err)
		}
		name := filepath.Join(sub, fmt.Sprintf("track %03d.mp3", i))
		if err := os.WriteFile(name, []byte("not really audio"), 0644); err != nil {
			t.Fatal(err)
		}
	}
}

func TestSongPagesTileTheWholeLibrary(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 25)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	all := lib.getTracks()
	if len(all) != 25 {
		t.Fatalf("scanned %d tracks, want 25", len(all))
	}

	// Walk the library in small pages the way the client does and confirm the
	// pages cover everything exactly once, in order, with no gaps or repeats.
	const page = 7
	var seen []string
	for offset := 0; ; offset += page {
		window, total := lib.getPage(offset, page)
		if total != 25 {
			t.Fatalf("page at %d reported total %d, want 25", offset, total)
		}
		for _, tr := range window {
			seen = append(seen, tr.ID)
		}
		if offset+len(window) >= total {
			break
		}
		if len(window) == 0 {
			t.Fatalf("empty page at offset %d before the end", offset)
		}
	}
	if len(seen) != len(all) {
		t.Fatalf("paging returned %d tracks, want %d", len(seen), len(all))
	}
	for i := range all {
		if seen[i] != all[i].ID {
			t.Fatalf("track %d out of order: got %q want %q", i, seen[i], all[i].ID)
		}
	}
}

func TestSongPageHandlesOffsetsPastTheEnd(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 3)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	// A client that was mid-download when the library shrank must get an empty
	// page, not an error and not a wrapped-around index.
	window, total := lib.getPage(999, 10)
	if len(window) != 0 {
		t.Errorf("offset past the end returned %d tracks", len(window))
	}
	if total != 3 {
		t.Errorf("total = %d, want 3", total)
	}
	if window, _ := lib.getPage(-5, 10); len(window) != 3 {
		t.Errorf("negative offset returned %d tracks, want 3", len(window))
	}
}

// libStats feeds the manual refresh screen, so the counts must match what a
// person sees: unique, case-insensitive, and with blank tags ignored.
func TestLibraryStatsCountsUniquely(t *testing.T) {
	lib := newLibrary(t.TempDir())
	lib.tracks = []Track{
		{Artist: "Queen", Album: "A", Genre: "Rock"},
		{Artist: "queen", Album: "A", Genre: "rock"},
		{Artist: "Queen", Album: "B", Genre: "Pop"},
		{Artist: "", Album: "", Genre: ""},
	}
	songs, artists, albums, genres := lib.libStats()
	if songs != 4 {
		t.Errorf("songs = %d, want 4", songs)
	}
	if artists != 1 {
		t.Errorf("artists = %d, want 1 (Queen/queen collapse)", artists)
	}
	if albums != 2 {
		t.Errorf("albums = %d, want 2", albums)
	}
	if genres != 2 {
		t.Errorf("genres = %d, want 2", genres)
	}
}

func TestLibraryRecordsLastScan(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 2)
	lib := newLibrary(dir)
	if !lib.lastScanTime().IsZero() {
		t.Fatal("last scan should be zero before the first scan")
	}
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	if lib.lastScanTime().IsZero() {
		t.Error("a completed scan should record a last-scan time")
	}
}

// refreshNow is what the manual button calls: unlike the watcher it must rebuild
// even when the directory summary has not moved.
func TestRefreshNowForcesRescan(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 2)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	first := lib.lastScanTime()
	time.Sleep(5 * time.Millisecond)
	if err := lib.refreshNow(); err != nil {
		t.Fatal(err)
	}
	if !lib.lastScanTime().After(first) {
		t.Error("refreshNow should rebuild the index even when nothing changed")
	}
}

func TestAcceptsGzip(t *testing.T) {
	cases := []struct {
		header string
		want   bool
	}{
		{"", false},
		{"gzip", true},
		{"gzip, deflate", true},
		{"deflate, gzip;q=0.8", true},
		{"identity", false},
		// The trap: the header mentions gzip but explicitly refuses it.
		{"gzip;q=0", false},
		{"gzip;q=0.0", false},
		{"GZIP", true},
		{"gzip;q=1.0", true},
	}
	for _, c := range cases {
		r := httptest.NewRequest(http.MethodGet, "/api/songs", nil)
		if c.header != "" {
			r.Header.Set("Accept-Encoding", c.header)
		}
		if got := acceptsGzip(r); got != c.want {
			t.Errorf("acceptsGzip(%q) = %v, want %v", c.header, got, c.want)
		}
	}
}

// A compressed body that is not labelled as compressed is unreadable, so the
// header is the whole point of the optimisation.
func TestGzipJSONLabelsTheResponse(t *testing.T) {
	payload := map[string]any{"tracks": []string{"one", "two", "three"}}

	t.Run("gzip", func(t *testing.T) {
		w := httptest.NewRecorder()
		r := httptest.NewRequest(http.MethodGet, "/api/songs", nil)
		r.Header.Set("Accept-Encoding", "gzip, deflate")
		if err := gzipJSON(w, r, payload); err != nil {
			t.Fatal(err)
		}
		if got := w.Header().Get("Content-Encoding"); got != "gzip" {
			t.Fatalf("Content-Encoding = %q, want gzip", got)
		}
		zr, err := gzip.NewReader(w.Body)
		if err != nil {
			t.Fatalf("body is not valid gzip: %v", err)
		}
		raw, err := io.ReadAll(zr)
		if err != nil {
			t.Fatal(err)
		}
		var got map[string]any
		if err := json.Unmarshal(raw, &got); err != nil {
			t.Fatalf("decompressed body is not JSON: %v", err)
		}
		if len(got["tracks"].([]any)) != 3 {
			t.Errorf("unexpected payload %v", got)
		}
	})

	t.Run("plain", func(t *testing.T) {
		w := httptest.NewRecorder()
		r := httptest.NewRequest(http.MethodGet, "/api/songs", nil)
		if err := gzipJSON(w, r, payload); err != nil {
			t.Fatal(err)
		}
		if got := w.Header().Get("Content-Encoding"); got != "" {
			t.Fatalf("unexpected Content-Encoding %q", got)
		}
		var got map[string]any
		if err := json.Unmarshal(w.Body.Bytes(), &got); err != nil {
			t.Fatalf("body is not JSON: %v", err)
		}
	})
}

func TestLibraryIndexSurvivesRestart(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 12)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	before := lib.getTracks()
	if !lib.isScanned() {
		t.Fatal("library should report itself scanned")
	}

	// A restart rebuilds the library from the cached index, so the previous
	// scan's contents have to come back intact.
	restored := newLibrary(dir)
	if !restored.loadIndex() {
		t.Fatal("cached index was not restored")
	}
	after := restored.getTracks()
	if len(after) != len(before) {
		t.Fatalf("restored %d tracks, want %d", len(after), len(before))
	}
	for i := range before {
		if after[i] != before[i] {
			t.Fatalf("track %d differs after restore: %+v vs %+v", i, after[i], before[i])
		}
	}
	if !restored.isScanned() {
		t.Error("restored library should not need a rescan to be usable")
	}
}

func TestLibraryIndexIsPerDirectory(t *testing.T) {
	a, b := t.TempDir(), t.TempDir()
	writeLibrary(t, a, 3)
	writeLibrary(t, b, 4)

	first := newLibrary(a)
	if err := first.scan(); err != nil {
		t.Fatal(err)
	}
	// Pointing the library at another folder must not resurrect the old
	// folder's cache: it is a different library entirely.
	second := newLibrary(b)
	if second.loadIndex() {
		t.Error("library picked up an index cached for a different folder")
	}
}

// Changing the music folder used to leave the page blank until every tag had
// been read, because the server had nothing to serve in the meantime. The
// progress counter is what tells the page it is working, so it has to climb as
// the scan runs and must not be left claiming to be busy once it has finished.
func TestScanProgressCountsSongsAndIsClearedWhenDone(t *testing.T) {
	const total = 2000
	dir := t.TempDir()
	writeLibrary(t, dir, total)
	lib := newLibrary(dir)

	// The count is published while the walk is still going, so it has to be read
	// from beside the scan. Sampled continuously, the highest value seen is the
	// furthest the scan reported having got.
	var mu sync.Mutex
	highest, sawActive := 0, false
	finished, stopped := make(chan struct{}), make(chan struct{})
	go func() {
		defer close(stopped)
		for {
			p := lib.getProgress()
			if p.Active {
				mu.Lock()
				sawActive = true
				if p.Found > highest {
					highest = p.Found
				}
				mu.Unlock()
			}
			select {
			case <-finished:
				return
			default:
			}
		}
	}()

	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	close(finished)
	<-stopped

	mu.Lock()
	gotHigh, gotActive := highest, sawActive
	mu.Unlock()
	if !gotActive {
		t.Error("the scan never reported itself as in progress")
	}
	if gotHigh == 0 {
		t.Error("no songs were ever counted, so the waiting page would show no progress")
	}
	if gotHigh > total {
		t.Errorf("progress reached %d, more than the %d files written", gotHigh, total)
	}
	if p := lib.getProgress(); p.Active || p.Found != 0 {
		t.Errorf("progress left as %+v after the scan finished, want cleared", p)
	}
	if got := lib.count(); got != total {
		t.Errorf("count() = %d, want %d", got, total)
	}
	if !lib.isScanned() {
		t.Error("library is not marked ready after a scan")
	}
}

// A folder with no music in it must read as ready, not as a scan that never
// ends, or the page sits behind a spinner forever.
func TestScanProgressOfAnEmptyFolderIsNotStuckBusy(t *testing.T) {
	lib := newLibrary(t.TempDir())
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	if !lib.isScanned() {
		t.Error("an empty folder was not marked ready")
	}
	if lib.count() != 0 {
		t.Errorf("count() = %d for an empty folder, want 0", lib.count())
	}
}

// A brand new server is pointed at no folder at all until the owner picks one
// in Settings. That has to be a normal, finished state rather than an error,
// or the first run fills the log with failures and leaves every client behind
// the scanning spinner.
func TestUnsetMusicFolderStartsEmptyAndReady(t *testing.T) {
	lib := newLibrary("")
	if lib.loadIndex() {
		t.Error("a library index was restored for a folder that was never chosen")
	}
	if err := lib.scan(); err != nil {
		t.Fatalf("scan with no folder: %v", err)
	}
	if !lib.isScanned() {
		t.Error("a server with no folder was not marked ready")
	}
	if lib.count() != 0 {
		t.Errorf("count() = %d with no folder, want 0", lib.count())
	}
	if err := lib.refreshIfNeeded(); err != nil {
		t.Errorf("refresh with no folder: %v", err)
	}
	if err := lib.refreshNow(); err != nil {
		t.Errorf("manual refresh with no folder: %v", err)
	}
	if lib.isScanning() {
		t.Error("a scan is still reported as running with no folder")
	}
	if p := lib.getProgress(); p.Active {
		t.Errorf("progress left active with no folder: %+v", p)
	}
}

// With no folder configured filepath.Abs("") is the working directory, so
// anything that skipped this check would serve files from wherever the server
// happened to be started from.
func TestUnsetMusicFolderRefusesFileRequests(t *testing.T) {
	if _, err := safeMusicPath("", "song.mp3"); err == nil {
		t.Error("an unset folder resolved a path against the working directory")
	}
	if _, err := validTrackPath("", "song.mp3"); err == nil {
		t.Error("an unset folder accepted a track path")
	}
}

// The revision is the signal every client polls to decide whether to re-download
// the library. It must move when the library moves and stay still when it does
// not: too eager and every phone re-downloads the whole library on every poll,
// too lazy and a changed library is never noticed.
func TestRevisionMovesOnlyWhenTheLibraryChanges(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 4)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	rev := lib.revision()

	if err := lib.refreshIfNeeded(); err != nil {
		t.Fatal(err)
	}
	if got := lib.revision(); got != rev {
		t.Errorf("an unchanged library moved the revision from %d to %d", rev, got)
	}

	if err := os.WriteFile(filepath.Join(dir, "Artist 00", "new track.mp3"), []byte("x"), 0644); err != nil {
		t.Fatal(err)
	}
	if err := lib.refreshIfNeeded(); err != nil {
		t.Fatal(err)
	}
	if got := lib.revision(); got == rev {
		t.Error("adding a track did not move the revision")
	}
	if len(lib.getTracks()) != 5 {
		t.Errorf("library has %d tracks after the add, want 5", len(lib.getTracks()))
	}
}

// An external drive that is asleep, unplugged or not ready makes the whole tree
// unreadable. That must look like "cannot check", never like "empty library", or
// the server would delete a day of music from the screen and from the cache.
func TestUnavailableRootKeepsTheExistingLibrary(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 6)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	before := len(lib.getTracks())
	rev := lib.revision()

	gone := filepath.Join(dir, "gone")
	lib.dir = gone
	if err := lib.refreshIfNeeded(); err == nil {
		t.Error("a missing root should be reported as an error")
	}
	if _, _, err := dirStamp(gone); err == nil {
		t.Error("dirStamp should fail on a missing root")
	}

	lib.dir = dir
	if got := len(lib.getTracks()); got != before {
		t.Errorf("library changed to %d tracks during an unreadable root, want %d", got, before)
	}
	if got := lib.revision(); got != rev {
		t.Error("an unreadable root moved the revision")
	}
}

// Changing folders has to clear the old folder's cache file, and it has to work
// out that path before the directory changes, or it deletes the wrong one.
func TestRescanDirClearsTheOldCache(t *testing.T) {
	oldDir, newDir := t.TempDir(), t.TempDir()
	writeLibrary(t, oldDir, 2)
	writeLibrary(t, newDir, 3)

	lib := newLibrary(oldDir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	oldIndex := lib.indexPath()
	if _, err := os.Stat(oldIndex); err != nil {
		t.Fatalf("expected a cache file at %s: %v", oldIndex, err)
	}

	if err := lib.rescanDir(newDir); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(oldIndex); !os.IsNotExist(err) {
		t.Error("the old folder's cache file survived the folder change")
	}
	if got := len(lib.getTracks()); got != 3 {
		t.Errorf("library has %d tracks after the move, want 3", got)
	}

	// And a fresh library on the new folder must start from that folder only.
	if !newLibrary(newDir).loadIndex() {
		t.Error("the new folder should have its own cache")
	}
}

func TestOnlineLyricsCacheIsBounded(t *testing.T) {
	onlineLyrics.Lock()
	onlineLyrics.items = map[string]lyricEntry{}
	onlineLyrics.order = nil
	onlineLyrics.Unlock()

	for i := 0; i < onlineLyricsMax+50; i++ {
		onlineLyricsPut(fmt.Sprintf("key-%d", i), lyricEntry{Text: "la", Stored: time.Now()})
	}
	onlineLyrics.Lock()
	n, oldest := len(onlineLyrics.items), onlineLyrics.order[0]
	onlineLyrics.Unlock()
	if n != onlineLyricsMax {
		t.Errorf("cache holds %d entries, want %d", n, onlineLyricsMax)
	}
	if oldest != "key-50" {
		t.Errorf("evicted from the wrong end: oldest is %q, want key-50", oldest)
	}

	// Reading an entry protects it, so a server stuck on one album keeps what
	// it learned about that album instead of dropping it.
	onlineLyricsTouch("key-50")
	onlineLyricsPut("newcomer", lyricEntry{Text: "la", Stored: time.Now()})
	onlineLyrics.Lock()
	_, still := onlineLyrics.items["key-50"]
	onlineLyrics.Unlock()
	if !still {
		t.Error("a recently used entry was evicted")
	}

	onlineLyrics.Lock()
	onlineLyrics.items = map[string]lyricEntry{}
	onlineLyrics.order = nil
	onlineLyrics.Unlock()
}

// Resuming the share after a restart is opt-in, but once it is on, the decision
// has to survive the process dying, because an unattended machine has nobody
// standing there to press the button again.
func TestOnlineMarkerRoundTrip(t *testing.T) {
	_ = os.Remove(onlineMarkerPath())
	if _, ok := readOnlineMarker(); ok {
		t.Error("a fresh install should have no marker to resume from")
	}
	writeOnlineMarker(true, "marcus")
	m, ok := readOnlineMarker()
	if !ok || !m.Online || m.Sub != "marcus" {
		t.Fatalf("marker did not survive: %+v ok=%v", m, ok)
	}
	writeOnlineMarker(false, "marcus")
	if m, ok := readOnlineMarker(); !ok || m.Online {
		t.Error("stopping should record that there is nothing to resume")
	}
	if err := os.WriteFile(onlineMarkerPath(), []byte("{not json"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, ok := readOnlineMarker(); ok {
		t.Error("a corrupt marker should be ignored, not obeyed")
	}
	_ = os.Remove(onlineMarkerPath())
}

// The library is shared by every HTTP request while the watcher and any
// background refresh rewrite it. Those readers and writers genuinely run at the
// same time in production, so this hammers both sides at once and is the test
// that -race is for: without it, an unsynchronised access here would show up as
// a library that quietly loses or duplicates tracks, days into a run, with
// nothing in the log to explain it.
func TestConcurrentReadersAndScanners(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 40)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}

	stop := make(chan struct{})
	var wg sync.WaitGroup

	// Writers: rescan while files appear and disappear underneath.
	for w := 0; w < 2; w++ {
		wg.Add(1)
		go func(n int) {
			defer wg.Done()
			for i := 0; ; i++ {
				select {
				case <-stop:
					return
				default:
				}
				name := filepath.Join(dir, "Artist 00", fmt.Sprintf("churn %d-%d.mp3", n, i%5))
				_ = os.WriteFile(name, []byte("x"), 0644)
				if err := lib.scan(); err != nil {
					t.Errorf("scan: %v", err)
					return
				}
				_ = os.Remove(name)
			}
		}(w)
	}

	// Readers: every accessor the HTTP handlers call.
	for r := 0; r < 6; r++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				_ = lib.getTracks()
				_, _ = lib.getPage(5, 10)
				_ = lib.revision()
				_ = lib.isScanned()
				_ = lib.isScanning()
				_, _ = lib.state()
				_ = lib.idSet()
				lib.refreshAsync()
			}
		}()
	}

	time.Sleep(1500 * time.Millisecond)
	close(stop)
	wg.Wait()

	// Whatever the interleaving, the index must still be coherent afterwards.
	if lib.revision() < 0 {
		t.Error("revision went negative")
	}
	for i, tr := range lib.getTracks() {
		if tr.ID == "" || tr.URLPath == "" {
			t.Fatalf("track %d is malformed: %+v", i, tr)
		}
	}
}

// The watcher runs in its own goroutine for the life of the process, so it has
// to be startable and stoppable without disturbing anything it shares.
func TestWatcherStateAccessorsAreSafeWhileScanning(t *testing.T) {
	dir := t.TempDir()
	writeLibrary(t, dir, 10)
	lib := newLibrary(dir)
	if err := lib.scan(); err != nil {
		t.Fatal(err)
	}
	var wg sync.WaitGroup
	done := make(chan struct{})
	wg.Add(1)
	go func() {
		defer wg.Done()
		for i := 0; i < 400; i++ {
			select {
			case <-done:
				return
			default:
			}
			lib.refreshAsync()
			_, _ = lib.getPage(0, 5)
		}
	}()
	// The health endpoint calls these from a different goroutine than the scan.
	for i := 0; i < 400; i++ {
		_ = lib.isScanning()
		_ = lib.isScanned()
		_, _ = lib.state()
	}
	wg.Wait()
	close(done)
}

// The lyrics cache is read by playback and written by every fetch that misses,
// concurrently, and is capped with a list that has to stay consistent under that
// or the cap silently stops meaning anything.
func TestLyricsCacheUnderConcurrentAccess(t *testing.T) {
	onlineLyrics.Lock()
	onlineLyrics.items = map[string]lyricEntry{}
	onlineLyrics.order = nil
	onlineLyrics.Unlock()

	var wg sync.WaitGroup
	for w := 0; w < 8; w++ {
		wg.Add(1)
		go func(n int) {
			defer wg.Done()
			for i := 0; i < 500; i++ {
				key := fmt.Sprintf("artist%d-song%d", n, i%40)
				onlineLyricsPut(key, lyricEntry{Text: "la la", Stored: time.Now()})
				onlineLyricsTouch(key)
			}
		}(w)
	}
	wg.Wait()

	onlineLyrics.Lock()
	n, order := len(onlineLyrics.items), len(onlineLyrics.order)
	onlineLyrics.Unlock()
	if n > onlineLyricsMax {
		t.Errorf("cache holds %d entries, over the cap of %d", n, onlineLyricsMax)
	}
	if order != n {
		t.Errorf("eviction list has %d keys but the map has %d entries", order, n)
	}

	onlineLyrics.Lock()
	onlineLyrics.items = map[string]lyricEntry{}
	onlineLyrics.order = nil
	onlineLyrics.Unlock()
}

// A guest joins to listen, not to steer. Every control that would move the
// music somewhere else goes off as soon as they are in, and play stays on
// because that press is what a browser needs before it will make any sound.
func TestPartyGuestsKeepOnlyPlayPause(t *testing.T) {
	for _, want := range []string{
		"var dis=partyState.joined&&!partyState.isDj;",
		"'shuffleBtn','prevBtn','nextBtn','loopBtn','seekSlider','muteBtn','volSlider'",
		"if(pb)pb.disabled=false;",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("partyUpdateControls must keep %q", want)
		}
	}
	if strings.Contains(appHTML, "partyState.steady") {
		t.Error("the controls must not wait for playback to look steady before locking")
	}
}

// The song the guest is hearing ends when the DJ moves on. Handling that
// locally steps the guest's own queue forward underneath the party update,
// which is what left a long party jumping about.
func TestPartyGuestNeverTouchesItsOwnQueue(t *testing.T) {
	at := strings.Index(appHTML, "audio.addEventListener('ended'")
	if at < 0 {
		t.Fatal("the page has no ended handler")
	}
	head := appHTML[at:min(at+700, len(appHTML))]
	if !strings.Contains(head, "if(partyState.joined&&!partyState.isDj)return;") {
		t.Error("a guest must not react to the DJ's track ending")
	}
}

// A long party drifts by fractions of a second, and an unlimited seek on any
// gap above 1.5s turned that drift into a stutter. Small gaps are eased out
// with playback speed, and a jump is rate limited.
func TestPartyDriftEasesBeforeItSeeks(t *testing.T) {
	for _, want := range []string{
		"Math.abs(dx)>4&&(f.jumps===0||now-f.seekAt>5000)",
		"dx>0.25?1.03:(dx<-0.25?0.97:1)",
		// Only an element that is really rolling gets corrected at all.
		"if(!(ev.playing&&partyState.tapUnlocked&&!audio.paused&&!audio.seeking))",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("partyFollowTick must keep %q", want)
		}
	}
	if strings.Contains(appHTML, "if(Math.abs(dx)>1.5){try{audio.currentTime") {
		t.Error("partyFollowTick must not seek on every gap over 1.5s")
	}
}

// The one click a listener gets is the button that joins the party, so that
// click has to start the music itself. Spending it on a placeholder and
// starting the real song later from the stream is what browsers refuse, and a
// guest ends up looking at the right song with no sound at all.
func TestTheJoinClickIsSpentOnTheRealSong(t *testing.T) {
	for _, want := range []string{
		// The join click loads the DJ's song and plays it, inside the handler.
		"partyFollowLoad(ev,t);\n    partyStartSong(t,ev,true)",
		// Starting a track and playing it are one job, and the follow logic
		// only ever corrects what is already running.
		"partyFollowLoad(ev,t);partyStartSong(t,ev,false)",
		// The gesture is never faked with a placeholder any more.
		"var pr=audio.play();\n    if(pr&&typeof pr.then==='function')pr.then(function(){}).catch(function(){});",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the join click must start the real song: missing %q", want)
		}
	}
	if strings.Contains(appHTML, "pr.then(function(){try{audio.pause()}catch(e){}})") {
		t.Error("the unlock must not pause the element behind the song that follows it")
	}
	// Metadata is not always announced for a source that is already loaded, so
	// waiting for that event alone could leave a guest silent for good.
	if !strings.Contains(appHTML, "f.metaT=setTimeout(f.meta,1200);") {
		t.Error("partyFollowLoad must not rely on loadedmetadata arriving")
	}
}

// A device left muted would join a party playing in silence, and joining locks
// the volume controls, so there would be no way for it to hear anything.
func TestAGuestIsNeverLeftPlayingInSilence(t *testing.T) {
	if !strings.Contains(appHTML, "if(audio.volume<=0.001){") {
		t.Error("joining a party must lift a muted device to a level it can hear")
	}
}

// A browser can become the host by pairing up long after it loaded. It is the
// DJ from that moment, so it has to report its position or nothing has a
// position to follow.
func TestHostThatPairedUpBecomesTheDJ(t *testing.T) {
	if !strings.Contains(appHTML, "if(dj&&!partyState.isDj){partyState.isDj=true;partyDjBind(true);partyReportNow()}") {
		t.Error("a host that paired up must start reporting its playback")
	}
}

// The queue runs on by itself now, and it does so with plain random songs: no
// toggle, and nothing steering it back to similar artists every time.
func TestQueueAlwaysRunsOnWithRandomSongs(t *testing.T) {
	for _, want := range []string{
		"function keepPlayingOn(){",
		"if(keepPlayingOn()){",
		"if(partyState.joined||partyState.isDj)return false;",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the page must keep %q", want)
		}
	}
	for _, gone := range []string{
		"autoplayBtn",
		"continueWithSimilarArtist",
		"function relatedTracks(",
		"function similarArtists(",
		"autoplayQueue(",
	} {
		if strings.Contains(appHTML, gone) {
			t.Errorf("%q should have gone with the similar-music button", gone)
		}
	}
}

// A playlist's Play button lost its label on a phone, where the icon-only rule
// shrank it to a circle with a font size of zero. It is a text button again.
func TestPlaylistPlayKeepsItsLabelOnNarrowScreens(t *testing.T) {
	if !strings.Contains(appHTML, `id="plPlay"`) {
		t.Fatal("the playlist view has no Play button")
	}
	if strings.Contains(appHTML, "iconic") {
		t.Error("the icon-only rule must not swallow the Play label")
	}
}

func TestFoldersStayInColumnsOnAPhone(t *testing.T) {
	if !strings.Contains(appHTML, `class="folder-grid"`) {
		t.Fatal("the folder view has no grid")
	}
	// 150px was carried over from the desktop rule and left a phone room for
	// exactly one card per row, which is not what this grid has ever shown.
	if !strings.Contains(appHTML, ".folder-grid{grid-template-columns:repeat(auto-fill,minmax(96px,1fr))") {
		t.Error("folders must go three across on a phone, like albums already do")
	}
	// The A-Z rail stays a vertical rail down the left-hand side of the list,
	// on a phone as much as on a desk. It gives up width instead, by being
	// narrower and sitting closer to the grid.
	if strings.Contains(appHTML, ".azbar{flex-direction:row") {
		t.Error("the A-Z rail must stay vertical on the left, never along the top")
	}
	if !strings.Contains(appHTML, ".azbar{display:flex;flex-direction:column") {
		t.Error("the A-Z rail must be a column beside the list")
	}
	if !strings.Contains(appHTML, ".az{min-width:18px") {
		t.Error("the A-Z rail must narrow on a phone, or the grid loses a column to it")
	}
	if !strings.Contains(appHTML, ".azwrap{gap:6px}") {
		t.Error("the gap beside the rail must tighten on a phone")
	}
}

// The party dialog is the same markup for the host and for everyone who joins,
// so the Beta label goes in the one place both of them see.
func TestPartyDialogIsLabelledBeta(t *testing.T) {
	if !strings.Contains(appHTML, `Listen party<span class="beta-tag">Beta</span>`) {
		t.Error("the Listen party dialog must carry a Beta label next to its title")
	}
	if !strings.Contains(appHTML, ".beta-tag{") {
		t.Error("the Beta label has no styling of its own")
	}
}

// The request picker starts by showing the first songs in the library, which
// are whoever got scanned first and read as the same few artists every time.
// It must instead offer a random spread so a party can shop the whole library.
func TestPartyRequestPickerShowsARandomSpread(t *testing.T) {
	if !strings.Contains(appHTML, "function partyRandomReqPool(max){") {
		t.Error("the request picker needs a pool builder for random songs")
	}
	if !strings.Contains(appHTML, "src=q?tracks:pool;") {
		t.Error("an empty search must draw from the random pool, not from the start of the library")
	}
	if !strings.Contains(appHTML, "pool=partyRandomReqPool(60);src=pool") {
		t.Error("the random pool must be built once per dialog open")
	}
}

// A sender's own bubble is filled with the theme colour rather than leaving an
// outline around it, and its text has to stay readable on that background.
func TestPartySenderBubbleIsThemeColored(t *testing.T) {
	if !strings.Contains(appHTML, "background:linear-gradient(135deg,var(--accent),var(--accent-2));border-color:transparent") {
		t.Error("the sender bubble must be filled with the theme colour")
	}
	if !strings.Contains(appHTML, ".party-msg.mine .party-msg-who,.party-msg.mine .party-msg-text{color:var(--on-accent)}") {
		t.Error("text on a theme-coloured bubble must use the on-accent colour")
	}
	if strings.Contains(appHTML, ".party-msg.mine{align-self:flex-end;border-color:var(--accent-2)}") {
		t.Error("the sender bubble must not rely on an outline border alone")
	}
}

// Chat supports replying to a message and reacting to it with an emoji. The
// reply bar, the reaction chips and the react endpoint must all be wired in.
func TestPartyChatSupportsRepliesAndReactions(t *testing.T) {
	for _, want := range []string{
		`id="partyReplyBar"`,
		`id="partyReplyCancel"`,
		"replyTo:partyState.replyTarget?partyState.replyTarget.id:''",
		"function partyReact(id,emoji){",
		"/api/party/chat/react",
		"data-react-open=",
		".party-react-pop{",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the party chat must support replies and reactions, missing %q", want)
		}
	}
}

func TestPartyChatKeepsReadPositionAndNameIsPortable(t *testing.T) {
	for _, want := range []string{
		"function partyChatOnScroll(",
		"addEventListener('scroll',partyChatOnScroll",
		"var partyChatPinned=true,partyChatLastHtml='';",
		"if(partyChatLastHtml===h)",
		"id=\"settingsUserName\"",
		"getElementById('settingsUserName')",
		".listen-card.mine{",
		".listen-cols{",
		"querySelectorAll('.listen-card')",
		".party-view{grid-template-columns:minmax(0,1fr)",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("missing %q", want)
		}
	}
	// Renaming must work without joining, so the guard moved out of
	// partyEditName; it now lives only in the two send/reply paths.
	if n := strings.Count(appHTML, "The chat opens when the party starts"); n != 2 {
		t.Errorf("partyEditName must not require an active party, found %d guards", n)
	}
}

// A name whose first letter is behind a dot is filed under the letter after
// the dot, but a plain text sort puts it above the A's, because it compares
// from the dot. The jump strip looks for the first entry at or after a letter,
// so that one entry caught A, B, C and D all at once and every one of them
// landed on it. The lists are now sorted the way the strip is laid out.
func TestAZJumpIgnoresNamesThatSortUnderTheirOwnLetter(t *testing.T) {
	if !strings.Contains(appHTML, "function azStrip(name){") {
		t.Error("there must be one shared answer to 'what is this name without its leading punctuation'")
	}
	// The letter comes from the stripped name, not the raw one, or ".diedlonely"
	// would be filed under '#' and unreachable from the D button.
	if !strings.Contains(appHTML, "var s=azStrip(name);") {
		t.Error("azLetter must read the letter off the stripped name")
	}
	if !strings.Contains(appHTML, "function azCmp(a,b){") {
		t.Error("the A-Z lists need an azCmp so the grid and the strip agree")
	}
	// '#' last, to match where the strip draws it.
	if !strings.Contains(appHTML, "if(la==='#')return 1;") || !strings.Contains(appHTML, "if(lb==='#')return -1;") {
		t.Error("azCmp must put '#' last, the way the jump strip puts it")
	}
	if !strings.Contains(appHTML, "arr.sort(function(a,b){return azCmp(a.name,b.name)})") {
		t.Error("the artist list must be sorted by azCmp, not by a raw name compare")
	}
	if !strings.Contains(appHTML, "out.sort(function(a,b){return azCmp(a.title,b.title)") {
		t.Error("the album list must be sorted by azCmp too, or albums with a leading dot jump wrong the same way")
	}
	// The favourites tab builds a second artist grid, and it needs the same sort.
	if !strings.Contains(appHTML, "names.sort(function(x,y){return azCmp(x,y)});") {
		t.Error("the favourites artist strip must be sorted by azCmp as well")
	}
	if !strings.Contains(appHTML, "subs.slice().sort(function(a,b){return azCmp(a.name,b.name)})") {
		t.Error("the folder grid must be sorted by azCmp, and is not sorted at all without this")
	}
	// Belt and braces: a letter that is on the page wins outright, so a stray
	// entry out of order can never hijack the scan the way ".diedlonely" did.
	if !strings.Contains(appHTML, "if(l===want){target=items[j];break}") {
		t.Error("the jump must prefer an exact letter match over the first entry at or after it")
	}
	if strings.Contains(appHTML, `if((items[j].getAttribute('data-az')||'')>=want)`) {
		t.Error("the old 'first entry at or after this letter' scan is what broke, and it is still here")
	}
}

// The same bug is worth a real run, not just a look at the source, so the
// shipped functions are pulled out of the binary and exercised for real.
func TestAZJumpLandsOnTheRightLetter(t *testing.T) {
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node is not installed, so the A-Z behaviour cannot be run here")
	}
	jsPath := filepath.Join(t.TempDir(), "az.js")
	script := `
var fs=require('fs'),src=fs.readFileSync(process.argv[2],'utf8');
function grab(n){var i=src.indexOf('function '+n+'('),d=0,j=src.indexOf('{',i);
for(var k=j;k<src.length;k++){if(src[k]==='{')d++;else if(src[k]==='}'){d--;if(!d)return src.slice(i,k+1)}}}
// Wrapped together on purpose: azLetter needs azStrip and azCmp needs both, so
// grab() hands back source text and they are only callable once one shared
// scope has declared all three.
var box=eval('(function(){'+grab('azStrip')+grab('azLetter')+grab('azCmp')+
 'return {strip:azStrip,letter:azLetter,cmp:azCmp};})()');
var azStrip=box.strip,azLetter=box.letter,azCmp=box.cmp;
// Exactly the scan in bindAzBar, including the exact-match preference.
function jump(list,want){var t=null,a=null;
for(var i=0;i<list.length;i++){var l=azLetter(list[i]);
if(l===want){t=list[i];break}
if(!a&&l>want)a=list[i]}
if(!t)t=a; if(!t&&list.length)t=list[list.length-1]; return t}

var cases=[
 {list:[".diedlonely","A-ha","Beyonce","Cafe Tacvba","Diana Ross","Eminem","2Pac"],want:{}},
 {list:["!!!band","  Cher","Diana Ross","2Pac",".diedlonely","A-ha","Bjork"],want:{}}
];
var out=[];
for(var c=0;c<cases.length;c++){
  var s=cases[c].list.slice().sort(azCmp), letters=[];
  for(var i=0;i<s.length;i++)if(letters.indexOf(azLetter(s[i]))<0)letters.push(azLetter(s[i]));
  for(var q=0;q<letters.length;q++){
    var hit=jump(s,letters[q]);
    out.push([''+c,letters[q],hit||'',hit?azLetter(hit):'']);
  }
}
console.log(JSON.stringify(out));
`
	if err := os.WriteFile(jsPath, []byte(script), 0o644); err != nil {
		t.Fatalf("could not write the A-Z harness: %v", err)
	}
	out, err := exec.Command(node, jsPath, "main.go").CombinedOutput()
	if err != nil {
		t.Fatalf("could not run the A-Z harness: %v\n%s", err, out)
	}
	var rows [][]string
	if err := json.Unmarshal(out, &rows); err != nil {
		t.Fatalf("the A-Z harness said %q: %v", out, err)
	}
	if len(rows) < 10 {
		t.Fatalf("the A-Z harness only tried %d letters, so it is not really running", len(rows))
	}
	for _, row := range rows {
		switch row[1] {
		case row[3]:
			// Landed on a name filed under the letter that was clicked.
		default:
			t.Errorf("case %s: clicking %s landed on %q, which is filed under %q",
				row[0], row[1], row[2], row[3])
		}
	}
}

func min(a, b int) int {
	if a < b {
		return a
	}
	return b
}

func TestFixEncodingRecoversLatin1Tags(t *testing.T) {
	// "Quédate" as Windows-1252/ISO-8859-1 bytes: the é is 0xE9, not C3 A9.
	latin1 := "Qu\xe9date"
	got := fixEncoding(latin1)
	if got != "Quédate" {
		t.Errorf("fixEncoding(%q) = %q, want %q", latin1, got, "Quédate")
	}
	if !utf8.ValidString(got) {
		t.Errorf("fixEncoding produced invalid UTF-8: %q", got)
	}

	// Valid UTF-8 must pass through untouched, accents and emoji included.
	for _, s := range []string{"", "plain", "Quédate", "Björk", "日本語", "emoji🎵"} {
		if got := fixEncoding(s); got != s {
			t.Errorf("fixEncoding(%q) = %q, want unchanged", s, got)
		}
	}

	// Windows-1252 only punctuation: 0x92 is a right single quote, not U+FFFD.
	if got := fixEncoding("don\x92t"); got != "don\u2019t" {
		t.Errorf("fixEncoding(%q) = %q, want %q", "don\x74", got, "don’t")
	}
}

func TestIndexLooksCorrupted(t *testing.T) {
	clean := savedIndex{Tracks: []Track{{ID: "a/b.mp3", Title: "Quédate", Artist: "Camila"}}}
	if indexLooksCorrupted(clean) {
		t.Errorf("clean index reported as corrupted")
	}
	bad := savedIndex{Tracks: []Track{{Title: "Qu\ufffddate"}}}
	if !indexLooksCorrupted(bad) {
		t.Errorf("index containing U+FFFD was not flagged")
	}
}

// resetPlaylistsForTest puts the shared-playlist store back to a clean slate.
// loaded=true with an empty path keeps the tests off the filesystem.
func resetPlaylistsForTest() {
	plists.mu.Lock()
	plists.lists = nil
	plists.seq = 0
	plists.rev = 0
	plists.loaded = true
	plists.path = ""
	plists.adds = map[string][]int64{}
	plists.watchers = map[chan []byte]bool{}
	plists.lastEvent = nil
	plists.mu.Unlock()
}

// hostRequest looks local, so isHost says yes: the machine running the server.
func hostRequest(method, path, body string) *http.Request {
	var r *http.Request
	if body == "" {
		r = httptest.NewRequest(method, "http://127.0.0.1:8085"+path, nil)
	} else {
		r = httptest.NewRequest(method, "http://127.0.0.1:8085"+path, strings.NewReader(body))
	}
	r.RemoteAddr = "127.0.0.1:5000"
	return r
}

// guestRequest arrives through the relay, so isHost says no: another device.
func guestRequest(method, path, body string) *http.Request {
	var r *http.Request
	if body == "" {
		r = httptest.NewRequest(method, "http://box.audiocove.space"+path, nil)
	} else {
		r = httptest.NewRequest(method, "http://box.audiocove.space"+path, strings.NewReader(body))
	}
	r.RemoteAddr = "127.0.0.1:51234"
	r.Header.Set("X-Forwarded-For", "203.0.113.9")
	r.Header.Set("X-Real-IP", "203.0.113.9")
	return r
}

// guestRequestFrom is guestRequest with a caller-chosen address, so a test can
// stand in for two different machines on the network.
func guestRequestFrom(method, path, body, ip string) *http.Request {
	r := guestRequest(method, path, body)
	r.Header.Set("X-Forwarded-For", ip)
	r.Header.Set("X-Real-IP", ip)
	return r
}

type playlistListResp struct {
	Playlists []struct {
		ID    string `json:"id"`
		Name  string `json:"name"`
		Mode  string `json:"mode"`
		Owner string `json:"owner"`
		Mine  bool   `json:"mine"`
	} `json:"playlists"`
	Host bool `json:"host"`
}

func playlistListBody(t *testing.T, r *http.Request) playlistListResp {
	t.Helper()
	w := httptest.NewRecorder()
	servePlaylistsList(w, r)
	if w.Code != http.StatusOK {
		t.Fatalf("list status %d body %s", w.Code, w.Body.String())
	}
	var out playlistListResp
	if err := json.Unmarshal(w.Body.Bytes(), &out); err != nil {
		t.Fatalf("list decode: %v (%s)", err, w.Body.String())
	}
	return out
}

func createPlaylistForTest(t *testing.T, name, mode string) string {
	t.Helper()
	w := httptest.NewRecorder()
	servePlaylistsCreate(w, hostRequest(http.MethodPost, "/api/playlists", `{"name":"`+name+`","mode":"`+mode+`"}`))
	if w.Code != http.StatusOK {
		t.Fatalf("create %s: status %d body %s", name, w.Code, w.Body.String())
	}
	var out struct {
		ID string `json:"id"`
	}
	if err := json.Unmarshal(w.Body.Bytes(), &out); err != nil || out.ID == "" {
		t.Fatalf("create %s: bad response %s", name, w.Body.String())
	}
	return out.ID
}

// Shared playlists live on the server now, so the host creates a list once and
// every device sees it. A private list must stay invisible to clients.
func TestPlaylistVisibilityHidesPrivateFromClients(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	createPlaylistForTest(t, "Shared", "host")
	createPlaylistForTest(t, "Crew", "collab")
	privID := createPlaylistForTest(t, "Secret", "private")

	hostBody := playlistListBody(t, hostRequest(http.MethodGet, "/api/playlists", ""))
	if len(hostBody.Playlists) != 3 || !hostBody.Host {
		t.Fatalf("host must see all three lists and be flagged host, got %d host=%v", len(hostBody.Playlists), hostBody.Host)
	}
	guestBody := playlistListBody(t, guestRequest(http.MethodGet, "/api/playlists", ""))
	if len(guestBody.Playlists) != 2 || guestBody.Host {
		t.Fatalf("a client must see the shared and collab lists but not the private one, got %d host=%v", len(guestBody.Playlists), guestBody.Host)
	}
	for _, pl := range guestBody.Playlists {
		if pl.ID == privID {
			t.Fatal("a private playlist must never reach a client")
		}
	}
}

// A collaborative playlist takes songs from any device, but a device may only
// remove the songs it added itself, while the host may remove anything.
func TestCollabPlaylistOwnRemovalAndHostOverride(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	id := createPlaylistForTest(t, "Crew", "collab")
	add := func(req *http.Request) int {
		rec := httptest.NewRecorder()
		servePlaylistsItem(rec, req)
		return rec.Code
	}
	remove := func(req *http.Request) int {
		rec := httptest.NewRecorder()
		servePlaylistsItem(rec, req)
		return rec.Code
	}

	if code := add(guestRequest(http.MethodPost, "/api/playlists/"+id+"/tracks", `{"track":"songA","name":"Ana","uid":"uA"}`)); code != http.StatusOK {
		t.Fatalf("guest add A: %d", code)
	}
	if code := add(guestRequest(http.MethodPost, "/api/playlists/"+id+"/tracks", `{"track":"songB","name":"Ben","uid":"uB"}`)); code != http.StatusOK {
		t.Fatalf("guest add B: %d", code)
	}
	if code := remove(guestRequest(http.MethodDelete, "/api/playlists/"+id+"/tracks", `{"track":"songA","uid":"uB"}`)); code != http.StatusForbidden {
		t.Fatalf("a device must not remove another device's pick, got %d", code)
	}
	if code := remove(guestRequest(http.MethodDelete, "/api/playlists/"+id+"/tracks", `{"track":"songA","uid":"uA"}`)); code != http.StatusOK {
		t.Fatalf("a device must be able to remove its own pick, got %d", code)
	}
	if code := remove(hostRequest(http.MethodDelete, "/api/playlists/"+id+"/tracks", `{"track":"songB","uid":""}`)); code != http.StatusOK {
		t.Fatalf("the host must be able to remove any pick, got %d", code)
	}
}

// A host-mode playlist is visible to clients but only the host may add to it.
func TestHostPlaylistRejectsClientAdds(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	id := createPlaylistForTest(t, "Mine", "host")
	rec := httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodPost, "/api/playlists/"+id+"/tracks", `{"track":"x","name":"Ana","uid":"uA"}`))
	if rec.Code != http.StatusForbidden {
		t.Fatalf("a client must not add to a host-only playlist, got %d", rec.Code)
	}
}

// The client stores playlists on the server and keeps a live copy over SSE, so
// the old browser-local model is gone.
// The live stream is how other devices learn a song landed in a playlist, so an
// add must show up there without a reload.
func TestPlaylistStreamBroadcastsAdds(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	id := createPlaylistForTest(t, "Crew", "collab")

	srv := httptest.NewServer(http.HandlerFunc(servePlaylistsStream))
	defer srv.Close()

	resp, err := http.Get(srv.URL)
	if err != nil {
		t.Fatalf("connect stream: %v", err)
	}
	defer resp.Body.Close()
	if ct := resp.Header.Get("Content-Type"); !strings.HasPrefix(ct, "text/event-stream") {
		t.Fatalf("stream content type = %q", ct)
	}

	events := make(chan string, 16)
	go func() {
		sc := bufio.NewScanner(resp.Body)
		for sc.Scan() {
			if line := sc.Text(); strings.HasPrefix(line, "data: ") {
				events <- line
			}
		}
		close(events)
	}()

	select {
	case <-events:
	case <-time.After(3 * time.Second):
		t.Fatal("no opening stream event")
	}

	rec := httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodPost, "/api/playlists/"+id+"/tracks", `{"track":"songA","name":"Ana","uid":"uA"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("add: %d %s", rec.Code, rec.Body.String())
	}

	deadline := time.After(3 * time.Second)
	for {
		select {
		case line, ok := <-events:
			if !ok {
				t.Fatal("stream closed before the add event arrived")
			}
			if strings.Contains(line, `"type":"add"`) && strings.Contains(line, `"track":"songA"`) {
				return
			}
		case <-deadline:
			t.Fatal("the add was not broadcast over the stream")
		}
	}
}

// A private playlist is the host's alone, so its additions must never travel
// over the shared stream where a guest could read the name and the song.
func TestPrivatePlaylistAddsAreNotBroadcast(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	id := createPlaylistForTest(t, "Secret", "private")

	srv := httptest.NewServer(http.HandlerFunc(servePlaylistsStream))
	defer srv.Close()

	resp, err := http.Get(srv.URL)
	if err != nil {
		t.Fatalf("connect stream: %v", err)
	}
	defer resp.Body.Close()

	events := make(chan string, 16)
	go func() {
		sc := bufio.NewScanner(resp.Body)
		for sc.Scan() {
			if line := sc.Text(); strings.HasPrefix(line, "data: ") {
				events <- line
			}
		}
		close(events)
	}()

	select {
	case <-events:
	case <-time.After(3 * time.Second):
		t.Fatal("no opening stream event")
	}

	rec := httptest.NewRecorder()
	servePlaylistsItem(rec, hostRequest(http.MethodPost, "/api/playlists/"+id+"/tracks", `{"track":"secretSong"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("add: %d %s", rec.Code, rec.Body.String())
	}

	deadline := time.After(1200 * time.Millisecond)
	for {
		select {
		case line, ok := <-events:
			if !ok {
				return
			}
			if strings.Contains(line, `"type":"add"`) {
				t.Fatalf("a private playlist leaked over the stream: %s", line)
			}
		case <-deadline:
			return
		}
	}
}

// Renaming goes through the /update sub-route; a missing case there would 404.
func TestPlaylistRenameRoute(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	id := createPlaylistForTest(t, "Old", "host")
	rec := httptest.NewRecorder()
	servePlaylistsItem(rec, hostRequest(http.MethodPost, "/api/playlists/"+id+"/update", `{"name":"New"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("rename route: %d %s", rec.Code, rec.Body.String())
	}
	body := playlistListBody(t, hostRequest(http.MethodGet, "/api/playlists", ""))
	if len(body.Playlists) != 1 || body.Playlists[0].Name != "New" {
		t.Fatalf("rename did not stick: %+v", body.Playlists)
	}
}

// The owner id of a pick is hidden from the wire but must be written to disk, so
// after a restart a device can still remove the song it added itself.
func TestPlaylistUIDsSurviveRestart(t *testing.T) {
	path := filepath.Join(t.TempDir(), "audiocove-playlists.json")
	plists.mu.Lock()
	plists.lists = nil
	plists.seq = 0
	plists.rev = 0
	plists.loaded = true
	plists.path = path
	plists.adds = map[string][]int64{}
	plists.watchers = map[chan []byte]bool{}
	plists.lastEvent = nil
	plists.mu.Unlock()
	defer resetPlaylistsForTest()

	id := createPlaylistForTest(t, "Crew", "collab")
	rec := httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodPost, "/api/playlists/"+id+"/tracks", `{"track":"songA","name":"Ana","uid":"uA"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("add: %d %s", rec.Code, rec.Body.String())
	}

	// Simulate a restart: drop the in-memory copy and reload from disk.
	plists.mu.Lock()
	plists.lists = nil
	plists.seq = 0
	plists.loaded = false
	plists.mu.Unlock()

	if body := playlistListBody(t, hostRequest(http.MethodGet, "/api/playlists", "")); len(body.Playlists) != 1 {
		t.Fatalf("the playlist did not survive the restart, got %d", len(body.Playlists))
	}
	rec = httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodDelete, "/api/playlists/"+id+"/tracks", `{"track":"songA","uid":"uA"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("the owner id was lost across the restart, so the device could not remove its own pick: %d", rec.Code)
	}
}

// Any device may create a playlist and owns what it made, so it can add to it
// and rename it without being the host, while others see who owns it.
func TestClientCanCreateAndOwnPlaylist(t *testing.T) {
	resetPlaylistsForTest()
	defer resetPlaylistsForTest()

	w := httptest.NewRecorder()
	servePlaylistsRoot(w, guestRequest(http.MethodPost, "/api/playlists", `{"name":"Ana mix","mode":"host","owner":"Ana","uid":"uA"}`))
	if w.Code != http.StatusOK {
		t.Fatalf("client create: %d %s", w.Code, w.Body.String())
	}
	var cr struct {
		ID string `json:"id"`
	}
	_ = json.Unmarshal(w.Body.Bytes(), &cr)
	if cr.ID == "" {
		t.Fatal("client create returned no id")
	}

	// The owner can add even though they are not the host.
	rec := httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodPost, "/api/playlists/"+cr.ID+"/tracks", `{"track":"songA","name":"Ana","uid":"uA"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("owner add: %d %s", rec.Code, rec.Body.String())
	}
	// Another guest cannot add to a shared (owner-only) playlist.
	rec = httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodPost, "/api/playlists/"+cr.ID+"/tracks", `{"track":"songB","name":"Ben","uid":"uB"}`))
	if rec.Code != http.StatusForbidden {
		t.Fatalf("a non-owner must not add to someone else's shared playlist, got %d", rec.Code)
	}
	// The owner may rename their own playlist.
	rec = httptest.NewRecorder()
	servePlaylistsItem(rec, guestRequest(http.MethodPost, "/api/playlists/"+cr.ID+"/update?uid=uA", `{"name":"Renamed"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("owner rename: %d %s", rec.Code, rec.Body.String())
	}

	// Another device sees whose playlist it is, and is not flagged as owner.
	other := playlistListBody(t, guestRequest(http.MethodGet, "/api/playlists?uid=uB", ""))
	if len(other.Playlists) != 1 || other.Playlists[0].Owner != "Ana" || other.Playlists[0].Mine {
		t.Fatalf("owner name should be visible to others and mine false: %+v", other.Playlists)
	}
	// The owner is flagged on their own playlist.
	own := playlistListBody(t, guestRequest(http.MethodGet, "/api/playlists?uid=uA", ""))
	if len(own.Playlists) != 1 || !own.Playlists[0].Mine {
		t.Fatalf("owner should be flagged on their own playlist: %+v", own.Playlists)
	}
}

func resetNamesForTest() {
	pnames.mu.Lock()
	pnames.names = map[string]string{}
	pnames.loaded = true
	pnames.path = ""
	pnames.mu.Unlock()
}

func resetListenForTest() {
	listen.mu.Lock()
	listen.rows = map[string]*listener{}
	listen.all = map[chan []byte]bool{}
	listen.byUID = map[string]map[chan []byte]bool{}
	listen.off = map[string]bool{}
	listen.songLikes = map[string]map[string]bool{}
	listen.loaded = true
	listen.path = ""
	listen.mu.Unlock()
}

func nameForTest(t *testing.T, r *http.Request) string {
	t.Helper()
	w := httptest.NewRecorder()
	serveName(w, r)
	if w.Code != http.StatusOK {
		t.Fatalf("name status %d body %s", w.Code, w.Body.String())
	}
	var out struct {
		Name string `json:"name"`
	}
	if err := json.Unmarshal(w.Body.Bytes(), &out); err != nil || out.Name == "" {
		t.Fatalf("name decode: %v (%s)", err, w.Body.String())
	}
	return out.Name
}

func TestNameAssignedOnceAndStable(t *testing.T) {
	resetNamesForTest()
	n1 := nameForTest(t, hostRequest(http.MethodGet, "/api/name?uid=dev1", ""))
	n2 := nameForTest(t, hostRequest(http.MethodGet, "/api/name?uid=dev1", ""))
	if n1 == "" || n1 != n2 {
		t.Fatalf("a device's name changed between visits: %q then %q", n1, n2)
	}
	other := nameForTest(t, guestRequest(http.MethodGet, "/api/name?uid=dev2", ""))
	if other == "" || other == n1 {
		t.Fatalf("the server handed a different device the same name %q", other)
	}
}

func TestNameCanBeRenamed(t *testing.T) {
	resetNamesForTest()
	w := httptest.NewRecorder()
	serveName(w, guestRequest(http.MethodPost, "/api/name", `{"uid":"dev1","name":"Meatball"}`))
	if w.Code != http.StatusOK {
		t.Fatalf("rename: %d %s", w.Code, w.Body.String())
	}
	if got := nameForTest(t, guestRequest(http.MethodGet, "/api/name?uid=dev1", "")); got != "Meatball" {
		t.Fatalf("the chosen name did not stick, got %q", got)
	}
}

// Playlists created before ownership existed were all the host's, so loading an
// old store without an owner must not show a mystery "Someone" to other devices.
func TestLegacyPlaylistGetsHostOwner(t *testing.T) {
	path := filepath.Join(t.TempDir(), "audiocove-playlists.json")
	legacy := `{"playlists":[{"id":"pl1","name":"Old","mode":"host","tracks":[]}],"rev":1}`
	if err := os.WriteFile(path, []byte(legacy), 0644); err != nil {
		t.Fatal(err)
	}
	plists.mu.Lock()
	plists.lists = nil
	plists.seq = 0
	plists.rev = 0
	plists.loaded = false
	plists.path = path
	plists.adds = map[string][]int64{}
	plists.watchers = map[chan []byte]bool{}
	plists.lastEvent = nil
	plists.mu.Unlock()
	defer resetPlaylistsForTest()

	body := playlistListBody(t, guestRequest(http.MethodGet, "/api/playlists?uid=uB", ""))
	if len(body.Playlists) != 1 || body.Playlists[0].Owner != "Host" {
		t.Fatalf("a legacy playlist should read as owned by the host: %+v", body.Playlists)
	}
}

func TestPlaylistsAreServerBacked(t *testing.T) {
	for _, want := range []string{
		"function plRefetch(",
		"/api/playlists/stream",
		"function plModeBadge(",
		"plModeBadge(pl)",
		"function plMove(",
		`data-x="up"`,
		"function plAddToast(",
		"function plIsSelfAdd(",
		"setInterval(plRefetch",
		"d.type==='add'",
		"function plOwnerTag(",
		"plOwnerTag(pl)",
		"plAddSearch",
		"function loadMyName(",
		"function partyClaimName(",
		"'/api/name?uid='",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the shared playlists feature is missing %q", want)
		}
	}
	if strings.Contains(appHTML, "localStorage.setItem('audiocovePlaylists'") {
		t.Error("playlists must be stored on the server, not in localStorage")
	}
	if strings.Contains(appHTML, "pl.ids") {
		t.Error("the client still reads the old local playlist shape")
	}
}

func openListenStreamEvents(t *testing.T, uid string) (chan string, func()) {
	t.Helper()
	srv := httptest.NewServer(http.HandlerFunc(serveListenStream))
	url := srv.URL + "/api/listen/stream"
	if uid != "" {
		url += "?uid=" + uid
	}
	resp, err := http.Get(url)
	if err != nil {
		t.Fatalf("connect listen stream: %v", err)
	}
	events := make(chan string, 64)
	go func() {
		sc := bufio.NewScanner(resp.Body)
		for sc.Scan() {
			if line := sc.Text(); strings.HasPrefix(line, "data: ") {
				events <- line
			}
		}
		close(events)
	}()
	return events, func() {
		_ = resp.Body.Close()
		srv.Close()
	}
}

func nextListenEvent(t *testing.T, evs chan string, what string) string {
	t.Helper()
	deadline := time.After(3 * time.Second)
	for {
		select {
		case line, ok := <-evs:
			if !ok {
				t.Fatalf("listen stream closed before %s", what)
			}
			return line
		case <-deadline:
			t.Fatalf("timed out waiting for %s", what)
		}
	}
}

// listenUntil(want, evs) skips unrelated events (the target's own channel also
// receives the anonymous broadcast that precedes its private like toast).
func listenUntil(t *testing.T, evs chan string, want, what string) string {
	t.Helper()
	deadline := time.After(3 * time.Second)
	for {
		select {
		case line, ok := <-evs:
			if !ok {
				t.Fatalf("listen stream closed before %s", what)
			}
			if strings.Contains(line, want) {
				return line
			}
		case <-deadline:
			t.Fatalf("timed out waiting for %s", what)
		}
	}
}

// Two opted-in devices broadcast, and a fresh stream sees both rows under their
// public pids - never the raw device ids.
func TestListenReportsAndStream(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	resetNamesForTest()
	defer resetNamesForTest()

	report := func(uid, track string, playing bool) string {
		t.Helper()
		rec := httptest.NewRecorder()
		serveListen(rec, guestRequest(http.MethodPost, "/api/listen", fmt.Sprintf(`{"uid":%q,"track":%q,"playing":%v}`, uid, track, playing)))
		if rec.Code != http.StatusOK {
			t.Fatalf("report %s: %d %s", uid, rec.Code, rec.Body.String())
		}
		var out struct {
			Pid          string `json:"pid"`
			Broadcasting bool   `json:"broadcasting"`
		}
		if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil || out.Pid == "" || !out.Broadcasting {
			t.Fatalf("report %s reply: %v (%s)", uid, err, rec.Body.String())
		}
		return out.Pid
	}
	pidA := report("uA", "songA", true)
	report("uB", "songB", true)
	if pidA != listenPid("uA") {
		t.Fatalf("pid mismatch: %q vs %q", pidA, listenPid("uA"))
	}

	evs, closeFn := openListenStreamEvents(t, "")
	defer closeFn()
	line := nextListenEvent(t, evs, "the snapshot")
	var snap struct {
		Type string `json:"type"`
		List []struct {
			Pid   string `json:"pid"`
			Name  string `json:"name"`
			Track string `json:"track"`
			Likes int    `json:"likes"`
		} `json:"list"`
	}
	if err := json.Unmarshal([]byte(strings.TrimPrefix(line, "data: ")), &snap); err != nil {
		t.Fatalf("snapshot decode: %v (%s)", err, line)
	}
	if snap.Type != "snapshot" || len(snap.List) != 2 {
		t.Fatalf("snapshot should carry both listeners: %s", line)
	}
	if strings.Contains(line, "uA") || strings.Contains(line, "uB") {
		t.Fatalf("a device id leaked into the feed: %s", line)
	}
}

// A like lands on the liked device's own connection as a personal toast, while
// a shared stream only ever sees the anonymous count tick up.
func TestListenLikeRoutesToTarget(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	resetNamesForTest()
	defer resetNamesForTest()

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report A: %d %s", rec.Code, rec.Body.String())
	}
	var ra struct {
		Pid string `json:"pid"`
	}
	if err := json.Unmarshal(rec.Body.Bytes(), &ra); err != nil || ra.Pid == "" {
		t.Fatalf("report A reply: %v (%s)", err, rec.Body.String())
	}
	liker := nameForTest(t, guestRequest(http.MethodGet, "/api/name?uid=uB", ""))

	// The target's own stream carries the private toast.
	evs, closeFn := openListenStreamEvents(t, "uA")
	defer closeFn()
	nextListenEvent(t, evs, "the snapshot")

	rec = httptest.NewRecorder()
	serveListenLike(rec, guestRequest(http.MethodPost, "/api/listen/like", fmt.Sprintf(`{"to":%q,"uid":"uB"}`, ra.Pid)))
	if rec.Code != http.StatusOK {
		t.Fatalf("like: %d %s", rec.Code, rec.Body.String())
	}
	line := listenUntil(t, evs, `"type":"like"`, "the like toast")
	if !strings.Contains(line, `"by":"`+liker+`"`) {
		t.Fatalf("the liked device should get their toast, got %s", line)
	}

	// The like button sits on every card - your own included - so liking the
	// song you are playing yourself is allowed; it just must not fire the
	// "liked" toast back at you.
	rec = httptest.NewRecorder()
	serveListenLike(rec, guestRequest(http.MethodPost, "/api/listen/like", fmt.Sprintf(`{"to":%q,"uid":"uA"}`, ra.Pid)))
	if rec.Code != http.StatusOK {
		t.Fatalf("self-like should be allowed, got %d %s", rec.Code, rec.Body.String())
	}
	var self struct {
		Liked bool   `json:"liked"`
		Track string `json:"track"`
	}
	if err := json.Unmarshal(rec.Body.Bytes(), &self); err != nil || !self.Liked || self.Track != "songA" {
		t.Fatalf("self-like reply: %v (%s)", err, rec.Body.String())
	}
}

// A device may like a given song only once, and clicking again removes the
// like. Different devices each add their own, and every client learns which
// songs are secretly theirs through a personalised stream event.
func TestListenLikeTogglesPerSong(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	resetNamesForTest()
	defer resetNamesForTest()

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report A: %d %s", rec.Code, rec.Body.String())
	}
	var ra struct {
		Pid string `json:"pid"`
	}
	if err := json.Unmarshal(rec.Body.Bytes(), &ra); err != nil || ra.Pid == "" {
		t.Fatalf("report A reply: %v (%s)", err, rec.Body.String())
	}

	like := func(uid string) (liked bool, count int) {
		t.Helper()
		r := httptest.NewRecorder()
		serveListenLike(r, guestRequest(http.MethodPost, "/api/listen/like", fmt.Sprintf(`{"to":%q,"uid":%q}`, ra.Pid, uid)))
		if r.Code != http.StatusOK {
			t.Fatalf("like %s: %d %s", uid, r.Code, r.Body.String())
		}
		var out struct {
			Liked bool `json:"liked"`
			Count int  `json:"count"`
		}
		if err := json.Unmarshal(r.Body.Bytes(), &out); err != nil {
			t.Fatalf("like %s decode: %v (%s)", uid, err, r.Body.String())
		}
		return out.Liked, out.Count
	}

	if liked, count := like("uB"); !liked || count != 1 {
		t.Fatalf("the first like should land once: liked=%v count=%d", liked, count)
	}
	if liked, count := like("uB"); liked || count != 0 {
		t.Fatalf("a second like from the same device must remove it: liked=%v count=%d", liked, count)
	}
	if liked, count := like("uC"); !liked || count != 1 {
		t.Fatalf("another device adds its own like: liked=%v count=%d", liked, count)
	}
	if liked, count := like("uB"); !liked || count != 2 {
		t.Fatalf("re-liking from uB should count both devices: liked=%v count=%d", liked, count)
	}

	// uB has liked songA, so its own stream says so before any further live events.
	evs, closeFn := openListenStreamEvents(t, "uB")
	defer closeFn()
	nextListenEvent(t, evs, "the snapshot")
	line := listenUntil(t, evs, `"type":"myLikes"`, "the personalised like state")
	if !strings.Contains(line, `"songA"`) {
		t.Fatalf("uB liked songA and should see it in myLikes, got %s", line)
	}
}

// Closing the tab sends a leave beacon; the row must come down right away and
// vanish from the next snapshot, instead of lingering as "Paused".
func TestListenLeaveRemovesTheCard(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report A: %d %s", rec.Code, rec.Body.String())
	}
	rec = httptest.NewRecorder()
	serveListenLeave(rec, guestRequest(http.MethodPost, "/api/listen/leave", `{"uid":"uA"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("leave: %d %s", rec.Code, rec.Body.String())
	}
	evs, closeFn := openListenStreamEvents(t, "")
	defer closeFn()
	line := nextListenEvent(t, evs, "the snapshot")
	if strings.Contains(line, `"songA"`) {
		t.Fatalf("a device that left still appears in the feed: %s", line)
	}
	// Leaving a device that has no row is harmless.
	rec = httptest.NewRecorder()
	serveListenLeave(rec, guestRequest(http.MethodPost, "/api/listen/leave", `{"uid":"nobody"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("leave unknown device: %d %s", rec.Code, rec.Body.String())
	}
}

// A browser close does not always let the leave beacon through - a crash or a
// hard kill skips it - but the device's live stream always drops. When the last
// stream for a device closes, its card leaves the feed a moment later, so
// nobody is left looking at a card that will never move again.
func TestListenStreamCloseRemovesTheCard(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	old := listenStreamGoneGrace
	listenStreamGoneGrace = 40 * time.Millisecond
	defer func() { listenStreamGoneGrace = old }()

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uS","track":"songS","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report: %d %s", rec.Code, rec.Body.String())
	}
	_, closeFn := openListenStreamEvents(t, "uS")
	// The handler registers the device's connection before it writes headers,
	// so http.Get returning is enough; drop the connection now.
	closeFn()

	deadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		listen.mu.Lock()
		_, present := listen.rows["uS"]
		listen.mu.Unlock()
		if !present {
			return
		}
		time.Sleep(20 * time.Millisecond)
	}
	t.Fatal("a device whose stream closed stayed in the feed")
}

// A quick reaction is anonymous and per card: a device holds at most one, a
// second pick replaces the first, the same pick twice clears it, and a device
// that leaves takes its reaction off everyone else's card with it.
func TestListenReactTogglesPerCard(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	resetNamesForTest()
	defer resetNamesForTest()

	report := func(uid, track string) string {
		t.Helper()
		rec := httptest.NewRecorder()
		serveListen(rec, guestRequest(http.MethodPost, "/api/listen", fmt.Sprintf(`{"uid":%q,"track":%q,"playing":true}`, uid, track)))
		if rec.Code != http.StatusOK {
			t.Fatalf("report %s: %d %s", uid, rec.Code, rec.Body.String())
		}
		var out struct {
			Pid string `json:"pid"`
		}
		if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil || out.Pid == "" {
			t.Fatalf("report %s reply: %v (%s)", uid, err, rec.Body.String())
		}
		return out.Pid
	}
	react := func(uid, to, emoji string) map[string]int {
		t.Helper()
		rec := httptest.NewRecorder()
		serveListenReact(rec, guestRequest(http.MethodPost, "/api/listen/react", fmt.Sprintf(`{"to":%q,"uid":%q,"emoji":%q}`, to, uid, emoji)))
		if rec.Code != http.StatusOK {
			t.Fatalf("react %s %s: %d %s", uid, emoji, rec.Code, rec.Body.String())
		}
		var out struct {
			Reacts map[string]int `json:"reacts"`
		}
		if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil {
			t.Fatalf("react reply: %v (%s)", err, rec.Body.String())
		}
		return out.Reacts
	}
	pidA := report("uA", "songA")
	report("uB", "songB")

	if got := react("uB", pidA, "🔥"); got["🔥"] != 1 {
		t.Fatalf("a flame should land on the card: %v", got)
	}
	if got := react("uB", pidA, "😂"); got["🔥"] != 0 || got["😂"] != 1 {
		t.Fatalf("a second pick must replace the first: %v", got)
	}
	if got := react("uB", pidA, "😂"); got["😂"] != 0 {
		t.Fatalf("the same pick twice must clear it: %v", got)
	}
	react("uB", pidA, "🔥")

	// An unknown reaction and an absent target are both refused.
	rec := httptest.NewRecorder()
	serveListenReact(rec, guestRequest(http.MethodPost, "/api/listen/react", fmt.Sprintf(`{"to":%q,"uid":"uB","emoji":"x"}`, pidA)))
	if rec.Code != http.StatusBadRequest {
		t.Fatalf("an unknown reaction should be refused, got %d %s", rec.Code, rec.Body.String())
	}
	rec = httptest.NewRecorder()
	serveListenReact(rec, guestRequest(http.MethodPost, "/api/listen/react", `{"to":"deadbeef","uid":"uB","emoji":"🔥"}`))
	if rec.Code != http.StatusNotFound {
		t.Fatalf("reacting to nobody should 404, got %d %s", rec.Code, rec.Body.String())
	}

	// uB leaves; its flame must come off uA's card.
	rec = httptest.NewRecorder()
	serveListenLeave(rec, guestRequest(http.MethodPost, "/api/listen/leave", `{"uid":"uB"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("leave uB: %d %s", rec.Code, rec.Body.String())
	}

	evs, closeFn := openListenStreamEvents(t, "")
	defer closeFn()
	line := nextListenEvent(t, evs, "the snapshot")
	var snap struct {
		List []struct {
			Pid    string         `json:"pid"`
			Reacts map[string]int `json:"reacts"`
		} `json:"list"`
	}
	if err := json.Unmarshal([]byte(strings.TrimPrefix(line, "data: ")), &snap); err != nil {
		t.Fatalf("snapshot decode: %v (%s)", err, line)
	}
	for _, row := range snap.List {
		if row.Pid == pidA && row.Reacts["🔥"] != 0 {
			t.Fatalf("a gone device left its reaction behind: %s", line)
		}
	}
}

// Likes are written to the broadcast store, so a restart of the server does not
// wipe the counts a song has earned.
func TestListenLikesPersistAcrossRestart(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	resetNamesForTest()
	defer resetNamesForTest()

	path := filepath.Join(t.TempDir(), "audiocove-broadcast.json")
	listen.mu.Lock()
	listen.path = path
	listen.loaded = false
	listen.mu.Unlock()

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report: %d %s", rec.Code, rec.Body.String())
	}
	var ra struct {
		Pid string `json:"pid"`
	}
	if err := json.Unmarshal(rec.Body.Bytes(), &ra); err != nil || ra.Pid == "" {
		t.Fatalf("report reply: %v (%s)", err, rec.Body.String())
	}
	rec = httptest.NewRecorder()
	serveListenLike(rec, guestRequest(http.MethodPost, "/api/listen/like", fmt.Sprintf(`{"to":%q,"uid":"uB"}`, ra.Pid)))
	if rec.Code != http.StatusOK {
		t.Fatalf("like: %d %s", rec.Code, rec.Body.String())
	}
	if _, err := os.Stat(path); err != nil {
		t.Fatalf("a like should have been written to disk: %v", err)
	}

	// Simulate a restart: forget everything in memory but keep the same file.
	listen.mu.Lock()
	listen.rows = map[string]*listener{}
	listen.songLikes = map[string]map[string]bool{}
	listen.loaded = false
	listen.mu.Unlock()

	rec = httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("re-report: %d %s", rec.Code, rec.Body.String())
	}
	evs, closeFn := openListenStreamEvents(t, "")
	defer closeFn()
	line := nextListenEvent(t, evs, "the snapshot")
	var snap struct {
		List []struct {
			Track string `json:"track"`
			Likes int    `json:"likes"`
		} `json:"list"`
	}
	if err := json.Unmarshal([]byte(strings.TrimPrefix(line, "data: ")), &snap); err != nil {
		t.Fatalf("snapshot decode: %v (%s)", err, line)
	}
	found := false
	for _, row := range snap.List {
		if row.Track == "songA" {
			found = true
			if row.Likes != 1 {
				t.Fatalf("the like did not survive a restart: %s", line)
			}
		}
	}
	if !found {
		t.Fatalf("the song is missing from the snapshot: %s", line)
	}
}

// Turning the broadcast off pulls the device out of the feed, and a device that
// is off quietly stays invisible even if it keeps reporting.
func TestListenOptOutHidesTheDevice(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()
	resetNamesForTest()
	defer resetNamesForTest()

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report: %d %s", rec.Code, rec.Body.String())
	}
	rec = httptest.NewRecorder()
	serveListenSetting(rec, guestRequest(http.MethodPost, "/api/listen/setting", `{"uid":"uA","broadcast":false}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("opt out: %d %s", rec.Code, rec.Body.String())
	}

	evs, closeFn := openListenStreamEvents(t, "")
	defer closeFn()
	line := nextListenEvent(t, evs, "the snapshot")
	var snap struct {
		List []map[string]any `json:"list"`
	}
	if err := json.Unmarshal([]byte(strings.TrimPrefix(line, "data: ")), &snap); err != nil {
		t.Fatalf("snapshot decode: %v (%s)", err, line)
	}
	if len(snap.List) != 0 {
		t.Fatalf("an opted-out device still appears: %s", line)
	}

	rec = httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report after opt out: %d %s", rec.Code, rec.Body.String())
	}
	var out struct {
		Broadcasting bool `json:"broadcasting"`
	}
	if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil || out.Broadcasting {
		t.Fatalf("an opted-out device must not broadcast: %v (%s)", err, rec.Body.String())
	}
}

// A lone report that repeats the same song must not spam the stream: the
// heartbeat stays silent unless something visible changed.
func TestListenHeartbeatStaysQuiet(t *testing.T) {
	resetListenForTest()
	defer resetListenForTest()

	evs, closeFn := openListenStreamEvents(t, "")
	defer closeFn()
	nextListenEvent(t, evs, "the snapshot")

	rec := httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("report: %d %s", rec.Code, rec.Body.String())
	}
	nextListenEvent(t, evs, "the first now event")
	rec = httptest.NewRecorder()
	serveListen(rec, guestRequest(http.MethodPost, "/api/listen", `{"uid":"uA","track":"songA","playing":true}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("heartbeat: %d %s", rec.Code, rec.Body.String())
	}
	deadline := time.After(500 * time.Millisecond)
	for {
		select {
		case line, ok := <-evs:
			if !ok {
				return
			}
			if strings.Contains(line, `"type":"now"`) {
				t.Fatalf("an unchanged heartbeat was broadcast: %s", line)
			}
		case <-deadline:
			return
		}
	}
}

// The client-side wiring for the listening feed must live in the app.
func TestListeningFeatureWired(t *testing.T) {
	for _, want := range []string{
		"navigate('listening')",
		"function renderListening(",
		"/api/listen/stream",
		"/api/listen/like",
		"/api/listen/leave",
		"/api/listen/react",
		"function listenReport(",
		"function listenToggle(",
		"function listenBoot(",
		"function listenResync(",
		"function listenLeave(",
		"function listenReact(",
		"function listenReactPicker(",
		"function listenHide(",
		"Hide this device?",
		"function listenFmtClock(",
		"listenDeltaLabel",
		"hiddenListen",
		"audiocoveHidden",
		"listen-react-pick",
		"function updateNpListenBadge(",
		"myLikes",
		"myLiked",
		"npListenBadge",
		"listening:'listening'",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the listening feed is missing %q", want)
		}
	}
}

// The account button, the welcome choice and the favourites/plays routing are
// all client-side wiring that a stray edit could silently drop. The server
// handlers are covered separately in accounts_test.go.
func TestAccountFeatureWired(t *testing.T) {
	for _, want := range []string{
		`id="accountBtn"`,
		"function acctApplyName(",
		"function acctLoadData(",
		"function acctRefresh(",
		"function acctSubmit(",
		"function acctSignOut(",
		"function acctOpenDialog(",
		"function acctRenderDialog(",
		"function acctMaybeWelcome(",
		"function acctBoot(",
		"function acctAdoptLocal(",
		"function acctName(",
		"function acctRenderButton(",
		"function partyRollName(",
		"acctAvatar",
		"function setFavorite(",
		"acctOpenDialog('login')",
		"acCheckAuth();\nwindow.onload=function(){init();appBooted=true}",
		"/api/account/me",
		"/api/account/data",
		"/api/account/login",
		"/api/account/signup",
		"/api/account/logout",
		"/api/account/name",
		"/api/account/favorites",
		"/api/account/play",
		"&fresh=1",
		"acctWelcomeKey",
		"acctMergedKey",
		"Continue as guest",
		"Sign in or create an account",
		"function homeStarters(",
		"function starterTracksHtml(",
		"'Start with'",
		"/api/account/available",
		"/api/admin/reauth",
		"function acctManageAccounts(",
		"function acctAskAdminPassword(",
		`id="manageAccountsBtn"`,
		"svg('users')",
		`id="acctUserHint"`,
		"X-Audiocove-Device",
		"var(--panel,#16161c)",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the account feature is missing %q", want)
		}
	}
	// --surface was never defined by either theme, so every dialog that used it
	// fell back to its dark hex and stayed dark in light mode. Guard against a
	// regression to that dead variable.
	if strings.Contains(appHTML, "var(--surface") {
		t.Error("account dialogs still reference the undefined --surface variable")
	}
}

// The Refresh Library nav item and its dialog are client-side wiring that a
// stray edit could drop. The stats and refresh handlers are covered in
// TestLibraryStatsCountsUniquely and TestRefreshNowForcesRescan.
func TestLibraryRefreshWired(t *testing.T) {
	for _, want := range []string{
		`id="nav-refreshlibrary" style="display:none"`,
		"openLibraryRefresh()",
		"function isHostClient(",
		"function openLibraryRefresh(",
		"function renderLibraryStats(",
		"function watchLibraryRefresh(",
		"/api/library/stats",
		"/api/library/refresh",
		"Refresh library",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the library refresh feature is missing %q", want)
		}
	}
}

// First run: the owner is told to go and choose the music folder, the wording
// on an empty library changes once they know that, and the server must never
// quietly create a "music" folder of its own to get there.
func TestFirstRunSetupPromptWired(t *testing.T) {
	for _, want := range []string{
		"var musicDirSet=null,musicPrompted=false;",
		"function setMusicFolderState(",
		"function maybePromptMusicFolder(",
		"function emptyLibraryMsg(",
		"emptyHtml(emptyLibraryMsg())",
		"setMusicFolderState(info.musicDirSet)",
		"'Open Settings'",
		"press Browse to pick the folder that holds your music",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the first-run setup prompt is missing %q", want)
		}
	}
	src, err := os.ReadFile("main.go")
	if err != nil {
		t.Fatal(err)
	}
	body := string(src)
	if strings.Contains(body, `musicDir = "./music"`) {
		t.Error("the server still invents a default ./music folder on first run")
	}
	if !strings.Contains(body, `"musicDirSet"`) {
		t.Error("/api/info does not tell the host whether a folder is chosen")
	}
	if !strings.Contains(body, "info[\"musicDirSet\"] = library.getDir() != \"\"") {
		t.Error("the folder state must be decided by the server, and only for the host")
	}
}

// The prompt itself is client-side logic, so it is exercised rather than just
// looked for: the owner is told exactly once, guests keep the plain message,
// and a folder that has been chosen takes the wording back to normal.
func TestFirstRunPromptBehaviour(t *testing.T) {
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not available")
	}
	start := strings.Index(appHTML, "var musicDirSet=null,musicPrompted=false;")
	if start < 0 {
		t.Fatal("the first-run state is missing from the app script")
	}
	endMark := "  reloadLibrary();\n}"
	idx := strings.Index(appHTML[start:], endMark)
	if idx < 0 {
		t.Fatal("the first-run helpers could not be read out of the app script")
	}
	helpers := appHTML[start : start+idx+len(endMark)]
	harness := `
var appBooted=true,currentView='home',currentParam=null,tracks=[],prompts=0,watched=0,reloaded=0;
function openModal(title){prompts++;return null}
function openSettings(){}
function renderView(){}
function watchScanProgress(){watched++}
function reloadLibrary(){reloaded++}
` + helpers + `
function assert(cond,msg){if(!cond){console.error('FAIL: '+msg);process.exit(1)}}
assert(musicDirSet===null,'the folder state starts unknown');
assert(emptyLibraryMsg()==='No music yet. Put audio files in the music folder, then refresh.','an unknown state keeps the plain message');
setMusicFolderState(null);
assert(musicDirSet===null,'a non-boolean answer is ignored');
setMusicFolderState(false);
assert(musicDirSet===false,'the missing folder is recorded');
assert(prompts===1,'the owner is prompted exactly once');
assert(emptyLibraryMsg().indexOf('No music folder is chosen yet')===0,'the owner is told where to go');
setMusicFolderState(false);
assert(prompts===1,'the prompt is not shown twice');
setMusicFolderState(true);
assert(musicDirSet===true,'a chosen folder clears the state');
assert(emptyLibraryMsg().indexOf('No music yet')===0,'a chosen folder takes the plain message back');
setMusicFolderState(false);
assert(musicDirSet===false,'a page can start again with no folder');
watched=0;reloaded=0;
adoptSavedMusicFolder();
assert(musicDirSet===true,'saving a folder records it');
assert(watched===1,'the save starts watching the scan instead of waiting for a reload');
assert(reloaded===1,'the save loads the library instead of waiting for a reload');
console.log('OK');
`
	tmp := filepath.Join(t.TempDir(), "prompt.js")
	if err := os.WriteFile(tmp, []byte(harness), 0644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(node, tmp).CombinedOutput()
	if err != nil {
		t.Fatalf("the first-run prompt did not behave: %v\n%s", err, out)
	}
}

// The search bar's history dropdown is client-side wiring that a stray edit
// could drop, and clearing the field must stay on the results page instead of
// bouncing back to the previous view.
func TestSearchFeatureWired(t *testing.T) {
	for _, want := range []string{
		`id="searchHistory"`,
		`id="searchInput"`,
		"audiocoveSearchHistory",
		"function addSearchHistory(",
		"function renderSearchHistory(",
		"function clearSearchHistory(",
		"function searchHistoryPick(",
		"onSearchFocus()",
		"onSearchBlur()",
		"else if(view==='search'){renderSearch(c)}",
		"}else if(currentView==='search'){renderSearch(document.getElementById('mainContent'))}",
		"window.history.pushState({view:'search',param:null},'','#search')",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the search feature is missing %q", want)
		}
	}
	if strings.Contains(appHTML, "lastSearchView") {
		t.Error("clearing the search must not navigate; the lastSearchView bounce should be gone")
	}
}

// Text fields inside dialogs must not steal focus when the dialog opens.
func TestNoDialogAutofocus(t *testing.T) {
	for _, bad := range []string{
		"focusSel",
		"if(u)u.focus()",
		"setTimeout(function(){pw.focus()},60)",
	} {
		if strings.Contains(appHTML, bad) {
			t.Errorf("dialog autofocus is still present: %q", bad)
		}
	}
}

// The browser must not paste a saved account password into the Share online
// password box, which is a different secret.
func TestSharePasswordNotAutofilled(t *testing.T) {
	if !strings.Contains(appHTML, `id="acPw" name="acSharePassword"`) {
		t.Error("the share password field should carry a distinct name")
	}
	if !strings.Contains(appHTML, `autocomplete="new-password" spellcheck="false"`) {
		t.Error("the share password field must opt out of saved-credential autofill")
	}
}

// The account manager is its own page, served only to the server computer. It
// must reach the local-only admin endpoints and follow the light/dark theme.
func TestAdminPageWired(t *testing.T) {
	for _, want := range []string{
		`id="view"`,
		"/api/admin/whoami",
		"/api/admin/reauth",
		"/api/admin/accounts",
		"/api/admin/account/delete",
		"/api/admin/account/password",
		"Manage accounts",
		"prefers-color-scheme:light",
	} {
		if !strings.Contains(adminHTML, want) {
			t.Errorf("the account manager page is missing %q", want)
		}
	}
}

// The app ships one large inline script. Because it lives inside a Go string,
// a stray brace there never fails to compile - it just breaks every browser
// that loads the page. When node is available, parse the real script block the
// same way the browser would (the page carries a tiny loader <script> first, so
// the last block is the one that matters).
func TestAppJSSyntax(t *testing.T) {
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not available")
	}
	i := strings.Index(appHTML, "<script>")
	if i < 0 {
		t.Fatal("no script block in the app")
	}
	if j := strings.Index(appHTML[i+8:], "<script>"); j >= 0 {
		second := i + 8 + j
		if end := strings.Index(appHTML[second+8:], "</script>"); end >= 0 {
			i = second
		}
	}
	start := i + 8
	end := strings.Index(appHTML[start:], "</script>")
	if end < 0 {
		t.Fatal("unclosed script block in the app")
	}
	script := appHTML[start : start+end]
	tmp := filepath.Join(t.TempDir(), "app.js")
	if err := os.WriteFile(tmp, []byte(script), 0644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(node, "--check", tmp).CombinedOutput(); err != nil {
		t.Fatalf("the app script failed to parse: %v\n%s", err, out)
	}
}

// lyricsRoundTrip lets a test impersonate LRCLIB without any network.
type lyricsRoundTrip func(*http.Request) (*http.Response, error)

func (f lyricsRoundTrip) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

func newLyricsResp(status int, body string) *http.Response {
	return &http.Response{StatusCode: status, Body: io.NopCloser(strings.NewReader(body)), Header: make(http.Header)}
}

func withFakeLRCLIB(t *testing.T, f lyricsRoundTrip) {
	t.Helper()
	old := lrclibClient
	lrclibClient = &http.Client{Transport: f}
	t.Cleanup(func() { lrclibClient = old })
}

func resetOnlineLyrics() {
	onlineLyrics.Lock()
	onlineLyrics.items = map[string]lyricEntry{}
	onlineLyrics.order = nil
	onlineLyrics.Unlock()
}

func TestLookupLRCLIBPrefersSynced(t *testing.T) {
	withFakeLRCLIB(t, func(r *http.Request) (*http.Response, error) {
		return newLyricsResp(200, `{"syncedLyrics":"[00:01.00]hi","plainLyrics":"hi"}`), nil
	})
	txt, synced, err := lookupLRCLIB(TrackMeta{Artist: "a", Title: "t", Album: "al"})
	if err != nil {
		t.Fatalf("lookup: %v", err)
	}
	if !synced || txt != "[00:01.00]hi" {
		t.Errorf("got (%q, synced=%v), want the synced copy", txt, synced)
	}
}

func TestLookupLRCLIBFallsBackToPlain(t *testing.T) {
	withFakeLRCLIB(t, func(r *http.Request) (*http.Response, error) {
		return newLyricsResp(200, `{"syncedLyrics":"","plainLyrics":"just words"}`), nil
	})
	txt, synced, err := lookupLRCLIB(TrackMeta{Artist: "a", Title: "t"})
	if err != nil {
		t.Fatalf("lookup: %v", err)
	}
	if synced || txt != "just words" {
		t.Errorf("got (%q, synced=%v), want plain lyrics", txt, synced)
	}
}

func TestLookupLRCLIBNotFoundIsNotOffline(t *testing.T) {
	withFakeLRCLIB(t, func(r *http.Request) (*http.Response, error) {
		return newLyricsResp(404, ""), nil
	})
	txt, synced, err := lookupLRCLIB(TrackMeta{Artist: "a", Title: "t"})
	if err != nil || txt != "" || synced {
		t.Errorf("a 404 should be empty with no error, got (%q, %v, %v)", txt, synced, err)
	}
}

func TestLookupLRCLIBReportsOffline(t *testing.T) {
	withFakeLRCLIB(t, func(r *http.Request) (*http.Response, error) {
		return nil, fmt.Errorf("dial tcp: no route to host")
	})
	if _, _, err := lookupLRCLIB(TrackMeta{Artist: "a", Title: "t"}); err == nil {
		t.Error("a transport failure should surface as an error so the UI can say offline")
	}
}

// The "Update lyrics" button must overwrite a cached empty answer, so a track
// that once had nothing can pick up lyrics after they are added online.
func TestRefetchOnlineLyricsOverwritesCache(t *testing.T) {
	resetOnlineLyrics()
	t.Cleanup(resetOnlineLyrics)
	meta := TrackMeta{Artist: "a", Title: "t", Album: "al"}
	onlineLyricsPut(lyricCacheKey(meta), lyricEntry{Stored: time.Now()})
	withFakeLRCLIB(t, func(r *http.Request) (*http.Response, error) {
		return newLyricsResp(200, `{"plainLyrics":"found later"}`), nil
	})
	txt, _, err := refetchOnlineLyrics(meta)
	if err != nil || txt != "found later" {
		t.Fatalf("refetch got (%q, %v)", txt, err)
	}
	onlineLyrics.Lock()
	got := onlineLyrics.items[lyricCacheKey(meta)].Text
	onlineLyrics.Unlock()
	if got != "found later" {
		t.Errorf("cache was not refreshed, still %q", got)
	}
}

// When the lookup cannot reach LRCLIB the cached answer must survive, so a
// forced refresh never wipes lyrics the user is looking at.
func TestRefetchOnlineLyricsOfflineKeepsCache(t *testing.T) {
	resetOnlineLyrics()
	t.Cleanup(resetOnlineLyrics)
	meta := TrackMeta{Artist: "a", Title: "t", Album: "al"}
	onlineLyricsPut(lyricCacheKey(meta), lyricEntry{Text: "cached words", Stored: time.Now()})
	withFakeLRCLIB(t, func(r *http.Request) (*http.Response, error) {
		return nil, fmt.Errorf("offline")
	})
	if _, _, err := refetchOnlineLyrics(meta); err == nil {
		t.Fatal("an unreachable LRCLIB should be reported as an error")
	}
	onlineLyrics.Lock()
	got := onlineLyrics.items[lyricCacheKey(meta)].Text
	onlineLyrics.Unlock()
	if got != "cached words" {
		t.Errorf("a failed refresh clobbered the cache: %q", got)
	}
}

// The "Update lyrics" button and its offline dialog live in the app script, and
// they only make sense wired together, so check the pieces are all present.
func TestLyricsUpdateWired(t *testing.T) {
	for _, want := range []string{
		`id="lyrUpdateBtn"`,
		`onclick="updateLyrics()"`,
		"function updateLyrics(",
		"function lyricsNoInternet(",
		"function renderLyricsInto(",
		"function setLyricsUpdateVisible(",
		"'&refresh=1'",
		"Update lyrics",
		"setLyricsUpdateVisible(d.source==='file'",
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the lyrics update feature is missing %q", want)
		}
	}
}

// The /help page is a plain static document that any device on the network can
// read, so it needs no library data and no host check - only the content the
// About dialog used to carry, including the Windows firewall guidance.
func TestHelpPageServed(t *testing.T) {
	rec := httptest.NewRecorder()
	r := httptest.NewRequest(http.MethodGet, "/help", nil)
	serveHelpPage(rec, r)
	if rec.Code != http.StatusOK {
		t.Fatalf("GET /help = %d, want 200", rec.Code)
	}
	if ct := rec.Header().Get("Content-Type"); !strings.Contains(ct, "text/html") {
		t.Errorf("help content type = %q, want html", ct)
	}
	body := rec.Body.String()
	for _, want := range []string{
		"Audiocove Help",
		`id="port"`,
		`id="firewall"`,
		"Windows Firewall",
		"Run as administrator",
		"administrator",
		"LRCLIB",
		"Supporting Audiocove",
		`id="license"`,
		"Grant of license",
		"What you may not do",
		"No warranty",
		"ko-fi.com/exeinn",
		"data-theme",
		"toggleHelpTheme",
		// The sidebar collapses to a static top bar with an icon-only theme
		// button and a Contents dropdown on narrow screens.
		`class="topbar"`,
		`class="icon-btn"`,
		`id="menuBtn"`,
		`toggleHelpMenu`,
		`aria-controls="toc"`,
		`.side.open .toc`,
	} {
		if !strings.Contains(body, want) {
			t.Errorf("the help page is missing %q", want)
		}
	}
	if strings.Contains(body, "Back to the app") {
		t.Error("the help page should not carry a back-to-app link")
	}
	// The queue cannot be reordered, and LRCLIB lookups do not cost the
	// developer anything - the only online cost is the developer's own access.
	for _, gone := range []string{"reorder or clear", "every lyrics lookup", "hosting them costs real money"} {
		if strings.Contains(body, gone) {
			t.Errorf("the help page still claims %q", gone)
		}
	}
	// The copyright belongs in exactly one place: the license heading.
	if n := strings.Count(body, "All rights reserved."); n != 1 {
		t.Errorf("the help page shows the copyright %d times, want exactly 1", n)
	}
	for _, m := range []string{http.MethodPost, http.MethodPut, http.MethodDelete} {
		rec := httptest.NewRecorder()
		r := httptest.NewRequest(m, "/help", nil)
		serveHelpPage(rec, r)
		if rec.Code != http.StatusMethodNotAllowed {
			t.Errorf("%s /help = %d, want 405", m, rec.Code)
		}
	}
}

// The About dialog was slimmed down and now points at /help, both from the
// dialog and from a shortcut in the sidebar. The long bullet lists that used to
// live in the dialog must be gone, the Help action sits beside "Got it", and
// the Settings port link now goes to the help page too.
func TestHelpWired(t *testing.T) {
	for _, want := range []string{
		`id="helpBtn"`,
		`window.open('/help','_blank','noopener')`,
		`window.open('/help#port','_blank','noopener')`,
		`mk('Help','/help')`,
		`https://ko-fi.com/exeinn`,
		`mk('Donate','https://ko-fi.com/exeinn')`,
		`acts.insertBefore(mk('Help','/help'),ok)`,
	} {
		if !strings.Contains(appHTML, want) {
			t.Errorf("the app is missing help wiring %q", want)
		}
	}
	for _, gone := range []string{"How to use it", "About the server <", "A tip is appreciated"} {
		if strings.Contains(appHTML, gone) {
			t.Errorf("the About dialog still carries the long-form text %q", gone)
		}
	}
}

// The help page carries a couple of small scripts of its own (the early theme
// pick and the sidebar scroll-spy). Like the app script, they live inside a Go
// string, so a stray brace there would compile fine and only break the browser.
// Parse every script block when node is available.
func TestHelpJSSyntax(t *testing.T) {
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not available")
	}
	blocks := 0
	rest := helpHTML
	for {
		open := strings.Index(rest, "<script>")
		if open < 0 {
			break
		}
		end := strings.Index(rest[open:], "</script>")
		if end < 0 {
			t.Fatal("unclosed script block in the help page")
		}
		script := rest[open+len("<script>") : open+end]
		blocks++
		tmp := filepath.Join(t.TempDir(), fmt.Sprintf("help%d.js", blocks))
		if err := os.WriteFile(tmp, []byte(script), 0644); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command(node, "--check", tmp).CombinedOutput(); err != nil {
			t.Fatalf("help script block %d failed to parse: %v\n%s", blocks, err, out)
		}
		rest = rest[open+end+len("</script>"):]
	}
	if blocks == 0 {
		t.Fatal("no script blocks in the help page")
	}
}
