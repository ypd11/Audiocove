package main

import (
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"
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
