package main

import (
	"bufio"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"html/template"
	"io"
	"io/fs"
	"log"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
	"unicode/utf16"
	"unsafe"

	"github.com/dhowden/tag"
)

var supportedExtensions = map[string]bool{
	".mp3": true, ".flac": true, ".wav": true, ".m4a": true, ".ogg": true,
}

type Track struct {
	ID      string `json:"id"`
	Title   string `json:"title"`
	Artist  string `json:"artist"`
	Album   string `json:"album"`
	Genre   string `json:"genre"`
	Year    int    `json:"year"`
	URLPath string `json:"urlPath"`
}

type TrackMeta struct {
	Title  string
	Artist string
	Album  string
	Genre  string
	Year   int
	Lyrics string
}

type cachedCover struct {
	mime string
	data []byte
}

type coverCache struct {
	mu    sync.Mutex
	items map[string]cachedCover
	order []string
}

const coverCacheMax = 32

const lyricsEmptyTTL = 30 * time.Minute

var lrclibClient = &http.Client{Timeout: 7 * time.Second}

type lyricEntry struct {
	Text   string
	Synced bool
	Stored time.Time
}

var onlineLyrics = struct {
	sync.Mutex
	items map[string]lyricEntry
}{items: map[string]lyricEntry{}}

var lyricStampRe = regexp.MustCompile(`\[\d{1,3}:\d{2}(?:[.:]\d{1,3})?\]`)

func stripLyricTimestamps(s string) string {
	return strings.TrimSpace(lyricStampRe.ReplaceAllString(s, ""))
}

func fetchOnlineLyrics(meta TrackMeta) (string, bool) {
	key := strings.ToLower(strings.TrimSpace(meta.Artist) + "|" + strings.TrimSpace(meta.Album) + "|" + strings.TrimSpace(meta.Title))
	onlineLyrics.Lock()
	if v, ok := onlineLyrics.items[key]; ok {
		if v.Text != "" || time.Since(v.Stored) < lyricsEmptyTTL {
			onlineLyrics.Unlock()
			return v.Text, v.Synced
		}
	}
	onlineLyrics.Unlock()
	store := func(e lyricEntry) {
		onlineLyrics.Lock()
		onlineLyrics.items[key] = e
		onlineLyrics.Unlock()
	}
	empty := func() (string, bool) {
		store(lyricEntry{Stored: time.Now()})
		return "", false
	}
	u := "https://lrclib.net/api/get?" + url.Values{
		"artist_name": {meta.Artist},
		"track_name":  {meta.Title},
		"album_name":  {meta.Album},
	}.Encode()
	resp, err := lrclibClient.Get(u)
	if err != nil {
		return empty()
	}
	defer resp.Body.Close()
	if resp.StatusCode == http.StatusNotFound {
		return empty()
	}
	if resp.StatusCode != http.StatusOK {
		return empty()
	}
	var out struct {
		SyncedLyrics string `json:"syncedLyrics"`
		PlainLyrics  string `json:"plainLyrics"`
	}
	if err := json.NewDecoder(resp.Body).Decode(&out); err != nil {
		return empty()
	}
	var txt string
	synced := false
	if strings.TrimSpace(out.SyncedLyrics) != "" {
		txt = out.SyncedLyrics
		synced = true
	} else if strings.TrimSpace(out.PlainLyrics) != "" {
		txt = out.PlainLyrics
	}
	txt = strings.TrimSpace(txt)
	store(lyricEntry{Text: txt, Synced: synced, Stored: time.Now()})
	return txt, synced
}

func (c *coverCache) get(key string) (cachedCover, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	v, ok := c.items[key]
	return v, ok
}

func (c *coverCache) put(key string, v cachedCover) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if _, ok := c.items[key]; ok {
		c.items[key] = v
		return
	}
	if len(c.order) >= coverCacheMax {
		old := c.order[0]
		c.order = c.order[1:]
		delete(c.items, old)
	}
	c.items[key] = v
	c.order = append(c.order, key)
}

type Library struct {
	mu        sync.RWMutex
	scanMu    sync.Mutex
	dir       string
	tracks    []Track
	metadata  map[string]TrackMeta
	fileCount int
	stamp     time.Time
	scanned   bool
	covers    *coverCache
}

func newLibrary(dir string) *Library {
	return &Library{
		dir:      dir,
		metadata: make(map[string]TrackMeta),
		covers:   &coverCache{items: make(map[string]cachedCover)},
	}
}

func dirStamp(dir string) (time.Time, int) {
	var latest time.Time
	n := 0
	_ = filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return nil
		}
		ext := strings.ToLower(filepath.Ext(d.Name()))
		if !supportedExtensions[ext] {
			return nil
		}
		n++
		info, infoErr := d.Info()
		if infoErr == nil && info.ModTime().After(latest) {
			latest = info.ModTime()
		}
		return nil
	})
	return latest, n
}

func readTags(filePath string) TrackMeta {
	f, err := os.Open(filePath)
	if err != nil {
		return TrackMeta{}
	}
	defer f.Close()
	m, err := tag.ReadFrom(f)
	if err != nil {
		return TrackMeta{}
	}
	return TrackMeta{
		Title:  strings.TrimSpace(m.Title()),
		Artist: strings.TrimSpace(m.Artist()),
		Album:  strings.TrimSpace(m.Album()),
		Genre:  strings.TrimSpace(m.Genre()),
		Year:   tagYear(m.Year()),
		Lyrics: strings.TrimSpace(m.Lyrics()),
	}
}

// tagYear reports a usable release year, or 0 when the file has none. Several
// taggers write 1970 for "no date" because it is the Unix epoch, and that is
// never a real answer in a music library, so it counts as unknown rather than
// being shown to the host as a release date.
func tagYear(y int) int {
	if y == 1970 || y < 1000 || y > 9999 {
		return 0
	}
	return y
}

func safeImageMIME(m string) string {
	m = strings.TrimSpace(strings.ToLower(m))
	switch m {
	case "image/jpeg", "image/jpg", "image/pjpeg":
		return "image/jpeg"
	case "image/png", "image/x-png":
		return "image/png"
	case "image/gif":
		return "image/gif"
	case "image/webp":
		return "image/webp"
	default:
		if strings.Contains(m, "png") {
			return "image/png"
		}
		if strings.Contains(m, "gif") {
			return "image/gif"
		}
		if strings.Contains(m, "webp") {
			return "image/webp"
		}
		return "image/jpeg"
	}
}

func readCover(filePath string) (cachedCover, bool) {
	f, err := os.Open(filePath)
	if err != nil {
		return cachedCover{}, false
	}
	defer f.Close()
	m, err := tag.ReadFrom(f)
	if err != nil {
		return cachedCover{}, false
	}
	pic := m.Picture()
	if pic == nil || len(pic.Data) == 0 {
		return cachedCover{}, false
	}
	mime := pic.MIMEType
	if mime == "" && pic.Ext != "" {
		switch strings.ToLower(strings.TrimPrefix(pic.Ext, ".")) {
		case "png":
			mime = "image/png"
		case "gif":
			mime = "image/gif"
		case "webp":
			mime = "image/webp"
		default:
			mime = "image/jpeg"
		}
	}
	return cachedCover{mime: safeImageMIME(mime), data: append([]byte(nil), pic.Data...)}, true
}

func (l *Library) scan() error {
	var tracks []Track
	metadata := make(map[string]TrackMeta)
	err := filepath.WalkDir(l.dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return nil
		}
		ext := strings.ToLower(filepath.Ext(d.Name()))
		if !supportedExtensions[ext] {
			return nil
		}
		relPath, relErr := filepath.Rel(l.dir, path)
		if relErr != nil {
			return nil
		}
		slashPath := filepath.ToSlash(relPath)
		meta := readTags(path)
		artist, album, title := meta.Artist, meta.Album, meta.Title
		parts := strings.Split(slashPath, "/")
		if title == "" {
			title = strings.TrimSuffix(filepath.Base(slashPath), filepath.Ext(slashPath))
		}
		if artist == "" && len(parts) >= 3 {
			artist = parts[0]
		}
		if artist == "" {
			artist = "Unknown Artist"
		}
		if album == "" && len(parts) >= 2 {
			album = parts[len(parts)-2]
		}
		if album == "" {
			album = "Unknown Album"
		}
		meta.Title, meta.Artist, meta.Album = title, artist, album
		metadata[slashPath] = meta
		encoded := make([]string, 0, len(parts))
		for _, seg := range parts {
			encoded = append(encoded, url.PathEscape(seg))
		}
		tracks = append(tracks, Track{
			ID:      slashPath,
			Title:   title,
			Artist:  artist,
			Album:   album,
			Genre:   meta.Genre,
			Year:    meta.Year,
			URLPath: strings.Join(encoded, "/"),
		})
		return nil
	})
	if err != nil {
		return err
	}
	sort.Slice(tracks, func(i, j int) bool {
		return strings.ToLower(tracks[i].ID) < strings.ToLower(tracks[j].ID)
	})
	stamp, n := dirStamp(l.dir)
	l.mu.Lock()
	l.tracks, l.metadata = tracks, metadata
	l.fileCount, l.stamp, l.scanned = n, stamp, true
	l.mu.Unlock()
	return nil
}

func (l *Library) refreshIfNeeded() error {
	stamp, n := dirStamp(l.dir)
	l.mu.RLock()
	same := l.scanned && n == l.fileCount && stamp.Equal(l.stamp)
	l.mu.RUnlock()
	if same {
		return nil
	}
	l.scanMu.Lock()
	defer l.scanMu.Unlock()
	l.mu.RLock()
	same = l.scanned && n == l.fileCount && stamp.Equal(l.stamp)
	l.mu.RUnlock()
	if same {
		return nil
	}
	return l.scan()
}

func (l *Library) getTracks() []Track {
	l.mu.RLock()
	defer l.mu.RUnlock()
	out := make([]Track, len(l.tracks))
	copy(out, l.tracks)
	return out
}

func (l *Library) getMetadata(id string) (TrackMeta, bool) {
	l.mu.RLock()
	defer l.mu.RUnlock()
	d, ok := l.metadata[id]
	return d, ok
}

func (l *Library) getCover(id, fullPath string) (cachedCover, bool) {
	if v, ok := l.covers.get(id); ok {
		return v, true
	}
	v, ok := readCover(fullPath)
	if !ok {
		return cachedCover{}, false
	}
	l.covers.put(id, v)
	return v, true
}

func safeMusicPath(root, requestPath string) (string, error) {
	if requestPath == "" {
		return "", fmt.Errorf("empty path")
	}
	requestPath = strings.ReplaceAll(requestPath, "\\", "/")
	clean := filepath.Clean(filepath.FromSlash(requestPath))
	if filepath.IsAbs(clean) || clean == "." || clean == ".." || strings.HasPrefix(clean, ".."+string(os.PathSeparator)) {
		return "", fmt.Errorf("invalid path")
	}
	rootAbs, err := filepath.Abs(root)
	if err != nil {
		return "", err
	}
	target, err := filepath.Abs(filepath.Join(rootAbs, clean))
	if err != nil {
		return "", err
	}
	rel, err := filepath.Rel(rootAbs, target)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(os.PathSeparator)) {
		return "", fmt.Errorf("path outside music directory")
	}
	return target, nil
}

func validTrackPath(root, requestPath string) (string, error) {
	full, err := safeMusicPath(root, requestPath)
	if err != nil {
		return "", err
	}
	info, err := os.Stat(full)
	if err != nil || info.IsDir() {
		return "", fmt.Errorf("file not found")
	}
	if !supportedExtensions[strings.ToLower(filepath.Ext(full))] {
		return "", fmt.Errorf("unsupported file")
	}
	return full, nil
}

func trackIDFromFull(root, full string) string {
	rel, err := filepath.Rel(root, full)
	if err != nil {
		return filepath.ToSlash(full)
	}
	return filepath.ToSlash(rel)
}

func privateIP(ip net.IP) bool {
	if ip == nil || ip.To4() == nil {
		return false
	}
	v4 := ip.To4()
	if v4[0] == 10 {
		return true
	}
	if v4[0] == 172 && v4[1] >= 16 && v4[1] <= 31 {
		return true
	}
	if v4[0] == 192 && v4[1] == 168 {
		return true
	}
	return false
}

func lanURLs(port string) []string {
	var private, other []string
	ifaces, err := net.InterfaceAddrs()
	if err != nil {
		return private
	}
	for _, a := range ifaces {
		ipnet, ok := a.(*net.IPNet)
		if !ok || ipnet.IP.IsLoopback() || ipnet.IP.To4() == nil {
			continue
		}
		u := "http://" + ipnet.IP.String() + ":" + port
		if privateIP(ipnet.IP) {
			private = append(private, u)
		} else {
			other = append(other, u)
		}
	}
	return append(private, other...)
}

type AppConfig struct {
	MusicDir       string `json:"musicDir"`
	Name           string `json:"name"`
	Port           int    `json:"port"`
	StopOnClose    bool   `json:"stopOnClose"`
	AllowDownloads bool   `json:"allowDownloads"`

	// Remote access. TunnelServer and TunnelToken are preconfigured at build
	// time (see defaultRelayServer/defaultRelayToken), so a user only ever
	// chooses a subdomain and a password. NOTE: frp uses a single shared
	// token, so a user who extracts it from the binary can claim another
	// user's subdomain.
	TunnelServer string `json:"tunnelServer"`
	TunnelToken  string `json:"tunnelToken"`
	TunnelSub    string `json:"tunnelSub"`

	// Protects the library from the public internet. LAN and loopback are
	// exempt, so household devices are never asked for it.
	SharePassword string `json:"sharePassword"`
}

var cfgMu sync.RWMutex
var cfg AppConfig

// cfgSnapshot returns a copy of the config so callers read it without
// racing the /api/config writer.
func cfgSnapshot() AppConfig {
	cfgMu.RLock()
	defer cfgMu.RUnlock()
	return cfg
}

func setSharePassword(pw string) {
	cfgMu.Lock()
	cfg.SharePassword = pw
	cfgMu.Unlock()
}

func setTunnelFields(server, token, sub string) {
	cfgMu.Lock()
	cfg.TunnelServer = server
	cfg.TunnelToken = token
	cfg.TunnelSub = sub
	cfgMu.Unlock()
}

var subdomainRe = regexp.MustCompile(`^[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?$`)

func sanitizeSubdomain(s string) (string, bool) {
	s = strings.ToLower(strings.TrimSpace(s))
	if !subdomainRe.MatchString(s) {
		return "", false
	}
	return s, true
}

func configPath() string {
	if exe, err := os.Executable(); err == nil {
		return filepath.Join(filepath.Dir(exe), "audiocove-config.json")
	}
	return "audiocove-config.json"
}

func loadConfig() AppConfig {
	data, err := os.ReadFile(configPath())
	if err != nil {
		return AppConfig{}
	}
	var c AppConfig
	if err := json.Unmarshal(data, &c); err == nil && c.MusicDir != "" {
		if abs, absErr := filepath.Abs(c.MusicDir); absErr == nil {
			c.MusicDir = abs
		}
	}
	var raw map[string]json.RawMessage
	if err := json.Unmarshal(data, &raw); err == nil {
		if _, ok := raw["stopOnClose"]; !ok {
			c.StopOnClose = true
		}
		if _, ok := raw["allowDownloads"]; !ok {
			c.AllowDownloads = true
		}
	}
	// The relay is preconfigured, so a fresh install has nothing to ask the
	// user about. An explicit value in the config still wins.
	if c.TunnelServer == "" {
		c.TunnelServer = defaultRelayServer
	}
	if c.TunnelToken == "" {
		c.TunnelToken = defaultRelayToken
	}
	return c
}

// saveConfig snapshots cfg under the lock and writes it to disk.
func saveConfig() {
	cfgMu.RLock()
	c := cfg
	cfgMu.RUnlock()
	data, err := json.MarshalIndent(c, "", "  ")
	if err != nil {
		return
	}
	_ = os.WriteFile(configPath(), data, 0644)
}

func isLocal(r *http.Request) bool {
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		return false
	}
	ip := net.ParseIP(host)
	if ip == nil || !ip.IsLoopback() {
		return false
	}
	// The loopback check is not enough: local agents (e.g. ngrok) tunnel
	// internet traffic in from 127.0.0.1. Direct home/LAN requests never
	// carry forwarding headers, so treat any request with them as remote.
	if r.Header.Get("X-Forwarded-For") != "" || r.Header.Get("X-Forwarded-Proto") != "" || r.Header.Get("X-Real-IP") != "" {
		return false
	}
	return true
}

var (
	user32   = syscall.NewLazyDLL("user32.dll")
	shell32  = syscall.NewLazyDLL("shell32.dll")
	ole32    = syscall.NewLazyDLL("ole32.dll")
	kernel32 = syscall.NewLazyDLL("kernel32.dll")

	procCreateMutexW         = kernel32.NewProc("CreateMutexW")
	procSHBrowseForFolder    = shell32.NewProc("SHBrowseForFolderW")
	procSHGetPathFromIDList  = shell32.NewProc("SHGetPathFromIDListW")
	procCoTaskMemFree        = ole32.NewProc("CoTaskMemFree")
	procCoInitializeEx       = ole32.NewProc("CoInitializeEx")
	procCoUninitialize       = ole32.NewProc("CoUninitialize")
	procSetTimer             = user32.NewProc("SetTimer")
	procKillTimer            = user32.NewProc("KillTimer")
	procShowWindow           = user32.NewProc("ShowWindow")
	procGetWindowRect        = user32.NewProc("GetWindowRect")
	procSystemParametersInfo = user32.NewProc("SystemParametersInfoW")
	procSetWindowPos         = user32.NewProc("SetWindowPos")
	procSetForegroundWindow  = user32.NewProc("SetForegroundWindow")
	procSetActiveWindow      = user32.NewProc("SetActiveWindow")
)

var bffCallback = syscall.NewCallback(browseCallbackProc)

type browseInfoW struct {
	hwndOwner      uintptr
	pidlRoot       uintptr
	pszDisplayName uintptr
	lpszTitle      uintptr
	ulFlags        uint32
	lpfn           uintptr
	lParam         uintptr
	iImage         int32
}

type rect struct {
	Left, Top, Right, Bottom int32
}

const (
	tmrRestore = 0x401
	tmrCenter  = 0x402
	tmrNormal  = 0x403

	bffMInitialized = 1
	wmTimer         = 0x0113
	swRestore       = 9
	spiGetWorkArea  = 0x0030
	swpNoSize       = 0x0001
	swpNoMove       = 0x0002
	swpNoActivate   = 0x0010
	coinItApartment = 0x2
)

func browseCallbackProc(hwnd, msg, wParam, lParam uintptr) uintptr {
	switch msg {
	case bffMInitialized:
		procSetTimer.Call(hwnd, tmrRestore, 120, 0)
		procSetTimer.Call(hwnd, tmrCenter, 300, 0)
		procSetTimer.Call(hwnd, tmrNormal, 2000, 0)
	case wmTimer:
		switch wParam {
		case tmrRestore:
			procKillTimer.Call(hwnd, tmrRestore)
			procShowWindow.Call(hwnd, swRestore)
		case tmrCenter:
			procKillTimer.Call(hwnd, tmrCenter)
			var wr, wa rect
			procGetWindowRect.Call(hwnd, uintptr(unsafe.Pointer(&wr)))
			procSystemParametersInfo.Call(spiGetWorkArea, 0, uintptr(unsafe.Pointer(&wa)), 0)
			w := wr.Right - wr.Left
			h := wr.Bottom - wr.Top
			x := (wa.Left + wa.Right - w) / 2
			y := (wa.Top + wa.Bottom - h) / 2
			procSetWindowPos.Call(hwnd, ^uintptr(0), uintptr(x), uintptr(y), 0, 0, swpNoSize)
			procSetForegroundWindow.Call(hwnd)
			procSetActiveWindow.Call(hwnd)
		case tmrNormal:
			procKillTimer.Call(hwnd, tmrNormal)
			procSetWindowPos.Call(hwnd, ^uintptr(0)-1, 0, 0, 0, 0, swpNoMove|swpNoSize|swpNoActivate)
		}
	}
	return 0
}

func folderPickerOK() bool {
	return procSHBrowseForFolder.Find() == nil && procSHGetPathFromIDList.Find() == nil && procCoTaskMemFree.Find() == nil && procCoInitializeEx.Find() == nil && procSetTimer.Find() == nil && procShowWindow.Find() == nil && procSystemParametersInfo.Find() == nil && procSetWindowPos.Find() == nil
}

func pickFolder() (string, bool) {
	defer func() { _ = recover() }()
	if !folderPickerOK() {
		return "", false
	}
	hr, _, _ := procCoInitializeEx.Call(0, coinItApartment)
	if hr == 0 {
		defer procCoUninitialize.Call()
	}
	title := "Choose the music folder"
	titlePtr, err := syscall.UTF16PtrFromString(title)
	if err != nil {
		return "", false
	}
	disp := make([]uint16, 512)
	bi := browseInfoW{
		pszDisplayName: uintptr(unsafe.Pointer(&disp[0])),
		lpszTitle:      uintptr(unsafe.Pointer(titlePtr)),
		ulFlags:        0x0001 | 0x0040, // BIF_RETURNONLYFSDIRS | BIF_NEWDIALOGSTYLE
		lpfn:           bffCallback,
	}
	pidl, _, _ := procSHBrowseForFolder.Call(uintptr(unsafe.Pointer(&bi)))
	if pidl == 0 {
		return "", true // cancelled
	}
	defer procCoTaskMemFree.Call(pidl)
	buf := make([]uint16, 4096)
	r, _, _ := procSHGetPathFromIDList.Call(pidl, uintptr(unsafe.Pointer(&buf[0])))
	if r == 0 {
		return "", true
	}
	return syscall.UTF16ToString(buf), false
}

func runHidden(name string, args ...string) (string, error) {
	cmd := exec.Command(name, args...)
	cmd.SysProcAttr = &syscall.SysProcAttr{HideWindow: true}
	out, err := cmd.CombinedOutput()
	return string(out), err
}

// --- remote access ---------------------------------------------------------
//
// The app owns one frpc child process. It is started hidden and reaped on
// exit, because an orphan would keep holding the subdomain on the relay after
// the server process is gone.

const frpRelayPort = 7000
const frpBaseDomain = "audiocove.space"

// The relay is run by Audiocove and pre-configured in every build, so a user
// only ever chooses a subdomain and a password. Both stay overridable in
// audiocove-config.json for anyone running their own relay.
//
// SECURITY: the token ships inside the executable, so anyone who receives a
// copy can read it and register further subdomains on the relay. That is
// acceptable for a trusted, invitation-only audience, but it means a
// subdomain is not identity: someone who extracts the token could claim
// another user's name and receive that person's visitors. Fixing this
// properly needs a per-user credential issued by a provisioning endpoint
// rather than a shared token in the binary. The request path is already
// isolated in tunnelService.Start so that swap is a local change.
const defaultRelayServer = "66.154.104.66"
const defaultRelayToken = "8b95a94193ee60e5c3945b83dea2aa99522cc50e8c32b4a9f637b320c5bd2ff6"

var appTemplate *template.Template

type tunnelService struct {
	mu      sync.Mutex
	cmd     *exec.Cmd
	sub     string
	started time.Time
	online  bool
	// takenName is set when the relay says this subdomain already belongs to
	// someone else. It is terminal: we stop frpc rather than let it retry,
	// and keep the message up until the host picks a different name.
	takenName bool
	lastError string
	logTail   string
}

var tunnel = &tunnelService{}

// frpcPath prefers the copy shipped beside the executable, then PATH.
func frpcPath() string {
	if exe, err := os.Executable(); err == nil {
		cand := filepath.Join(filepath.Dir(exe), "assets", "frpc.exe")
		if fi, err := os.Stat(cand); err == nil && !fi.IsDir() {
			return cand
		}
	}
	if p, err := exec.LookPath("frpc"); err == nil {
		return p
	}
	return ""
}

func renderFrpcConfig(server, token, sub string, port int) string {
	return fmt.Sprintf("serverAddr = %q\nserverPort = %d\nauth.token = %q\n\n[[proxies]]\nname = %q\ntype = \"http\"\nsubdomain = %q\nlocalIP = \"127.0.0.1\"\nlocalPort = %d\n",
		server, frpRelayPort, token, sub, sub, port)
}

func (t *tunnelService) aliveLocked() bool {
	return t.cmd != nil && t.cmd.ProcessState == nil
}

// reapOrphanFrpc kills any frpc left behind by an earlier run of this server.
// The deferred tunnel.Stop only fires on a clean exit, so a force quit, a
// crash or a hard restart leaves the child alive, and the survivor keeps
// holding the subdomain on the relay. The next attempt then fails saying the
// name is already taken, which is really the old process colliding with its
// own replacement and looks exactly like a stranger taking the name.
// Only frpc launched with our generated config is matched, so any unrelated
// frpc on the machine is left alone.
func reapOrphanFrpc() {
	dir := filepath.Join(os.TempDir(), "audiocove-frpc")
	if _, err := os.Stat(filepath.Join(dir, "frpc.toml")); err != nil {
		return
	}
	needle := strings.ReplaceAll(dir, "'", "''")
	ps := "$p = Get-CimInstance Win32_Process -Filter \"Name='frpc.exe'\" -ErrorAction SilentlyContinue | " +
		"Where-Object { $_.CommandLine -and $_.CommandLine -like '*" + needle + "*' }; " +
		"foreach ($x in $p) { Stop-Process -Id $x.ProcessId -Force -ErrorAction SilentlyContinue; Write-Output $x.ProcessId }"
	out, err := runHidden("powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-Command", ps)
	if err != nil {
		return
	}
	for _, pid := range strings.Fields(out) {
		log.Printf("reaped orphaned frpc pid %s, it was still holding the subdomain on the relay", pid)
	}
}

func (t *tunnelService) Start(server, token, sub string, port int) error {
	// A survivor from a previous run would make this fail on our own name.
	reapOrphanFrpc()
	t.mu.Lock()
	defer t.mu.Unlock()
	if t.aliveLocked() {
		return fmt.Errorf("tunnel is already running")
	}
	exe := frpcPath()
	if exe == "" {
		return fmt.Errorf("frpc.exe not found; put it in the assets folder next to audiocove-server.exe")
	}
	dir := filepath.Join(os.TempDir(), "audiocove-frpc")
	if err := os.MkdirAll(dir, 0700); err != nil {
		return err
	}
	cfgFile := filepath.Join(dir, "frpc.toml")
	// 0600: the file holds the relay token.
	if err := os.WriteFile(cfgFile, []byte(renderFrpcConfig(server, token, sub, port)), 0600); err != nil {
		return err
	}
	cmd := exec.Command(exe, "-c", cfgFile)
	cmd.SysProcAttr = &syscall.SysProcAttr{HideWindow: true}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return err
	}
	cmd.Stderr = cmd.Stdout
	if err := cmd.Start(); err != nil {
		return fmt.Errorf("could not launch frpc: %w", err)
	}
	t.cmd = cmd
	t.sub = sub
	t.started = time.Now()
	t.online = false
	t.takenName = false
	t.lastError = ""
	t.logTail = ""
	go t.watch(stdout)
	return nil
}

// watch reads frpc's log to decide when the proxy is genuinely online. The
// process can start and still fail auth, so "running" is not "online".
func (t *tunnelService) watch(r io.ReadCloser) {
	defer func() {
		_ = r.Close()
		// Reap the child here so Stop never has to double-Wait.
		var cmd *exec.Cmd
		t.mu.Lock()
		cmd = t.cmd
		t.cmd = nil
		t.online = false
		// Do not bury the "name is taken" message under a generic exit
		// note: we killed frpc on purpose to stop it retrying.
		if cmd != nil && cmd.ProcessState != nil && !t.takenName {
			t.lastError = "frpc exited: " + cmd.ProcessState.String()
		}
		t.mu.Unlock()
		if cmd != nil {
			_ = cmd.Wait()
		}
	}()
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		line := sc.Text()
		log.Printf("frpc: %s", line)
		low := strings.ToLower(line)
		t.mu.Lock()
		t.logTail = line
		switch {
		case strings.Contains(low, "start proxy success"):
			t.online = true
			t.takenName = false
			t.lastError = ""
		case strings.Contains(low, "router config conflict"),
			strings.Contains(low, "already exists"):
			// The relay already routes this subdomain to somebody else.
			// frpc would keep retrying every ~33s and would quietly take
			// the name over the moment the other person goes offline, which
			// would redirect their listeners to the wrong library with no
			// warning. Treat it as final: stop frpc and ask for a new name.
			t.online = false
			t.takenName = true
			t.lastError = "That name is already taken. Pick a different one, save it, then go online again."
			t.mu.Unlock()
			t.killFrpc()
			return
		case strings.Contains(low, "login to server success"):
			// Connected, but the subdomain is not serving yet.
		case strings.Contains(low, "authorization failed"),
			strings.Contains(low, "invalid token"),
			strings.Contains(low, "port not allowed"):
			t.online = false
			t.lastError = "relay refused the connection: " + line
		case strings.Contains(low, "error"):
			t.online = false
			t.lastError = line
		}
		t.mu.Unlock()
	}
}

// killFrpc stops the frpc child. It must not be called with t.mu held.
func (t *tunnelService) killFrpc() {
	t.mu.Lock()
	cmd := t.cmd
	t.mu.Unlock()
	if cmd == nil || cmd.Process == nil {
		return
	}
	if err := cmd.Process.Kill(); err != nil {
		log.Printf("frpc kill: %v", err)
	}
}

// Stop kills frpc. The watch goroutine reaps it and clears state.
func (t *tunnelService) Stop() {
	t.mu.Lock()
	cmd := t.cmd
	t.online = false
	t.mu.Unlock()
	if cmd == nil || cmd.Process == nil {
		return
	}
	if err := cmd.Process.Kill(); err != nil {
		log.Printf("frpc kill: %v", err)
	}
}

// clearFailureIfChanged drops a previous "name taken" verdict once the host
// picks a different name. The failure belongs to the old name, so leaving it
// in place keeps an unrelated error on screen and stops the new name from
// being tried.
func (t *tunnelService) clearFailureIfChanged(sub string) {
	t.mu.Lock()
	defer t.mu.Unlock()
	if t.sub != sub {
		t.takenName = false
		t.lastError = ""
		t.logTail = ""
	}
}

func (t *tunnelService) Status() map[string]any {
	t.mu.Lock()
	defer t.mu.Unlock()
	running := t.aliveLocked()
	up := ""
	if running && !t.started.IsZero() {
		up = time.Since(t.started).Truncate(time.Second).String()
	}
	public := ""
	if running && t.sub != "" {
		public = "https://" + t.sub + "." + frpBaseDomain
	}
	return map[string]any{
		"running":   running,
		"online":    t.online,
		"subdomain": t.sub,
		"url":       public,
		"uptime":    up,
		"error":     t.lastError,
		"nameTaken": t.takenName,
		"log":       t.logTail,
	}
}

// --- share password --------------------------------------------------------
//
// One password guards everything reachable from the internet: the page, the
// song list, artwork, lyrics and the audio stream itself. The server's own
// machine and the household LAN are exempt, so the TV and phones are not
// asked every time.

const sessionCookie = "ac_session"
const sessionTTL = 30 * 24 * time.Hour

var (
	sessionMu sync.Mutex
	sessions  = map[string]time.Time{} // sha256(token) -> expiry
)

// requiresPassword reports whether a request arrived from outside the house.
// Through the relay, frpc connects from loopback, so the forwarding headers
// nginx adds are the only trustworthy signal that this is an internet
// visitor. A desktop or LAN request has none, and a private source IP.
func requiresPassword(r *http.Request) bool {
	if r.Header.Get("X-Forwarded-For") != "" || r.Header.Get("X-Forwarded-Proto") != "" || r.Header.Get("X-Real-IP") != "" {
		return true
	}
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	ip := net.ParseIP(strings.TrimSpace(host))
	if ip == nil {
		return true // unknown source: treat as remote
	}
	return !ip.IsLoopback() && !privateIP(ip)
}

func requestIP(r *http.Request) string {
	if xff := r.Header.Get("X-Forwarded-For"); xff != "" {
		if i := strings.IndexByte(xff, ','); i > 0 {
			xff = xff[:i]
		}
		if ip := net.ParseIP(strings.TrimSpace(xff)); ip != nil {
			return ip.String()
		}
	}
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	return host
}

func hashToken(tok string) string {
	sum := sha256.Sum256([]byte(tok))
	return hex.EncodeToString(sum[:])
}

func newSession() (string, error) {
	raw := make([]byte, 32)
	if _, err := rand.Read(raw); err != nil {
		return "", err
	}
	tok := base64.RawURLEncoding.EncodeToString(raw)
	sessionMu.Lock()
	sessions[hashToken(tok)] = time.Now().Add(sessionTTL)
	sessionMu.Unlock()
	return tok, nil
}

func validSession(tok string) bool {
	if tok == "" {
		return false
	}
	h := hashToken(tok)
	sessionMu.Lock()
	defer sessionMu.Unlock()
	exp, ok := sessions[h]
	if !ok {
		return false
	}
	if time.Now().After(exp) {
		delete(sessions, h)
		return false
	}
	sessions[h] = time.Now().Add(sessionTTL) // sliding expiry
	return true
}

func dropSession(tok string) {
	if tok == "" {
		return
	}
	sessionMu.Lock()
	delete(sessions, hashToken(tok))
	sessionMu.Unlock()
}

// failed logins are counted per source so the password cannot be ground down.
var (
	failMu    sync.Mutex
	failures  = map[string]*failRecord{}
	lockAfter = 5
)

type failRecord struct {
	count int
	until time.Time
}

func authLockedOut(ip string) bool {
	failMu.Lock()
	defer failMu.Unlock()
	rec, ok := failures[ip]
	if !ok {
		return false
	}
	if rec.until.IsZero() {
		return false
	}
	if time.Now().After(rec.until) {
		rec.count, rec.until = 0, time.Time{}
		return false
	}
	return true
}

func authRecordFailure(ip string) {
	failMu.Lock()
	defer failMu.Unlock()
	rec, ok := failures[ip]
	if !ok {
		rec = &failRecord{}
		failures[ip] = rec
	}
	rec.count++
	if rec.count >= lockAfter {
		// 5s, 10s, 20s ... capped at 5 minutes.
		d := 5 * time.Second << (rec.count - lockAfter)
		if d > 5*time.Minute {
			d = 5 * time.Minute
		}
		rec.until = time.Now().Add(d)
	}
}

func authClearFailures(ip string) {
	failMu.Lock()
	delete(failures, ip)
	failMu.Unlock()
}

// isSecureRequest decides whether to mark the session cookie Secure.
//
// The app is only reachable through the relay, and frp overwrites
// X-Forwarded-Proto with "http" (it sees the plain-HTTP hop from nginx to
// frpc), so the visitor's real scheme cannot be recovered from that header.
// Anything arriving with forwarding headers therefore came in through
// nginx, which only ever terminates TLS for this site, so it is treated as
// HTTPS. If the relay is ever exposed without TLS, this assumption must be
// revisited along with it.
func isSecureRequest(r *http.Request) bool {
	if r.TLS != nil {
		return true
	}
	if strings.EqualFold(r.Header.Get("X-Forwarded-Proto"), "https") {
		return true
	}
	// A header owned by nginx rather than frp, if it is ever configured.
	if strings.EqualFold(r.Header.Get("X-Forwarded-Proto-Original"), "https") {
		return true
	}
	return r.Header.Get("X-Forwarded-For") != "" || r.Header.Get("X-Real-IP") != ""
}

// authMiddleware guards the library for internet visitors. It runs outside the
// isLocal checks, so admin routes stay local-only and content stays gated.
// The password screen is styled like the rest of the app and shows the
// icon, so the brand assets have to load before anyone has unlocked
// anything. They are static images and expose no library data.
func isBrandAsset(p string) bool {
	switch p {
	case "/favicon.ico", "/favicon.svg", "/manifest.json":
		return true
	}
	return strings.HasPrefix(p, "/apple-touch-icon")
}

func authMiddleware(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		snap := cfgSnapshot()
		if snap.SharePassword == "" || !requiresPassword(r) {
			next.ServeHTTP(w, r)
			return
		}
		switch r.URL.Path {
		case "/api/auth/login", "/api/auth/logout", "/api/auth/state":
			next.ServeHTTP(w, r)
			return
		}
		if isBrandAsset(r.URL.Path) {
			next.ServeHTTP(w, r)
			return
		}
		if c, err := r.Cookie(sessionCookie); err == nil && validSession(c.Value) {
			next.ServeHTTP(w, r)
			return
		}
		// The SPA knows how to show a login screen, so hand it the shell and
		// let the page ask for the password.
		if r.URL.Path == "/" && strings.Contains(r.Header.Get("Accept"), "text/html") {
			w.Header().Set("Content-Type", "text/html; charset=utf-8")
			w.WriteHeader(http.StatusUnauthorized)
			if err := appTemplate.Execute(w, nil); err != nil {
				log.Printf("template: %v", err)
			}
			return
		}
		w.Header().Set("WWW-Authenticate", `Session realm="Audiocove"`)
		http.Error(w, "password required", http.StatusUnauthorized)
	})
}

func firewallStatus(port string) string {
	out, err := runHidden("netsh", "advfirewall", "firewall", "show", "rule", "name=all", "dir=in")
	if err != nil {
		return "unknown"
	}
	blocks := strings.Split(out, "Rule Name:")
	want := "LocalPort:  " + port
	for i := 1; i < len(blocks); i++ {
		if strings.Contains(blocks[i], want) && strings.Contains(blocks[i], "Action:  Allow") {
			return "allowed"
		}
	}
	if exe, err := os.Executable(); err == nil && hasProgramRule(exe) {
		return "allowed"
	}
	return "missing"
}

func hasProgramRule(exe string) bool {
	out, err := runHidden("netsh", "advfirewall", "firewall", "show", "rule", `name="Audiocove"`, "verbose")
	if err != nil {
		return false
	}
	low := strings.ToLower(out)
	return strings.Contains(low, "program:") && strings.Contains(low, strings.ToLower(exe)) && strings.Contains(low, "action:  allow")
}

func ensureFirewallRule() {
	exe, err := os.Executable()
	if err != nil || exe == "" {
		return
	}
	if hasProgramRule(exe) {
		return
	}
	_, _ = runHidden("netsh", "advfirewall", "firewall", "delete", "rule", `name="Audiocove"`)
	if _, err := runHidden("netsh", "advfirewall", "firewall", "add", "rule", `name="Audiocove"`, "dir=in", "action=allow", `program="`+exe+`"`, "profile=any", "enable=yes"); err != nil {
		log.Println("Could not add the firewall rule automatically (needs administrator). Other devices may not be able to connect until you run the server as administrator once or allow it in Windows Firewall.")
	} else {
		log.Println("Audiocove is allowed through the Windows firewall (program: " + exe + "), any port, any network.")
	}
}

func (l *Library) getDir() string {
	l.mu.RLock()
	defer l.mu.RUnlock()
	return l.dir
}

func (l *Library) state() (time.Time, int) {
	l.mu.RLock()
	defer l.mu.RUnlock()
	return l.stamp, l.fileCount
}

func (l *Library) rescanDir(dir string) error {
	l.scanMu.Lock()
	defer l.scanMu.Unlock()
	l.mu.Lock()
	l.dir = dir
	l.metadata = make(map[string]TrackMeta)
	l.covers = &coverCache{items: make(map[string]cachedCover)}
	l.tracks = nil
	l.scanned = false
	l.mu.Unlock()
	return l.scan()
}

func availablePort(from int) (net.Listener, string, error) {
	for port := from; port < from+20; port++ {
		addr := ":" + strconv.Itoa(port)
		ln, err := net.Listen("tcp", addr)
		if err == nil {
			return ln, strconv.Itoa(port), nil
		}
	}
	return nil, "", fmt.Errorf("no free port available")
}

func openBrowser(u string) {
	if err := exec.Command("rundll32", "url.dll,FileProtocolHandler", u).Start(); err != nil {
		_ = exec.Command("explorer", u).Start()
	}
}

var (
	instanceMutex syscall.Handle
)

const singleInstanceMutexName = `Local\Audiocove_SingleInstance`

// errorAlreadyExists is ERROR_ALREADY_EXISTS (183), returned by CreateMutexW
// when a mutex with the same name already exists.
const errorAlreadyExists = syscall.Errno(183)

// anotherInstanceRunning reports whether another instance of this server is
// already running. It creates a named mutex; if the mutex already exists, it
// returns true. The mutex handle is kept in instanceMutex so the OS releases
// it on process exit.
func anotherInstanceRunning() bool {
	name, err := syscall.UTF16PtrFromString(singleInstanceMutexName)
	if err != nil {
		return false
	}
	h, _, lastErr := procCreateMutexW.Call(0, 0, uintptr(unsafe.Pointer(name)))
	if h == 0 {
		log.Printf("could not create single-instance mutex: %v", lastErr)
		return false
	}
	instanceMutex = syscall.Handle(h)
	e, ok := lastErr.(syscall.Errno)
	return ok && e == errorAlreadyExists
}

// findRunningServerURL probes cfgPort and the ports after it (matching the
// server's availablePort range) for a live instance of this app, and returns
// the URL of the running server. Falls back to localhost:cfgPort.
func findRunningServerURL(cfgPort int) string {
	client := &http.Client{Timeout: 800 * time.Millisecond}
	for p := cfgPort; p < cfgPort+20; p++ {
		u := "http://localhost:" + strconv.Itoa(p) + "/"
		resp, err := client.Get(u)
		if err != nil {
			continue
		}
		body, _ := io.ReadAll(io.LimitReader(resp.Body, 1024))
		resp.Body.Close()
		if strings.Contains(string(body), "Audiocove") {
			return u
		}
	}
	return "http://localhost:" + strconv.Itoa(cfgPort) + "/"
}

// notifyAlreadyRunning serves a themed stub page on a loopback port telling the
// user the server is already running, opens it in the browser, then exits.
func notifyAlreadyRunning(serverURL, name string) {
	page := strings.ReplaceAll(alreadyRunningPage, "__URL__", xmlEscape(serverURL))
	page = strings.ReplaceAll(page, "__NAME__", xmlEscape(name))

	mux := http.NewServeMux()
	served := make(chan struct{}, 1)
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_, _ = io.WriteString(w, page)
		select {
		case served <- struct{}{}:
		default:
		}
	})
	mux.HandleFunc("/favicon.ico", serveFavicon)
	mux.HandleFunc("/apple-touch-icon.png", serveAppleTouchIcon)

	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		log.Printf("could not start already-running notice: %v", err)
		return
	}
	srv := &http.Server{Handler: mux, ReadHeaderTimeout: 5 * time.Second}
	go func() { _ = srv.Serve(ln) }()
	openBrowser("http://" + ln.Addr().String() + "/")
	select {
	case <-served:
		time.Sleep(6 * time.Second)
	case <-time.After(15 * time.Second):
	}
	_ = srv.Close()
}

const alreadyRunningPage = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Audiocove - Already running</title>
<link rel="icon" href="/favicon.ico" type="image/png">
<link rel="apple-touch-icon" href="/apple-touch-icon.png">
<meta name="theme-color" content="#0c0d10">
<style>
:root{--bg:#0c0d10;--bg-2:#15161b;--panel:#1a1c22;--border:rgba(255,255,255,.08);--text:#ececf2;--text-dim:#a2a3b0;--text-faint:#696a78;--accent:#10b981;--accent-2:#34d399;--on-accent:#052e21;--shadow:0 12px 34px rgba(0,0,0,.5)}
*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent}
html,body{height:100%}
body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif;background:var(--bg);color:var(--text-dim);display:flex;align-items:center;justify-content:center;padding:20px}
.card{width:100%;max-width:430px;padding:44px 34px;text-align:center;background:var(--panel);border:1px solid var(--border);border-radius:16px;box-shadow:var(--shadow)}
.logo{width:64px;height:64px;margin:0 auto 18px}
.logo img{width:64px;height:64px;border-radius:16px;object-fit:cover;display:block}
h1{color:var(--text);font-size:20px;font-weight:800;margin-bottom:10px}
p{font-size:13.5px;line-height:1.7;margin-bottom:6px}
.addr{display:inline-block;margin:14px 0 22px;padding:10px 16px;background:var(--bg-2);border:1px solid var(--border);border-radius:12px;color:var(--text);font-weight:600;font-size:14px;word-break:break-all}
.btn{display:inline-block;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);border:none;padding:13px 30px;border-radius:999px;font-weight:700;font-size:14px;cursor:pointer;text-decoration:none;transition:filter .15s,transform .12s}
.btn:hover{filter:brightness(1.1)}
.note{margin-top:16px;font-size:11.5px;color:var(--text-faint)}
</style>
</head>
<body>
<div class="card">
  <div class="logo"><img src="/favicon.ico" alt=""></div>
  <h1>__NAME__ is already running</h1>
  <p>Your music server is up and listening on this machine.</p>
  <div><span class="addr">__URL__</span></div>
  <a class="btn" href="__URL__">Open the server</a>
  <div class="note">This window closes by itself in a few seconds.</div>
</div>
</body>
</html>
`

func xmlEscape(s string) string {
	return strings.NewReplacer("&", "&amp;", "<", "&lt;", ">", "&gt;", `"`, "&quot;").Replace(s)
}

func utf16LEBytes(s string) []byte {
	u := utf16.Encode([]rune(s))
	b := make([]byte, 0, len(u)*2)
	for _, c := range u {
		b = append(b, byte(c), byte(c>>8))
	}
	return b
}

const toastTemplate = `[Windows.UI.Notifications.ToastNotificationManager,Windows.UI.Notifications,ContentType=WindowsRuntime]|Out-Null
[Windows.UI.Notifications.ToastNotification,Windows.UI.Notifications,ContentType=WindowsRuntime]|Out-Null
[Windows.Data.Xml.Dom.XmlDocument,Windows.Data.Xml.Dom.XmlDocument,ContentType=WindowsRuntime]|Out-Null
$ErrorActionPreference='SilentlyContinue'
$xml=@'
<toast activationType="protocol" launch="URL">
  <visual><binding template="ToastGeneric"><text>TITLE</text><text>BODY</text></binding></visual>
  <actions><action activationType="protocol" content="Open player" arguments="URL"/></actions>
</toast>
'@
$doc=New-Object Windows.Data.Xml.Dom.XmlDocument
$doc.LoadXml($xml)
$t=New-Object Windows.UI.Notifications.ToastNotification($doc)
[Windows.UI.Notifications.ToastNotificationManager]::CreateToastNotifier("Audiocove").Show($t)
`

func winToast(title, body, url string) {
	script := toastTemplate
	script = strings.ReplaceAll(script, "TITLE", xmlEscape(title))
	script = strings.ReplaceAll(script, "BODY", xmlEscape(body))
	script = strings.ReplaceAll(script, "URL", xmlEscape(url))
	enc := base64.StdEncoding.EncodeToString(utf16LEBytes(script))
	// -WindowStyle Hidden alone still lets a console window flash before the
	// flag is applied, so ask the OS not to create one at all.
	psCmd := exec.Command("powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-WindowStyle", "Hidden", "-EncodedCommand", enc)
	psCmd.SysProcAttr = &syscall.SysProcAttr{HideWindow: true}
	_ = psCmd.Start()
}

func notifyStartup(name, appURL string, lan []string) {
	addrs := appURL
	if len(lan) > 0 {
		extra := make([]string, 0, len(lan))
		for _, u := range lan {
			if u != appURL {
				extra = append(extra, u)
			}
		}
		if len(extra) > 0 {
			addrs += "\n" + strings.Join(extra[:min(2, len(extra))], "\n")
		}
	}
	winToast(name, "The music server is running:\n"+addrs, appURL)
}

func keepSystemAwake() {
	proc := syscall.NewLazyDLL("kernel32.dll").NewProc("SetThreadExecutionState")
	proc.Call(0x80000001)
}

func faviconPath() string {
	if exe, err := os.Executable(); err == nil {
		return filepath.Join(filepath.Dir(exe), "assets", "favicon.png")
	}
	return "assets/favicon.png"
}

func appleTouchIconPath() string {
	if exe, err := os.Executable(); err == nil {
		return filepath.Join(filepath.Dir(exe), "assets", "apple-touch-icon.png")
	}
	return "assets/apple-touch-icon.png"
}

func serveFavicon(w http.ResponseWriter, r *http.Request) {
	png, err := os.ReadFile(faviconPath())
	if err != nil {
		http.NotFound(w, r)
		return
	}
	w.Header().Set("Content-Type", "image/png")
	w.Header().Set("Content-Length", strconv.Itoa(len(png)))
	w.Header().Set("Cache-Control", "public, max-age=86400")
	w.Write(png)
}

func serveAppleTouchIcon(w http.ResponseWriter, r *http.Request) {
	png, err := os.ReadFile(appleTouchIconPath())
	if err != nil {
		png, err = os.ReadFile(faviconPath())
		if err != nil {
			http.NotFound(w, r)
			return
		}
	}
	w.Header().Set("Content-Type", "image/png")
	w.Header().Set("Content-Length", strconv.Itoa(len(png)))
	w.Header().Set("Cache-Control", "public, max-age=86400")
	w.Write(png)
}

func serveManifest(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Content-Type", "application/manifest+json; charset=utf-8")
	w.Header().Set("Cache-Control", "public, max-age=86400")
	const manifest = `{"name":"Audiocove","short_name":"Audiocove","start_url":"/","display":"standalone","background_color":"#0c0d10","theme_color":"#0c0d10","icons":[{"src":"/favicon.ico","sizes":"160x160","type":"image/png"},{"src":"/apple-touch-icon.png","sizes":"180x180","type":"image/png"}]}`
	w.Write([]byte(manifest))
}

type partyConn struct {
	send chan []byte
}

type partyState struct {
	mu      sync.Mutex
	active  bool
	owner   *partyConn
	trackID string
	pos     float64
	dur     float64
	playing bool
	posAt   time.Time
	conns   map[*partyConn]bool
}

var party = &partyState{conns: make(map[*partyConn]bool)}

var (
	connMu   sync.Mutex
	connLast = map[string]int64{}
)

var (
	libRevMu sync.Mutex
	libRev   int64
)

func startLibraryWatcher(lib *Library) {
	prevStamp, prevN := lib.state()
	prev := lib.idSet()
	go func() {
		for {
			time.Sleep(5 * time.Second)
			_ = lib.refreshIfNeeded()
			stamp, n := lib.state()
			if !stamp.Equal(prevStamp) || n != prevN {
				added, removed := diffTracks(prev, lib)
				newsRecord(added, removed)
				prev = lib.idSet()
				prevStamp, prevN = stamp, n
			}
		}
	}()
}

func (l *Library) idSet() map[string]bool {
	s := map[string]bool{}
	for _, t := range l.getTracks() {
		s[t.ID] = true
	}
	return s
}

func diffTracks(prev map[string]bool, lib *Library) (added []Track, removed int) {
	cur := lib.getTracks()
	curIDs := map[string]bool{}
	for _, t := range cur {
		curIDs[t.ID] = true
		if !prev[t.ID] {
			added = append(added, t)
		}
	}
	for id := range prev {
		if !curIDs[id] {
			removed++
		}
	}
	return
}

var (
	newsMu      sync.Mutex
	newsList    []Track
	newsRev     int64
	newsRemoved int
)

var (
	pushMu sync.Mutex
	pushCf = map[chan []byte]bool{}
)

func pushBroadcast(v map[string]any) {
	b, _ := json.Marshal(v)
	msg := append([]byte("data: "), append(b, '\n', '\n')...)
	pushMu.Lock()
	for c := range pushCf {
		select {
		case c <- msg:
		default:
		}
	}
	pushMu.Unlock()
}

func newsRecord(added []Track, removed int) {
	newsMu.Lock()
	defer newsMu.Unlock()
	newsRev++
	if len(added) > 0 {
		newsList = append(newsList, added...)
		if len(newsList) > 60 {
			newsList = newsList[len(newsList)-60:]
		}
	}
	newsRemoved = removed
}

func connCount() int {
	connMu.Lock()
	defer connMu.Unlock()
	now := time.Now().Unix()
	for k, v := range connLast {
		if now-v > 70 {
			delete(connLast, k)
		}
	}
	return len(connLast)
}

func partyEventLocked() []byte {
	listeners := 0
	for c := range party.conns {
		if c != party.owner {
			listeners++
		}
	}
	est := party.pos
	if party.playing {
		est += time.Since(party.posAt).Seconds()
	}
	ev := map[string]any{"active": party.active, "track": party.trackID, "pos": est, "playing": party.playing, "dur": party.dur, "listeners": listeners}
	b, _ := json.Marshal(ev)
	return append([]byte("data: "), append(b, '\n', '\n')...)
}

func partySend(c *partyConn, ev []byte) {
	select {
	case c.send <- ev:
	default:
	}
}

func partyBroadcast() {
	party.mu.Lock()
	defer party.mu.Unlock()
	ev := partyEventLocked()
	for c := range party.conns {
		partySend(c, ev)
	}
}

func servePartyStream(w http.ResponseWriter, r *http.Request) {
	fl, ok := w.(http.Flusher)
	if !ok {
		http.Error(w, "streaming unsupported", http.StatusInternalServerError)
		return
	}
	c := &partyConn{send: make(chan []byte, 8)}
	party.mu.Lock()
	party.conns[c] = true
	if party.active && party.owner == nil && isLocal(r) {
		party.owner = c
	}
	ev := partyEventLocked()
	party.mu.Unlock()
	w.Header().Set("Content-Type", "text/event-stream")
	w.Header().Set("Cache-Control", "no-cache, no-transform")
	w.Header().Set("Connection", "keep-alive")
	w.Header().Set("X-Accel-Buffering", "no")
	_, _ = fmt.Fprint(w, "retry: 2000\n\n")
	fl.Flush()
	_, _ = fmt.Fprint(w, string(ev))
	fl.Flush()
	heartbeat := time.NewTicker(15 * time.Second)
	defer heartbeat.Stop()
	defer func() {
		heartbeat.Stop()
		party.mu.Lock()
		delete(party.conns, c)
		if party.owner == c {
			party.active = false
			party.owner = nil
			party.playing = false
			ev2 := partyEventLocked()
			for cc := range party.conns {
				partySend(cc, ev2)
			}
		}
		party.mu.Unlock()
	}()
	for {
		select {
		case <-r.Context().Done():
			return
		case msg := <-c.send:
			if _, err := fmt.Fprint(w, string(msg)); err != nil {
				return
			}
			fl.Flush()
		case <-heartbeat.C:
			if _, err := fmt.Fprint(w, ": ping\n\n"); err != nil {
				return
			}
			fl.Flush()
		}
	}
}

// A listen party now runs until the host stops it. It used to end by itself
// after five minutes with nobody listening, which meant a host who set a
// party going and stepped away came back to a silently finished party.

func partySnapshot() map[string]any {
	party.mu.Lock()
	defer party.mu.Unlock()
	listeners := 0
	for c := range party.conns {
		if c != party.owner {
			listeners++
		}
	}
	est := party.pos
	if party.playing {
		est += time.Since(party.posAt).Seconds()
	}
	return map[string]any{"active": party.active, "track": party.trackID, "pos": est, "playing": party.playing, "dur": party.dur, "listeners": listeners}
}

type rollingLog struct {
	mu    sync.Mutex
	f     *os.File
	path  string
	limit int
	lines []string
}

func newRollingLog(path string, limit int) (*rollingLog, error) {
	r := &rollingLog{path: path, limit: limit}
	if data, err := os.ReadFile(path); err == nil {
		for _, ln := range strings.Split(strings.TrimRight(string(data), "\r\n"), "\n") {
			if ln != "" {
				r.lines = append(r.lines, ln)
			}
		}
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644)
	if err != nil {
		return nil, err
	}
	r.f = f
	if len(r.lines) > limit {
		r.rewrite()
	}
	return r, nil
}

func (r *rollingLog) Write(p []byte) (int, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	for _, ln := range strings.Split(strings.TrimRight(string(p), "\r\n"), "\n") {
		if ln != "" {
			r.lines = append(r.lines, ln)
		}
	}
	if len(r.lines) > r.limit {
		r.lines = r.lines[len(r.lines)-r.limit:]
		r.rewrite()
	}
	return r.f.Write(p)
}

func (r *rollingLog) rewrite() {
	_ = r.f.Close()
	_ = os.WriteFile(r.path+".tmp", []byte(strings.Join(r.lines, "\n")+"\n"), 0644)
	_ = os.Rename(r.path+".tmp", r.path)
	if f, err := os.OpenFile(r.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644); err == nil {
		r.f = f
	}
}

func (r *rollingLog) clear() {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.lines = nil
	_ = r.f.Close()
	_ = os.WriteFile(r.path, []byte{}, 0644)
	if f, err := os.OpenFile(r.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644); err == nil {
		r.f = f
	}
}

func (r *rollingLog) Close() error {
	r.mu.Lock()
	defer r.mu.Unlock()
	return r.f.Close()
}

func main() {
	noOpen := false
	restarted := false
	for _, a := range os.Args[1:] {
		if a == "-noopen" {
			noOpen = true
		}
		if a == "-restarted" {
			restarted = true
		}
	}
	logPath := filepath.Join(filepath.Dir(configPath()), "audiocove-server.log")
	var logW *rollingLog
	if w, err := newRollingLog(logPath, 500); err == nil {
		logW = w
		log.SetOutput(w)
		defer w.Close()
	} else {
		if f, err := os.OpenFile(logPath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644); err == nil {
			log.SetOutput(f)
			defer f.Close()
		}
	}

	ensureFirewallRule()
	keepSystemAwake()

	// Every exit path below funnels through the end of main, so this is the
	// one place that reliably reaps frpc. Without it a hard quit would leave
	// an orphan holding the subdomain on the relay.
	defer tunnel.Stop()
	// A hard quit, crash or forced restart skips that defer, so clear any
	// survivor from a previous run before it can hold the name hostage.
	reapOrphanFrpc()

	cfgMu.Lock()
	cfg = loadConfig()
	cfgMu.Unlock()
	before := cfg
	if cfg.Name == "" {
		cfg.Name = "Audiocove"
	}
	if cfg.Port == 0 {
		cfg.Port = 8085
	}
	musicDir := cfg.MusicDir
	if musicDir == "" {
		musicDir = "./music"
	}
	if err := os.MkdirAll(musicDir, 0755); err != nil {
		log.Fatal(err)
	}
	musicDir, _ = filepath.Abs(musicDir)
	if musicDir != cfg.MusicDir {
		cfg.MusicDir = musicDir
	}
	if cfg != before {
		saveConfig()
	}

	// Sharing is deliberately never resumed here. A server that comes back
	// up stays private until the owner presses "Go online" again, so a crash,
	// a restart or a relaunch can never silently re-expose the library.

	if !restarted && anotherInstanceRunning() {
		log.Printf("another instance is already running; showing notice instead of starting a second server")
		notifyAlreadyRunning(findRunningServerURL(cfg.Port), cfg.Name)
		return
	}
	library := newLibrary(musicDir)
	if err := library.scan(); err != nil {
		log.Printf("initial library scan: %v", err)
	}
	startLibraryWatcher(library)

	appTemplate = template.Must(template.New("app").Parse(appHTML))
	mux := http.NewServeMux()

	mux.HandleFunc("/audio/", func(w http.ResponseWriter, r *http.Request) {
		rel := strings.TrimPrefix(r.URL.Path, "/audio/")
		full, err := validTrackPath(library.getDir(), rel)
		if err != nil {
			http.NotFound(w, r)
			return
		}
		http.ServeFile(w, r, full)
	})

	mux.HandleFunc("/api/songs", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if err := library.refreshIfNeeded(); err != nil {
			http.Error(w, "Unable to scan music library", http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(library.getTracks())
	})

	mux.HandleFunc("/api/scancheck", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		libRevMu.Lock()
		rv := libRev
		libRevMu.Unlock()
		newsMu.Lock()
		nv := newsRev
		newsMu.Unlock()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"rev": rv, "news": nv})
	})

	mux.HandleFunc("/api/news", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		newsMu.Lock()
		defer newsMu.Unlock()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"rev": newsRev, "adds": newsList, "removed": newsRemoved})
	})

	mux.HandleFunc("/api/cover", func(w http.ResponseWriter, r *http.Request) {
		rel := r.URL.Query().Get("path")
		full, err := validTrackPath(library.getDir(), rel)
		if err != nil {
			http.NotFound(w, r)
			return
		}
		cover, ok := library.getCover(trackIDFromFull(library.getDir(), full), full)
		if !ok {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("Content-Type", cover.mime)
		w.Header().Set("Cache-Control", "public, max-age=86400")
		_, _ = w.Write(cover.data)
	})

	mux.HandleFunc("/api/dlstatus", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"allow": cfg.AllowDownloads, "host": isLocal(r)})
	})

	mux.HandleFunc("/api/download", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !cfg.AllowDownloads {
			http.Error(w, "Downloads are disabled by the server", http.StatusForbidden)
			return
		}
		rel := r.URL.Query().Get("path")
		full, err := validTrackPath(library.getDir(), rel)
		if err != nil {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("Content-Disposition", "attachment; filename="+strconv.Quote(filepath.Base(full)))
		w.Header().Set("Content-Type", "application/octet-stream")
		http.ServeFile(w, r, full)
	})

	mux.HandleFunc("/api/lyrics", func(w http.ResponseWriter, r *http.Request) {
		rel := r.URL.Query().Get("path")
		full, err := validTrackPath(library.getDir(), rel)
		if err != nil {
			http.NotFound(w, r)
			return
		}
		id := trackIDFromFull(library.getDir(), full)
		id3, ok := library.getMetadata(id)
		if !ok {
			id3 = readTags(full)
		}
		lyrics := id3.Lyrics
		synced := false
		source := "file"
		if strings.TrimSpace(lyrics) == "" {
			lyrics, synced = fetchOnlineLyrics(id3)
			if strings.TrimSpace(lyrics) != "" {
				source = "lrclib"
			}
		} else if lyricStampRe.MatchString(lyrics) {
			lyrics = stripLyricTimestamps(lyrics)
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"text": lyrics, "synced": synced, "source": source})
	})

	mux.HandleFunc("/api/log", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		w.Header().Set("Cache-Control", "no-store")
		switch r.Method {
		case http.MethodGet:
			n := 500
			if v, err := strconv.Atoi(r.URL.Query().Get("lines")); err == nil && v > 0 && v <= 5000 {
				n = v
			}
			content, err := os.ReadFile(logPath)
			if err != nil {
				http.Error(w, "Cannot read the log: "+err.Error(), http.StatusInternalServerError)
				return
			}
			all := strings.Split(strings.TrimRight(string(content), "\r\n"), "\n")
			start := 0
			if len(all) > n {
				start = len(all) - n
			}
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			_ = json.NewEncoder(w).Encode(map[string]any{"lines": all[start:], "total": len(all)})
		case http.MethodDelete:
			if logW != nil {
				logW.clear()
			} else if f, err := os.OpenFile(logPath, os.O_WRONLY|os.O_TRUNC, 0644); err == nil {
				_ = f.Close()
			}
			log.Printf("Log cleared from the web UI")
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
		default:
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		}
	})

	mux.HandleFunc("/api/config", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		switch r.Method {
		case http.MethodGet:
			snap := cfgSnapshot()
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			_ = json.NewEncoder(w).Encode(map[string]any{"musicDir": library.getDir(), "name": snap.Name, "port": snap.Port, "stopOnClose": snap.StopOnClose, "allowDownloads": snap.AllowDownloads, "connections": connCount()})
		case http.MethodPut:
			var req struct {
				MusicDir       string `json:"musicDir"`
				Name           string `json:"name"`
				Port           int    `json:"port"`
				StopOnClose    *bool  `json:"stopOnClose"`
				AllowDownloads *bool  `json:"allowDownloads"`
			}
			if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
				http.Error(w, "bad request", http.StatusBadRequest)
				return
			}
			dir := strings.TrimSpace(req.MusicDir)
			if dir == "" {
				http.Error(w, "empty path", http.StatusBadRequest)
				return
			}
			abs, err := filepath.Abs(dir)
			if err != nil {
				http.Error(w, "invalid path", http.StatusBadRequest)
				return
			}
			if info, statErr := os.Stat(abs); statErr != nil || !info.IsDir() {
				if mkErr := os.MkdirAll(abs, 0755); mkErr != nil {
					http.Error(w, "cannot create folder", http.StatusBadRequest)
					return
				}
			}
			cfgMu.Lock()
			if name := strings.TrimSpace(req.Name); name != "" {
				cfg.Name = name
			}
			if req.Port > 0 && req.Port <= 65535 {
				cfg.Port = req.Port
			}
			if req.StopOnClose != nil {
				cfg.StopOnClose = *req.StopOnClose
			}
			if req.AllowDownloads != nil {
				cfg.AllowDownloads = *req.AllowDownloads
			}
			cfg.MusicDir = abs
			snap := cfg
			cfgMu.Unlock()

			go func() {
				if err := library.rescanDir(abs); err != nil {
					log.Printf("rescan after settings save: %v", err)
				}
			}()
			saveConfig()
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			_ = json.NewEncoder(w).Encode(map[string]any{"musicDir": snap.MusicDir, "name": snap.Name, "port": snap.Port, "stopOnClose": snap.StopOnClose, "allowDownloads": snap.AllowDownloads, "trackCount": len(library.getTracks())})
		default:
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		}
	})

	mux.HandleFunc("/favicon.svg", serveFavicon)
	mux.HandleFunc("/favicon.ico", serveFavicon)
	mux.HandleFunc("/apple-touch-icon.png", serveAppleTouchIcon)
	mux.HandleFunc("/apple-touch-icon-precomposed.png", serveAppleTouchIcon)
	mux.HandleFunc("/apple-touch-icon-120x120.png", serveAppleTouchIcon)
	mux.HandleFunc("/apple-touch-icon-120x120-precomposed.png", serveAppleTouchIcon)
	mux.HandleFunc("/apple-touch-icon-180x180.png", serveAppleTouchIcon)
	mux.HandleFunc("/manifest.json", serveManifest)

	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/" {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		if err := appTemplate.Execute(w, nil); err != nil {
			log.Printf("template: %v", err)
		}
	})

	var (
		keepaliveMu   sync.Mutex
		lastKeepalive = time.Now()
		keepaliveSeen bool
		port          string
	)

	mux.HandleFunc("/api/network", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		lan := lanURLs(port)
		candidate := false
		for _, u := range lan {
			host := strings.SplitN(strings.TrimPrefix(u, "http://"), ":", 2)[0]
			if privateIP(net.ParseIP(host)) {
				candidate = true
				break
			}
		}
		urls := append([]string{"http://localhost:" + port}, lan...)
		_ = json.NewEncoder(w).Encode(map[string]any{
			"port":            port,
			"appUrl":          "http://localhost:" + port,
			"lan":             lan,
			"urls":            urls,
			"firewallAllowed": firewallStatus(port) == "allowed",
			"lanCandidate":    candidate,
			"listening":       "all",
		})
	})

	mux.HandleFunc("/api/firewalladd", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		rule := "Audiocove"
		_, err := runHidden("netsh", "advfirewall", "firewall", "add", "rule", "name="+rule, "dir=in", "action=allow", "protocol=TCP", "localport="+port)
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		if err != nil {
			_ = json.NewEncoder(w).Encode(map[string]any{"ok": false, "message": "Could not add the rule. Run the server as administrator, or allow it in Windows Firewall > Allow an app > Audiocove."})
			return
		}
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "message": "Rule added for port " + port})
	})

	mux.HandleFunc("/api/keepalive", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "", http.StatusForbidden)
			return
		}
		keepaliveMu.Lock()
		lastKeepalive = time.Now()
		keepaliveSeen = true
		keepaliveMu.Unlock()
		w.WriteHeader(http.StatusNoContent)
	})

	// --- share password ----------------------------------------------------
	//
	// Deliberately not isLocal-gated: this is the one set of endpoints an
	// internet visitor has to be able to reach.

	mux.HandleFunc("/api/auth/state", func(w http.ResponseWriter, r *http.Request) {
		snap := cfgSnapshot()
		required := snap.SharePassword != "" && requiresPassword(r)
		authed := false
		if c, err := r.Cookie(sessionCookie); err == nil {
			authed = validSession(c.Value)
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"required": required, "authed": authed, "ok": !required || authed})
	})

	mux.HandleFunc("/api/auth/login", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		snap := cfgSnapshot()
		if snap.SharePassword == "" || !requiresPassword(r) {
			// Nothing to check: no password set, or a trusted local caller.
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "required": false})
			return
		}
		ip := requestIP(r)
		if authLockedOut(ip) {
			http.Error(w, "too many attempts, try again shortly", http.StatusTooManyRequests)
			return
		}
		var req struct {
			Password string `json:"password"`
		}
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			http.Error(w, "bad request", http.StatusBadRequest)
			return
		}
		if subtle.ConstantTimeCompare([]byte(req.Password), []byte(snap.SharePassword)) != 1 {
			authRecordFailure(ip)
			http.Error(w, "wrong password", http.StatusUnauthorized)
			return
		}
		authClearFailures(ip)
		tok, err := newSession()
		if err != nil {
			http.Error(w, "could not start session", http.StatusInternalServerError)
			return
		}
		http.SetCookie(w, &http.Cookie{
			Name:     sessionCookie,
			Value:    tok,
			Path:     "/",
			HttpOnly: true, // not readable from JS: XSS cannot exfiltrate it
			Secure:   isSecureRequest(r),
			SameSite: http.SameSiteLaxMode,
			MaxAge:   int(sessionTTL.Seconds()),
		})
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "required": true})
	})

	mux.HandleFunc("/api/auth/logout", func(w http.ResponseWriter, r *http.Request) {
		if c, err := r.Cookie(sessionCookie); err == nil {
			dropSession(c.Value)
		}
		http.SetCookie(w, &http.Cookie{
			Name:     sessionCookie,
			Value:    "",
			Path:     "/",
			HttpOnly: true,
			Secure:   isSecureRequest(r),
			SameSite: http.SameSiteLaxMode,
			MaxAge:   -1,
		})
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	// --- remote access (operator only) -----------------------------------
	//
	// Everything here is isLocal-gated. The password gate protects content;
	// these routes change how the server reaches the internet, so they are
	// never reachable from the tunnel.

	mux.HandleFunc("/api/tunnel/status", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "", http.StatusForbidden)
			return
		}
		snap := cfgSnapshot()
		st := tunnel.Status()
		// When nothing is running, the name that matters is the saved one, not
		// whatever a previous attempt happened to use. Reporting the stale one
		// pre-fills the dialog with a name the host no longer has configured.
		if running, _ := st["running"].(bool); !running {
			st["subdomain"] = snap.TunnelSub
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"status":         st,
			"server":         snap.TunnelServer,
			"tokenSet":       snap.TunnelToken != "",
			"subdomain":      snap.TunnelSub,
			"passwordSet":    snap.SharePassword != "",
			"passwordNeeded": snap.SharePassword != "",
			"frpcPresent":    frpcPath() != "",
		})
	})

	mux.HandleFunc("/api/tunnel/config", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "", http.StatusForbidden)
			return
		}
		if r.Method != http.MethodPut {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			Server   string `json:"server"`
			Token    string `json:"token"`
			Sub      string `json:"sub"`
			Password string `json:"password"`
			// PasswordSet distinguishes "leave unchanged" from "clear it".
			PasswordSet *bool `json:"passwordSet"`
		}
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			http.Error(w, "bad request", http.StatusBadRequest)
			return
		}
		server := strings.TrimSpace(req.Server)
		token := strings.TrimSpace(req.Token)
		sub, subOK := sanitizeSubdomain(req.Sub)
		prev := cfgSnapshot()
		if server == "" {
			server = prev.TunnelServer
		}
		// A blank token keeps the saved one, so the UI can render the field
		// as a placeholder instead of echoing the secret back to the page.
		if token == "" {
			token = prev.TunnelToken
		}
		if server == "" || token == "" {
			http.Error(w, "relay server and token are required", http.StatusBadRequest)
			return
		}
		if !subOK {
			http.Error(w, "subdomain must be 1-63 chars of a-z, 0-9 and dashes", http.StatusBadRequest)
			return
		}
		if req.PasswordSet != nil {
			setSharePassword(strings.TrimSpace(req.Password))
		}
		setTunnelFields(server, token, sub)
		tunnel.clearFailureIfChanged(sub)
		saveConfig()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "subdomain": sub})
	})

	mux.HandleFunc("/api/tunnel/start", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "", http.StatusForbidden)
			return
		}
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		snap := cfgSnapshot()
		if frpcPath() == "" {
			http.Error(w, "frpc.exe not found; put it in the assets folder next to audiocove-server.exe", http.StatusPreconditionFailed)
			return
		}
		// Never publish an open library.
		if snap.SharePassword == "" {
			http.Error(w, "set a share password before going online, otherwise your library is public", http.StatusPreconditionFailed)
			return
		}
		if snap.TunnelServer == "" || snap.TunnelToken == "" || snap.TunnelSub == "" {
			http.Error(w, "save the relay server, token and subdomain first", http.StatusPreconditionFailed)
			return
		}
		if err := tunnel.Start(snap.TunnelServer, snap.TunnelToken, snap.TunnelSub, cfg.Port); err != nil {
			http.Error(w, err.Error(), http.StatusConflict)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "subdomain": snap.TunnelSub})
	})

	mux.HandleFunc("/api/tunnel/stop", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "", http.StatusForbidden)
			return
		}
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		tunnel.Stop()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/conn/ping", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			ID   string `json:"id"`
			Gone bool   `json:"gone"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		id := strings.TrimSpace(req.ID)
		if id == "" {
			id = r.RemoteAddr
		}
		connMu.Lock()
		if req.Gone {
			delete(connLast, id)
		} else {
			connLast[id] = time.Now().Unix()
			for k, v := range connLast {
				if time.Now().Unix()-v > 70 {
					delete(connLast, k)
				}
			}
		}
		connMu.Unlock()
		w.WriteHeader(http.StatusNoContent)
	})

	mux.HandleFunc("/api/party/start", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Only the host can start a listen party", http.StatusForbidden)
			return
		}
		party.mu.Lock()
		party.active = true
		party.trackID = ""
		party.pos = 0
		party.dur = 0
		party.playing = false
		party.posAt = time.Now()
		party.mu.Unlock()
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/party/stop", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Only the host can stop a listen party", http.StatusForbidden)
			return
		}
		party.mu.Lock()
		party.active = false
		party.playing = false
		party.mu.Unlock()
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/party/report", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Only the host can drive a listen party", http.StatusForbidden)
			return
		}
		var req struct {
			TrackID string  `json:"trackId"`
			Pos     float64 `json:"pos"`
			Playing bool    `json:"playing"`
			Dur     float64 `json:"dur"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		party.mu.Lock()
		if !party.active {
			party.mu.Unlock()
			http.Error(w, "No party is active", http.StatusConflict)
			return
		}
		party.trackID = req.TrackID
		party.pos = req.Pos
		party.playing = req.Playing
		party.dur = req.Dur
		party.posAt = time.Now()
		followers := 0
		for c := range party.conns {
			if c != party.owner {
				followers++
			}
		}
		party.mu.Unlock()
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "listeners": followers})
	})

	mux.HandleFunc("/api/party/status", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		snap := partySnapshot()
		snap["host"] = isLocal(r)
		_ = json.NewEncoder(w).Encode(snap)
	})

	mux.HandleFunc("/api/party/stream", servePartyStream)

	var server *http.Server
	restartDone := make(chan struct{}, 1)
	mux.HandleFunc("/api/shutdown", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		_, _ = io.WriteString(w, "ok")
		pushBroadcast(map[string]any{"type": "shutdown"})
		go func() {
			time.Sleep(300 * time.Millisecond)
			if server != nil {
				_ = server.Shutdown(context.Background())
			}
		}()
	})

	mux.HandleFunc("/api/push", func(w http.ResponseWriter, r *http.Request) {
		fl, ok := w.(http.Flusher)
		if !ok {
			http.Error(w, "streaming unsupported", http.StatusInternalServerError)
			return
		}
		c := make(chan []byte, 8)
		pushMu.Lock()
		pushCf[c] = true
		pushMu.Unlock()
		defer func() {
			pushMu.Lock()
			delete(pushCf, c)
			pushMu.Unlock()
		}()
		w.Header().Set("Content-Type", "text/event-stream")
		w.Header().Set("Cache-Control", "no-cache, no-transform")
		w.Header().Set("Connection", "keep-alive")
		w.Header().Set("X-Accel-Buffering", "no")
		_, _ = fmt.Fprint(w, "retry: 2000\n\n")
		fl.Flush()
		for {
			select {
			case <-r.Context().Done():
				return
			case msg := <-c:
				if _, err := fmt.Fprint(w, string(msg)); err != nil {
					return
				}
				fl.Flush()
			}
		}
	})

	mux.HandleFunc("/api/pickfolder", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		dir, cancelled := pickFolder()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"musicDir": dir, "cancelled": cancelled})
	})

	mux.HandleFunc("/api/restart", func(w http.ResponseWriter, r *http.Request) {
		if !isLocal(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		_, _ = io.WriteString(w, "ok")
		go func() {
			time.Sleep(200 * time.Millisecond)
			// Release the subdomain before the new process starts, otherwise
			// the replacement's frpc cannot claim it.
			tunnel.Stop()
			time.Sleep(200 * time.Millisecond)
			if server != nil {
				_ = server.Close()
			}
			time.Sleep(400 * time.Millisecond)
			if exe, err := os.Executable(); err == nil {
				args := append(append([]string{}, os.Args[1:]...), "-restarted")
				_ = exec.Command(exe, args...).Start()
			}
			restartDone <- struct{}{}
		}()
	})

	ln, port, err := availablePort(cfg.Port)
	if err != nil {
		log.Fatal("could not bind a port: ", err)
	}
	server = &http.Server{
		Handler:           loggingMiddleware(authMiddleware(mux)),
		ReadHeaderTimeout: 5 * time.Second,
		IdleTimeout:       60 * time.Second,
	}

	appURL := "http://localhost:" + port
	log.Printf("%s on %s (music: %s)", cfg.Name, appURL, library.getDir())
	for _, u := range lanURLs(port) {
		log.Printf("  %s", u)
	}
	if cfg.StopOnClose {
		log.Printf("keepalive monitor started (stopOnClose on)")
		go func() {
			ticker := time.NewTicker(15 * time.Second)
			defer ticker.Stop()
			for range ticker.C {
				if !cfg.StopOnClose {
					return
				}
				keepaliveMu.Lock()
				seen, last := keepaliveSeen, lastKeepalive
				keepaliveMu.Unlock()
				if !seen {
					continue
				}
				if time.Since(last) > 60*time.Second {
					log.Printf("Owner page closed; stopping server (stop-on-close enabled)")
					if server != nil {
						_ = server.Shutdown(context.Background())
					}
					return
				}
			}
		}()
	}
	if !noOpen && !restarted {
		openBrowser(appURL)
	}
	go func() {
		deadline := time.Now().Add(25 * time.Second)
		for time.Now().Before(deadline) {
			keepaliveMu.Lock()
			seen := keepaliveSeen
			keepaliveMu.Unlock()
			if seen {
				return
			}
			time.Sleep(500 * time.Millisecond)
		}
		log.Printf("No owner page connected yet; sending a Windows notification (%s)", appURL)
		notifyStartup(cfg.Name, appURL, lanURLs(port))
	}()
	if err := server.Serve(ln); err != nil && err != http.ErrServerClosed {
		// Not log.Fatal: that calls os.Exit and skips the deferred
		// tunnel.Stop(), orphaning frpc.
		log.Printf("server error: %v", err)
	}
	select {
	case <-restartDone:
	case <-time.After(8 * time.Second):
	}
}

func loggingMiddleware(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		start := time.Now()
		next.ServeHTTP(w, r)
		log.Printf("%s %s %s", r.Method, r.URL.Path, time.Since(start))
	})
}

const appHTML = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Audiocove</title>
<link rel="icon" href="/favicon.ico" type="image/png">
<link rel="apple-touch-icon" href="/apple-touch-icon.png">
<link rel="manifest" href="/manifest.json">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="Audiocove">
<meta name="theme-color" content="#0c0d10">
<style>
:root{--brand-color:#fff;--sidebar-bg:#08090c;--player-bg:rgba(17,18,24,.97);--scroll-thumb:#2c2d36;--bg:#0c0d10;--bg-2:#15161b;--panel:#1a1c22;--panel-hover:#23262e;--border:rgba(255,255,255,.08);--text:#ececf2;--text-dim:#a2a3b0;--text-faint:#696a78;--accent:#10b981;--accent-2:#34d399;--danger:#f43f5e;--radius:14px;--shadow:0 12px 34px rgba(0,0,0,.5);--logo-color:#052e21;--on-accent:#052e21}body.light{--brand-color:#181a20;--sidebar-bg:#e9ebef;--player-bg:rgba(252,252,253,.97);--scroll-thumb:#c4c9d4;--bg:#f3f4f6;--bg-2:#ffffff;--panel:#ffffff;--panel-hover:#e7e9ee;--border:rgba(20,25,40,.14);--text:#181a20;--text-dim:#4b4e58;--text-faint:#7f8391;--accent:#059669;--accent-2:#10b981;--danger:#dc2626;--radius:14px;--shadow:0 12px 34px rgba(15,25,50,.14);--logo-color:#ffffff;--on-accent:#ffffff}body.light .nav-item.active{background:linear-gradient(90deg,rgba(16,185,129,.22),rgba(52,211,153,.1));color:#065f46}body.light .np-lyrics-panel{color:#3a3d46}body.light .np-lyrics-panel .lyr-line{color:#464952}body.light .np-lyrics-panel .lyr-line.active{color:var(--accent)}body.light .lyr-full{background:radial-gradient(1000px 500px at 20% -10%,rgba(16,185,129,.14),transparent 60%),radial-gradient(800px 500px at 100% 110%,rgba(52,211,153,.1),transparent 60%),var(--bg)}*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent;-webkit-user-select:none;-moz-user-select:none;-ms-user-select:none;user-select:none;scrollbar-width:thin;scrollbar-color:var(--border) transparent}input,textarea,select,[contenteditable]{-webkit-user-select:text;-moz-user-select:text;-ms-user-select:text;user-select:text}html,body{height:100%}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif;background:var(--bg);color:var(--text-dim);display:flex;overflow:hidden}button{font-family:inherit}::-webkit-scrollbar{width:10px;height:10px}::-webkit-scrollbar-thumb{background:var(--scroll-thumb);border-radius:8px;border:2px solid var(--bg)}::-webkit-scrollbar-track{background:transparent}.ic{width:20px;height:20px;fill:currentColor;display:block}
.sidebar{width:232px;flex-shrink:0;background:var(--sidebar-bg);display:flex;flex-direction:column;padding:18px 12px 14px;border-right:1px solid var(--border);height:100%;min-height:0;overflow-x:hidden;overflow-y:auto;scrollbar-width:thin;scrollbar-color:var(--border) transparent}.brand{display:flex;align-items:center;gap:10px;color:var(--brand-color);padding:4px 10px 14px;font-size:16px;font-weight:800;letter-spacing:.2px}.brand-logo{width:32px;height:32px;flex-shrink:0;display:flex;align-items:center;justify-content:center}.brand-logo img{width:32px;height:32px;border-radius:9px;object-fit:cover;display:block}.nav-label{font-size:11px;letter-spacing:1.2px;text-transform:uppercase;color:var(--text-faint);padding:12px 10px 5px}.nav-item{display:flex;align-items:center;gap:12px;color:var(--text-dim);padding:10px 12px;border-radius:10px;font-weight:600;font-size:13.5px;cursor:pointer;transition:background .15s,color .15s;user-select:none}.nav-item:hover{background:var(--bg-2);color:var(--text)}.nav-item.active{background:linear-gradient(90deg,rgba(16,185,129,.22),rgba(52,211,153,.08));color:#fff}.nav-item svg{width:20px;height:20px;fill:currentColor;flex-shrink:0}.sidebar-foot{margin-top:auto;padding:12px 10px 2px;font-size:11px;color:var(--text-faint);border-top:1px solid var(--border);line-height:1.6}
.layout{flex:1;min-width:0;min-height:0;height:100%;display:flex;flex-direction:column;overflow:hidden}.topbar{display:flex;align-items:center;gap:18px;padding:14px 28px;border-bottom:1px solid var(--border);flex-shrink:0}.search-wrap{position:relative;flex:1;min-width:0}.search-wrap>svg{position:absolute;left:14px;top:50%;transform:translateY(-50%);width:18px;height:18px;fill:var(--text-faint);pointer-events:none}#settingsBtn{margin-left:auto;flex-shrink:0;background:none;border:1px solid var(--border);color:var(--text-dim);width:40px;height:40px;border-radius:10px;align-items:center;justify-content:center;cursor:pointer;padding:0;transition:color .12s,background .12s}#settingsBtn svg{width:22px;height:22px;fill:currentColor}#settingsBtn:hover{color:var(--text);background:var(--bg-2)}.search-bar{width:100%;background:var(--bg-2);border:1px solid var(--border);color:var(--text);padding:10px 40px 10px 42px;border-radius:12px;font-size:14px;outline:none;transition:border-color .15s}
.search-clear{position:absolute;right:6px;top:50%;transform:translateY(-50%);width:28px;height:28px;display:none;align-items:center;justify-content:center;border:0;border-radius:50%;background:transparent;color:var(--text-dim);cursor:pointer;padding:0}
.search-clear:hover{background:var(--panel-hover);color:var(--text)}
.search-clear svg{width:16px;height:16px;fill:currentColor;pointer-events:none}.search-bar::placeholder{color:var(--text-faint)}.search-bar:focus{border-color:var(--accent)}.count{font-size:12px;color:var(--text-faint);white-space:nowrap}
.content{flex:1;min-height:0;min-width:0;padding:26px 28px;overflow-y:auto}.view-header{display:flex;align-items:center;justify-content:space-between;gap:14px;margin-bottom:16px;flex-wrap:wrap}.view-actions{display:flex;align-items:center;gap:10px;flex-shrink:0;margin-left:auto}.view-header h2{color:var(--text);font-size:22px;font-weight:800}.empty{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;padding:64px 20px;min-height:220px;text-align:center;color:var(--text-faint);line-height:1.7}.empty>span{max-width:420px}.empty .ic{width:56px;height:56px;fill:var(--text-faint);opacity:.6}
.track-table{width:100%;border-collapse:collapse;font-size:14px}.track-table th{padding:9px 12px;text-align:left;color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;border-bottom:1px solid var(--border)}.track-table td{padding:8px 12px;border-bottom:1px solid var(--border)}.track-row{transition:background .12s;cursor:pointer}.track-row:hover{background:var(--panel-hover)}.track-row .idx-cell{width:38px;text-align:center;color:var(--text-faint);font-size:13px;position:relative}.track-row .row-play{display:none;align-items:center;justify-content:center;color:var(--text)}.track-row .row-playing{display:none;align-items:center;justify-content:center;color:var(--accent)}.track-row:hover .idx{display:none}.track-row:hover .row-play{display:inline-flex}.track-row.playing .idx,.track-row.playing:hover .idx{display:none}.track-row.playing .row-playing{display:inline-flex}.track-row.playing:hover .row-playing{display:none}.track-row.playing:hover .row-play{display:inline-flex}.track-title{color:var(--text);font-weight:500}.track-row.playing .track-title{color:var(--accent)}.acts-cell{width:84px;text-align:right;white-space:nowrap}.min-btn{background:none;border:none;color:var(--text-faint);cursor:pointer;padding:6px;border-radius:50%;display:inline-flex;align-items:center;justify-content:center;opacity:0;transition:opacity .12s,color .12s,transform .12s}.min-btn:hover{color:var(--accent);transform:scale(1.15)}.track-row:hover .min-btn{opacity:1}.min-btn svg{width:18px;height:18px;fill:currentColor}.fav-btn{background:none;border:none;color:var(--danger);cursor:pointer;padding:6px;border-radius:50%;display:inline-flex;opacity:0;transition:opacity .12s,transform .12s}.fav-btn.shown{opacity:1}.track-row:hover .fav-btn{opacity:1}.fav-btn:hover{transform:scale(1.18)}.fav-btn svg{width:18px;height:18px;fill:currentColor}
.album-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(152px,1fr));gap:20px}.album-card{background:transparent;border-radius:var(--radius);padding:12px;cursor:pointer;transition:background .15s,transform .15s}.album-card:hover{background:var(--panel-hover);transform:translateY(-2px)}.cover-wrap{position:relative;margin-bottom:11px;aspect-ratio:1/1;border-radius:10px;background:var(--bg-2);overflow:hidden}.cover-wrap .cover-ph{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;color:var(--text-faint);z-index:0}.cover-wrap .cover-ph svg{width:34px;height:34px;fill:currentColor}.cover-wrap img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:10px;display:block;background:var(--bg-2);z-index:1}.cover-play{position:absolute;right:8px;bottom:8px;width:40px;height:40px;border-radius:50%;background:#fff;color:#111;display:flex;align-items:center;justify-content:center;opacity:0;transform:translateY(6px);transition:opacity .18s,transform .18s;box-shadow:var(--shadow);z-index:2}.album-card:hover .cover-play{opacity:1;transform:none}.cover-play svg{width:20px;height:20px;fill:#111}.album-name{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.album-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin-top:3px}
.album-header{display:flex;gap:24px;padding:24px;background:linear-gradient(180deg,var(--panel),transparent);border-radius:var(--radius);border:1px solid var(--border);align-items:flex-end;margin-bottom:20px;flex-wrap:wrap}.album-cover-large{width:160px;height:160px;border-radius:14px;object-fit:cover;background:var(--bg-2);box-shadow:var(--shadow)}.album-info{min-width:0}.album-info h1{color:var(--text);font-size:28px;margin-bottom:6px;word-break:break-word}.album-info .meta{color:var(--text-dim);font-size:14px;margin-bottom:14px}.aa-btns{display:flex;flex-wrap:wrap;align-items:center;gap:10px}.btn-play{display:inline-flex;align-items:center;gap:8px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);border:none;padding:12px 22px;border-radius:999px;font-weight:700;font-size:14px;cursor:pointer;transition:filter .15s,transform .12s}.btn-play:hover{filter:brightness(1.1)}.btn-play svg{width:18px;height:18px;fill:currentColor}.btn-ghost{display:inline-flex;align-items:center;gap:8px;background:transparent;border:1px solid var(--border);color:var(--text-dim);padding:10px 18px;border-radius:999px;font-weight:600;font-size:13px;cursor:pointer;transition:background .12s,color .12s,border-color .12s}.btn-ghost:hover{background:var(--bg-2);color:var(--text);border-color:#333}.btn-ghost svg{width:16px;height:16px;fill:currentColor}.btn-danger{display:inline-flex;align-items:center;gap:8px;background:transparent;border:1px solid rgba(244,63,94,.4);color:var(--danger);padding:10px 18px;border-radius:999px;font-weight:600;font-size:13px;cursor:pointer;transition:background .12s}.btn-danger:hover{background:rgba(244,63,94,.12)}.btn-danger svg{width:16px;height:16px;fill:currentColor}
.pl-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:16px}.pl-card{display:flex;align-items:center;gap:12px;background:var(--panel);border-radius:12px;padding:12px;cursor:pointer;transition:background .15s;border:1px solid transparent}.pl-card:hover{background:var(--panel-hover);border-color:var(--border)}.pl-card .pl-art{width:46px;height:46px;border-radius:9px;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--logo-color);flex-shrink:0}.pl-card .pl-art svg{width:22px;height:22px;fill:currentColor}.pl-card .pl-info{min-width:0}.pl-name{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.pl-meta{color:var(--text-dim);font-size:12px;margin-top:1px}.pl-new{border:1px dashed var(--border);color:var(--text-faint);justify-content:center;gap:8px;background:transparent}.pl-new:hover{color:var(--text);background:var(--bg-2)}
.plhead{display:flex;gap:20px;padding:24px;background:linear-gradient(180deg,var(--panel),transparent);border-radius:var(--radius);border:1px solid var(--border);align-items:center;margin-bottom:20px;flex-wrap:wrap}.plhead .pl-big{width:96px;height:96px;border-radius:16px;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--logo-color);flex-shrink:0;box-shadow:var(--shadow)}.plhead .pl-big svg{width:44px;height:44px;fill:currentColor}.plhead .pl-info{flex:1;min-width:220px}.pl-actions{display:flex;gap:10px;margin-top:14px;flex-wrap:wrap}.pl-add{margin-bottom:20px;background:var(--panel);border:1px solid var(--border);border-radius:12px;padding:12px}.pl-add .pl-add-search{width:100%;background:var(--bg-2);border:1px solid var(--border);color:var(--text);padding:10px 14px;border-radius:10px;font-size:14px;outline:none}.pl-add .pl-add-search:focus{border-color:var(--accent)}.pl-addrows{max-height:280px;overflow-y:auto;margin-top:10px}.pl-addrow{display:flex;align-items:center;gap:12px;padding:8px 10px;border-radius:10px;cursor:default;transition:background .12s}.pl-addrow:hover{background:var(--bg-2)}.pl-addrow img{width:40px;height:40px;border-radius:7px;object-fit:cover;background:var(--bg-2)}.pl-addrow .tm-info{flex:1;min-width:0}.pl-addrow .tm-title{color:var(--text);font-size:13.5px;font-weight:500;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.pl-addrow .tm-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.pl-addrow .min-btn{opacity:1;color:var(--text-faint)}.pl-addrow .min-btn:hover{color:var(--accent)}
.home-hero{background:linear-gradient(135deg,rgba(16,185,129,.16),rgba(52,211,153,.08),rgba(16,185,129,.04));border:1px solid var(--border);border-radius:var(--radius);padding:28px;margin-bottom:24px;display:flex;flex-direction:column;gap:10px;align-items:flex-start;position:relative;overflow:hidden}.home-hero::after{content:'';position:absolute;right:-40px;bottom:-60px;width:220px;height:220px;border-radius:50%;background:radial-gradient(circle,rgba(16,185,129,.18),transparent 70%)}.home-hero .ic{width:40px;height:40px;fill:var(--accent)}.home-hero h3{color:var(--text);font-size:22px;position:relative;z-index:1}.home-hero p{color:var(--text-dim);font-size:14px;max-width:560px;line-height:1.7;position:relative;z-index:1}.sec{margin-bottom:28px}.sec-title{color:var(--text);font-size:16px;font-weight:700;margin-bottom:12px;display:flex;align-items:center;gap:8px}.sec-title .cnt{color:var(--text-faint);font-weight:500;font-size:12px}
.track-mini{display:flex;align-items:center;gap:12px;padding:8px 10px;border-radius:10px;cursor:pointer;transition:background .12s}.track-mini:hover{background:var(--panel-hover)}.tm-art{position:relative;width:44px;height:44px;border-radius:8px;flex-shrink:0;display:flex;align-items:center;justify-content:center;background:var(--bg-2);overflow:hidden;color:var(--text-faint)}.tm-art svg{width:18px;height:18px;fill:currentColor}.tm-art img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:8px;background:var(--bg-2);z-index:1}.cover-shell{position:relative;display:flex;align-items:center;justify-content:center;background:var(--bg-2);overflow:hidden;color:var(--text-faint);flex-shrink:0}.cover-shell>svg{position:absolute;width:38%;height:38%;fill:currentColor}.cover-shell img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;z-index:1}.pladd-thumb{width:40px;height:40px;border-radius:7px}.track-mini .tm-info{flex:1;min-width:0}.track-mini .tm-title{color:var(--text);font-size:14px;font-weight:500;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-mini .tm-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-mini .tm-plays{color:var(--accent);font-size:12px;white-space:nowrap;font-weight:600}.tm-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(240px,1fr));gap:10px}.track-mini{min-width:0}.track-mini.playing .tm-title{color:var(--accent)}.folder-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:14px}.folder-card{display:flex;flex-direction:column;gap:6px;background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:14px;cursor:pointer;transition:background .15s,transform .15s;min-width:0}.folder-card:hover{background:var(--panel-hover);transform:translateY(-2px)}.folder-ic{width:42px;height:42px;border-radius:11px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--logo-color);display:flex;align-items:center;justify-content:center;margin-bottom:4px}.folder-ic svg{width:22px;height:22px;fill:currentColor}.folder-name{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.folder-meta{color:var(--text-dim);font-size:12px}
.artist-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(130px,1fr));gap:16px}.genre-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(140px,1fr));gap:16px}.genre-card{display:flex;flex-direction:column;align-items:center;gap:8px;text-align:center;cursor:pointer;padding:16px 8px;border-radius:14px;transition:background .15s,transform .15s}.genre-card:hover{background:var(--panel);transform:translateY(-2px)}.genre-art{width:84px;height:84px;border-radius:50%;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--logo-color);box-shadow:0 8px 22px rgba(16,185,129,.22)}.genre-art svg{width:38px;height:38px;fill:currentColor}.genre-name{color:var(--text);font-weight:600;font-size:14px}.genre-meta{color:var(--text-dim);font-size:12px}.mix-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(170px,1fr));gap:14px}.mix-card{background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:16px;cursor:pointer;transition:transform .15s,border-color .15s}.mix-card:hover{transform:translateY(-2px);border-color:var(--accent-2)}.mix-art{width:44px;height:44px;border-radius:11px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--logo-color);display:flex;align-items:center;justify-content:center;margin-bottom:12px}.mix-art svg{width:22px;height:22px;fill:currentColor}.mix-name{color:var(--text);font-weight:700;font-size:14px}.mix-sub{color:var(--text-dim);font-size:12px;margin-top:3px;line-height:1.4}.genre-chips{display:flex;flex-wrap:wrap;gap:10px}.chip{background:var(--panel);border:1px solid var(--border);color:var(--text);border-radius:20px;padding:8px 14px;font-size:13px;cursor:pointer;transition:background .15s,border-color .15s;font-family:inherit}.chip:hover{background:var(--panel-hover);border-color:var(--accent-2);color:var(--accent)}.overlay{position:fixed;inset:0;z-index:200;background:rgba(6,12,20,.8);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;color:#fff;text-align:center;padding:20px}.overlay-spin{width:38px;height:38px;border-radius:50%;border:3px solid rgba(255,255,255,.2);border-top-color:var(--accent-2);animation:ospin .8s linear infinite}.overlay-title{font-size:16px;font-weight:700}.overlay-sub{color:rgba(255,255,255,.72);font-size:13px}.net-addr{background:var(--bg-2);border:1px solid var(--border);border-radius:8px;padding:8px 12px;margin-bottom:6px}.net-addr a{color:var(--accent-2);word-break:break-all}@keyframes ospin{to{transform:rotate(360deg)}}.artist-card{display:flex;flex-direction:column;align-items:center;gap:8px;text-align:center;cursor:pointer;padding:14px 8px;border-radius:14px;transition:background .15s,transform .15s}.artist-card:hover{background:var(--panel);transform:translateY(-2px)}.avatar{width:96px;height:96px;border-radius:50%;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--logo-color);box-shadow:0 8px 22px rgba(16,185,129,.25)}.avatar svg{width:48px;height:48px;fill:currentColor;position:relative}.avatar img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:50%}.tm-grid{display:grid;grid-template-columns:1fr 1fr;grid-auto-flow:column;grid-template-rows:repeat(3,minmax(0,auto));gap:2px 24px}@media(max-width:620px){.tm-grid{grid-template-columns:repeat(2,72vw);grid-auto-flow:column;grid-template-rows:repeat(3,minmax(0,auto));gap:2px 12px;overflow-x:auto;scrollbar-width:none;-webkit-overflow-scrolling:touch;overscroll-behavior-x:contain}.tm-grid::-webkit-scrollbar{display:none}.card-scroll{overflow-x:auto;scrollbar-width:none;-webkit-overflow-scrolling:touch;overscroll-behavior-x:contain}.card-scroll::-webkit-scrollbar{display:none}.card-scroll .artist-grid,.card-scroll .album-grid{grid-template-columns:none;grid-auto-flow:column;grid-auto-columns:120px;gap:12px}}.modal-backdrop{position:fixed;inset:0;background:rgba(0,0,0,.55);z-index:100;display:flex;align-items:center;justify-content:center;opacity:0;pointer-events:none;transition:opacity .15s}.modal-backdrop.show{opacity:1;pointer-events:auto}.modal{width:min(440px,92vw);background:var(--panel);border:1px solid var(--border);border-radius:16px;box-shadow:var(--shadow);transform:translateY(8px) scale(.98);transition:transform .15s;max-height:85vh;overflow-y:auto}.modal-backdrop.show .modal{transform:none}.modal-head{display:flex;align-items:center;justify-content:space-between;padding:16px 18px;border-bottom:1px solid var(--border)}.modal-title{color:var(--text);font-size:16px;font-weight:700}.modal-x{background:none;border:none;color:var(--text-faint);cursor:pointer;padding:4px;border-radius:8px}.modal-x:hover{color:var(--text)}.modal-x svg{width:18px;height:18px;fill:currentColor}.modal-body{padding:18px;line-height:1.6;color:var(--text-dim);font-size:14px}.modal-input{width:100%;background:var(--bg-2);border:1px solid var(--border);color:var(--text);padding:11px 14px;border-radius:10px;font-size:14px;outline:none;margin-top:12px}.modal-input:focus{border-color:var(--accent)}.modal-actions{display:flex;justify-content:flex-end;gap:10px;padding:0 18px 18px;flex-wrap:wrap}.pl-title{color:var(--text);font-size:26px;font-weight:800;word-break:break-word}#settingsBtn{display:none}.about-link{margin-top:10px;background:none;border:1px solid var(--border);color:var(--text-faint);border-radius:8px;padding:6px 12px;font-size:12px;cursor:pointer;display:inline-flex;align-items:center;gap:6px;font-family:inherit}.about-link:hover{color:var(--text);border-color:var(--accent-2)}.about-logo{display:flex;align-items:center;gap:12px;margin-bottom:12px}.about-logo>svg{width:40px;height:40px;fill:var(--accent)}.about-icon{width:44px;height:44px;border-radius:12px;overflow:hidden;flex-shrink:0;display:flex;align-items:center;justify-content:center}.about-icon img{width:44px;height:44px;object-fit:cover;display:block}.about-brand{font-size:20px;font-weight:800;color:var(--text)}.version{color:var(--text-faint);font-size:12px;font-weight:600;margin-left:5px}.about-sub{color:var(--text-faint);font-size:12px}.about-desc{color:var(--text);font-size:13.5px;line-height:1.6;margin-bottom:6px}.about-h{color:var(--accent-2);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin:12px 0 6px}.about-list{margin:2px 0 4px;padding-left:18px;color:var(--text);font-size:13.5px;line-height:1.75}.about-note{margin-top:14px;padding-top:12px;border-top:1px solid var(--border);color:var(--text-faint);font-size:12.5px}.about-cr{margin-top:8px;color:var(--text-faint);font-size:11.5px}.artist-name{color:var(--text);font-size:14px;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:118px}.artist-meta{color:var(--text-faint);font-size:12px}
.tabs{display:flex;gap:6px;margin-bottom:18px;flex-wrap:wrap}.tab{padding:8px 16px;border-radius:999px;background:var(--bg-2);border:1px solid var(--border);color:var(--text-dim);font-size:13px;font-weight:600;cursor:pointer;transition:background .12s,color .12s}.tab:hover{color:var(--text)}.tab.active{background:var(--accent);color:var(--on-accent);border-color:var(--accent)}
.queue-list{margin-top:2px}.q-row{display:flex;align-items:center;gap:12px;padding:10px 12px;border-radius:10px;cursor:pointer;transition:background .12s}.q-row:hover{background:var(--panel-hover)}.q-row .q-idx{width:26px;text-align:center;color:var(--text-faint);font-size:12px;flex-shrink:0}.q-row .q-playing{display:none;width:22px;flex-shrink:0;color:var(--accent)}.q-row .q-info{flex:1;min-width:0}.q-row .q-title{color:var(--text);font-size:14px;font-weight:500;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.q-row .q-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.q-row.cur .q-idx{display:none}.q-row.cur .q-playing{display:block}.q-row.cur .q-title{color:var(--accent-2);font-weight:600}.q-row.cur .q-title{color:var(--accent-2);font-weight:600}.q-row.cur .q-artist{color:var(--text-dim)}.track-menu{position:fixed;z-index:400;min-width:210px;max-height:70vh;overflow-y:auto;background:var(--panel);border:1px solid var(--border);border-radius:12px;box-shadow:0 12px 32px rgba(0,0,0,.5);padding:6px}.track-menu .tm-item{display:flex;align-items:center;gap:10px;width:100%;background:none;border:none;color:var(--text);padding:9px 12px;font-size:13px;cursor:pointer;border-radius:8px;font-family:inherit;text-align:left}.track-menu .tm-item:hover{background:var(--panel-hover);color:var(--accent-2)}.track-menu .tm-item svg{width:16px;height:16px;fill:currentColor;flex-shrink:0}.track-menu .tm-sep{height:1px;background:var(--border);margin:5px 4px}.track-menu .tm-head{font-size:10px;text-transform:uppercase;letter-spacing:.8px;color:var(--text-faint);padding:7px 12px 3px}.np-actions{display:flex;align-items:center;justify-content:center;gap:10px;margin-top:12px;flex-wrap:wrap}.np-ibtn{display:inline-flex;align-items:center;justify-content:center;width:42px;height:42px;background:var(--panel);border:1px solid var(--border);color:var(--text-dim);border-radius:50%;cursor:pointer;font-family:inherit;padding:0;transition:color .12s,background .12s,border-color .12s}.np-ibtn:hover{color:var(--text);border-color:var(--accent-2)}.np-ibtn.active{color:var(--accent-2);border-color:var(--accent-2);background:rgba(16,185,129,.08)}.np-ibtn svg{width:20px;height:20px;fill:currentColor}
.big-player{display:flex;flex-direction:column;gap:20px;align-items:center;text-align:center;width:100%;padding-bottom:10px}.np-info{width:100%;max-width:680px;min-width:0;overflow:hidden}.np-cover-wrap{width:min(190px,46vw);aspect-ratio:1;border-radius:16px;background:linear-gradient(135deg,var(--bg-2),var(--panel));display:flex;align-items:center;justify-content:center;box-shadow:var(--shadow);overflow:hidden;border:1px solid var(--border)}.np-cover-wrap svg{width:64px;height:64px;fill:var(--text-faint)}.np-cover-wrap img{width:100%;height:100%;object-fit:cover}.np-title{color:var(--text);font-size:26px;font-weight:800;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.np-artist{color:var(--text-dim);font-size:15px;margin-top:4px;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.np-album{color:var(--text-faint);font-size:13px;margin-top:2px;cursor:pointer;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.np-album:hover{color:var(--text)}
.np-stage{position:relative;overflow:hidden;margin:-26px 0 0;padding:26px 28px;min-height:calc(100vh - 186px);display:flex;flex-direction:column;justify-content:center;background:var(--bg)}
.np-content{position:relative;z-index:1;display:flex;flex-direction:column}
.np-party-chip{display:inline-flex;align-items:center;gap:8px;background:rgba(0,0,0,.35);border:1px solid var(--border);color:var(--text);font-size:13px;font-weight:600;padding:7px 13px;border-radius:999px;cursor:default}
/* The Now Playing page has no heading, so its chip is pinned out of flow.
   Left in flow it would leave a 16px gap whenever the chip is hidden. */
.np-head{position:absolute;top:26px;left:28px;display:flex;align-items:center;gap:14px;z-index:2}
.np-party-chip .dot{width:8px;height:8px;border-radius:50%;background:#22c55e;box-shadow:0 0 0 0 rgba(34,197,94,.6);animation:nppulse 1.6s infinite}
.np-party-chip svg{width:16px;height:16px;fill:currentColor}
@keyframes nppulse{0%{box-shadow:0 0 0 0 rgba(34,197,94,.55)}70%{box-shadow:0 0 0 8px rgba(34,197,94,0)}100%{box-shadow:0 0 0 0 rgba(34,197,94,0)}}.marq{overflow:hidden;white-space:nowrap;min-width:0}.marq .m-wrap{display:inline-block;white-space:nowrap;animation:marq 14s linear infinite}.marq .m-text{display:inline-block;white-space:nowrap;padding-right:64px}@media(hover:hover){.marq:hover .m-wrap,.marq:focus-within .m-wrap{animation-play-state:paused}}@keyframes marq{0%{transform:translateX(0)}12%{transform:translateX(0)}88%{transform:translateX(-50%)}100%{transform:translateX(-50%)}}@media(prefers-reduced-motion:reduce){.marq .m-wrap{animation:none}}.np-lyrics-panel{width:min(680px,100%);max-height:0;overflow:hidden;transition:max-height .25s ease;background:var(--panel);border:1px solid var(--border);border-radius:14px;color:#d6d6e0;text-align:left;line-height:1.9;white-space:pre-wrap;font-size:15px}.np-lyrics-panel.open{max-height:46vh;padding:20px;overflow-y:auto}.np-lyrics-panel .lyr-line{color:#c9c9d4;padding:2px 0;transition:color .15s;white-space:normal}.np-lyrics-panel .lyr-line.active{color:var(--accent-2);font-weight:700}.lyr-note{color:var(--text-faint);font-size:11px;margin-top:10px;padding-top:8px;border-top:1px solid var(--border)}.lyr-full{position:fixed;inset:0;z-index:500;background:radial-gradient(1000px 500px at 20% -10%,rgba(16,185,129,.16),transparent 60%),radial-gradient(800px 500px at 100% 110%,rgba(52,211,153,.1),transparent 60%),var(--bg);display:flex;flex-direction:column;animation:lyrIn .25s ease}.lyr-head{display:flex;align-items:center;gap:14px;padding:16px 20px;border-bottom:1px solid var(--border);flex-shrink:0}.lyr-back{background:none;border:none;color:var(--text-dim);width:40px;height:40px;border-radius:50%;display:flex;align-items:center;justify-content:center;cursor:pointer;transition:color .12s,background .12s;flex-shrink:0}.lyr-back:hover{color:var(--text);background:var(--panel)}.lyr-back svg{width:22px;height:22px;fill:currentColor}.lyr-info{min-width:0;flex:1}.lyr-title{color:var(--text);font-size:18px;font-weight:800;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.lyr-artist{color:var(--text-dim);font-size:13px;margin-top:2px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.lyr-body{flex:1;min-height:0;overflow-y:auto;padding:40px 24px 60px;scrollbar-width:none;-ms-overflow-style:none}.lyr-body::-webkit-scrollbar{width:0;height:0}.lyr-body .np-lyrics-panel,.lyr-body .np-lyrics-panel.open{max-height:none;overflow:visible;background:none;border:none;border-radius:0;padding:0;transition:none;color:var(--text);line-height:2;font-size:22px;white-space:pre-wrap;width:100%;max-width:760px;margin:0 auto}.lyr-body .np-lyrics-panel .lyr-line{color:rgba(236,236,242,.3);padding:10px 0;font-weight:500;white-space:normal;transition:color .35s ease,transform .35s ease}.lyr-body .np-lyrics-panel .lyr-line.active{color:var(--text);font-weight:800;transform:scale(1.05)}.lyr-body .lyr-note{color:var(--text-faint);font-size:12px;text-align:center;border-top:none;padding-top:16px}.lyr-foot{display:flex;justify-content:center;align-items:center;padding:16px 0 30px;flex-shrink:0}@keyframes lyrIn{from{opacity:0;transform:translateY(10px)}to{opacity:1;transform:none}}.logbox{background:var(--bg-2);border:1px solid var(--border);border-radius:10px;padding:12px;max-height:50vh;overflow-y:auto;font-size:12px;line-height:1.5;font-family:Consolas,Menlo,monospace;color:var(--text-dim);white-space:pre-wrap;word-break:break-all}
.player{flex-shrink:0;min-height:0;border-top:1px solid var(--border);background:var(--player-bg);display:grid;grid-template-columns:minmax(0,1fr) minmax(340px,1.5fr) minmax(0,1fr);gap:18px;align-items:center;padding:13px 22px}.now-playing{display:flex;align-items:center;gap:13px;min-width:0}.player-cover-box{width:52px;height:52px;border-radius:10px;background:var(--bg-2);border:1px solid var(--border);display:flex;align-items:center;justify-content:center;flex-shrink:0;overflow:hidden}.player-cover-box .ph{width:25px;height:25px;fill:var(--text-faint)}.player-cover-box img{width:100%;height:100%;object-fit:cover;display:none}.now-playing-info{min-width:0;flex:1}.player-title{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;cursor:pointer}.player-title:hover{color:var(--accent)}.player-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin-top:2px}.player-center{display:flex;flex-direction:column;align-items:center;gap:6px;width:100%;min-width:0}.controls{display:flex;align-items:center;gap:4px}.ctrl-btn{background:none;border:none;color:var(--text-dim);width:38px;height:38px;border-radius:50%;display:flex;align-items:center;justify-content:center;cursor:pointer;padding:0;transition:color .12s,background .12s}.ctrl-btn:hover{color:var(--text)}.ctrl-btn.active{color:var(--accent)}.ctrl-btn svg{width:20px;height:20px;fill:currentColor}.play-main{width:46px;height:46px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);margin:0 6px;box-shadow:0 4px 16px rgba(16,185,129,.4)}.play-main:hover{filter:brightness(1.1);color:var(--on-accent);transform:scale(1.05)}.play-main svg{width:24px;height:24px;fill:currentColor}.progress-container{display:flex;align-items:center;gap:10px;width:100%;font-size:11px;color:var(--text-dim);font-variant-numeric:tabular-nums}.range{-webkit-appearance:none;appearance:none;flex:1;min-width:0;height:5px;border-radius:999px;background:linear-gradient(90deg,var(--accent) 0,var(--accent) var(--fill,0%),var(--border) var(--fill,0%));outline:none;cursor:pointer}.range::-webkit-slider-runnable-track{height:5px;border-radius:999px;background:transparent}.range::-webkit-slider-thumb{-webkit-appearance:none;width:13px;height:13px;border-radius:50%;background:var(--accent);border:0;margin-top:-4px;box-shadow:0 1px 4px rgba(0,0,0,.45);opacity:0;transition:opacity .12s}.range:hover::-webkit-slider-thumb,.range:focus-visible::-webkit-slider-thumb{opacity:1}.range::-moz-range-track{height:5px;border-radius:999px;background:transparent}.range::-moz-range-progress{height:5px;border-radius:999px;background:var(--accent)}.range::-moz-range-thumb{width:13px;height:13px;border-radius:50%;background:var(--accent);border:0;box-shadow:0 1px 4px rgba(0,0,0,.45);opacity:0}.range:hover::-moz-range-thumb,.range:focus-visible::-moz-range-thumb{opacity:1}.volume-wrap{display:flex;align-items:center;gap:10px;justify-content:flex-end;min-width:0}.volume-wrap .ctrl-btn{width:32px;height:32px;flex-shrink:0}#volSlider{max-width:112px}
.toast{position:fixed;top:18px;left:50%;transform:translate(-50%,-10px);background:var(--panel);color:var(--text);padding:11px 18px;border-radius:12px;font-size:13px;border:1px solid var(--border);box-shadow:var(--shadow);z-index:99;opacity:0;pointer-events:none;transition:opacity .18s,transform .18s;max-width:80vw}.toast.show{opacity:1;transform:translate(-50%,0)}
.toast-line{margin-bottom:8px}.toast-actions{display:flex;gap:8px;justify-content:flex-end}.toast-btn{background:var(--accent);color:#fff;border:none;border-radius:8px;padding:5px 10px;font-size:12px;cursor:pointer}.toast-btn.ghost{background:transparent;color:var(--text-dim);border:1px solid var(--border)}
.burger{display:none;background:none;border:1px solid var(--border);color:var(--text-dim);width:40px;height:40px;border-radius:10px;align-items:center;justify-content:center;cursor:pointer;flex-shrink:0;padding:0}.burger svg{width:22px;height:22px;fill:currentColor}.burger:hover{color:var(--text)}#drawerBackdrop{position:fixed;inset:0;background:rgba(0,0,0,.55);z-index:50;display:none}#drawerBackdrop.show{display:block}.drawer-close{display:none;background:none;border:none;color:var(--text-dim);padding:6px;border-radius:50%;cursor:pointer;margin-left:auto;flex-shrink:0}.drawer-close svg{width:20px;height:20px;fill:currentColor}.drawer-close:hover{color:var(--text)}.aa-block{margin-bottom:26px}.aa-head{display:flex;align-items:center;gap:14px;margin-bottom:8px;cursor:pointer;border-radius:10px;padding:6px 8px;transition:background .12s}.aa-head:hover{background:var(--panel-hover)}.aa-cover{width:56px;height:56px;border-radius:9px;object-fit:cover;background:var(--bg-2);flex-shrink:0}.aa-title{color:var(--text);font-size:15px;font-weight:700}.aa-meta{color:var(--text-faint);font-size:12px;margin-top:2px}
@media(max-width:860px){body{flex-direction:column}.sidebar{position:fixed;left:0;top:0;bottom:0;z-index:60;width:252px;height:100%;display:flex;flex-direction:column;padding:18px 12px 14px;transform:translateX(-105%);transition:transform .22s ease;box-shadow:var(--shadow);border-right:1px solid var(--border);overflow-y:auto}.sidebar.open{transform:none}.sidebar-foot{flex-shrink:0;padding-bottom:20px}.sidebar-foot .about-link{white-space:nowrap}.drawer-close{display:flex}.burger{display:flex}.topbar{padding:12px 16px;gap:10px}.search-wrap{max-width:none}.content{padding:14px}.album-header{flex-direction:column;align-items:flex-start;text-align:left}.album-cover-large{width:140px;height:140px}.plhead{flex-direction:column;align-items:flex-start}.player{grid-template-columns:minmax(0,1fr) auto;grid-template-rows:auto auto;gap:4px 16px;padding:11px 14px}.now-playing{grid-column:1;grid-row:1}.volume-wrap{grid-column:2;grid-row:1}.player-center{grid-column:1/-1;grid-row:2;width:100%}.track-table th:nth-child(4),.track-table td:nth-child(4){display:none}.album-grid{grid-template-columns:repeat(auto-fill,minmax(104px,1fr));gap:12px}.album-card{padding:8px}.album-card .album-name{font-size:13px}.album-card .album-artist{font-size:11px}.album-card .cover-play{display:none}.track-table{table-layout:fixed;width:100%}.track-table th:nth-child(2),.track-table td:nth-child(2){overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-table th:nth-child(3),.track-table td:nth-child(3){width:34%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-table th:nth-child(5),.track-table td:nth-child(5){width:76px}}
@media(max-width:480px){.track-table th:nth-child(4),.track-table td:nth-child(4){display:none}.album-grid{grid-template-columns:repeat(2,1fr)}.np-cover-wrap{width:min(240px,56vw)}}
@media(max-width:640px){.q-idx{display:none}.iconic{width:42px;height:42px;padding:0;border-radius:50%;justify-content:center;font-size:0;flex-shrink:0}.iconic svg{width:20px;height:20px;fill:currentColor}.view-header{gap:10px}.album-info{display:flex;flex-direction:column;align-items:stretch;gap:8px}.pl-actions{display:flex;flex-wrap:wrap;align-items:center;gap:10px}.album-info .iconic{margin-left:auto}.pl-actions .iconic{order:3;margin-left:auto}.album-header{padding:16px;gap:14px}.album-cover-large{width:96px;height:96px}.album-info h1{font-size:20px}.album-grid{grid-template-columns:repeat(auto-fill,minmax(84px,1fr));gap:8px}.album-card{padding:5px}.album-card .album-name{font-size:11px}.album-card .album-artist{font-size:10px}.volume-wrap{display:none}.track-table thead{display:none}.track-table tr{display:grid;grid-template-columns:44px minmax(0,1fr) auto;gap:0 8px;align-items:center;border-bottom:1px solid var(--border)}.track-table td{border-bottom:none;padding:0}.track-table .idx-cell{grid-column:1;grid-row:1/3;display:flex;align-items:center;justify-content:center;color:var(--text-faint);font-size:13px;position:relative}.track-table .track-title{grid-column:2;grid-row:1;width:auto;min-width:0;font-size:14px;font-weight:500;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:9px 0 2px}.track-table td:nth-child(3){grid-column:2;grid-row:2;width:auto;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:0 0 9px;font-size:12px;color:var(--text-dim)}.track-table .acts-cell{grid-column:3;grid-row:1/3;display:flex;align-items:center;justify-content:flex-end;gap:2px;padding:0 4px}.track-table .track-row.playing .row-play,.track-table .track-row.playing:hover .row-play{display:none}.track-table .track-row.playing .row-playing,.track-table .track-row.playing:hover .row-playing{display:inline-flex}}
.spin{width:24px;height:24px;border-radius:50%;border:3px solid rgba(255,255,255,.35);border-top-color:#fff;animation:ospin .8s linear infinite;display:block}.spinner-sm{width:15px;height:15px;border-radius:50%;border:2px solid color-mix(in srgb,var(--accent) 30%,transparent);border-top-color:var(--accent);animation:ospin .8s linear infinite;display:inline-block;vertical-align:-2px;margin-right:6px}.btn-danger.busy,.btn-ghost.busy,.btn-play.busy{opacity:.7;pointer-events:none}.folder-nav{display:flex;align-items:center;gap:10px;margin-bottom:16px;flex-wrap:wrap}.btn-back{flex-shrink:0}.crumbs{display:flex;flex:1;min-width:0;gap:8px;overflow-x:auto;scrollbar-width:none;padding:3px 0}.crumbs::-webkit-scrollbar{display:none}.crumbs .chip{flex-shrink:0;white-space:nowrap}.folder-nav .view-actions{margin-left:auto;flex-shrink:0}
@media(max-width:640px){.folder-nav .view-actions{width:100%;justify-content:flex-end}.album-info{align-items:flex-start}.album-info .btn-play{align-self:flex-start;max-width:100%}.album-header .btn-play{white-space:normal;text-align:center;line-height:1.3}}
.party-status{display:flex;align-items:center;gap:9px;color:var(--accent-2);font-weight:700;font-size:14px;margin-bottom:10px}.party-status::before{content:"";width:9px;height:9px;border-radius:50%;background:var(--accent-2);animation:ppulse 1.6s infinite}.party-song{color:var(--text);font-size:14px;margin-bottom:8px;line-height:1.5}.party-hint{color:var(--text-faint);font-size:12px;line-height:1.5;margin:2px 0}.party-hint strong{color:var(--text-dim)}.ctrl-btn:disabled,.range:disabled{opacity:.4;pointer-events:none}@keyframes ppulse{0%{box-shadow:0 0 0 0 rgba(16,185,129,.45)}70%{box-shadow:0 0 0 6px rgba(16,185,129,0)}100%{box-shadow:0 0 0 0 rgba(16,185,129,0)}}
</style>
</head>
<body>
<div class="sidebar" id="sidebarEl">
<div class="brand"><span class="brand-logo"><img src="/favicon.ico" alt="Audiocove" draggable="false"></span><span id="brandName">Audiocove</span><button class="drawer-close" id="drawerCloseBtn" onclick="closeDrawer()" title="Close menu" aria-label="Close menu"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button></div>
<div class="nav-label">Browse</div>
<div class="nav-item active" id="nav-home" onclick="navigate('home')"><svg viewBox="0 0 24 24"><path d="M10 20v-6h4v6h5v-8h3L12 3 2 12h3v8z"/></svg>Home</div>
<div class="nav-item" id="nav-songs" onclick="navigate('songs')"><svg viewBox="0 0 24 24"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg>Songs</div>
<div class="nav-item" id="nav-albums" onclick="navigate('albums')"><svg viewBox="0 0 24 24"><path d="M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm0 16a6 6 0 1 1 0-12 6 6 0 0 1 0 12zm0-5.5A1.5 1.5 0 1 1 12 11a1.5 1.5 0 0 1 0 1.5z"/></svg>Albums</div>
<div class="nav-item" id="nav-artists" onclick="navigate('artists')"><svg viewBox="0 0 24 24"><path d="M12 12a4 4 0 1 0-4-4 4 4 0 0 0 4 4zm0 2c-2.67 0-8 1.34-8 4v2h16v-2c0-2.66-5.33-4-8-4z"/></svg>Artists</div>
<div class="nav-item" id="nav-folders" onclick="navigate('folders')"><svg viewBox="0 0 24 24"><path d="M10 4H4c-1.1 0-2 .9-2 2v12c0 1.1.9 2 2 2h16c1.1 0 2-.9 2-2V8c0-1.1-.9-2-2-2h-8l-2-2z"/></svg>Folders</div>
<div class="nav-item" id="nav-genres" onclick="navigate('genres')"><svg viewBox="0 0 24 24"><path d="M17.63 5.84C17.27 5.33 16.67 5 16 5L5 5.01C3.9 5.01 3 5.9 3 7v10c0 1.1.9 2 2 2h12c.67 0 1.3-.33 1.63-.84L22 12l-4.37-6.16z"/></svg>Genres</div>
<div class="nav-label">Play</div>
<div class="nav-item" id="nav-nowplaying" onclick="navigate('nowplaying')"><svg viewBox="0 0 24 24"><path d="M10 20h4V4h-4v16zm-6 0h4v-8H4v8zm16-12v12h4V8h-4z"/></svg>Now Playing</div>
<div class="nav-item" id="nav-queue" onclick="navigate('queue')"><svg viewBox="0 0 24 24"><path d="M3 15h18v-2H3v2zm0-4h18V9H3v2zm0-6v2h18V5H3zm0 12h18v-2H3v2z"/></svg>Queue</div>
  <div class="nav-item" id="nav-party" onclick="openPartyPanel()"><svg viewBox="0 0 24 24"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg>Listen party</div>
<div class="nav-label">Library</div>
<div class="nav-item" id="nav-favorites" onclick="navigate('favorites')"><svg viewBox="0 0 24 24"><path d="M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z"/></svg>Favorites</div>
<div class="nav-item" id="nav-playlists" onclick="navigate('playlists')"><svg viewBox="0 0 24 24"><path d="M3 13h2v-2H3v2zm0 4h2v-2H3v2zm0-8h2V7H3v2zm4 4h14v-2H7v2zm0 4h14v-2H7v2zM7 7v2h14V7H7z"/></svg>Playlists</div>
<div class="nav-item" id="nav-recent" onclick="navigate('recent')"><svg viewBox="0 0 24 24"><path d="M13 3a9 9 0 0 0-9 9H1l3.89 3.89.07.14L9 12H6a7 7 0 1 1 2.05 4.95l-1.42 1.42A9 9 0 1 0 13 3zm-1 5v5l4.28 2.54.72-1.21-3.5-2.08V8H12z"/></svg>Recently Played</div>
<div class="nav-item" id="nav-mixes" onclick="navigate('mixes')"><svg viewBox="0 0 24 24"><path d="M12 17.27 18.18 21l-1.64-7.03L22 9.24l-7.19-.61L12 2 9.19 8.63 2 9.24l5.46 4.73L5.82 21 12 17.27z"/></svg>Mixes</div>
<div class="sidebar-foot"><div><span id="footTag">Streaming from your LAN</span><br><span id="footName">Audiocove</span></div><div style="display:flex;gap:8px;margin-top:10px"><button class="about-link" id="aboutBtn" style="margin-top:0" onclick="aboutApp()">About Audiocove</button><button class="about-link" id="themeBtn" style="margin-top:0;flex-shrink:0" title="Switch theme" aria-label="Switch theme"></button></div></div>
</div>
<div class="layout">
<header class="topbar">
<button class="burger" id="burgerBtn" onclick="toggleDrawer()" title="Menu" aria-label="Menu"><svg viewBox="0 0 24 24"><path d="M3 18h18v-2H3v2zm0-5h18v-2H3v2zm0-7v2h18V6H3z"/></svg></button>
<div class="search-wrap"><svg viewBox="0 0 24 24"><path d="M9.5 3a6.5 6.5 0 1 0 4.06 11.58l4.43 4.43 1.41-1.41-4.43-4.43A6.5 6.5 0 0 0 9.5 3zm0 2a4.5 4.5 0 1 1 0 9 4.5 4.5 0 0 1 0-9z"/></svg><input type="text" id="searchInput" class="search-bar" placeholder="Search tracks, artists, albums" oninput="onSearchInput()" onkeydown="if(event.key==='Enter'){submitSearch();return false}"><button type="button" class="search-clear" id="searchClear" aria-label="Clear search" title="Clear search" onclick="clearSearch()"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button></div>
<div class="ctrl-btn" id="connCount" title="Connected devices" aria-label="Connected devices" style="cursor:default;width:auto;border-radius:24px;display:none;padding:0 10px;gap:6px"><svg style="width:18px;height:18px;fill:currentColor" viewBox="0 0 24 24"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg><span id="connCountNum">0</span></div>
<button class="ctrl-btn" id="settingsBtn" title="Settings" aria-label="Settings"><svg viewBox="0 0 24 24"><path d="M19.14 12.94c.04-.3.06-.61.06-.94 0-.32-.02-.64-.07-.94l2.03-1.58a.49.49 0 0 0 .12-.61l-1.92-3.32a.488.488 0 0 0-.59-.22l-2.39.96c-.5-.38-1.03-.7-1.62-.94l-.36-2.54a.484.484 0 0 0-.48-.41h-3.84c-.24 0-.43.17-.47.41l-.36 2.54c-.59.24-1.13.57-1.62.94l-2.39-.96c-.22-.08-.47 0-.59.22L2.74 8.87c-.12.21-.08.47.12.61l2.03 1.58c-.05.3-.09.63-.09.94s.02.64.07.94l-2.03 1.58a.49.49 0 0 0-.12.61l1.92 3.32c.12.22.37.29.59.22l2.39-.96c.5.38 1.03.7 1.62.94l.36 2.54c.05.24.24.41.48.41h3.84c.24 0 .44-.17.47-.41l.36-2.54c.59-.24 1.13-.56 1.62-.94l2.39.96c.22.08.47 0 .59-.22l1.92-3.32c.12-.22.07-.47-.12-.61l-2.01-1.58zM12 15.6A3.61 3.61 0 0 1 8.4 12c0-1.98 1.62-3.6 3.6-3.6s3.6 1.62 3.6 3.6-1.62 3.6-3.6 3.6z"/></svg></button>
</header>
<main class="content" id="mainContent"></main>
<footer class="player">
<div class="now-playing">
<div class="player-cover-box" title="Open Now Playing" onclick="navigate('nowplaying')"><svg class="ph" id="defaultIcon" viewBox="0 0 24 24"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg><img id="playerCover" src="" alt="Artwork"></div>
<div class="now-playing-info"><div class="player-title" id="playerTitle" title="Open Now Playing" onclick="navigate('nowplaying')">Not playing</div><div class="player-artist" id="playerArtist" title="Open Now Playing" onclick="navigate('nowplaying')">Select a track to begin</div></div>
</div>
<div class="player-center">
<div class="controls">
<button class="ctrl-btn" id="shuffleBtn" onclick="shuffleQueue()" title="Shuffle" aria-label="Shuffle"><svg viewBox="0 0 24 24"><path d="M10.59 9.17L5.41 4 4 5.41l5.17 5.17 1.42-1.41zM14.5 4l2.04 2.04L4 18.59 5.41 20 17.96 7.46 20 9.5V4h-5.5zm.33 9.41l-1.41 1.41 3.13 3.13L14.5 20H20v-5.5l-2.04 2.04-3.13-3.13z"/></svg></button>
<button class="ctrl-btn" id="prevBtn" onclick="prevTrack()" title="Previous" aria-label="Previous"><svg viewBox="0 0 24 24"><path d="M6 6h2v12H6V6zm3.5 6l8.5 6V6l-8.5 6z"/></svg></button>
<button class="ctrl-btn play-main" id="playBtn" onclick="togglePlay()" title="Play" aria-label="Play"><svg viewBox="0 0 24 24"><path d="M8 5v14l11-7L8 5z"/></svg></button>
<button class="ctrl-btn" id="nextBtn" onclick="nextTrack()" title="Next" aria-label="Next"><svg viewBox="0 0 24 24"><path d="M16 6h2v12h-2V6zM5 6l9.5 6L5 18V6z"/></svg></button>
<button class="ctrl-btn" id="loopBtn" onclick="toggleLoop()" title="Repeat off" aria-label="Repeat off"><svg viewBox="0 0 24 24"><path d="M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z"/></svg></button>
</div>
<div class="progress-container"><span id="currTime">0:00</span><input type="range" class="range" id="seekSlider" value="0" max="100" step="0.1" aria-label="Seek"><span id="durTime">0:00</span></div>
</div>
<div class="volume-wrap">
<button class="ctrl-btn" id="muteBtn" title="Mute" aria-label="Mute"><svg viewBox="0 0 24 24"><path d="M3 9v6h4l5 5V4L7 9H3zm13.5 3A4.5 4.5 0 0 0 14 8.13v7.74A4.5 4.5 0 0 0 16.5 12zM14 3.23v2.06a7 7 0 0 1 0 13.42v2.06a9 9 0 0 0 0-17.54z"/></svg></button>
<input type="range" class="range" id="volSlider" value="100" max="100" oninput="setVolume()" aria-label="Volume">
</div>
</footer>
</div>
<div id="drawerBackdrop" onclick="closeDrawer()"></div>
<div id="toast" class="toast"></div><audio id="audio"></audio>
<script>
var tracks=[],queue=[],queuePos=-1,queueSrc=null,currentTrackIndex=-1,loopMode=0,isSeeking=false,favorites={},playlists=[],stats={plays:{},recent:[]},recentTab='songs',currentView='home',currentParam=null,libRev=0,syncSeen=false,newsRev=0,audio=document.getElementById('audio'),historyOK=!!(window.history&&window.history.pushState),lastVolume=1,queueShuffled=false,origQueue=[],shuffleBtnId='shuffleBtn';
function svg(name){var p={home:'M10 20v-6h4v6h5v-8h3L12 3 2 12h3v8z',note:'M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z',album:'M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm0 16a6 6 0 1 1 0-12 6 6 0 0 1 0 12zm0-5.5A1.5 1.5 0 1 1 12 11a1.5 1.5 0 0 1 0 1.5z',person:'M12 12a4 4 0 1 0-4-4 4 4 0 0 0 4 4zm0 2c-2.67 0-8 1.34-8 4v2h16v-2c0-2.66-5.33-4-8-4z',heart:'M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z',heartOutline:'M16.5 3c-1.74 0-3.41.81-4.5 2.09C10.91 3.81 9.24 3 7.5 3 4.42 3 2 5.42 2 8.5c0 3.78 3.4 6.86 8.55 11.54L12 21.35l1.45-1.32C18.6 15.36 22 12.28 22 8.5 22 5.42 19.58 3 16.5 3zm-4.4 15.55l-.1.1-.1-.1C7.14 14.24 4 11.39 4 8.5 4 6.5 5.5 5 7.5 5c1.54 0 3.04.99 3.57 2.36h1.87C13.46 5.99 14.96 5 16.5 5c2 0 3.5 1.5 3.5 3.5 0 2.89-3.14 5.74-7.9 10.05z',playlist:'M3 13h2v-2H3v2zm0 4h2v-2H3v2zm0-8h2V7H3v2zm4 4h14v-2H7v2zm0 4h14v-2H7v2zM7 7v2h14V7H7z',tag:'M17.63 5.84C17.27 5.33 16.67 5 16 5L5 5.01C3.9 5.01 3 5.9 3 7v10c0 1.1.9 2 2 2h12c.67 0 1.3-.33 1.63-.84L22 12l-4.37-6.16z',sparkles:'M12 17.27 18.18 21l-1.64-7.03L22 9.24l-7.19-.61L12 2 9.19 8.63 2 9.24l5.46 4.73L5.82 21 12 17.27z',history:'M13 3a9 9 0 0 0-9 9H1l3.89 3.89.07.14L9 12H6a7 7 0 1 1 2.05 4.95l-1.42 1.42A9 9 0 1 0 13 3zm-1 5v5l4.28 2.54.72-1.21-3.5-2.08V8H12z',equalizer:'M10 20h4V4h-4v16zm-6 0h4v-8H4v8zm16-12v12h4V8h-4z',playCircle:'M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm-2 14.5v-9l6 4.5-6 4.5z',play:'M8 5v14l11-7L8 5z',pause:'M6 19h4V5H6v14zm8-14v14h4V5h-4z',loop:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z',shuffle:'M10.59 9.17L5.41 4 4 5.41l5.17 5.17 1.42-1.41zM14.5 4l2.04 2.04L4 18.59 5.41 20 17.96 7.46 20 9.5V4h-5.5zm.33 9.41l-1.41 1.41 3.13 3.13L14.5 20H20v-5.5l-2.04 2.04-3.13-3.13z',prev:'M6 6h2v12H6V6zm3.5 6l8.5 6V6l-8.5 6z',next:'M16 6h2v12h-2V6zM5 6l9.5 6L5 18V6z',volume:'M3 9v6h4l5 5V4L7 9H3zm13.5 3A4.5 4.5 0 0 0 14 8.13v7.74A4.5 4.5 0 0 0 16.5 12zM14 3.23v2.06a7 7 0 0 1 0 13.42v2.06a9 9 0 0 0 0-17.54z',volumeOff:'M16.5 12A4.5 4.5 0 0 0 14 7.97v2.21l2.45 2.45c.03-.2.05-.41.05-.63zm2.5 0c0 .94-.2 1.82-.54 2.64l1.51 1.51A8.9 8.9 0 0 0 21 12c0-4.28-2.99-7.86-7-8.77v2.06c2.89.86 5 3.54 5 6.71zM4.27 3L3 4.27 7.73 9H3v6h4l5 5v-6.73l4.25 4.25c-.67.52-1.42.93-2.25 1.18v2.06a8.99 8.99 0 0 0 3.69-1.81L19.73 21 21 19.73l-9-9L4.27 3zM12 4L9.91 6.09 12 8.18V4z',search:'M9.5 3a6.5 6.5 0 1 0 4.06 11.58l4.43 4.43 1.41-1.41-4.43-4.43A6.5 6.5 0 0 0 9.5 3zm0 2a4.5 4.5 0 1 1 0 9 4.5 4.5 0 0 1 0-9z',music:'M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z',plus:'M19 13h-6v6h-2v-6H5v-2h6V5h2v6h6v2z',close:'M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z',edit:'M3 17.25V21h3.75L17.81 9.94l-3.75-3.75L3 17.25zM20.71 7.04a.996.996 0 0 0 0-1.41l-2.34-2.34a.996.996 0 0 0-1.41 0l-1.83 1.83 3.75 3.75 1.83-1.83z',trash:'M6 19a2 2 0 0 0 2 2h8a2 2 0 0 0 2-2V7H6v12zm3-9h2v8H9v-8zm4 0h2v8h-2v-8zM15.5 4l-1-1h-5l-1 1H5v2h14V4z',lyrics:'M6 14h4v-2H6zm10.875-2.875Q16 10.25 16 9t.875-2.125T19 6q.275 0 .513.05t.487.125V1h4v2h-2v6q0 1.25-.875 2.125T19 12t-2.125-.875M6 11h7V9H6zm0-3h7V6H6zm0 10l-4 4V4q0-.825.588-1.412T4 2h11q.825 0 1.413.588T17 4v.425q-1.375.6-2.187 1.838T14 9t.813 2.738T17 13.575V16q0 .825-.587 1.413T15 18z',folder:'M10 4H4c-1.1 0-2 .9-2 2v12c0 1.1.9 2 2 2h16c1.1 0 2-.9 2-2V8c0-1.1-.9-2-2-2h-8l-2-2z',up:'M4 12l1.41 1.41L11 7.83V20h2V7.83l5.58 5.59L20 12l-8-8-8 8z',download:'M5 20h14v-2H5v2zM19 9h-4V3H9v6H5l7 7 7-7z',back:'M20 11H7.83l5.59-5.59L12 4l-8 8 8 8 1.41-1.41L7.83 13H20v-2z',dots:'M12 8c1.1 0 2-.9 2-2s-.9-2-2-2-2 .9-2 2 .9 2 2 2zm0 2c-1.1 0-2 .9-2 2s.9 2 2 2 2-.9 2-2-.9-2-2-2zm0 6c-1.1 0-2 .9-2 2s.9 2 2 2 2-.9 2-2-.9-2-2-2z',sun:'M6.76 4.84l-1.8-1.79-1.41 1.41 1.79 1.79 1.42-1.41zM4 10.5H1v2h3v-2zm9-9.95h-2V3.5h2V.55zm7.45 3.91l-1.41-1.41-1.79 1.79 1.41 1.41 1.79-1.79zm-3.21 13.7l1.79 1.8 1.41-1.41-1.8-1.79-1.4 1.4zM20 10.5v2h3v-2h-3zm-8-5c-3.31 0-6 2.69-6 6s2.69 6 6 6 6-2.69 6-6-2.69-6-6-6zm-1 16.95h2V19.5h-2v2.95zm-7.45-3.91l1.41 1.41 1.79-1.8-1.41-1.41-1.79 1.8z',moon:'M12 3c-4.97 0-9 4.03-9 9s4.03 9 9 9 9-4.03 9-9c0-.46-.04-.92-.1-1.36-.98 1.37-2.58 2.26-4.4 2.26-2.98 0-5.4-2.42-5.4-5.4 0-1.81.89-3.42 2.26-4.4-.44-.06-.9-.1-1.36-.1z',groups:'M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z',stop:'M6 6h12v12H6z',logout:'M17 7l-1.41 1.41L18.17 11H8v2h10.17l-2.58 2.58L17 17l5-5zM4 5h8V3H4c-1.1 0-2 .9-2 2v14c0 1.1.9 2 2 2h8v-2H4V5z'};return '<svg class="ic" viewBox="0 0 24 24" aria-hidden="true"><path d="'+p[name]+'"/></svg>'}
var curTheme='dark',allowDownloads=true,dlhost=isLocal();
function readTheme(){try{var t=localStorage.getItem('audiocoveTheme');if(t==='light'||t==='dark')return t}catch(e){}return curTheme}
function applyTheme(t){curTheme=t;document.body.classList.toggle('light',t==='light');var m=document.querySelector('meta[name="theme-color"]');if(m)m.setAttribute('content',t==='light'?'#f3f4f6':'#0c0d10');try{localStorage.setItem('audiocoveTheme',t)}catch(e){}updateThemeBtn()}function toggleTheme(){applyTheme(curTheme==='light'?'dark':'light')}function updateThemeBtn(){var b=document.getElementById('themeBtn');if(!b)return;var light=curTheme==='light';b.innerHTML=svg(light?'moon':'sun');var t=light?'Switch to dark theme':'Switch to light theme';b.title=t;b.setAttribute('aria-label',t)}
function setPlayLoading(on){var pb=document.getElementById('playBtn');if(!pb)return;if(on){pb.innerHTML='<span class="spin"></span>'}else{pb.innerHTML=svg(!audio.paused?'pause':'play');pb.setAttribute('aria-label',audio.paused?'Play':'Pause');pb.setAttribute('title',audio.paused?'Play':'Pause')}}
function setSavingBtn(b,on,label){if(!b)return;b.disabled=on;if(on){if(!b.dataset.icon)b.dataset.icon=b.innerHTML;b.innerHTML='<span class="spinner-sm"></span>'+(label||'Saving...')}else{if(b.dataset.icon)b.innerHTML=b.dataset.icon;b.dataset.icon='';b.disabled=false}b.classList.toggle('busy',on)}
function refreshDlStatus(){var x=new XMLHttpRequest();x.open('GET','/api/dlstatus',true);x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);allowDownloads=!!d.allow;dlhost=!!(d.host||isLocal())}catch(e){}}};x.send()}
function downloadTrack(id){if(!allowDownloads){showToast('Downloads are disabled by this server.');return}var a=document.createElement('a');a.href='/api/download?path='+encodeURIComponent(id);a.download='';document.body.appendChild(a);a.click();setTimeout(function(){a.remove()},200)}
var partyState={stream:null,djTimer:null,active:false,isDj:false,joined:false,listeners:0,lastEv:null,at:0,follow:null,tapUnlocked:false,steady:false,stall:0};
function openPartyPanel(){if(document.getElementById('partyModal'))return;var back=document.createElement('div');back.className='modal-backdrop';back.id='partyModal';back.innerHTML='<div class="modal"><div class="modal-head"><div class="modal-title">'+svg('groups')+' Listen party</div><button class="modal-x" data-x="x" aria-label="Close" title="Close"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button></div><div class="modal-body" id="partyBody"></div><div class="modal-actions" id="partyActions"></div></div>';back.addEventListener('click',function(e){if(e.target===back)back.remove()});back.querySelector('[data-x="x"]').onclick=function(){back.remove()};document.body.appendChild(back);setTimeout(function(){back.classList.add('show')},10);partyStatus()}
function partyStatus(){var x=new XMLHttpRequest();x.open('GET','/api/party/status',true);x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);partyState.active=!!d.active;partyState.listeners=d.listeners||0;if(d.active){partyState.lastEv={track:d.track||'',pos:Number(d.pos)||0,playing:!!d.playing,dur:Number(d.dur)||0};partyState.at=Date.now();partyState.isDj=isLocal()&&!!d.active}else{partyState.lastEv=null}partyRenderPanel()}catch(e){}}};x.send()}
function partyRenderPanel(){var bd=document.getElementById('partyBody'),ac=document.getElementById('partyActions');if(!bd||!ac)return;var st=partyState;var t=null;if(st.lastEv&&st.lastEv.track)t=trackById(st.lastEv.track);var nowName=t?(escapeHtml(t.title)+' - '+escapeHtml(t.artist)):'Nothing playing yet';function bind(mm){for(var k in mm){var b=ac.querySelector('[data-p="'+k+'"]');if(b)b.onclick=mm[k]}}if(!st.active){if(isLocal()){bd.innerHTML='<div style="line-height:1.6;color:var(--text);font-size:14px;margin-bottom:10px">Start a listen party and every device connected to this server follows your playback in sync.</div><div class="party-hint">You are the DJ. Play any song as usual - the party follows you, and everyone hears it on their own device.</div>';ac.innerHTML='<button class="btn-play" data-p="start">'+svg('play')+' Start party</button>';bind({start:partyStart})}else{bd.innerHTML='<div style="line-height:1.6;color:var(--text);font-size:14px;margin-bottom:10px">No listen party is running right now.</div><div class="party-hint">Ask the person who runs the server to start one, then join from here so your playback follows the DJ.</div>';ac.innerHTML=''}}else if(st.isDj){bd.innerHTML='<div class="party-status">Live now</div><div class="party-song">'+nowName+'</div><div class="party-hint"><strong>'+st.listeners+'</strong> listening</div><div class="party-hint">Everyone is following your playback. You drive - play, pause, seek or pick a new song as usual.</div>';ac.innerHTML='<button class="btn-danger" data-p="stop">'+svg('stop')+' Stop party</button>';bind({stop:partyStop})}else if(st.joined){bd.innerHTML='<div class="party-status">Following the DJ</div><div class="party-song">'+nowName+'</div><div class="party-hint"><strong>'+st.listeners+'</strong> listening</div><div class="party-hint">Your playback is synced to the DJ. Leave the party to control your own playback again.</div>';ac.innerHTML='<button class="btn-ghost" data-p="leave">'+svg('logout')+' Leave party</button>';bind({leave:partyLeave})}else{bd.innerHTML='<div class="party-status">Host is live now</div><div class="party-song">'+nowName+'</div><div class="party-hint"><strong>'+st.listeners+'</strong> listening</div><div class="party-hint">Join and your playback will follow the DJ in sync.</div>';ac.innerHTML='<button class="btn-play" data-p="join">'+svg('groups')+' Join party</button>';bind({join:partyJoin})};refreshNpPartyChip()}
function partyStart(){var x=new XMLHttpRequest();x.open('POST','/api/party/start',true);x.onload=function(){if(x.status>=200&&x.status<300){partyState.active=true;partyState.isDj=true;partyState.joined=true;partyEnsureStream();partyDjBind(true);partyReportNow();partyRenderPanel();partyUpdateControls();showToast('Party started - everyone can join now')}else{showToast('Could not start the party')}};x.onerror=function(){showToast('Connection error')};x.send()}
function partyStop(){var x=new XMLHttpRequest();x.open('POST','/api/party/stop',true);x.onload=function(){partyTeardown('The party has ended')};x.onerror=function(){partyTeardown(null)};x.send()}
function partyUpdateControls(){var dis=partyState.joined&&!partyState.isDj&&partyState.steady;var ids=['shuffleBtn','prevBtn','nextBtn','loopBtn','seekSlider'];for(var i=0;i<ids.length;i++){var el=document.getElementById(ids[i]);if(el)el.disabled=dis}var pb=document.getElementById('playBtn');if(pb)pb.disabled=dis}
function partyClosePanel(){var b=document.getElementById('partyModal');if(b)b.remove()}
function partyJoin(){partyState.joined=true;partyEnsureStream();partyUpdateControls();partyClosePanel();closeDrawer();setPlayIcon(false);setTimeout(function(){if(partyState.joined)showToast('Tap play to start listening')},700)}
function partyLeave(){partyTeardown(null);partyUpdateControls();partyClosePanel()}
function partyTeardown(msg){partyDjBind(false);if(partyState.stream){try{partyState.stream.close()}catch(e){};partyState.stream=null}partyFollowReset();partyState.active=false;partyState.isDj=false;partyState.joined=false;partyState.listeners=0;partyState.lastEv=null;partyState.tapUnlocked=false;partyState.steady=false;partyState.stall=0;partyUpdateControls();if(msg)showToast(msg);partyRenderPanel()}
function partyDjBind(on){if(on){if(partyState.djTimer)return;partyState.djTimer=setInterval(partyReportNow,1000)}else{if(partyState.djTimer){clearInterval(partyState.djTimer);partyState.djTimer=null}}}
function partyReportNow(){if(!partyState.active||!partyState.isDj)return;var i=currentTrackIndex,t=tracks[i];if(!t||!t.id)return;var x=new XMLHttpRequest();x.open('POST','/api/party/report',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d.listeners!==undefined)partyState.listeners=d.listeners}catch(e){}}};x.onerror=function(){};x.send(JSON.stringify({trackId:t.id,pos:audio.currentTime||0,playing:!audio.paused,dur:audio.duration||0}))}
function partyEnsureStream(){if(partyState.stream)return;var es=new EventSource('/api/party/stream');partyState.stream=es;es.onmessage=function(e){var ev={};try{ev=JSON.parse(e.data)}catch(err){}partyOnStream(ev)};es.onerror=function(){}}
function partyOnStream(ev){if(ev.active===false){var was=partyState.joined||partyState.active;partyFollowReset();partyState.active=false;partyState.isDj=false;partyState.joined=false;partyState.listeners=0;partyState.lastEv=null;partyState.tapUnlocked=false;partyState.steady=false;partyState.stall=0;if(was)showToast('The party has ended');partyUpdateControls();partyRenderPanel();return}partyState.active=true;partyState.listeners=ev.listeners||0;if(isLocal())partyState.isDj=true;if(partyState.joined&&!isLocal()){partyState.lastEv=ev;partyState.at=Date.now();partyFollowEv(ev)}partyRenderPanel()}
function partyFollowEv(ev){var t=trackById(ev.track||'');if(!t){partyFollowReset();return}if(partyState.follow&&partyState.follow.trackId===t.id){partyFollowTick();return}partyFollowReset();var f={trackId:t.id,seeking:true,timer:null,meta:null};partyState.follow=f;f.meta=function(){partyFollowMeta(f,ev)};audio.addEventListener('loadedmetadata',f.meta);var idx=findTrackIndex(t.id);if(idx>=0)currentTrackIndex=idx;setTextMarquee(document.getElementById('playerTitle'),t.title);setTextMarquee(document.getElementById('playerArtist'),t.artist);var img=document.getElementById('playerCover'),def=document.getElementById('defaultIcon');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};img.src='/api/cover?path='+encodeURIComponent(t.id);if(!(partyState.tapUnlocked&&!audio.paused)){try{audio.pause()}catch(e){}}try{audio.playbackRate=1}catch(e){}audio.src='/audio/'+t.urlPath;f.timer=setInterval(partyFollowTick,1000)}
function partyFollowMeta(f,ev){var p=Number(ev.pos)||0,d=Number(ev.dur)||0;if(d>1&&p>=d-1)p=Math.max(0,d-1);if(p<0)p=0;try{audio.currentTime=p}catch(e){}f.seeking=false;if(ev.playing&&partyState.tapUnlocked){audio.play().catch(function(){})}else{try{audio.pause()}catch(e){}if(partyState.steady){partyState.steady=false;partyUpdateControls()}}var t=trackById(ev.track||'');if(t)markPlaying(t.id);refreshNowPlayingUI()}
function partyFollowTick(){var f=partyState.follow;if(!f||f.seeking||!partyState.active)return;var ev=partyState.lastEv;if(!ev)return;var dt=Math.max(0,(Date.now()-(partyState.at||Date.now()))/1000);var target=Number(ev.pos)+(ev.playing?dt:0);var cur=audio.currentTime||0;if(ev.playing){if(!partyState.tapUnlocked){try{if(!audio.paused)audio.pause()}catch(e){}}else if(audio.paused){partyState.stall++;if(partyState.stall>2){partyState.steady=false;partyUpdateControls();partyState.stall=0;showToast('Playback paused - tap play to keep listening')}audio.play().catch(function(){})}else{partyState.stall=0}}else{try{if(!audio.paused)audio.pause()}catch(e){}partyState.stall=0}var dx=target-cur;if(Math.abs(dx)>1.5){try{audio.currentTime=Math.max(0,target)}catch(e){}try{audio.playbackRate=1}catch(e){}f.seeking=true;setTimeout(function(){if(partyState.follow===f)f.seeking=false},700)}else if(ev.playing&&partyState.tapUnlocked){try{audio.playbackRate=dx>0.3?1.05:(dx<-0.3?0.95:1)}catch(e){}}}
function partyFollowReset(){if(partyState.follow){var f=partyState.follow;if(f.timer){clearInterval(f.timer)}if(f.meta){audio.removeEventListener('loadedmetadata',f.meta)}try{audio.playbackRate=1}catch(e){}partyState.follow=null}}
function paintRange(el){var mn=parseFloat(el.min||'0')||0,mx=parseFloat(el.max||'100')||100,v=parseFloat(el.value||'0')||0;var pct=mx>mn?Math.max(0,Math.min(100,((v-mn)/(mx-mn))*100)):0;el.style.setProperty('--fill',pct+'%')}
function showToast(s){var t=document.getElementById('toast');t.innerHTML=escapeHtml(s);t.className='toast show';clearTimeout(t._t);t._t=setTimeout(function(){t.className='toast'},2200)}
// The applied query, not the raw input. Searching used to run on every
// keystroke, so the box and the results were always the same thing. Now
// typing only edits the box; the results change when Enter is pressed, so
// searchQuery has to report what was actually searched for, otherwise the
// song and album views would filter against text that was never submitted.
var appliedSearch='';
function searchQuery(){return appliedSearch}
function matchesQuery(t,q){if(!q)return true;return t.title.toLowerCase().indexOf(q)>=0||t.artist.toLowerCase().indexOf(q)>=0||t.album.toLowerCase().indexOf(q)>=0||(t.genre?t.genre.toLowerCase().indexOf(q)>=0:false)}
function filterList(list){var q=searchQuery(),out=[];for(var i=0;i<list.length;i++)if(matchesQuery(list[i],q))out.push(list[i]);return out}
function favoriteTracks(){var out=[];for(var i=0;i<tracks.length;i++)if(favorites[tracks[i].id])out.push(tracks[i]);return out}
function albumKey(artist,album){return artist+'\u0000'+album}
function emptyHtml(msg){return '<div class="empty">'+svg('music')+'<span>'+escapeHtml(msg)+'</span></div>'}
function sec(title,cnt,body){return '<div class="sec"><div class="sec-title">'+escapeHtml(title)+(cnt?'<span class="cnt">'+cnt+'</span>':'')+'</div>'+body+'</div>'}
function playCount(id){return stats.plays[id]||0}
function trackById(id){for(var i=0;i<tracks.length;i++)if(tracks[i].id===id)return tracks[i];return null}
function updateNav(v){var map={home:'home',songs:'songs',albums:'albums',albumDetail:'albums',artists:'artists',artistDetail:'artists',folders:'folders',folderDetail:'folders',genres:'genres',genreDetail:'genres',favorites:'favorites',playlists:'playlists',playlistDetail:'playlists',recent:'recent',mixes:'mixes',nowplaying:'nowplaying',queue:'queue'};var id=map[v]||'home';var a=['home','songs','albums','artists','folders','genres','favorites','playlists','recent','mixes','nowplaying','queue'];for(var i=0;i<a.length;i++){var e=document.getElementById('nav-'+a[i]);if(e)e.className='nav-item'+(a[i]===id?' active':'')}}
function toggleDrawer(){var sb=document.getElementById('sidebarEl'),ov=document.getElementById('drawerBackdrop');var open=sb.classList.toggle('open');if(ov)ov.classList.toggle('show',open)}
function closeDrawer(){var sb=document.getElementById('sidebarEl');if(sb)sb.classList.remove('open');var ov=document.getElementById('drawerBackdrop');if(ov)ov.classList.remove('show')}
function navigate(v,p,replace){p=p||null;closeDrawer();saveScroll();var hash='#'+v+(p?'/'+encodeURIComponent(p):'');if(historyOK&&!replace)window.history.pushState({view:v,param:p},'',hash);else if(!historyOK)window.location.hash=hash;scrollPositions[scrollKey(v,p)]=0;renderView(v,p)}
window.onpopstate=function(e){if(e.state&&e.state.view)renderView(e.state.view,e.state.param);else routeFromHash()};
function routeFromHash(){var h=window.location.hash.substring(1),parts=h.split('/'),v=parts[0]||'home';if((v==='albumDetail'||v==='playlistDetail'||v==='artistDetail')&&parts.length>1)renderView(v,decodeURIComponent(parts.slice(1).join('/')));else renderView(v,null)}
function refreshSongs(after){var xhr=new XMLHttpRequest();xhr.open('GET','/api/songs',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){try{tracks=JSON.parse(xhr.responseText)||[];if(after)after()}catch(e){showToast('Could not read library')}}else showToast('Could not load music library')};xhr.onerror=function(){showToast('Connection error')};xhr.send()}
function syncLibrary(){var x=new XMLHttpRequest();x.open('GET','/api/scancheck',true);x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d.rev===undefined&&d.news===undefined)return;var nd=(d.news===undefined?0:d.news);if(!syncSeen){syncSeen=true;libRev=d.rev||0;newsRev=nd;return}if(d.rev!==undefined&&d.rev!==libRev){libRev=d.rev;refreshSongs(function(){renderView(currentView,currentParam)})}if(nd!==newsRev){newsRev=nd;fetchNews()}}catch(e){}}};x.onerror=function(){};x.send()}
function fetchNews(){var x=new XMLHttpRequest();x.open('GET','/api/news',true);x.onload=function(){if(x.status>=200&&x.status<300){try{showLibraryNews(JSON.parse(x.responseText))}catch(e){}}};x.send()}
function showLibraryNews(n){var adds=(n.adds||[]).length,removed=n.removed||0,h;if(adds>0)h='<div class="toast-line">New music added. Refresh to update the library.</div><div class="toast-actions"><button class="toast-btn ghost" onclick="dismissNews()">Dismiss</button><button class="toast-btn" onclick="dismissNews();location.reload()">Refresh</button></div>';else if(removed>0)h='<div class="toast-line">Music removed. Refresh to update the library.</div><div class="toast-actions"><button class="toast-btn ghost" onclick="dismissNews()">Dismiss</button><button class="toast-btn" onclick="dismissNews();location.reload()">Refresh</button></div>';else return;var t=document.getElementById('toast');clearTimeout(t._t);t.innerHTML=h;t.className='toast show';t._t=setTimeout(function(){t.className='toast'},10000)}
function dismissNews(){var t=document.getElementById('toast');t.className='toast'}
function init(){applyTheme(readTheme());refreshDlStatus();var tb=document.getElementById('themeBtn');if(tb)tb.onclick=toggleTheme;loadFavorites();loadPlaylists();loadStats();setInterval(syncLibrary,5000);pushStream();setupSeekSlider();bindProgressResync();loadVolume();audio.addEventListener('timeupdate',syncTimeUI);audio.addEventListener('loadedmetadata',syncTimeUI);audio.addEventListener('seeked',syncTimeUI);document.getElementById('muteBtn').onclick=toggleMute;document.getElementById('settingsBtn').onclick=openSettings;if(isLocal())document.getElementById('settingsBtn').style.display='inline-flex';bindMediaSession();audio.addEventListener('play',function(){saveSession(true)});audio.addEventListener('pause',function(){saveSession(false);setPlayIcon(false);if(partyState.isDj)partyReportNow()});audio.addEventListener('ended',function(){if(loopMode===2){audio.currentTime=0;audio.play();saveSession(true)}else if(queuePos>=0&&(queuePos+1<queue.length||loopMode===1)){playQueuePos(loopMode===1&&queuePos+1>=queue.length?0:queuePos+1)}else{setPlayIcon(false);saveSession(false)}});var retryCount=0;audio.addEventListener('play',function(){retryCount=0;setPlayIcon(true);if(partyState.isDj)partyReportNow()});audio.addEventListener('error',function(){if(!audio.src)return;retryCount++;if(retryCount>6)return;setTimeout(function(){if(audio.paused){if(queuePos>=0&&queuePos+1<queue.length)playQueuePos(queuePos+1);else{audio.load();audio.play()}}},1500)});setInterval(function(){if(!audio.paused)saveSession(true)},5000);try{if(navigator.sendBeacon){setInterval(function(){navigator.sendBeacon('/api/keepalive')},15000);window.addEventListener('pagehide',function(){navigator.sendBeacon('/api/keepalive')})}}catch(e){}try{var devId=(function(){try{if(!localStorage.getItem('ac_cid'))localStorage.setItem('ac_cid',Math.random().toString(36).slice(2)+Date.now().toString(36));return localStorage.getItem('ac_cid')}catch(e){return 'd'+Math.random().toString(36).slice(2)+Date.now().toString(36)}})();(function pingConn(){try{if(navigator.sendBeacon){navigator.sendBeacon('/api/conn/ping',new Blob([JSON.stringify({id:devId})],{type:'application/json'}))}else{var xp=new XMLHttpRequest();xp.open('POST','/api/conn/ping',true);xp.setRequestHeader('Content-Type','application/json');xp.send(JSON.stringify({id:devId}))}}catch(e){}setTimeout(pingConn,12000)})();var pingGone=function(){try{if(navigator.sendBeacon){navigator.sendBeacon('/api/conn/ping',new Blob([JSON.stringify({id:devId,gone:true})],{type:'application/json'}))}else{var xg=new XMLHttpRequest();xg.open('POST','/api/conn/ping',true);xg.setRequestHeader('Content-Type','application/json');xg.send(JSON.stringify({id:devId,gone:true}))}}catch(e){}};window.addEventListener('pagehide',pingGone)}catch(e){}if(isLocal()){setInterval(function(){var xc=new XMLHttpRequest();xc.open('GET','/api/config',true);xc.onload=function(){if(xc.status>=200&&xc.status<300){try{var dc=JSON.parse(xc.responseText);var el=document.getElementById('connCount'),qn=document.getElementById('connCountNum');if(el&&qn){if(dc.connections!==undefined){qn.textContent=dc.connections||0;el.style.display='flex'}else{el.style.display='none'}}}catch(e){}}};xc.send()},5000)}var xhr=new XMLHttpRequest();xhr.open('GET','/api/config',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){try{applyServerInfo(JSON.parse(xhr.responseText))}catch(e){}}};xhr.onerror=function(){};xhr.send();refreshSongs(restoreSessionThenGo)}
function restoreSessionThenGo(){restoreSession();routeFromHash()}
function saveSession(playing){if(currentTrackIndex<0||!tracks.length||!audio.src)return;var t=tracks[currentTrackIndex];var ids=[];for(var i=0;i<queue.length;i++)ids.push(queue[i]);var s={id:t.id,time:audio.currentTime||0,dur:audio.duration||0,playing:!!playing,queueIds:ids,ts:Date.now()};try{localStorage.setItem('audiocoveSession',JSON.stringify(s))}catch(e){}}
function restoreSession(){var s=null;try{s=JSON.parse(localStorage.getItem('audiocoveSession')||'null')}catch(e){}if(!s||!s.id)return;var idx=findTrackIndex(s.id);if(idx<0)return;var t=tracks[idx];var q=[];if(Array.isArray(s.queueIds)){for(var i=0;i<s.queueIds.length;i++){if(findTrackIndex(s.queueIds[i])>=0&&q.indexOf(s.queueIds[i])<0)q.push(s.queueIds[i])}}if(!q.length)q.push(t.id);var p=q.indexOf(t.id);if(p<0)p=0;queue=q;queuePos=p;currentTrackIndex=idx;var img=document.getElementById('playerCover'),def=document.getElementById('defaultIcon');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};var coverUrl='/api/cover?path='+encodeURIComponent(t.id);img.src=coverUrl;setTextMarquee(document.getElementById('playerTitle'),t.title);setTextMarquee(document.getElementById('playerArtist'),t.artist);audio.src='/audio/'+t.urlPath;setPlayIcon(false);markPlaying(t.id);refreshNowPlayingUI();updateMediaSession(t,coverUrl);var resume=!!s.playing,needTime=s.time>0?''+s.time:'',applied=false,appliedTimer=null;function applySession(){if(applied)return;applied=true;if(appliedTimer){clearTimeout(appliedTimer);appliedTimer=null}audio.removeEventListener('loadedmetadata',applySession,false);var cur=tracks[currentTrackIndex];if(!cur||cur.id!==t.id)return;if(needTime){try{audio.currentTime=parseFloat(needTime)}catch(e){}}if(resume){setPlayLoading(true);audio.play().then(function(){setPlayLoading(false);setPlayIcon(true)}).catch(function(){setPlayLoading(false);setPlayIcon(false);showToast('Press play to resume last song')})}}if(audio.readyState>=1)appliedTimer=setTimeout(applySession,60);audio.addEventListener('loadedmetadata',applySession,false);if(currentView==='nowplaying')renderView('nowplaying',currentParam)}
function isLocal(){var h=location.hostname;return h==='localhost'||h==='127.0.0.1'||h==='::1'||h==='[::1]'}
function applyServerInfo(info){var name=(info&&info.name)||'Audiocove';var setTitle=name+' (music server)';if(document.title.indexOf(name)!==0)document.title=setTitle;var b=document.getElementById('brandName');if(b)b.textContent=name;var f=document.getElementById('footName');if(f)f.textContent=name+(isLocal()?(' on port '+(info.port||8085)):'');var tg=document.getElementById('footTag');if(tg)tg.textContent=isLocal()?'Streaming from your LAN':'Connected to'}
function loadFavorites(){try{var f=localStorage.getItem('audiocoveFavorites');if(f)favorites=JSON.parse(f)||{}}catch(e){favorites={}}}
function saveFavorites(){try{localStorage.setItem('audiocoveFavorites',JSON.stringify(favorites))}catch(e){}}
function loadPlaylists(){try{playlists=JSON.parse(localStorage.getItem('audiocovePlaylists'))||[]}catch(e){playlists=[]}if(!(playlists instanceof Array))playlists=[]}
function savePlaylists(){try{localStorage.setItem('audiocovePlaylists',JSON.stringify(playlists))}catch(e){}}
function loadStats(){try{var s=JSON.parse(localStorage.getItem('audiocoveStats'));stats=s&&s.plays?s:{plays:(s&&s.plays)||{},recent:(s&&s.recent)||[]}}catch(e){stats={plays:{},recent:[]}}}
function recordPlay(id){if(!id)return;stats.plays[id]=(stats.plays[id]||0)+1;var r=stats.recent;var ix=r.indexOf(id);if(ix>=0)r.splice(ix,1);r.unshift(id);if(r.length>60)r.length=60;try{localStorage.setItem('audiocoveStats',JSON.stringify(stats))}catch(e){}}
function scrollKey(v,p){return (v||'')+'|'+(p||'')}var scrollPositions={};function saveScroll(){if(!currentView)return;var m=document.getElementById('mainContent');scrollPositions[scrollKey(currentView,currentParam)]=m?m.scrollTop:0}function renderView(view,param){saveScroll();currentView=view;currentParam=param||null;updateNav(view);closeTrackMenu();var c=document.getElementById('mainContent');if(!tracks.length&&view!=='nowplaying'){c.innerHTML='<div class="view-header"><h2>'+escapeHtml(titleFor(view))+'</h2></div>'+emptyHtml('No music yet. Put audio files in the music folder, then refresh.');return}if(view==='home'){renderHome(c)}else if(view==='songs'){renderTrackTable(c,filterList(tracks),'No songs match your search.','Songs','<button class="btn-play" id="playSongsBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="songsShuffleBtn">'+svg('shuffle')+' Shuffle</button>');var pS=document.getElementById('playSongsBtn');if(pS)pS.onclick=function(){var arr=filterList(tracks);if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};var sSb=document.getElementById('songsShuffleBtn');if(sSb)sSb.onclick=function(){var arr=shuffled(filterList(tracks));if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id);showToast('Shuffled '+arr.length+' songs')}}else if(view==='albums'){renderAlbums(c)}else if(view==='albumDetail'){renderAlbum(c,param)}else if(view==='artists'){renderArtists(c)}else if(view==='artistDetail'){renderArtist(c,param)}else if(view==='genres'){renderGenres(c)}else if(view==='genreDetail'){renderGenre(c,param)}else if(view==='folders'){renderFolders(c)}else if(view==='folderDetail'){renderFolder(c,param)}else if(view==='favorites'){var favAll=favoriteTracks();if(!favAll.length)c.innerHTML='<div class="view-header"><h2>Favorites</h2></div>'+emptyHtml('No favorites yet. Tap the heart on a track.');else{renderTrackTable(c,filterList(favAll),'No matching favorites.','Favorites','<button class="btn-play" id="favPlayBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="favShuffleBtn">'+svg('shuffle')+' Shuffle</button>');var fp=document.getElementById('favPlayBtn');if(fp)fp.onclick=function(){var arr=filterList(favAll);if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};var fs=document.getElementById('favShuffleBtn');if(fs)fs.onclick=function(){var arr=shuffled(filterList(favAll));if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id);showToast('Shuffled '+arr.length+' songs')}}}else if(view==='playlists'){renderPlaylists(c)}else if(view==='playlistDetail'){renderPlaylist(c,param)}else if(view==='recent'){renderRecent(c)}else if(view==='mixes'){renderMixes(c)}else if(view==='nowplaying'){renderNowPlaying(c)}else if(view==='queue'){renderQueue(c)}var st=scrollPositions[scrollKey(view,param)]||0;if(st)c.scrollTop=st}
function titleFor(v){var m={home:'Home',songs:'Songs',albums:'Albums',artists:'Artists',folders:'Folders',genres:'Genres',favorites:'Favorites',playlists:'Playlists',recent:'Recently Played',mixes:'Mixes',nowplaying:'Now Playing',mixes:'Mixes',nowplaying:'Now Playing',queue:'Queue'};return m[v]||'Music'}
function renderTrackTable(c,list,emptyMsg,title,actions){var header=title?'<div class="view-header"><h2>'+escapeHtml(title)+'</h2>'+(actions?'<div class="view-actions">'+actions+'</div>':'')+'</div>':'';if(!list.length){c.innerHTML=header+(searchQuery()?emptyHtml(emptyMsg):emptyHtml('No songs to show.'));return}c.innerHTML=header+'<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';renderTrackRows(list)}
function renderTrackRows(list,queueSource,mode,plId,tbodyId){var tbody=document.getElementById(tbodyId||'tBody');if(!tbody)return;var source=queueSource||list;tbody.innerHTML='';for(var i=0;i<list.length;i++){(function(t,n){var isPlaying=tracks[currentTrackIndex]&&tracks[currentTrackIndex].id===t.id;var tr=document.createElement('tr');tr.className='track-row'+(isPlaying?' playing':'');tr.setAttribute('data-id',t.id);var fav=favorites[t.id];var acts;if(mode==='pl'){acts='<button class="min-btn" data-x="del" title="Remove from playlist" aria-label="Remove from playlist">'+svg('close')+'</button><button class="fav-btn'+(fav?' faved shown':'')+'" data-x="fav" title="Favorite" aria-label="Favorite">'+(fav?svg('heart'):svg('heartOutline'))+'</button>'}else{acts='<button class="min-btn" data-x="add" title="More options" aria-label="More options">'+svg('dots')+'</button><button class="fav-btn'+(fav?' faved shown':'')+'" data-x="fav" title="Favorite" aria-label="Favorite">'+(fav?svg('heart'):svg('heartOutline'))+'</button>'}tr.innerHTML='<td class="idx-cell"><span class="idx">'+(n+1)+'</span><span class="row-play">'+svg('play')+'</span><span class="row-playing">'+svg('equalizer')+'</span></td><td class="track-title">'+escapeHtml(t.title)+'</td><td>'+escapeHtml(t.artist)+'</td><td>'+escapeHtml(t.album)+'</td><td class="acts-cell">'+acts+'</td>';tr.onclick=function(){playFromList(source,t.id,(mode==='pl'&&plId)?{type:'playlist',id:plId}:null)};var bs=tr.getElementsByTagName('button');for(var bi=0;bi<bs.length;bi++){bs[bi].onclick=function(e){if(e)e.stopPropagation();var x=this.getAttribute('data-x');if(x==='add')openTrackMenu(this,t);else if(x==='del')removeFromPlaylistId(plId,t.id);else toggleFav(t.id,this)}}tbody.appendChild(tr);if(window.innerWidth<=640){var tc=tr.querySelector('.track-title'),ac=tr.cells[2];if(ac)setTextMarquee(ac,t.artist||'');setTextMarquee(tc,t.title||'')}})(list[i],i)}}
function tracksYear(list){if(!list||!list.length)return 0;var m={},best=0,bestN=0;for(var i=0;i<list.length;i++){var y=list[i]&&list[i].year;if(!y)continue;m[y]=(m[y]||0)+1;if(m[y]>bestN){bestN=m[y];best=y}}return best}
function albumTracks(key){var sep=key.indexOf('\u0000'),artist=sep>=0?key.substring(0,sep):'',album=sep>=0?key.substring(sep+1):key,arr=[];for(var i=0;i<tracks.length;i++)if(tracks[i].artist===artist&&tracks[i].album===album)arr.push(tracks[i]);return {artist:artist,album:album,tracks:arr}}
function albumKeysFromList(list){var m={},keys=[];for(var i=0;i<list.length;i++){var t=list[i];if(!t)continue;var key=albumKey(t.artist,t.album);if(!m[key]){m[key]=1;keys.push(key)}}return keys}
function albumGridHtml(keys){var html='<div class="album-grid">';for(var j=0;j<keys.length;j++){var item=albumTracks(keys[j]).tracks[0];if(!item)continue;html+='<div class="album-card" data-album="'+escapeAttr(item.album)+'" data-artist="'+escapeAttr(item.artist)+'"><div class="cover-wrap"><span class="cover-ph" aria-hidden="true">'+svg('note')+'</span><img src="/api/cover?path='+encodeURIComponent(item.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"><span class="cover-play" aria-hidden="true">'+svg('play')+'</span></div><div class="album-name">'+escapeHtml(item.album)+'</div><div class="album-artist">'+escapeHtml(item.artist)+'</div></div>'}return html+'</div>'}
function bindAlbumGrid(root){if(!root)return;var cards=root.getElementsByClassName('album-card');for(var k=0;k<cards.length;k++){(function(card){card.onclick=function(){navigate('albumDetail',albumKey(card.getAttribute('data-artist'),card.getAttribute('data-album')))};var pp=card.querySelector('.cover-play');if(pp)pp.onclick=function(e){if(e)e.stopPropagation();playCardAlbum(card)}})(cards[k])}}
function renderAlbums(c){var q=searchQuery(),albums={},keys=[];for(var i=0;i<tracks.length;i++){var t=tracks[i];if(q&&t.album.toLowerCase().indexOf(q)<0&&t.artist.toLowerCase().indexOf(q)<0)continue;var key=albumKey(t.artist,t.album);if(!albums[key]){albums[key]=1;keys.push(key)}}if(!keys.length){c.innerHTML='<div class="view-header"><h2>Albums</h2></div>'+emptyHtml(q?'No matching albums.':'No albums yet.');return}c.innerHTML='<div class="view-header"><h2>Albums</h2></div>'+albumGridHtml(keys);bindAlbumGrid(c)}
function renderAlbum(c,key){var info=albumTracks(key||''),arr=filterList(info.tracks),first=info.tracks[0]||{},yr=tracksYear(info.tracks);if(!info.tracks.length){c.innerHTML='<div class="view-header"><h2>Album</h2></div>'+emptyHtml('Album not found.');return}c.innerHTML='<div class="album-header"><span class="cover-shell album-cover-large" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(first.id||'')+'" alt="" onerror="this.style.display=\'none\'"></span><div class="album-info"><h1>'+escapeHtml(info.album)+'</h1><p class="meta">'+escapeHtml(info.artist||'Unknown Artist')+' &bull; '+(yr?yr+' &bull; ':'')+info.tracks.length+' songs</p><div class="aa-btns"><button class="btn-play" id="playAlbumBtn">'+svg('play')+' Play album</button><button class="btn-ghost" id="addAlbumQ">'+svg('plus')+' Add to queue</button></div></div></div><div id="albumTableWrap"></div>';document.getElementById('playAlbumBtn').onclick=function(){if(info.tracks.length)playFromList(info.tracks,info.tracks[0].id)};document.getElementById('addAlbumQ').onclick=function(){var added=0;for(var k=0;k<info.tracks.length;k++){if(queue.indexOf(info.tracks[k].id)<0){queue.push(info.tracks[k].id);added++}}syncQueuePos();showToast(added?('Added '+added+' to queue'):'Already in queue')};var wrap=document.getElementById('albumTableWrap');if(!arr.length)wrap.innerHTML=emptyHtml('No matching tracks in this album.');else{wrap.innerHTML='<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';renderTrackRows(arr)}}
function artistList(){var m={};for(var i=0;i<tracks.length;i++){var a=tracks[i].artist;m[a]=(m[a]||0)+1}var arr=[];for(var k in m)arr.push({name:k,count:m[k]});arr.sort(function(a,b){return a.name.localeCompare(b.name)});return arr}
function artistTracks(name){var out=[];for(var i=0;i<tracks.length;i++)if(tracks[i].artist===name)out.push(tracks[i]);return out}
function renderArtists(c){var q=searchQuery(),arr=artistList();var filtered=[];for(var i=0;i<arr.length;i++)if(!q||arr[i].name.toLowerCase().indexOf(q)>=0)filtered.push(arr[i]);if(!filtered.length){c.innerHTML='<div class="view-header"><h2>Artists</h2></div>'+emptyHtml(q?'No matching artists.':'No artists yet.');return}var h='<div class="view-header"><h2>Artists</h2></div><div class="artist-grid">';for(var j=0;j<filtered.length;j++){h+='<div class="artist-card" data-artist="'+escapeAttr(filtered[j].name)+'">'+artistAvatarHtml(filtered[j].name)+'<div class="artist-name">'+escapeHtml(filtered[j].name)+'</div><div class="artist-meta">'+filtered[j].count+' songs</div></div>'}h+='</div>';c.innerHTML=h;var cards=c.getElementsByClassName('artist-card');for(var k=0;k<cards.length;k++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[k])}}
function renderArtist(c,name){var full=artistTracks(name);if(!full.length){c.innerHTML='<div class="view-header"><h2>Artist</h2></div>'+emptyHtml('Artist not found.');return}var q=searchQuery(),groups=[],map={};for(var i=0;i<full.length;i++){var t=full[i],an=t.album;if(!map[an]){map[an]=[];groups.push(an)}map[an].push(t)}var head='<div class="album-header">'+artistAvatarHtml(name,'av-large')+'<div class="album-info"><h1>'+escapeHtml(name)+'</h1><p class="meta">'+full.length+' songs</p><div class="view-actions" style="margin-left:0"><button class="btn-play" id="playArtistBtn">'+svg('play')+' Play all</button><button class="btn-ghost" id="shuffleArtistBtn">'+svg('shuffle')+' Shuffle all</button></div></div></div>';var blocks='',shown=0;for(var g=0;g<groups.length;g++){var trs=[];for(var j=0;j<map[groups[g]].length;j++){var t2=map[groups[g]][j];if(!q||matchesQuery(t2,q))trs.push(t2)}if(!trs.length)continue;var cover=trs[0],ty=tracksYear(trs);blocks+='<div class="aa-block" data-album="'+escapeAttr(groups[g])+'" data-artist="'+escapeAttr(name)+'" data-tbody="artistBody'+g+'"><div class="aa-head"><span class="cover-shell aa-cover" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(cover.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="aa-info"><div class="aa-title">'+escapeHtml(groups[g])+'</div><div class="aa-meta">'+(ty?ty+' &bull; ':'')+trs.length+' songs</div></div></div><table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="artistBody'+g+'"></tbody></table></div>';shown++}if(!shown){c.innerHTML=head+emptyHtml(q?'No matching songs.':'No songs yet.');return}c.innerHTML=head+blocks;document.getElementById('playArtistBtn').onclick=function(){playFromList(full,full[0].id)};var shA=document.getElementById('shuffleArtistBtn');if(shA)shA.onclick=function(){var arr=shuffled(full);if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};var blocksEl=c.getElementsByClassName('aa-block');for(var b=0;b<blocksEl.length;b++){(function(block){var head2=block.querySelector('.aa-head');head2.onclick=function(){var artist=block.getAttribute('data-artist'),album=block.getAttribute('data-album'),info=albumTracks(albumKey(artist,album));if(info.tracks.length)playFromList(info.tracks,info.tracks[0].id)};var trs=[];for(var r=0;r<full.length;r++){if(full[r].album===block.getAttribute('data-album')&&(!q||matchesQuery(full[r],q)))trs.push(full[r])}renderTrackRows(trs,trs,'','',block.getAttribute('data-tbody'))})(blocksEl[b])}}
function renderPlaylists(c){var h='<div class="view-header"><h2>Playlists</h2><button class="btn-play" id="newPlBtn">'+svg('plus')+' New playlist</button></div>';if(!playlists.length){c.innerHTML=h+emptyHtml('No playlists yet. Create one to start building your library.');document.getElementById('newPlBtn').onclick=createPlaylist;return}var grid='<div class="pl-grid">';for(var i=0;i<playlists.length;i++){var pl=playlists[i];grid+='<div class="pl-card" data-plid="'+pl.id+'"><div class="pl-art">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-name">'+escapeHtml(pl.name||'Untitled')+'</div><div class="pl-meta">'+(pl.ids?pl.ids.length:0)+' songs</div></div></div>'}grid+='</div>';c.innerHTML=h+grid;var cards=c.getElementsByClassName('pl-card');for(var j=0;j<cards.length;j++){var plid=cards[j].getAttribute('data-plid');(function(card,id){card.onclick=function(){if(id)navigate('playlistDetail',id)}})(cards[j],plid)}document.getElementById('newPlBtn').onclick=createPlaylist;document.getElementById('newPlBtn').innerHTML=svg('plus')+' New playlist'}
function getPlaylist(id){for(var i=0;i<playlists.length;i++)if(playlists[i].id===id)return playlists[i];return null}
function createPlaylist(){var pl={id:'pl'+Date.now(),name:'New Playlist',ids:[],created:Date.now()};playlists.unshift(pl);savePlaylists();navigate('playlistDetail',pl.id)}
function renderPlaylist(c,id){var pl=getPlaylist(id);if(!pl){c.innerHTML='<div class="view-header"><h2>Playlist</h2></div>'+emptyHtml('Playlist not found.');return}var head='<div class="plhead"><div class="pl-big">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-title" id="plName">'+escapeHtml(pl.name||'Untitled')+'</div><div class="pl-meta" id="plMeta">0 songs</div><div class="pl-actions"><button class="btn-play iconic" id="plPlay">'+svg('play')+' Play</button><button class="btn-ghost" id="plRename">'+svg('edit')+' Rename</button><button class="btn-danger" id="plDelete">'+svg('trash')+' Delete</button></div></div></div>';c.innerHTML=head+'<div class="pl-add"><input type="text" id="plAddSearch" class="pl-add-search" placeholder="Search songs to add..." autocomplete="off"><div class="pl-addrows" id="plAddRows"></div></div><div id="plTracksWrap"></div>';document.getElementById('plPlay').onclick=function(){var arr=plRows();if(arr.length)playFromList(arr,arr[0].id,{type:'playlist',id:id})};document.getElementById('plRename').onclick=function(){openModal('Rename playlist','<div>New name for &ldquo;'+escapeHtml(pl.name||'Untitled')+'&rdquo;:</div><input type="text" id="renameInput" class="modal-input" value="'+escapeAttr(pl.name||'Untitled')+'" maxlength="60" autocomplete="off">','Rename','btn-play',function(){var inp=document.getElementById('renameInput');var v=inp?inp.value.trim():'';if(!v){showToast('Enter a name');return false}pl.name=v;savePlaylists();document.getElementById('plName').textContent=v;showToast('Playlist renamed')},'#renameInput')};document.getElementById('plDelete').onclick=function(){openModal('Delete playlist?','<div>Delete &ldquo;'+escapeHtml(pl.name||'Untitled')+'&rdquo;? This cannot be undone.</div>','Delete','btn-danger',function(){var idx=-1;for(var k=0;k<playlists.length;k++)if(playlists[k].id===id){idx=k;break}if(idx>=0){playlists.splice(idx,1);savePlaylists()}navigate('playlists')})};var input=document.getElementById('plAddSearch'),ar=document.getElementById('plAddRows'),wrap=document.getElementById('plTracksWrap'),meta=document.getElementById('plMeta');function plRows(){var out=[];for(var i=0;i<pl.ids.length;i++){var tt=trackById(pl.ids[i]);if(tt)out.push(tt)}return out}function updateMeta(){meta.textContent=(pl.ids?pl.ids.length:0)+' songs'}function plListHtml(){var arr=plRows();if(!arr.length){wrap.innerHTML=emptyHtml('This playlist is empty. Search above to add songs.')}else{wrap.innerHTML='<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';renderTrackRows(arr,arr,'pl',id)}}function renderAdd(){var q=input.value.trim().toLowerCase();if(!q){ar.innerHTML='<div class="pl-addrow" style="color:var(--text-faint)">Type to search the library...</div>';return}var found=[];for(var s=0;s<tracks.length;s++){var t=tracks[s];if(matchesQuery(t,q)&&pl.ids.indexOf(t.id)<0)found.push(t)}if(!found.length){ar.innerHTML='<div class="pl-addrow" style="color:var(--text-faint)">No matches.</div>';return}var hh='';for(var u=0;u<found.length;u++){hh+='<div class="pl-addrow" data-id="'+found[u].id+'"><span class="cover-shell pladd-thumb" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(found[u].id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(found[u].title)+'</div><div class="tm-artist">'+escapeHtml(found[u].artist)+'</div></div><button class="min-btn" title="Add to playlist" aria-label="Add to playlist">'+svg('plus')+'</button></div>'}ar.innerHTML=hh;var rows=ar.getElementsByClassName('pl-addrow');for(var w=0;w<rows.length;w++){(function(row){var btn=row.getElementsByClassName('min-btn')[0];btn.onclick=function(){var tid=row.getAttribute('data-id');var queued=queueIfPlayingPlaylist(id,tid);if(pl.ids.indexOf(tid)<0){pl.ids.push(tid);savePlaylists();showToast('Added to playlist'+(queued?' and queued to play':''))}else{showToast('Already in playlist'+(queued?' and queued to play':''))}updateMeta();plListHtml();renderAdd()}})(rows[w])}}input.oninput=renderAdd;updateMeta();plListHtml();renderAdd()}
function removeFromPlaylistId(plId,tid){var pl=getPlaylist(plId);if(!pl)return;var ix=pl.ids.indexOf(tid);if(ix>=0){pl.ids.splice(ix,1);savePlaylists();showToast('Removed from playlist');if(currentView==='playlistDetail')renderView('playlistDetail',plId)}}
function renderRecent(c){var tabs=['songs','artists','albums','playlists'],labels=['Songs','Artists','Albums','Playlists'];var h='<div class="view-header"><h2>Recently Played</h2></div><div class="tabs">';for(var i=0;i<tabs.length;i++){h+='<button class="tab'+(recentTab===tabs[i]?' active':'')+'" data-tab="'+tabs[i]+'">'+labels[i]+'</button>'}h+='</div><div id="recentBody"></div>';c.innerHTML=h;var tabsEl=c.getElementsByClassName('tab');for(var k=0;k<tabsEl.length;k++){(function(tab){tab.onclick=function(){recentTab=tab.getAttribute('data-tab');renderRecent(document.getElementById('mainContent'))}})(tabsEl[k])}renderRecentBody(document.getElementById('recentBody'),c)}
function recentIds(){return stats.recent||[]}
function renderRecentBody(body,c){if(!body)return;var t=recentIds(),list=[];for(var i=0;i<t.length;i++){var trk=trackById(t[i]);if(trk)list.push(trk)}if(recentTab==='songs'){if(!list.length){body.innerHTML=emptyHtml('Nothing played yet. Songs you play will appear here.');return}renderTrackTable(body,list,'No matching songs.','')}else if(recentTab==='artists'){var am={};for(var a=0;a<list.length;a++)am[list[a].artist]=1;var an=[];for(var ak in am){var cnt=0;for(var a2=0;a2<tracks.length;a2++)if(tracks[a2].artist===ak)cnt++;an.push({name:ak,count:cnt})}an.sort(function(x,y){return x.name.localeCompare(y.name)});if(!an.length){body.innerHTML=emptyHtml('Nothing played yet.');return}var h='<div class="artist-grid">';for(var a3=0;a3<an.length;a3++){h+='<div class="artist-card" data-artist="'+escapeAttr(an[a3].name)+'">'+artistAvatarHtml(an[a3].name)+'<div class="artist-name">'+escapeHtml(an[a3].name)+'</div><div class="artist-meta">'+an[a3].count+' songs</div></div>'}h+='</div>';body.innerHTML=h;var cards=body.getElementsByClassName('artist-card');for(var a4=0;a4<cards.length;a4++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[a4])}}else if(recentTab==='albums'){if(!list.length){body.innerHTML=emptyHtml('Nothing played yet.');return}var keys=albumKeysFromList(list);body.innerHTML=albumGridHtml(keys);bindAlbumGrid(body)}else{var hp='<div class="pl-grid">';for(var p=0;p<playlists.length;p++){var pl=playlists[p];hp+='<div class="pl-card" data-plid="'+pl.id+'"><div class="pl-art">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-name">'+escapeHtml(pl.name||'Untitled')+'</div><div class="pl-meta">'+(pl.ids?pl.ids.length:0)+' songs</div></div></div>'}if(!playlists.length)body.innerHTML=emptyHtml('No playlists yet. Create one and it will show up here.');else{hp+='</div>';body.innerHTML=hp;var pc=body.getElementsByClassName('pl-card');for(var pp=0;pp<pc.length;pp++){(function(card){card.onclick=function(){navigate('playlistDetail',card.getAttribute('data-plid'))}})(pc[pp])}}}}
function renderQueue(c){var h='<div class="view-header"><h2>Queue</h2>'+(queue.length?'<button class="btn-ghost" id="clearQBtn">'+svg('trash')+' Clear queue</button>':'')+'</div>';if(!queue.length){c.innerHTML=h+emptyHtml('Queue is empty. Use the plus button on any song to add it.');return}var rows='';for(var i=0;i<queue.length;i++){var t=trackById(queue[i]);if(!t)continue;var cur=currentTrackIndex>=0&&queue[i]===tracks[currentTrackIndex].id&&queuePos===i;rows+='<div class="q-row'+(cur?' cur':'')+'" data-qi="'+i+'" title="Play this"><span class="q-idx">'+(i+1)+'</span><span class="q-playing">'+svg('equalizer')+'</span><div class="q-info"><div class="q-title">'+escapeHtml(t.title)+'</div><div class="q-artist">'+escapeHtml(t.artist)+'</div></div><button class="min-btn" title="Remove from queue" aria-label="Remove from queue">'+svg('close')+'</button></div>'}c.innerHTML=h+'<div class="queue-list">'+rows+'</div>';var rowsEl=c.getElementsByClassName('q-row');for(var k=0;k<rowsEl.length;k++){(function(row){row.onclick=function(){playQueuePos(parseInt(row.getAttribute('data-qi'),10))};var del=row.getElementsByClassName('min-btn')[0];del.onclick=function(e){if(e)e.stopPropagation();removeFromQueue(parseInt(row.getAttribute('data-qi'),10))}})(rowsEl[k])}var cb=document.getElementById('clearQBtn');if(cb)cb.onclick=clearQueue}
function syncQueuePos(){queuePos=currentTrackIndex>=0?queue.indexOf(tracks[currentTrackIndex].id):-1}
function playingPlaylist(){return queueSrc&&queueSrc.type==='playlist'?queueSrc.id:null}function queueIfPlayingPlaylist(plid,tid){if(plid&&playingPlaylist()===plid&&tid&&queue.indexOf(tid)<0){queue.push(tid);if(queueShuffled)origQueue.push(tid);if(currentView==='queue')renderView('queue',null);return true}return false}function addToQueue(id){if(queue.indexOf(id)>=0){showToast('Already in queue');return}queue.push(id);if(queueShuffled)origQueue.push(id);showToast('Added to queue');if(currentView==='queue')renderView('queue',null)}
function removeFromQueue(idx){if(idx<0||idx>=queue.length)return;var rid=queue[idx];queue.splice(idx,1);if(queueShuffled){var oi=origQueue.indexOf(rid);if(oi>=0)origQueue.splice(oi,1)}syncQueuePos();showToast('Removed from queue');if(currentView==='queue')renderView('queue',null)}
function clearQueue(){queue=[];queuePos=-1;queueSrc=null;queueShuffled=false;origQueue=[];var sb=document.getElementById(shuffleBtnId);if(sb)sb.classList.remove('active');setPlayIcon(!audio.paused);showToast('Queue cleared');if(currentView==='queue')renderView('queue',null)}
function findTrackIndex(id){for(var i=0;i<tracks.length;i++)if(tracks[i].id===id)return i;return -1}
function playFromList(list,startId,src){if(partyState.joined&&!partyState.isDj)return;queue=[];for(var i=0;i<list.length;i++)queue.push(list[i].id);queueSrc=src||null;queueShuffled=false;origQueue=[];var sb=document.getElementById(shuffleBtnId);if(sb)sb.classList.remove('active');var pos=0;for(var j=0;j<queue.length;j++)if(queue[j]===startId){pos=j;break}playQueuePos(pos)}
function playQueuePos(pos){if(partyState.joined&&!partyState.isDj)return;if(!queue.length||pos<0||pos>=queue.length)return;queuePos=pos;var idx=findTrackIndex(queue[pos]);if(idx<0)return;currentTrackIndex=idx;var t=tracks[idx];recordPlay(t.id);setTextMarquee(document.getElementById('playerTitle'),t.title);setTextMarquee(document.getElementById('playerArtist'),t.artist);var img=document.getElementById('playerCover'),def=document.getElementById('defaultIcon');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};var coverUrl='/api/cover?path='+encodeURIComponent(t.id);img.src=coverUrl;audio.src='/audio/'+t.urlPath;setPlayIcon(false);markPlaying(t.id);refreshNowPlayingUI();setPlayLoading(true);audio.play().then(function(){setPlayLoading(false);setPlayIcon(true);updateMediaSession(t,coverUrl)}).catch(function(){setPlayLoading(false);setPlayIcon(false);updateMediaSession(t,coverUrl);showToast('Press play to start audio')});if(currentView==='nowplaying'||currentView==='queue')renderView(currentView,currentParam)}
function markPlaying(id){var rows=document.querySelectorAll('.track-row,.track-mini');for(var i=0;i<rows.length;i++){if(rows[i].getAttribute('data-id')===id)rows[i].classList.add('playing');else rows[i].classList.remove('playing')}}
function setPlayIcon(playing){var pb=document.getElementById('playBtn');pb.innerHTML=svg(playing?'pause':'play');pb.setAttribute('aria-label',playing?'Pause':'Play');pb.setAttribute('title',playing?'Pause':'Play');var lp=document.getElementById('lyrFullPlay');if(lp){lp.innerHTML=svg(playing?'pause':'play');lp.setAttribute('aria-label',playing?'Pause':'Play');lp.setAttribute('title',playing?'Pause':'Play')}}
function setTextMarquee(el,text){if(!el)return;el.classList.remove('marq');el.textContent=text;if(window.innerWidth>860||!el.clientWidth)return;if(window.matchMedia('(prefers-reduced-motion: reduce)').matches)return;if(el.scrollWidth>el.clientWidth+2){el.innerHTML='<span class="m-wrap"><span class="m-text">'+escapeHtml(text)+'</span><span class="m-text" aria-hidden="true">'+escapeHtml(text)+'</span></span>';el.classList.add('marq')}}
var mqTimer=null;
addEventListener('resize',function(){if(mqTimer)clearTimeout(mqTimer);mqTimer=setTimeout(function(){mqTimer=null;var t=currentTrackIndex>=0?tracks[currentTrackIndex]:null;if(!t)return;setTextMarquee(document.getElementById('playerTitle'),t.title);setTextMarquee(document.getElementById('playerArtist'),t.artist);setTextMarquee(document.getElementById('npTitle'),t.title);setTextMarquee(document.getElementById('npArtist'),t.artist);setTextMarquee(document.getElementById('npAlbum'),t.album)},180)})
function refreshNowPlayingUI(){if(currentTrackIndex<0)return;var nt=document.getElementById('npTitle');if(!nt)return;var t=tracks[currentTrackIndex];setTextMarquee(nt,t.title);setTextMarquee(document.getElementById('npArtist'),t.artist);setTextMarquee(document.getElementById('npAlbum'),t.album);document.getElementById('npAlbum').setAttribute('data-key',albumKey(t.artist,t.album));var img=document.getElementById('npCover'),def=document.getElementById('npDef');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};img.src='/api/cover?path='+encodeURIComponent(t.id);var lf=document.getElementById('lyrFull');if(lf){var lt=document.getElementById('lyrFulTitle');if(lt)lt.textContent=t.title;var la=document.getElementById('lyrFulArtist');if(la)la.textContent=t.artist;lastLyricIdx=-1;lyricLines=[];loadNPLyrics()}}
function togglePlay(){var pb=document.getElementById('playBtn');if(!audio.src)return;if(audio.paused){if(pb)pb.disabled=true;setPlayLoading(true);var pr=audio.play();if(pr&&typeof pr.then==='function'){pr.then(function(){setPlayLoading(false);if(partyState.joined&&!partyState.isDj){partyState.tapUnlocked=true;partyState.stall=0;partyState.steady=true;partyUpdateControls()}else if(pb)pb.disabled=false}).catch(function(){setPlayLoading(false);if(pb)pb.disabled=false;showToast('Could not start playback')})}else{setPlayLoading(false);if(pb)pb.disabled=false}}else{audio.pause();setPlayIcon(false)}}
function nextTrack(){if(partyState.joined&&!partyState.isDj)return;if(!queue.length||queuePos<0)return;if(loopMode===2)audio.currentTime=0;else playQueuePos((queuePos+1)%queue.length)}
function prevTrack(){if(partyState.joined&&!partyState.isDj)return;if(!queue.length||queuePos<0)return;if(audio.currentTime>3)audio.currentTime=0;else playQueuePos((queuePos-1+queue.length)%queue.length)}
function setNpLoopState(){var bb=document.getElementById('loopBtn');if(bb)bb.className='ctrl-btn'+(loopMode>0?' active':'')}
function toggleLoop(){if(partyState.joined&&!partyState.isDj)return;loopMode=(loopMode+1)%3;audio.loop=(loopMode===2);setNpLoopState();var b=document.getElementById('loopBtn');if(b){var paths={0:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z',1:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z',2:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4zm-4-2V9h-1l-2 1v1h1.5v4H13z'};var titles={0:'Repeat off',1:'Repeat all',2:'Repeat one'};b.innerHTML='<svg viewBox="0 0 24 24"><path d="'+paths[loopMode]+'"/></svg>';b.title=titles[loopMode];b.setAttribute('aria-label',titles[loopMode])}}
function shuffleQueue(){if(partyState.joined&&!partyState.isDj)return;var btn=document.getElementById(shuffleBtnId);if(!queueShuffled){var src=queue.length?queue.slice():[];if(!src.length){for(var i=0;i<tracks.length;i++)src.push(tracks[i].id)}if(!src.length)return;origQueue=src.slice();var cur=currentTrackIndex>=0?tracks[currentTrackIndex].id:null;for(var j=src.length-1;j>0;j--){var k=Math.floor(Math.random()*(j+1)),tmp=src[j];src[j]=src[k];src[k]=tmp}queue=src;queueShuffled=true;if(btn)btn.classList.add('active');if(cur){queuePos=queue.indexOf(cur);if(queuePos<0)queuePos=0;if(currentView==='queue')renderView('queue',null)}else{queuePos=0;playQueuePos(0)}showToast('Shuffle on')}else{if(origQueue.length)queue=origQueue.slice();queueShuffled=false;if(btn)btn.classList.remove('active');var cur2=currentTrackIndex>=0?tracks[currentTrackIndex].id:null;if(cur2){queuePos=queue.indexOf(cur2);if(queuePos<0)queuePos=0;if(currentView==='queue')renderView('queue',null)}else{queuePos=0}showToast('Shuffle off')}}
function toggleFav(id,btn){var fav;if(favorites[id]){delete favorites[id];fav=false}else{favorites[id]=true;fav=true}saveFavorites();btn.innerHTML=fav?svg('heart'):svg('heartOutline');btn.className='fav-btn'+(fav?' faved shown':'');if(currentView==='favorites')renderView('favorites',null)}
var menuDocClose=false;function closeTrackMenu(){var ms=document.querySelectorAll('.track-menu');for(var i=0;i<ms.length;i++)ms[i].remove();if(menuDocClose){document.removeEventListener('click',closeTrackMenu);menuDocClose=false}}
function playNext(id){if(partyState.joined&&!partyState.isDj)return;if(queue.indexOf(id)>=0){showToast('Already in queue');return}var ins=(queuePos>=0&&queuePos<queue.length)?queuePos+1:queue.length;queue.splice(ins,0,id);if(queueShuffled){var cur=currentTrackIndex>=0?tracks[currentTrackIndex].id:null;var oc=cur?origQueue.indexOf(cur):-1;origQueue.splice(oc>=0?oc+1:origQueue.length,0,id)}showToast('Will play next');if(currentView==='queue')renderView('queue',null)}
function addToPlaylistById(plid,id){var pl=getPlaylist(plid);if(!pl)return;var already=pl.ids.indexOf(id)>=0;if(!already){pl.ids.push(id);savePlaylists()}var queued=queueIfPlayingPlaylist(plid,id);showToast((already?'Already in that playlist':'Added to '+pl.name)+(queued?' and queued to play':''))}
function newPlaylistWithTrack(id){var tk=trackById(id);openModal('New playlist','<div>Playlist name:</div><input type="text" id="newPlName" class="modal-input" value="'+escapeAttr(tk?tk.title:'New playlist')+'" maxlength="60" autocomplete="off">','Create','btn-play',function(){var inp=document.getElementById('newPlName');var nm=inp?inp.value.trim():'';if(!nm){showToast('Enter a name');return false}var pl={id:'pl'+Date.now(),name:nm,ids:[id],created:Date.now()};playlists.unshift(pl);savePlaylists();showToast('Playlist created');navigate('playlistDetail',pl.id);return true},'#newPlName')}
function openTrackMenu(btn,t){closeTrackMenu();var inQueue=queue.indexOf(t.id)>=0;var m=document.createElement('div');m.className='track-menu';var items='';if(!inQueue)items+='<button class="tm-item" data-a="queue">'+svg('plus')+' Add to queue</button>';items+='<button class="tm-item" data-a="next">'+svg('next')+' Play next</button>';if(inQueue)items+='<button class="tm-item" data-a="unqueue">'+svg('close')+' Remove from queue</button>';if(allowDownloads&&!dlhost)items+='<button class="tm-item" data-a="dl">'+svg('download')+' Download</button>';items+='<div class="tm-sep"></div><div class="tm-head">Add to playlist</div>';for(var i=0;i<playlists.length;i++){items+='<button class="tm-item" data-a="pl" data-pl="'+playlists[i].id+'">'+svg('playlist')+' '+escapeHtml(playlists[i].name||'Untitled')+'</button>'}items+='<button class="tm-item" data-a="newpl">'+svg('plus')+' New playlist</button>';m.innerHTML=items;document.body.appendChild(m);var r=btn.getBoundingClientRect(),mw=m.offsetWidth;m.style.left=Math.max(6,Math.min(r.left+4,window.innerWidth-mw-8))+'px';var top=r.bottom+6;if(top+m.offsetHeight>window.innerHeight)top=Math.max(6,r.top-m.offsetHeight-6);m.style.top=top+'px';m.onclick=function(e){var it=e.target;while(it&&it!==m&&!it.getAttribute('data-a'))it=it.parentNode;if(!it||it===m)return;var a=it.getAttribute('data-a');if(a==='queue'){addToQueue(t.id)}else if(a==='next'){playNext(t.id)}else if(a==='unqueue'){var qi=queue.indexOf(t.id);if(qi>=0)removeFromQueue(qi)}else if(a==='dl'){downloadTrack(t.id)}else if(a==='pl'){addToPlaylistById(it.getAttribute('data-pl'),t.id)}else if(a==='newpl'){newPlaylistWithTrack(t.id)}closeTrackMenu()};setTimeout(function(){if(document.querySelector('.track-menu')){menuDocClose=true;document.addEventListener('click',closeTrackMenu,{once:true})}})}
function artistAvatarHtml(name,cls){return '<div class="avatar'+(cls?' '+cls:'')+'">'+svg('person')+'</div>'}
function openModal(title,bodyHtml,okText,okClass,onOk,focusSel,noCancel){var back=document.createElement('div');back.className='modal-backdrop';back.innerHTML='<div class="modal"><div class="modal-head"><div class="modal-title">'+title+'</div><button class="modal-x" aria-label="Close" title="Close"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button></div><div class="modal-body">'+bodyHtml+'</div><div class="modal-actions"><button class="'+okClass+'" data-x="ok">'+okText+'</button>'+(noCancel?'':'<button class="btn-ghost" data-x="cancel">Cancel</button>')+'</div></div>';function close(){back.remove()}back.addEventListener('click',function(e){if(e.target===back)close()});document.body.appendChild(back);var cxb=back.querySelector('[data-x="cancel"]');if(cxb)cxb.onclick=close;back.querySelector('.modal-x').onclick=close;var okb=back.querySelector('[data-x="ok"]');okb.onclick=function(){if(onOk&&onOk(close,okb)===false)return;close()};if(focusSel){var fi=back.querySelector(focusSel);if(fi)setTimeout(function(){fi.focus()},30)}setTimeout(function(){back.classList.add('show')},10);return back}
function openSettings(){var xhr=new XMLHttpRequest();xhr.open('GET','/api/config',true);xhr.onload=function(){var info={};try{info=JSON.parse(xhr.responseText)||{}}catch(e){}showSettingsModal(info)};xhr.onerror=function(){};xhr.send()}
var savedPort=8085;function showSettingsModal(info){var name=(info&&info.name)||'Audiocove',dir=(info&&info.musicDir)||'',port=(info&&info.port)||8085,curPort=Number(location.port)||8085;savedPort=Math.floor(port)||8085;var body='<div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px">Server name</div><input type="text" id="settingsName" class="modal-input" value="'+escapeAttr(name)+'" maxlength="40" autocomplete="off"><div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin-top:14px">Music folder</div><div style="display:flex;gap:8px;align-items:flex-end"><input type="text" id="musicDirInput" class="modal-input" value="'+escapeAttr(dir)+'" placeholder="C:\\Music" autocomplete="off" style="flex:1"><button class="btn-ghost" id="settingsBrowse" title="Choose a folder on this computer"><svg viewBox="0 0 24 24" style="width:16px;height:16px;fill:currentColor"><path d="M10 4H4c-1.1 0-2 .9-2 2v12c0 1.1.9 2 2 2h16c1.1 0 2-.9 2-2V8c0-1.1-.9-2-2-2h-8l-2-2z"/></svg> Browse</button></div><div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin-top:14px">Port (applies after restart)</div><input type="number" id="settingsPort" class="modal-input" value="'+port+'" min="1" max="65535" step="1"><div style="margin-top:6px;font-size:12px;color:var(--text-faint);line-height:1.45">Some Wi-Fi routers can block the server from other devices on certain ports. <a href="javascript:void(0)" id="portHelpLink" style="color:var(--accent);cursor:pointer">Learn more...</a></div><div style="margin-top:8px;font-size:12px;color:var(--text-faint)">These settings only affect this server and are editable only from this computer. Other devices cannot change them.</div><div style="margin-top:12px;display:flex;align-items:center;gap:8px;font-size:13px;color:var(--text)"><input type="checkbox" id="settingsStop" '+(info.stopOnClose?'checked':'')+' style="width:16px;height:16px;accent-color:var(--accent);flex-shrink:0"><label for="settingsStop" style="cursor:pointer">Stop the server when I close this tab</label></div><div style="font-size:12px;color:var(--text-faint)">If the page on this computer is closed, the server stops after about a minute.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Appearance</div><div style="margin-top:6px;display:flex;gap:8px"><button class="btn-ghost" id="themeLightBtn" style="flex:1">Light</button><button class="btn-ghost" id="themeDarkBtn" style="flex:1">Dark</button></div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Downloads</div><div style="margin-top:10px;display:flex;align-items:center;gap:8px;font-size:13px;color:var(--text)"><input type="checkbox" id="settingsDl" '+(info.allowDownloads?'checked':'')+' style="width:16px;height:16px;accent-color:var(--accent);flex-shrink:0"><label for="settingsDl" style="cursor:pointer">Allow other devices to download songs</label></div><div style="font-size:12px;color:var(--text-faint)">If off, the Download button is hidden and the server refuses downloads. Streaming is not affected.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Share online</div><button class="btn-ghost" id="shareOnlineBtn" style="margin-top:6px;width:100%">Make this library reachable from the internet</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">Gets a public address such as yourname.audiocove.space, protected by a password. Devices on your own network are unaffected.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Other devices</div><button class="btn-ghost" id="netCheckBtn" style="margin-top:6px">'+svg('history')+' Check why other devices cannot connect</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">Shows the addresses to open from other devices and whether Windows Firewall allows them.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Server log</div><button class="btn-ghost" id="viewLogBtn" style="margin-top:6px">'+svg('history')+' View server log</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">See the server activity log and clear it if it grows.</div><div style="margin-top:16px;padding-top:14px;border-top:1px solid var(--border);display:flex;gap:10px;flex-wrap:wrap"><button class="btn-ghost" id="settingsRestart"><svg viewBox="0 0 24 24" style="width:16px;height:16px;fill:currentColor"><path d="M12 5V1L7 6l5 5V7c3.31 0 6 2.69 6 6s-2.69 6-6 6-6-2.69-6-6H4c0 4.42 3.58 8 8 8s8-3.58 8-8-3.58-8-8-8z"/></svg> Restart server</button><button class="btn-danger settings-shutdown" id="settingsShutdown"><svg viewBox="0 0 24 24" style="width:16px;height:16px;fill:currentColor"><path d="M13 3h-2v10h2V3zm4.83 2.17l-1.42 1.42C17.99 7.86 19 9.81 19 12c0 3.87-3.13 7-7 7s-7-3.13-7-7c0-2.19 1.01-4.14 2.58-5.41L6.17 5.17C4.23 6.82 3 9.26 3 12c0 4.97 4.03 9 9 9s9-4.03 9-9c0-2.74-1.23-5.18-3.17-6.83z"/></svg> Shut down server</button></div>';openModal('Settings',body,'Save settings','btn-play',function(close,okb){var inp=document.getElementById('musicDirInput');var v=inp?inp.value.trim():'';if(!v){showToast('Enter a music folder path');return false}var nm=document.getElementById('settingsName');var nv=nm?nm.value.trim():'';var pt=document.getElementById('settingsPort');var pv=pt?Math.floor(Number(pt.value)):0;if(!pv||pv<1||pv>65535){showToast('Enter a valid port (1-65535)');return false}var sc=document.getElementById('settingsStop');var scv=sc?sc.checked:true;var dl=document.getElementById('settingsDl');var dlv=dl?dl.checked:allowDownloads;setSavingBtn(okb,true);var x=new XMLHttpRequest();x.open('PUT','/api/config',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){var d={};try{d=JSON.parse(x.responseText)}catch(e){}savedPort=d.port||savedPort;setSavingBtn(okb,false,'Save settings');showToast('Settings saved - restarting server...');execRestart(pv)}else{setSavingBtn(okb,false,'Save settings');showToast('Could not save settings')}};x.onerror=function(){setSavingBtn(okb,false,'Save settings');showToast('Connection error')};x.send(JSON.stringify({musicDir:v,name:nv||name,port:pv,stopOnClose:scv,allowDownloads:dlv}));return false},'#settingsName');var ncb=document.getElementById('netCheckBtn');if(ncb)ncb.onclick=networkCheck;var tl=document.getElementById('themeLightBtn');if(tl)tl.onclick=function(){applyTheme('light')};var td=document.getElementById('themeDarkBtn');if(td)td.onclick=function(){applyTheme('dark')};var plh=document.getElementById('portHelpLink');if(plh)plh.onclick=function(){openModal('About the port','<div style="line-height:1.6;color:var(--text)">Some home Wi-Fi routers quietly block certain ports for other devices, even though the server works fine on this computer and the firewall allows it. That makes the app look unreachable from your phone, tablet or other computer even though it is actually running. If that happens, try a different port: pick a less common one, avoid very well-known ports, and make sure the number you choose here also appears in the address you open on other devices. The server log and the &ldquo;Check why other devices cannot connect&rdquo; tool can help confirm whether the problem is the network rather than the server.</div>','Close','btn-play',null,null,true)};var lb=document.getElementById('viewLogBtn');if(lb)lb.onclick=viewLog;var br=document.getElementById('settingsBrowse');if(br)br.onclick=function(){if(br.disabled)return;br.disabled=true;var x=new XMLHttpRequest();x.open('POST','/api/pickfolder',true);x.onload=function(){br.disabled=false;var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){}if(d.cancelled){showToast('Folder selection cancelled');return}if(d.musicDir){var inp=document.getElementById('musicDirInput');if(inp)inp.value=d.musicDir;showToast('Folder selected')}else showToast('Could not open the folder dialog')};x.onerror=function(){br.disabled=false;showToast('Connection error')};x.send()};var rs=document.getElementById('settingsRestart');if(rs)rs.onclick=function(){openModal('Restart the server?','The server restarts in a moment. Everyone on the LAN briefly disconnects and comes back when it is ready.','Restart','btn-play',function(){execRestart(getSavedPort())})};var sd=document.getElementById('settingsShutdown');if(sd)sd.onclick=function(){openModal('Shut down the server?','This stops the server for everyone connected to it. You will not be able to use the player until it is started again.','Shut down','btn-danger',function(){execShutdown()})}}
function getSavedPort(){var pt=document.getElementById('settingsPort');var pv=pt?Math.floor(Number(pt.value)):0;return (pv>=1&&pv<=65535)?pv:(savedPort||8085)}
function aboutApp(){if(isLocal()){openAboutHost();return}openAboutClient()}function openAboutHost(){var body='<div class="about-logo"><span class="about-icon"><img src="/favicon.ico" alt="Audiocove" draggable="false"></span><div><div class="about-brand">Audiocove<span class="version">v1.0</span></div><div class="about-sub">A private music server for your home</div></div></div><div class="about-desc">Audiocove turns a folder of music on this computer into a streaming service for your home network. Open the server address on any phone, tablet, TV or PC on your network and the whole library is ready to play.</div><div class="about-h">How to use it</div><ul class="about-list"><li><b>Search</b> songs, artists, albums and playlists from the bar at the top.</li><li>Press the <b>+</b> on any song to queue it, play it next, or add it to a playlist.</li><li>Tap the <b>heart</b> to favorite a song, or build your own <b>playlists</b>.</li><li>Lyrics appear on the Now Playing screen automatically when the file has them, and Audiocove falls back to the <b>LRCLIB</b> online library when they are missing.</li><li>The dashboard highlights your most-played songs, artists and albums, and <b>Genres</b> help you browse the whole library by tag.</li><li><b>Mixes</b> automatically curate your library - top songs, favorites, fresh finds and genre blends - and you can save any mix as a playlist.</li><li>Favorites, playlists and the last song you played are saved on this device and come back next time.</li></ul><div class="about-h">About the server</div><ul class="about-list"><li>The music folder, server name and port are set in <b>Settings</b>, which is only available on the computer running the server.</li><li>Saving settings restarts the server and reloads this page automatically.</li><li>Other devices can listen over your network, but cannot change settings or stop the server. Use <b>Settings &rarr; Check why other devices cannot connect</b> for help.</li><li>The server can stop itself shortly after you close this page, using the <b>Stop when I close this tab</b> option in Settings.</li></ul><div class="about-note">Your music never leaves your home network. No accounts, no cloud, no ads.</div><div class="about-cr">&copy; 2026 Exe Innovate. All rights reserved.</div>';openModal('About Audiocove',body,'Got it','btn-play',null,null,true)}function openAboutClient(){var body='<div class="about-logo"><span class="about-icon"><img src="/favicon.ico" alt="Audiocove" draggable="false"></span><div><div class="about-brand">Audiocove<span class="version">v1.0</span></div><div class="about-sub">A private music server for your home</div></div></div><div class="about-desc">This device is connected to a Audiocove server on your home network. You can browse its library and play anything it shares, right here in this page.</div><div class="about-h">How to use it</div><ul class="about-list"><li><b>Search</b> songs, artists, albums and playlists from the bar at the top.</li><li>Press the <b>+</b> on any song to queue it, play it next, or add it to a playlist.</li><li>Tap the <b>heart</b> to favorite a song, or build your own <b>playlists</b>.</li><li>Lyrics appear on the Now Playing screen automatically when the file has them, and Audiocove falls back to the <b>LRCLIB</b> online library when they are missing.</li><li>The dashboard highlights your most-played songs, artists and albums, and <b>Genres</b> help you browse the whole library by tag.</li><li><b>Mixes</b> automatically curate the library - top songs, favorites, fresh finds and genre blends - and you can save any mix as a playlist.</li><li>Favorites, playlists and the last song you played are saved on this device and come back next time.</li></ul><div class="about-h">About this connection</div><ul class="about-list"><li>The music lives on the computer running the server, not on this device.</li><li>The folder it streams from and the server port are managed on that computer and cannot be changed here.</li><li>If the library seems out of date, ask the person running the server to refresh it.</li><li>It is private to your network: no accounts, no cloud, no ads.</li></ul><div class="about-cr">&copy; 2026 Exe Innovate. All rights reserved.</div>';openModal('About Audiocove',body,'Got it','btn-play',null,null,true)}
function serverUp(url,cb){var x=new XMLHttpRequest();x.open('GET',url,true);x.timeout=3000;x.onload=function(){cb(x.status>=200&&x.status<500)};x.onerror=function(){cb(false)};x.onabort=function(){cb(false)};x.ontimeout=function(){cb(false)};x.send()}
function waitForAny(urls,onUp,onTimeout){var attempts=0,ended=false;function tick(){attempts++;var pending=urls.length;for(var i=0;i<urls.length;i++){(function(u){serverUp(u,function(up){if(ended)return;if(up){ended=true;onUp(u);return}pending--;if(pending===0){if(attempts>=25){ended=true;onTimeout();return}setTimeout(tick,500)}})})(urls[i])}}tick()}
function waitForDown(url,onDown,onTimeout){var attempts=0,ended=false;function tick(){if(ended)return;attempts++;serverUp(url,function(up){if(!up){ended=true;onDown();return}if(attempts>=25){ended=true;onTimeout();return}setTimeout(tick,500)})}tick()}
function showOverlay(title,sub){var o=document.getElementById('overlay');if(!o){o=document.createElement('div');o.id='overlay';o.className='overlay';document.body.appendChild(o)}o.innerHTML='<div class="overlay-spin"></div><div class="overlay-title">'+title+'</div>'+(sub?'<div class="overlay-sub">'+sub+'</div>':'')}
function clearOverlay(){var o=document.getElementById('overlay');if(o)o.remove()}
function execRestart(targetPort){var np=targetPort&&targetPort!==(Number(location.port)||8085);showOverlay('Restarting server...',np?'Opening the new address in a new tab...':'The page will reload automatically.');var freshTab=null;if(np){try{freshTab=window.open('about:blank','_blank');if(freshTab)freshTab.opener=null}catch(e){freshTab=null}}var s=new XMLHttpRequest();s.open('POST','/api/restart',true);s.send();var url=np?(location.protocol+'//'+location.hostname+':'+targetPort):location.origin;waitForAny([url],function(u){if(np){if(freshTab){try{freshTab.location.href=u;showOverlay('Restarted on the new port','The new address opened in a new tab. This tab can now be closed.');setTimeout(function(){try{window.close()}catch(e){}},500)}catch(e){window.location.href=u}}else{window.location.href=u}}else{window.location.href=u}},function(){clearOverlay();showToast('Server did not come back. Check the server log.')})}
// Set only on the machine that pressed "Shut down server". The shutdown
// event is broadcast to every connected device over /api/push, and only the
// owner's own tab already knows what happened, so it shows its own progress
// view from execShutdown instead of the "the host turned off the server"
// notice meant for listeners.
var selfStoppedServer=false;
function execShutdown(){selfStoppedServer=true;stopAllPlayback();showOverlay('Shutting down...','Saving things and closing the server.');var s=new XMLHttpRequest();s.open('POST','/api/shutdown',true);s.send();waitForDown(location.origin,function(){document.body.innerHTML='<div style="position:fixed;inset:0;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;color:var(--text-faint);text-align:center;background:var(--bg);z-index:300"><svg width="42" height="42" viewBox="0 0 24 24" fill="currentColor"><path d="M13 3h-2v10h2V3zm4.83 2.17l-1.42 1.42C17.99 7.86 19 9.81 19 12c0 3.87-3.13 7-7 7s-7-3.13-7-7c0-2.19 1.01-4.14 2.58-5.41L6.17 5.17C4.23 6.82 3 9.26 3 12c0 4.97 4.03 9 9 9s9-4.03 9-9c0-2.74-1.23-5.18-3.17-6.83z"/></svg><div style="font-size:15px">The server has been stopped.</div><div style="font-size:13px">You can close this tab now.</div></div>';setTimeout(function(){try{window.close()}catch(e){};location.href='about:blank'},900)},function(){clearOverlay();showToast('Server did not stop; try again.')})}
function pushStream(){try{var es=new EventSource('/api/push');es.onmessage=function(e){var ev={};try{ev=JSON.parse(e.data)}catch(err){}if(ev.type==='shutdown'&&!selfStoppedServer)serverShutdownDialog()};es.onerror=function(){}}catch(e){}}
function stopAllPlayback(){try{partyTeardown()}catch(e){};try{audio.pause()}catch(e){};try{audio.removeAttribute('src')}catch(e){};try{audio.load()}catch(e){};try{setPlayIcon(false)}catch(e){}}
function serverShutdownDialog(){if(document.getElementById('sdOverlay'))return;stopAllPlayback();var o=document.createElement('div');o.id='sdOverlay';o.style.cssText='position:fixed;inset:0;z-index:1000;background:var(--bg);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;color:var(--text-faint);text-align:center';o.innerHTML='<svg width="42" height="42" viewBox="0 0 24 24" fill="currentColor"><path d="M13 3h-2v10h2V3zm4.83 2.17l-1.42 1.42C17.99 7.86 19 9.81 19 12c0 3.87-3.13 7-7 7s-7-3.13-7-7c0-2.19 1.01-4.14 2.58-5.41L6.17 5.17C4.23 6.82 3 9.26 3 12c0 4.97 4.03 9 9 9s9-4.03 9-9c0-2.74-1.23-5.18-3.17-6.83z"/></svg><div style="font-size:17px;font-weight:700;color:var(--text)">Server stopped</div><div style="font-size:14px">The host turned off the server.</div><div style="font-size:13px">Playback has stopped. You can close this tab.</div>';document.body.appendChild(o)}
function setupSeekSlider(){var sl=document.getElementById('seekSlider');paintRange(sl);sl.addEventListener('pointerdown',function(){isSeeking=true});sl.addEventListener('pointerup',function(){seekAudio();isSeeking=false});sl.addEventListener('change',function(){seekAudio();isSeeking=false});sl.addEventListener('input',function(){paintRange(sl);if(isFinite(audio.duration))document.getElementById('currTime').textContent=fmtTime((sl.value/100)*audio.duration)})}
function syncTimeUI(){if(isSeeking||!isFinite(audio.duration)||audio.duration<=0)return;var sl=document.getElementById('seekSlider');sl.value=(audio.currentTime/audio.duration)*100;paintRange(sl);document.getElementById('currTime').textContent=fmtTime(audio.currentTime);document.getElementById('durTime').textContent=fmtTime(audio.duration);updateLyricHighlight()}
function seekAudio(){if(isFinite(audio.duration))audio.currentTime=(document.getElementById('seekSlider').value/100)*audio.duration}
// The browser throttles 'timeupdate' to a crawl, and on some platforms stops
// firing it altogether, while the tab is hidden or the window is minimised.
// audio.currentTime keeps advancing regardless, so the clock and slider froze
// in place and only jumped forward once something forced a resync. Drive the
// display from a ticker and reconcile against audio.currentTime on every tick
// so it can never drift, then resync the instant the tab is visible again.
function bindProgressResync(){setInterval(syncTimeUI,1000);document.addEventListener('visibilitychange',function(){if(!document.hidden)syncTimeUI()});window.addEventListener('focus',syncTimeUI);window.addEventListener('pageshow',syncTimeUI)}
function loadVolume(){var sl=document.getElementById('volSlider');var saved=null;try{saved=localStorage.getItem('audiocoveVol')}catch(e){}if(saved!==null){var n=parseInt(saved,10);if(isFinite(n)){if(n<0)n=0;if(n>100)n=100;if(n<=0){var lv=null;try{lv=localStorage.getItem('audiocoveLastVol')}catch(e){}lastVolume=parseFloat(lv)>0?parseFloat(lv):1}sl.value=String(n)}}setVolume()}function setVolume(){var sl=document.getElementById('volSlider'),v=sl.value/100;audio.volume=v;if(v>0.001)lastVolume=v;try{localStorage.setItem('audiocoveVol',String(sl.value))}catch(e){}try{localStorage.setItem('audiocoveLastVol',String(lastVolume))}catch(e){}paintRange(sl);var off=v<=0.001;var btn=document.getElementById('muteBtn');btn.title=off?'Unmute':'Mute';btn.setAttribute('aria-label',btn.title);btn.innerHTML=off?svg('volumeOff'):svg('volume')}
function toggleMute(){var sl=document.getElementById('volSlider');if(audio.volume<=0.001){sl.value=Math.round((lastVolume||1)*100)}else{sl.value=0}setVolume()}
function topTracksN(n,includeUnplayed){var arr=tracks.slice();arr.sort(function(a,b){var d=playCount(b.id)-playCount(a.id);if(d)return d;return a.title.localeCompare(b.title)});var out=[];for(var i=0;i<arr.length&&out.length<n;i++)if(includeUnplayed||playCount(arr[i].id)>0)out.push(arr[i]);return out}
function topArtistsN(n){var m={};for(var i=0;i<tracks.length;i++){var c=playCount(tracks[i].id);if(c>0)m[tracks[i].artist]=(m[tracks[i].artist]||0)+c}var arr=[];for(var k in m)arr.push({name:k,count:m[k]});arr.sort(function(a,b){if(b.count!==a.count)return b.count-a.count;return a.name.localeCompare(b.name)});return arr.slice(0,n)}
function topAlbumsN(n){var m={};for(var i=0;i<tracks.length;i++){var c=playCount(tracks[i].id);if(c>0){var key=albumKey(tracks[i].artist,tracks[i].album);m[key]=(m[key]||0)+c}}var arr=[];for(var k in m)arr.push({key:k,count:m[k]});arr.sort(function(a,b){if(b.count!==a.count)return b.count-a.count;return a.key.localeCompare(b.key)});return arr.slice(0,n)}
function recentTracks(n){var ids=recentIds(),out=[];for(var i=0;i<ids.length&&out.length<n;i++){var t=trackById(ids[i]);if(t)out.push(t)}return out}
function renderHome(c){var rec=recentTracks(6),topS=topTracksN(6,false),topA=topArtistsN(10),topAl=topAlbumsN(10);var h='<div class="view-header"><h2>Home</h2><span class="count">'+tracks.length+' songs in library</span></div>';if(!rec.length)h+='<div class="home-hero">'+svg('music')+'<h3>Welcome to Audiocove</h3><p>Play some music and your dashboard will surface your most-played songs, artists and albums right here &mdash; suggestions update as you listen.</p></div>';else{var recHtml='';for(var r=0;r<rec.length;r++){var t=rec[r];recHtml+='<div class="track-mini" data-id="'+t.id+'"><span class="tm-art" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(t.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(t.title)+'</div><div class="tm-artist">'+escapeHtml(t.artist)+'</div></div><span class="tm-plays">'+playCount(t.id)+' plays</span></div>'}h+=sec('Recently played',rec.length+' songs','<div class="tm-grid">'+recHtml+'</div>')}if(topS.length)h+=sec('Your top songs','','<div class="tm-grid">'+topSongsHtml(topS)+'</div>');if(topA.length)h+=sec('Top artists',topA.length+'','<div class="card-scroll"><div class="artist-grid">'+topArtistsHtml(topA)+'</div></div>');if(topAl.length){var keys=[];for(var al=0;al<topAl.length;al++)keys.push(topAl[al].key);h+=sec('Top albums',topAl.length+'','<div class="card-scroll">'+albumGridHtml(keys)+'</div>')}if(!topS.length&&!topA.length&&!topAl.length&&!rec.length){var suggest=shuffled(tracks).slice(0,6);h+=sec('Start with',suggest.length+'','<div class="tm-grid">'+topSongsHtml(suggest)+'</div>')}c.innerHTML=h;bindHome(c,rec,topS)}
function topSongsHtml(list){var s='';for(var i=0;i<list.length;i++){var t=list[i];s+='<div class="track-mini" data-id="'+t.id+'"><span class="tm-art" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(t.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(t.title)+'</div><div class="tm-artist">'+escapeHtml(t.artist)+'</div></div><span class="tm-plays">'+playCount(t.id)+' plays</span></div>'}return s}
function topArtistsHtml(arr){var s='';for(var i=0;i<arr.length;i++){s+='<div class="artist-card" data-artist="'+escapeAttr(arr[i].name)+'">'+artistAvatarHtml(arr[i].name)+'<div class="artist-name">'+escapeHtml(arr[i].name)+'</div><div class="artist-meta">'+arr[i].count+' plays</div></div>'}return s}
function bindHome(c,rec,topS){var lists=[];if(rec.length)lists.push(rec);if(topS.length)lists.push(topS);var minis=c.getElementsByClassName('track-mini');for(var i=0;i<minis.length;i++){(function(row){row.onclick=function(){var id=row.getAttribute('data-id');playFromList(topSongsForHome(id),id)}})(minis[i])}var cards=c.getElementsByClassName('artist-card');for(var k=0;k<cards.length;k++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[k])}bindAlbumGrid(c)}
function topSongsForHome(id){var t=trackById(id);if(!t)return [];var out=[];for(var i=0;i<tracks.length;i++)if(tracks[i].artist===t.artist)out.push(tracks[i]);return out}
function openLyrics(){if(currentTrackIndex<0){showToast('Nothing is playing');return}if(document.getElementById('lyrFull'))return;var t=tracks[currentTrackIndex];var ov=document.createElement('div');ov.id='lyrFull';ov.className='lyr-full';ov.innerHTML='<div class="lyr-head"><button class="lyr-back" id="lyrBack" aria-label="Close" title="Close">'+svg('close')+'</button><div class="lyr-info"><div class="lyr-title" id="lyrFulTitle">'+escapeHtml(t.title)+'</div><div class="lyr-artist" id="lyrFulArtist">'+escapeHtml(t.artist)+'</div></div></div><div class="lyr-body"><div class="np-lyrics-panel open" id="npLyricsPanel">Loading lyrics...</div></div><div class="lyr-foot"><button class="ctrl-btn play-main" id="lyrFullPlay" title="'+(audio.paused?'Play':'Pause')+'" aria-label="'+(audio.paused?'Play':'Pause')+'">'+svg(audio.paused?'play':'pause')+'</button></div>';function close(){ov.remove();lastLyricIdx=-1;lyricLines=[]}document.body.appendChild(ov);document.getElementById('lyrBack').onclick=close;document.getElementById('lyrFullPlay').onclick=togglePlay;lastLyricIdx=-1;lyricLines=[];loadNPLyrics()}function toggleNpFav(){if(currentTrackIndex<0)return;var id=tracks[currentTrackIndex].id,fav;if(favorites[id]){delete favorites[id];fav=false}else{favorites[id]=true;fav=true}saveFavorites();var b=document.getElementById('npFavBtn');if(b){b.innerHTML=svg(fav?'heart':'heartOutline');b.classList.toggle('active',fav);b.title=fav?'Unfavorite':'Favorite';b.setAttribute('aria-label',b.title)}}
function renderNowPlaying(c){if(currentTrackIndex<0){c.innerHTML=emptyHtml('Nothing is playing. Pick a song to get started.');return}var t=tracks[currentTrackIndex];c.innerHTML='<div class="np-stage"><div class="np-head"><span class="np-party-chip" id="npPartyChip" style="display:none"></span></div><div class="np-content"><div class="big-player"><div class="np-cover-wrap"><svg id="npDef" viewBox="0 0 24 24"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg><img id="npCover" src="" alt="Artwork"></div><div class="np-info"><div class="np-title" id="npTitle"></div><div class="np-artist" id="npArtist"></div><div class="np-album" id="npAlbum"></div><div class="np-actions"><button class="np-ibtn'+(favorites[t.id]?' active':'')+'" id="npFavBtn" title="Favorite" aria-label="Favorite">'+svg(favorites[t.id]?'heart':'heartOutline')+'</button><button class="np-ibtn" id="npLyricBtn" title="Lyrics" aria-label="Lyrics">'+svg('lyrics')+'</button></div></div></div></div></div>';var npAlbumEl=document.getElementById('npAlbum');npAlbumEl.onclick=function(){navigate('albumDetail',npAlbumEl.getAttribute('data-key'))};document.getElementById('npFavBtn').onclick=toggleNpFav;document.getElementById('npLyricBtn').onclick=openLyrics;refreshNpPartyChip();refreshNowPlayingUI()}
function refreshNpPartyChip(){var chip=document.getElementById('npPartyChip');if(!chip)return;if(partyState.active){chip.style.display='inline-flex';chip.innerHTML='<span class="dot"></span><svg viewBox="0 0 24 24"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg>'+(partyState.listeners||0)+' listening';chip.title='Listen party is live'}else{chip.style.display='none'}}
var lyricLines=[];
function loadNPLyrics(){var panel=document.getElementById('npLyricsPanel');if(!panel)return;if(currentTrackIndex<0)return;lastLyricIdx=-1;lyricLines=[];var id=tracks[currentTrackIndex].id;panel.style.display='';panel.dataset.synced='0';panel.innerHTML='<div style="color:var(--text-faint)">Loading lyrics...</div>';var xhr=new XMLHttpRequest();xhr.open('GET','/api/lyrics?path='+encodeURIComponent(id),true);xhr.onload=function(){var p=document.getElementById('npLyricsPanel');if(!p)return;var none=function(msg){lyricLines=[];p.dataset.synced='0';p.innerHTML='<div class="lyr-note" style="padding:0">'+(msg||'No lyrics found for this song.')+'</div>'};if(xhr.status<200||xhr.status>=300){none();return}var d={};try{d=JSON.parse(xhr.responseText)}catch(e){none();return}var txt=d.text||'';if(!txt.trim()){none();return}if(d.synced){renderSyncedLyrics(p,txt,d.source)}else{p.innerHTML='';p.dataset.synced='0';p.textContent=txt;if(d.source==='lrclib'){p.insertAdjacentHTML('beforeend','<div class="lyr-note" style="padding:0">Lyrics provided by LRCLIB</div>')}p.style.display=''}};xhr.onerror=function(){};xhr.send()}
function renderSyncedLyrics(p,text,src){var re=/^\[(\d{1,3}):(\d{2})(?:\.(\d{1,3}))?\]\s*(.*)$/;var lines=text.split('\n');var html='';for(var i=0;i<lines.length;i++){var raw=lines[i].replace(/\r/g,'');var m=re.exec(raw);if(!m){if(raw.indexOf('[')===0)continue;lyricLines.push(-1);html+='<div class="lyr-line">'+(raw?escapeHtml(raw):'&nbsp;')+'</div>';continue}var sec=parseInt(m[1],10)*60+parseInt(m[2],10)+(m[3]?parseInt(m[3],10)/Math.pow(10,m[3].length):0);lyricLines.push(sec);html+='<div class="lyr-line">'+(m[4]?escapeHtml(m[4]):'&nbsp;')+'</div>'}p.innerHTML=html+'<div class="lyr-note">'+(src==='lrclib'?'Lyrics provided by LRCLIB':'Synced lyrics &mdash; highlighted line follows the song')+'</div>';p.dataset.synced='1';p.style.display='';updateLyricHighlight()}
var lastLyricIdx=-1;function updateLyricHighlight(){var p=document.getElementById('npLyricsPanel');if(!p||p.style.display==='none'||p.dataset.synced!=='1'||!lyricLines.length)return;var sc=p.closest('.lyr-body')||p;var t=audio.currentTime||0,idx=-1;for(var i=0;i<lyricLines.length;i++){if(lyricLines[i]>=0&&lyricLines[i]<=t)idx=i;else if(lyricLines[i]>t)break}if(idx===lastLyricIdx)return;lastLyricIdx=idx;var kids=p.children;for(var j=0;j<kids.length;j++){kids[j].classList.toggle('active',j===idx)}if(idx>=0){var el=kids[idx];var rel=el.getBoundingClientRect().top-sc.getBoundingClientRect().top;if(rel<sc.clientHeight/3||rel>sc.clientHeight*2/3){var target=sc.scrollTop+rel-sc.clientHeight/2+el.offsetHeight/2;if(target<0)target=0;if(target>sc.scrollHeight-sc.clientHeight)target=Math.max(0,sc.scrollHeight-sc.clientHeight);if(sc.scrollTo)sc.scrollTo({top:target,behavior:'smooth'});else sc.scrollTop=target}}}
function playCardAlbum(card){var artist=card.getAttribute('data-artist'),album=card.getAttribute('data-album'),info=albumTracks(albumKey(artist,album));if(info.tracks.length)playFromList(info.tracks,info.tracks[0].id)}
function genreList(){var m={};for(var i=0;i<tracks.length;i++){var g=(tracks[i].genre||'').trim()||'Unknown';m[g]=(m[g]||0)+1}var arr=[];for(var k in m)arr.push({name:k,count:m[k]});arr.sort(function(a,b){if(b.count!==a.count)return b.count-a.count;return a.name.localeCompare(b.name)});return arr}
function genreTracks(g){g=(g||'').trim()||'Unknown';var out=[];for(var i=0;i<tracks.length;i++){var gg=(tracks[i].genre||'').trim()||'Unknown';if(gg===g)out.push(tracks[i])}return out}
function renderGenres(c){var h='<div class="view-header"><h2>Genres</h2></div>';var list=genreList();if(!list.length){c.innerHTML=h+emptyHtml('No genre tags found in your music.');return}var grid='<div class="genre-grid">';for(var i=0;i<list.length;i++){grid+='<div class="genre-card" data-genre="'+escapeAttr(list[i].name)+'"><div class="genre-art">'+svg('tag')+'</div><div class="genre-name">'+escapeHtml(list[i].name)+'</div><div class="genre-meta">'+list[i].count+' '+(list[i].count===1?'song':'songs')+'</div></div>'}grid+='</div>';h+=sec('All genres',list.length,grid);c.innerHTML=h;var cards=c.getElementsByClassName('genre-card');for(var j=0;j<cards.length;j++){(function(card){card.onclick=function(){navigate('genreDetail',card.getAttribute('data-genre'))}})(cards[j])}}
function folderKids(dir){dir=dir||'';var prefix=dir?dir+'/':'';var subs={},songs=[],out=[];for(var i=0;i<tracks.length;i++){var id=tracks[i].id;if(dir&&id.substring(0,prefix.length)!==prefix)continue;var rest=id.substring(prefix.length);if(rest.indexOf('/')>=0){var seg=rest.substring(0,rest.indexOf('/'));subs[seg]=(subs[seg]||0)+1}else{songs.push(tracks[i])}}var names=Object.keys(subs).sort();for(var k=0;k<names.length;k++)out.push({name:names[k],count:subs[names[k]]});return {subs:out,songs:songs}}
function folderTracks(dir){dir=dir||'';var prefix=dir?dir+'/':'';var out=[];for(var i=0;i<tracks.length;i++){var id=tracks[i].id;if(!dir||id.substring(0,prefix.length)===prefix)out.push(tracks[i])}return out}
function renderFolders(c){var k=folderKids('');var h='<div class="view-header"><h2>Folders</h2></div>';if(!k.subs.length&&!k.songs.length){c.innerHTML=h+emptyHtml('Your music is stored outside folders.');return}if(k.subs.length){var g='<div class="folder-grid">';for(var i=0;i<k.subs.length;i++){g+='<div class="folder-card" data-dir="'+escapeAttr(k.subs[i].name)+'"><div class="folder-ic">'+svg('folder')+'</div><div class="folder-name">'+escapeHtml(k.subs[i].name)+'</div><div class="folder-meta">'+k.subs[i].count+' '+(k.subs[i].count===1?'song':'songs')+'</div></div>'}g+='</div>';h+='<div class="sec">'+g+'</div>'}c.innerHTML=h;if(k.songs.length){h+='<div class="sec"><div class="sec-title">Songs<span class="cnt">'+k.songs.length+'</span></div><table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="fRootBody"></tbody></table></div>';c.innerHTML=h;renderTrackRows(k.songs,null,null,null,'fRootBody')}else{c.innerHTML=h}var cards=c.getElementsByClassName('folder-card');for(var j=0;j<cards.length;j++){(function(card){card.onclick=function(){navigate('folderDetail',card.getAttribute('data-dir'))}})(cards[j])}}
function renderFolder(c,dir){dir=dir||'';var k=folderKids(dir),all=folderTracks(dir);var segs=dir?dir.split('/'):[];var name=segs.length?segs[segs.length-1]:'Folders';var h='<div class="folder-nav"><button class="btn-ghost btn-back" id="folderUpBtn" title="Go up one level" aria-label="Up one level">'+svg('back')+' Up</button><div class="crumbs"><span class="chip" data-dir="">All folders</span>';var acc='';for(var s=0;s<segs.length;s++){acc=acc?(acc+'/'+segs[s]):segs[s];h+='<span class="chip" data-dir="'+escapeAttr(acc)+'">'+escapeHtml(segs[s])+'</span>'}h+='</div><div class="view-actions"><button class="btn-play" id="folderPlayBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="folderShuffleBtn">'+svg('shuffle')+' Shuffle</button></div></div>';if(!k.subs.length&&!k.songs.length){c.innerHTML=h+emptyHtml('This folder is empty.');var pb0=document.getElementById('folderPlayBtn');if(pb0)pb0.onclick=function(){showToast('Nothing to play')};var sb0=document.getElementById('folderShuffleBtn');if(sb0)sb0.onclick=function(){showToast('Nothing to play')};var ub0=document.getElementById('folderUpBtn');if(ub0)ub0.onclick=function(){var p0=dir.indexOf('/')>=0?dir.substring(0,dir.lastIndexOf('/')):'';if(p0)navigate('folderDetail',p0);else navigate('folders')};var chips0=c.getElementsByClassName('chip');for(var bc=0;bc<chips0.length;bc++){(function(ch){ch.onclick=function(){var d=ch.getAttribute('data-dir');if(!d)navigate('folders');else navigate('folderDetail',d)}})(chips0[bc])}return}if(k.subs.length){var g='<div class="folder-grid">';for(var i=0;i<k.subs.length;i++){var cd=dir?dir+'/'+k.subs[i].name:k.subs[i].name;g+='<div class="folder-card" data-dir="'+escapeAttr(cd)+'"><div class="folder-ic">'+svg('folder')+'</div><div class="folder-name">'+escapeHtml(k.subs[i].name)+'</div><div class="folder-meta">'+k.subs[i].count+' '+(k.subs[i].count===1?'song':'songs')+'</div></div>'}g+='</div>';h+='<div class="sec">'+g+'</div>'}if(k.songs.length){h+='<div class="sec"><div class="sec-title">Songs<span class="cnt">'+k.songs.length+'</span></div><table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table></div>'}c.innerHTML=h;var cards=c.getElementsByClassName('folder-card');for(var a=0;a<cards.length;a++){(function(card){card.onclick=function(){navigate('folderDetail',card.getAttribute('data-dir'))}})(cards[a])}var chips=c.getElementsByClassName('chip');for(var b=0;b<chips.length;b++){(function(ch){ch.onclick=function(){var d=ch.getAttribute('data-dir');if(!d)navigate('folders');else navigate('folderDetail',d)}})(chips[b])}var pb=document.getElementById('folderPlayBtn');if(pb)pb.onclick=function(){var arr=all;if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};var sb=document.getElementById('folderShuffleBtn');if(sb)sb.onclick=function(){var arr=shuffled(all);if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id);showToast('Shuffled '+arr.length+' songs')};var ub=document.getElementById('folderUpBtn');if(ub)ub.onclick=function(){var parent=dir.indexOf('/')>=0?dir.substring(0,dir.lastIndexOf('/')):'';if(parent)navigate('folderDetail',parent);else navigate('folders')};if(k.songs.length)renderTrackRows(k.songs)}
function renderGenre(c,g){var all=genreTracks(g||''),arr=filterList(all);if(!all.length){c.innerHTML='<div class="view-header"><h2>Genre</h2></div>'+emptyHtml('Genre not found.');return}renderTrackTable(c,arr,'No matching songs.',g||'Unknown','<button class="btn-play" id="playGenreBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="genreShuffleBtn">'+svg('shuffle')+' Shuffle</button>');var pg=document.getElementById('playGenreBtn');if(pg)pg.onclick=function(){playFromList(all,all[0].id)};var gs=document.getElementById('genreShuffleBtn');if(gs)gs.onclick=function(){playMixList(all,escapeHtml(g||'Unknown')+' mix',true)}}
var lastMix=[];
function shuffled(arr){var a=arr.slice();for(var i=a.length-1;i>0;i--){var k=Math.floor(Math.random()*(i+1));var tmp=a[i];a[i]=a[k];a[k]=tmp}return a}
function playMixList(list,label,shuffleIt){var src=list.slice();if(!src.length){showToast('Nothing to play here yet');return}lastMix=list.slice();if(shuffleIt)src=shuffled(src);playFromList(src,src[0].id);showToast(label+' started')}
function smartMixCards(){var cards=[],top=topTracksN(30,false);if(!top.length)top=topTracksN(30,true);if(top.length)cards.push({k:'top',t:'Your top songs',s:'Your most-played tracks, remixed.',count:top.length,fn:function(){playMixList(top,'Top songs mix',true)}});var fav=favoriteTracks();if(fav.length)cards.push({k:'fav',t:'Favorites mix',s:'Everything you hearted, mixed.',count:fav.length,fn:function(){playMixList(fav,'Favorites mix',true)}});var fresh=[];for(var i=0;i<tracks.length;i++)if(!playCount(tracks[i].id))fresh.push(tracks[i]);if(fresh.length)cards.push({k:'fresh',t:'Fresh finds',s:'Songs you have not played yet.',count:fresh.length,fn:function(){playMixList(shuffled(fresh),'Fresh finds mix',true)}});var rec=recentIds(),rd=[];for(var r=0;r<tracks.length;r++){var tt=tracks[r];if(playCount(tt.id)>=2&&rec.indexOf(tt.id)<0)rd.push(tt)}rd.sort(function(a,b){return playCount(b.id)-playCount(a.id)});if(rd.length>=4)cards.push({k:'redis',t:'Rediscover',s:'Played often before, not much lately.',count:rd.length,fn:function(){playMixList(shuffled(rd),'Rediscover mix',true)}});var un=[];for(var u=0;u<tracks.length;u++){var ft=tracks[u];if(favorites[ft.id]&&playCount(ft.id)<=1)un.push(ft)}if(un.length>=4)cards.push({k:'under',t:'Underrated favorites',s:'Hearted but rarely played.',count:un.length,fn:function(){playMixList(shuffled(un),'Underrated favorites mix',true)}});var am={},arTop=null,arMax=0;for(var a=0;a<tracks.length;a++){var atr=tracks[a],pc=playCount(atr.id);if(pc){am[atr.artist]=(am[atr.artist]||0)+pc;if(am[atr.artist]>arMax){arMax=am[atr.artist];arTop=atr.artist}}}if(arTop){var atr2=[];for(var b=0;b<tracks.length;b++)if(tracks[b].artist===arTop)atr2.push(tracks[b]);if(atr2.length>=4)cards.push({k:'art',t:escapeHtml(arTop)+' focus',s:'Everything by your most-played artist.',count:atr2.length,fn:function(){playMixList(shuffled(atr2),arTop+' focus mix',true)}})}var gm={};for(var d=0;d<tracks.length;d++){var gt=tracks[d],gn=(gt.genre||'').trim(),gc=playCount(gt.id);if(!gn||!gc)continue;gm[gn]=(gm[gn]||0)+gc}var topG=null,tgMax=0;for(var g in gm)if(gm[g]>tgMax){tgMax=gm[g];topG=g}if(topG){var gts=genreTracks(topG);if(gts.length>=4)cards.push({k:'gen',t:escapeHtml(topG)+' mix',s:'Your most-listened genre, mixed.',count:gts.length,fn:function(){playMixList(shuffled(gts),topG+' mix',true)}})}return cards}
function renderMixes(c){var madeForYou=smartMixCards();var h='<div class="view-header"><h2>Mixes</h2>'+(lastMix.length?'<button class="btn-ghost" id="saveMixBtn">'+svg('plus')+' Save last mix as playlist</button>':'')+'</div>';if(!madeForYou.length){c.innerHTML=h+emptyHtml('Play and favorite a few songs and smart mixes will appear here.');return}var grid='<div class="mix-grid">';for(var i=0;i<madeForYou.length;i++){grid+='<div class="mix-card" data-mix="'+madeForYou[i].k+'"><div class="mix-art">'+svg('sparkles')+'</div><div class="mix-name">'+madeForYou[i].t+'</div><div class="mix-sub">'+madeForYou[i].count+' songs &middot; '+madeForYou[i].s+'</div></div>'}grid+='</div>';h+=sec('Made for you',madeForYou.length,grid);var gl=genreList();if(gl.length){var chips='<div class="genre-chips">';for(var n=0;n<gl.length;n++){chips+='<button class="chip" data-genre="'+escapeAttr(gl[n].name)+'">'+escapeHtml(gl[n].name)+'</button>'}chips+='</div>';h+=sec('Genre mixes',gl.length,chips)}c.innerHTML=h;var cards=c.getElementsByClassName('mix-card');for(var q=0;q<cards.length;q++){(function(card){var mk=card.getAttribute('data-mix');card.onclick=function(){for(var w=0;w<madeForYou.length;w++)if(madeForYou[w].k===mk)madeForYou[w].fn()}})(cards[q])}var chipsEl=c.getElementsByClassName('chip');for(var z=0;z<chipsEl.length;z++){(function(chip){chip.onclick=function(){var gn=chip.getAttribute('data-genre');playMixList(genreTracks(gn),gn+' mix',true)}})(chipsEl[z])}var sb=document.getElementById('saveMixBtn');if(sb)sb.onclick=saveMixAsPlaylist}
function saveMixAsPlaylist(){if(!lastMix.length)return;openModal('Save as playlist','<div>Keep this mix as a playlist for later?</div><input type="text" id="mixName" class="modal-input" value="'+escapeAttr('My mix '+new Date().toLocaleDateString())+'" maxlength="60" autocomplete="off"><div style="font-size:12px;color:var(--text-faint);margin-top:6px">'+(lastMix.length||0)+' songs will be included.</div>','Save','btn-play',function(){var inp=document.getElementById('mixName');var nm=inp?inp.value.trim():'';if(!nm){showToast('Enter a name');return false}var pl={id:'pl'+Date.now(),name:nm,ids:[]};for(var i=0;i<lastMix.length;i++)pl.ids.push(lastMix[i].id);playlists.unshift(pl);savePlaylists();lastMix=[];showToast('Playlist created');navigate('playlists');return true},'#mixName')}
function networkCheck(){var modal=openModal('Check other devices','<div style="font-size:12px;color:var(--text-faint)">Checking the network...</div>','Close','btn-play',function(){return true},null,true);var box=modal.querySelector('.modal-body');var xhr=new XMLHttpRequest();xhr.open('GET','/api/network',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){try{showNetworkResult(JSON.parse(xhr.responseText),box)}catch(e){box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Could not read the result.</div>'}}else{box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Network check is only available on this computer.</div>'}};xhr.onerror=function(){box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Connection error.</div>'};xhr.send()}
function showNetworkResult(d,box){var h='';for(var i=0;i<d.urls.length;i++){h+='<div class="net-addr"><a href="'+d.urls[i]+'">'+escapeHtml(d.urls[i])+'</a></div>'}var ln='<div class="net-addr">Listening on all interfaces, port '+d.port+'</div>';var msg;if(d.lanCandidate){msg='<div style="color:var(--text-dim);font-size:12px;margin:8px 0">Your network looks fine. Try opening a network address from your phone or another computer.</div>'}else{msg='<div style="color:#fca5a5;font-size:12px;margin:6px 0">This computer is not on a LAN network, so other devices cannot reach it right now.</div>'}var fw='';if(d.firewallAllowed){fw='<div style="color:var(--accent-2);font-size:12px">Firewall: port '+d.port+' is allowed</div>'}else{fw='<div style="color:#fca5a5;font-size:12px">Firewall: port '+d.port+' is blocked for other devices</div><button class="btn-play" id="fwAddBtn" style="margin-top:8px;font-size:12px">Allow port '+d.port+' in firewall</button>'}box.innerHTML='<div style="font-size:13px;color:var(--text);margin-bottom:8px">Connect from another device using:</div>'+h+ln+fw+msg+'<div style="font-size:11px;color:var(--text-faint);margin-top:8px">Open any of the addresses above in a browser on the other device. If that fails, check the firewall and that both devices share the same Wi-Fi.</div>';var fb=document.getElementById('fwAddBtn');if(fb)fb.onclick=function(){addFirewallRule(d,box)}}
function addFirewallRule(d,box){box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Adding firewall rule...</div>';var xhr=new XMLHttpRequest();xhr.open('POST','/api/firewalladd',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){box.innerHTML='<div style="color:var(--accent-2);font-size:12px">Firewall rule added. Try connecting again - Windows may show a prompt to allow access.</div>'}else{box.innerHTML='<div style="color:#fca5a5;font-size:12px">Could not add the firewall rule. It may already exist, or you need to run the server as administrator once.</div>'}};xhr.onerror=function(){box.innerHTML='<div style="color:#fca5a5;font-size:12px">Connection error.</div>'};xhr.send(JSON.stringify({port:d.port}))}
function viewLog(){var xhr=new XMLHttpRequest();xhr.open('GET','/api/log?lines=500',true);xhr.onload=function(){var d={};try{d=JSON.parse(xhr.responseText)}catch(e){}var lines=d.lines||[];var body='<div style="display:flex;justify-content:space-between;align-items:center;gap:10px;margin-bottom:8px;flex-wrap:wrap"><span style="font-size:12px;color:var(--text-faint)">'+(d.total||0)+' lines, showing '+(lines.length||0)+'</span><button class="btn-danger" id="logClearBtn">'+svg('trash')+' Clear log</button></div><pre class="logbox">'+escapeHtml(lines.join('\n')||'Log is empty.')+'</pre>';var modal=openModal('Server log',body,'Close','btn-play',function(){return true},null,true);var cb=document.getElementById('logClearBtn');if(cb)cb.onclick=function(){clearLog(modal)}};xhr.onerror=function(){showToast('Could not read the log')};xhr.send()}
function clearLog(modal){var xhr=new XMLHttpRequest();xhr.open('DELETE','/api/log',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){showToast('Log cleared');if(modal)modal.remove()}else{showToast('Could not clear the log')}};xhr.onerror=function(){showToast('Could not clear the log')};xhr.send()}
function bindMediaSession(){if(!('mediaSession' in navigator))return;try{navigator.mediaSession.setActionHandler('play',function(){audio.play()});navigator.mediaSession.setActionHandler('pause',function(){audio.pause()});navigator.mediaSession.setActionHandler('previoustrack',prevTrack);navigator.mediaSession.setActionHandler('nexttrack',nextTrack);navigator.mediaSession.setActionHandler('seekto',function(d){if(d&&d.seekTime!=null&&isFinite(audio.duration))audio.currentTime=d.seekTime})}catch(e){}}
function updateMediaSession(t,coverUrl){if(!('mediaSession' in navigator)||!t)return;try{navigator.mediaSession.metadata=new MediaMetadata({title:t.title,artist:t.artist,album:t.album,artwork:[{src:location.origin+coverUrl,sizes:'512x512'}]})}catch(e){}}
function fmtTime(s){if(!isFinite(s))return'0:00';var m=Math.floor(s/60),sec=Math.floor(s%60);return m+':'+(sec<10?'0':'')+sec}
var lastSearchView=null;
// Typing must not re-run the search; it only decides whether the clear
// button is worth showing.
function onSearchInput(){syncSearchClear()}
function syncSearchClear(){var b=document.getElementById('searchClear'),i=document.getElementById('searchInput');if(!b||!i)return;b.style.display=i.value?'inline-flex':'none'}
function clearSearch(){var i=document.getElementById('searchInput');i.value='';submitSearch();i.focus()}
function submitSearch(){var i=document.getElementById('searchInput');appliedSearch=(i.value||'').toLowerCase().trim();syncSearchClear();if(searchQuery()){if(currentView!=='search')lastSearchView=currentView;renderSearch(document.getElementById('mainContent'))}else{renderView(lastSearchView||'home',null);lastSearchView=null}}
function renderSearch(c){c.scrollTop=0;currentView='search';currentParam=null;updateNav('search');var q=searchQuery();if(!q){c.innerHTML=emptyHtml('Type in the search bar to find tracks, artists and albums.');return}var songs=[],arts=[],smap={},albs=[],amap={},pls=[];for(var i=0;i<tracks.length;i++){var t=tracks[i];var mS=t.title.toLowerCase().indexOf(q)>=0,mA=t.artist.toLowerCase().indexOf(q)>=0,mAL=t.album.toLowerCase().indexOf(q)>=0;if(!mS&&!mA&&!mAL)continue;if(mS)songs.push(t);if(mA&&!smap[t.artist]){smap[t.artist]=1;arts.push(t.artist)}if(mAL&&!amap[albumKey(t.artist,t.album)]){amap[albumKey(t.artist,t.album)]=1;albs.push(albumKey(t.artist,t.album))}}for(var k=0;k<playlists.length;k++)if((playlists[k].name||'').toLowerCase().indexOf(q)>=0)pls.push(playlists[k]);var h='<div class="view-header"><h2>Results for &ldquo;'+escapeHtml(q)+'&rdquo;</h2></div>';if(!songs.length&&!arts.length&&!albs.length&&!pls.length){c.innerHTML=h+emptyHtml('Nothing matched your search.');return}var uid='sr'+Date.now();if(songs.length)h+=sec('Songs',songs.length,'<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="'+uid+'s"></tbody></table>');if(arts.length){var ah='<div class="artist-grid">';for(var a=0;a<arts.length;a++){var ac=0;for(var x=0;x<tracks.length;x++)if(tracks[x].artist===arts[a])ac++;ah+='<div class="artist-card" data-artist="'+escapeAttr(arts[a])+'">'+artistAvatarHtml(arts[a])+'<div class="artist-name">'+escapeHtml(arts[a])+'</div><div class="artist-meta">'+ac+' songs</div></div>'}ah+='</div>';h+=sec('Artists',arts.length,ah)}if(albs.length)h+=sec('Albums',albs.length,albumGridHtml(albs));if(pls.length){var ph='<div class="pl-grid">';for(var p=0;p<pls.length;p++){ph+='<div class="pl-card" data-plid="'+pls[p].id+'"><div class="pl-art">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-name">'+escapeHtml(pls[p].name||'Untitled')+'</div><div class="pl-meta">'+(pls[p].ids?pls[p].ids.length:0)+' songs</div></div></div>'}ph+='</div>';h+=sec('Playlists',pls.length,ph)}c.innerHTML=h;if(songs.length)renderTrackRows(songs,songs,'','',uid+'s');bindAlbumGrid(c);var cards=c.getElementsByClassName('artist-card');for(var v2=0;v2<cards.length;v2++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[v2])}var pcs=c.getElementsByClassName('pl-card');for(var v3=0;v3<pcs.length;v3++){(function(card){card.onclick=function(){navigate('playlistDetail',card.getAttribute('data-plid'))}})(pcs[v3])}}
function escapeHtml(s){if(s===null||s===undefined)return'';return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;').replace(/'/g,'&#39;')}function escapeAttr(s){return escapeHtml(s).replace(/\u0000/g,'')}
// --- remote access + share password ---------------------------------------
// Uses only single/double quotes: this block lives inside a Go raw string,
// so a backtick would terminate it.

function acVal(id){var e=document.getElementById(id);return e?e.value.trim():''}

function acJSON(method,url,body,cb){
  var x=new XMLHttpRequest();
  x.open(method,url,true);
  if(body!==null&&body!==undefined)x.setRequestHeader('Content-Type','application/json');
  x.onload=function(){
    var d={};
    try{d=JSON.parse(x.responseText)||{}}catch(e){d={message:x.responseText||''}}
    cb(x.status,d);
  };
  x.onerror=function(){cb(0,{message:'Connection error'})};
  if(body!==null&&body!==undefined)x.send(JSON.stringify(body));else x.send();
}

var acLoginBuilt=false;
function acShowLogin(){
  if(acLoginBuilt)return;
  acLoginBuilt=true;
  var back=document.createElement('div');
  back.id='acLoginGate';
  back.style.cssText='position:fixed;inset:0;z-index:99999;background:var(--bg,#0b0b0f);display:flex;align-items:center;justify-content:center;padding:24px';
  back.innerHTML='<form style="width:100%;max-width:330px;text-align:center">'
    +'<div class="logo" style="width:56px;height:56px;margin:0 auto 16px"><img src="/favicon.ico" alt="Audiocove" draggable="false" style="width:100%;height:100%;object-fit:contain"></div>'
    +'<div style="font-size:24px;font-weight:600;color:var(--text,#fff);margin-bottom:6px">Audiocove</div>'
    +'<div style="font-size:13px;color:var(--text-faint,#888);margin-bottom:20px;line-height:1.5">This library is private.<br>Enter the password to listen.</div>'
    +'<input type="password" id="acLoginPw" autocomplete="current-password" placeholder="Password" style="width:100%;padding:12px 14px;font-size:16px;border-radius:10px;border:1px solid var(--border,#333);background:var(--surface,#16161c);color:var(--text,#fff);text-align:center;outline:none">'
    +'<div id="acLoginErr" style="min-height:18px;margin-top:8px;font-size:12px;color:#ff6b6b"></div>'
    +'<button type="submit" style="width:100%;margin-top:4px;padding:12px;font-size:15px;font-weight:600;border-radius:10px;border:0;background:var(--accent,#5b8cff);color:#fff;cursor:pointer">Unlock</button>'
    +'</form>';
  document.body.appendChild(back);
  var form=back.querySelector('form');
  var pw=back.querySelector('#acLoginPw');
  var err=back.querySelector('#acLoginErr');
  setTimeout(function(){pw.focus()},60);
  form.onsubmit=function(e){
    e.preventDefault();
    err.textContent='';
    var x=new XMLHttpRequest();
    x.open('POST','/api/auth/login',true);
    x.setRequestHeader('Content-Type','application/json');
    x.onload=function(){
      if(x.status>=200&&x.status<300){location.reload();return}
      err.textContent=x.status===429?'Too many attempts. Try again shortly.':'Wrong password';
      pw.value='';pw.focus();
    };
    x.onerror=function(){err.textContent='Connection error'};
    x.send(JSON.stringify({password:pw.value}));
  };
}

function acCheckAuth(){
  acJSON('GET','/api/auth/state',null,function(code,s){
    if(code>=200&&code<300&&s.required&&!s.authed)acShowLogin();
  });
}

var acShareModal=null,acShareData=null,acShareBusy=false,acShareIntent='start',acSharePollTimer=null;
function acShareStatus(d){
  var st=d.status||{};
  var h='<div style="margin-top:18px;padding-top:14px;border-top:1px solid var(--border);min-height:96px">';
  h+='<div style="font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px;margin-bottom:8px">Status</div>';
  if(acShareBusy){
    h+='<div style="display:flex;align-items:center;font-size:13px;color:var(--text-dim)"><span class="spinner-sm" style="margin-right:8px"></span>'+(acShareIntent==='stop'?'Turning off online access':'Turning on online access')+'...</div></div>';
    return h;
  }
  if(!d.frpcPresent){
    h+='<div style="font-size:13px;color:#ff6b6b;line-height:1.5">frpc.exe was not found next to the program. Put it in the assets folder to enable sharing.</div>';
  }else if(st.running&&st.online){
    h+='<div style="font-size:13px;color:#4ade80">Online &middot; up '+escapeHtml(st.uptime||'a moment')+'</div>';
    if(st.url){
      h+='<div style="margin-top:10px;display:flex;gap:8px;align-items:stretch">';
      h+='<input class="modal-input" readonly value="'+escapeAttr(st.url)+'" style="flex:1;font-size:13px;margin-top:0">';
      h+='<button class="btn-ghost" id="acCopy" style="flex-shrink:0">Copy</button></div>';
      h+='<div style="font-size:12px;color:var(--text-faint);margin-top:8px">Share this link and the password with whoever should listen.</div>';
    }
    h+='<button class="btn-ghost" id="acToggle" style="margin-top:12px">Stop sharing</button>';
  }else if(st.running){
    h+='<div style="font-size:13px;color:#fbbf24">Connecting to the relay...</div>';
    if(st.log)h+='<div style="font-size:11px;color:var(--text-faint);margin-top:6px;word-break:break-word">'+escapeHtml(st.log)+'</div>';
    h+='<button class="btn-ghost" id="acToggle" style="margin-top:12px">Stop</button>';
  }else if(st.nameTaken){
    h+='<div style="font-size:13px;color:#ff6b6b;line-height:1.5"><b>'+escapeHtml(st.subdomain||'That name')+'</b> is already taken. Only one person can hold an address at a time.</div>';
    h+='<div style="font-size:12px;color:var(--text-faint);margin-top:6px;line-height:1.5">Someone else is already using it, so sharing was stopped rather than left retrying. Change the address above, press Save, then press Go online.</div>';
  }else{
    h+='<div style="font-size:13px;color:var(--text-faint)">Offline</div>';
    if(st.error)h+='<div style="font-size:11px;color:#ff6b6b;margin-top:6px;word-break:break-word">'+escapeHtml(st.error)+'</div>';
    if(d.frpcPresent)h+='<button class="btn-ghost" id="acToggle" style="margin-top:12px">Go online</button>';
  }
  h+='</div>';
  return h;
}

function acNormSub(s){
  return String(s||'').trim().toLowerCase().replace(/[^a-z0-9-]/g,'').replace(/^-+|-+$/g,'').slice(0,63);
}

function acWireShare(){
  if(!acShareModal)return;
  var tg=acShareModal.querySelector('#acToggle');
  if(tg)tg.onclick=function(){
    if(acShareBusy)return;
    var stopping=!!(acShareData&&acShareData.status&&acShareData.status.running);
    acShareIntent=stopping?'stop':'start';
    acShareBusy=true;
    var okb=acShareModal.querySelector('[data-x="ok"]');
    if(okb)okb.disabled=true;
    acRenderShare(acShareData);
    acJSON('POST',stopping?'/api/tunnel/stop':'/api/tunnel/start',null,function(code,resp){
      if(code>=200&&code<300){acSharePoll(0)}
      else{acShareBusy=false;showToast((resp&&resp.message)||'Could not change sharing');acRefreshShare()}
    });
  };
  var cp=acShareModal.querySelector('#acCopy');
  if(cp)cp.onclick=function(){
    var inp=acShareModal.querySelector('input[readonly]');
    if(!inp)return;
    inp.select();
    var done=false;
    try{done=document.execCommand('copy')}catch(e){}
    if(navigator.clipboard&&navigator.clipboard.writeText){
      navigator.clipboard.writeText(inp.value).then(function(){showToast('Link copied')},function(){showToast(done?'Link copied':'Copy the link manually')});
    }else{
      showToast(done?'Link copied':'Copy the link manually');
    }
  };
}

function acSharePoll(n){
  if(acSharePollTimer)clearTimeout(acSharePollTimer);
  if(n>=20){acShareBusy=false;acRefreshShare();return}
  acSharePollTimer=setTimeout(function(){
    if(!acShareModal||!acShareModal.isConnected){acShareBusy=false;return}
    acJSON('GET','/api/tunnel/status',null,function(code,d){
      if(code<200||code>=300){acShareBusy=false;acRefreshShare();return}
      acShareData=d;
      var st=d.status||{};
      var done=(acShareIntent==='stop')?(!st.running):(!!st.online||!!st.nameTaken||!!st.error);
      acRenderShare(d);
      if(done||n>=18){acShareBusy=false;acRenderShare(d);return}
      acSharePoll(n+1);
    });
  },800);
}

function acRenderShare(d){
  acShareData=d;
  var sub=d.subdomain||'';
  // already open? swap only the status block, so the dialog is never torn
  // down and rebuilt, which replayed the open animation and looked like
  // it opened twice
  if(acShareModal&&acShareModal.isConnected){
    var host=acShareModal.querySelector('#acShareStatus');
    if(host){
      host.innerHTML=acShareStatus(d);
      var okb2=acShareModal.querySelector('[data-x="ok"]');
      if(okb2)okb2.disabled=acShareBusy;
      var pg=acShareModal.querySelector('#acSubPreview');
      if(pg){var v=acNormSub(acVal('acSub'));pg.textContent=v?('https://'+v+'.audiocove.space'):'Lowercase letters, numbers and dashes.';pg.style.color=v?'var(--accent)':'var(--text-faint)'}
      acWireShare();
      return;
    }
  }
  var h='<div style="font-size:12px;color:var(--text-faint);line-height:1.55">Pick a name and a password, and your library gets a public address. Visitors from the internet enter the password; your own devices do not need it.</div>';
  h+='<div style="margin-top:16px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Your address</div>';
  h+='<input type="text" id="acSub" class="modal-input" value="'+escapeAttr(sub)+'" placeholder="yourname" autocomplete="off" spellcheck="false">';
  h+='<div id="acSubPreview" style="font-size:12px;color:var(--text-faint);margin-top:6px;word-break:break-all"></div>';
  h+='<div style="margin-top:16px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Password</div>';
  h+='<input type="text" id="acPw" class="modal-input" value="" placeholder="'+(d.passwordSet?'set - type to replace':'choose a password')+'" autocomplete="off">';
  h+='<div style="font-size:12px;color:var(--text-faint);margin-top:6px">Anyone with the link needs this to listen.</div>';
  h+='<div id="acShareStatus">'+acShareStatus(d)+'</div>';

  if(acShareModal)acShareModal.remove();
  acShareModal=openModal('Share online',h,'Save','btn-play',function(close,okb){
    var sub2=acNormSub(acVal('acSub')),pw=acVal('acPw');
    if(!sub2){showToast('Enter a name for your address');return false}
    setSavingBtn(okb,true);
    acJSON('PUT','/api/tunnel/config',{sub:sub2,password:pw,passwordSet:pw.length>0},function(code,resp){
      setSavingBtn(okb,false,'Save');
      if(code>=200&&code<300){showToast('Saved');acRefreshShare()}
      else showToast((resp&&resp.message)||'Could not save');
    });
    return false;
  },'#acSub');

  var subIn=acShareModal.querySelector('#acSub');
  var prev=acShareModal.querySelector('#acSubPreview');
  function acPreview(){
    var v=acNormSub(subIn.value);
    prev.textContent=v?('https://'+v+'.audiocove.space'):'Lowercase letters, numbers and dashes.';
    prev.style.color=v?'var(--accent)':'var(--text-faint)';
  }
  subIn.addEventListener('input',acPreview);
  acPreview();
  acWireShare();
}

function acRefreshShare(){
  acJSON('GET','/api/tunnel/status',null,function(code,d){
    if(code>=200&&code<300)acRenderShare(d);
  });
}

function acOpenShare(){
  if(acSharePollTimer){clearTimeout(acSharePollTimer);acSharePollTimer=null}
  acShareBusy=false;
  acJSON('GET','/api/tunnel/status',null,function(code,d){
    if(code>=200&&code<300)acRenderShare(d);
    else showToast((d&&d.message)||'Connection error');
  });
}

document.addEventListener('click',function(e){
  if(e.target&&e.target.closest&&e.target.closest('#shareOnlineBtn'))acOpenShare();
});
acCheckAuth();
window.onload=init;
</script></body></html>`
