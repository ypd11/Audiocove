package main

import (
	"bufio"
	"compress/gzip"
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
	mrand "math/rand"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
	"unicode/utf16"
	"unicode/utf8"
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
	// Key is the track's slash path, matching the map it is stored under.
	// It is only populated when the index is written to disk.
	Key    string `json:"key,omitempty"`
	Title  string `json:"title,omitempty"`
	Artist string `json:"artist,omitempty"`
	Album  string `json:"album,omitempty"`
	Genre  string `json:"genre,omitempty"`
	Year   int    `json:"year,omitempty"`
	Lyrics string `json:"lyrics,omitempty"`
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

// Cover art is held in RAM as the raw embedded image, so the cap is a memory
// decision, not a correctness one. 32 was sized for a small library and thrashed
// badly on a big one: every album view evicted everything else and re-read the
// art from disk, which on an external drive means a seek per album. A few
// hundred covers is a couple of tens of MB at most and removes the thrashing.
const coverCacheMax = 512

const lyricsEmptyTTL = 30 * time.Minute

var lrclibClient = &http.Client{Timeout: 7 * time.Second}

type lyricEntry struct {
	Text   string
	Synced bool
	Stored time.Time
}

// The lyrics cache has to be bounded. A successful lookup is cached forever
// (only empty answers expire), so on a library of any size every track ever
// played would accumulate in RAM for the lifetime of the process. On a server
// that stays up for months that is a slow leak, so the cache is capped and the
// least recently used entries are dropped once it is full.
const onlineLyricsMax = 400

var onlineLyrics = struct {
	sync.Mutex
	items map[string]lyricEntry
	order []string // keys, oldest first
}{items: map[string]lyricEntry{}}

func onlineLyricsPut(key string, e lyricEntry) {
	onlineLyrics.Lock()
	defer onlineLyrics.Unlock()
	if _, exists := onlineLyrics.items[key]; !exists {
		onlineLyrics.order = append(onlineLyrics.order, key)
	}
	onlineLyrics.items[key] = e
	for len(onlineLyrics.order) > onlineLyricsMax {
		oldest := onlineLyrics.order[0]
		onlineLyrics.order = onlineLyrics.order[1:]
		delete(onlineLyrics.items, oldest)
	}
}

// onlineLyricsTouch marks a key as the most recently used. Without it the cap
// evicts in insertion order, which is FIFO rather than LRU: a server that plays
// the same handful of albums on repeat would slowly discard everything it had
// learned about the rest of the library and then go and look it all up again.
func onlineLyricsTouch(key string) {
	onlineLyrics.Lock()
	defer onlineLyrics.Unlock()
	for i, k := range onlineLyrics.order {
		if k == key {
			onlineLyrics.order = append(onlineLyrics.order[:i], onlineLyrics.order[i+1:]...)
			onlineLyrics.order = append(onlineLyrics.order, key)
			return
		}
	}
}

var lyricStampRe = regexp.MustCompile(`\[\d{1,3}:\d{2}(?:[.:]\d{1,3})?\]`)

func stripLyricTimestamps(s string) string {
	return strings.TrimSpace(lyricStampRe.ReplaceAllString(s, ""))
}

func lyricCacheKey(meta TrackMeta) string {
	return strings.ToLower(strings.TrimSpace(meta.Artist) + "|" + strings.TrimSpace(meta.Album) + "|" + strings.TrimSpace(meta.Title))
}

// lookupLRCLIB asks LRCLIB for a track's lyrics, preferring the synced copy
// when both are offered. A non-nil error means the request never completed (no
// internet, DNS, timeout), which lets a caller tell "offline" apart from
// "LRCLIB simply has nothing for this song".
func lookupLRCLIB(meta TrackMeta) (string, bool, error) {
	u := "https://lrclib.net/api/get?" + url.Values{
		"artist_name": {meta.Artist},
		"track_name":  {meta.Title},
		"album_name":  {meta.Album},
	}.Encode()
	resp, err := lrclibClient.Get(u)
	if err != nil {
		return "", false, err
	}
	defer resp.Body.Close()
	if resp.StatusCode == http.StatusNotFound || resp.StatusCode != http.StatusOK {
		return "", false, nil
	}
	var out struct {
		SyncedLyrics string `json:"syncedLyrics"`
		PlainLyrics  string `json:"plainLyrics"`
	}
	if err := json.NewDecoder(resp.Body).Decode(&out); err != nil {
		return "", false, nil
	}
	if strings.TrimSpace(out.SyncedLyrics) != "" {
		return strings.TrimSpace(out.SyncedLyrics), true, nil
	}
	if strings.TrimSpace(out.PlainLyrics) != "" {
		return strings.TrimSpace(out.PlainLyrics), false, nil
	}
	return "", false, nil
}

// fetchOnlineLyrics is the automatic path: it serves a cached answer when it
// can and only asks LRCLIB otherwise. Empty answers expire so a track that was
// missing lyrics can be picked up later without a restart.
func fetchOnlineLyrics(meta TrackMeta) (string, bool) {
	key := lyricCacheKey(meta)
	onlineLyrics.Lock()
	v, ok := onlineLyrics.items[key]
	onlineLyrics.Unlock()
	if ok {
		onlineLyricsTouch(key)
		if v.Text != "" || time.Since(v.Stored) < lyricsEmptyTTL {
			return v.Text, v.Synced
		}
	}
	txt, synced, _ := lookupLRCLIB(meta)
	onlineLyricsPut(key, lyricEntry{Text: txt, Synced: synced, Stored: time.Now()})
	return txt, synced
}

// refetchOnlineLyrics ignores any cached answer and always asks LRCLIB, then
// overwrites the cache. It backs the "Update lyrics" button, so a track whose
// embedded tags hold junk text, or whose earlier lookup found nothing, gets a
// fresh try. The error is non-nil only when LRCLIB could not be reached.
func refetchOnlineLyrics(meta TrackMeta) (string, bool, error) {
	txt, synced, err := lookupLRCLIB(meta)
	if err != nil {
		return "", false, err
	}
	onlineLyricsPut(lyricCacheKey(meta), lyricEntry{Text: txt, Synced: synced, Stored: time.Now()})
	return txt, synced, nil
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
	scanning  sync.Mutex
	dir       string
	tracks    []Track
	metadata  map[string]TrackMeta
	fileCount int
	stamp     time.Time
	// lastScan is when the index was last rebuilt. stamp is the newest mtime in
	// the folder and only detects change; lastScan is what "last refreshed"
	// means to a person looking at the library screen.
	lastScan  time.Time
	scanned   bool
	covers    *coverCache
	// scanGen increases every time the index is replaced. Readers use it to
	// tell "the library changed under me" from "the library is empty".
	scanGen uint64
	// progress is how far the running scan has got, so a client that has just
	// pointed the server at a new folder can be told it is working rather than
	// being left on a blank page. It is deliberately a separate lock: writing
	// progress must not contend with readers of the published index.
	progMu   sync.Mutex
	progress scanProgress
}

// scanProgress is a snapshot of a scan in flight. Found counts the songs read
// so far, which is what a waiting user actually wants to see moving.
type scanProgress struct {
	Active bool
	Found  int
	Dir    string
}

// setProgress records where a scan has got to. Called from inside the walk, so
// it stays cheap and takes only its own lock.
func (l *Library) setProgress(found int, dir string) {
	l.progMu.Lock()
	l.progress = scanProgress{Active: true, Found: found, Dir: dir}
	l.progMu.Unlock()
}

func (l *Library) clearProgress() {
	l.progMu.Lock()
	l.progress = scanProgress{}
	l.progMu.Unlock()
}

func (l *Library) getProgress() scanProgress {
	l.progMu.Lock()
	defer l.progMu.Unlock()
	return l.progress
}

func newLibrary(dir string) *Library {
	return &Library{
		dir:      dir,
		metadata: make(map[string]TrackMeta),
		covers:   &coverCache{items: make(map[string]cachedCover)},
	}
}

// indexPath is where the scanned library is cached between runs. Tag reading is
// the slow part of starting up, and on a large library over an external drive it
// is slow enough to look like a hang. Caching the finished index means the
// server can serve the previous run's library instantly and refresh in the
// background.
func (l *Library) indexPath() string {
	sum := sha256.Sum256([]byte(strings.ToLower(l.dir)))
	return filepath.Join(configDir(), "library-index-"+hex.EncodeToString(sum[:8])+".json")
}

type savedIndex struct {
	Dir       string      `json:"dir"`
	FileCount int         `json:"fileCount"`
	Stamp     time.Time   `json:"stamp"`
	LastScan  time.Time   `json:"lastScan"`
	Tracks    []Track     `json:"tracks"`
	Metadata  []TrackMeta `json:"metadata"`
}

// indexLooksCorrupted reports whether the cached index carries the tell-tale
// U+FFFD replacement character in any display field. Only the short text fields
// are checked, so a single stray replacement character in a long lyric cannot
// force a rescan on every start.
func indexLooksCorrupted(s savedIndex) bool {
	bad := func(vals ...string) bool {
		for _, v := range vals {
			if strings.ContainsRune(v, 0xFFFD) {
				return true
			}
		}
		return false
	}
	for _, t := range s.Tracks {
		if bad(t.Title, t.Artist, t.Album, t.Genre) {
			return true
		}
	}
	return false
}

// loadIndex restores a previously scanned library for the same directory. It is
// best effort: anything unreadable or malformed is simply ignored, because the
// watcher will rescan and rebuild it anyway.
func (l *Library) loadIndex() bool {
	if l.dir == "" {
		// No folder is configured, so any index on disk describes some other
		// state and cannot be served anyway.
		return false
	}
	data, err := os.ReadFile(l.indexPath())
	if err != nil {
		return false
	}
	var s savedIndex
	if err := json.Unmarshal(data, &s); err != nil {
		return false
	}
	if s.Dir != l.dir || len(s.Tracks) == 0 {
		return false
	}
	// A build before tags were decoded defensively could have cached text that
	// was not valid UTF-8; json.Marshal turned every broken byte into U+FFFD,
	// and once that was on disk it was served forever because the directory
	// stamp never changed. Refuse such a cache so the tags are re-read.
	if indexLooksCorrupted(s) {
		log.Printf("library index contains replacement characters; rebuilding from tags")
		return false
	}
	meta := make(map[string]TrackMeta, len(s.Metadata))
	for _, m := range s.Metadata {
		meta[m.Key] = m
	}
	l.mu.Lock()
	l.tracks, l.metadata = s.Tracks, meta
	l.fileCount, l.stamp, l.scanned = s.FileCount, s.Stamp, true
	if !s.LastScan.IsZero() {
		l.lastScan = s.LastScan
	} else {
		l.lastScan = time.Now()
	}
	l.scanGen++
	l.mu.Unlock()
	log.Printf("library index restored: %d tracks from %s", len(s.Tracks), l.dir)
	return true
}

// saveIndex writes the current index out for the next start. It is called after
// every successful scan and must never be able to fail the scan itself.
func (l *Library) saveIndex() {
	l.mu.RLock()
	s := savedIndex{
		Dir:       l.dir,
		FileCount: l.fileCount,
		Stamp:     l.stamp,
		LastScan:  l.lastScan,
		Tracks:    l.tracks,
	}
	meta := make([]TrackMeta, 0, len(l.metadata))
	for k, m := range l.metadata {
		m.Key = k
		meta = append(meta, m)
	}
	l.mu.RUnlock()
	s.Metadata = meta
	if len(s.Tracks) == 0 {
		return
	}
	data, err := json.Marshal(s)
	if err != nil {
		return
	}
	path := l.indexPath()
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return
	}
	// Rename is atomic, so a crash mid-write can never leave a half-written
	// index that the next start would try to load.
	if err := os.Rename(tmp, path); err != nil {
		_ = os.Remove(tmp)
	}
}

// snapshotIndex returns the current library in the same shape that is written to
// disk, so a backup can carry it without reading the cache file back.
func (l *Library) snapshotIndex() savedIndex {
	l.mu.RLock()
	defer l.mu.RUnlock()
	meta := make([]TrackMeta, 0, len(l.metadata))
	for _, m := range l.metadata {
		meta = append(meta, m)
	}
	tracks := make([]Track, len(l.tracks))
	copy(tracks, l.tracks)
	return savedIndex{Dir: l.dir, FileCount: l.fileCount, Stamp: l.stamp, LastScan: l.lastScan, Tracks: tracks, Metadata: meta}
}

// applyIndex replaces the library with a restored index, writes it to the cache
// so it survives a restart, and publishes it to readers in one step. The
// directory is forced to this server's music folder: a backup taken on another
// machine should still describe the library this server actually serves.
func (l *Library) applyIndex(s savedIndex) bool {
	if len(s.Tracks) == 0 {
		return false
	}
	if l.dir == "" {
		// With no folder configured there is nowhere to serve these tracks
		// from, so restoring one here would publish a library that cannot play
		// a single file. Refuse it and let the owner choose a folder first.
		return false
	}
	s.Dir = l.dir
	data, err := json.Marshal(s)
	if err != nil {
		return false
	}
	tmp := l.indexPath() + ".tmp"
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return false
	}
	if err := os.Rename(tmp, l.indexPath()); err != nil {
		_ = os.Remove(tmp)
		return false
	}
	meta := make(map[string]TrackMeta, len(s.Metadata))
	for _, m := range s.Metadata {
		meta[m.Key] = m
	}
	l.mu.Lock()
	l.tracks, l.metadata = s.Tracks, meta
	l.fileCount, l.stamp, l.scanned = s.FileCount, s.Stamp, true
	if !s.LastScan.IsZero() {
		l.lastScan = s.LastScan
	} else {
		l.lastScan = time.Now()
	}
	l.scanGen++
	l.mu.Unlock()
	return true
}

// dirStamp summarises a library directory as (newest mtime, audio file count)
// so a cheap poll can tell whether anything changed before committing to a full
// rescan.
//
// A read error is reported rather than swallowed. An unreadable root (external
// drive unplugged, share dropped, permissions gone) used to look exactly like an
// empty library, which differed from the remembered stamp and therefore
// triggered a full rescan every single poll, forever. Returning the error lets
// the caller hold the existing index instead.
func dirStamp(dir string) (time.Time, int, error) {
	var latest time.Time
	n := 0
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			return nil
		}
		ext := strings.ToLower(filepath.Ext(d.Name()))
		if !supportedExtensions[ext] {
			return nil
		}
		n++
		info, infoErr := d.Info()
		if infoErr != nil {
			return infoErr
		}
		if info.ModTime().After(latest) {
			latest = info.ModTime()
		}
		return nil
	})
	return latest, n, err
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
		Title:  fixEncoding(strings.TrimSpace(m.Title())),
		Artist: fixEncoding(strings.TrimSpace(m.Artist())),
		Album:  fixEncoding(strings.TrimSpace(m.Album())),
		Genre:  fixEncoding(strings.TrimSpace(m.Genre())),
		Year:   tagYear(m.Year()),
		Lyrics: fixEncoding(strings.TrimSpace(m.Lyrics())),
	}
}

// cp1252High maps bytes 0x80-0x9F, the only range where Windows-1252 differs
// from ISO-8859-1. Undefined slots are kept as their code point so the result
// is always valid UTF-8.
var cp1252High = [32]rune{
	0x20AC, 0x0081, 0x201A, 0x0192, 0x201E, 0x2026, 0x2020, 0x2021,
	0x02C6, 0x2030, 0x0160, 0x2039, 0x0152, 0x008D, 0x017D, 0x008F,
	0x0090, 0x2018, 0x2019, 0x201C, 0x201D, 0x2022, 0x2013, 0x2014,
	0x02DC, 0x2122, 0x0161, 0x203A, 0x0153, 0x009D, 0x017E, 0x0178,
}

// fixEncoding returns text that is guaranteed to be valid UTF-8. Tags are
// supposed to say which encoding they use, but plenty of real files lie: an
// "ISO-8859-1" or Windows-1252 string gets handed over as raw bytes. Encoding
// those bytes as UTF-8 replaces each one with U+FFFD, so the accented letter is
// permanently lost. Decoding the bytes as Windows-1252 recovers them instead.
func fixEncoding(s string) string {
	if s == "" || utf8.ValidString(s) {
		return s
	}
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c >= 0x80 && c < 0xA0 {
			b.WriteRune(cp1252High[c-0x80])
		} else {
			b.WriteRune(rune(c))
		}
	}
	return b.String()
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
	// No folder has been chosen yet, so there is nothing to walk. The honest
	// result is an empty library that counts as finished: reporting it as "not
	// scanned" would leave every client waiting behind the "building your
	// library" spinner for a scan that can never start.
	if l.dir == "" {
		l.mu.Lock()
		if len(l.tracks) > 0 {
			l.scanGen++
		}
		l.tracks, l.metadata = nil, make(map[string]TrackMeta)
		l.fileCount, l.stamp, l.scanned = 0, time.Time{}, true
		l.lastScan = time.Now()
		l.mu.Unlock()
		return nil
	}
	var tracks []Track
	metadata := make(map[string]TrackMeta)
	l.setProgress(0, l.dir)
	defer l.clearProgress()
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
		// File names can also arrive as raw bytes from a mounted share; keep the
		// displayed fallbacks valid UTF-8 as well.
		title, artist, album = fixEncoding(title), fixEncoding(artist), fixEncoding(album)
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
		// Reading the tag is the slow part, so the count is published as it goes
		// rather than at the end: a folder swap on a big library takes minutes,
		// and a number that only appears at the end would show nothing for all
		// of it.
		l.setProgress(len(tracks), l.dir)
		return nil
	})
	if err != nil {
		return err
	}
	sort.Slice(tracks, func(i, j int) bool {
		return strings.ToLower(tracks[i].ID) < strings.ToLower(tracks[j].ID)
	})
	stamp, n, stampErr := dirStamp(l.dir)
	if stampErr != nil {
		// The tree could not be summarised, so the counts would be a lie and
		// every poll would look like a change. Keep whatever index we have.
		return stampErr
	}
	l.mu.Lock()
	// The revision is what clients poll to decide whether to re-download the
	// library, so it has to move whenever the contents move, and stay put when
	// they did not. Bumping it on every scan would make every connected phone
	// pull the whole library again every few seconds; never bumping it means a
	// changed library is never noticed.
	if libraryDigest(l.tracks) != libraryDigest(tracks) {
		l.scanGen++
	}
	l.tracks, l.metadata = tracks, metadata
	l.fileCount, l.stamp, l.scanned = n, stamp, true
	l.lastScan = time.Now()
	l.mu.Unlock()
	l.saveIndex()
	return nil
}

// libraryDigest is a cheap fingerprint of the visible library. Comparing
// digests is what lets a rescan be a no-op for connected clients.
func libraryDigest(tracks []Track) string {
	h := sha256.New()
	for i := range tracks {
		h.Write([]byte(tracks[i].ID))
		h.Write([]byte{0})
		h.Write([]byte(tracks[i].Title))
		h.Write([]byte{0})
		h.Write([]byte(tracks[i].Artist))
		h.Write([]byte{0})
		h.Write([]byte(tracks[i].Album))
		h.Write([]byte{0})
		if tracks[i].Year != 0 {
			h.Write([]byte(strconv.Itoa(tracks[i].Year)))
		}
		h.Write([]byte{0})
	}
	return hex.EncodeToString(h.Sum(nil))
}

// refreshIfNeeded rescans only when the cheap directory summary says something
// actually moved. A failure to read the directory is returned to the caller and
// deliberately leaves the existing index in place: an unavailable drive must
// look like "no news", never like an empty library.
func (l *Library) refreshIfNeeded() error {
	if l.dir == "" {
		// dirStamp cannot summarise a folder that does not exist, and failing
		// here would make the watcher log and back off for ever on a server
		// that simply has not been pointed at one yet.
		if l.isScanned() {
			return nil
		}
		return l.scan()
	}
	stamp, n, err := dirStamp(l.dir)
	if err != nil {
		return err
	}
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

// getPage returns one slice of the library plus the total size. Paging is only
// worth doing if the server stops copying the whole library to serve each page,
// so this copies just the requested window.
func (l *Library) getPage(offset, limit int) ([]Track, int) {
	l.mu.RLock()
	defer l.mu.RUnlock()
	total := len(l.tracks)
	if offset < 0 {
		offset = 0
	}
	if offset > total {
		offset = total
	}
	end := offset + limit
	if limit <= 0 || end > total {
		end = total
	}
	out := make([]Track, end-offset)
	copy(out, l.tracks[offset:end])
	return out, total
}

func (l *Library) getTracks() []Track {
	l.mu.RLock()
	defer l.mu.RUnlock()
	out := make([]Track, len(l.tracks))
	copy(out, l.tracks)
	return out
}

// count is how many songs the published index holds. During a rescan of an
// existing library this stays at the old count, because the new index is only
// swapped in when it is complete.
func (l *Library) count() int {
	l.mu.RLock()
	defer l.mu.RUnlock()
	return len(l.tracks)
}

// revision changes every time the index is replaced. Clients use it to tell a
// library they already hold from one that is still arriving.
func (l *Library) revision() int64 {
	l.mu.RLock()
	defer l.mu.RUnlock()
	return int64(l.scanGen)
}

func (l *Library) isScanned() bool {
	l.mu.RLock()
	defer l.mu.RUnlock()
	return l.scanned
}

// isScanning reports whether a scan is running right now, without disturbing
// one that is.
func (l *Library) isScanning() bool {
	if l.scanning.TryLock() {
		l.scanning.Unlock()
		return false
	}
	return true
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
	if root == "" {
		// filepath.Abs("") is the working directory, so an unset folder would
		// quietly resolve every request against wherever the server started.
		return "", fmt.Errorf("no music folder configured")
	}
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

	// Stable random id for this install, generated once at first start. The
	// Android app uses it to recognize a specific server; it is not a secret
	// but lets an owner confirm they reached the right box.
	ServerId string `json:"serverId"`

	// HostToken identifies the machine running the server, and is what makes
	// host-only actions work when the owner reaches the server through its own
	// public *.audiocove.space address. Those requests arrive from the internet
	// with nginx's forwarding headers attached, so an address-based check calls
	// the owner a guest and refuses: listen parties cannot be started and host
	// controls are hidden. No IP means "the owner" when the owner may connect
	// from anywhere, so the owner proves it by holding this instead. Generated
	// once, never displayed, and attached automatically by this server's page.
	HostToken string `json:"hostToken"`

	// Seconds between library polls. 0 means the default. The poll walks the
	// whole tree, so on a big library this is a real trade between noticing new
	// music quickly and leaving the drive alone.
	WatchSeconds int `json:"watchSeconds"`

	// Opt-in: bring internet access back up automatically when the server
	// restarts, if it was online at shutdown. Off by default, because a
	// server that silently re-exposes itself on every boot is a worse default
	// than one an owner has to press "Go online" for.
	ResumeSharing bool `json:"resumeSharing"`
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

func configDir() string {
	return filepath.Dir(configPath())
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
//
// The previous file is kept as .bak. This file holds the share password and the
// relay token, and it is the one piece of state the whole install depends on; a
// half-written or truncated write would otherwise be silent and unrecoverable.
func saveConfig() {
	cfgMu.RLock()
	c := cfg
	cfgMu.RUnlock()
	data, err := json.MarshalIndent(c, "", "  ")
	if err != nil {
		return
	}
	path := configPath()
	if old, readErr := os.ReadFile(path); readErr == nil && len(old) > 0 {
		_ = os.WriteFile(path+".bak", old, 0644)
	}
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return
	}
	if err := os.Rename(tmp, path); err != nil {
		_ = os.Remove(tmp)
	}
}

// isHost reports whether this request is from the owner, wherever they are
// connecting from.
//
// isLocal alone is not enough, and not just because of tunnels. The owner may
// legitimately reach their own server at the public *.audiocove.space address,
// and those requests carry nginx's X-Forwarded-For, so isLocal says no and every
// host-only action is refused - listen parties would not start, and the share
// button would be hidden, for the person who owns the server.
//
// So the owner is identified by a token this server hands to its own page. The
// page keeps it in localStorage and sends it back as a header. A guest who only
// ever received the page over the internet never saw the token, because it is
// only injected for a genuine local request.
//
// Three ways to be the host, in the order they are tried:
//
//  1. isLocal - the server's own machine, or the household LAN. Unchanged
//     behaviour, and nothing to set up.
//  2. The HostToken header - attached automatically by a browser that loaded the
//     page locally and kept the token. Covers the owner's own machine.
//  3. A host session - claimed by redeeming a one-time pairing code. This is the
//     only route that also works for the party event stream, because a browser
//     cannot add a custom header to an EventSource request but does send
//     cookies.
//
// isLocal is still accepted on its own, so an untouched local browser with no
// stored token keeps working exactly as before.
func isHost(r *http.Request) bool {
	if isLocal(r) {
		return true
	}
	if c, err := r.Cookie(sessionCookie); err == nil && isHostSession(c.Value) {
		return true
	}
	got := r.Header.Get("X-Audiocove-Host")
	if got == "" {
		return false
	}
	want := cfgSnapshot().HostToken
	if want == "" {
		return false
	}
	// Constant time: this is a bearer secret, and a timing difference would let
	// someone narrow it down a byte at a time.
	if len(got) != len(want) {
		return false
	}
	var diff byte
	for i := 0; i < len(got); i++ {
		diff |= got[i] ^ want[i]
	}
	return diff == 0
}

// hostTokenForPage returns the token to embed in the page, or "" if this
// request should not be handed one. Only a real local browser gets it.
func hostTokenForPage(r *http.Request) string {
	if !isLocal(r) {
		return ""
	}
	return cfgSnapshot().HostToken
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

// connKind describes how a page reached the server so the client can label the
// connection honestly: "local" (this machine), "lan" (home network), or
// "internet" (through a share tunnel or a public address).
func connKind(r *http.Request) string {
	if r.Header.Get("X-Forwarded-For") != "" || r.Header.Get("X-Forwarded-Proto") != "" || r.Header.Get("X-Real-IP") != "" {
		return "internet"
	}
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	ip := net.ParseIP(strings.TrimSpace(host))
	if ip == nil {
		return "internet"
	}
	if ip.IsLoopback() {
		return "local"
	}
	if privateIP(ip) {
		return "lan"
	}
	return "internet"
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
	procGetModuleHandleW     = kernel32.NewProc("GetModuleHandleW")
	procLoadImageW           = user32.NewProc("LoadImageW")
	procDestroyIcon          = user32.NewProc("DestroyIcon")
	procSendMessageW         = user32.NewProc("SendMessageW")

	iconSmallH, iconBigH uintptr
	restoreTicks         int32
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

	imageIcon    = 1
	lrDefaultColor = 0x0
	wmSetIcon    = 0x0080
	iconSmall    = 0
	iconBig      = 1
)

func applyDialogIcon(hwnd uintptr) {
	if hInst, _, _ := procGetModuleHandleW.Call(0); hInst != 0 {
		iconSmallH, _, _ = procLoadImageW.Call(hInst, 1, imageIcon, 16, 16, lrDefaultColor)
		iconBigH, _, _ = procLoadImageW.Call(hInst, 1, imageIcon, 32, 32, lrDefaultColor)
		if iconSmallH != 0 {
			procSendMessageW.Call(hwnd, wmSetIcon, iconSmall, iconSmallH)
		}
		if iconBigH != 0 {
			procSendMessageW.Call(hwnd, wmSetIcon, iconBig, iconBigH)
		}
	}
}

func browseCallbackProc(hwnd, msg, wParam, lParam uintptr) uintptr {
	switch msg {
	case bffMInitialized:
		applyDialogIcon(hwnd)
		// The app has no visible main window, so Windows tends to open the
		// dialog minimized and in the background. Re-assert restore and
		// foreground on a repeat timer until it actually takes, then center
		// it on the work area and pin it above other windows.
		procShowWindow.Call(hwnd, swRestore)
		procSetForegroundWindow.Call(hwnd)
		procSetTimer.Call(hwnd, tmrRestore, 150, 0)
		procSetTimer.Call(hwnd, tmrCenter, 400, 0)
		procSetTimer.Call(hwnd, tmrNormal, 2000, 0)
	case wmTimer:
		switch wParam {
		case tmrRestore:
			procShowWindow.Call(hwnd, swRestore)
			procSetForegroundWindow.Call(hwnd)
			procSetActiveWindow.Call(hwnd)
			restoreTicks++
			if restoreTicks >= 12 {
				procKillTimer.Call(hwnd, tmrRestore)
				restoreTicks = 0
			}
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
	defer func() {
		if iconBigH != 0 {
			procDestroyIcon.Call(iconBigH)
			iconBigH = 0
		}
		if iconSmallH != 0 {
			procDestroyIcon.Call(iconSmallH)
			iconSmallH = 0
		}
	}()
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
	// want records that the host asked to be online. The supervisor restarts
	// frpc only while this is set, so pressing "Stop sharing" really stops.
	want bool
	// startArgs are the parameters of the last successful Start, replayed by
	// the supervisor when frpc dies on us.
	startArgs    []string
	restarts     int
	superviseGen int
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
	if t.aliveLocked() {
		t.mu.Unlock()
		return fmt.Errorf("tunnel is already running")
	}
	t.want = true
	t.startArgs = []string{server, token, sub, strconv.Itoa(port)}
	t.startSupervisorLocked()
	t.mu.Unlock()
	if err := t.startLocked(server, token, sub, port); err != nil {
		return err
	}
	return nil
}

// startLocked launches frpc. The caller holds t.mu.
func (t *tunnelService) startLocked(server, token, sub string, port int) error {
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

// Supervisor policy. frpc exiting is not a reason for internet access to stay
// down until a human notices, which is the whole point of an unattended box. The
// retry delay grows so a relay that is genuinely down is not hammered, and it
// resets as soon as we come back online.
const (
	tunnelRestartMin = 5 * time.Second
	tunnelRestartMax = 5 * time.Minute
)

// startSupervisorLocked launches the one restart loop that belongs to this
// tunnel. It is started once per process, not once per frpc launch, and is
// harmless when called again. The caller holds t.mu.
func (t *tunnelService) startSupervisorLocked() {
	t.superviseGen++
	gen := t.superviseGen
	go func() {
		delay := tunnelRestartMin
		for {
			time.Sleep(delay)
			t.mu.Lock()
			if t.superviseGen != gen || !t.want {
				t.mu.Unlock()
				return
			}
			if t.aliveLocked() {
				t.mu.Unlock()
				delay = tunnelRestartMin
				continue
			}
			// A name the relay says belongs to somebody else is final. Retrying
			// it would either steal their address when they go offline or loop
			// forever, so the host has to pick a new one.
			if t.takenName {
				t.mu.Unlock()
				return
			}
			args := t.startArgs
			t.mu.Unlock()
			if len(args) < 4 {
				return
			}
			port, convErr := strconv.Atoi(args[3])
			if convErr != nil {
				return
			}
			t.mu.Lock()
			t.restarts++
			n := t.restarts
			t.mu.Unlock()
			log.Printf("frpc is not running; restart %d in %s (%s)", n, delay, args[2])
			t.mu.Lock()
			err := t.startLocked(args[0], args[1], args[2], port)
			t.mu.Unlock()
			if err != nil {
				log.Printf("frpc restart failed: %v", err)
			}
			delay = minDuration(delay*2, tunnelRestartMax)
		}
	}()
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
			// Coming up cleanly clears the backoff: if this connection was the
			// fix, the next outage should be retried quickly again.
			t.restarts = 0
			writeOnlineMarker(true, t.sub)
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

// Stop kills frpc. The watch goroutine reaps it and clears state. The host's
// intent is cleared too, so the supervisor treats this as a deliberate stop and
// does not helpfully bring the tunnel back.
func (t *tunnelService) Stop() {
	t.mu.Lock()
	t.want = false
	cmd := t.cmd
	t.online = false
	sub := t.sub
	t.mu.Unlock()
	writeOnlineMarker(false, sub)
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
		// "wanted" means the host asked to be online, so an operator can tell
		// a deliberate stop from a relay that dropped and is being retried.
		"wanted":   t.want,
		"restarts": t.restarts,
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

	// Sessions that have proved they belong to the owner. A password only says
	// "you may listen"; this says "you may also drive a listen party". It has
	// to be separate, because the owner shares the password with guests.
	//
	// The value is the pairing code generation the session claimed with, so
	// generating a new code (which bumps the generation) can cancel every
	// session that redeemed the older one.
	hostSessions = map[string]int{} // sha256(token) -> pairing code generation

	// The one pairing code in force. It stays the same until the owner asks
	// for a new one, so it can be typed into several devices without being
	// re-read each time; a code is not consumed on use.
	pairCodeVal  string // plaintext, for the server's own screen
	pairCodeHash string // sha256 of the lower-cased code, for matching input
	pairCodeGen  int    // bumped whenever a new code is generated
)

// pairCodeAlphabet is the character set for one-time pairing codes. Letters and
// digits are mixed and the look-alikes (I, L, O, 0, 1) are left out, because a
// code is read off one screen and typed into another by hand.
const pairCodeAlphabet = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"

// pairCodeLen keeps codes short enough to retype comfortably.
const pairCodeLen = 6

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

// setHostSession marks a session as belonging to the owner, under the pairing
// code generation that is in force, so a later code generation cancels it.
func setHostSession(tok string) {
	if tok == "" {
		return
	}
	sessionMu.Lock()
	hostSessions[hashToken(tok)] = pairCodeGen
	sessionMu.Unlock()
}

func isHostSession(tok string) bool {
	if tok == "" {
		return false
	}
	h := hashToken(tok)
	sessionMu.Lock()
	defer sessionMu.Unlock()
	gen, ok := hostSessions[h]
	if !ok {
		return false
	}
	// A claim made with an older pairing code is dead: a new code has been
	// generated since, and the holder has to enter it before driving again.
	if gen != pairCodeGen {
		delete(hostSessions, h)
		return false
	}
	// Do not keep the claim alive for a session that has already expired.
	exp, ok := sessions[h]
	if !ok || time.Now().After(exp) {
		delete(hostSessions, h)
		return false
	}
	return true
}

// randomPairCode mints a fresh code string without touching any state. The
// characters are letters and digits with the look-alikes left out, because the
// code is read off one screen and typed into another by hand.
func randomPairCode() string {
	// Reject bytes that would land outside a whole number of alphabet steps, so
	// every character is equally likely instead of the low ones being favoured.
	limit := byte(256 - (256 % len(pairCodeAlphabet)))
	buf := make([]byte, pairCodeLen)
	out := make([]byte, 0, pairCodeLen)
	for len(out) < pairCodeLen {
		if _, err := rand.Read(buf); err != nil {
			return ""
		}
		for _, b := range buf {
			if b < limit {
				out = append(out, pairCodeAlphabet[int(b)%len(pairCodeAlphabet)])
				if len(out) == pairCodeLen {
					break
				}
			}
		}
	}
	return string(out)
}

// currentPairCode returns the code in force, minting one the first time it is
// asked for. Reopening the dialog does not change a code already on screen.
func currentPairCode() (string, int) {
	sessionMu.Lock()
	defer sessionMu.Unlock()
	if pairCodeVal == "" {
		c := randomPairCode()
		if c == "" {
			return "", pairCodeGen
		}
		pairCodeVal = c
		pairCodeHash = hashToken(strings.ToLower(c))
		pairCodeGen++
	}
	return pairCodeVal, pairCodeGen
}

// rotatePairCode replaces the code and cancels every session that redeemed the
// previous one: only the newest code may promote a device to being the host.
func rotatePairCode() (string, int) {
	c := randomPairCode()
	if c == "" {
		return "", pairCodeGen
	}
	sessionMu.Lock()
	defer sessionMu.Unlock()
	pairCodeVal = c
	pairCodeHash = hashToken(strings.ToLower(c))
	pairCodeGen++
	for h, gen := range hostSessions {
		if gen != pairCodeGen {
			delete(hostSessions, h)
		}
	}
	return pairCodeVal, pairCodeGen
}

// consumePairCode reports whether the code typed into the page is the one in
// force. A code is not single-use: it stays valid until the owner generates a
// new one, so it can be entered on several devices from the same screen.
func consumePairCode(code string) bool {
	if code == "" {
		return false
	}
	h := hashToken(strings.ToLower(strings.TrimSpace(code)))
	sessionMu.Lock()
	defer sessionMu.Unlock()
	if pairCodeHash == "" {
		return false
	}
	// Constant time: the code is a bearer secret, and a timing difference would
	// let someone narrow it down a character at a time.
	return subtle.ConstantTimeCompare([]byte(h), []byte(pairCodeHash)) == 1
}

func dropSession(tok string) {
	if tok == "" {
		return
	}
	sessionMu.Lock()
	delete(sessions, hashToken(tok))
	delete(hostSessions, hashToken(tok))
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
//
// /sw.js is included for the same reason: the browser fetches it from a
// separate registration scope, and a manifest whose icons 404 can never be
// installed, so PWA setup has to work on the locked login screen too.
func isBrandAsset(p string) bool {
	switch p {
	case "/favicon.ico", "/favicon.svg", "/manifest.json", "/sw.js":
		return true
	}
	return strings.HasPrefix(p, "/apple-touch-icon") ||
		strings.HasPrefix(p, "/icon-")
}

func authMiddleware(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		snap := cfgSnapshot()
		if snap.SharePassword == "" || !requiresPassword(r) {
			next.ServeHTTP(w, r)
			return
		}
		switch r.URL.Path {
		case "/api/auth/login", "/api/auth/logout", "/api/auth/state", "/api/hello":
			next.ServeHTTP(w, r)
			return
		}
		if isBrandAsset(r.URL.Path) {
			next.ServeHTTP(w, r)
			return
		}
		// The help page is static documentation with no library data, so it is
		// readable even before someone signs in to a shared server.
		if r.URL.Path == "/help" {
			next.ServeHTTP(w, r)
			return
		}
		// The health probe answers before the gate so an external monitor can
		// use it, and reports nothing about the library beyond liveness.
		if r.URL.Path == "/api/health" {
			next.ServeHTTP(w, r)
			return
		}
		// The OS media player fetches a track's artwork URI itself, without
		// the session cookie, and falls back to a 108px notification icon
		// when it is refused here - which is what made cover art pixelated
		// over the internet. Artwork only names the track; the audio stream
		// and every listing endpoint stay gated.
		if r.URL.Path == "/api/cover" {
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
			// Same rule as the normal page: only a local browser is handed the
			// host token, so the login screen cannot leak it to a guest.
			if err := appTemplate.Execute(w, map[string]any{"HostToken": hostTokenForPage(r)}); err != nil {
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

// lastScanTime is when the index was last rebuilt, which is what the manual
// refresh screen shows as "last refreshed".
func (l *Library) lastScanTime() time.Time {
	l.mu.RLock()
	defer l.mu.RUnlock()
	return l.lastScan
}

// libStats summarises the published library for the refresh screen. Artists,
// albums and genres are counted uniquely and case-insensitively so "Queen" and
// "queen" do not inflate the totals.
func (l *Library) libStats() (songs, artists, albums, genres int) {
	l.mu.RLock()
	defer l.mu.RUnlock()
	songs = len(l.tracks)
	aSet := make(map[string]bool)
	alSet := make(map[string]bool)
	gSet := make(map[string]bool)
	for i := range l.tracks {
		t := &l.tracks[i]
		if t.Artist != "" {
			aSet[strings.ToLower(t.Artist)] = true
		}
		if t.Album != "" {
			alSet[strings.ToLower(t.Artist)+"\x00"+strings.ToLower(t.Album)] = true
		}
		if t.Genre != "" {
			gSet[strings.ToLower(t.Genre)] = true
		}
	}
	artists, albums, genres = len(aSet), len(alSet), len(gSet)
	return
}

func (l *Library) rescanDir(dir string) error {
	l.scanMu.Lock()
	defer l.scanMu.Unlock()
	l.mu.Lock()
	changedDir := l.dir != dir
	if changedDir {
		// Work out the stale cache path before l.dir moves, otherwise
		// indexPath() describes the folder we are switching to and the old
		// folder's cache survives to be picked up later as the wrong library.
		oldIndex := l.indexPath()
		l.mu.Unlock()
		_ = os.Remove(oldIndex)
		l.mu.Lock()
	}
	l.dir = dir
	l.metadata = make(map[string]TrackMeta)
	l.covers = &coverCache{items: make(map[string]cachedCover)}
	l.tracks = nil
	l.scanned = false
	l.scanGen++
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

// Global\, not Local\: the namespace decides which processes can see the same
// object. A Local\ mutex only collides inside one Windows session, so a server
// started by Task Scheduler as "run whether the user is logged on or not"
// (session 0) would not collide with an interactive copy, and the two would
// fight over the port and the subdomain. Global\ is visible from every session.
const singleInstanceMutexName = `Global\Audiocove_SingleInstance`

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

// ES_CONTINUOUS | ES_SYSTEM_REQUIRED keeps Windows awake for as long as this
// process runs, which is what an unattended server needs.
//
// The call is pinned to one OS thread on purpose. SetThreadExecutionState
// applies to the calling *thread*, not the process, and Go is free to migrate a
// goroutine between threads at any time. Without LockOSThread the request can
// land on a worker thread the runtime later retires, and the machine quietly
// starts sleeping again while the server is still running and healthy.
func keepSystemAwake() {
	runtime.LockOSThread()
	proc := syscall.NewLazyDLL("kernel32.dll").NewProc("SetThreadExecutionState")
	if r, _, err := proc.Call(0x80000001); r == 0 {
		log.Printf("could not keep the system awake: %v", err)
	}
}

// assetPath resolves a file from the assets folder that sits next to the
// running executable, so the app works from any install directory.
func assetPath(name string) string {
	if exe, err := os.Executable(); err == nil {
		return filepath.Join(filepath.Dir(exe), "assets", name)
	}
	return filepath.Join("assets", name)
}

func faviconPath() string {
	return assetPath("favicon.png")
}

func appleTouchIconPath() string {
	return assetPath("apple-touch-icon.png")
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

// serveIconFile backs the PWA manifest icons. They are static images with no
// library data, and they have to answer before the password screen is
// unlocked or the app can never be installed.
func serveIconFile(name string) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		png, err := os.ReadFile(assetPath(name))
		if err != nil {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("Content-Type", "image/png")
		w.Header().Set("Content-Length", strconv.Itoa(len(png)))
		w.Header().Set("Cache-Control", "public, max-age=604800")
		w.Write(png)
	}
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
	// Chrome refuses to offer "Install app" unless the manifest declares a
	// 192x192 and a 512x512 PNG, so the PWA icons are generated into assets/
	// rather than reusing the 160px favicon. maskable variants let Android
	// crop the logo to its own shape without clipping the note.
	const manifest = `{
  "id": "/",
  "name": "Audiocove",
  "short_name": "Audiocove",
  "description": "Your music, everywhere.",
  "lang": "en",
  "dir": "ltr",
  "start_url": "/",
  "scope": "/",
  "display": "standalone",
  "background_color": "#0c0d10",
  "theme_color": "#0c0d10",
  "categories": ["music", "entertainment"],
  "icons": [
    {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
    {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"},
    {"src": "/icon-192-maskable.png", "sizes": "192x192", "type": "image/png", "purpose": "maskable"},
    {"src": "/icon-512-maskable.png", "sizes": "512x512", "type": "image/png", "purpose": "maskable"},
    {"src": "/apple-touch-icon.png", "sizes": "180x180", "type": "image/png"}
  ]
}`
	w.Write([]byte(manifest))
}

// serviceWorkerJS is deliberately narrow: it only keeps the app shell around
// as an offline fallback. Library data (/api), audio streaming and cover art
// are always live, because a cached response here would play the wrong song
// or show a stale library. Navigations stay network-first so a rebuilt server
// is picked up immediately, with the cached shell used only when offline.
const serviceWorkerJS = `const CACHE = "audiocove-shell-v1";

self.addEventListener("install", (e) => {
  self.skipWaiting();
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(["/"])).catch(() => {}));
});

self.addEventListener("activate", (e) => {
  e.waitUntil((async () => {
    const keys = await caches.keys();
    await Promise.all(keys.filter((k) => k !== CACHE).map((k) => caches.delete(k)));
    await self.clients.claim();
  })());
});

self.addEventListener("fetch", (e) => {
  const req = e.request;
  if (req.method !== "GET") return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;
  if (url.pathname.indexOf("/api/") === 0) return;
  if (url.pathname.indexOf("/audio/") === 0) return;
  if (url.pathname.indexOf("/cover") === 0) return;

  if (req.mode === "navigate") {
    e.respondWith(
      fetch(req)
        .then((res) => {
          const copy = res.clone();
          caches.open(CACHE).then((c) => c.put("/", copy)).catch(() => {});
          return res;
        })
        .catch(() => caches.match("/"))
    );
    return;
  }

  e.respondWith(
    caches.match(req).then((hit) => {
      if (hit) return hit;
      return fetch(req).then((res) => {
        if (res.ok && res.type === "basic") {
          const copy = res.clone();
          caches.open(CACHE).then((c) => c.put(req, copy)).catch(() => {});
        }
        return res;
      });
    })
  );
});
`

func serveServiceWorker(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Content-Type", "application/javascript; charset=utf-8")
	w.Header().Set("Cache-Control", "no-cache")
	w.Header().Set("Service-Worker-Allowed", "/")
	w.Write([]byte(serviceWorkerJS))
}

// appVersion identifies the build to remote clients such as the Android
// companion app. Bump it whenever the /api/hello contract below changes.
const appVersion = "1.0"

// helloApp and helloProto are the probe handshake contract. helloApp is the
// fixed marker a client checks: it is always "audiocove" and never needs to
// match the owner's configurable name. helloProto is bumped if the response
// shape ever breaks, so old apps can say "this server is too old".
const (
	helloApp   = "audiocove"
	helloProto = 1
)

// newServerID returns a random 128-bit hex id. Once generated it is persisted
// in the config, so the same server always identifies itself the same way.
func newServerID() string {
	var b [16]byte
	if _, err := rand.Read(b[:]); err != nil {
		return "audiocove-" + strconv.FormatInt(time.Now().UnixNano(), 36)
	}
	return hex.EncodeToString(b[:])
}

// serveHelloProbe is the public "am I talking to Audiocove?" handshake used by
// the Android companion app. It is deliberately small, passes through the
// password gate, and leaks nothing about the library. Clients normalize the
// address, call /api/hello with a short timeout, and treat a JSON body whose
// "app" equals "audiocove" as a valid server.
func serveHelloProbe(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet && r.Method != http.MethodHead {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	snap := cfgSnapshot()
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.Header().Set("Cache-Control", "no-store")
	_ = json.NewEncoder(w).Encode(map[string]any{
		"app":          helloApp,
		"version":      appVersion,
		"protocol":     helloProto,
		"serverId":     snap.ServerId,
		"serverName":   snap.Name,
		"authRequired": snap.SharePassword != "" && requiresPassword(r),
	})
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
	// Requests are songs listeners have asked the DJ to play, each carrying a
	// vote list keyed on device id so the same device cannot vote twice.
	requests []partyRequest
	reqSeq   int
	reqRev   int
	// chat is the party chat feed. chatRev is bumped on every change so a
	// client only re-fetches the whole feed when something actually arrived.
	// chatSeq gives each message a stable id so a reply or a reaction can
	// point at the exact message it belongs to.
	chat    []partyChat
	chatSeq int
	chatRev int
}

type partyRequest struct {
	ID    string   `json:"id"`
	Track string   `json:"track"`
	By    string   `json:"by"`
	Votes []string `json:"votes"`
	At    int64    `json:"at"`
	// UID is the requesting device, kept out of the JSON so a listener cannot
	// be tracked by their request over the wire.
	UID string `json:"-"`
}

type partyChat struct {
	ID        string          `json:"id"`
	Who       string          `json:"who"`
	Text      string          `json:"text"`
	At        int64           `json:"at"`
	ReplyTo   string          `json:"replyTo,omitempty"`
	Reactions []partyReaction `json:"reactions,omitempty"`
}

type partyReaction struct {
	Emoji string   `json:"emoji"`
	UIDs  []string `json:"uids"`
}

var party = &partyState{conns: make(map[*partyConn]bool), requests: []partyRequest{}, chat: []partyChat{}}

var (
	connMu   sync.Mutex
	connLast = map[string]int64{}
)

var (
	libRevMu sync.Mutex
	libRev   int64
)

// Watcher timing. The poll walks the whole library tree and stats every audio
// file, so on a large library that is real I/O and it repeats forever. Polling
// hard keeps an external drive spinning and wears it down; polling rarely makes
// new music show up late. So the interval is configurable and backs off while
// nothing is changing.
const (
	watchDefaultSecs = 15
	watchMinSecs     = 5
	watchMaxSecs     = 600
	// Idle polls before the interval starts doubling.
	watchIdlePolls = 20
	// Repeat the same error at most this often.
	watchErrEvery = 5 * time.Minute
)

func watchIntervalSecs() int {
	c := cfgSnapshot()
	n := c.WatchSeconds
	if n <= 0 {
		return watchDefaultSecs
	}
	if n < watchMinSecs {
		return watchMinSecs
	}
	if n > watchMaxSecs {
		return watchMaxSecs
	}
	return n
}

func startLibraryWatcher(lib *Library) {
	prevStamp, prevN := lib.state()
	prev := lib.idSet()
	go func() {
		base := time.Duration(watchIntervalSecs()) * time.Second
		wait := base
		idle := 0
		var lastErr error
		var lastErrAt time.Time
		for {
			time.Sleep(wait)
			err := lib.refreshIfNeeded()
			if err != nil {
				// A drive that vanished, a share that dropped or a permission
				// change used to be swallowed here, which left an operator
				// with a silent, stale library. Report it, but not on every
				// poll or a permanently dead drive would fill the log.
				if lastErr == nil || time.Since(lastErrAt) > watchErrEvery {
					log.Printf("library watch: %v", err)
					lastErr, lastErrAt = err, time.Now()
				}
				// Back off hard: retrying a broken disk every few seconds
				// helps nobody.
				wait = minDuration(wait*2, 10*time.Minute)
				continue
			}
			lastErr = nil
			stamp, n := lib.state()
			if !stamp.Equal(prevStamp) || n != prevN {
				added, removed := diffTracks(prev, lib)
				newsRecord(added, removed)
				prev = lib.idSet()
				prevStamp, prevN = stamp, n
				idle = 0
				wait = base
				continue
			}
			idle++
			if idle >= watchIdlePolls && wait < watchMaxSecs {
				wait = minDuration(wait*2, time.Duration(watchMaxSecs)*time.Second)
				idle = 0
			}
		}
	}()
}

func minDuration(a, b time.Duration) time.Duration {
	if a < b {
		return a
	}
	return b
}

// refreshAsync asks for a rescan without waiting for it. It is single-flight:
// however many callers arrive while a scan is running, only one scan happens,
// and a caller that arrives during one simply returns. HTTP handlers use this so
// a slow scan can never turn into a slow page load.
func (l *Library) refreshAsync() {
	if l.scanning.TryLock() {
		go func() {
			defer l.scanning.Unlock()
			if err := l.refreshIfNeeded(); err != nil {
				log.Printf("library refresh: %v", err)
			}
		}()
	}
}

// refreshNow forces a full rebuild even when the directory summary is unchanged,
// so the manual "Refresh library" action always reports fresh work. It holds the
// same locks as an automatic rescan, so a forced scan and a watcher scan can
// never run over each other, and isScanning stays true for the whole rebuild so
// the refresh screen can follow its progress.
func (l *Library) refreshNow() error {
	l.scanning.Lock()
	defer l.scanning.Unlock()
	l.scanMu.Lock()
	defer l.scanMu.Unlock()
	return l.scan()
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
	ev := map[string]any{"active": party.active, "track": party.trackID, "pos": est, "playing": party.playing, "dur": party.dur, "listeners": listeners, "requests": party.requests, "reqRev": party.reqRev, "chatRev": party.chatRev}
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
	if party.active && party.owner == nil && isHost(r) {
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
	return map[string]any{"active": party.active, "track": party.trackID, "pos": est, "playing": party.playing, "dur": party.dur, "listeners": listeners, "requests": party.requests, "reqRev": party.reqRev, "chatRev": party.chatRev}
}

// cleanPartyName trims a display name and bounds it. It never returns empty so
// a message always has a label to sit under.
func cleanPartyName(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return "Guest"
	}
	if len(s) > 24 {
		s = s[:24]
	}
	return s
}

// cleanPartyText trims a chat message and caps its length. The client renders
// it as text, never as HTML, so this is about size rather than escaping.
func cleanPartyText(s string) string {
	s = strings.TrimSpace(s)
	if len(s) > 500 {
		s = s[:500]
	}
	return s
}

// cleanPartyEmoji trims a reaction and bounds it to a couple of emoji. It is
// rendered as text by the client, so this is about size rather than escaping.
func cleanPartyEmoji(s string) string {
	s = strings.TrimSpace(s)
	r := []rune(s)
	if len(r) > 8 {
		r = r[:8]
	}
	if len(r) == 0 {
		return ""
	}
	return string(r)
}

// toggleVote adds or removes a device from a request's vote list.
func toggleVote(votes []string, uid string) []string {
	for i, v := range votes {
		if v == uid {
			return append(votes[:i], votes[i+1:]...)
		}
	}
	return append(votes, uid)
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

// gzipJSON writes v as gzipped JSON when the client asked for it. The library
// payload is the one response big enough to matter (megabytes on a large
// library) and JSON compresses roughly eight to one, so this is the difference
// between a phone that stutters and one that does not. Only used on JSON
// endpoints: compressing audio, images or the event stream would be useless at
// best and would break streaming at worst.
// acceptsGzip reports whether the client advertised gzip. It has to parse the
// header rather than substring it: "gzip;q=0" contains the word gzip but means
// the opposite, and answering with a compressed body the client will not
// decompress breaks the response.
func acceptsGzip(r *http.Request) bool {
	for _, part := range strings.Split(r.Header.Get("Accept-Encoding"), ",") {
		name := strings.TrimSpace(part)
		q := 1.0
		if i := strings.IndexByte(name, ';'); i >= 0 {
			for _, param := range strings.Split(name[i+1:], ";") {
				param = strings.TrimSpace(param)
				if strings.HasPrefix(param, "q=") {
					if f, err := strconv.ParseFloat(strings.TrimSpace(param[2:]), 64); err == nil {
						q = f
					}
				}
			}
			name = strings.TrimSpace(name[:i])
		}
		if strings.EqualFold(name, "gzip") && q > 0 {
			return true
		}
	}
	return false
}

func gzipJSON(w http.ResponseWriter, r *http.Request, v any) error {
	body, err := json.Marshal(v)
	if err != nil {
		return err
	}
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.Header().Set("Cache-Control", "no-store")
	w.Header().Set("Vary", "Accept-Encoding")
	if !acceptsGzip(r) {
		w.Header().Set("Content-Length", strconv.Itoa(len(body)))
		_, err = w.Write(body)
		return err
	}
	// The header has to be set before the first byte is flushed. Without it the
	// body arrives as compressed bytes under an application/json type and every
	// client reports a parse error instead of silently working.
	w.Header().Set("Content-Encoding", "gzip")
	gz := gzip.NewWriter(w)
	if _, err := gz.Write(body); err != nil {
		_ = gz.Close()
		return err
	}
	return gz.Close()
}

// songPageMax caps a single page. Large enough that a normal library needs one
// round trip, small enough that one response can never be the thing that
// freezes a browser tab.
const songPageMax = 2000

type songPage struct {
	Total   int     `json:"total"`
	Offset  int     `json:"offset"`
	Limit   int     `json:"limit"`
	Tracks  []Track `json:"tracks"`
	Partial bool    `json:"partial"`
}

// onlineMarkerPath records whether the tunnel was live when this server last
// ran. Sharing is never resumed by default, but an unattended machine that has
// opted in needs it: after a reboot there is nobody standing there to press
// "Go online", and without this the library would silently stay private.
func onlineMarkerPath() string {
	return filepath.Join(configDir(), "audiocove-online.json")
}

type onlineMarker struct {
	Online bool   `json:"online"`
	Sub    string `json:"sub"`
}

func writeOnlineMarker(online bool, sub string) {
	data, err := json.Marshal(onlineMarker{Online: online, Sub: sub})
	if err != nil {
		return
	}
	_ = os.WriteFile(onlineMarkerPath(), data, 0644)
}

func readOnlineMarker() (onlineMarker, bool) {
	data, err := os.ReadFile(onlineMarkerPath())
	if err != nil {
		return onlineMarker{}, false
	}
	var m onlineMarker
	if err := json.Unmarshal(data, &m); err != nil {
		return onlineMarker{}, false
	}
	return m, true
}

// Shared playlists live on the server, not in each browser's localStorage, so
// every device on the network sees the same lists. A change on one device is
// pushed to the others over an SSE stream, the same way the party chat stays in
// sync.
//
// Each playlist has a sharing mode:
//
//   - host    the host's to edit, but it shows up for every device
//   - collab  any device may add a song, and a device may remove only the songs
//     it added itself; the host may remove anything
//   - private the host's to edit and hidden from every other device

const (
	plModeHost    = "host"
	plModeCollab  = "collab"
	plModePrivate = "private"

	plMaxTracks = 500
	plAddPerMin = 40
)

// playEntry is one song in a playlist. UID is the adding device's id and is kept
// out of the JSON (json:"-"). Responses carry Mine instead, so one listener can
// never read another device's id off the wire and use it to delete their songs.
type playEntry struct {
	TrackID string `json:"trackId"`
	By      string `json:"by,omitempty"`
	UID     string `json:"-"`
	At      int64  `json:"at,omitempty"`
	Mine    bool   `json:"mine,omitempty"`
}

type playList struct {
	ID      string `json:"id"`
	Name    string `json:"name"`
	Mode    string `json:"mode"`
	Owner   string `json:"owner,omitempty"` // display name, shown next to the badge
	Created int64  `json:"created"`
	Rev     int    `json:"rev"`
	// OwnerUID names the creating device, kept off the wire like a track's UID.
	// Mine tells the requester (and only them) that they own this playlist.
	OwnerUID string      `json:"-"`
	Mine     bool        `json:"mine,omitempty"`
	Tracks   []playEntry `json:"tracks"`
}

// The on-disk shapes keep the adding device's UID, unlike the API shapes above.
// Ownership must survive a restart so a device can still remove its own pick,
// but UID must never reach the API responses.
type playEntryDisk struct {
	TrackID string `json:"trackId"`
	By      string `json:"by,omitempty"`
	UID     string `json:"uid,omitempty"`
	At      int64  `json:"at,omitempty"`
}

type playListDisk struct {
	ID       string          `json:"id"`
	Name     string          `json:"name"`
	Mode     string          `json:"mode"`
	Owner    string          `json:"owner,omitempty"`
	OwnerUID string          `json:"ownerUid,omitempty"`
	Created  int64           `json:"created"`
	Rev      int             `json:"rev"`
	Tracks   []playEntryDisk `json:"tracks"`
}

type playlistsStore struct {
	mu        sync.Mutex
	lists     []playList
	seq       int
	rev       int
	path      string
	loaded    bool
	adds      map[string][]int64
	watchers  map[chan []byte]bool
	lastEvent []byte
}

var plists = &playlistsStore{adds: map[string][]int64{}, watchers: map[chan []byte]bool{}}

func validPlaylistMode(m string) bool {
	return m == plModeHost || m == plModeCollab || m == plModePrivate
}

func cleanPlaylistName(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return "Untitled"
	}
	if r := []rune(s); len(r) > 60 {
		s = string(r[:60])
	}
	return s
}

func plIDNum(id string) int {
	if !strings.HasPrefix(id, "pl") {
		return 0
	}
	n, _ := strconv.Atoi(strings.TrimPrefix(id, "pl"))
	return n
}

// A device owns the playlists it created, so it can edit them and add to them
// the same way the host can. The host always outranks everyone.
func plIsOwner(pl playList, uid string) bool {
	return uid != "" && pl.OwnerUID == uid
}

func plVisibleTo(pl playList, host bool, uid string) bool {
	return host || plIsOwner(pl, uid) || pl.Mode != plModePrivate
}

func plCanAdd(pl playList, host bool, uid string) bool {
	return host || plIsOwner(pl, uid) || pl.Mode == plModeCollab
}

func plCanEdit(pl playList, host bool, uid string) bool {
	return host || plIsOwner(pl, uid)
}

func plCanRemove(pl playList, e playEntry, host bool, uid string) bool {
	if host || plIsOwner(pl, uid) {
		return true
	}
	return pl.Mode == plModeCollab && uid != "" && e.UID == uid
}

// ensureLocked loads the store from disk the first time it is used. Tests set
// loaded=true with an empty path, which keeps them off the filesystem.
func (s *playlistsStore) ensureLocked() {
	if s.loaded {
		return
	}
	s.loaded = true
	if s.path == "" {
		s.path = filepath.Join(configDir(), "audiocove-playlists.json")
	}
	data, err := os.ReadFile(s.path)
	if err != nil {
		return
	}
	var saved struct {
		Playlists []playListDisk `json:"playlists"`
		Rev       int            `json:"rev"`
	}
	if err := json.Unmarshal(data, &saved); err != nil {
		return
	}
	s.lists = make([]playList, 0, len(saved.Playlists))
	for _, d := range saved.Playlists {
		// Playlists predating ownership were made by the host.
		owner := d.Owner
		if owner == "" {
			owner = "Host"
		}
		pl := playList{ID: d.ID, Name: d.Name, Mode: d.Mode, Owner: owner, OwnerUID: d.OwnerUID, Created: d.Created, Rev: d.Rev}
		for _, e := range d.Tracks {
			pl.Tracks = append(pl.Tracks, playEntry{TrackID: e.TrackID, By: e.By, UID: e.UID, At: e.At})
		}
		s.lists = append(s.lists, pl)
	}
	if saved.Rev > s.rev {
		s.rev = saved.Rev
	}
	for _, pl := range s.lists {
		if n := plIDNum(pl.ID); n > s.seq {
			s.seq = n
		}
	}
}

// saveLocked writes the store out atomically, the temp-then-rename dance the
// config file uses, so a crash mid-write cannot leave a half-written list.
func (s *playlistsStore) saveLocked() {
	if s.path == "" {
		return
	}
	disk := make([]playListDisk, 0, len(s.lists))
	for _, pl := range s.lists {
		dl := playListDisk{ID: pl.ID, Name: pl.Name, Mode: pl.Mode, Owner: pl.Owner, OwnerUID: pl.OwnerUID, Created: pl.Created, Rev: pl.Rev}
		for _, e := range pl.Tracks {
			dl.Tracks = append(dl.Tracks, playEntryDisk{TrackID: e.TrackID, By: e.By, UID: e.UID, At: e.At})
		}
		disk = append(disk, dl)
	}
	data, err := json.MarshalIndent(struct {
		Playlists []playListDisk `json:"playlists"`
		Rev       int            `json:"rev"`
	}{disk, s.rev}, "", "  ")
	if err != nil {
		return
	}
	tmp := s.path + ".tmp"
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return
	}
	if err := os.Rename(tmp, s.path); err != nil {
		_ = os.Remove(tmp)
	}
}

func (s *playlistsStore) bumpLocked() {
	s.rev++
	s.lastEvent = []byte(fmt.Sprintf("data: {\"rev\":%d}\n\n", s.rev))
	for ch := range s.watchers {
		select {
		case ch <- s.lastEvent:
		default:
		}
	}
}

// bumpAddLocked tells every connected device that a song joined a playlist, so
// they can show a little popup. nid is a one-off id handed back to the device
// that made the change, which lets it ignore the echo of its own action. Only
// the display name travels, never the adding device's id.
func (s *playlistsStore) bumpAddLocked(plName, plID, track, by, nid string) {
	s.rev++
	s.lastEvent = []byte(fmt.Sprintf("data: {\"rev\":%d}\n\n", s.rev))
	payload, err := json.Marshal(map[string]any{
		"rev": s.rev, "type": "add", "nid": nid,
		"playlist": plName, "pid": plID, "track": track, "by": by,
	})
	if err != nil {
		for ch := range s.watchers {
			select {
			case ch <- s.lastEvent:
			default:
			}
		}
		return
	}
	msg := append([]byte("data: "), payload...)
	msg = append(msg, '\n', '\n')
	for ch := range s.watchers {
		select {
		case ch <- msg:
		default:
		}
	}
}

func (s *playlistsStore) findLocked(id string) int {
	for i := range s.lists {
		if s.lists[i].ID == id {
			return i
		}
	}
	return -1
}

// rateLimitedLocked caps how fast one device can pour songs into playlists.
func (s *playlistsStore) rateLimitedLocked(uid string, now time.Time) bool {
	if uid == "" {
		return false
	}
	cut := now.Add(-time.Minute).Unix()
	kept := s.adds[uid][:0]
	for _, t := range s.adds[uid] {
		if t > cut {
			kept = append(kept, t)
		}
	}
	if len(kept) >= plAddPerMin {
		s.adds[uid] = kept
		return true
	}
	s.adds[uid] = append(kept, now.Unix())
	return false
}

func plWriteJSON(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.Header().Set("Cache-Control", "no-store")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(v)
}

func plWriteErr(w http.ResponseWriter, status int, msg string) {
	plWriteJSON(w, status, map[string]any{"error": msg})
}

// listenStore tracks what every opted-in device is playing right now so the
// rest of the house can see it and drop a like. The device id never travels:
// rows go out under a short public pid derived from it, and a like is routed
// to exactly one device's own connection, never broadcast to everyone else.
type listenStore struct {
	mu        sync.Mutex
	rows      map[string]*listener
	all       map[chan []byte]bool
	byUID     map[string]map[chan []byte]bool
	off       map[string]bool
	songLikes map[string]map[string]bool // song id -> devices that liked it
	path      string
	loaded    bool
}

type listener struct {
	UID     string            `json:"-"`
	Pid     string            `json:"-"`
	Name    string            `json:"name"`
	Track   string            `json:"track"`
	Playing bool              `json:"playing"`
	At      int64             `json:"-"`
	Pos     int               `json:"-"` // seconds into the current track
	Since   int64             `json:"-"` // when this listen session started (unix)
	Last    string            `json:"-"` // the track they played before this one
	Reacts  map[string]string `json:"-"` // reacting device uid -> emoji chosen (counts only leave the server)
}

// listenReacts are the quick, anonymous reactions a card can carry.
var listenReacts = []string{
	"\U0001F525", // fire
	"\U0001F602", // joy
	"\U0001F62D", // sob
	"\U0001F44D", // thumbs up
	"\U0001F389", // party
	"\U0001F60D", // heart eyes
	"\U0001F92F", // mind blown
	"\U0001F64C", // raised hands
}

var listenReactSet = func() map[string]bool {
	m := map[string]bool{}
	for _, e := range listenReacts {
		m[e] = true
	}
	return m
}()

var listen = &listenStore{rows: map[string]*listener{}, all: map[chan []byte]bool{}, byUID: map[string]map[chan []byte]bool{}, off: map[string]bool{}, songLikes: map[string]map[string]bool{}}

// listenStaleAfter is a last-resort backstop: a row that stops reporting for
// this long is dropped even if the stream-based removal below never fires.
// The client heartbeats every 30s, so 45s of silence means the tab is gone.
const listenStaleAfter = 45 * time.Second

// listenStreamGoneGrace is how long a device's card survives losing its live
// stream: long enough for an ordinary EventSource reconnect, short enough that
// a killed tab does not linger. A graceful close still removes the card at once
// through the leave beacon; this is the safety net for a crash or a kill. It is
// a var so a test can shorten it.
var listenStreamGoneGrace = 4 * time.Second

// listenPid is the public face of a device id: a short hash that identifies a
// row to every client without ever revealing the id it came from.
func listenPid(uid string) string {
	h := sha256.Sum256([]byte(uid))
	return hex.EncodeToString(h[:])[:8]
}

func (s *listenStore) ensureLocked() {
	if s.loaded {
		return
	}
	s.loaded = true
	if s.path == "" {
		s.path = filepath.Join(configDir(), "audiocove-broadcast.json")
	}
	data, err := os.ReadFile(s.path)
	if err != nil {
		return
	}
	var saved struct {
		Off       []string            `json:"off"`
		SongLikes map[string][]string `json:"songLikes"`
	}
	if err := json.Unmarshal(data, &saved); err != nil {
		return
	}
	for _, u := range saved.Off {
		s.off[u] = true
	}
	for track, uids := range saved.SongLikes {
		if track == "" || len(uids) == 0 {
			continue
		}
		set := make(map[string]bool, len(uids))
		for _, u := range uids {
			set[u] = true
		}
		s.songLikes[track] = set
	}
}

func (s *listenStore) saveLocked() {
	if s.path == "" {
		return
	}
	off := make([]string, 0, len(s.off))
	for u := range s.off {
		off = append(off, u)
	}
	sort.Strings(off)
	likes := make(map[string][]string, len(s.songLikes))
	for track, set := range s.songLikes {
		if track == "" || len(set) == 0 {
			continue
		}
		uids := make([]string, 0, len(set))
		for u := range set {
			uids = append(uids, u)
		}
		sort.Strings(uids)
		likes[track] = uids
	}
	data, err := json.MarshalIndent(struct {
		Off       []string            `json:"off"`
		SongLikes map[string][]string `json:"songLikes"`
	}{off, likes}, "", "  ")
	if err != nil {
		return
	}
	tmp := s.path + ".tmp"
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return
	}
	if err := os.Rename(tmp, s.path); err != nil {
		_ = os.Remove(tmp)
	}
}

func listenMsg(v any) []byte {
	b, err := json.Marshal(v)
	if err != nil {
		return nil
	}
	msg := append([]byte("data: "), b...)
	return append(msg, '\n', '\n')
}

func (s *listenStore) broadcastLocked(v any) {
	msg := listenMsg(v)
	if msg == nil {
		return
	}
	for ch := range s.all {
		select {
		case ch <- msg:
		default:
		}
	}
}

func (s *listenStore) sendToLocked(uid string, v any) {
	msg := listenMsg(v)
	if msg == nil {
		return
	}
	for ch := range s.byUID[uid] {
		select {
		case ch <- msg:
		default:
		}
	}
}

// pruneLocked drops rows that have been quiet longer than stale and tells
// everyone they left, so a sleeping tab does not hang around in the feed. Likes
// survive here on purpose - they are kept in the saved store so a count does
// not reset when the last listener of a song walks away.
func (s *listenStore) pruneLocked(now time.Time) {
	cut := now.Add(-listenStaleAfter).Unix()
	for uid, l := range s.rows {
		if l.At < cut {
			delete(s.rows, uid)
			s.dropReactorLocked(uid)
			s.broadcastLocked(map[string]any{"type": "gone", "pid": l.Pid})
		}
	}
}

// dropReactorLocked forgets a device's reactions on every other card, so a
// card that leaves does not leave its 🔥 behind on someone else's row.
func (s *listenStore) dropReactorLocked(uid string) {
	for _, l := range s.rows {
		if l.Reacts == nil {
			continue
		}
		if _, ok := l.Reacts[uid]; ok {
			delete(l.Reacts, uid)
			s.broadcastLocked(map[string]any{"type": "react", "pid": l.Pid, "reacts": listenReactCounts(l)})
		}
	}
}

func listenReactCounts(l *listener) map[string]int {
	out := map[string]int{}
	for _, e := range l.Reacts {
		out[e]++
	}
	return out
}

func listenSinceSecs(l *listener) int {
	if !l.Playing || l.Since == 0 {
		return 0
	}
	d := int(time.Now().Unix() - l.Since)
	if d < 0 {
		d = 0
	}
	return d
}

func listenEventLocked(l *listener) map[string]any {
	return map[string]any{
		"type": "now", "pid": l.Pid, "name": l.Name, "track": l.Track,
		"playing": l.Playing, "likes": len(listen.songLikes[l.Track]),
		"pos": l.Pos, "since": listenSinceSecs(l), "last": l.Last, "reacts": listenReactCounts(l),
	}
}

// setLocked records (or refreshes) what a device is playing. It broadcasts only
// when something visible changed - the song, the play state, or the playback
// position - so a bare heartbeat stays silent while position updates keep the
// sync indicators live. A blank track or an opted-out device is ignored.
func (s *listenStore) setLocked(uid, name, track string, playing bool, pos int, now time.Time) (string, bool) {
	s.ensureLocked()
	s.pruneLocked(now)
	if s.off[uid] || track == "" {
		return listenPid(uid), false
	}
	if pos < 0 {
		pos = 0
	}
	cur, ok := s.rows[uid]
	if !ok {
		cur = &listener{UID: uid, Pid: listenPid(uid), Name: name, Track: track, Playing: playing, At: now.Unix(), Pos: pos, Reacts: map[string]string{}}
		if playing {
			cur.Since = now.Unix()
		}
		s.rows[uid] = cur
		s.broadcastLocked(listenEventLocked(cur))
		return cur.Pid, true
	}
	cur.Name = name
	cur.At = now.Unix()
	changed := cur.Track != track || cur.Playing != playing
	if cur.Track != track {
		if cur.Playing && cur.Track != "" {
			cur.Last = cur.Track
		}
		if playing {
			cur.Since = now.Unix()
		}
		cur.Track = track
		cur.Playing = playing
	} else if playing && !cur.Playing {
		cur.Since = now.Unix()
		cur.Playing = playing
	} else {
		cur.Playing = playing
	}
	if cur.Pos != pos {
		cur.Pos = pos
		changed = true
	}
	if changed {
		s.broadcastLocked(listenEventLocked(cur))
	}
	return cur.Pid, true
}

func (s *listenStore) removeLocked(uid string) {
	l, ok := s.rows[uid]
	if !ok {
		return
	}
	delete(s.rows, uid)
	s.dropReactorLocked(uid)
	s.broadcastLocked(map[string]any{"type": "gone", "pid": l.Pid})
}

// scheduleListenLeave drops a device's card shortly after its last live stream
// closes, unless a stream reconnects in the meantime. This makes closing the
// browser remove the card even when the leave beacon never arrives (a crash or
// a hard kill), while still tolerating an ordinary network blip.
func scheduleListenLeave(uid string) {
	go func() {
		time.Sleep(listenStreamGoneGrace)
		listen.mu.Lock()
		if len(listen.byUID[uid]) == 0 {
			listen.removeLocked(uid)
		}
		listen.mu.Unlock()
	}()
}

// setBroadcastLocked flips the opt-in and, when broadcasting stops, pulls the
// device out of the feed so nobody lingers looking at a card that will not move.
func (s *listenStore) setBroadcastLocked(uid string, on bool, now time.Time) {
	s.ensureLocked()
	s.pruneLocked(now)
	if on {
		delete(s.off, uid)
	} else {
		s.off[uid] = true
		s.removeLocked(uid)
	}
	s.saveLocked()
}

func listenSnapshotLocked() []map[string]any {
	out := make([]map[string]any, 0, len(listen.rows))
	for _, l := range listen.rows {
		out = append(out, map[string]any{
			"pid": l.Pid, "name": l.Name, "track": l.Track, "playing": l.Playing,
			"likes": len(listen.songLikes[l.Track]), "pos": l.Pos,
			"since": listenSinceSecs(l), "last": l.Last, "reacts": listenReactCounts(l),
		})
	}
	sort.Slice(out, func(i, j int) bool { return out[i]["name"].(string) < out[j]["name"].(string) })
	return out
}

// serveListen records what a device is playing. The device id is supplied by
// the caller, like every other personalisation in the app, and is only ever
// used to key the store; it never reaches another client.
func serveListen(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		UID     string `json:"uid"`
		Track   string `json:"track"`
		Playing bool   `json:"playing"`
		Pos     int    `json:"pos"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	uid := strings.TrimSpace(req.UID)
	track := strings.TrimSpace(req.Track)
	if uid == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing device id")
		return
	}
	pnames.mu.Lock()
	pnames.ensureLocked()
	name := pnames.names[uid]
	pnames.mu.Unlock()
	if name == "" {
		name = "Guest"
	}
	listen.mu.Lock()
	pid, tracked := listen.setLocked(uid, name, track, req.Playing, req.Pos, time.Now())
	listen.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "pid": pid, "broadcasting": tracked})
}

// serveListenSetting remembers whether a device wants to broadcast at all. A
// host's own setting is just another device's setting, so the server treats
// every id the same way.
func serveListenSetting(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		UID       string `json:"uid"`
		Broadcast bool   `json:"broadcast"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	uid := strings.TrimSpace(req.UID)
	if uid == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing device id")
		return
	}
	listen.mu.Lock()
	listen.setBroadcastLocked(uid, req.Broadcast, time.Now())
	listen.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "broadcast": req.Broadcast})
}

// serveListenLike toggles a like on the song a listening row is playing. A
// device can like a given song once; liking it again removes the like. The
// like button appears on every card - including your own - so a device may
// like the song it is playing itself, but only someone else's like fires the
// personal toast; everyone just sees the anonymous count for that song change.
func serveListenLike(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		To  string `json:"to"`
		UID string `json:"uid"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	to := strings.TrimSpace(req.To)
	uid := strings.TrimSpace(req.UID)
	if to == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing target")
		return
	}
	if uid == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing device id")
		return
	}
	pnames.mu.Lock()
	pnames.ensureLocked()
	by := pnames.names[uid]
	pnames.mu.Unlock()
	if by == "" {
		by = "Guest"
	}
	listen.mu.Lock()
	listen.ensureLocked()
	listen.pruneLocked(time.Now())
	var target *listener
	for _, l := range listen.rows {
		if l.Pid == to {
			target = l
			break
		}
	}
	if target == nil {
		listen.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "That person is not listening right now")
		return
	}
	track := target.Track
	if track == "" {
		listen.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "That person is not playing anything right now")
		return
	}
	likers := listen.songLikes[track]
	if likers == nil {
		likers = map[string]bool{}
		listen.songLikes[track] = likers
	}
	liked := false
	if likers[uid] {
		delete(likers, uid)
	} else {
		likers[uid] = true
		liked = true
	}
	count := len(likers)
	listen.broadcastLocked(map[string]any{"type": "likes", "track": track, "count": count})
	if liked && target.UID != uid {
		listen.sendToLocked(target.UID, map[string]any{"type": "like", "by": by, "track": track, "count": count})
	}
	listen.saveLocked()
	listen.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "liked": liked, "track": track, "count": count})
}

// serveListenReact toggles one quick, anonymous reaction (🔥😂😭) from a device
// onto someone's card. Only the tally travels - never which device chose what -
// and a device may hold at most one reaction per card.
func serveListenReact(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		To    string `json:"to"`
		UID   string `json:"uid"`
		Emoji string `json:"emoji"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	to := strings.TrimSpace(req.To)
	uid := strings.TrimSpace(req.UID)
	emoji := strings.TrimSpace(req.Emoji)
	if to == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing target")
		return
	}
	if uid == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing device id")
		return
	}
	if !listenReactSet[emoji] {
		plWriteErr(w, http.StatusBadRequest, "Unknown reaction")
		return
	}
	listen.mu.Lock()
	listen.ensureLocked()
	listen.pruneLocked(time.Now())
	var target *listener
	for _, l := range listen.rows {
		if l.Pid == to {
			target = l
			break
		}
	}
	if target == nil {
		listen.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "That person is not listening right now")
		return
	}
	if target.Reacts == nil {
		target.Reacts = map[string]string{}
	}
	mine := ""
	if target.Reacts[uid] == emoji {
		delete(target.Reacts, uid)
	} else {
		target.Reacts[uid] = emoji
		mine = emoji
	}
	counts := listenReactCounts(target)
	listen.broadcastLocked(map[string]any{"type": "react", "pid": target.Pid, "reacts": counts})
	listen.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "pid": target.Pid, "reacts": counts, "mine": mine})
}

// serveListenLeave removes a device's row from the feed. The client fires this
// with navigator.sendBeacon when the tab is closing, so a card does not sit
// around saying "Paused" after the person has actually left.
func serveListenLeave(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		UID string `json:"uid"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	uid := strings.TrimSpace(req.UID)
	if uid == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing device id")
		return
	}
	listen.mu.Lock()
	listen.ensureLocked()
	listen.removeLocked(uid)
	listen.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

// serveListenStream is the live window into the feed. Every connection gets the
// current snapshot and every change after it; a connection that carries the
// device's own id also receives that device's private like toasts.
func serveListenStream(w http.ResponseWriter, r *http.Request) {
	fl, ok := w.(http.Flusher)
	if !ok {
		http.Error(w, "streaming unsupported", http.StatusInternalServerError)
		return
	}
	uid := strings.TrimSpace(r.URL.Query().Get("uid"))
	ch := make(chan []byte, 32)
	listen.mu.Lock()
	listen.ensureLocked()
	listen.pruneLocked(time.Now())
	listen.all[ch] = true
	if uid != "" {
		if listen.byUID[uid] == nil {
			listen.byUID[uid] = map[chan []byte]bool{}
		}
		listen.byUID[uid][ch] = true
	}
	snap := listenSnapshotLocked()
	var mine []string
	if uid != "" {
		for track, set := range listen.songLikes {
			if set[uid] {
				mine = append(mine, track)
			}
		}
		sort.Strings(mine)
		if msg := listenMsg(map[string]any{"type": "myLikes", "likes": mine}); msg != nil {
			select {
			case ch <- msg:
			default:
			}
		}
	}
	listen.mu.Unlock()
	defer func() {
		listen.mu.Lock()
		delete(listen.all, ch)
		gone := false
		if uid != "" {
			if m := listen.byUID[uid]; m != nil {
				delete(m, ch)
				if len(m) == 0 {
					delete(listen.byUID, uid)
					gone = true
				}
			}
		}
		listen.mu.Unlock()
		if gone {
			scheduleListenLeave(uid)
		}
	}()
	w.Header().Set("Content-Type", "text/event-stream")
	w.Header().Set("Cache-Control", "no-cache, no-transform")
	w.Header().Set("Connection", "keep-alive")
	w.Header().Set("X-Accel-Buffering", "no")
	_, _ = fmt.Fprint(w, "retry: 2000\n\n")
	if msg := listenMsg(map[string]any{"type": "snapshot", "list": snap}); msg != nil {
		_, _ = fmt.Fprint(w, string(msg))
	}
	fl.Flush()
	heartbeat := time.NewTicker(15 * time.Second)
	defer heartbeat.Stop()
	for {
		select {
		case <-r.Context().Done():
			return
		case msg := <-ch:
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

// namesStore hands every device a friendly name the first time it shows up and
// remembers it, keyed by the device id, so the same person keeps the same name
// forever unless they change it. It lives beside the other config in configDir.
type namesStore struct {
	mu     sync.Mutex
	names  map[string]string
	path   string
	loaded bool
}

var pnames = &namesStore{names: map[string]string{}}

func (s *namesStore) ensureLocked() {
	if s.loaded {
		return
	}
	s.loaded = true
	if s.path == "" {
		s.path = filepath.Join(configDir(), "audiocove-names.json")
	}
	data, err := os.ReadFile(s.path)
	if err != nil {
		return
	}
	var saved struct {
		Names map[string]string `json:"names"`
	}
	if err := json.Unmarshal(data, &saved); err != nil {
		return
	}
	if saved.Names != nil {
		s.names = saved.Names
	}
}

func (s *namesStore) saveLocked() {
	if s.path == "" {
		return
	}
	data, err := json.MarshalIndent(struct {
		Names map[string]string `json:"names"`
	}{s.names}, "", "  ")
	if err != nil {
		return
	}
	tmp := s.path + ".tmp"
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return
	}
	if err := os.Rename(tmp, s.path); err != nil {
		_ = os.Remove(tmp)
	}
}

func (s *namesStore) assignLocked(uid string) string {
	if n := s.names[uid]; n != "" {
		return n
	}
	used := make(map[string]bool, len(s.names))
	for _, n := range s.names {
		used[n] = true
	}
	name := funName()
	for tries := 0; tries < 60 && used[name]; tries++ {
		name = funName() + strconv.Itoa(mrand.Intn(90)+10)
	}
	s.names[uid] = name
	return name
}

var nameAdjectives = []string{
	"Funky", "Groovy", "Dancing", "Sneaky", "Jazzy", "Turbo", "Cosmic", "Disco",
	"Wobbly", "Bouncy", "Sizzling", "Mellow", "Zippy", "Dreamy", "Rowdy", "Spicy",
	"Fuzzy", "Sunny", "Electric", "Neon", "Velvet", "Crimson", "Golden", "Lucky",
	"Silly", "Nifty", "Peppy", "Snug", "Rusty", "Chilly", "Breezy", "Marble",
	"Pixie", "Mocha", "Maple", "Amber", "Indigo", "Coral", "Shadow", "Midnight",
	"Honky", "Salty", "Wonky", "Giddy", "Frosty", "Tangy", "Dizzy", "Cozy",
}

var nameAnimals = []string{
	"Otter", "Panda", "Narwhal", "Walrus", "Fox", "Badger", "Heron", "Llama",
	"Yak", "Puffin", "Beaver", "Ferret", "Magpie", "Gecko", "Koala", "Platypus",
	"Raccoon", "Sparrow", "Tapir", "Wombat", "Meerkat", "Pelican", "Mole", "Newt",
	"Quokka", "Squid", "Toucan", "Vulture", "Bison", "Caribou", "Dingo", "Echidna",
	"Flamingo", "Gibbon", "Hedgehog", "Ibis", "Jackal", "Kestrel", "Lemur", "Marmot",
	"Ocelot", "Pangolin", "Raven", "Stoat", "Turtle", "Urchin", "Vicuna", "Weasel",
}

func funName() string {
	return nameAdjectives[mrand.Intn(len(nameAdjectives))] + nameAnimals[mrand.Intn(len(nameAnimals))]
}

// serveName assigns or returns the caller's name. GET with ?uid asks for the
// name (creating one on first sight); POST {uid,name} renames the device.
func serveName(w http.ResponseWriter, r *http.Request) {
	if r.Method == http.MethodPost {
		var req struct {
			UID  string `json:"uid"`
			Name string `json:"name"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		uid := strings.TrimSpace(req.UID)
		name := strings.TrimSpace(req.Name)
		if uid == "" || name == "" {
			plWriteErr(w, http.StatusBadRequest, "Missing name or device id")
			return
		}
		name = cleanPartyName(name)
		pnames.mu.Lock()
		pnames.ensureLocked()
		pnames.names[uid] = name
		pnames.saveLocked()
		pnames.mu.Unlock()
		plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "name": name})
		return
	}
	uid := strings.TrimSpace(r.URL.Query().Get("uid"))
	if uid == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing device id")
		return
	}
	pnames.mu.Lock()
	pnames.ensureLocked()
	// fresh=1 throws away the name this device was given so a new funny one is
	// rolled. It backs "continue as guest" after signing out, where the person
	// gets a clean identity instead of the name tied to their old session.
	if r.URL.Query().Get("fresh") != "" {
		delete(pnames.names, uid)
	}
	name := pnames.assignLocked(uid)
	pnames.saveLocked()
	pnames.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"name": name})
}

func servePlaylistsRoot(w http.ResponseWriter, r *http.Request) {
	if r.Method == http.MethodGet {
		servePlaylistsList(w, r)
		return
	}
	if r.Method == http.MethodPost {
		servePlaylistsCreate(w, r)
		return
	}
	http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
}

func servePlaylistsList(w http.ResponseWriter, r *http.Request) {
	uid := strings.TrimSpace(r.URL.Query().Get("uid"))
	host := isHost(r)
	plists.mu.Lock()
	plists.ensureLocked()
	out := make([]playList, 0, len(plists.lists))
	for _, pl := range plists.lists {
		if !plVisibleTo(pl, host, uid) {
			continue
		}
		view := pl
		view.Mine = plIsOwner(pl, uid)
		view.Tracks = make([]playEntry, len(pl.Tracks))
		for i, e := range pl.Tracks {
			e.Mine = uid != "" && e.UID == uid
			view.Tracks[i] = e
		}
		out = append(out, view)
	}
	rev := plists.rev
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"playlists": out, "rev": rev, "host": host})
}

func servePlaylistsCreate(w http.ResponseWriter, r *http.Request) {
	// Any device may create a playlist; the creator becomes its owner and can
	// edit it and add to it, while the host can still edit everything.
	var req struct {
		Name   string   `json:"name"`
		Mode   string   `json:"mode"`
		Owner  string   `json:"owner"`
		UID    string   `json:"uid"`
		Tracks []string `json:"tracks"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	mode := strings.TrimSpace(req.Mode)
	if !validPlaylistMode(mode) {
		mode = plModeHost
	}
	name := cleanPlaylistName(req.Name)
	owner := strings.TrimSpace(req.Owner)
	if owner == "" {
		owner = "Host"
	} else {
		owner = cleanPartyName(owner)
	}
	uid := strings.TrimSpace(req.UID)
	by := owner
	plists.mu.Lock()
	plists.ensureLocked()
	plists.seq++
	pl := playList{ID: "pl" + strconv.Itoa(plists.seq), Name: name, Mode: mode, Owner: owner, OwnerUID: uid, Created: time.Now().Unix(), Tracks: []playEntry{}}
	seen := map[string]bool{}
	for _, tid := range req.Tracks {
		tid = strings.TrimSpace(tid)
		if tid == "" || seen[tid] || len(pl.Tracks) >= plMaxTracks {
			continue
		}
		seen[tid] = true
		pl.Tracks = append(pl.Tracks, playEntry{TrackID: tid, By: by, UID: uid, At: time.Now().Unix()})
	}
	plists.lists = append(plists.lists, pl)
	plists.bumpLocked()
	plists.saveLocked()
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "id": pl.ID})
}

// servePlaylistsImport moves the host's old localStorage playlists onto the
// server (merge, skipping names that already exist) or replaces the whole store
// when a backup is being restored.
func servePlaylistsImport(w http.ResponseWriter, r *http.Request) {
	if !isHost(r) {
		plWriteErr(w, http.StatusForbidden, "Only the host can import playlists")
		return
	}
	var req struct {
		Replace   bool `json:"replace"`
		Playlists []struct {
			Name   string      `json:"name"`
			Mode   string      `json:"mode"`
			Owner  string      `json:"owner"`
			IDs    []string    `json:"ids"`
			Tracks []playEntry `json:"tracks"`
		} `json:"playlists"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	plists.mu.Lock()
	plists.ensureLocked()
	if req.Replace {
		plists.lists = nil
		plists.seq = 0
	}
	existing := map[string]bool{}
	for _, pl := range plists.lists {
		existing[pl.Name] = true
	}
	added := 0
	for _, in := range req.Playlists {
		name := cleanPlaylistName(in.Name)
		if !req.Replace && existing[name] {
			continue
		}
		mode := in.Mode
		if !validPlaylistMode(mode) {
			mode = plModeHost
		}
		owner := strings.TrimSpace(in.Owner)
		if owner == "" {
			owner = "Host"
		}
		plists.seq++
		pl := playList{ID: "pl" + strconv.Itoa(plists.seq), Name: name, Mode: mode, Owner: owner, Created: time.Now().Unix(), Tracks: []playEntry{}}
		seen := map[string]bool{}
		add := func(tid, by string) {
			tid = strings.TrimSpace(tid)
			if tid == "" || seen[tid] || len(pl.Tracks) >= plMaxTracks {
				return
			}
			seen[tid] = true
			if by == "" {
				by = "Host"
			}
			pl.Tracks = append(pl.Tracks, playEntry{TrackID: tid, By: by, At: time.Now().Unix()})
		}
		for _, tid := range in.IDs {
			add(tid, "Host")
		}
		for _, e := range in.Tracks {
			add(e.TrackID, e.By)
		}
		plists.lists = append(plists.lists, pl)
		existing[name] = true
		added++
	}
	if added > 0 || req.Replace {
		plists.bumpLocked()
		plists.saveLocked()
	}
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "added": added})
}

func servePlaylistsUpdate(w http.ResponseWriter, r *http.Request, id string) {
	host := isHost(r)
	uid := strings.TrimSpace(r.URL.Query().Get("uid"))
	var req struct {
		Name *string `json:"name"`
		Mode *string `json:"mode"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	plists.mu.Lock()
	plists.ensureLocked()
	i := plists.findLocked(id)
	if i < 0 {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such playlist")
		return
	}
	if !plCanEdit(plists.lists[i], host, uid) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusForbidden, "Only the owner or the host can edit that playlist")
		return
	}
	if req.Name != nil {
		plists.lists[i].Name = cleanPlaylistName(*req.Name)
	}
	if req.Mode != nil && validPlaylistMode(*req.Mode) {
		plists.lists[i].Mode = *req.Mode
	}
	plists.lists[i].Rev++
	plists.bumpLocked()
	plists.saveLocked()
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func servePlaylistsDelete(w http.ResponseWriter, r *http.Request, id string) {
	host := isHost(r)
	uid := strings.TrimSpace(r.URL.Query().Get("uid"))
	plists.mu.Lock()
	plists.ensureLocked()
	i := plists.findLocked(id)
	if i < 0 {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such playlist")
		return
	}
	if !plCanEdit(plists.lists[i], host, uid) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusForbidden, "Only the owner or the host can delete that playlist")
		return
	}
	plists.lists = append(plists.lists[:i], plists.lists[i+1:]...)
	plists.bumpLocked()
	plists.saveLocked()
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func servePlaylistsTracksAdd(w http.ResponseWriter, r *http.Request, id string) {
	var req struct {
		Track string `json:"track"`
		Name  string `json:"name"`
		UID   string `json:"uid"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	track := strings.TrimSpace(req.Track)
	uid := strings.TrimSpace(req.UID)
	if track == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing track")
		return
	}
	host := isHost(r)
	plists.mu.Lock()
	plists.ensureLocked()
	i := plists.findLocked(id)
	if i < 0 {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such playlist")
		return
	}
	if !plCanAdd(plists.lists[i], host, uid) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusForbidden, "Only the owner or the host can add to that playlist")
		return
	}
	for _, e := range plists.lists[i].Tracks {
		if e.TrackID == track {
			plists.mu.Unlock()
			plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "duplicate": true})
			return
		}
	}
	if len(plists.lists[i].Tracks) >= plMaxTracks {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusBadRequest, "That playlist is full")
		return
	}
	if !host && plists.rateLimitedLocked(uid, time.Now()) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusTooManyRequests, "Slow down a moment")
		return
	}
	nid := strconv.FormatInt(time.Now().UnixNano(), 36)
	by := cleanPartyName(req.Name)
	plists.lists[i].Tracks = append(plists.lists[i].Tracks, playEntry{TrackID: track, By: by, UID: uid, At: time.Now().Unix()})
	plists.lists[i].Rev++
	// A private playlist must not advertise itself, so it only bumps the
	// revision; a visible one also announces the song for the little popup.
	if plists.lists[i].Mode == plModePrivate {
		plists.bumpLocked()
	} else {
		plists.bumpAddLocked(plists.lists[i].Name, plists.lists[i].ID, track, by, nid)
	}
	rev := plists.rev
	plists.saveLocked()
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "rev": rev, "nid": nid})
}

func servePlaylistsTracksRemove(w http.ResponseWriter, r *http.Request, id string) {
	var req struct {
		Track string `json:"track"`
		UID   string `json:"uid"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	track := strings.TrimSpace(req.Track)
	uid := strings.TrimSpace(req.UID)
	host := isHost(r)
	plists.mu.Lock()
	plists.ensureLocked()
	i := plists.findLocked(id)
	if i < 0 {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such playlist")
		return
	}
	idx := -1
	for j, e := range plists.lists[i].Tracks {
		if e.TrackID == track {
			idx = j
			break
		}
	}
	if idx < 0 {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "That song is not in the playlist")
		return
	}
	if !plCanRemove(plists.lists[i], plists.lists[i].Tracks[idx], host, uid) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusForbidden, "You can only remove songs you added")
		return
	}
	plists.lists[i].Tracks = append(plists.lists[i].Tracks[:idx], plists.lists[i].Tracks[idx+1:]...)
	plists.lists[i].Rev++
	plists.bumpLocked()
	plists.saveLocked()
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func servePlaylistsReorder(w http.ResponseWriter, r *http.Request, id string) {
	host := isHost(r)
	uid := strings.TrimSpace(r.URL.Query().Get("uid"))
	var req struct {
		TrackIDs []string `json:"trackIds"`
	}
	_ = json.NewDecoder(r.Body).Decode(&req)
	plists.mu.Lock()
	plists.ensureLocked()
	i := plists.findLocked(id)
	if i < 0 {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such playlist")
		return
	}
	if !plCanEdit(plists.lists[i], host, uid) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusForbidden, "Only the owner or the host can reorder that playlist")
		return
	}
	cur := plists.lists[i].Tracks
	byID := make(map[string]playEntry, len(cur))
	for _, e := range cur {
		byID[e.TrackID] = e
	}
	next := make([]playEntry, 0, len(cur))
	used := map[string]bool{}
	for _, tid := range req.TrackIDs {
		if used[tid] {
			continue
		}
		if e, ok := byID[tid]; ok {
			used[tid] = true
			next = append(next, e)
		}
	}
	if len(next) != len(cur) {
		plists.mu.Unlock()
		plWriteErr(w, http.StatusBadRequest, "The playlist changed, try again")
		return
	}
	plists.lists[i].Tracks = next
	plists.lists[i].Rev++
	plists.bumpLocked()
	plists.saveLocked()
	plists.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func servePlaylistsItem(w http.ResponseWriter, r *http.Request) {
	rest := strings.TrimPrefix(r.URL.Path, "/api/playlists/")
	parts := strings.Split(rest, "/")
	id := ""
	if len(parts) > 0 {
		id = parts[0]
	}
	switch {
	case id == "":
		http.NotFound(w, r)
	case len(parts) == 1:
		if r.Method == http.MethodDelete {
			servePlaylistsDelete(w, r, id)
		} else {
			servePlaylistsUpdate(w, r, id)
		}
	case len(parts) == 2 && parts[1] == "tracks":
		if r.Method == http.MethodDelete {
			servePlaylistsTracksRemove(w, r, id)
		} else {
			servePlaylistsTracksAdd(w, r, id)
		}
	case len(parts) == 2 && parts[1] == "update":
		servePlaylistsUpdate(w, r, id)
	case len(parts) == 2 && parts[1] == "reorder":
		servePlaylistsReorder(w, r, id)
	default:
		http.NotFound(w, r)
	}
}

func servePlaylistsStream(w http.ResponseWriter, r *http.Request) {
	fl, ok := w.(http.Flusher)
	if !ok {
		http.Error(w, "streaming unsupported", http.StatusInternalServerError)
		return
	}
	ch := make(chan []byte, 8)
	plists.mu.Lock()
	plists.ensureLocked()
	plists.watchers[ch] = true
	cur := plists.lastEvent
	if cur == nil {
		cur = []byte(fmt.Sprintf("data: {\"rev\":%d}\n\n", plists.rev))
	}
	plists.mu.Unlock()
	defer func() {
		plists.mu.Lock()
		delete(plists.watchers, ch)
		plists.mu.Unlock()
	}()
	w.Header().Set("Content-Type", "text/event-stream")
	w.Header().Set("Cache-Control", "no-cache, no-transform")
	w.Header().Set("Connection", "keep-alive")
	w.Header().Set("X-Accel-Buffering", "no")
	_, _ = fmt.Fprint(w, "retry: 2000\n\n")
	fl.Flush()
	_, _ = fmt.Fprint(w, string(cur))
	fl.Flush()
	heartbeat := time.NewTicker(15 * time.Second)
	defer heartbeat.Stop()
	for {
		select {
		case <-r.Context().Done():
			return
		case msg := <-ch:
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
	// 500 lines is minutes of frpc chatter on a server that runs for months, and
	// every trim rewrites the file. Enough history to actually diagnose an overnight
	// failure is worth the disk.
	const logLines = 20000

	if w, err := newRollingLog(logPath, logLines); err == nil {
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
	if cfg.ServerId == "" {
		cfg.ServerId = newServerID()
	}
	if cfg.HostToken == "" {
		cfg.HostToken = newServerID()
	}
	// A fresh server has no music folder until the owner picks one in
	// Settings. Inventing a default here meant the first run created a
	// "music" folder nobody had asked for and told every device on the
	// network to go and put files in it, so the folder is left unset instead
	// and the library stays empty until a real one is chosen.
	musicDir := cfg.MusicDir
	if musicDir != "" {
		if err := os.MkdirAll(musicDir, 0755); err != nil {
			log.Fatal(err)
		}
		musicDir, _ = filepath.Abs(musicDir)
		if musicDir != cfg.MusicDir {
			cfg.MusicDir = musicDir
		}
	}
	if cfg != before {
		saveConfig()
	}

	// Sharing is never resumed implicitly here. A server that comes back up
	// stays private unless the owner opted into ResumeSharing, which is honoured
	// once the listener is up. So a crash, a restart or a relaunch still cannot
	// silently re-expose the library by accident.

	if !restarted && anotherInstanceRunning() {
		log.Printf("another instance is already running; showing notice instead of starting a second server")
		notifyAlreadyRunning(findRunningServerURL(cfg.Port), cfg.Name)
		return
	}
	library := newLibrary(musicDir)
	// Startup used to block on a full scan before the listener existed, so on a
	// large library over an external drive the process looked dead (connection
	// refused) for as long as the scan took. Restore the previous index and scan
	// in the background instead: the server answers immediately and the library
	// catches up a moment later.
	restored := library.loadIndex()
	if restored {
		library.refreshAsync()
	} else {
		go func() {
			if err := library.scan(); err != nil {
				log.Printf("initial library scan: %v", err)
			}
		}()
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
		// Never rescan inside the request. A scan reads the tag of every file
		// in the library, so the first visitor to load the page after any change
		// used to wait minutes for it. Serve whatever index we have and let the
		// watcher catch up; /api/scancheck tells the client to reload when the
		// index has actually moved on.
		library.refreshAsync()

		// Without paging parameters this stays a plain array, so an older
		// client (or the Android app's cached copy of the page) keeps working.
		if !r.URL.Query().Has("limit") && !r.URL.Query().Has("offset") {
			rev := library.revision()
			tag := fmt.Sprintf("%q", fmt.Sprintf("songs-%d", rev))
			// "*" means "if this resource exists at all", which is true here, so
			// answering 304 is the correct reply rather than sending the library
			// again.
			if match := r.Header.Get("If-None-Match"); match != "" &&
				(strings.Contains(match, "*") || strings.Contains(match, tag)) {
				w.Header().Set("ETag", tag)
				w.Header().Set("Cache-Control", "no-store")
				w.WriteHeader(http.StatusNotModified)
				return
			}
			w.Header().Set("ETag", tag)
			_ = gzipJSON(w, r, library.getTracks())
			return
		}

		offset, _ := strconv.Atoi(r.URL.Query().Get("offset"))
		if offset < 0 {
			offset = 0
		}
		limit, _ := strconv.Atoi(r.URL.Query().Get("limit"))
		if limit <= 0 {
			limit = songPageMax
		}
		if limit > songPageMax {
			limit = songPageMax
		}
		window, total := library.getPage(offset, limit)
		page := songPage{Total: total, Offset: offset, Limit: limit, Tracks: window}
		page.Partial = offset+len(window) < total
		_ = gzipJSON(w, r, page)
	})

	mux.HandleFunc("/api/health", func(w http.ResponseWriter, r *http.Request) {
		// An uptime monitor cannot log in, so this answers before the password
		// gate. That makes it visible to anyone who can reach the port, so it
		// reports only whether the server is working: no titles, no artists, and
		// no track count, which would let anyone measure the library.
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"ok":       true,
			"ready":    library.isScanned(),
			"scanning": library.isScanning(),
			"version":  appVersion,
		})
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

	mux.HandleFunc("/api/scanprogress", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		// Available to anyone who has the library, not just the host: every
		// client that reloads while the index is being rebuilt lands on a blank
		// page otherwise, so they all need to be able to see that it is working
		// and how far it has got. It reports no more than /api/songs already
		// does to the same caller.
		prog := library.getProgress()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"scanning": library.isScanning(),
			"ready":    library.isScanned(),
			"found":    prog.Found,
			"songs":    library.count(),
			"dir":      library.getDir(),
		})
	})

	mux.HandleFunc("/api/library/stats", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		songs, artists, albums, genres := library.libStats()
		prog := library.getProgress()
		last := library.lastScanTime()
		var lastUnix int64
		if !last.IsZero() {
			lastUnix = last.Unix()
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"lastScan": lastUnix,
			"scanning": library.isScanning(),
			"found":    prog.Found,
			"songs":    songs,
			"artists":  artists,
			"albums":   albums,
			"genres":   genres,
		})
	})

	mux.HandleFunc("/api/library/refresh", func(w http.ResponseWriter, r *http.Request) {
		// Rebuilding the index reads every file's tags, so it is a job for the
		// machine running the server, not for a phone on the sofa.
		if !isHost(r) {
			http.Error(w, "Refreshing is only available on the server machine", http.StatusForbidden)
			return
		}
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		go func() {
			if err := library.refreshNow(); err != nil {
				log.Printf("manual library refresh: %v", err)
			}
		}()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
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

	// GET returns the pairing code for the owner to type on the page when they
	// are using the server through its public address. It mints one on first
	// use and then keeps it: reopening the dialog must not change a code that
	// may already be in someone's hands. Local only, so a guest can never mint
	// a code and promote themselves.
	mux.HandleFunc("/api/host/paircode", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Pairing codes are only available on the server machine", http.StatusForbidden)
			return
		}
		code, _ := currentPairCode()
		if code == "" {
			http.Error(w, "could not create a pairing code", http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"code": code})
	})

	// POST replaces the pairing code. Every session that redeemed the old code
	// stops being the host until it enters the new one. Local only, for the
	// same reason as the code endpoint above.
	mux.HandleFunc("/api/host/paircode/rotate", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if !isLocal(r) {
			http.Error(w, "Pairing codes are only available on the server machine", http.StatusForbidden)
			return
		}
		code, _ := rotatePairCode()
		if code == "" {
			http.Error(w, "could not create a pairing code", http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"code": code})
	})

	// POST redeems a pairing code and marks the caller's session as the owner's.
	// From then on this browser is the host even over the public address, and
	// even for the party event stream, which cannot carry a custom header.
	mux.HandleFunc("/api/host/pair", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			Code string `json:"code"`
		}
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			http.Error(w, "bad request", http.StatusBadRequest)
			return
		}
		if !consumePairCode(req.Code) {
			http.Error(w, "That code is not valid or has expired", http.StatusForbidden)
			return
		}
		// The caller must already hold a session, so that a guest who sniffs the
		// code out of a chat log cannot use it without the password as well.
		c, err := r.Cookie(sessionCookie)
		if err != nil || !validSession(c.Value) {
			http.Error(w, "Log in with the share password first", http.StatusForbidden)
			return
		}
		setHostSession(c.Value)
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/dlstatus", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(map[string]any{"allow": cfg.AllowDownloads, "host": isHost(r)})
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
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		// The "Update lyrics" button forces a fresh LRCLIB lookup, because the
		// embedded tags may hold something that is not lyrics at all. This is
		// the only path that reports offline, so the client can tell "no
		// internet" apart from "LRCLIB has nothing".
		if r.URL.Query().Get("refresh") == "1" {
			text, synced, err := refetchOnlineLyrics(id3)
			if err != nil {
				_ = json.NewEncoder(w).Encode(map[string]any{"offline": true, "found": false})
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{"text": text, "synced": synced, "source": "lrclib", "found": strings.TrimSpace(text) != "", "offline": false})
			return
		}
		if strings.TrimSpace(lyrics) == "" {
			lyrics, synced = fetchOnlineLyrics(id3)
			if strings.TrimSpace(lyrics) != "" {
				source = "lrclib"
			}
		} else if lyricStampRe.MatchString(lyrics) {
			lyrics = stripLyricTimestamps(lyrics)
		}
		_ = json.NewEncoder(w).Encode(map[string]any{"text": lyrics, "synced": synced, "source": source})
	})

	mux.HandleFunc("/api/log", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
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

	// Public: lets any page describe the connection and show the server name,
	// including guests who cannot read /api/config.
	mux.HandleFunc("/api/info", func(w http.ResponseWriter, r *http.Request) {
		snap := cfgSnapshot()
		info := map[string]any{"name": snap.Name, "port": snap.Port, "conn": connKind(r)}
		// Only the owner is told whether a folder has been picked. The path
		// itself stays off this public endpoint; guests just see no key.
		if isHost(r) {
			info["musicDirSet"] = library.getDir() != ""
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(info)
	})

	mux.HandleFunc("/api/config", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		switch r.Method {
		case http.MethodGet:
			snap := cfgSnapshot()
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			_ = json.NewEncoder(w).Encode(map[string]any{"musicDir": library.getDir(), "name": snap.Name, "port": snap.Port, "stopOnClose": snap.StopOnClose, "allowDownloads": snap.AllowDownloads, "resumeSharing": snap.ResumeSharing, "watchSeconds": snap.WatchSeconds, "connections": connCount()})
		case http.MethodPut:
			var req struct {
				MusicDir       string `json:"musicDir"`
				Name           string `json:"name"`
				Port           int    `json:"port"`
				StopOnClose    *bool  `json:"stopOnClose"`
				AllowDownloads *bool  `json:"allowDownloads"`
				ResumeSharing  *bool  `json:"resumeSharing"`
				WatchSeconds   *int   `json:"watchSeconds"`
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
			if req.ResumeSharing != nil {
				cfg.ResumeSharing = *req.ResumeSharing
			}
			if req.WatchSeconds != nil {
				n := *req.WatchSeconds
				if n < 0 {
					n = 0
				}
				if n > watchMaxSecs {
					n = watchMaxSecs
				}
				cfg.WatchSeconds = n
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
	mux.HandleFunc("/sw.js", serveServiceWorker)
	mux.HandleFunc("/icon-192.png", serveIconFile("icon-192.png"))
	mux.HandleFunc("/icon-512.png", serveIconFile("icon-512.png"))
	mux.HandleFunc("/icon-192-maskable.png", serveIconFile("icon-192-maskable.png"))
	mux.HandleFunc("/icon-512-maskable.png", serveIconFile("icon-512-maskable.png"))

	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/" {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		// Only a genuine local request is given the host token. A guest loading
		// the page over the public address gets the page without it, so they
		// cannot drive the host's server even though they hold the session
		// cookie from the share password.
		if err := appTemplate.Execute(w, map[string]any{"HostToken": hostTokenForPage(r)}); err != nil {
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
		if !isHost(r) {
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
		if !isHost(r) {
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
		if !isHost(r) {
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

	// The companion-app handshake. Public like /api/auth/state so a WebView
	// can verify an address before it ever shows a single byte of content.
	mux.HandleFunc("/api/hello", serveHelloProbe)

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
		if !isHost(r) {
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
		if !isHost(r) {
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
		if !isHost(r) {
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
		if !isHost(r) {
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
		if !isHost(r) {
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
		// A fresh party starts with a clean slate: last night's requests and
		// chat should not greet everyone the next time it is switched on.
		party.requests = []partyRequest{}
		party.reqSeq = 0
		party.reqRev++
		party.chat = []partyChat{}
		party.chatSeq = 0
		party.chatRev++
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
		if !isHost(r) {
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
		if !isHost(r) {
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

	mux.HandleFunc("/api/party/request", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			Track string `json:"track"`
			By    string `json:"by"`
			UID   string `json:"uid"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		track := strings.TrimSpace(req.Track)
		if track == "" {
			http.Error(w, "Missing track", http.StatusBadRequest)
			return
		}
		uid := strings.TrimSpace(req.UID)
		party.mu.Lock()
		if !party.active {
			party.mu.Unlock()
			http.Error(w, "No party is active", http.StatusConflict)
			return
		}
		// One request per song per device. Tapping Request twice should not
		// stack duplicates the DJ then has to clear by hand.
		for _, rq := range party.requests {
			if rq.Track == track && uid != "" && rq.UID == uid {
				party.mu.Unlock()
				w.Header().Set("Content-Type", "application/json; charset=utf-8")
				_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "id": rq.ID})
				return
			}
		}
		party.reqSeq++
		id := "r" + fmt.Sprint(party.reqSeq)
		votes := []string{}
		if uid != "" {
			votes = append(votes, uid)
		}
		party.requests = append(party.requests, partyRequest{ID: id, Track: track, By: cleanPartyName(req.By), Votes: votes, At: time.Now().Unix(), UID: uid})
		party.reqRev++
		party.mu.Unlock()
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "id": id})
	})

	mux.HandleFunc("/api/party/vote", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			ID  string `json:"id"`
			UID string `json:"uid"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		id, uid := strings.TrimSpace(req.ID), strings.TrimSpace(req.UID)
		if id == "" || uid == "" {
			http.Error(w, "Missing id", http.StatusBadRequest)
			return
		}
		found := false
		party.mu.Lock()
		if party.active {
			for i := range party.requests {
				if party.requests[i].ID == id {
					party.requests[i].Votes = toggleVote(party.requests[i].Votes, uid)
					found = true
					break
				}
			}
			if found {
				party.reqRev++
			}
		}
		party.mu.Unlock()
		if !found {
			http.Error(w, "No such request", http.StatusNotFound)
			return
		}
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/party/request/remove", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			ID  string `json:"id"`
			UID string `json:"uid"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		id, uid := strings.TrimSpace(req.ID), strings.TrimSpace(req.UID)
		if id == "" {
			http.Error(w, "Missing id", http.StatusBadRequest)
			return
		}
		// The DJ clears any request; a listener may withdraw their own.
		host := isHost(r)
		party.mu.Lock()
		kept := party.requests[:0]
		removed := false
		for _, rq := range party.requests {
			if rq.ID == id && (host || (uid != "" && rq.UID == uid)) {
				removed = true
				continue
			}
			kept = append(kept, rq)
		}
		party.requests = kept
		if removed {
			party.reqRev++
		}
		party.mu.Unlock()
		if !removed {
			http.Error(w, "No such request", http.StatusNotFound)
			return
		}
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/party/chat", func(w http.ResponseWriter, r *http.Request) {
		if r.Method == http.MethodGet {
			party.mu.Lock()
			msgs := append([]partyChat{}, party.chat...)
			rev := party.chatRev
			party.mu.Unlock()
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
			w.Header().Set("Cache-Control", "no-store")
			_ = json.NewEncoder(w).Encode(map[string]any{"messages": msgs, "rev": rev})
			return
		}
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			Text    string `json:"text"`
			Name    string `json:"name"`
			Who     string `json:"who"`
			ReplyTo string `json:"replyTo"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		text := cleanPartyText(req.Text)
		if text == "" {
			http.Error(w, "Empty message", http.StatusBadRequest)
			return
		}
		name := strings.TrimSpace(req.Name)
		if name == "" {
			name = strings.TrimSpace(req.Who)
		}
		if name == "" {
			if isHost(r) {
				name = "Host"
			} else {
				name = "Guest"
			}
		}
		party.mu.Lock()
		if !party.active {
			party.mu.Unlock()
			http.Error(w, "No party is active", http.StatusConflict)
			return
		}
		party.chatSeq++
		replyTo := strings.TrimSpace(req.ReplyTo)
		if len(replyTo) > 32 {
			replyTo = replyTo[:32]
		}
		party.chat = append(party.chat, partyChat{ID: "c" + fmt.Sprint(party.chatSeq), Who: cleanPartyName(name), Text: text, At: time.Now().Unix(), ReplyTo: replyTo})
		if len(party.chat) > 500 {
			party.chat = party.chat[len(party.chat)-500:]
		}
		party.chatRev++
		party.mu.Unlock()
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/party/chat/react", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			ID    string `json:"id"`
			Emoji string `json:"emoji"`
			UID   string `json:"uid"`
		}
		_ = json.NewDecoder(r.Body).Decode(&req)
		id, uid := strings.TrimSpace(req.ID), strings.TrimSpace(req.UID)
		emoji := cleanPartyEmoji(req.Emoji)
		if id == "" || emoji == "" || uid == "" {
			http.Error(w, "Missing fields", http.StatusBadRequest)
			return
		}
		found := false
		party.mu.Lock()
		if party.active {
			for i := range party.chat {
				if party.chat[i].ID != id {
					continue
				}
				found = true
				// One reaction per device per message: adding a new emoji
				// moves an existing one, and tapping the same emoji again
				// takes it off entirely.
				kept := []partyReaction{}
				toggled := false
				for _, pr := range party.chat[i].Reactions {
					uids := []string{}
					removed := false
					for _, v := range pr.UIDs {
						if v != uid {
							uids = append(uids, v)
						} else {
							removed = true
						}
					}
					if pr.Emoji == emoji && removed {
						toggled = true
					}
					pr.UIDs = uids
					if len(uids) > 0 {
						kept = append(kept, pr)
					}
				}
				if !toggled {
					kept = append(kept, partyReaction{Emoji: emoji, UIDs: []string{uid}})
				}
				party.chat[i].Reactions = kept
				party.chatRev++
				break
			}
		}
		party.mu.Unlock()
		if !found {
			http.Error(w, "No such message", http.StatusNotFound)
			return
		}
		partyBroadcast()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	})

	mux.HandleFunc("/api/party/status", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		snap := partySnapshot()
		snap["host"] = isHost(r)
		_ = json.NewEncoder(w).Encode(snap)
	})

	mux.HandleFunc("/api/party/stream", servePartyStream)

	mux.HandleFunc("/api/playlists", servePlaylistsRoot)
	mux.HandleFunc("/api/playlists/import", servePlaylistsImport)
	mux.HandleFunc("/api/playlists/stream", servePlaylistsStream)
	mux.HandleFunc("/api/playlists/", servePlaylistsItem)
	mux.HandleFunc("/api/name", serveName)

	mux.HandleFunc("/api/listen", serveListen)
	mux.HandleFunc("/api/listen/setting", serveListenSetting)
	mux.HandleFunc("/api/listen/like", serveListenLike)
	mux.HandleFunc("/api/listen/react", serveListenReact)
	mux.HandleFunc("/api/listen/leave", serveListenLeave)
	mux.HandleFunc("/api/listen/stream", serveListenStream)

	mux.HandleFunc("/api/account/signup", serveAccountSignup)
	mux.HandleFunc("/api/account/login", serveAccountLogin)
	mux.HandleFunc("/api/account/logout", serveAccountLogout)
	mux.HandleFunc("/api/account/me", serveAccountMe)
mux.HandleFunc("/api/account/name", serveAccountName)
	mux.HandleFunc("/api/account/available", serveAccountAvailable)
	mux.HandleFunc("/api/account/data", serveAccountData)
	mux.HandleFunc("/api/account/favorites", serveAccountFavorites)
	mux.HandleFunc("/api/account/play", serveAccountPlay)

	mux.HandleFunc("/api/admin/accounts", serveAdminAccounts)
	mux.HandleFunc("/api/admin/account/delete", serveAdminAccountDelete)
	mux.HandleFunc("/api/admin/account/password", serveAdminAccountPassword)

	mux.HandleFunc("/api/admin/reauth", serveAdminReauth)
	mux.HandleFunc("/api/admin/whoami", serveAdminWhoami)
	mux.HandleFunc("/admin", serveAdminPage)
	mux.HandleFunc("/help", serveHelpPage)

	var server *http.Server
	restartDone := make(chan struct{}, 1)
	shutdownDone := make(chan struct{}, 1)
	// Bounded stop. The streaming routes (SSE push, party) never go idle, so
	// an unbounded Shutdown would wait forever, keep the process alive and
	// leave the port half-open long after the page reported success.
	stopServer := func() {
		if server == nil {
			return
		}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		defer cancel()
		_ = server.Shutdown(ctx)
		_ = server.Close()
	}
	mux.HandleFunc("/api/shutdown", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		_, _ = io.WriteString(w, "ok")
		pushBroadcast(map[string]any{"type": "shutdown"})
		go func() {
			time.Sleep(200 * time.Millisecond)
			stopServer()
			select {
			case shutdownDone <- struct{}{}:
			default:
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
		if !isHost(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		dir, cancelled := pickFolder()
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"musicDir": dir, "cancelled": cancelled})
	})

	// Backup and restore move the library index between this server and the
	// browser. The index carries the scanned files and any tag edits. Playlists,
	// favorites and play counts live only in the browser's localStorage, so the
	// page merges those into the file itself and writes them back on restore.
	mux.HandleFunc("/api/backup", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		if r.Method != http.MethodGet {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"app":      "audiocove",
			"format":   1,
			"exported": time.Now().UTC().Format(time.RFC3339),
			"library":  library.snapshotIndex(),
		})
	})

	mux.HandleFunc("/api/restore", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		if r.Method != http.MethodPost {
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
			return
		}
		var req struct {
			Library savedIndex `json:"library"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 64<<20)).Decode(&req); err != nil {
			http.Error(w, "bad request", http.StatusBadRequest)
			return
		}
		if !library.applyIndex(req.Library) {
			http.Error(w, "The backup did not contain a usable library", http.StatusBadRequest)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "trackCount": len(req.Library.Tracks)})
	})

	// "Start with Windows" is a per-user registry entry, not part of the config
	// file, so it gets its own tiny endpoint and never restarts the server.
	mux.HandleFunc("/api/autostart", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
			http.Error(w, "Settings are only available on the server machine", http.StatusForbidden)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		switch r.Method {
		case http.MethodGet:
			_ = json.NewEncoder(w).Encode(map[string]any{"enabled": autostartEnabled()})
		case http.MethodPost:
			var req struct {
				Enabled bool `json:"enabled"`
			}
			if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<20)).Decode(&req); err != nil {
				http.Error(w, "bad request", http.StatusBadRequest)
				return
			}
			setAutostart(req.Enabled)
			_ = json.NewEncoder(w).Encode(map[string]any{"enabled": autostartEnabled()})
		default:
			http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		}
	})

	mux.HandleFunc("/api/restart", func(w http.ResponseWriter, r *http.Request) {
		if !isHost(r) {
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
	musicNote := library.getDir()
	if musicNote == "" {
		musicNote = "not chosen yet"
	}
	log.Printf("%s on %s (music: %s)", cfg.Name, appURL, musicNote)
	for _, u := range lanURLs(port) {
		log.Printf("  %s", u)
	}

	// Tray icon. Runs on its own thread; the menu mirrors the Settings actions.
	startTray(trayHooks{
		open:        func() { openBrowser(appURL) },
		autostartOn: autostartEnabled,
		toggleAutostart: func() {
			setAutostart(!autostartEnabled())
		},
		restart: func() {
			time.Sleep(200 * time.Millisecond)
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
		},
		shutdown: func() {
			stopServer()
			select {
			case shutdownDone <- struct{}{}:
			default:
			}
		},
	})
	// Opt-in only. Sharing is deliberately never resumed by default, so a
	// crash or reboot cannot silently re-expose the library. An unattended
	// machine has nobody to press the button, so an owner who turned this on
	// gets their share link back after a restart.
	if cfg.ResumeSharing {
		if m, ok := readOnlineMarker(); ok && m.Online {
			snap := cfgSnapshot()
			if frpcPath() != "" && snap.SharePassword != "" && snap.TunnelSub != "" {
				log.Printf("resuming internet access for %s (resumeSharing on)", snap.TunnelSub)
				if err := tunnel.Start(snap.TunnelServer, snap.TunnelToken, snap.TunnelSub, cfg.Port); err != nil {
					log.Printf("could not resume internet access: %v", err)
				}
			} else {
				log.Printf("resumeSharing is on but sharing cannot start yet (frpc present: %v, password set: %v, name: %q)",
					frpcPath() != "", snap.SharePassword != "", snap.TunnelSub)
			}
		}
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
					stopServer()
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
	case <-shutdownDone:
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

// helpHTML is the long-form documentation page served at /help. It is the
// counterpart of the short About dialog: how the app is used, how the server
// works, and - the reason it exists at all - how to get other devices
// connected, including the Windows firewall rule that needs administrator
// rights the first time. It is static and carries no data, so it is safe to
// serve to any device on the network.
const helpHTML = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Help - Audiocove</title>
<link rel="icon" href="/favicon.ico">
<script>
(function(){
  var t=null;
  try{t=localStorage.getItem('audiocoveHelpTheme')}catch(e){}
  if(t!=='light'&&t!=='dark'){t=(window.matchMedia&&window.matchMedia('(prefers-color-scheme: light)').matches)?'light':'dark'}
  document.documentElement.setAttribute('data-theme',t);
})();
</script>
<style>
:root{color-scheme:dark;--bg:#0c0d10;--bg2:#101116;--panel:#1a1c22;--border:rgba(255,255,255,.09);--text:#ececf2;--dim:#a2a3b0;--faint:#696a78;--accent:#10b981;--on-accent:#052e21;--link:#3ddc97;--warn-bg:rgba(245,158,11,.10);--warn-br:rgba(245,158,11,.35);--warn-tx:#f8c471;--lic-bg:rgba(125,125,135,.10)}
:root[data-theme="light"]{color-scheme:light;--bg:#f4f5f7;--bg2:#fff;--panel:#fff;--border:rgba(20,25,40,.14);--text:#181a20;--dim:#4b4e58;--faint:#7f8391;--accent:#059669;--on-accent:#fff;--link:#0a7f56;--warn-bg:rgba(245,158,11,.12);--warn-br:rgba(200,140,20,.5);--warn-tx:#8a5a00;--lic-bg:rgba(20,25,40,.05)}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;background:var(--bg);color:var(--text);font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;line-height:1.7;-webkit-font-smoothing:antialiased}
a{color:var(--link)}
.shell{display:flex;align-items:flex-start;max-width:1180px;margin:0 auto}
.side{position:sticky;top:0;align-self:flex-start;width:252px;flex-shrink:0;height:100vh;overflow-y:auto;border-right:1px solid var(--border);padding:24px 16px 40px;background:var(--bg)}
.topbar{display:flex;align-items:center;justify-content:space-between;gap:10px}
.brand{display:flex;align-items:center;gap:10px;min-width:0}
.logo{width:36px;height:36px;border-radius:10px;overflow:hidden;display:flex;align-items:center;justify-content:center;flex-shrink:0}
.logo img{width:100%;height:100%;object-fit:contain;display:block}
.brand-name{font-weight:700;font-size:15px;line-height:1.2}
.brand-sub{font-size:11.5px;color:var(--faint)}
.side-actions{display:flex;align-items:center;gap:6px}
.icon-btn{display:inline-flex;align-items:center;justify-content:center;width:34px;height:34px;padding:0;background:transparent;border:1px solid var(--border);border-radius:9px;color:var(--dim);cursor:pointer;flex-shrink:0;transition:color .12s,border-color .12s}
.icon-btn:hover{color:var(--text);border-color:var(--accent)}
.icon-btn svg{width:18px;height:18px;fill:currentColor}
.menu-btn{display:none}
.toc{margin-top:16px;display:flex;flex-direction:column;gap:1px}
.toc-title{font-size:11px;text-transform:uppercase;letter-spacing:.9px;color:var(--faint);margin:6px 2px 8px;font-weight:700}
.toc a{font-size:13.5px;color:var(--dim);text-decoration:none;padding:6px 10px;border-radius:8px;border-left:2px solid transparent;transition:background .12s,color .12s}
.toc a:hover{background:var(--panel);color:var(--text)}
.toc a.active{color:var(--text);background:var(--panel);border-left-color:var(--accent);font-weight:600}
.content{flex:1;min-width:0;max-width:842px;padding:40px 44px 90px}
.page-head{border-bottom:1px solid var(--border);padding-bottom:18px}
h1{font-size:29px;font-weight:700;margin:0;letter-spacing:-.01em}
.lead{color:var(--dim);font-size:15px;margin:9px 0 0}
article section{padding:22px 0;border-bottom:1px solid var(--border)}
article section:last-child{border-bottom:0}
h2{font-size:19.5px;font-weight:700;margin:0 0 4px;scroll-margin-top:22px}
.anchor{margin-left:8px;font-size:15px;font-weight:400;color:var(--faint);text-decoration:none;opacity:0;transition:opacity .12s}
h2:hover .anchor,.anchor:focus{opacity:1}
.anchor:hover{color:var(--accent)}
section p{margin:11px 0;color:var(--dim);font-size:14.5px}
section ul{margin:11px 0;padding-left:22px;color:var(--dim);font-size:14.5px}
section li{margin:6px 0}
section b,section strong{color:var(--text)}
.warn{background:var(--warn-bg);border:1px solid var(--warn-br);color:var(--warn-tx);border-radius:12px;padding:14px 16px;margin:16px 0;font-size:14px}
.warn b{color:var(--warn-tx)}
code{background:rgba(128,128,128,.18);border-radius:6px;padding:1px 6px;font-size:13px;font-family:ui-monospace,Menlo,Consolas,monospace}
.license{background:var(--lic-bg);border:1px solid var(--border);border-radius:12px;padding:6px 20px 18px;margin-top:6px}
.license h3{font-size:14.5px;margin:18px 0 2px}
.license p{margin:8px 0;color:var(--dim);font-size:13.5px}
.license .copy{color:var(--faint);font-size:12.5px;margin:10px 0 0}
.donate{display:inline-flex;align-items:center;gap:8px;margin-top:10px;background:var(--accent);color:var(--on-accent);text-decoration:none;font-weight:600;font-size:14px;padding:11px 20px;border-radius:10px}
.donate:hover{filter:brightness(1.08)}
.donate svg{width:17px;height:17px;fill:currentColor}
@media (max-width:860px){
.shell{flex-direction:column}
.side{position:sticky;top:0;z-index:50;width:100%;height:auto;border-right:0;border-bottom:1px solid var(--border);padding:0;overflow:visible}
.topbar{padding:10px 14px}
.menu-btn{display:inline-flex}
.toc{display:none;margin-top:0;padding:8px 12px 14px;border-top:1px solid var(--border);flex-direction:column;gap:1px;max-height:64vh;overflow-y:auto}
.side.open .toc{display:flex}
.toc a{border-left:2px solid transparent;border-radius:8px;padding:9px 12px}
.toc a.active{border-left-color:var(--accent);background:var(--panel)}
.content{max-width:none;padding:26px 18px 70px}
h1{font-size:24px}
}
</style>
</head>
<body>
<div class="shell">
  <aside class="side" id="side">
    <div class="topbar">
      <div class="brand">
        <div class="logo"><img src="/favicon.ico" alt="Audiocove" draggable="false"></div>
        <div><div class="brand-name">Audiocove</div><div class="brand-sub">Help</div></div>
      </div>
      <div class="side-actions">
        <button class="icon-btn" id="themeBtn" onclick="toggleHelpTheme()" title="Switch theme" aria-label="Switch theme"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6.76 4.84l-1.8-1.79-1.41 1.41 1.79 1.79 1.42-1.41zM4 10.5H1v2h3v-2zm9-9.95h-2V3.5h2V.55zm7.45 3.91l-1.41-1.41-1.79 1.79 1.41 1.41 1.79-1.79zm-3.21 13.7l1.79 1.8 1.41-1.41-1.8-1.79-1.4 1.4zM20 10.5v2h3v-2h-3zm-8-5c-3.31 0-6 2.69-6 6s2.69 6 6 6 6-2.69 6-6-2.69-6-6-6zm-1 16.95h2V19.5h-2v2.95zm-7.45-3.91l1.41 1.41 1.79-1.8-1.41-1.41-1.79 1.8z"/></svg></button>
        <button class="icon-btn menu-btn" id="menuBtn" onclick="toggleHelpMenu()" aria-controls="toc" aria-expanded="false" title="Contents" aria-label="Contents"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 6h18v2H3V6zm0 5h18v2H3v-2zm0 5h18v2H3v-2z"/></svg></button>
      </div>
    </div>
    <nav class="toc" id="toc" aria-label="Contents">
      <div class="toc-title">Contents</div>
      <a href="#what">What Audiocove is</a>
      <a href="#open">Opening the app</a>
      <a href="#using">Using the app</a>
      <a href="#lyrics">Now Playing and lyrics</a>
      <a href="#mixes">Dashboard, Genres and Mixes</a>
      <a href="#data">Your data</a>
      <a href="#server">The server computer</a>
      <a href="#connect">Connecting from other devices</a>
      <a href="#firewall">Windows Firewall</a>
      <a href="#port">About the port</a>
      <a href="#parties">Listen parties</a>
      <a href="#share">Sharing online</a>
      <a href="#accounts">Accounts</a>
      <a href="#privacy">Privacy</a>
      <a href="#support">Supporting Audiocove</a>
      <a href="#license">License</a>
    </nav>
  </aside>
  <main class="content">
    <header class="page-head">
      <h1>Audiocove Help</h1>
      <p class="lead">How the app works, and everything about the server behind it.</p>
    </header>
    <article>
      <section id="what">
        <h2>What Audiocove is<a class="anchor" href="#what" aria-label="Link to this section">#</a></h2>
        <p>Audiocove turns a folder of music on one computer into a private streaming service for your home. Leave the server running on that computer, and every phone, tablet, TV or PC on your Wi-Fi can open the address and play the whole library.</p>
        <p>There is no cloud, no advertising, and no account required just to listen. By default your music never leaves your home network. Sharing it over the internet is possible, but it is something you switch on deliberately.</p>
        <p>Audiocove is freeware, and it is free to keep using. If you would like to help with the cost of the online parts, see <a href="#support">Supporting Audiocove</a>.</p>
      </section>

      <section id="open">
        <h2>Opening the app<a class="anchor" href="#open" aria-label="Link to this section">#</a></h2>
        <ul>
          <li><b>On the computer running the server:</b> open <code>http://localhost:8085</code> (or whatever port you have set).</li>
          <li><b>On any other device:</b> open the server computer on your network, for example <code>http://192.168.1.20:8085</code>. The exact addresses to use are listed in <b>Settings &rarr; Check why other devices cannot connect</b>.</li>
          <li>All devices must be on the same Wi-Fi or home network for the local address to work.</li>
        </ul>
      </section>

      <section id="using">
        <h2>Using the app<a class="anchor" href="#using" aria-label="Link to this section">#</a></h2>
        <ul>
          <li><b>Search</b> songs, artists, albums and playlists from the bar at the top.</li>
          <li>Press the <b>+</b> on any song to queue it, play it next, or add it to a playlist.</li>
          <li>Tap the <b>heart</b> to favorite a song, or build your own <b>playlists</b>.</li>
          <li>The sidebar holds <b>Now Playing</b>, <b>Recently Played</b>, <b>Genres</b>, <b>Artists</b>, <b>Albums</b>, <b>Playlists</b> and <b>Mixes</b>.</li>
          <li>The <b>queue</b> button shows what is coming up and lets you remove songs or clear it.</li>
        </ul>
      </section>

      <section id="lyrics">
        <h2>Now Playing and lyrics<a class="anchor" href="#lyrics" aria-label="Link to this section">#</a></h2>
        <p>Lyrics appear on the Now Playing screen automatically when the file has them. When a song has no lyrics, Audiocove looks them up in the <b>LRCLIB</b> online library instead, which needs the server computer to have an internet connection.</p>
        <p>If the lyrics shown are wrong or only part of the song, open Now Playing and press <b>Update lyrics</b> to search LRCLIB again. If the server cannot reach the internet, Audiocove tells you so instead of silently doing nothing.</p>
      </section>

      <section id="mixes">
        <h2>Dashboard, Genres and Mixes<a class="anchor" href="#mixes" aria-label="Link to this section">#</a></h2>
        <ul>
          <li>The <b>dashboard</b> highlights your most-played songs, artists and albums.</li>
          <li><b>Genres</b> let you browse the whole library by tag.</li>
          <li><b>Mixes</b> automatically curate your library - top songs, favorites, fresh finds, rediscoveries and genre blends - and any mix can be saved as a playlist.</li>
        </ul>
      </section>

      <section id="data">
        <h2>Your data<a class="anchor" href="#data" aria-label="Link to this section">#</a></h2>
        <p>Favorites, playlists, play counts and the last song you played are saved on each device and come back the next time you open the app. If you create an <b>account</b>, the server keeps them too, so they follow you to other devices.</p>
      </section>

      <section id="server">
        <h2>The server computer<a class="anchor" href="#server" aria-label="Link to this section">#</a></h2>
        <p>The music itself lives on the computer running the server, not on the devices that listen. <b>Settings</b> is only available on that computer, and it is where you change:</p>
        <ul>
          <li>The <b>music folder</b> Audiocove scans and streams.</li>
          <li>The <b>server name</b> and the <b>port</b> other devices connect to.</li>
          <li>Whether other devices are allowed to <b>download</b> songs.</li>
          <li>Whether the server <b>starts with Windows</b> and sits in the system tray.</li>
          <li>How often the music folder is <b>checked for changes</b>.</li>
          <li><b>Backup &amp; restore</b> of your playlists, favorites and play counts.</li>
          <li><b>Manage accounts</b>, the <b>server log</b>, and the network check.</li>
        </ul>
        <p>Saving settings restarts the server and reloads the page automatically. Other devices can listen over your network, but they cannot change settings or stop the server.</p>
        <p>The <b>Stop when I close this tab</b> option stops the server about a minute after you close the app on the server computer, so it does not keep running unattended.</p>
      </section>

      <section id="connect">
        <h2>Connecting from other devices<a class="anchor" href="#connect" aria-label="Link to this section">#</a></h2>
        <p>Other devices reach the server through your home network. To find the right address, open <b>Settings &rarr; Check why other devices cannot connect</b> on the server computer. It lists every address to try and reports whether Windows Firewall allows the port.</p>
        <ul>
          <li>Make sure both devices are on the same Wi-Fi or network.</li>
          <li>Use a <code>192.168.x.x</code> style address, not <code>localhost</code>, from another device.</li>
          <li>If a phone on mobile data cannot connect, that is expected - it is not on your home network.</li>
        </ul>
      </section>

      <section id="firewall">
        <h2>Windows Firewall and administrator rights<a class="anchor" href="#firewall" aria-label="Link to this section">#</a></h2>
        <p>Windows keeps a firewall that can block the port for other devices. Audiocove tries to add a rule that allows it, but <b>adding a firewall rule requires administrator rights</b>. If the server was not started as administrator, that step is skipped, and other devices may not be able to connect - even though the app works perfectly on the server computer itself.</p>
        <div class="warn"><b>If other devices cannot connect:</b> stop the server, right-click the Audiocove server and choose <b>Run as administrator</b> once, then approve the Windows prompt. That is usually enough to allow the port through the firewall. You can also open <b>Windows Defender Firewall &rarr; Allow an app through firewall</b> and allow Audiocove on <b>Private</b> networks, or press <b>Allow port in firewall</b> inside <b>Settings &rarr; Check why other devices cannot connect</b>.</div>
        <p>When Audiocove starts for the very first time, Windows may show a firewall prompt. Choose <b>Allow access</b> for private networks so other devices can reach it.</p>
      </section>

      <section id="port">
        <h2>About the port<a class="anchor" href="#port" aria-label="Link to this section">#</a></h2>
        <p>The default port is <code>8085</code>. You can change it in Settings, and the change applies after the server restarts. Whatever number you choose has to appear in the address you open on other devices, for example <code>http://192.168.1.20:8085</code>.</p>
        <p>Some home Wi-Fi routers quietly block certain ports for other devices, even though the server works fine on this computer and the firewall allows it. That makes the app look unreachable from a phone or tablet even though it is actually running.</p>
        <div class="warn"><b>If the app is unreachable only from other devices:</b> try a different port. Pick a less common number, avoid very well-known ports, and check again. Running the server as <b>administrator</b> once so the firewall rule is added is the other common fix.</div>
      </section>

      <section id="parties">
        <h2>Listen parties<a class="anchor" href="#parties" aria-label="Link to this section">#</a></h2>
        <p>A listen party keeps several devices in step so everyone hears the same song at the same time. One device leads and the rest follow along in the app. You can also hand the controls to another device with a one-time code, so someone else can be the DJ.</p>
      </section>

      <section id="share">
        <h2>Sharing online<a class="anchor" href="#share" aria-label="Link to this section">#</a></h2>
        <p>By default the library is only reachable on your home network. <b>Share online</b> optionally gives it a public address, protected by a password, so you can listen when you are away from home. Devices on your own network are unaffected. The <b>Bring the share back automatically</b> option makes a shared server share itself again after a restart or crash.</p>
      </section>

      <section id="accounts">
        <h2>Accounts<a class="anchor" href="#accounts" aria-label="Link to this section">#</a></h2>
        <p>Accounts are optional. You can listen without one. Creating an account lets the server remember your favorites and play history and carry them between devices. Accounts are managed on the server computer under <b>Settings &rarr; Manage accounts</b>, where you can change a password or remove an account.</p>
      </section>

      <section id="privacy">
        <h2>Privacy<a class="anchor" href="#privacy" aria-label="Link to this section">#</a></h2>
        <p>Your music stays in your home. There is no account needed to listen, nothing is uploaded to a company cloud, and there are no ads or trackers. Audiocove only reaches the internet when it looks up lyrics in LRCLIB, checks for updates, or when you deliberately turn on Share online.</p>
      </section>

      <section id="support">
        <h2>Supporting Audiocove<a class="anchor" href="#support" aria-label="Link to this section">#</a></h2>
        <p>Audiocove is free, and it is meant to stay that way. Checking for updates and sharing your library over the internet are also offered to you completely free of charge. They are not free for the developer, though: keeping them online costs real money to host and keep running. Looking lyrics up in LRCLIB costs nothing - LRCLIB is a free public library.</p>
        <p>If Audiocove is useful to you and you would like to help cover that cost, a tip is genuinely appreciated. It is entirely optional, and it never unlocks anything - every feature works exactly the same whether you donate or not.</p>
        <a class="donate" href="https://ko-fi.com/exeinn" target="_blank" rel="noopener"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 21s-6.7-4.35-9.33-8.11C.9 10.36 2.05 6.9 5.1 6.06c1.9-.52 3.86.25 4.9 1.63 1.04-1.38 3-2.15 4.9-1.63 3.05.84 4.2 4.3 2.43 6.83C18.7 16.65 12 21 12 21z"/></svg> Support Audiocove on Ko-fi</a>
      </section>

      <section id="license">
        <h2>License<a class="anchor" href="#license" aria-label="Link to this section">#</a></h2>
        <p>Audiocove is freeware: free to download, free to use, and free to keep using. This is the full agreement that covers it.</p>
        <div class="license">
          <p class="copy">Copyright &copy; 2026 Exe Innovate. All rights reserved.</p>
          <h3>1. Grant of license</h3>
          <p>Exe Innovate grants you a personal, non-exclusive, non-transferable, royalty-free license to install and run Audiocove on any number of computers and devices that you own or control, for personal, family and other non-commercial use.</p>
          <h3>2. What you may do</h3>
          <p>You may use Audiocove to stream and manage your own music library. You may make backup copies of the installer and of your own settings and data. You may give an unmodified copy of the installer to other people so they can use Audiocove too.</p>
          <h3>3. What you may not do</h3>
          <p>You may not sell Audiocove or charge a fee for it. You may not include it in a commercial product or service, rent it, or bundle it with paid offerings without written permission. You may not remove or alter the copyright notices or the names "Audiocove" and "Exe Innovate". You may not use the Audiocove name or its logo to endorse your own product, and you may not claim that you wrote or own Audiocove.</p>
          <h3>4. Ownership</h3>
          <p>Audiocove, including its source code, artwork, name and documentation, remains the property of Exe Innovate. This license gives you permission to use the software; it does not transfer ownership of anything. All rights not expressly granted here are reserved.</p>
          <h3>5. Online features and their cost</h3>
          <p>Some features use the internet: looking lyrics up in the LRCLIB library, checking for updates, and sharing your library over the internet with a public address. These features are provided to you free of charge. They are not free for the developer, however - the online access that carries them costs real money, and that cost grows with use. They are offered as a courtesy and may change or be withdrawn, and because they cost the developer money, support and donations are genuinely appreciated and help keep them running. See "Supporting Audiocove" above.</p>
          <h3>6. No warranty</h3>
          <p>Audiocove is provided "as is", without warranty of any kind, express or implied, including but not limited to the implied warranties of merchantability, fitness for a particular purpose and non-infringement. The entire risk as to the quality and performance of the software is with you.</p>
          <h3>7. Limitation of liability</h3>
          <p>To the maximum extent permitted by law, Exe Innovate shall not be liable for any direct, indirect, incidental, special, exemplary or consequential damages arising out of or relating to the use of, or inability to use, Audiocove, including but not limited to loss of data or loss of your music files. Keep your own backups.</p>
          <h3>8. Termination</h3>
          <p>This license is effective until terminated. It ends automatically if you breach any of its terms. On termination you must stop using Audiocove and remove it. Sections 4, 6, 7 and 9 survive termination.</p>
          <h3>9. Entire agreement</h3>
          <p>This license is the entire agreement between you and Exe Innovate regarding Audiocove, and replaces any earlier understanding. If any part of it is found unenforceable, the rest remains in full force. Nothing in this license limits any rights you have under the law of the place where you live that cannot be given up.</p>
        </div>
      </section>
    </article>
  </main>
</div>
<script>
(function(){
  var SUN='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6.76 4.84l-1.8-1.79-1.41 1.41 1.79 1.79 1.42-1.41zM4 10.5H1v2h3v-2zm9-9.95h-2V3.5h2V.55zm7.45 3.91l-1.41-1.41-1.79 1.79 1.41 1.41 1.79-1.79zm-3.21 13.7l1.79 1.8 1.41-1.41-1.8-1.79-1.4 1.4zM20 10.5v2h3v-2h-3zm-8-5c-3.31 0-6 2.69-6 6s2.69 6 6 6 6-2.69 6-6-2.69-6-6-6zm-1 16.95h2V19.5h-2v2.95zm-7.45-3.91l1.41 1.41 1.79-1.8-1.41-1.41-1.79 1.8z"/></svg>';
  var MOON='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3a9 9 0 1 0 9 9c0-.46-.04-.92-.1-1.36A5.39 5.39 0 0 1 12 3z"/></svg>';
  var MENU='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 6h18v2H3V6zm0 5h18v2H3v-2zm0 5h18v2H3v-2z"/></svg>';
  var CLOSE='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg>';
  function updateThemeBtn(){
    var light=document.documentElement.getAttribute('data-theme')==='light';
    var b=document.getElementById('themeBtn');
    if(!b)return;
    b.innerHTML=light?MOON:SUN;
    b.setAttribute('title',light?'Switch to dark theme':'Switch to light theme');
    b.setAttribute('aria-label',b.getAttribute('title'));
  }
  window.toggleHelpTheme=function(){
    var next=(document.documentElement.getAttribute('data-theme')==='light')?'dark':'light';
    document.documentElement.setAttribute('data-theme',next);
    try{localStorage.setItem('audiocoveHelpTheme',next)}catch(e){}
    updateThemeBtn();
  };
  window.toggleHelpMenu=function(){
    var side=document.getElementById('side');
    var b=document.getElementById('menuBtn');
    if(!side)return;
    var open=side.classList.toggle('open');
    if(b){b.innerHTML=open?CLOSE:MENU;b.setAttribute('aria-expanded',open?'true':'false');}
  };
  updateThemeBtn();
  var links=[].slice.call(document.querySelectorAll('.toc a'));
  links.forEach(function(a){a.addEventListener('click',function(){
    var s=document.getElementById('side');
    if(s&&s.classList.contains('open'))toggleHelpMenu();
  })});
  var byId={};
  links.forEach(function(a){byId[a.getAttribute('href').slice(1)]=a});
  var secs=[].slice.call(document.querySelectorAll('article section'));
  if(!('IntersectionObserver' in window)||!secs.length)return;
  var setActive=function(id){links.forEach(function(a){a.classList.toggle('active',a===byId[id])})};
  var visible={};
  var ob=new IntersectionObserver(function(entries){
    entries.forEach(function(e){visible[e.target.id]=e.isIntersecting});
    for(var i=0;i<secs.length;i++){if(visible[secs[i].id]){setActive(secs[i].id);return}}
  },{rootMargin:'-15% 0px -75% 0px',threshold:0});
  secs.forEach(function(s){ob.observe(s)});
})();
</script>
</body>
</html>`

func serveHelpPage(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	w.Header().Set("Cache-Control", "no-store")
	_, _ = io.WriteString(w, helpHTML)
}

const appHTML = `<!DOCTYPE html>
<script>var HOST_TOKEN="{{.HostToken}}";</script>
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
:root{--brand-color:#fff;--sidebar-bg:#08090c;--player-bg:rgba(17,18,24,.97);--scroll-thumb:#5b5f70;--scroll-track:#14151a;--bg:#0c0d10;--bg-2:#15161b;--panel:#1a1c22;--panel-hover:#23262e;--border:rgba(255,255,255,.08);--text:#ececf2;--text-dim:#a2a3b0;--text-faint:#696a78;--accent:#10b981;--accent-2:#34d399;--accent-rgb:16,185,129;--accent-2-rgb:52,211,153;--danger:#f43f5e;--radius:14px;--shadow:0 12px 34px rgba(0,0,0,.5);--logo-color:#052e21;--on-accent:#052e21}body.light{--brand-color:#181a20;--sidebar-bg:#e9ebef;--player-bg:rgba(252,252,253,.97);--scroll-thumb:#c4c9d4;--scroll-track:transparent;--bg:#f3f4f6;--bg-2:#ffffff;--panel:#ffffff;--panel-hover:#e7e9ee;--border:rgba(20,25,40,.14);--text:#181a20;--text-dim:#4b4e58;--text-faint:#7f8391;--accent:#059669;--accent-2:#10b981;--accent-rgb:5,150,105;--accent-2-rgb:16,185,129;--danger:#dc2626;--radius:14px;--shadow:0 12px 34px rgba(15,25,50,.14);--logo-color:#ffffff;--on-accent:#ffffff}body.light .nav-item.active{background:linear-gradient(90deg,rgba(var(--accent-rgb),.22),rgba(var(--accent-2-rgb),.1));color:var(--text)}body.light .np-lyrics-panel{color:#3a3d46}body.light .np-lyrics-panel .lyr-line{color:#464952}body.light .np-lyrics-panel .lyr-line.active{color:var(--accent)}body.light .lyr-full{background:radial-gradient(1000px 500px at 20% -10%,rgba(var(--accent-rgb),.14),transparent 60%),radial-gradient(800px 500px at 100% 110%,rgba(var(--accent-2-rgb),.1),transparent 60%),var(--bg)}*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent;-webkit-user-select:none;-moz-user-select:none;-ms-user-select:none;user-select:none;scrollbar-width:thin;scrollbar-color:var(--scroll-thumb) var(--scroll-track)}input,textarea,select,[contenteditable]{-webkit-user-select:text;-moz-user-select:text;-ms-user-select:text;user-select:text}html,body{height:100%}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif;background:var(--bg);color:var(--text-dim);display:flex;overflow:hidden}button{font-family:inherit}html{color-scheme:light dark}::-webkit-scrollbar{width:12px;height:12px}::-webkit-scrollbar-thumb{background:var(--scroll-thumb);border-radius:8px;border:2px solid var(--bg)}::-webkit-scrollbar-thumb:hover{background:#767b8e}::-webkit-scrollbar-track{background:var(--scroll-track)}::-webkit-scrollbar-corner{background:transparent}
/* A remote has no pointer to hover a scrollbar with, and the old thumb was
near-black on near-black: about a millimetre wide from a sofa. The thumb is
now light enough to see, the track shows how much list is left, and the pair
is the same size in every scroller in the app because these are global rules.
Firefox draws its scrollbar from scrollbar-color and scrollbar-width, both of
which inherit, so they are set once on the root to match. */
html{scrollbar-width:thin;scrollbar-color:var(--scroll-thumb) var(--scroll-track)}
/* Touch has no wheel or hover, so the thumb is decoration rather than a
target to aim at: it steps darker on dark (the track there is near-black)
and lighter on light (the page there is near-white), keeping it readable
without being the loudest thing on screen. */
@media(pointer:coarse),(max-width:860px){:root{--scroll-thumb:#4d5160}body.light{--scroll-thumb:#d4d8e0}}
.ic{width:20px;height:20px;fill:currentColor;display:block}
.sidebar{width:232px;flex-shrink:0;background:var(--sidebar-bg);display:flex;flex-direction:column;padding:18px 12px 14px;border-right:1px solid var(--border);height:100%;min-height:0;overflow-x:hidden;overflow-y:auto;scrollbar-width:thin;scrollbar-color:var(--border) transparent}.brand{display:flex;align-items:center;gap:10px;color:var(--brand-color);padding:4px 10px 14px;font-size:16px;font-weight:800;letter-spacing:.2px}.brand-logo{width:32px;height:32px;flex-shrink:0;display:flex;align-items:center;justify-content:center}.brand-logo img{width:32px;height:32px;border-radius:9px;object-fit:cover;display:block}.nav-label{font-size:11px;letter-spacing:1.2px;text-transform:uppercase;color:var(--text-faint);padding:12px 10px 5px}.nav-item{display:flex;align-items:center;gap:12px;color:var(--text-dim);padding:10px 12px;border-radius:10px;font-weight:600;font-size:13.5px;cursor:pointer;transition:background .15s,color .15s;user-select:none}.nav-item:hover{background:var(--bg-2);color:var(--text)}.nav-item.active{background:linear-gradient(90deg,rgba(var(--accent-rgb),.22),rgba(var(--accent-2-rgb),.08));color:#fff}.nav-item svg{width:20px;height:20px;fill:currentColor;flex-shrink:0}.sidebar-foot{margin-top:auto;padding:12px 10px 2px;font-size:11px;color:var(--text-faint);border-top:1px solid var(--border);line-height:1.6}.acct-chip{display:flex;align-items:center;gap:10px;width:100%;box-sizing:border-box;margin:2px 0 4px;padding:7px 9px;border-radius:11px;background:var(--bg-2);border:1px solid var(--border);color:var(--text);cursor:pointer;text-align:left;transition:background .15s,border-color .15s}.acct-chip:hover{background:var(--panel);border-color:var(--accent)}.acct-av{width:32px;height:32px;border-radius:50%;display:flex;align-items:center;justify-content:center;color:#fff;font-weight:800;font-size:14px;flex-shrink:0}.acct-meta{min-width:0;display:flex;flex-direction:column;gap:1px}.acct-name{font-size:13.5px;font-weight:700;color:var(--text);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:150px}.acct-sub{font-size:11px;color:var(--text-faint)}.acct-chip.on .acct-sub{color:var(--accent-2)}
.layout{flex:1;min-width:0;min-height:0;height:100%;display:flex;flex-direction:column;overflow:hidden}.topbar{display:flex;align-items:center;gap:18px;padding:14px 28px;border-bottom:1px solid var(--border);flex-shrink:0}.search-wrap{position:relative;flex:1;min-width:0}.search-wrap>svg{position:absolute;left:14px;top:50%;transform:translateY(-50%);width:18px;height:18px;fill:var(--text-faint);pointer-events:none}#settingsBtn{margin-left:auto;flex-shrink:0;background:none;border:1px solid var(--border);color:var(--text-dim);width:40px;height:40px;border-radius:10px;align-items:center;justify-content:center;cursor:pointer;padding:0;transition:color .12s,background .12s}#settingsBtn svg{width:22px;height:22px;fill:currentColor}#settingsBtn:hover{color:var(--text);background:var(--bg-2)}.search-bar{width:100%;background:var(--bg-2);border:1px solid var(--border);color:var(--text);padding:10px 40px 10px 42px;border-radius:12px;font-size:14px;outline:none;transition:border-color .15s}
.search-clear{position:absolute;right:6px;top:50%;transform:translateY(-50%);width:28px;height:28px;display:none;align-items:center;justify-content:center;border:0;border-radius:50%;background:transparent;color:var(--text-dim);cursor:pointer;padding:0}
.search-clear:hover{background:var(--panel-hover);color:var(--text)}
.search-clear svg{width:16px;height:16px;fill:currentColor;pointer-events:none}.search-bar::placeholder{color:var(--text-faint)}.search-bar:focus{border-color:var(--accent)}.search-history{position:absolute;top:calc(100% + 6px);left:0;right:0;background:var(--panel);border:1px solid var(--border);border-radius:12px;box-shadow:var(--shadow);z-index:80;overflow:hidden;display:none}.sh-head{display:flex;align-items:center;justify-content:space-between;padding:8px 13px;font-size:11px;letter-spacing:.8px;text-transform:uppercase;color:var(--text-faint);border-bottom:1px solid var(--border)}.sh-clear{background:none;border:0;color:var(--accent);font-size:11px;font-weight:700;letter-spacing:.8px;text-transform:uppercase;cursor:pointer;padding:2px 6px;border-radius:6px}.sh-clear:hover{background:var(--bg-2)}.sh-item{display:flex;align-items:center;gap:10px;padding:10px 14px;cursor:pointer;color:var(--text-dim);font-size:13.5px}.sh-item:hover{background:var(--panel-hover);color:var(--text)}.sh-item svg{width:16px;height:16px;fill:var(--text-faint);flex-shrink:0}.sh-item .sh-q{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.count{font-size:12px;color:var(--text-faint);white-space:nowrap}
.content{flex:1;min-height:0;min-width:0;padding:26px 28px;overflow-y:auto}.view-header{display:flex;align-items:center;justify-content:space-between;gap:14px;margin-bottom:16px;flex-wrap:wrap}.view-actions{display:flex;align-items:center;gap:10px;flex-shrink:0;margin-left:auto}.view-header h2{color:var(--text);font-size:22px;font-weight:800}.empty{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;padding:64px 20px;min-height:220px;text-align:center;color:var(--text-faint);line-height:1.7}.empty>span{max-width:420px}.empty .ic{width:56px;height:56px;fill:var(--text-faint);opacity:.6}
.track-table{width:100%;border-collapse:collapse;font-size:14px}.track-table th{padding:9px 12px;text-align:left;color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;border-bottom:1px solid var(--border)}.track-table td{padding:8px 12px;border-bottom:1px solid var(--border)}.track-row{transition:background .12s;cursor:pointer}.track-row:hover{background:var(--panel-hover)}.track-row .idx-cell{width:38px;text-align:center;color:var(--text-faint);font-size:13px;position:relative}.track-row .row-play{display:none;align-items:center;justify-content:center;color:var(--text)}.track-row .row-playing{display:none;align-items:center;justify-content:center;color:var(--accent)}.track-row:hover .idx{display:none}.track-row:hover .row-play{display:inline-flex}.track-row.playing .idx,.track-row.playing:hover .idx{display:none}.track-row.playing .row-playing{display:inline-flex}.track-row.playing:hover .row-playing{display:none}.track-row.playing:hover .row-play{display:inline-flex}.track-title{color:var(--text);font-weight:500}.track-row.playing .track-title{color:var(--accent)}.acts-cell{width:84px;text-align:right;white-space:nowrap}.min-btn{background:none;border:none;color:var(--text-faint);cursor:pointer;padding:6px;border-radius:50%;display:inline-flex;align-items:center;justify-content:center;opacity:0;transition:opacity .12s,color .12s,transform .12s}.min-btn:hover{color:var(--accent);transform:scale(1.15)}.track-row:hover .min-btn{opacity:1}.min-btn svg{width:18px;height:18px;fill:currentColor}.fav-btn{background:none;border:none;color:var(--danger);cursor:pointer;padding:6px;border-radius:50%;display:inline-flex;opacity:0;transition:opacity .12s,transform .12s}.fav-btn.shown{opacity:1}.track-row:hover .fav-btn{opacity:1}.fav-btn:hover{transform:scale(1.18)}.fav-btn svg{width:18px;height:18px;fill:currentColor}
.album-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(152px,1fr));gap:20px}.album-card{background:transparent;border-radius:var(--radius);padding:12px;cursor:pointer;transition:background .15s,transform .15s}.album-card:hover{background:var(--panel-hover);transform:translateY(-2px)}.cover-wrap{position:relative;margin-bottom:11px;aspect-ratio:1/1;border-radius:10px;background:var(--bg-2);overflow:hidden}.cover-wrap .cover-ph{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;color:var(--text-faint);z-index:0}.cover-wrap .cover-ph svg{width:34px;height:34px;fill:currentColor}.cover-wrap img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:10px;display:block;background:var(--bg-2);z-index:1}.cover-play{position:absolute;right:8px;bottom:8px;width:40px;height:40px;border-radius:50%;background:#fff;color:#111;display:flex;align-items:center;justify-content:center;opacity:0;transform:translateY(6px);transition:opacity .18s,transform .18s;box-shadow:var(--shadow);z-index:2}.album-card:hover .cover-play{opacity:1;transform:none}.cover-play svg{width:20px;height:20px;fill:#111}.album-name{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.album-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin-top:3px}
.album-header{display:flex;gap:24px;padding:24px;background:linear-gradient(180deg,var(--panel),transparent);border-radius:var(--radius);border:1px solid var(--border);align-items:flex-end;margin-bottom:20px;flex-wrap:wrap}.album-cover-large{width:160px;height:160px;border-radius:14px;object-fit:cover;background:var(--bg-2);box-shadow:var(--shadow)}.album-info{min-width:0}.album-info h1{color:var(--text);font-size:28px;margin-bottom:6px;word-break:break-word}.album-info .meta{color:var(--text-dim);font-size:14px;margin-bottom:14px}.aa-btns{display:flex;flex-wrap:wrap;align-items:center;gap:10px}.btn-play{display:inline-flex;align-items:center;gap:8px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);border:none;padding:12px 22px;border-radius:999px;font-weight:700;font-size:14px;cursor:pointer;transition:filter .15s,transform .12s}.btn-play:hover{filter:brightness(1.1)}.btn-play svg{width:18px;height:18px;fill:currentColor}.btn-ghost{display:inline-flex;align-items:center;gap:8px;background:transparent;border:1px solid var(--border);color:var(--text-dim);padding:10px 18px;border-radius:999px;font-weight:600;font-size:13px;cursor:pointer;transition:background .12s,color .12s,border-color .12s}.btn-ghost:hover{background:var(--bg-2);color:var(--text);border-color:#333}.btn-ghost svg{width:16px;height:16px;fill:currentColor}.btn-danger{display:inline-flex;align-items:center;gap:8px;background:transparent;border:1px solid rgba(244,63,94,.4);color:var(--danger);padding:10px 18px;border-radius:999px;font-weight:600;font-size:13px;cursor:pointer;transition:background .12s}.btn-danger:hover{background:rgba(244,63,94,.12)}.btn-danger svg{width:16px;height:16px;fill:currentColor}
.pl-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:16px}.pl-card{display:flex;align-items:center;gap:12px;background:var(--panel);border-radius:12px;padding:12px;cursor:pointer;transition:background .15s;border:1px solid transparent}.pl-card:hover{background:var(--panel-hover);border-color:var(--border)}.pl-card .pl-art{width:46px;height:46px;border-radius:9px;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--on-accent);flex-shrink:0}.pl-card .pl-art svg{width:22px;height:22px;fill:currentColor}.pl-card .pl-info{min-width:0}.pl-name{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.pl-meta{color:var(--text-dim);font-size:12px;margin-top:1px}.pl-new{border:1px dashed var(--border);color:var(--text-faint);justify-content:center;gap:8px;background:transparent}.pl-new:hover{color:var(--text);background:var(--bg-2)}
.plhead{display:flex;gap:20px;padding:24px;background:linear-gradient(180deg,var(--panel),transparent);border-radius:var(--radius);border:1px solid var(--border);align-items:center;margin-bottom:20px;flex-wrap:wrap}.plhead .pl-big{width:96px;height:96px;border-radius:16px;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--on-accent);flex-shrink:0;box-shadow:var(--shadow)}.plhead .pl-big svg{width:44px;height:44px;fill:currentColor}.plhead .pl-info{flex:1;min-width:220px}.pl-actions{display:flex;gap:10px;margin-top:14px;flex-wrap:wrap}.pl-add{margin-bottom:20px;background:var(--panel);border:1px solid var(--border);border-radius:12px;padding:12px}.pl-add .pl-add-search{width:100%;background:var(--bg-2);border:1px solid var(--border);color:var(--text);padding:10px 14px;border-radius:10px;font-size:14px;outline:none}.pl-add .pl-add-search:focus{border-color:var(--accent)}.pl-addrows{max-height:280px;overflow-y:auto;margin-top:10px}.pl-addrow{display:flex;align-items:center;gap:12px;padding:8px 10px;border-radius:10px;cursor:default;transition:background .12s}.pl-addrow:hover{background:var(--bg-2)}.pl-addrow img{width:40px;height:40px;border-radius:7px;object-fit:cover;background:var(--bg-2)}.pl-addrow .tm-info{flex:1;min-width:0}.pl-addrow .tm-title{color:var(--text);font-size:13.5px;font-weight:500;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.pl-addrow .tm-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.pl-addrow .min-btn{opacity:1;color:var(--text-faint)}.pl-addrow .min-btn:hover{color:var(--accent)}
.hero{position:relative;margin-bottom:26px;border-radius:var(--radius);overflow:hidden;border:1px solid var(--border);background:linear-gradient(135deg,rgba(var(--accent-rgb),.22),rgba(var(--accent-2-rgb),.12));height:clamp(240px,30vw,360px);box-shadow:0 14px 40px rgba(0,0,0,.28)}
.hero-slides{position:absolute;inset:0}
.hero-slide{position:absolute;inset:0;opacity:0;visibility:hidden;transition:opacity .55s ease,visibility .55s;pointer-events:none}
.hero-slide.is-active{opacity:1;visibility:visible;pointer-events:auto;cursor:pointer}
.hero-bg{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;transform:scale(1.25);filter:blur(34px) saturate(1.5) brightness(.5)}
.hero-scrim{position:absolute;inset:0;background:linear-gradient(90deg,rgba(6,8,14,.72) 0%,rgba(6,8,14,.5) 46%,rgba(6,8,14,.35) 100%)}
.hero-body{position:absolute;inset:0;padding:26px 30px 26px 66px;display:flex;flex-direction:row;align-items:flex-end;gap:24px;z-index:2}
.hero-art{width:clamp(118px,17vw,190px);height:clamp(118px,17vw,190px);flex:none;object-fit:cover;border-radius:12px;border:1px solid rgba(255,255,255,.14);box-shadow:0 18px 44px rgba(0,0,0,.55)}
.hero-text{display:flex;flex-direction:column;gap:10px;align-items:flex-start;min-width:0;max-width:560px;padding-bottom:2px}
.hero-kicker{color:var(--accent-2);font-size:12px;font-weight:800;letter-spacing:1.3px;text-transform:uppercase;text-shadow:0 1px 8px rgba(0,0,0,.6)}
.hero-title{color:#fff;font-size:34px;font-weight:900;line-height:1.08;text-shadow:0 2px 16px rgba(0,0,0,.55);max-width:100%;overflow-wrap:break-word}
.hero-sub{color:rgba(255,255,255,.85);font-size:15px;font-weight:500;text-shadow:0 1px 8px rgba(0,0,0,.55)}
.hero-sub a{color:inherit;text-decoration:underline;text-underline-offset:2px}
.hero-cta{display:flex;align-items:center;gap:12px;margin-top:6px;flex-wrap:wrap}
.hero-fav{width:46px;height:46px;border-radius:50%;display:inline-flex;align-items:center;justify-content:center;background:rgba(255,255,255,.14);border:1px solid rgba(255,255,255,.32);color:#fff;cursor:pointer;backdrop-filter:blur(4px);transition:background .14s,color .14s,transform .12s}
.hero-fav:hover{transform:scale(1.07);background:rgba(255,255,255,.24)}
.hero-fav.faved{color:var(--danger)}
.hero-fav svg{width:22px;height:22px;fill:currentColor}
.hero-arrow{position:absolute;top:50%;transform:translateY(-50%);width:42px;height:42px;border-radius:50%;display:flex;align-items:center;justify-content:center;background:rgba(0,0,0,.42);border:1px solid rgba(255,255,255,.2);color:#fff;cursor:pointer;opacity:0;transition:opacity .15s,background .15s;z-index:4}
.hero:hover .hero-arrow,.hero:focus-within .hero-arrow{opacity:1}
.hero-arrow:hover{background:rgba(0,0,0,.66)}
.hero-arrow.prev{left:14px}.hero-arrow.next{right:14px}
.hero-arrow svg{width:24px;height:24px;fill:currentColor}
.hero-dots{position:absolute;right:20px;bottom:18px;display:flex;gap:7px;z-index:4}
.hero-dot{width:9px;height:9px;padding:0;border:0;border-radius:50%;background:rgba(255,255,255,.42);cursor:pointer;transition:background .15s,transform .15s}
.hero-dot.on{background:#fff;transform:scale(1.25)}
@media(max-width:860px){.hero{height:clamp(220px,42vw,330px)}.hero-body{padding:20px;gap:18px}.hero-art{width:clamp(104px,20vw,150px);height:clamp(104px,20vw,150px)}.hero-text{max-width:none}.hero-title{font-size:27px}.hero-arrow{display:none}}
@media(max-width:640px){.hero{height:auto;min-height:0}.hero-slides{position:relative;inset:auto}.hero-slide{position:absolute;inset:0}.hero-slide.is-active{position:relative}.hero .hero-body{position:relative;inset:auto;padding:16px 16px 36px;gap:13px;align-items:flex-start}.hero-art{width:clamp(88px,26vw,118px);height:clamp(88px,26vw,118px)}.hero-text{gap:8px}.hero-title{font-size:21px}.hero-sub{font-size:13px}.hero-kicker{font-size:11px}.hero-cta{gap:9px;margin-top:2px}.hero-fav{width:42px;height:42px}.hero-dots{left:0;right:0;bottom:12px;justify-content:center}}
@media(prefers-reduced-motion:reduce){.hero-slide{transition:none}}
.sec{margin-bottom:28px}.sec-title{color:var(--text);font-size:16px;font-weight:700;margin-bottom:12px;display:flex;align-items:center;gap:8px}.sec-title .cnt{color:var(--text-faint);font-weight:500;font-size:12px}
.track-mini{display:flex;align-items:center;gap:12px;padding:8px 10px;border-radius:10px;cursor:pointer;transition:background .12s}.track-mini:hover{background:var(--panel-hover)}.tm-art{position:relative;width:44px;height:44px;border-radius:8px;flex-shrink:0;display:flex;align-items:center;justify-content:center;background:var(--bg-2);overflow:hidden;color:var(--text-faint)}.tm-art svg{width:18px;height:18px;fill:currentColor}.tm-art img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:8px;background:var(--bg-2);z-index:1}.cover-shell{position:relative;display:flex;align-items:center;justify-content:center;background:var(--bg-2);overflow:hidden;color:var(--text-faint);flex-shrink:0}.cover-shell>svg{position:absolute;width:38%;height:38%;fill:currentColor}.cover-shell img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;z-index:1}.pladd-thumb{width:40px;height:40px;border-radius:7px}.track-mini .tm-info{flex:1;min-width:0}.track-mini .tm-title{color:var(--text);font-size:14px;font-weight:500;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-mini .tm-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-mini .tm-plays{color:var(--accent);font-size:12px;white-space:nowrap;font-weight:600}.tm-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(240px,1fr));gap:10px}.track-mini{min-width:0}.track-mini.playing .tm-title{color:var(--accent)}.folder-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:14px}.folder-card{display:flex;flex-direction:column;gap:6px;background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:14px;cursor:pointer;transition:background .15s,transform .15s;min-width:0}.folder-card:hover{background:var(--panel-hover);transform:translateY(-2px)}.folder-ic{width:42px;height:42px;border-radius:11px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);display:flex;align-items:center;justify-content:center;margin-bottom:4px}.folder-ic svg{width:22px;height:22px;fill:currentColor}.folder-name{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.folder-meta{color:var(--text-dim);font-size:12px}
.artist-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(130px,1fr));gap:16px}.genre-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(140px,1fr));gap:16px}.genre-card{display:flex;flex-direction:column;align-items:center;gap:8px;text-align:center;cursor:pointer;padding:16px 8px;border-radius:14px;transition:background .15s,transform .15s}.genre-card:hover{background:var(--panel);transform:translateY(-2px)}.genre-art{width:84px;height:84px;border-radius:50%;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--on-accent);box-shadow:0 8px 22px rgba(var(--accent-rgb),.22)}.genre-art svg{width:38px;height:38px;fill:currentColor}.genre-name{color:var(--text);font-weight:600;font-size:14px}.genre-meta{color:var(--text-dim);font-size:12px}.mix-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(170px,1fr));gap:14px}.mix-card{background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:16px;cursor:pointer;transition:transform .15s,border-color .15s}.mix-card:hover{transform:translateY(-2px);border-color:var(--accent-2)}.mix-art{width:44px;height:44px;border-radius:11px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);display:flex;align-items:center;justify-content:center;margin-bottom:12px}.mix-art svg{width:22px;height:22px;fill:currentColor}.mix-name{color:var(--text);font-weight:700;font-size:14px}.mix-sub{color:var(--text-dim);font-size:12px;margin-top:3px;line-height:1.4}.genre-chips{display:flex;flex-wrap:wrap;gap:10px}.chip{background:var(--panel);border:1px solid var(--border);color:var(--text);border-radius:20px;padding:8px 14px;font-size:13px;cursor:pointer;transition:background .15s,border-color .15s;font-family:inherit}.chip:hover{background:var(--panel-hover);border-color:var(--accent-2);color:var(--accent)}.overlay{position:fixed;inset:0;z-index:200;background:rgba(6,12,20,.8);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;color:#fff;text-align:center;padding:20px}.overlay-spin{width:38px;height:38px;border-radius:50%;border:3px solid rgba(255,255,255,.2);border-top-color:var(--accent-2);animation:ospin .8s linear infinite}.overlay-title{font-size:16px;font-weight:700}.overlay-sub{color:rgba(255,255,255,.72);font-size:13px}.net-addr{background:var(--bg-2);border:1px solid var(--border);border-radius:8px;padding:8px 12px;margin-bottom:6px}.net-addr a{color:var(--accent-2);word-break:break-all}@keyframes ospin{to{transform:rotate(360deg)}}.artist-card{display:flex;flex-direction:column;align-items:center;gap:8px;text-align:center;cursor:pointer;padding:14px 8px;border-radius:14px;transition:background .15s,transform .15s}.artist-card:hover{background:var(--panel);transform:translateY(-2px)}.avatar{width:96px;height:96px;border-radius:50%;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--on-accent);box-shadow:0 8px 22px rgba(var(--accent-rgb),.25)}.avatar svg{width:48px;height:48px;fill:currentColor;position:relative}.avatar img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:50%}.tm-grid{display:grid;grid-template-columns:1fr 1fr;grid-auto-flow:column;grid-template-rows:repeat(3,minmax(0,auto));gap:2px 24px}@media(max-width:620px){.tm-grid{grid-template-columns:repeat(2,72vw);grid-auto-flow:column;grid-template-rows:repeat(3,minmax(0,auto));gap:2px 12px;overflow-x:auto;scrollbar-width:none;-webkit-overflow-scrolling:touch;overscroll-behavior-x:contain}.tm-grid::-webkit-scrollbar{display:none}.card-scroll{overflow-x:auto;scrollbar-width:none;-webkit-overflow-scrolling:touch;overscroll-behavior-x:contain}.card-scroll::-webkit-scrollbar{display:none}.card-scroll .artist-grid,.card-scroll .album-grid{grid-template-columns:none;grid-auto-flow:column;grid-auto-columns:120px;gap:12px}}.modal-backdrop{position:fixed;inset:0;background:rgba(0,0,0,.55);z-index:100;display:flex;align-items:center;justify-content:center;opacity:0;pointer-events:none;transition:opacity .15s}.modal-backdrop.show{opacity:1;pointer-events:auto}.modal{width:min(440px,92vw);background:var(--panel);border:1px solid var(--border);border-radius:16px;box-shadow:var(--shadow);transform:translateY(8px) scale(.98);transition:transform .15s;max-height:85vh;overflow-y:auto}.modal-backdrop.show .modal{transform:none}.modal-head{display:flex;align-items:center;justify-content:space-between;padding:16px 18px;border-bottom:1px solid var(--border)}.modal-title{color:var(--text);font-size:16px;font-weight:700}.beta-tag{display:inline-block;margin-left:8px;font-size:10px;font-weight:700;letter-spacing:.8px;text-transform:uppercase;color:var(--text-faint);border:1px solid var(--border);border-radius:20px;padding:2px 7px;vertical-align:2px}.modal-x{background:none;border:none;color:var(--text-faint);cursor:pointer;padding:4px;border-radius:8px}.modal-x:hover{color:var(--text)}.modal-x svg{width:18px;height:18px;fill:currentColor}.modal-body{padding:18px;line-height:1.6;color:var(--text-dim);font-size:14px}.modal-input{width:100%;background:var(--bg-2);border:1px solid var(--border);color:var(--text);padding:11px 14px;border-radius:10px;font-size:14px;outline:none;margin-top:12px}.modal-input:focus{border-color:var(--accent)}.modal-actions{display:flex;justify-content:flex-end;gap:10px;padding:0 18px 18px;flex-wrap:wrap}.pl-title{color:var(--text);font-size:26px;font-weight:800;word-break:break-word}#settingsBtn{display:none}.about-link{margin-top:10px;background:none;border:1px solid var(--border);color:var(--text-faint);border-radius:8px;padding:6px 12px;font-size:12px;cursor:pointer;display:inline-flex;align-items:center;gap:6px;font-family:inherit}.about-link:hover{color:var(--text);border-color:var(--accent-2)}.about-link.icon-btn{padding:0;height:40px;flex:1;justify-content:center;margin-top:0}.about-logo{display:flex;align-items:center;gap:12px;margin-bottom:12px}.about-logo>svg{width:40px;height:40px;fill:var(--accent)}.about-icon{width:44px;height:44px;border-radius:12px;overflow:hidden;flex-shrink:0;display:flex;align-items:center;justify-content:center}.about-icon img{width:44px;height:44px;object-fit:cover;display:block}.about-brand{font-size:20px;font-weight:800;color:var(--text)}.version{color:var(--text-faint);font-size:12px;font-weight:600;margin-left:5px}.about-sub{color:var(--text-faint);font-size:12px}.about-desc{color:var(--text);font-size:13.5px;line-height:1.6;margin-bottom:6px}.about-h{color:var(--accent-2);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin:12px 0 6px}.about-list{margin:2px 0 4px;padding-left:18px;color:var(--text);font-size:13.5px;line-height:1.75}.about-note{margin-top:14px;padding-top:12px;border-top:1px solid var(--border);color:var(--text-faint);font-size:12.5px}.about-cr{margin-top:8px;color:var(--text-faint);font-size:11.5px}.artist-name{color:var(--text);font-size:14px;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:118px}.artist-meta{color:var(--text-faint);font-size:12px}
.tabs{display:flex;gap:6px;margin-bottom:18px;flex-wrap:wrap}.tab{padding:8px 16px;border-radius:999px;background:var(--bg-2);border:1px solid var(--border);color:var(--text-dim);font-size:13px;font-weight:600;cursor:pointer;transition:background .12s,color .12s}.tab:hover{color:var(--text)}.tab.active{background:var(--accent);color:var(--on-accent);border-color:var(--accent)}
.azwrap{display:flex;align-items:flex-start;gap:12px}.azwrap>*:not(.azbar){flex:1;min-width:0}
.azbar{display:flex;flex-direction:column;flex-wrap:nowrap;gap:1px;position:sticky;top:4px;z-index:2;max-height:calc(100vh - 230px);overflow-y:auto;overscroll-behavior:contain;padding:2px 3px;margin-left:-3px;flex-shrink:0}
.azbar::-webkit-scrollbar{width:0}.azbar{scrollbar-width:none}
/* These four hide their scrollbar in WebKit only, so Firefox needs telling
too now that the root hands every scroller a visible one. */
.lyr-body,.crumbs,.tm-grid{scrollbar-width:none}
/* A TV is driven by focus, and only the A-Z letters had an outline, so on a
remote there was nothing on screen to show where you actually were. */
:focus-visible{outline:2px solid var(--accent);outline-offset:2px}input:focus-visible,textarea:focus-visible,select:focus-visible{outline:none}
.az{min-width:24px;padding:3px 4px;border-radius:6px;background:none;border:none;color:var(--text-faint);font-family:inherit;font-size:11px;font-weight:700;cursor:pointer;text-align:center;line-height:1.3;transition:background .12s,color .12s}.az:hover{background:var(--panel-hover);color:var(--accent)}.az:focus-visible{outline:2px solid var(--accent);outline-offset:1px}.az-item.az-hit{animation:azFlash 1.1s ease-out}
@keyframes azFlash{0%{box-shadow:0 0 0 3px var(--accent)}100%{box-shadow:0 0 0 3px transparent}}
.queue-list{margin-top:2px}.q-row{display:flex;align-items:center;gap:12px;padding:10px 12px;border-radius:10px;cursor:pointer;transition:background .12s}.q-row:hover{background:var(--panel-hover)}.q-row .q-idx{width:26px;text-align:center;color:var(--text-faint);font-size:12px;flex-shrink:0}.q-row .q-playing{display:none;width:22px;flex-shrink:0;color:var(--accent)}.q-row .q-info{flex:1;min-width:0}.q-row .q-title{color:var(--text);font-size:14px;font-weight:500;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.q-row .q-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.q-row.cur .q-idx{display:none}.q-row.cur .q-playing{display:block}.q-row.cur .q-title{color:var(--accent-2);font-weight:600}.q-row.cur .q-title{color:var(--accent-2);font-weight:600}.q-row.cur .q-artist{color:var(--text-dim)}.track-menu{position:fixed;z-index:400;min-width:210px;max-height:70vh;overflow-y:auto;background:var(--panel);border:1px solid var(--border);border-radius:12px;box-shadow:0 12px 32px rgba(0,0,0,.5);padding:6px}.track-menu .tm-item{display:flex;align-items:center;gap:10px;width:100%;background:none;border:none;color:var(--text);padding:9px 12px;font-size:13px;cursor:pointer;border-radius:8px;font-family:inherit;text-align:left}.track-menu .tm-item:hover{background:var(--panel-hover);color:var(--accent-2)}.track-menu .tm-item svg{width:16px;height:16px;fill:currentColor;flex-shrink:0}.track-menu .tm-sep{height:1px;background:var(--border);margin:5px 4px}.track-menu .tm-head{font-size:10px;text-transform:uppercase;letter-spacing:.8px;color:var(--text-faint);padding:7px 12px 3px}.np-actions{display:flex;align-items:center;justify-content:center;gap:10px;margin-top:12px;flex-wrap:wrap}.np-ibtn{display:inline-flex;align-items:center;justify-content:center;width:42px;height:42px;background:var(--panel);border:1px solid var(--border);color:var(--text-dim);border-radius:50%;cursor:pointer;font-family:inherit;padding:0;transition:color .12s,background .12s,border-color .12s}.np-ibtn:hover{color:var(--text);border-color:var(--accent-2)}.np-ibtn.active{color:var(--accent-2);border-color:var(--accent-2);background:rgba(var(--accent-rgb),.08)}.np-ibtn svg{width:20px;height:20px;fill:currentColor}#npFavBtn.active{color:var(--danger);border-color:var(--danger);background:rgba(244,63,94,.1)}
.big-player{display:flex;flex-direction:column;gap:20px;align-items:center;text-align:center;width:100%;padding-bottom:10px}.np-info{width:100%;max-width:680px;min-width:0;overflow:hidden}.np-cover-wrap{width:min(190px,46vw);aspect-ratio:1;border-radius:16px;background:linear-gradient(135deg,var(--bg-2),var(--panel));display:flex;align-items:center;justify-content:center;box-shadow:var(--shadow);overflow:hidden;border:1px solid var(--border)}.np-cover-wrap svg{width:64px;height:64px;fill:var(--text-faint)}.np-cover-wrap img{width:100%;height:100%;object-fit:cover}.np-title{color:var(--text);font-size:26px;font-weight:800;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.np-artist{color:var(--text-dim);font-size:15px;margin-top:4px;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.np-album{color:var(--text-faint);font-size:13px;margin-top:2px;cursor:pointer;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.np-album:hover{color:var(--text)}
.np-stage{position:relative;overflow:hidden;margin:-26px 0 0;padding:26px 28px;min-height:calc(100vh - 186px);display:flex;flex-direction:column;justify-content:center;background:var(--bg)}
.np-content{position:relative;z-index:1;display:flex;flex-direction:column}
.np-party-chip{display:inline-flex;align-items:center;gap:8px;background:rgba(0,0,0,.35);border:1px solid var(--border);color:var(--text);font-size:13px;font-weight:600;padding:7px 13px;border-radius:999px;cursor:default}
/* The Now Playing page has no heading, so its chip is pinned out of flow.
   Left in flow it would leave a 16px gap whenever the chip is hidden. */
.np-head{position:absolute;top:26px;left:28px;display:flex;align-items:center;gap:14px;z-index:2}
.np-party-chip .dot{width:8px;height:8px;border-radius:50%;background:#22c55e;box-shadow:0 0 0 0 rgba(var(--accent-rgb),.6);animation:nppulse 1.6s infinite}
.np-party-chip svg{width:16px;height:16px;fill:currentColor}
@keyframes nppulse{0%{box-shadow:0 0 0 0 rgba(var(--accent-rgb),.55)}70%{box-shadow:0 0 0 8px rgba(var(--accent-rgb),0)}100%{box-shadow:0 0 0 0 rgba(var(--accent-rgb),0)}}.marq{overflow:hidden;white-space:nowrap;min-width:0}.marq .m-wrap{display:inline-block;white-space:nowrap;animation:marq 14s linear infinite}.marq .m-text{display:inline-block;white-space:nowrap;padding-right:64px}@media(hover:hover){.marq:hover .m-wrap,.marq:focus-within .m-wrap{animation-play-state:paused}}@keyframes marq{0%{transform:translateX(0)}12%{transform:translateX(0)}88%{transform:translateX(-50%)}100%{transform:translateX(-50%)}}@media(prefers-reduced-motion:reduce){.marq .m-wrap{animation:none}}.np-lyrics-panel{width:min(680px,100%);max-height:0;overflow:hidden;transition:max-height .25s ease;background:var(--panel);border:1px solid var(--border);border-radius:14px;color:#d6d6e0;text-align:left;line-height:1.9;white-space:pre-wrap;font-size:15px}.np-lyrics-panel.open{max-height:46vh;padding:20px;overflow-y:auto}.np-lyrics-panel .lyr-line{color:#c9c9d4;padding:2px 0;transition:color .15s;white-space:normal}.np-lyrics-panel .lyr-line.active{color:var(--accent-2);font-weight:700}.lyr-note{color:var(--text-faint);font-size:11px;margin-top:10px;padding-top:8px;border-top:1px solid var(--border)}.lyr-full{position:fixed;inset:0;z-index:500;background:radial-gradient(1000px 500px at 20% -10%,rgba(var(--accent-rgb),.16),transparent 60%),radial-gradient(800px 500px at 100% 110%,rgba(var(--accent-2-rgb),.1),transparent 60%),var(--bg);display:flex;flex-direction:column;animation:lyrIn .25s ease}.lyr-head{display:flex;align-items:center;gap:14px;padding:16px 20px;border-bottom:1px solid var(--border);flex-shrink:0}.lyr-back{background:none;border:none;color:var(--text-dim);width:40px;height:40px;border-radius:50%;display:flex;align-items:center;justify-content:center;cursor:pointer;transition:color .12s,background .12s;flex-shrink:0}.lyr-back:hover{color:var(--text);background:var(--panel)}.lyr-back svg{width:22px;height:22px;fill:currentColor}.lyr-info{min-width:0;flex:1}.lyr-title{color:var(--text);font-size:18px;font-weight:800;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.lyr-artist{color:var(--text-dim);font-size:13px;margin-top:2px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.lyr-body{flex:1;min-height:0;overflow-y:auto;padding:40px 24px 60px;scrollbar-width:none;-ms-overflow-style:none}.lyr-body::-webkit-scrollbar{width:0;height:0}.lyr-body .np-lyrics-panel,.lyr-body .np-lyrics-panel.open{max-height:none;overflow:visible;background:none;border:none;border-radius:0;padding:0;transition:none;color:var(--text);line-height:2;font-size:22px;white-space:pre-wrap;width:100%;max-width:760px;margin:0 auto}.lyr-body .np-lyrics-panel .lyr-line{color:rgba(236,236,242,.3);padding:10px 0;font-weight:500;white-space:normal;transition:color .35s ease,transform .35s ease}.lyr-body .np-lyrics-panel .lyr-line.active{color:var(--text);font-weight:800;transform:scale(1.05)}.lyr-body .lyr-note{color:var(--text-faint);font-size:12px;text-align:center;border-top:none;padding-top:16px}.lyr-foot{display:flex;justify-content:center;align-items:center;padding:16px 0 30px;flex-shrink:0}.lyr-update{display:inline-flex;align-items:center;gap:6px;background:transparent;border:1px solid var(--border);color:var(--text-dim);padding:8px 14px;border-radius:999px;font-weight:600;font-size:12.5px;cursor:pointer;flex-shrink:0;transition:background .12s,color .12s,border-color .12s}.lyr-update:hover{background:var(--panel);color:var(--text);border-color:var(--accent)}.lyr-update:disabled{opacity:.6;cursor:default}@keyframes lyrIn{from{opacity:0;transform:translateY(10px)}to{opacity:1;transform:none}}.logbox{background:var(--bg-2);border:1px solid var(--border);border-radius:10px;padding:12px;max-height:50vh;overflow-y:auto;font-size:12px;line-height:1.5;font-family:Consolas,Menlo,monospace;color:var(--text-dim);white-space:pre-wrap;word-break:break-all}
.player{flex-shrink:0;min-height:0;border-top:1px solid var(--border);background:var(--player-bg);display:grid;grid-template-columns:minmax(0,1fr) minmax(340px,1.5fr) minmax(0,1fr);gap:18px;align-items:center;padding:13px 22px}.now-playing{display:flex;align-items:center;gap:13px;min-width:0}.player-cover-box{width:52px;height:52px;border-radius:10px;background:var(--bg-2);border:1px solid var(--border);display:flex;align-items:center;justify-content:center;flex-shrink:0;overflow:hidden}.player-cover-box .ph{width:25px;height:25px;fill:var(--text-faint)}.player-cover-box img{width:100%;height:100%;object-fit:cover;display:none}.now-playing-info{min-width:0;flex:1}.player-title{color:var(--text);font-weight:600;font-size:14px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;cursor:pointer}.player-title:hover{color:var(--accent)}.player-artist{color:var(--text-dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin-top:2px}.player-center{display:flex;flex-direction:column;align-items:center;gap:6px;width:100%;min-width:0}.controls{display:flex;align-items:center;gap:4px}.ctrl-btn{background:none;border:none;color:var(--text-dim);width:38px;height:38px;border-radius:50%;display:flex;align-items:center;justify-content:center;cursor:pointer;padding:0;transition:color .12s,background .12s}.ctrl-btn:hover{color:var(--text)}.ctrl-btn.active{color:var(--accent)}.ctrl-btn svg{width:20px;height:20px;fill:currentColor}.play-main{width:46px;height:46px;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:var(--on-accent);margin:0 6px;box-shadow:0 4px 16px rgba(var(--accent-rgb),.4)}.play-main:hover{filter:brightness(1.1);color:var(--on-accent);transform:scale(1.05)}.play-main svg{width:24px;height:24px;fill:currentColor}.progress-container{display:flex;align-items:center;gap:10px;width:100%;font-size:11px;color:var(--text-dim);font-variant-numeric:tabular-nums}.range{-webkit-appearance:none;appearance:none;flex:1;min-width:0;height:5px;border-radius:999px;background:linear-gradient(90deg,var(--accent) 0,var(--accent) var(--fill,0%),var(--border) var(--fill,0%));outline:none;cursor:pointer}.range::-webkit-slider-runnable-track{height:5px;border-radius:999px;background:transparent}.range::-webkit-slider-thumb{-webkit-appearance:none;width:13px;height:13px;border-radius:50%;background:var(--accent);border:0;margin-top:-4px;box-shadow:0 1px 4px rgba(0,0,0,.45);opacity:0;transition:opacity .12s}.range:hover::-webkit-slider-thumb,.range:focus-visible::-webkit-slider-thumb{opacity:1}.range::-moz-range-track{height:5px;border-radius:999px;background:transparent}.range::-moz-range-progress{height:5px;border-radius:999px;background:var(--accent)}.range::-moz-range-thumb{width:13px;height:13px;border-radius:50%;background:var(--accent);border:0;box-shadow:0 1px 4px rgba(0,0,0,.45);opacity:0}.range:hover::-moz-range-thumb,.range:focus-visible::-moz-range-thumb{opacity:1}.volume-wrap{display:flex;align-items:center;gap:10px;justify-content:flex-end;min-width:0}.volume-wrap .ctrl-btn{width:32px;height:32px;flex-shrink:0}#volSlider{max-width:112px}
.toast{position:fixed;top:18px;left:50%;transform:translate(-50%,-10px);background:var(--panel);color:var(--text);padding:11px 18px;border-radius:12px;font-size:13px;border:1px solid var(--border);box-shadow:var(--shadow);z-index:99;opacity:0;pointer-events:none;transition:opacity .18s,transform .18s;max-width:80vw}.toast.show{opacity:1;transform:translate(-50%,0)}
.top-btn{position:fixed;right:18px;bottom:96px;z-index:95;width:42px;height:42px;border-radius:50%;background:var(--panel);border:1px solid var(--border);color:var(--text);box-shadow:var(--shadow);display:flex;align-items:center;justify-content:center;cursor:pointer;padding:0;opacity:0;transform:translateY(10px) scale(.85);pointer-events:none;transition:opacity .22s ease,transform .22s ease}
.top-btn svg{width:20px;height:20px;fill:currentColor}
.top-btn.show{opacity:1;transform:none;pointer-events:auto}
.top-btn.show:active{transform:scale(.92)}
@media(prefers-reduced-motion:reduce){.top-btn{transition:none}}
.toast-line{margin-bottom:8px}.toast-actions{display:flex;gap:8px;justify-content:flex-end}.toast-btn{background:var(--accent);color:#fff;border:none;border-radius:8px;padding:5px 10px;font-size:12px;cursor:pointer}.toast.show .toast-btn{pointer-events:auto}.toast-btn.ghost{background:transparent;color:var(--text-dim);border:1px solid var(--border)}
.burger{display:none;background:none;border:1px solid var(--border);color:var(--text-dim);width:40px;height:40px;border-radius:10px;align-items:center;justify-content:center;cursor:pointer;flex-shrink:0;padding:0}.burger svg{width:22px;height:22px;fill:currentColor}.burger:hover{color:var(--text)}#drawerBackdrop{position:fixed;inset:0;background:rgba(0,0,0,.55);z-index:50;display:none}#drawerBackdrop.show{display:block}.drawer-close{display:none;background:none;border:none;color:var(--text-dim);padding:6px;border-radius:50%;cursor:pointer;margin-left:auto;flex-shrink:0}.drawer-close svg{width:20px;height:20px;fill:currentColor}.drawer-close:hover{color:var(--text)}.aa-block{margin-bottom:26px}.aa-head{display:flex;align-items:center;gap:14px;margin-bottom:8px;cursor:pointer;border-radius:10px;padding:6px 8px;transition:background .12s}.aa-head:hover{background:var(--panel-hover)}.aa-cover{width:56px;height:56px;border-radius:9px;object-fit:cover;background:var(--bg-2);flex-shrink:0}.aa-title{color:var(--text);font-size:15px;font-weight:700}.aa-meta{color:var(--text-faint);font-size:12px;margin-top:2px}
/* Artist labels are links. A label that replaces its parent's text also has to
   replace the parent's truncation, otherwise an inline span is clipped with no
   ellipsis at all and a long name just gets cut off. */
.artist-link{cursor:pointer;transition:color .12s}
.artist-link:hover{color:var(--accent);text-decoration:underline}
.art-clip,.track-artist{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:100%}
@media(max-width:860px){body{flex-direction:column}.sidebar{position:fixed;left:0;top:0;bottom:0;z-index:60;width:252px;height:100%;display:flex;flex-direction:column;padding:18px 12px 14px;transform:translateX(-105%);transition:transform .22s ease;box-shadow:var(--shadow);border-right:1px solid var(--border);overflow-y:auto}.sidebar.open{transform:none}.sidebar-foot{flex-shrink:0;padding-bottom:20px}.sidebar-foot .about-link{white-space:nowrap}.drawer-close{display:flex}.burger{display:flex}.topbar{padding:12px 16px;gap:10px}.search-wrap{max-width:none}.content{padding:14px}.album-header{flex-direction:column;align-items:flex-start;text-align:left}.album-cover-large{width:140px;height:140px}.plhead{flex-direction:column;align-items:flex-start}.player{grid-template-columns:minmax(0,1fr) auto;grid-template-rows:auto auto;gap:4px 16px;padding:11px 14px}.now-playing{grid-column:1;grid-row:1}.volume-wrap{grid-column:2;grid-row:1}.player-center{grid-column:1/-1;grid-row:2;width:100%}.track-table th:nth-child(4),.track-table td:nth-child(4){display:none}.album-grid{grid-template-columns:repeat(auto-fill,minmax(104px,1fr));gap:12px}.album-card{padding:8px}.album-card .album-name{font-size:13px}.album-card .album-artist{font-size:11px}.album-card .cover-play{display:none}.track-table{table-layout:fixed;width:100%}.track-table th:nth-child(2),.track-table td:nth-child(2){overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-table th:nth-child(3),.track-table td:nth-child(3){width:34%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.track-table th:nth-child(5),.track-table td:nth-child(5){width:76px}}
@media(max-width:480px){.track-table th:nth-child(4),.track-table td:nth-child(4){display:none}.album-grid{grid-template-columns:repeat(2,1fr)}.np-cover-wrap{width:min(240px,56vw)}}
@media(max-width:640px){.q-idx{display:none}.view-header{gap:10px}.album-info{display:flex;flex-direction:column;align-items:stretch;gap:8px}.pl-actions{display:flex;flex-wrap:wrap;align-items:center;gap:10px}.album-header{padding:16px;gap:14px}.album-cover-large{width:96px;height:96px}.album-info h1{font-size:20px}.album-grid{grid-template-columns:repeat(auto-fill,minmax(84px,1fr));gap:8px}.album-card{padding:5px}.album-card .album-name{font-size:11px}.album-card .album-artist{font-size:10px}.volume-wrap{display:none}.track-table thead{display:none}.track-table tr{display:grid;grid-template-columns:44px minmax(0,1fr) auto;gap:0 8px;align-items:center;border-bottom:1px solid var(--border)}.track-table td{border-bottom:none;padding:0}.track-table .idx-cell{grid-column:1;grid-row:1/3;display:flex;align-items:center;justify-content:center;color:var(--text-faint);font-size:13px;position:relative}.track-table .track-title{grid-column:2;grid-row:1;width:auto;min-width:0;font-size:14px;font-weight:500;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:9px 0 2px}.track-table td:nth-child(3){grid-column:2;grid-row:2;width:auto;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:0 0 9px;font-size:12px;color:var(--text-dim)}.track-table .acts-cell{grid-column:3;grid-row:1/3;display:flex;align-items:center;justify-content:flex-end;gap:2px;padding:0 4px}.track-table .track-row.playing .row-play,.track-table .track-row.playing:hover .row-play{display:none}.track-table .track-row.playing .row-playing,.track-table .track-row.playing:hover .row-playing{display:inline-flex}}
.spin{width:24px;height:24px;border-radius:50%;border:3px solid rgba(255,255,255,.35);border-top-color:#fff;animation:ospin .8s linear infinite;display:block}.spinner-sm{width:15px;height:15px;border-radius:50%;border:2px solid color-mix(in srgb,var(--accent) 30%,transparent);border-top-color:var(--accent);animation:ospin .8s linear infinite;display:inline-block;vertical-align:-2px;margin-right:6px}.btn-danger.busy,.btn-ghost.busy,.btn-play.busy{opacity:.7;pointer-events:none}.folder-nav{display:flex;align-items:center;gap:10px;margin-bottom:16px;flex-wrap:wrap}.btn-back{flex-shrink:0}.crumbs{display:flex;flex:1;min-width:0;gap:8px;overflow-x:auto;scrollbar-width:none;padding:3px 0}.crumbs::-webkit-scrollbar{display:none}.crumbs .chip{flex-shrink:0;white-space:nowrap}.folder-nav .view-actions{margin-left:auto;flex-shrink:0}
@media(max-width:640px){.folder-nav .view-actions{width:100%;justify-content:flex-end}.album-info{align-items:flex-start}.album-info .btn-play{align-self:flex-start;max-width:100%}.album-header .btn-play{white-space:normal;text-align:center;line-height:1.3}
/* Folders get the same treatment albums already had: 150px was fine on a desk
   and far too wide for a phone, where it left room for exactly one card per
   row. Three across is what the grid has always shown on a small screen. */
.folder-grid{grid-template-columns:repeat(auto-fill,minmax(96px,1fr));gap:10px}.folder-card{padding:10px;gap:4px}.folder-ic{width:36px;height:36px;border-radius:9px}.folder-ic svg{width:19px;height:19px}.folder-name{font-size:13px}
/* The A-Z rail stays a vertical rail down the left-hand side, on a phone as
   much as on a desk, so nothing here turns it on its side. What changes is how
   much of the row it is allowed to take: a phone cannot spare the padding and
   the 12px gap a desktop can, and that was the difference between three folders
   across and one. Narrow letters and a tighter gap hand the width back. */
.azwrap{gap:6px}.azbar{gap:0;padding:1px 2px;margin-left:-2px}.az{min-width:18px;padding:2px 3px;font-size:10px;border-radius:5px}}
.party-status{display:flex;align-items:center;gap:9px;color:var(--accent-2);font-weight:700;font-size:14px;margin-bottom:10px}.party-status::before{content:"";width:9px;height:9px;border-radius:50%;background:var(--accent-2);animation:ppulse 1.6s infinite}.party-song{color:var(--text);font-size:14px;margin-bottom:8px;line-height:1.5}.party-hint{color:var(--text-faint);font-size:12px;line-height:1.5;margin:2px 0}.party-hint strong{color:var(--text-dim)}.ctrl-btn:disabled,.range:disabled{opacity:.4;pointer-events:none}@keyframes ppulse{0%{box-shadow:0 0 0 0 rgba(var(--accent-rgb),.45)}70%{box-shadow:0 0 0 6px rgba(var(--accent-rgb),0)}100%{box-shadow:0 0 0 0 rgba(var(--accent-rgb),0)}}.accent-swatch{width:26px;height:26px;border-radius:50%;border:2px solid transparent;cursor:pointer;padding:0;box-shadow:inset 0 0 0 1px rgba(255,255,255,.14)}.accent-swatch.sel{border-color:var(--text)}.party-view{display:grid;grid-template-columns:minmax(280px,420px) minmax(0,1fr);align-items:start;gap:14px}.party-col{display:flex;flex-direction:column;gap:14px;min-width:0}.party-card{background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:16px}.party-card-head{display:flex;align-items:center;justify-content:space-between;gap:10px;margin-bottom:10px}.party-card-title{display:inline-flex;align-items:center;gap:8px;color:var(--text);font-weight:700;font-size:14px}.party-card-title svg{width:17px;height:17px;fill:var(--accent-2)}.party-lead{color:var(--text);font-size:14px;line-height:1.6;margin-bottom:8px}.party-cta{margin-top:12px;display:flex;gap:10px;flex-wrap:wrap}.btn-sm{padding:7px 12px;font-size:13px}.party-empty{color:var(--text-faint);font-size:13px;line-height:1.5;padding:6px 0}.party-req-list{display:flex;flex-direction:column;gap:8px}.party-req{display:flex;align-items:center;gap:10px;background:var(--bg-2);border:1px solid var(--border);border-radius:11px;padding:8px 10px}.party-req-vote{display:flex;flex-direction:column;align-items:center;gap:1px;background:none;border:1px solid var(--border);border-radius:9px;color:var(--text-dim);cursor:pointer;padding:4px 8px;font-family:inherit;font-size:11px;font-weight:700;flex-shrink:0;line-height:1}.party-req-vote svg{width:15px;height:15px;fill:currentColor}.party-req-vote.on{color:var(--accent-2);border-color:var(--accent-2)}.party-req-meta{flex:1;min-width:0}.party-req-title{color:var(--text);font-size:13.5px;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.party-req-sub{color:var(--text-faint);font-size:11.5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.party-req-actions{display:flex;gap:6px;flex-shrink:0}.party-req-play{background:none;border:1px solid var(--border);border-radius:9px;color:var(--accent-2);cursor:pointer;padding:5px;line-height:0}.party-req-play svg{width:16px;height:16px;fill:currentColor}.party-req-x{background:none;border:1px solid var(--border);border-radius:9px;color:var(--text-faint);cursor:pointer;padding:5px;line-height:0}.party-req-x svg{width:16px;height:16px;fill:currentColor}.party-req-x:hover{color:var(--text)}.party-req-result{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:9px 10px;border-radius:10px;cursor:pointer}.party-req-result:hover{background:var(--panel-hover)}.party-req-result-meta{min-width:0}.party-req-result-title{color:var(--text);font-size:13.5px;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.party-req-result-artist{color:var(--text-faint);font-size:12px}.party-req-result-add{color:var(--accent-2);display:inline-flex;flex-shrink:0}.party-req-result-add svg{width:17px;height:17px;fill:currentColor}.party-req-results{margin-top:10px;max-height:46vh;overflow-y:auto}.party-chat-card{display:flex;flex-direction:column;height:calc(100vh - 184px);min-height:300px}.party-chat-list{display:flex;flex-direction:column;gap:8px;flex:1 1 auto;min-height:0;overflow-y:auto;padding-right:2px}.party-msg{background:var(--bg-2);border:1px solid var(--border);border-radius:11px;padding:7px 10px;max-width:88%;align-self:flex-start}.party-msg.mine{align-self:flex-end;background:linear-gradient(135deg,var(--accent),var(--accent-2));border-color:transparent}.party-msg.mine .party-msg-who,.party-msg.mine .party-msg-text{color:var(--on-accent)}.party-msg.mine .party-msg-time{color:var(--on-accent);opacity:.8}.party-msg-head{display:flex;align-items:baseline;gap:8px;margin-bottom:2px}.party-msg-who{color:var(--accent-2);font-size:11.5px;font-weight:700}.party-msg-time{color:var(--text-faint);font-size:10.5px}.party-msg-text{color:var(--text);font-size:13.5px;line-height:1.45;word-break:break-word;white-space:pre-wrap}.party-chat-compose{display:flex;align-items:center;gap:8px;margin-top:10px;flex:0 0 auto}.party-chat-compose .modal-input{margin-top:0;flex:1;min-width:0}.party-emoji-btn{background:var(--bg-2);border:1px solid var(--border);border-radius:10px;font-size:18px;line-height:1;cursor:pointer;padding:8px 10px;flex-shrink:0}.party-emoji-btn:hover{border-color:var(--accent-2)}.party-emoji-picker{display:none;margin-top:10px;border:1px solid var(--border);border-radius:12px;background:var(--bg-2);padding:10px;flex:0 0 auto}.party-emoji-picker.show{display:block}.party-emoji-cats{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px}.party-emoji-cat{background:none;border:1px solid transparent;color:var(--text-faint);cursor:pointer;font-family:inherit;font-size:11.5px;font-weight:600;padding:3px 8px;border-radius:20px}.party-emoji-cat.active{color:var(--text);border-color:var(--border)}.party-emoji-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(34px,1fr));gap:2px;max-height:180px;overflow-y:auto}.party-emoji{background:none;border:none;cursor:pointer;font-size:20px;line-height:1;padding:5px;border-radius:8px}.party-emoji:hover{background:var(--panel-hover)}@media(max-width:900px){.party-view{grid-template-columns:minmax(0,1fr);gap:12px;width:100%}.party-card{padding:14px;max-width:100%}.party-chat-card{height:auto;min-height:0}.party-chat-list{flex:0 0 auto;max-height:44vh}}
@media(max-width:480px){.party-view{gap:10px}.party-card{padding:12px}.party-msg{max-width:92%}}
.party-reply-bar{display:flex;align-items:center;gap:8px;background:var(--bg-2);border:1px solid var(--border);border-radius:10px;padding:7px 10px;margin-bottom:8px;font-size:12.5px;color:var(--text-dim);flex:0 0 auto}
.party-reply-bar span{flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.party-reply-cancel{background:none;border:none;color:var(--text-faint);cursor:pointer;font-size:16px;line-height:1;padding:2px 6px;flex-shrink:0}
.party-msg-rbtn{margin-left:auto;background:none;border:none;color:var(--text-faint);cursor:pointer;padding:0;line-height:1;opacity:0}
.party-msg-rbtn svg{width:12px;height:12px;fill:currentColor}
.party-msg:hover .party-msg-rbtn{opacity:1}
.party-msg.mine .party-msg-rbtn{color:var(--on-accent)}
@media(pointer:coarse){.party-msg-rbtn{opacity:1}}
.party-msg.flash{box-shadow:0 0 0 2px var(--accent-2)}
.party-msg-reply{display:flex;gap:6px;align-items:baseline;background:rgba(var(--accent-rgb),.08);border-left:2px solid var(--accent-2);border-radius:6px;padding:4px 7px;margin-bottom:4px;font-size:11.5px;max-width:100%;overflow:hidden;white-space:nowrap;text-overflow:ellipsis;cursor:pointer}
.party-msg-reply-who{color:var(--accent-2);font-weight:700;flex-shrink:0}
.party-msg-reply-text{color:var(--text-faint);overflow:hidden;text-overflow:ellipsis}
.party-msg.mine .party-msg-reply{background:rgba(0,0,0,.14);border-left-color:var(--on-accent)}
.party-msg.mine .party-msg-reply-who{color:var(--on-accent)}
.party-msg.mine .party-msg-reply-text{color:var(--on-accent);opacity:.85}
.party-msg-foot{display:flex;align-items:center;gap:6px;margin-top:5px;flex-wrap:wrap}
.party-msg-rbtn.party-reacta{font-size:13px;margin-left:0;padding:0 1px}
.party-msg-rbtn.party-reacta:hover{opacity:1}
.party-react{display:inline-flex;align-items:center;gap:4px;background:var(--bg-2);border:1px solid var(--border);border-radius:99px;color:var(--text-dim);cursor:pointer;padding:2px 8px;font-size:12px;line-height:1;font-family:inherit}
.party-react i{font-style:normal;font-size:11px;font-weight:700}
.party-react.on{color:var(--accent-2);border-color:var(--accent-2);background:rgba(var(--accent-rgb),.12)}
.party-msg.mine .party-react{background:rgba(0,0,0,.14);border-color:rgba(var(--accent-rgb),.4);color:var(--on-accent)}
.party-msg.mine .party-react.on{background:rgba(0,0,0,.22);border-color:var(--on-accent)}
.party-react-pop{position:fixed;z-index:90;display:none;background:var(--panel);border:1px solid var(--border);border-radius:12px;padding:6px;box-shadow:var(--shadow);width:188px;grid-template-columns:repeat(4,1fr);gap:2px}
.party-react-pop.show{display:grid}
.party-react-e{background:none;border:none;border-radius:9px;font-size:20px;cursor:pointer;padding:4px;line-height:1}
.party-react-e:hover{background:var(--panel-hover)}
.pl-badge{display:inline-block;font-size:10px;font-weight:700;letter-spacing:.4px;text-transform:uppercase;padding:2px 6px;border-radius:99px;background:var(--panel-hover);color:var(--text-dim);border:1px solid var(--border);vertical-align:middle;margin-left:4px;line-height:1.3}
.pl-badge-collab{color:var(--accent-2);border-color:var(--accent-2);background:rgba(var(--accent-rgb),.12)}
.pl-badge-private{color:var(--text-faint)}
.pl-owner{color:var(--text-faint);font-size:11px}
.listen-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(232px,1fr));gap:14px;align-items:start}
.listen-card{align-self:start;background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:14px;transition:background .15s}
.listen-card:hover{background:var(--panel-hover)}
.listen-card.mine{border-color:var(--accent-2);background:linear-gradient(135deg,rgba(var(--accent-rgb),.16),rgba(var(--accent-rgb),.03) 62%),var(--panel)}
.listen-card.mine:hover{background:linear-gradient(135deg,rgba(var(--accent-rgb),.20),rgba(var(--accent-rgb),.05) 62%),var(--panel-hover)}
.listen-cols{display:grid;grid-template-columns:minmax(0,1fr);gap:18px;align-items:start}
@media(min-width:900px){.listen-cols.has-me{grid-template-columns:minmax(240px,300px) minmax(0,1fr)}}
.listen-top{display:flex;align-items:center;gap:10px;margin-bottom:10px}
.listen-face{width:38px;height:38px;border-radius:50%;display:flex;align-items:center;justify-content:center;color:#fff;font-weight:800;font-size:15px;flex-shrink:0}
.listen-who{min-width:0;flex:1}
.listen-name{color:var(--text);font-weight:700;font-size:14px;display:flex;align-items:center;gap:6px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.listen-status{display:flex;align-items:center;gap:5px;color:var(--text-faint);font-size:11.5px;margin-top:2px}
.listen-dot{width:8px;height:8px;border-radius:50%;background:#71717a;flex-shrink:0}
.listen-dot.on{background:var(--accent-2);box-shadow:0 0 0 3px rgba(var(--accent-rgb),.18)}
.listen-track{display:flex;align-items:center;gap:10px;padding:8px 9px;border-radius:10px;background:var(--bg-2);border:1px solid var(--border)}
.listen-track-art{position:relative;width:40px;height:40px;border-radius:8px;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:flex;align-items:center;justify-content:center;color:var(--on-accent);flex-shrink:0;overflow:hidden}
.listen-track-art svg{width:18px;height:18px;fill:currentColor}
.listen-track-art img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;z-index:1}
.listen-track-info{min-width:0;flex:1}
.listen-song{color:var(--text);font-size:13px;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.listen-artist{color:var(--text-dim);font-size:11.5px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin-top:1px}
.listen-foot{display:flex;align-items:center;justify-content:space-between;gap:8px;margin-top:10px;flex-wrap:wrap}
.listen-tag{display:inline-flex;align-items:center;gap:5px;font-size:11px;color:var(--accent-2);background:rgba(var(--accent-rgb),.12);border-radius:99px;padding:3px 9px;white-space:nowrap;min-width:0;max-width:100%}
.listen-tag.dim{color:var(--text-faint);background:var(--bg-2)}
.listen-btns{display:flex;align-items:center;gap:6px;margin-left:auto;flex-shrink:0}
.listen-btn{display:inline-flex;align-items:center;gap:5px;border:1px solid var(--border);background:var(--panel);color:var(--text-dim);border-radius:99px;padding:5px 11px;font-size:12px;font-family:inherit;cursor:pointer;transition:background .15s,color .15s,border-color .15s}
.listen-btn:hover{color:var(--text);border-color:var(--accent-2)}
.listen-btn svg{width:14px;height:14px;fill:currentColor}
.listen-btn.liked{color:var(--accent-2);border-color:var(--accent-2);background:rgba(var(--accent-rgb),.12)}
.listen-sub{display:flex;align-items:center;gap:7px;color:var(--text-dim);font-size:12.5px;font-weight:700;text-transform:uppercase;letter-spacing:.04em;margin:18px 0 10px}
.listen-sub svg{width:15px;height:15px;fill:var(--accent-2)}
.listen-grid+.listen-sub{margin-top:22px}
.listen-meta{color:var(--text-faint);font-size:11px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin-top:2px}
.listen-hide{margin-left:auto;flex-shrink:0;display:inline-flex;align-items:center;justify-content:center;width:26px;height:26px;border:1px solid var(--border);background:transparent;color:var(--text-faint);border-radius:8px;cursor:pointer;padding:0}
.listen-hide:hover{color:var(--text);border-color:var(--accent-2)}
.listen-hide svg{width:13px;height:13px;fill:currentColor}
.listen-reacts{display:flex;align-items:center;gap:6px;margin-top:10px}
.listen-react{display:inline-flex;align-items:center;gap:4px;border:1px solid var(--border);background:var(--bg-2);border-radius:99px;padding:3px 9px;font-size:13px;line-height:1;font-family:inherit;cursor:pointer;color:var(--text-dim);transition:background .15s,border-color .15s,transform .1s}
.listen-react:hover{border-color:var(--accent-2);transform:translateY(-1px)}
.listen-react span{font-size:11.5px;color:var(--text-faint);font-weight:700}
.listen-react.mine{border-color:var(--accent-2);background:rgba(var(--accent-rgb),.14)}
.listen-react.mine span{color:var(--accent-2)}
.listen-react-add{display:inline-flex;align-items:center;justify-content:center;width:28px;height:28px;border:1px dashed var(--border);background:transparent;color:var(--text-faint);border-radius:99px;cursor:pointer;padding:0;transition:border-color .15s,color .15s,background .15s}
.listen-react-add:hover{border-color:var(--accent-2);color:var(--accent-2)}
.listen-react-add.on{border-style:solid;background:rgba(var(--accent-rgb),.12);border-color:var(--accent-2);color:var(--accent-2)}
.listen-react-add svg{width:14px;height:14px;fill:currentColor}
.listen-react-pick{display:flex;flex-wrap:wrap;gap:6px;margin-top:8px}
.listen-react-pick .listen-react{font-size:16px;padding:4px 9px}
.listen-toggle{display:inline-flex;align-items:center;gap:6px}
.np-listen-badge{display:inline-flex;align-items:center;gap:6px;margin-top:12px;padding:6px 13px;border-radius:99px;background:rgba(var(--accent-rgb),.13);color:var(--accent-2);font-size:12.5px;font-weight:700;border:1px solid rgba(var(--accent-rgb),.3)}
.np-listen-badge svg{width:14px;height:14px;fill:currentColor}
select.modal-input{appearance:none;-webkit-appearance:none;cursor:pointer;background:var(--panel);color:var(--text)}
</style>
</head>
<body>
<div class="sidebar" id="sidebarEl">
<div class="brand"><span class="brand-logo"><img src="/favicon.ico" alt="Audiocove" draggable="false"></span><span id="brandName">Audiocove</span><button class="drawer-close" id="drawerCloseBtn" onclick="closeDrawer()" title="Close menu" aria-label="Close menu"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button></div>
<button class="acct-chip" id="accountBtn" onclick="acctOpenDialog('login')" title="Account" aria-label="Account"><span class="acct-av" id="acctAvatar">G</span><span class="acct-meta"><span class="acct-name" id="acctName">Guest</span><span class="acct-sub" id="acctSub">Tap to sign in</span></span></button>
<div class="nav-label">Browse</div>
<div class="nav-item active" id="nav-home" onclick="navigate('home')"><svg viewBox="0 0 24 24"><path d="M10 20v-6h4v6h5v-8h3L12 3 2 12h3v8z"/></svg>Home</div>
<div class="nav-item" id="nav-songs" onclick="navigate('songs')"><svg viewBox="0 0 24 24"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg>Songs</div>
<div class="nav-item" id="nav-albums" onclick="navigate('albums')"><svg viewBox="0 0 24 24"><path d="M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm0 16a6 6 0 1 1 0-12 6 6 0 0 1 0 12zm0-5.5A1.5 1.5 0 1 1 12 11a1.5 1.5 0 0 1 0 1.5z"/></svg>Albums</div>
<div class="nav-item" id="nav-artists" onclick="navigate('artists')"><svg viewBox="0 0 24 24"><path d="M12 12a4 4 0 1 0-4-4 4 4 0 0 0 4 4zm0 2c-2.67 0-8 1.34-8 4v2h16v-2c0-2.66-5.33-4-8-4z"/></svg>Artists</div>
<div class="nav-item" id="nav-folders" onclick="navigate('folders')"><svg viewBox="0 0 24 24"><path d="M10 4H4c-1.1 0-2 .9-2 2v12c0 1.1.9 2 2 2h16c1.1 0 2-.9 2-2V8c0-1.1-.9-2-2-2h-8l-2-2z"/></svg>Folders</div>
<div class="nav-item" id="nav-genres" onclick="navigate('genres')"><svg viewBox="0 0 24 24"><path d="M17.63 5.84C17.27 5.33 16.67 5 16 5L5 5.01C3.9 5.01 3 5.9 3 7v10c0 1.1.9 2 2 2h12c.67 0 1.3-.33 1.63-.84L22 12l-4.37-6.16z"/></svg>Genres</div>
<div class="nav-label">Play</div>
<div class="nav-item" id="nav-nowplaying" onclick="navigate('nowplaying')"><svg viewBox="0 0 24 24"><path d="M10 20h4V4h-4v16zm-6 0h4v-8H4v8zm16-12v12h4V8h-4z"/></svg>Now playing</div>
<div class="nav-item" id="nav-queue" onclick="navigate('queue')"><svg viewBox="0 0 24 24"><path d="M3 15h18v-2H3v2zm0-4h18V9H3v2zm0-6v2h18V5H3zm0 12h18v-2H3v2z"/></svg>Queue</div>
  <div class="nav-item" id="nav-party" onclick="navigate('party')"><svg viewBox="0 0 24 24"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg>Listen party</div>
<div class="nav-item" id="nav-listening" onclick="navigate('listening')"><svg viewBox="0 0 24 24"><path d="M4 11c5 0 9 4 9 9h-2c0-3.87-3.13-7-7-7v-2zm0-5c7.73 0 14 6.27 14 14h-2c0-6.63-5.37-12-12-12v-2zm2 9a3 3 0 0 1 3 3H6v-3z"/></svg>Listening</div>
<div class="nav-label">Library</div>
<div class="nav-item" id="nav-favorites" onclick="navigate('favorites')"><svg viewBox="0 0 24 24"><path d="M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z"/></svg>Favorites</div>
<div class="nav-item" id="nav-playlists" onclick="navigate('playlists')"><svg viewBox="0 0 24 24"><path d="M3 13h2v-2H3v2zm0 4h2v-2H3v2zm0-8h2V7H3v2zm4 4h14v-2H7v2zm0 4h14v-2H7v2zM7 7v2h14V7H7z"/></svg>Playlists</div>
<div class="nav-item" id="nav-recent" onclick="navigate('recent')"><svg viewBox="0 0 24 24"><path d="M13 3a9 9 0 0 0-9 9H1l3.89 3.89.07.14L9 12H6a7 7 0 1 1 2.05 4.95l-1.42 1.42A9 9 0 1 0 13 3zm-1 5v5l4.28 2.54.72-1.21-3.5-2.08V8H12z"/></svg>Recently played</div>
<div class="nav-item" id="nav-mixes" onclick="navigate('mixes')"><svg viewBox="0 0 24 24"><path d="M12 17.27 18.18 21l-1.64-7.03L22 9.24l-7.19-.61L12 2 9.19 8.63 2 9.24l5.46 4.73L5.82 21 12 17.27z"/></svg>Mixes</div>
<div class="nav-item" id="nav-refreshlibrary" style="display:none" onclick="openLibraryRefresh()"><svg viewBox="0 0 24 24"><path d="M17.65 6.35A7.96 7.96 0 0 0 12 4a8 8 0 1 0 7.73 10h-2.08A6 6 0 1 1 12 6c1.66 0 3.14.69 4.22 1.78L13 11h7V4l-2.35 2.35z"/></svg>Refresh library</div>
<div class="sidebar-foot"><div><span id="footTag">Connecting to the server...</span><br><span id="footName"></span></div><div style="display:flex;gap:8px;margin-top:10px"><button class="about-link icon-btn" id="helpBtn" onclick="window.open('/help','_blank','noopener')" title="Help" aria-label="Help"><svg class="ic" viewBox="0 0 24 24"><path d="M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm1 16h-2v-2h2v2zm1.07-7.75l-.9.92C12.45 11.9 12 12.5 12 14h-2v-.5c0-1.1.45-2.1 1.17-2.83l1.24-1.26c.37-.36.59-.86.59-1.41 0-1.1-.9-2-2-2s-2 .9-2 2H8c0-2.21 1.79-4 4-4s4 1.79 4 4c0 .88-.36 1.68-.93 2.25z"/></svg></button><button class="about-link icon-btn" id="aboutBtn" onclick="aboutApp()" title="About Audiocove" aria-label="About Audiocove"><svg class="ic" viewBox="0 0 24 24"><path d="M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm1 15h-2v-6h2v6zm0-8h-2V7h2v2z"/></svg></button><button class="about-link icon-btn" id="colorBtn" onclick="openThemeColor()" title="Theme color" aria-label="Theme color"><svg class="ic" viewBox="0 0 24 24"><path d="M12 3c-4.97 0-9 4.03-9 9s4.03 9 9 9c.83 0 1.5-.67 1.5-1.5 0-.39-.15-.74-.39-1.01-.23-.26-.38-.61-.38-.99 0-.83.67-1.5 1.5-1.5H16c2.76 0 5-2.24 5-5 0-4.42-4.03-8-9-8zm-5.5 9c-.83 0-1.5-.67-1.5-1.5S5.67 9 6.5 9 8 9.67 8 10.5 7.33 12 6.5 12zm3-4C8.67 8 8 7.33 8 6.5S8.67 5 9.5 5s1.5.67 1.5 1.5S10.33 8 9.5 8zm5 0c-.83 0-1.5-.67-1.5-1.5S13.67 5 14.5 5s1.5.67 1.5 1.5S15.33 8 14.5 8zm3 4c-.83 0-1.5-.67-1.5-1.5S16.67 9 17.5 9s1.5.67 1.5 1.5-.67 1.5-1.5 1.5z"/></svg></button><button class="about-link icon-btn" id="themeBtn" title="Switch theme" aria-label="Switch theme"></button></div></div>
</div>
<div class="layout">
<header class="topbar">
<button class="burger" id="burgerBtn" onclick="toggleDrawer()" title="Menu" aria-label="Menu"><svg viewBox="0 0 24 24"><path d="M3 18h18v-2H3v2zm0-5h18v-2H3v2zm0-7v2h18V6H3z"/></svg></button>
<div class="search-wrap"><svg viewBox="0 0 24 24"><path d="M9.5 3a6.5 6.5 0 1 0 4.06 11.58l4.43 4.43 1.41-1.41-4.43-4.43A6.5 6.5 0 0 0 9.5 3zm0 2a4.5 4.5 0 1 1 0 9 4.5 4.5 0 0 1 0-9z"/></svg><input type="text" id="searchInput" class="search-bar" placeholder="Search tracks, artists, albums" autocomplete="off" oninput="onSearchInput()" onfocus="onSearchFocus()" onblur="onSearchBlur()" onkeydown="if(event.key==='Enter'){submitSearch();return false}if(event.key==='Escape'){hideSearchHistory();return false}"><button type="button" class="search-clear" id="searchClear" aria-label="Clear search" title="Clear search" onclick="clearSearch()"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button><div class="search-history" id="searchHistory"></div></div>
<div class="ctrl-btn" id="connCount" title="Connected devices" aria-label="Connected devices" style="cursor:default;width:auto;border-radius:24px;display:none;padding:0 10px;gap:6px"><svg style="width:18px;height:18px;fill:currentColor" viewBox="0 0 24 24"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg><span id="connCountNum">0</span></div>
<button class="ctrl-btn" id="settingsBtn" title="Settings" aria-label="Settings" style="display:none"><svg viewBox="0 0 24 24"><path d="M19.14 12.94c.04-.3.06-.61.06-.94 0-.32-.02-.64-.07-.94l2.03-1.58a.49.49 0 0 0 .12-.61l-1.92-3.32a.488.488 0 0 0-.59-.22l-2.39.96c-.5-.38-1.03-.7-1.62-.94l-.36-2.54a.484.484 0 0 0-.48-.41h-3.84c-.24 0-.43.17-.47.41l-.36 2.54c-.59.24-1.13.57-1.62.94l-2.39-.96c-.22-.08-.47 0-.59.22L2.74 8.87c-.12.21-.08.47.12.61l2.03 1.58c-.05.3-.09.63-.09.94s.02.64.07.94l-2.03 1.58a.49.49 0 0 0-.12.61l1.92 3.32c.12.22.37.29.59.22l2.39-.96c.5.38 1.03.7 1.62.94l.36 2.54c.05.24.24.41.48.41h3.84c.24 0 .44-.17.47-.41l.36-2.54c.59-.24 1.13-.56 1.62-.94l2.39.96c.22.08.47 0 .59-.22l1.92-3.32c.12-.22.07-.47-.12-.61l-2.01-1.58zM12 15.6A3.61 3.61 0 0 1 8.4 12c0-1.98 1.62-3.6 3.6-3.6s3.6 1.62 3.6 3.6-1.62 3.6-3.6 3.6z"/></svg></button>
</header>
<main class="content" id="mainContent"></main>
<footer class="player">
<div class="now-playing">
<div class="player-cover-box" title="Open Now Playing" onclick="navigate('nowplaying')"><svg class="ph" id="defaultIcon" viewBox="0 0 24 24"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg><img id="playerCover" src="" alt="Artwork"></div>
<div class="now-playing-info"><div class="player-title" id="playerTitle" title="Open Now Playing" onclick="navigate('nowplaying')">Not playing</div><div class="player-artist artist-link" id="playerArtist" title="Go to artist">Select a track to begin</div></div>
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
<div id="toast" class="toast"></div><button id="topBtn" class="top-btn" title="Back to top" aria-label="Back to top"><svg viewBox="0 0 24 24"><path d="M4 12l1.41 1.41L11 7.83V20h2V7.83l5.58 5.59L20 12l-8-8-8 8z"/></svg></button><audio id="audio"></audio>
<script>
var tracks=[],queue=[],queuePos=-1,queueSrc=null,currentTrackIndex=-1,loopMode=0,isSeeking=false,favorites={},playlists=[],stats={plays:{},recent:[]},recentTab='songs',favTab='songs',currentView='home',currentParam=null,libRev=0,syncSeen=false,newsRev=0,audio=document.getElementById('audio'),historyOK=!!(window.history&&window.history.pushState),lastVolume=1,queueShuffled=false,origQueue=[],shuffleBtnId='shuffleBtn',sleepTimerId=null,sleepDeadline=0,sleepAtEnd=false,sleepMinutes=0;
function svg(name){var p={home:'M10 20v-6h4v6h5v-8h3L12 3 2 12h3v8z',rss:'M4 11c5 0 9 4 9 9h-2c0-3.87-3.13-7-7-7v-2zm0-5c7.73 0 14 6.27 14 14h-2c0-6.63-5.37-12-12-12v-2zm2 9a3 3 0 0 1 3 3H6v-3z',reply:'M10 9V5l-7 7 7 7v-4.1c5 0 8.5 1.6 11 5.1-1-5-4-10-11-11z',note:'M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z',album:'M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm0 16a6 6 0 1 1 0-12 6 6 0 0 1 0 12zm0-5.5A1.5 1.5 0 1 1 12 11a1.5 1.5 0 0 1 0 1.5z',person:'M12 12a4 4 0 1 0-4-4 4 4 0 0 0 4 4zm0 2c-2.67 0-8 1.34-8 4v2h16v-2c0-2.66-5.33-4-8-4z',users:'M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5c-1.66 0-3 1.34-3 3s1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5C6.34 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z',heart:'M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z',heartOutline:'M16.5 3c-1.74 0-3.41.81-4.5 2.09C10.91 3.81 9.24 3 7.5 3 4.42 3 2 5.42 2 8.5c0 3.78 3.4 6.86 8.55 11.54L12 21.35l1.45-1.32C18.6 15.36 22 12.28 22 8.5 22 5.42 19.58 3 16.5 3zm-4.4 15.55l-.1.1-.1-.1C7.14 14.24 4 11.39 4 8.5 4 6.5 5.5 5 7.5 5c1.54 0 3.04.99 3.57 2.36h1.87C13.46 5.99 14.96 5 16.5 5c2 0 3.5 1.5 3.5 3.5 0 2.89-3.14 5.74-7.9 10.05z',playlist:'M3 13h2v-2H3v2zm0 4h2v-2H3v2zm0-8h2V7H3v2zm4 4h14v-2H7v2zm0 4h14v-2H7v2zM7 7v2h14V7H7z',tag:'M17.63 5.84C17.27 5.33 16.67 5 16 5L5 5.01C3.9 5.01 3 5.9 3 7v10c0 1.1.9 2 2 2h12c.67 0 1.3-.33 1.63-.84L22 12l-4.37-6.16z',sparkles:'M12 17.27 18.18 21l-1.64-7.03L22 9.24l-7.19-.61L12 2 9.19 8.63 2 9.24l5.46 4.73L5.82 21 12 17.27z',history:'M13 3a9 9 0 0 0-9 9H1l3.89 3.89.07.14L9 12H6a7 7 0 1 1 2.05 4.95l-1.42 1.42A9 9 0 1 0 13 3zm-1 5v5l4.28 2.54.72-1.21-3.5-2.08V8H12z',equalizer:'M10 20h4V4h-4v16zm-6 0h4v-8H4v8zm16-12v12h4V8h-4z',playCircle:'M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm-2 14.5v-9l6 4.5-6 4.5z',play:'M8 5v14l11-7L8 5z',pause:'M6 19h4V5H6v14zm8-14v14h4V5h-4z',loop:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z',shuffle:'M10.59 9.17L5.41 4 4 5.41l5.17 5.17 1.42-1.41zM14.5 4l2.04 2.04L4 18.59 5.41 20 17.96 7.46 20 9.5V4h-5.5zm.33 9.41l-1.41 1.41 3.13 3.13L14.5 20H20v-5.5l-2.04 2.04-3.13-3.13z',prev:'M6 6h2v12H6V6zm3.5 6l8.5 6V6l-8.5 6z',next:'M16 6h2v12h-2V6zM5 6l9.5 6L5 18V6z',volume:'M3 9v6h4l5 5V4L7 9H3zm13.5 3A4.5 4.5 0 0 0 14 8.13v7.74A4.5 4.5 0 0 0 16.5 12zM14 3.23v2.06a7 7 0 0 1 0 13.42v2.06a9 9 0 0 0 0-17.54z',volumeOff:'M16.5 12A4.5 4.5 0 0 0 14 7.97v2.21l2.45 2.45c.03-.2.05-.41.05-.63zm2.5 0c0 .94-.2 1.82-.54 2.64l1.51 1.51A8.9 8.9 0 0 0 21 12c0-4.28-2.99-7.86-7-8.77v2.06c2.89.86 5 3.54 5 6.71zM4.27 3L3 4.27 7.73 9H3v6h4l5 5v-6.73l4.25 4.25c-.67.52-1.42.93-2.25 1.18v2.06a8.99 8.99 0 0 0 3.69-1.81L19.73 21 21 19.73l-9-9L4.27 3zM12 4L9.91 6.09 12 8.18V4z',search:'M9.5 3a6.5 6.5 0 1 0 4.06 11.58l4.43 4.43 1.41-1.41-4.43-4.43A6.5 6.5 0 0 0 9.5 3zm0 2a4.5 4.5 0 1 1 0 9 4.5 4.5 0 0 1 0-9z',music:'M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z',plus:'M19 13h-6v6h-2v-6H5v-2h6V5h2v6h6v2z',close:'M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z',edit:'M3 17.25V21h3.75L17.81 9.94l-3.75-3.75L3 17.25zM20.71 7.04a.996.996 0 0 0 0-1.41l-2.34-2.34a.996.996 0 0 0-1.41 0l-1.83 1.83 3.75 3.75 1.83-1.83z',trash:'M6 19a2 2 0 0 0 2 2h8a2 2 0 0 0 2-2V7H6v12zm3-9h2v8H9v-8zm4 0h2v8h-2v-8zM15.5 4l-1-1h-5l-1 1H5v2h14V4z',lyrics:'M6 14h4v-2H6zm10.875-2.875Q16 10.25 16 9t.875-2.125T19 6q.275 0 .513.05t.487.125V1h4v2h-2v6q0 1.25-.875 2.125T19 12t-2.125-.875M6 11h7V9H6zm0-3h7V6H6zm0 10l-4 4V4q0-.825.588-1.412T4 2h11q.825 0 1.413.588T17 4v.425q-1.375.6-2.187 1.838T14 9t.813 2.738T17 13.575V16q0 .825-.587 1.413T15 18z',folder:'M10 4H4c-1.1 0-2 .9-2 2v12c0 1.1.9 2 2 2h16c1.1 0 2-.9 2-2V8c0-1.1-.9-2-2-2h-8l-2-2z',up:'M4 12l1.41 1.41L11 7.83V20h2V7.83l5.58 5.59L20 12l-8-8-8 8z',down:'M4 12l1.41-1.41L11 16.17V4h2v12.17l5.58-5.59L20 12l-8 8-8-8z',download:'M5 20h14v-2H5v2zM19 9h-4V3H9v6H5l7 7 7-7z',back:'M20 11H7.83l5.59-5.59L12 4l-8 8 8 8 1.41-1.41L7.83 13H20v-2z',dots:'M12 8c1.1 0 2-.9 2-2s-.9-2-2-2-2 .9-2 2 .9 2 2 2zm0 2c-1.1 0-2 .9-2 2s.9 2 2 2 2-.9 2-2-.9-2-2-2zm0 6c-1.1 0-2 .9-2 2s.9 2 2 2 2-.9 2-2-.9-2-2-2z',sun:'M6.76 4.84l-1.8-1.79-1.41 1.41 1.79 1.79 1.42-1.41zM4 10.5H1v2h3v-2zm9-9.95h-2V3.5h2V.55zm7.45 3.91l-1.41-1.41-1.79 1.79 1.41 1.41 1.79-1.79zm-3.21 13.7l1.79 1.8 1.41-1.41-1.8-1.79-1.4 1.4zM20 10.5v2h3v-2h-3zm-8-5c-3.31 0-6 2.69-6 6s2.69 6 6 6 6-2.69 6-6-2.69-6-6-6zm-1 16.95h2V19.5h-2v2.95zm-7.45-3.91l1.41 1.41 1.79-1.8-1.41-1.41-1.79 1.8z',moon:'M12 3c-4.97 0-9 4.03-9 9s4.03 9 9 9 9-4.03 9-9c0-.46-.04-.92-.1-1.36-.98 1.37-2.58 2.26-4.4 2.26-2.98 0-5.4-2.42-5.4-5.4 0-1.81.89-3.42 2.26-4.4-.44-.06-.9-.1-1.36-.1z',chevLeft:'M15.41 7.41 14 6l-6 6 6 6 1.41-1.41L10.83 12z',chevRight:'M8.59 16.59 10 18l6-6-6-6-1.41 1.41L13.17 12z',groups:'M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z',stop:'M6 6h12v12H6z',logout:'M17 7l-1.41 1.41L18.17 11H8v2h10.17l-2.58 2.58L17 17l5-5zM4 5h8V3H4c-1.1 0-2 .9-2 2v14c0 1.1.9 2 2 2h8v-2H4V5z',chat:'M20 2H4c-1.1 0-2 .9-2 2v18l4-4h14c1.1 0 2-.9 2-2V4c0-1.1-.9-2-2-2z',info:'M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm1 15h-2v-6h2v6zm0-8h-2V7h2v2z',palette:'M12 3c-4.97 0-9 4.03-9 9s4.03 9 9 9c.83 0 1.5-.67 1.5-1.5 0-.39-.15-.74-.39-1.01-.23-.26-.38-.61-.38-.99 0-.83.67-1.5 1.5-1.5H16c2.76 0 5-2.24 5-5 0-4.42-4.03-8-9-8zm-5.5 9c-.83 0-1.5-.67-1.5-1.5S5.67 9 6.5 9 8 9.67 8 10.5 7.33 12 6.5 12zm3-4C8.67 8 8 7.33 8 6.5S8.67 5 9.5 5s1.5.67 1.5 1.5S10.33 8 9.5 8zm5 0c-.83 0-1.5-.67-1.5-1.5S13.67 5 14.5 5s1.5.67 1.5 1.5S15.33 8 14.5 8zm3 4c-.83 0-1.5-.67-1.5-1.5S16.67 9 17.5 9s1.5.67 1.5 1.5-.67 1.5-1.5 1.5z'};return '<svg class="ic" viewBox="0 0 24 24" aria-hidden="true"><path d="'+p[name]+'"/></svg>'}
var curTheme='dark',allowDownloads=true,dlhost=false;
// --- accounts: sign in to carry favourites and play history across devices ---
// A guest keeps everything in localStorage, exactly as before. Signing in
// switches favourites and stats to the server copy; theme and volume stay
// per-device on purpose.
var acct={user:null,ready:false},favDirty={},acctWelcomeKey='audiocoveAccountWelcome',acctMergedKey='audiocoveAccountMerged',acctDialog=null,appBooted=false;
function acctApplyName(){if(!acct.user||!acct.user.name)return;myName=acct.user.name;try{localStorage.setItem('audiocovePartyName',acct.user.name)}catch(e){}partyClaimName(acct.user.name);partyRenderPanel()}
function acctLoadData(){if(!acct.user)return;acJSON('GET','/api/account/data',null,function(code,d){if(code<200||code>=300)return;favorites=(d&&d.favorites)||{};stats={plays:(d&&d.plays)||{},recent:(d&&d.recent)||[]};favDirty={};if(appBooted&&currentView)renderView(currentView,currentParam)})}
function acctRefresh(cb){acJSON('GET','/api/account/me',null,function(code,d){acct.user=(code>=200&&code<300&&d&&d.authed)?{name:d.name}:null;acct.ready=true;if(acct.user)acctApplyName();acctRenderButton();if(cb)cb()})}
// acctAdoptLocal carries the device's guest favourites into the account the
// first time this browser signs in, so a list built before signing up is not
// lost. It runs once per browser: the newest change wins when a track is set on
// both sides, and later sign-ins leave the account's own list alone.
function acctAdoptLocal(cb){
  var done=false;try{done=!!localStorage.getItem(acctMergedKey)}catch(e){}
  if(done){cb();return}
  var local={},sent={},n=0;try{var f=localStorage.getItem('audiocoveFavorites');if(f)local=JSON.parse(f)||{}}catch(e){local={}}
  for(var id in local){if(local[id]){sent[id]={on:true,t:Date.now()};n++}}
  try{localStorage.setItem(acctMergedKey,'1')}catch(e){}
  if(!n){cb();return}
  acJSON('PUT','/api/account/favorites',{fav:sent},function(){cb()});
}
function acctName(){return (acct.user&&acct.user.name)?acct.user.name:partyMyName()}
// acctRenderButton keeps the sidebar chip in step with who is signed in. A
// guest shows the funny name the server gave this device; signing in swaps it
// for the account name. Either way it is one name, shown in one place.
function acctRenderButton(){
  var b=document.getElementById('accountBtn');if(!b)return;
  var nm=acctName()||'Guest';
  b.classList.toggle('on',!!acct.user);
  var av=document.getElementById('acctAvatar');if(av){av.textContent=(nm.charAt(0)||'G').toUpperCase();av.style.background=listenAvatarColor(acct.user?('acct-'+nm):nm)}
  var nl=document.getElementById('acctName');if(nl)nl.textContent=nm;
  var sl=document.getElementById('acctSub');if(sl)sl.textContent=acct.user?'Signed in':'Tap to sign in';
  var t=acct.user?('Signed in as '+nm):('You are '+nm+'. Tap to sign in');
  b.title=t;b.setAttribute('aria-label',t);
}
// partyRollName gives the device a brand new funny guest name. Signing out
// calls it so "continue as guest" starts a clean identity rather than the name
// that belongs to the session just left.
function partyRollName(){
  myName='';try{localStorage.removeItem('audiocovePartyName')}catch(e){}
  if(isLocal()||amHost){myName='Host';partyClaimName('Host');acctRenderButton();return}
  var x=new XMLHttpRequest();x.open('GET','/api/name?uid='+encodeURIComponent(partyDeviceId())+'&fresh=1',true);
  x.onload=function(){if(x.status<200||x.status>=300){acctRenderButton();return}var d={};try{d=JSON.parse(x.responseText)}catch(e){acctRenderButton();return}if(d.name){myName=d.name;try{localStorage.setItem('audiocovePartyName',d.name)}catch(e){}}acctRenderButton()};
  x.onerror=function(){acctRenderButton()};
  x.send();
}
function acctSubmit(mode,user,pw,errEl,btn){var path=mode==='signup'?'/api/account/signup':'/api/account/login';errEl.textContent='';if(!user){errEl.textContent='Enter a username.';return}if(!pw){errEl.textContent='Enter a password.';return}setSavingBtn(btn,true,mode==='signup'?'Creating account...':'Signing in...');acJSON('POST',path,{username:user,password:pw},function(code,d){setSavingBtn(btn,false);if(code>=200&&code<300){acctCloseDialog();acct.user={name:(d&&d.name)||user};acctApplyName();acctAdoptLocal(acctLoadData);acctRenderButton();try{localStorage.setItem(acctWelcomeKey,'1')}catch(e){}showToast(mode==='signup'?('Account created - welcome, '+acct.user.name):('Signed in as '+acct.user.name));if(currentView)renderView(currentView,currentParam);return}errEl.textContent=(d&&d.error)||(code===429?'Too many attempts, try again shortly.':code===0?'Could not reach the server.':'Something went wrong.')})}
function acctSignOut(quiet,openAcct){acJSON('POST','/api/account/logout',{},function(){acct.user=null;favDirty={};acctCloseDialog();favorites={};stats={plays:{},recent:[]};loadFavorites();loadStats();try{localStorage.removeItem(acctWelcomeKey)}catch(e){}partyRollName();if(!quiet)showToast('Signed out - you are back as a guest');if(currentView)renderView(currentView,currentParam);if(openAcct||!quiet)acctMaybeWelcome()})}
function acctCloseDialog(){if(acctDialog){acctDialog.remove();acctDialog=null}}
function acctOpenDialog(mode){acctCloseDialog();var back=document.createElement('div');back.id='acctOverlay';back.style.cssText='position:fixed;inset:0;z-index:99998;background:rgba(0,0,0,.62);display:flex;align-items:center;justify-content:center;padding:24px';acctDialog=back;document.body.appendChild(back);back.addEventListener('click',function(e){if(e.target===back)acctCloseDialog()});acctRenderDialog(mode||'login')}
function acctRenderDialog(mode){if(!acctDialog)return;var panel='width:100%;max-width:340px;background:var(--panel,#16161c);border:1px solid var(--border,#2a2a33);border-radius:16px;padding:22px;box-shadow:0 20px 60px rgba(0,0,0,.5)';var inp='width:100%;box-sizing:border-box;padding:11px 13px;font-size:15px;border-radius:10px;border:1px solid var(--border,#333);background:var(--bg,#0b0b0f);color:var(--text,#fff);outline:none;margin-top:9px';var prim='width:100%;margin-top:14px;padding:12px;font-size:15px;font-weight:600;border-radius:10px;border:0;background:var(--accent,#5b8cff);color:var(--on-accent,#fff);cursor:pointer';if(acct.user){acctDialog.innerHTML='<div style="'+panel+'"><div style="font-size:19px;font-weight:700;color:var(--text,#fff);margin-bottom:6px">Your account</div><div style="font-size:13px;color:var(--text-dim,#bbb);line-height:1.5">Signed in as <b style="color:var(--text,#fff)">'+escapeHtml(acct.user.name)+'</b>.</div><div style="font-size:12.5px;color:var(--text-faint,#888);line-height:1.55;margin-top:10px">Your favourites and play history now sync to every device you sign in on. Theme and volume stay on each device.</div><button id="acctSignOut" style="'+prim.replace('var(--accent,#5b8cff)','transparent')+';border:1px solid var(--border,#333);color:var(--text,#fff);margin-top:18px">Sign out</button><button id="acctCloseBtn" style="width:100%;margin-top:8px;padding:11px;font-size:14px;border-radius:10px;border:0;background:transparent;color:var(--text-faint,#888);cursor:pointer">Close</button></div>';var so=document.getElementById('acctSignOut');if(so)so.onclick=acctSignOut;var cb=document.getElementById('acctCloseBtn');if(cb)cb.onclick=acctCloseDialog;return}var signup=mode==='signup';acctDialog.innerHTML='<form style="'+panel+'"><div style="font-size:19px;font-weight:700;color:var(--text,#fff);margin-bottom:4px">'+(signup?'Create an account':'Sign in')+'</div><div style="font-size:12.5px;color:var(--text-faint,#888);line-height:1.5">'+(signup?'Pick a name and a password. Everything stays on the server machine.':'Welcome back. Your favourites are waiting.')+'</div><input id="acctUser" style="'+inp+'" type="text" autocomplete="username" maxlength="24" placeholder="Username" value="'+(signup?escapeAttr(partyMyName()):'')+'"><div id="acctUserHint" style="min-height:14px;margin-top:5px;font-size:12px;text-align:left"></div><input id="acctPw" style="'+inp+'" type="password" autocomplete="'+(signup?'new-password':'current-password')+'" placeholder="Password"><div id="acctErr" style="min-height:16px;margin-top:8px;font-size:12px;color:#ff6b6b"></div><button id="acctGo" type="submit" style="'+prim+'">'+(signup?'Create account':'Sign in')+'</button><div style="text-align:center;margin-top:14px;font-size:12.5px;color:var(--text-faint,#888)">'+(signup?'Already have an account? ':'New here? ')+'<a href="#" id="acctSwitch" style="color:var(--accent,#5b8cff);text-decoration:none">'+(signup?'Sign in':'Create one')+'</a></div><div style="text-align:center;margin-top:10px"><a href="#" id="acctGuest" style="color:var(--text-faint,#888);font-size:12px;text-decoration:none">Continue as guest</a></div></form>';var u=document.getElementById('acctUser'),pw=document.getElementById('acctPw'),err=document.getElementById('acctErr'),go=document.getElementById('acctGo');var availState='';if(u&&signup){var hint=document.getElementById('acctUserHint'),avTimer=null,avLast='';u.addEventListener('input',function(){var v=(u.value||'').trim();if(avTimer)clearTimeout(avTimer);avState='';if(!v||v.length<2){if(hint)hint.innerHTML='';return}if(hint)hint.innerHTML='<span style="color:var(--text-faint)">Checking...</span>';avTimer=setTimeout(function(){avLast=v;acJSON('GET','/api/account/available?name='+encodeURIComponent(v),null,function(code,d){if((u.value||'').trim()!==v)return;if(code>=200&&code<300&&d&&d.available){avState='ok';if(hint)hint.innerHTML='<span style="color:var(--accent)">'+escapeHtml(v)+' is available</span>'}else if(code>=200&&code<300){avState='taken';if(hint)hint.innerHTML='<span style="color:#ff6b6b">That name is taken.</span>'}else{if(hint)hint.innerHTML=''}})},350)})}var form=acctDialog.querySelector('form');form.onsubmit=function(e){e.preventDefault();if(signup&&availState==='taken'){err.textContent='That name is taken.';return}acctSubmit(signup?'signup':'login',(u.value||'').trim(),pw.value,err,go)};var sw=document.getElementById('acctSwitch');if(sw)sw.onclick=function(e){e.preventDefault();acctRenderDialog(signup?'login':'signup')};var gs=document.getElementById('acctGuest');if(gs)gs.onclick=function(e){e.preventDefault();acctCloseDialog()}}
function acctManageAccounts(){if(!isLocal()){showToast('Open the account manager on the computer running the server.');return}if(!acct.user){openModal('Account needed','You need an account before you can manage accounts. This keeps the feature locked to an account owner.','Create an account','btn-play',function(){acctOpenDialog('signup')});return}acctAskAdminPassword()}
function acctAskAdminPassword(){var body='<div style="font-size:13px;color:var(--text-dim)">Confirm your password to open the account manager. It stays unlocked for about 20 minutes on this computer.</div><input id="acctAdminPw" class="modal-input" type="password" autocomplete="current-password" placeholder="Your password" style="margin-top:10px">';openModal('Confirm password',body,'Open manager','btn-play',function(){var i=document.getElementById('acctAdminPw');var v=i?i.value:'';if(!v){showToast('Enter your password');return false}acJSON('POST','/api/admin/reauth',{password:v},function(code,d){if(code>=200&&code<300){try{window.open('/admin','audiocoveAdmin')}catch(e){window.location.href='/admin'}}else showToast((d&&d.error)||'Wrong password')});return true})}
function acctMaybeWelcome(){if(acct.user)return;try{if(localStorage.getItem(acctWelcomeKey))return}catch(e){}if(document.getElementById('acctWelcome'))return;var back=document.createElement('div');back.id='acctWelcome';back.style.cssText='position:fixed;inset:0;z-index:99997;background:var(--bg,#0b0b0f);display:flex;align-items:center;justify-content:center;padding:24px';back.innerHTML='<div style="width:100%;max-width:360px;text-align:center"><div class="logo" style="width:60px;height:60px;margin:0 auto 16px"><img src="/favicon.ico" alt="Audiocove" draggable="false" style="width:100%;height:100%;object-fit:contain;border-radius:15px"></div><div style="font-size:24px;font-weight:600;color:var(--text,#fff);margin-bottom:8px">Welcome to Audiocove</div><div style="font-size:13.5px;color:var(--text-faint,#888);line-height:1.6;margin-bottom:22px">Listen as a guest, or sign in to carry your favourites and play history across every device.</div><button id="acctWelcomeAcct" style="width:100%;padding:13px;font-size:15px;font-weight:600;border-radius:11px;border:0;background:var(--accent,#5b8cff);color:var(--on-accent,#fff);cursor:pointer">Sign in or create an account</button><button id="acctWelcomeGuest" style="width:100%;margin-top:10px;padding:12px;font-size:14.5px;border-radius:11px;border:1px solid var(--border,#333);background:transparent;color:var(--text,#fff);cursor:pointer">Continue as guest</button><div style="font-size:11.5px;color:var(--text-faint,#777);margin-top:16px">Guests keep everything on this device only.</div></div>';document.body.appendChild(back);var a=document.getElementById('acctWelcomeAcct');if(a)a.onclick=function(){try{localStorage.setItem(acctWelcomeKey,'1')}catch(e){}back.remove();acctOpenDialog('login')};var g=document.getElementById('acctWelcomeGuest');if(g)g.onclick=function(){try{localStorage.setItem(acctWelcomeKey,'1')}catch(e){}back.remove()}}
function acctBoot(){acctRefresh(function(){if(acct.user)acctLoadData();else acctMaybeWelcome()})}
function readTheme(){try{var t=localStorage.getItem('audiocoveTheme');if(t==='light'||t==='dark')return t}catch(e){}return curTheme}
function applyTheme(t){curTheme=t;document.body.classList.toggle('light',t==='light');document.documentElement.style.colorScheme=t==='light'?'light':'dark';var m=document.querySelector('meta[name="theme-color"]');if(m)m.setAttribute('content',t==='light'?'#f3f4f6':'#0c0d10');try{localStorage.setItem('audiocoveTheme',t)}catch(e){}updateThemeBtn()}function toggleTheme(){applyTheme(curTheme==='light'?'dark':'light')}function updateThemeBtn(){var b=document.getElementById('themeBtn');if(!b)return;var light=curTheme==='light';b.innerHTML=svg(light?'moon':'sun');var t=light?'Switch to dark theme':'Switch to light theme';b.title=t;b.setAttribute('aria-label',t)}var accentPresets=[{id:'default',name:'Default',a:'',a2:'',on:''},{id:'ocean',name:'Ocean',a:'#3b82f6',a2:'#60a5fa',on:'#ffffff'},{id:'violet',name:'Violet',a:'#8b5cf6',a2:'#a78bfa',on:'#ffffff'},{id:'rose',name:'Rose',a:'#ec4899',a2:'#f472b6',on:'#ffffff'},{id:'sunset',name:'Sunset',a:'#f97316',a2:'#fb923c',on:'#ffffff'},{id:'ruby',name:'Ruby',a:'#ef4444',a2:'#fb7185',on:'#ffffff'},{id:'ice',name:'Ice',a:'#06b6d4',a2:'#22d3ee',on:'#042f2e'},{id:'lime',name:'Lime',a:'#84cc16',a2:'#a3e635',on:'#1a2e05'}];function accentById(id){for(var i=0;i<accentPresets.length;i++)if(accentPresets[i].id===id)return accentPresets[i];return null}function readAccent(){try{var a=localStorage.getItem('audiocoveAccent');if(a&&accentById(a))return a}catch(e){}return 'default'}function accentRgb(h){var m=/^#?([0-9a-fA-F]{6})$/.exec(h||'');if(!m)return '';var n=parseInt(m[1],16);return ((n>>16)&255)+','+((n>>8)&255)+','+(n&255)}function applyAccent(id){var t=accentById(id)||accentPresets[0],s=document.body.style;if(t.a){s.setProperty('--accent',t.a);s.setProperty('--accent-2',t.a2);s.setProperty('--on-accent',t.on);s.setProperty('--accent-rgb',accentRgb(t.a));s.setProperty('--accent-2-rgb',accentRgb(t.a2))}else{s.removeProperty('--accent');s.removeProperty('--accent-2');s.removeProperty('--on-accent');s.removeProperty('--accent-rgb');s.removeProperty('--accent-2-rgb')}try{if(t.id==='default')localStorage.removeItem('audiocoveAccent');else localStorage.setItem('audiocoveAccent',t.id)}catch(e){}updateAccentSwatches()}function updateAccentSwatches(){var cur=readAccent(),els=document.querySelectorAll('[data-accent]');for(var i=0;i<els.length;i++)els[i].classList.toggle('sel',els[i].getAttribute('data-accent')===cur)}function accentSwatchesHtml(){var cur=readAccent(),h='';for(var i=0;i<accentPresets.length;i++){var p=accentPresets[i];var bg=p.a?('linear-gradient(135deg,'+p.a+','+p.a2+')'):'linear-gradient(135deg,#10b981,#34d399)';h+='<button type="button" class="accent-swatch'+(p.id===cur?' sel':'')+'" data-accent="'+p.id+'" title="'+escapeAttr(p.name)+'" aria-label="'+escapeAttr(p.name)+'" style="background:'+bg+'"></button>'}return h}function openThemeColor(){var body='<div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px">Theme color</div><div id="colorChooser" style="margin-top:12px;display:flex;gap:10px;flex-wrap:wrap">'+accentSwatchesHtml()+'</div><div style="font-size:12px;color:var(--text-faint);margin-top:14px;line-height:1.5">Sets the color used for buttons, highlights and the player. Saved on this device.</div>';openModal('Theme color',body,'Done','btn-play',null,true);var box=document.getElementById('colorChooser');if(box)box.onclick=function(e){var el=e.target.closest?e.target.closest('[data-accent]'):null;if(el)applyAccent(el.getAttribute('data-accent'))}}
function setPlayLoading(on){var pb=document.getElementById('playBtn');if(!pb)return;if(on){pb.innerHTML='<span class="spin"></span>'}else{pb.innerHTML=svg(!audio.paused?'pause':'play');pb.setAttribute('aria-label',audio.paused?'Play':'Pause');pb.setAttribute('title',audio.paused?'Play':'Pause')}}
function setSavingBtn(b,on,label){if(!b)return;b.disabled=on;if(on){if(!b.dataset.icon)b.dataset.icon=b.innerHTML;b.innerHTML='<span class="spinner-sm"></span>'+(label||'Saving...')}else{if(b.dataset.icon)b.innerHTML=b.dataset.icon;b.dataset.icon='';b.disabled=false}b.classList.toggle('busy',on)}
function refreshDlStatus(){var x=new XMLHttpRequest();x.open('GET','/api/dlstatus',true);x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);allowDownloads=!!d.allow;dlhost=!!d.host;amHost=amHost||dlhost;updateSettingsBtn()}catch(e){}}};x.send()}
// showPairCode is offered only to the owner, on the server machine, so the
// code can be read off one screen and typed into the public page on another.
// The code stays the same until the owner chooses to generate a new one, which
// also cancels every device that paired with the old code.
function showPairCode(){
 var x=new XMLHttpRequest();x.open('GET','/api/host/paircode',true);x.onload=function(){
  if(x.status!==200){showToast('Pairing codes are only available on the server machine');return}
  var d={};try{d=JSON.parse(x.responseText)}catch(e){}
  if(!d.code)return;
  pairCodeDialog(d.code);
 };x.send()
}
function pairCodeBody(code){
 return '<div style="font-size:14px;line-height:1.6;color:var(--text)">Use this code on any other device where you want to be the DJ, such as your phone or a browser using the online address. It stays the same until you generate a new one, so several devices can enter it from this same screen.</div>'
  +'<div id="pairCodeValue" style="font-size:28px;letter-spacing:3px;font-weight:700;text-align:center;margin:18px 0;font-family:ui-monospace,monospace">'+escapeHtml(code)+'</div>'
  +'<div class="party-hint">Open the app, go to Listen party, tap <strong>I run this server</strong> and type this code. Generating a new code cancels every device that paired with the old one.</div>'
  +'<button class="btn-ghost" id="pairRegenBtn" style="width:100%;margin-top:8px">Generate new code</button>';
}
function pairCodeDialog(code){
  var back=openModal('Pair this device as host',pairCodeBody(code),'Done','btn-play',null);
  // Wire the new-code button right away. The modal's onOk callback only runs on
  // the Done click, so wiring there would leave the button dead until then.
  var rb=back&&back.querySelector('#pairRegenBtn');
  if(rb)rb.onclick=function(){
   var y=new XMLHttpRequest();y.open('POST','/api/host/paircode/rotate',true);y.onload=function(){
    if(y.status!==200){showToast('Could not generate a new code');return}
    var nd={};try{nd=JSON.parse(y.responseText)}catch(e){}
    if(!nd.code)return;
    var el=back&&back.querySelector('#pairCodeValue');
    if(el)el.innerHTML=escapeHtml(nd.code);
    showToast('New code issued - previously paired devices are no longer the host');
   };y.onerror=function(){showToast('Connection error')};y.send()
  };
}
function downloadTrack(id){if(!allowDownloads){showToast('Downloads are disabled by this server.');return}var a=document.createElement('a');a.href='/api/download?path='+encodeURIComponent(id);a.download='';document.body.appendChild(a);a.click();setTimeout(function(){a.remove()},200)}
var partyState={stream:null,djTimer:null,active:false,isDj:false,joined:false,listeners:0,lastEv:null,at:0,follow:null,tapUnlocked:false,unlockUrl:null,stall:0,requests:[],reqRev:-1,chat:[],chatRev:-1,replyTarget:null,reactBound:false};
// When the queue runs out the music carries on by itself. There is no switch
// and no button for it: a queue that stops dead in the middle of the evening is
// the complaint, and a control in the player only invites the question of
// whether it is on. The pick is random rather than "similar" - matching by genre
// or decade kept steering every evening back into the same few artists.
// Listen party is a full view rather than a dialog now. Requests and chat need
// the room a small window cannot give them, and a party is something people sit
// in for a while rather than open, glance at and dismiss.
function renderParty(c){
  c.innerHTML='<div class="view-header"><h2>'+svg('groups')+' Listen party<span class="beta-tag">Beta</span></h2></div>'
   +'<div class="party-view">'
   +'<div class="party-col">'
   +'<div class="party-card" id="partyStatusCard"></div>'
   +'<div class="party-card"><div class="party-card-head"><span class="party-card-title">'+svg('playlist')+' Song requests</span>'+(amHost?'':'<button class="btn-ghost btn-sm" id="partyReqAdd" type="button">'+svg('plus')+' Request</button>')+'</div><div class="party-req-list" id="partyReqList"></div></div>'
   +'</div>'
   +'<div class="party-card party-chat-card"><div class="party-card-head"><span class="party-card-title">'+svg('chat')+' Chat</span><button class="btn-ghost btn-sm" id="partyNameBtn" type="button" title="Change the name others see you by"></button></div><div class="party-chat-list" id="partyChatList"></div><div class="party-reply-bar" id="partyReplyBar" style="display:none"><span id="partyReplyLabel"></span><button class="party-reply-cancel" id="partyReplyCancel" type="button" title="Cancel reply" aria-label="Cancel reply">&#10005;</button></div><div class="party-chat-compose"><button class="party-emoji-btn" id="partyEmojiBtn" type="button" title="Add emoji">&#128512;</button><input id="partyChatInput" class="modal-input" type="text" placeholder="Say something" maxlength="500" autocomplete="off" autocorrect="off"><button class="btn-play btn-sm" id="partyChatSend" type="button">Send</button></div><div class="party-react-pop" id="partyReactPop"></div><div class="party-emoji-picker" id="partyEmojiPicker"></div></div>'
   +'</div>';
  partyChatPinned=true;partyChatLastHtml='';
  var b;
  b=document.getElementById('partyReqAdd');if(b)b.onclick=partyOpenRequestPicker;
  b=document.getElementById('partyNameBtn');if(b)b.onclick=partyEditName;
  b=document.getElementById('partyEmojiBtn');if(b)b.onclick=function(e){if(e){e.stopPropagation()}partyToggleEmoji()};
  b=document.getElementById('partyChatSend');if(b)b.onclick=partySendChat;
  b=document.getElementById('partyChatInput');if(b)b.onkeydown=function(e){if(e.key==='Enter'){e.preventDefault();partySendChat()}};
  b=document.getElementById('partyReplyCancel');if(b)b.onclick=partyCancelReply;
  partyBuildEmojiPicker();
  if(!partyState.emojiBound){partyState.emojiBound=true;document.addEventListener('click',partyEmojiOutside,false)}
  if(!partyState.reactBound){partyState.reactBound=true;document.addEventListener('click',partyReactOutside,false)}
  partyStatus();
  partyEnsureStream();
  partyRenderPanel();
}

var partyEmojiCats=[
 ['Smileys','😀 😃 😄 😁 😆 😅 😂 🤣 😊 😇 🙂 🙃 😉 😌 😍 🥰 😘 😜 😝 🤗 😎 🤔 😴'.split(' ')],
 ['Gestures','👍 👎 👌 ✌️ 🤞 🤙 👋 🙌 👏 🙏 💪 🤝 👊 ✊ 🫶 👐 🤟 ✋ 🖐️'.split(' ')],
 ['Love','❤️ 🧡 💛 💚 💙 💜 🖤 🤍 🤎 💔 💕 💞 💓 💗 💖 💘 💝 💟'.split(' ')],
 ['Party','🎉 🎊 🥳 🎈 🎁 🎂 🪩 🍾 🥂 ✨ 🎆 🎇 🕺 💃 🎵 🎶 🎸 🎤'.split(' ')],
 ['Music','🎵 🎶 🎤 🎧 🎸 🎹 🥁 🎷 🎺 🎻 🪕 🎼 📻 🔊 🔉 🔈 🎚️ 🎛️'.split(' ')],
 ['Food','🍕 🍔 🍟 🌮 🍿 🍩 🍪 🍰 🍺 🍻 🥤 ☕ 🍎 🍌 🍇 🍓 🍒 🥨'.split(' ')],
 ['Nature','🌙 ⭐️ 🌟 ☀️ 🌈 🔥 ❄️ 🌸 🌼 🌻 🌷 🌹 🌲 🌳 🍀 🌊 ⚡️'.split(' ')],
 ['Symbols','✅ ❌ ❗️ ❓ 💯 🔥 ⚡ ⭐ 🎯 🚀 💡 🔔 📣 🥇 🏆 👑 💥'.split(' ')]
];
function partyBuildEmojiPicker(){
  var pk=document.getElementById('partyEmojiPicker');if(!pk)return;
  var h='<div class="party-emoji-cats" id="partyEmojiCats">';
  for(var i=0;i<partyEmojiCats.length;i++)h+='<button type="button" class="party-emoji-cat'+(i===0?' active':'')+'" data-cat="'+i+'">'+partyEmojiCats[i][0]+'</button>';
  h+='</div><div class="party-emoji-grid" id="partyEmojiGrid"></div>';
  pk.innerHTML=h;
  document.getElementById('partyEmojiCats').onclick=function(e){
    var t=(e.target&&e.target.closest)?e.target.closest('[data-cat]'):null;if(!t)return;
    var idx=parseInt(t.getAttribute('data-cat'),10)||0;var bs=this.querySelectorAll('.party-emoji-cat');
    for(var k=0;k<bs.length;k++)bs[k].className='party-emoji-cat'+(k===idx?' active':'');
    partyFillEmojiGrid(idx);
  };
  partyFillEmojiGrid(0);
}
function partyFillEmojiGrid(idx){
  var g=document.getElementById('partyEmojiGrid');if(!g)return;
  var list=partyEmojiCats[idx]?partyEmojiCats[idx][1]:[],h='';
  for(var i=0;i<list.length;i++)h+='<button type="button" class="party-emoji" data-e="'+list[i]+'">'+list[i]+'</button>';
  g.innerHTML=h;
  g.onclick=function(e){var t=(e.target&&e.target.closest)?e.target.closest('[data-e]'):null;if(!t)return;partyInsertEmoji(t.getAttribute('data-e'))};
}
function partyInsertEmoji(em){
  var inp=document.getElementById('partyChatInput');if(!inp)return;
  var s=inp.selectionStart,en=inp.selectionEnd,v=inp.value||'';
  if(typeof s!=='number'){inp.value=v+em}else{inp.value=v.slice(0,s)+em+v.slice(en);try{inp.selectionStart=inp.selectionEnd=s+em.length}catch(e){}}
  inp.focus();
}
function partyToggleEmoji(){var pk=document.getElementById('partyEmojiPicker');if(pk)pk.classList.toggle('show')}
function partyEmojiOutside(e){
  var pk=document.getElementById('partyEmojiPicker');if(!pk||!pk.classList.contains('show'))return;
  var btn=document.getElementById('partyEmojiBtn');if((btn&&btn.contains(e.target))||pk.contains(e.target))return;
  pk.classList.remove('show');
}

// The device id makes one vote per device and lets a listener withdraw the
// request they made without the server needing an account to hang it on.
function partyDeviceId(){try{var v=localStorage.getItem('audiocovePartyUid');if(v)return v;v='u'+Math.random().toString(36).slice(2)+Date.now().toString(36);localStorage.setItem('audiocovePartyUid',v);return v}catch(e){return 'anon'}}
var myName='';
function partyMyName(){if(myName)return myName;try{var n=localStorage.getItem('audiocovePartyName');if(n)return n}catch(e){}return amHost?'Host':'Guest'}
function partyClaimName(n){try{var x=new XMLHttpRequest();x.open('POST','/api/name',true);x.setRequestHeader('Content-Type','application/json');x.send(JSON.stringify({uid:partyDeviceId(),name:n}))}catch(e){}}
// The very first visit asks the server for a funny name, which it remembers by
// this device's id. Returning visitors already have it in localStorage, and the
// name they chose in the chat settings gets claimed on the server too.
function loadMyName(){
  var saved=null;try{saved=localStorage.getItem('audiocovePartyName')}catch(e){}
  if(saved){myName=saved;partyClaimName(saved);acctRenderButton();return}
  if(isLocal()||amHost){myName='Host';partyClaimName('Host');acctRenderButton();return}
  var x=new XMLHttpRequest();x.open('GET','/api/name?uid='+encodeURIComponent(partyDeviceId()),true);
  x.onload=function(){if(x.status<200||x.status>=300){acctRenderButton();return}var d={};try{d=JSON.parse(x.responseText)}catch(e){acctRenderButton();return}if(d.name){myName=d.name;try{localStorage.setItem('audiocovePartyName',d.name)}catch(e){}}acctRenderButton()};
  x.onerror=function(){acctRenderButton()};x.send();
}
// partySetName is the single place the display name changes. While signed in it
// renames the account, so the sidebar chip, the listening feed and every other
// signed-in device agree; as a guest it just sets this device's name. Either
// way there is only ever one name in play.
function partySetName(n){
  n=(n||'').replace(/[<>]/g,'').trim().slice(0,24);if(!n)return;
  if(acct.user){
    acJSON('POST','/api/account/name',{name:n},function(code,d){if(code>=200&&code<300){acct.user.name=(d&&d.name)||n;myName=acct.user.name;try{localStorage.setItem('audiocovePartyName',acct.user.name)}catch(e){}partyClaimName(acct.user.name);partyRenderPanel();acctRenderButton();showToast('Name changed to '+acct.user.name)}else{showToast((d&&d.error)||'Could not change the name')}});
    return;
  }
  myName=n;try{localStorage.setItem('audiocovePartyName',n)}catch(e){}
  partyClaimName(n);partyRenderPanel();acctRenderButton();showToast('Name set to '+n);
}
function partyEditName(){
  var body='<input id="partyNameInput" class="modal-input" type="text" maxlength="24" placeholder="Your name" value="'+escapeAttr(partyMyName())+'">';
  openModal('Your name',body,'Save','btn-play',function(){var i=document.getElementById('partyNameInput');partySetName(i?i.value:'')});
}
// partyRandomReqPool builds a shuffled selection of tracks that spreads across
// the library's artists rather than showing the first songs in it. The first
// songs are whoever happened to be scanned first, which reads as the same few
// artists every time; one random song per shuffled artist gives a fresh spread
// on every open and still keeps the picker to a scrollable amount.
function partyRandomReqPool(max){
  var byArt={},artOrder=[],i,k;
  for(i=0;i<tracks.length;i++){var t=tracks[i];k=(t.artist?String(t.artist).trim():'')||('~'+(t.album?String(t.album).trim():''))||('@'+t.id);if(!byArt[k]){byArt[k]=[];artOrder.push(k)}byArt[k].push(t)}
  var order=shuffled(artOrder),used={},pool=[],round=0,ai;
  while(pool.length<max&&round<6){
    var touched=false;
    for(ai=0;ai<order.length&&pool.length<max;ai++){
      var list=byArt[order[ai]],un=[],j;
      for(j=0;j<list.length;j++)if(!used[list[j].id])un.push(list[j]);
      if(!un.length)continue;
      touched=true;
      var pick=un[Math.floor(Math.random()*un.length)];
      pool.push(pick);used[pick.id]=1;
    }
    round++;
    if(!touched)break;
  }
  for(i=0;i<tracks.length&&pool.length<max;i++){if(!used[tracks[i].id]){pool.push(tracks[i]);used[tracks[i].id]=1}}
  return pool;
}
// partyOpenRequestPicker is a small search over the library. It reuses the
// standard modal rather than a browser prompt, which several phone browsers
// refuse to show at all. With nothing typed it shows a random spread of the
// library (a fresh set every open); typing searches everything as usual.
function partyOpenRequestPicker(){
  if(!partyState.active){showToast('Requests open during a party');return}
  var body='<input id="partyReqSearch" class="modal-input" type="text" placeholder="Search songs" autocomplete="off" autocorrect="off"><div class="party-req-results" id="partyReqResults"></div>';
  openModal('Request a song',body,'Close','btn-ghost',null,true);
  var inp=document.getElementById('partyReqSearch'),res=document.getElementById('partyReqResults');
  var pool=null;
  function draw(){
    var q=(inp.value||'').toLowerCase().trim(),h='',n=0;
    var src=q?tracks:pool;
    if(!q&&!pool){pool=partyRandomReqPool(60);src=pool}
    for(var i=0;i<src.length&&n<60;i++){var t=src[i];if(q&&(t.title||'').toLowerCase().indexOf(q)<0&&(t.artist||'').toLowerCase().indexOf(q)<0)continue;n++;h+='<div class="party-req-result" data-id="'+t.id+'"><div class="party-req-result-meta"><div class="party-req-result-title">'+escapeHtml(t.title)+'</div><div class="party-req-result-artist">'+escapeHtml(t.artist)+'</div></div><span class="party-req-result-add">'+svg('plus')+'</span></div>'}
    res.innerHTML=h||'<div class="party-hint">No songs match.</div>';
  }
  inp.oninput=draw;draw();
  res.onclick=function(e){
    var row=(e.target&&e.target.closest)?e.target.closest('[data-id]'):null;if(!row)return;
    var t=trackById(row.getAttribute('data-id'));if(t)partyRequestSong(t);
    var m=res.closest?res.closest('.modal-backdrop'):null;if(m)m.remove();
  };
}
function partyRequestSong(t){
  var x=new XMLHttpRequest();x.open('POST','/api/party/request',true);x.setRequestHeader('Content-Type','application/json');
  x.onload=function(){if(x.status>=200&&x.status<300){showToast('Requested '+t.title);partyStatus()}else if(x.status===409){showToast('The party has ended')}else{showToast('Could not send the request')}};
  x.onerror=function(){showToast('Connection error')};
  x.send(JSON.stringify({track:t.id,by:partyMyName(),uid:partyDeviceId()}));
}
function partyVoteRequest(id){
  var x=new XMLHttpRequest();x.open('POST','/api/party/vote',true);x.setRequestHeader('Content-Type','application/json');
  x.onload=function(){partyStatus()};x.onerror=function(){};
  x.send(JSON.stringify({id:id,uid:partyDeviceId()}));
}
function partyWithdrawRequest(id){
  var x=new XMLHttpRequest();x.open('POST','/api/party/request/remove',true);x.setRequestHeader('Content-Type','application/json');
  x.onload=function(){partyStatus()};x.onerror=function(){};
  x.send(JSON.stringify({id:id,uid:partyDeviceId()}));
}
function partyPlayRequest(id){
  var r=null;for(var i=0;i<partyState.requests.length;i++)if(partyState.requests[i].id===id)r=partyState.requests[i];
  if(!r)return;var t=trackById(r.track);
  if(t){
    var qi=queue.indexOf(t.id);
    if(qi>=0){playQueuePos(qi)}
    else if(queue.length){var ins=(queuePos>=0&&queuePos<queue.length)?queuePos+1:queue.length;queue.splice(ins,0,t.id);if(queueShuffled){var oc=origQueue.indexOf(tracks[currentTrackIndex]?tracks[currentTrackIndex].id:null);origQueue.splice(oc>=0?oc+1:origQueue.length,0,t.id)}playQueuePos(ins)}
    else{playFromList([t],t.id)}
  }
  partyWithdrawRequest(id);
}
function partySendChat(){
  var inp=document.getElementById('partyChatInput');if(!inp)return;var text=(inp.value||'').trim();if(!text)return;
  if(!partyState.active){showToast('The chat opens when the party starts');return}
  inp.value='';partyChatPinned=true;
  var x=new XMLHttpRequest();x.open('POST','/api/party/chat',true);x.setRequestHeader('Content-Type','application/json');
  x.onload=function(){if(x.status>=200&&x.status<300){partyCancelReply();partyLoadChat()}else if(x.status===409){showToast('The party has ended')}};
  x.onerror=function(){showToast('Connection error')};
  x.send(JSON.stringify({text:text,name:partyMyName(),replyTo:partyState.replyTarget?partyState.replyTarget.id:''}));
}
function partyLoadChat(){
  var x=new XMLHttpRequest();x.open('GET','/api/party/chat',true);
  x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);partyState.chat=d.messages||[];partyState.chatRev=d.rev||0;partyRenderPanel()}catch(e){}}};
  x.onerror=function(){};x.send();
}
function partyTime(at){var d=new Date((Number(at)||0)*1000);if(isNaN(d.getTime()))return '';var h=d.getHours(),m=d.getMinutes();return h+':'+(m<10?'0':'')+m}
 function partyStatus(){var x=new XMLHttpRequest();x.open('GET','/api/party/status',true);x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);partyState.active=!!d.active;partyState.listeners=d.listeners||0;partyState.requests=d.requests||[];partyState.reqRev=d.reqRev||0;if((d.chatRev||0)!==partyState.chatRev){partyState.chatRev=d.chatRev||0;partyLoadChat()}if(d.active){partyState.lastEv={track:d.track||'',pos:Number(d.pos)||0,playing:!!d.playing,dur:Number(d.dur)||0};partyState.at=Date.now();partyState.isDj=amHost&&!!d.active}else{partyState.lastEv=null}partyRenderPanel()}catch(e){}}};x.send()}
// pairRow is a hidden escape hatch for the owner using the public address: it
// redeems a code and the server then treats this browser as the host. The row
// stays hidden until "I run this server" is tapped, so a guest does not look
// at an always-open code box they can never use. The code goes into a field
// inside the dialog rather than a browser prompt: window.prompt is ignored
// outright by several in-app browsers and shows nothing at all on a phone,
// which left the dialog looking like it was missing the box to type into.
function pairRow(){return '<div id="partyPairRow" class="party-hint" style="margin-top:10px;display:none">Running the server from somewhere else? Enter the pairing code from that computer&rsquo;s <b>Settings</b> to become the DJ here too.</div><div id="partyPairForm" style="display:none;gap:8px;align-items:center;margin-top:8px"><input id="partyPairInput" type="text" class="modal-input" style="margin-top:0;flex:1;min-width:0" placeholder="Pairing code" maxlength="6" autocomplete="off" autocapitalize="characters" autocorrect="off" spellcheck="false" inputmode="text"><button class="btn-ghost" id="partyPairBtn" style="flex-shrink:0">Redeem</button></div>'}
// pairFormVisible reports whether the code field is shown, and setPairFormVisible
// shows or hides it. Both stay wired to the elements in pairRow.
function pairFormVisible(){var f=document.getElementById('partyPairForm');return f&&f.style.display!=='none'}
function setPairFormVisible(show){
  var row=document.getElementById('partyPairRow'),f=document.getElementById('partyPairForm');
  if(row)row.style.display=show?'':'none';
  if(f)f.style.display=show?'flex':'none';
}
// bindPairForm wires the code field. Enter redeems as well as the button, which
// is how anyone typing a code expects it to behave.
function bindPairForm(){
  var inp=document.getElementById('partyPairInput'),btn=document.getElementById('partyPairBtn');
  if(!inp||!btn)return;
  if(amHost){var row=document.getElementById('partyPairRow'),form=document.getElementById('partyPairForm');if(row)row.style.display='none';if(form)form.style.display='none';return}
  btn.onclick=submitPairCode;
  inp.onkeydown=function(e){if(e.key==='Enter'||e.keyCode===13){e.preventDefault();submitPairCode()}};
}
function submitPairCode(){
  var inp=document.getElementById('partyPairInput');
  var code=inp?inp.value.trim():'';
  if(!code){showToast('Enter the pairing code first');if(inp)inp.focus();return}
  claimHostAsOwner(code);
}
function partyRenderPanel(){
  var sc=document.getElementById('partyStatusCard');
  if(!sc)return;
  var st=partyState;
  var t=null;if(st.lastEv&&st.lastEv.track)t=trackById(st.lastEv.track);
  var nowName=t?(escapeHtml(t.title)+' - '+escapeHtml(t.artist)):'Nothing playing yet';
  var h='';
  if(!st.active){
    if(amHost){h='<div class="party-lead">Start a listen party and every device connected to this server follows your playback in sync.</div><div class="party-hint">You are the DJ. Play any song as usual - the party follows you, and everyone hears it on their own device.</div><div class="party-cta"><button class="btn-play" id="partyStartBtn" type="button">'+svg('play')+' Start party</button></div>'}
    else{h='<div class="party-lead">No listen party is running right now.</div><div class="party-hint">Ask the person who runs the server to start one, then join from here so your playback follows the DJ.</div>'+pairRow()+'<div class="party-cta"><button class="btn-ghost" id="partyPairBtn2" type="button">'+svg('logout')+' I run this server</button></div>'}
  }else if(st.isDj){
    h='<div class="party-status">Live now</div><div class="party-song">'+nowName+'</div><div class="party-hint"><strong>'+st.listeners+'</strong> listening</div><div class="party-hint">Everyone is following your playback. You drive - play, pause, seek or pick a new song as usual.</div><div class="party-cta"><button class="btn-danger" id="partyStopBtn" type="button">'+svg('stop')+' Stop party</button></div>';
  }else if(st.joined){
    h='<div class="party-status">Following the DJ</div><div class="party-song">'+nowName+'</div><div class="party-hint"><strong>'+st.listeners+'</strong> listening</div><div class="party-hint">Your playback is synced to the DJ. Leave the party to control your own playback again.</div><div class="party-cta"><button class="btn-ghost" id="partyLeaveBtn" type="button">'+svg('logout')+' Leave party</button></div>';
  }else{
    h='<div class="party-status">Host is live now</div><div class="party-song">'+nowName+'</div><div class="party-hint"><strong>'+st.listeners+'</strong> listening</div><div class="party-hint">Join and your playback will follow the DJ in sync.</div><div class="party-cta"><button class="btn-play" id="partyJoinBtn" type="button">'+svg('groups')+' Join party</button></div>';
  }
  sc.innerHTML=h;
  var b;
  b=document.getElementById('partyStartBtn');if(b)b.onclick=partyStart;
  b=document.getElementById('partyStopBtn');if(b)b.onclick=partyStop;
  b=document.getElementById('partyJoinBtn');if(b)b.onclick=partyJoin;
  b=document.getElementById('partyLeaveBtn');if(b)b.onclick=partyLeave;
  b=document.getElementById('partyPairBtn2');if(b)b.onclick=promptHostPairing;
  bindPairForm();
  var nb=document.getElementById('partyNameBtn');if(nb)nb.innerHTML=svg('person')+' '+escapeHtml(partyMyName());
  partyRenderRequests();
  partyRenderChat();
  refreshNpPartyChip();
}
function partyRenderRequests(){
  var el=document.getElementById('partyReqList');if(!el)return;
  var st=partyState;
  if(!st.active){el.innerHTML='<div class="party-empty">Requests open when a party is running.</div>';return}
  var reqs=(st.requests||[]).slice().sort(function(a,b){return ((b.votes?b.votes.length:0)-(a.votes?a.votes.length:0))});
  if(!reqs.length){el.innerHTML='<div class="party-empty">'+(amHost?'No requests yet. Listeners can ask for a song from their device.':'No requests yet. Be the first to ask for a song.')+'</div>';return}
  var uid=partyDeviceId(),h='';
  for(var i=0;i<reqs.length;i++){
    var r=reqs[i],t=trackById(r.track),vs=r.votes||[],mine=false;
    for(var v=0;v<vs.length;v++)if(vs[v]===uid)mine=true;
    var title=t?escapeHtml(t.title):escapeHtml(r.track),artist=t?escapeHtml(t.artist):'';
    h+='<div class="party-req"><button class="party-req-vote'+(mine?' on':'')+'" data-vote="'+r.id+'" type="button" title="Vote for this song">'+svg('up')+'<span>'+vs.length+'</span></button>'
      +'<div class="party-req-meta"><div class="party-req-title">'+title+'</div><div class="party-req-sub">'+(artist?artist+' &middot; ':'')+'asked by '+escapeHtml(r.by||'Guest')+'</div></div>'
      +'<div class="party-req-actions">'+(amHost?'<button class="party-req-play" data-play="'+r.id+'" type="button" title="Play now">'+svg('play')+'</button>':'')
      +'<button class="party-req-x" data-remove="'+r.id+'" type="button" title="Remove">'+svg('close')+'</button></div></div>';
  }
  el.innerHTML=h;
  el.onclick=function(e){
    var t=(e.target&&e.target.closest)?e.target.closest('[data-vote],[data-play],[data-remove]'):null;if(!t)return;
    var vid=t.getAttribute('data-vote');if(vid){partyVoteRequest(vid);return}
    var pid=t.getAttribute('data-play');if(pid){partyPlayRequest(pid);return}
    var rid=t.getAttribute('data-remove');if(rid)partyWithdrawRequest(rid);
  };
}
// partyChatPinned tracks whether the reader is parked at the newest message.
// It is a memory of the user's own scrolling - sampled from real scroll events
// - rather than a measurement taken at render time, because the chat is rebuilt
// on every stream update and a render-time guess would keep yanking the view
// back to the bottom while someone is reading older messages.
var partyChatPinned=true,partyChatLastHtml='';
function partyChatOnScroll(){var el=document.getElementById('partyChatList');if(!el)return;partyChatPinned=(el.scrollHeight-el.scrollTop-el.clientHeight)<48}
function partyRenderChat(){
  var el=document.getElementById('partyChatList');
  var inp=document.getElementById('partyChatInput'),sb=document.getElementById('partyChatSend');
  if(inp)inp.disabled=!partyState.active;
  if(sb)sb.disabled=!partyState.active;
  if(!el)return;
  if(!el._pinned){el._pinned=true;el.addEventListener('scroll',partyChatOnScroll,false)}
  var msgs=partyState.chat||[];
  if(!partyState.active){partyState.replyTarget=null;var bar=document.getElementById('partyReplyBar');if(bar)bar.style.display='none';if(inp)inp.placeholder='Say something';el.innerHTML='<div class="party-empty">Chat opens when the party starts.</div>';return}
  if(!msgs.length){el.innerHTML='<div class="party-empty">No messages yet. Say hello.</div>';return}
  var pinned=partyChatPinned;
  var me=partyMyName(),uid=partyDeviceId(),h='',byId={},i,m;
  for(i=0;i<msgs.length;i++)byId[msgs[i].id]=msgs[i];
  for(i=0;i<msgs.length;i++){
    m=msgs[i];var mine=(m.who===me),rp='';
    if(m.replyTo){var rt=byId[m.replyTo];if(rt)rp='<div class="party-msg-reply" data-jump="'+m.replyTo+'" title="Jump to the message"><span class="party-msg-reply-who">'+escapeHtml(rt.who||'Guest')+'</span><span class="party-msg-reply-text">'+escapeHtml(rt.text||'')+'</span></div>'}
    var reacts=m.reactions||[],chips='';
    for(var ri=0;ri<reacts.length;ri++){var Rn=reacts[ri],cu=Rn.uids||[],cnt=cu.length,rmin=false;
      if(cnt){for(var rj=0;rj<cnt;rj++)if(cu[rj]===uid)rmin=true;
        chips+='<button type="button" class="party-react'+(rmin?' on':'')+'" data-react="'+m.id+'" data-e="'+Rn.emoji+'" title="'+Rn.emoji+'">'+Rn.emoji+'<i>'+cnt+'</i></button>'}
    }
    var foot=chips?'<div class="party-msg-foot">'+chips+'</div>':'';
    h+='<div class="party-msg'+(mine?' mine':'')+'" data-msgid="'+m.id+'"><div class="party-msg-head"><span class="party-msg-who">'+escapeHtml(m.who||'Guest')+'</span><span class="party-msg-time">'+partyTime(m.at)+'</span><button type="button" class="party-msg-rbtn" data-reply="'+m.id+'" title="Reply" aria-label="Reply">'+svg('reply')+'</button><button type="button" class="party-msg-rbtn party-reacta" data-react-open="'+m.id+'" title="Add a reaction" aria-label="Add a reaction">&#128578;</button></div>'+rp+'<div class="party-msg-text">'+escapeHtml(m.text||'')+'</div>'+foot+'</div>';
  }
  if(partyChatLastHtml===h){if(pinned)el.scrollTop=el.scrollHeight;return}
  el.innerHTML=h;
  partyChatLastHtml=h;
  el.onclick=function(e){
    var t=(e.target&&e.target.closest)?e.target.closest('[data-reply],[data-react-open],[data-react],[data-jump]'):null;if(!t)return;
    var rid=t.getAttribute('data-reply');if(rid){partyStartReply(rid);return}
    var ro=t.getAttribute('data-react-open');if(ro){partyOpenReact(ro,t);return}
    var re=t.getAttribute('data-react');if(re){partyReact(re,t.getAttribute('data-e'));return}
    var ju=t.getAttribute('data-jump');if(ju)partyJumpTo(ju);
  };
  if(pinned)el.scrollTop=el.scrollHeight;
}
// partyStartReply arms the compose input to answer a specific message and
// shows a small bar above it so it is obvious the send will be a reply.
function partyStartReply(id){
  if(!partyState.active){showToast('The chat opens when the party starts');return}
  var m=null;for(var i=0;i<partyState.chat.length;i++)if(partyState.chat[i].id===id)m=partyState.chat[i];
  if(!m)return;
  partyState.replyTarget={id:id,who:(m.who||'Guest'),text:(m.text||'').replace(/\r?\n/g,' ').slice(0,60)};
  var bar=document.getElementById('partyReplyBar');if(bar){bar.style.display='flex';var l=document.getElementById('partyReplyLabel');if(l)l.innerHTML=escapeHtml(partyState.replyTarget.who)+': '+escapeHtml(partyState.replyTarget.text)}
  var inp=document.getElementById('partyChatInput');if(inp){inp.focus();inp.placeholder='Reply to '+partyState.replyTarget.who}
}
function partyCancelReply(){
  partyState.replyTarget=null;
  var bar=document.getElementById('partyReplyBar');if(bar)bar.style.display='none';
  var inp=document.getElementById('partyChatInput');if(inp)inp.placeholder='Say something';
}
var partyReactList=['👍','❤️','😂','🎉','😮','😢','🔥','👏','🎵','😍','🙌','💜'];
function partyOpenReact(id,btn){
  var pop=document.getElementById('partyReactPop');if(!pop)return;
  var h='';for(var i=0;i<partyReactList.length;i++)h+='<button type="button" class="party-react-e" data-e="'+partyReactList[i]+'">'+partyReactList[i]+'</button>';
  pop.innerHTML=h;
  pop.setAttribute('data-id',id);
  pop.onclick=function(e){var t=(e.target&&e.target.closest)?e.target.closest('[data-e]'):null;if(!t)return;partyReact(pop.getAttribute('data-id'),t.getAttribute('data-e'))};
  var r=null;try{r=btn.getBoundingClientRect()}catch(e){}
  var w=188,ph=136;
  var left=r?Math.min(r.left,Math.max(8,window.innerWidth-w-8)):8;
  var top=r?r.bottom+6:(window.innerHeight-ph-8);if(r&&top+ph>window.innerHeight)top=Math.max(8,r.top-ph-6);
  pop.style.left=left+'px';pop.style.top=top+'px';
  pop.classList.add('show');
}
function partyReactOutside(e){
  var pop=document.getElementById('partyReactPop');if(!pop||!pop.classList.contains('show'))return;
  if(pop.contains(e.target)||(e.target.closest&&e.target.closest('[data-react-open],[data-react]')))return;
  pop.classList.remove('show');
}
function partyReact(id,emoji){
  var pop=document.getElementById('partyReactPop');if(pop)pop.classList.remove('show');
  var x=new XMLHttpRequest();x.open('POST','/api/party/chat/react',true);x.setRequestHeader('Content-Type','application/json');
  x.onload=function(){if(x.status>=200&&x.status<300){partyLoadChat()}else{showToast('Could not add reaction')}};
  x.onerror=function(){showToast('Connection error')};
  x.send(JSON.stringify({id:id,emoji:emoji,uid:partyDeviceId()}));
}
function partyJumpTo(id){
  var el=document.getElementById('partyChatList');if(!el)return;
  var tgt=el.querySelector('[data-msgid="'+id+'"]');
  if(tgt){
    try{tgt.scrollIntoView({behavior:'smooth',block:'center'})}catch(e1){try{tgt.scrollIntoView()}catch(e2){}}
    tgt.classList.add('flash');
    setTimeout(function(){tgt.classList.remove('flash')},1200);
  }
}
function partyStart(){var x=new XMLHttpRequest();x.open('POST','/api/party/start',true);x.onload=function(){if(x.status>=200&&x.status<300){partyState.active=true;partyState.isDj=true;partyState.joined=true;partyEnsureStream();partyDjBind(true);partyReportNow();partyRenderPanel();partyUpdateControls();showToast('Party started - everyone can join now')}else if(x.status===403){amHost=false;showToast('Only the person who runs the server can start a party');partyRenderPanel()}else{showToast('Could not start the party')}};x.onerror=function(){showToast('Connection error')};x.send()}
function partyStop(){var x=new XMLHttpRequest();x.open('POST','/api/party/stop',true);x.onload=function(){partyTeardown('The party has ended')};x.onerror=function(){partyTeardown(null)};x.send()}
// A guest in a party does not drive the music: the host does. Everything that
// would move playback somewhere else is switched off the moment they join, and
// stays off. Play and pause are left alone on purpose - that is the one thing a
// guest still needs, because a browser will refuse to start audio until the
// listener has pressed play at least once.
function partyUpdateControls(){
  var dis=partyState.joined&&!partyState.isDj;
  var ids=['shuffleBtn','prevBtn','nextBtn','loopBtn','seekSlider','muteBtn','volSlider'];
  for(var i=0;i<ids.length;i++){var el=document.getElementById(ids[i]);if(el)el.disabled=dis}
  // The play button is never disabled: it is how a guest unlocks audio, and a
  // greyed-out play button is indistinguishable from a broken one.
  var pb=document.getElementById('playBtn');if(pb)pb.disabled=false;
}
function partyClosePanel(){partyRenderPanel()}
// Browsers only allow audio to start from a gesture the listener made. Joining
// the party is exactly such a gesture, so the element is played here for a
// moment and then stopped. Without that, a guest has to find the play button
// before hearing anything and the usual conclusion is that the party is broken -
// and on a phone, where the party is actually used, pressing play later is
// refused outright. The clip is a moment of silence so nothing is heard.
function silentWavUrl(){
  if(partyState.unlockUrl)return partyState.unlockUrl;
  try{
    var rate=8000,samples=rate/10,data=samples*2,buf=new Uint8Array(44+data),v=new DataView(buf.buffer);
    var str=function(o,s){for(var i=0;i<s.length;i++)v.setUint8(o+i,s.charCodeAt(i))};
    str(0,'RIFF');v.setUint32(4,36+data,true);str(8,'WAVE');str(12,'fmt ');
    v.setUint32(16,16,true);v.setUint16(20,1,true);v.setUint16(22,1,true);
    v.setUint32(24,rate,true);v.setUint32(28,rate*2,true);v.setUint16(32,2,true);
    v.setUint16(34,16,true);str(36,'data');v.setUint32(40,data,true);
    // The samples are left as zeroes on purpose. At 16 bits that is true
    // silence; 8-bit PCM would have needed 128 in every byte and would have
    // played a burst of noise out of the listener's speakers.
    partyState.unlockUrl=URL.createObjectURL(new Blob([buf],{type:'audio/wav'}));
  }catch(e){}
  return partyState.unlockUrl||'';
}
function partyUnlockAudio(){
  try{
    // Only prime it if nothing real is loaded: a guest rejoining mid-track
    // already has the host's song in the element and must not lose it.
    if(!audio.src){
      var u=silentWavUrl();
      if(!u)return;
      audio.src=u;
    }
    // Left playing rather than paused on purpose. The point of it is to leave
    // the element unlocked so the stream can start the real song behind it.
    var pr=audio.play();
    if(pr&&typeof pr.then==='function')pr.then(function(){}).catch(function(){});
  }catch(e){}
}
// partyStartSong puts the DJ's song into the element and starts it. Called from
// inside the click that joins the party, so the one real gesture a listener
// ever gets is spent on the music rather than on a placeholder: a browser lets
// a media element that has been started this way keep playing for the rest of
// the session, which is what every later track then relies on.
function partyStartSong(t,ev,insideClick){
  if(audio.volume<=0.001){
    try{var sl=document.getElementById('volSlider');if(sl){sl.value=String(Math.round((lastVolume>0?lastVolume:0.8)*100));setVolume()}}catch(e){}
  }
  var f=partyState.follow;
  if(f){f.metaDone=false;f.seeking=true}
  try{audio.src='/audio/'+t.urlPath}catch(e){}
  if(insideClick)partyState.tapUnlocked=true;
  partyPlayNow(insideClick)
}
function partySeekTo(p){
  var d=Number(partyState.lastEv&&partyState.lastEv.dur)||0;
  if(d>1&&p>=d-1)p=Math.max(0,d-1);
  if(p<0)p=0;
  try{audio.currentTime=p}catch(e){}
}
function partyPlayNow(insideClick){
  try{
    partyState.stall=0;
    var pr=audio.play();
    if(pr&&typeof pr.then==='function')pr.then(function(){
      if(!insideClick)return;
      partyState.tapUnlocked=true;
      setPlayIcon(true);
    }).catch(function(){});
    setPlayIcon(true);
  }catch(e){}
}
function partyJoin(){
  partyState.joined=true;
  partyState.stall=0;
  // The click that joins is the listener's only real permission to make sound,
  // so the DJ's current song is loaded and started right here, inside it. Every
  // later track is then started by the stream, which a browser allows precisely
  // because this element was already unlocked by this click.
  var ev=partyState.lastEv,t=ev?trackById(ev.track||''):null;
  if(t){
    partyFollowLoad(ev,t);
    partyStartSong(t,ev,true);
  }else{
    partyUnlockAudio();
  }
  partyEnsureStream();
  partyUpdateControls();
  partyClosePanel();
  closeDrawer();
  setPlayIcon(!audio.paused);
  setTimeout(function(){if(partyState.joined&&audio.paused)showToast('Tap play if the music does not start')},1500)
}
function partyLeave(){partyTeardown(null);partyUpdateControls();partyClosePanel()}
function partyTeardown(msg){partyDjBind(false);if(partyState.stream){try{partyState.stream.close()}catch(e){};partyState.stream=null}partyFollowReset();partyState.active=false;partyState.isDj=false;partyState.joined=false;partyState.listeners=0;partyState.lastEv=null;partyState.tapUnlocked=false;partyState.stall=0;partyUpdateControls();if(msg)showToast(msg);partyRenderPanel()}
function partyDjBind(on){if(on){if(partyState.djTimer)return;partyState.djTimer=setInterval(partyReportNow,1000)}else{if(partyState.djTimer){clearInterval(partyState.djTimer);partyState.djTimer=null}}}
function partyReportNow(){if(!partyState.active||!partyState.isDj)return;var i=currentTrackIndex,t=tracks[i];if(!t||!t.id)return;var x=new XMLHttpRequest();x.open('POST','/api/party/report',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d.listeners!==undefined)partyState.listeners=d.listeners}catch(e){}}};x.onerror=function(){};x.send(JSON.stringify({trackId:t.id,pos:audio.currentTime||0,playing:!audio.paused,dur:audio.duration||0}))}
function partyEnsureStream(){if(partyState.stream)return;var es=new EventSource('/api/party/stream');partyState.stream=es;es.onmessage=function(e){var ev={};try{ev=JSON.parse(e.data)}catch(err){}partyOnStream(ev)};es.onerror=function(){}}
/* Listening is the "now playing" social feed: each device that opts in broadcasts
what it is listening to, and everyone on the server shares one live listeners[]
array kept fresh by /api/listen/stream. Device ids never appear in the feed -
rows carry the server's short public pid, likes are routed to exactly the one
device they were meant for, and the set of people is the source of truth, so a
device that goes quiet just falls away on its own. */
var listenOn=true,listenStream=null,listeners=[],myPid='',myLiked={},listenLast=Date.now(),hiddenListen={},myReacts={},reactPickerPid='',listenReacts=['\ud83d\udd25','\ud83d\ude02','\ud83d\ude2d','\ud83d\udc4d','\ud83c\udf89','\ud83d\ude0d','\ud83e\udd2f','\ud83d\ude4c'];
function listenBoot(){try{listenOn=localStorage.getItem('audiocoveBroadcast')!=='0'}catch(e){}try{hiddenListen=JSON.parse(localStorage.getItem('audiocoveHidden')||'{}')||{}}catch(e){hiddenListen={}}listenStreamBind();var lr=listenReport,le=['play','pause','ended','loadedmetadata'];for(var li=0;li<le.length;li++)audio.addEventListener(le[li],lr);setInterval(listenReport,30000);setInterval(function(){if(listenOn&&!audio.paused)listenReport()},5000);setInterval(listenResync,30000);window.addEventListener('pagehide',listenLeave);window.addEventListener('unload',listenLeave);window.addEventListener('pageshow',function(e){if(e&&e.persisted){listenReport();if(!(listenStream&&listenStream.readyState===EventSource.OPEN))listenResync()}});listenReport()}
function listenLeave(){if(!navigator.sendBeacon)return;try{navigator.sendBeacon('/api/listen/leave',new Blob([JSON.stringify({uid:partyDeviceId()})],{type:'application/json'}))}catch(e){}}
function listenResync(){try{var ok=listenStream&&listenStream.readyState===EventSource.OPEN&&(Date.now()-listenLast<45000);if(ok)return;if(listenStream)try{listenStream.close()}catch(e){}listenStream=null;listenStreamBind()}catch(e){}}
function listenReport(){if(!listenOn)return;var i=currentTrackIndex;if(i<0)return;var t=tracks[i];if(!t||!t.id)return;var x=new XMLHttpRequest();x.open('POST','/api/listen',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d&&d.pid)myPid=d.pid}catch(e){}updateNpListenBadge()}};x.onerror=function(){};var pos=audio.paused?0:Math.max(0,Math.floor(audio.currentTime||0));x.send(JSON.stringify({uid:partyDeviceId(),track:t.id,playing:!audio.paused,pos:pos}))}
function listenToggle(){listenOn=!listenOn;try{localStorage.setItem('audiocoveBroadcast',listenOn?'1':'0')}catch(e){}var x=new XMLHttpRequest();x.open('POST','/api/listen/setting',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(listenOn)listenReport()};x.onerror=function(){};x.send(JSON.stringify({uid:partyDeviceId(),broadcast:listenOn}));if(!listenOn)myPid='';showToast(listenOn?'Broadcasting what you play':'Broadcasting is off');renderListeningMain()}
function listenStreamBind(){if(listenStream)return;try{listenStream=new EventSource('/api/listen/stream?uid='+encodeURIComponent(partyDeviceId()));listenStream.onmessage=function(e){var ev={};try{ev=JSON.parse(e.data)}catch(err){}listenOnStream(ev)};listenStream.onerror=function(){}}catch(e){}}
function findListen(pid){for(var i=0;i<listeners.length;i++)if(listeners[i].pid===pid)return i;return -1}
function listenNorm(e){return {pid:e.pid,name:e.name,track:e.track,playing:!!e.playing,likes:Number(e.likes)||0,pos:Number(e.pos)||0,since:Number(e.since)||0,last:e.last||'',reacts:e.reacts||{}}}
function listenOnStream(ev){if(!ev||!ev.type)return;listenLast=Date.now();if(ev.type==='snapshot'){listeners=[];var sl=Array.isArray(ev.list)?ev.list:[];for(var si=0;si<sl.length;si++)listeners.push(listenNorm(sl[si]))}else if(ev.type==='now'){var k=findListen(ev.pid);if(k<0)listeners.push(listenNorm(ev));else{var n=listenNorm(ev);listeners[k]=n}}else if(ev.type==='myLikes'){myLiked={};var ml=Array.isArray(ev.likes)?ev.likes:[];for(var mi=0;mi<ml.length;mi++)myLiked[ml[mi]]=true}else if(ev.type==='likes'){var lc=Number(ev.count)||0,lt=ev.track;for(var li2=0;li2<listeners.length;li2++)if(listeners[li2].track&&listeners[li2].track===lt)listeners[li2].likes=lc}else if(ev.type==='react'){var rk=findListen(ev.pid);if(rk>=0)listeners[rk].reacts=ev.reacts||{}}else if(ev.type==='gone'){for(var g=listeners.length-1;g>=0;g--){if(listeners[g].pid===ev.pid)listeners.splice(g,1)}}else if(ev.type==='like'){showToast(escapeHtml((ev.by||'Someone')+' liked that song'))}updateNpListenBadge();renderListeningMain()}
function updateNpListenBadge(){var el=document.getElementById('npListenBadge');if(!el)return;var cur=currentTrackIndex>=0?tracks[currentTrackIndex]:null;var n=0;if(cur&&cur.id){for(var i=0;i<listeners.length;i++){var l=listeners[i];if(l.pid!==myPid&&l.track===cur.id&&l.playing)n++}}if(n>0){el.style.display='inline-flex';el.innerHTML=svg('equalizer')+' '+n+(n===1?' person is listening now':' people are listening now')}else{el.style.display='none'}}
function listenAvatarColor(pid){var n=0;for(var i=0;i<pid.length;i++)n=(n*31+pid.charCodeAt(i))>>>0;var hues=[210,160,275,20,45,95,130,330];return 'hsl('+hues[n%hues.length]+',62%,45%)'}
function listenLike(pid,track){var x=new XMLHttpRequest();x.open('POST','/api/listen/like',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d&&typeof d.liked==='boolean'){var tk=d.track||track;if(d.liked)myLiked[tk]=true;else if(myLiked[tk])delete myLiked[tk];if(typeof d.count==='number'){var k=findListen(pid);if(k>=0)listeners[k].likes=d.count}showToast(d.liked?'Liked':'Like removed');renderListeningMain();return}}catch(e){}showToast('Liked')}else{var d={};try{d=JSON.parse(x.responseText)}catch(e){}showToast((d&&d.error)||'Could not like that')}};x.onerror=function(){showToast('Connection error')};x.send(JSON.stringify({to:pid,uid:partyDeviceId()}))}
function listenFmtClock(sec){sec=Math.max(0,Math.floor(sec||0));var m=Math.floor(sec/60),s=sec%60;return m+':'+(s<10?'0':'')+s}
function listenFmtSince(sec){sec=Math.max(0,Math.floor(sec||0));if(sec<60)return sec+'s';var m=Math.floor(sec/60);if(m<60)return m+'m';return Math.floor(m/60)+'h '+(m%60)+'m'}
function listenSort(a,b){if(a.playing!==b.playing)return a.playing?-1:1;return (a.name||'').toLowerCase()<(b.name||'').toLowerCase()?-1:1}
function listenDeltaLabel(l){if(!l.playing||!l.track)return '';if(currentTrackIndex<0)return '';var cur=tracks[currentTrackIndex];if(!cur||cur.id!==l.track||audio.paused)return '';var d=Math.round((audio.currentTime||0)-(Number(l.pos)||0));if(Math.abs(d)<=2)return '\u00b7 in sync';return d>0?('\u00b7 '+d+'s behind'):('\u00b7 '+Math.abs(d)+'s ahead')}
function listenHide(pid){var l=listeners[findListen(pid)];var nm=l?(l.name||'Guest'):'this device';openModal('Hide this device?','<div>Hide <b>'+escapeHtml(nm)+'</b> from your listening feed? You can bring it back anytime with the "Show hidden" button.</div>','Hide','btn-danger',function(){hiddenListen[pid]=true;try{localStorage.setItem('audiocoveHidden',JSON.stringify(hiddenListen))}catch(e){}showToast('Device hidden');renderListeningMain();return true})}
function listenUnhideAll(){hiddenListen={};try{localStorage.setItem('audiocoveHidden','{}')}catch(e){}renderListeningMain()}
function listenReactPicker(pid){reactPickerPid=(reactPickerPid===pid?'':pid);renderListeningMain()}
function listenReact(pid,emoji){reactPickerPid='';var x=new XMLHttpRequest();x.open('POST','/api/listen/react',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d){myReacts[pid]=d.mine||'';var rk=findListen(pid);if(rk>=0&&d.reacts)listeners[rk].reacts=d.reacts}}catch(e){}}renderListeningMain()};x.onerror=function(){};x.send(JSON.stringify({to:pid,uid:partyDeviceId(),emoji:emoji}))}
function renderListeningMain(){if(currentView!=='listening')return;var c=document.getElementById('mainContent');if(!c)return;var st=c.scrollTop;renderListening(c);if(c.scrollHeight>=st)c.scrollTop=st}
function listenCardHtml(l){var t=l.track?trackById(l.track):null;var me=l.pid===myPid;var same=!me&&currentTrackIndex>=0&&tracks[currentTrackIndex]&&l.track===tracks[currentTrackIndex].id;var liked=l.track&&!!myLiked[l.track];var delta=same?listenDeltaLabel(l):'';var tagTxt=same?('Listening along'+(delta?' '+delta:'')):(l.playing?'Online':'Idle');var meta=[];if(l.playing&&l.track)meta.push(listenFmtClock(l.pos));if(l.playing&&l.since>=60)meta.push(listenFmtSince(l.since)+' in');if(!l.playing&&l.last){var lt=trackById(l.last);meta.push('last: '+escapeHtml(lt?lt.title:'that song'))}var reacts=l.reacts||{},chips='';for(var ri=0;ri<listenReacts.length;ri++){var em=listenReacts[ri],rc=Number(reacts[em])||0;if(rc<=0)continue;var mine=(myReacts[l.pid]===em);chips+='<button class="listen-react'+(mine?' mine':'')+'" data-emoji="'+escapeAttr(em)+'" type="button" title="React '+em+'">'+em+' <span>'+rc+'</span></button>'}var open=(reactPickerPid===l.pid);var picker='';if(open){picker='<div class="listen-react-pick">';for(var pi=0;pi<listenReacts.length;pi++){var pe=listenReacts[pi],pm=(myReacts[l.pid]===pe);picker+='<button class="listen-react'+(pm?' mine':'')+'" data-emoji="'+escapeAttr(pe)+'" type="button" title="React '+pe+'">'+pe+'</button>'}picker+='</div>'}var addBtn='<button class="listen-react-add'+(open?' on':'')+'" type="button" title="'+(open?'Close reactions':'React')+'">'+svg(open?'close':'plus')+'</button>';var art=t?'<img src="/api/cover?path='+encodeURIComponent(t.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'">':'';return '<div class="listen-card'+(me?' mine':'')+'" data-lpid="'+escapeAttr(l.pid)+'"><div class="listen-top"><div class="listen-face" style="background:'+listenAvatarColor(l.pid)+'">'+escapeHtml((''+((l.name||'G')['0'])))+'</div><div class="listen-who"><div class="listen-name">'+escapeHtml(l.name||'Guest')+(me?' <span class="pl-badge">you</span>':'')+'</div><div class="listen-status"><span class="listen-dot'+(l.playing?' on':'')+'"></span>'+(l.playing?'Listening now':'Paused')+'</div></div>'+(me?'':'<button class="listen-hide" type="button" title="Hide this device">'+svg('close')+'</button>')+'</div><div class="listen-track"><div class="listen-track-art">'+svg('note')+art+'</div><div class="listen-track-info"><div class="listen-song">'+escapeHtml(t?t.title:'Unknown song')+'</div><div class="listen-artist">'+escapeHtml(t?(t.artist||t.album||''):'')+'</div>'+(meta.length?'<div class="listen-meta">'+meta.join(' \u00b7 ')+'</div>':'')+'</div></div><div class="listen-foot"><span class="listen-tag'+(same?'':' dim')+'">'+svg('equalizer')+' '+tagTxt+'</span><div class="listen-btns"><button class="listen-btn listen-play" type="button" title="Play this song">'+svg('play')+' Play</button><button class="listen-btn listen-like'+(liked?' liked':'')+'" type="button" title="'+(liked?'Remove your like':'Like this song')+'">'+svg(liked?'heart':'heartOutline')+' '+(liked?(l.likes||'Liked'):(l.likes||'Like'))+'</button>'+addBtn+'</div></div>'+(chips?'<div class="listen-reacts">'+chips+'</div>':'')+picker+'</div>'}
function renderListening(c){var on=0,hiddenN=0,vis=[];for(var i=0;i<listeners.length;i++){if(listeners[i].playing)on++;if(hiddenListen[listeners[i].pid]){hiddenN++;continue}vis.push(listeners[i])}var h='<div class="view-header"><h2>'+svg('rss')+' Listening</h2><div class="view-actions">'+(hiddenN>0?'<button class="btn-ghost" id="listenHiddenBtn">Show '+hiddenN+' hidden</button>':'')+'<button class="btn-ghost listen-toggle" id="listenToggleBtn" title="Broadcast what you are listening to">'+svg('equalizer')+' '+(listenOn?'Broadcasting'+(on>1?' \u00b7 '+on+' now':''):'Broadcasting off')+'</button></div></div>';var myTrack=(currentTrackIndex>=0&&tracks[currentTrackIndex])?tracks[currentTrackIndex].id:'';var group=[],rest=[],mine=null;for(var v=0;v<vis.length;v++){var lv=vis[v];if(lv.pid===myPid){mine=lv;continue}if(myTrack&&lv.track===myTrack)group.push(lv);else rest.push(lv)}group.sort(listenSort);rest.sort(listenSort);var body='';if(!vis.length){body=emptyHtml('Nobody is broadcasting right now. Show what you listen to with the toggle above, and other devices that do the same will appear here.')}else{var restPart='';if(group.length){restPart+='<h3 class="listen-sub">'+svg('equalizer')+' Listening along with you</h3><div class="listen-grid">';for(var gi=0;gi<group.length;gi++)restPart+=listenCardHtml(group[gi]);restPart+='</div>'}if(rest.length){restPart+='<h3 class="listen-sub">Everyone else</h3><div class="listen-grid">';for(var rj=0;rj<rest.length;rj++)restPart+=listenCardHtml(rest[rj]);restPart+='</div>'}var others=group.length+rest.length;body+='<div class="listen-cols'+(mine&&others?' has-me':'')+'">';if(mine){body+='<div class="listen-col"><h3 class="listen-sub">'+svg('person')+' You</h3><div class="listen-grid">'+listenCardHtml(mine)+'</div></div>'}if(others){body+='<div class="listen-col">'+restPart+'</div>'}body+='</div>'}c.innerHTML=h+body;var cards=c.querySelectorAll('.listen-card');for(var ci=0;ci<cards.length;ci++){(function(cd){var pid=cd.getAttribute('data-lpid'),k=findListen(pid);if(k<0)return;var l=listeners[k];var pb=cd.querySelector('.listen-play');if(pb)pb.onclick=function(e){if(e)e.stopPropagation();var t2=l.track?trackById(l.track):null;if(t2)playFromList([t2],t2.id)};var lb=cd.querySelector('.listen-like');if(lb)lb.onclick=function(e){if(e)e.stopPropagation();listenLike(l.pid,l.track)};var hb=cd.querySelector('.listen-hide');if(hb)hb.onclick=function(e){if(e)e.stopPropagation();listenHide(l.pid)};var ab=cd.querySelector('.listen-react-add');if(ab)ab.onclick=function(e){if(e)e.stopPropagation();listenReactPicker(l.pid)};var rbs=cd.querySelectorAll('.listen-react');for(var bi=0;bi<rbs.length;bi++){(function(rb){var em=rb.getAttribute('data-emoji');rb.onclick=function(e){if(e)e.stopPropagation();listenReact(l.pid,em)}})(rbs[bi])}})(cards[ci])}var tg=document.getElementById('listenToggleBtn');if(tg)tg.onclick=listenToggle;var hb2=document.getElementById('listenHiddenBtn');if(hb2)hb2.onclick=listenUnhideAll}
// partyOnStream is every party update: the first one after connecting, then one
// per report from the DJ. A browser that only became the host after pairing up
// is the DJ as well, so it starts reporting here rather than waiting for a
// Start press it never made - without that, the party has no position to follow
// and everyone drifts.
function partyOnStream(ev){
 if(ev.active===false){
  var was=partyState.joined||partyState.active;
  partyFollowReset();
  partyState.active=false;partyState.isDj=false;partyState.joined=false;partyState.listeners=0;
  partyState.lastEv=null;partyState.tapUnlocked=false;partyState.stall=0;
  partyState.requests=[];partyState.chat=[];
  if(was)showToast('The party has ended');
  partyUpdateControls();partyRenderPanel();return
 }
 partyState.active=true;
 partyState.listeners=ev.listeners||0;
 partyState.requests=ev.requests||[];partyState.reqRev=ev.reqRev||0;
 if((ev.chatRev||0)!==partyState.chatRev){partyState.chatRev=ev.chatRev||0;partyLoadChat()}
 var dj=amHost;
 if(dj&&!partyState.isDj){partyState.isDj=true;partyDjBind(true);partyReportNow()}
 else partyState.isDj=dj;
 if(partyState.joined&&!dj){partyState.lastEv=ev;partyState.at=Date.now();partyFollowEv(ev)}
 partyUpdateControls();
 partyRenderPanel()
}
function partyFollowEv(ev){var t=trackById(ev.track||'');if(!t){partyFollowReset();return}if(partyState.follow&&partyState.follow.trackId===t.id){partyFollowTick();return}partyFollowReset();partyFollowLoad(ev,t);partyStartSong(t,ev,false)}
// partyFollowLoad sets up the follow state for a track and puts the song on
// screen. It deliberately does not start the audio: that is partyStartSong's
// job, because whether it may is decided by how the listener got here.
function partyFollowLoad(ev,t){
  var f={trackId:t.id,seeking:true,seekAt:0,timer:null,meta:null,metaDone:false,metaT:null};
  partyState.follow=f;
  f.meta=function(){if(partyState.follow===f)partyFollowMeta(f,ev)};
  audio.addEventListener('loadedmetadata',f.meta);
  // Metadata is not always announced for a source that is already cached or
  // already loaded, and a flag left waiting for an event that never arrives
  // is what used to leave a guest looking at the right song with the sound
  // never started and nothing to show for it. A second chance a moment later
  // costs nothing and closes that door for good.
  f.metaT=setTimeout(f.meta,1200);
  audio.addEventListener('error',function(){if(partyState.follow===f&&f.seeking){f.seeking=false;showToast('That song would not load')}});
  var idx=findTrackIndex(t.id);
  if(idx>=0)currentTrackIndex=idx;
  setTextMarquee(document.getElementById('playerTitle'),t.title);
  setArtistLabel(document.getElementById('playerArtist'),t.artist);
  var img=document.getElementById('playerCover'),def=document.getElementById('defaultIcon');
  img.style.display='none';def.style.display='block';
  img.onload=function(){img.style.display='block';def.style.display='none'};
  img.onerror=function(){img.style.display='none';def.style.display='block'};
  img.src='/api/cover?path='+encodeURIComponent(t.id);
  try{audio.playbackRate=1}catch(e){}
  f.timer=setInterval(partyFollowTick,1000);
  return f
}
function partyFollowMeta(f,ev){
  if(partyState.follow!==f)return;
  if(f.metaT){clearTimeout(f.metaT);f.metaT=null}
  if(f.metaDone)return;
  f.metaDone=true;
  partySeekTo(Number(ev.pos)||0);
  f.seeking=false;
  f.seekAt=Date.now();
  setPlayIcon(!audio.paused);
  var t=trackById(ev.track||'');
  if(t)markPlaying(t.id);
  refreshNowPlayingUI()
}
// partyFollowTick is what keeps a guest level with the DJ. It runs once a
// second and compares where this device is with where the host said it was,
// extrapolated for the time since the update arrived.
//
// The correction is deliberately split in two. A small gap is eased out by
// playing a little fast or slow, which nobody hears. Only a gap big enough to
// sound like a different moment in the song is jumped, and a jump is not
// retried for a few seconds: repeatedly seeking is what made a long party
// stutter and lurch, and it was never the drift that needed fixing so much as
// the correcting.
function partyFollowTick(){
  var f=partyState.follow;
  if(!f||!partyState.active)return;
  if(f.seeking)return;
  var ev=partyState.lastEv;
  if(!ev)return;
  var dt=Math.max(0,(Date.now()-(partyState.at||Date.now()))/1000);
  var target=Number(ev.pos)+(ev.playing?dt:0);
  var cur=audio.currentTime||0;
  if(ev.playing){
    if(!partyState.tapUnlocked){
      try{if(!audio.paused)audio.pause()}catch(e){}
      partyState.stall++;
      if(partyState.stall>2){partyState.stall=0;showToast('Your browser is blocking playback - tap play to join the music')}
    }else if(audio.paused){
      partyState.stall++;
      if(partyState.stall>2){partyState.stall=0;showToast('Playback paused - tap play to keep listening')}
      audio.play().catch(function(){});
    }else partyState.stall=0;
  }else{
    try{if(!audio.paused)audio.pause()}catch(e){}
    partyState.stall=0;
  }
  var dx=target-cur;
  var now=Date.now();
  if(!f.seekAt)f.seekAt=0;
  // Only a guest that is genuinely rolling is corrected. A listener whose
  // browser has not let the sound through, or who has paused, must not have
  // their position chased: seeking a stopped element is how one quiet client
  // turns into a stream of requests for the same song, and it moves them
  // further from the music rather than closer to it.
  if(!(ev.playing&&partyState.tapUnlocked&&!audio.paused&&!audio.seeking)){
    try{audio.playbackRate=1}catch(e){}
    return
  }
  if(Math.abs(dx)>4&&(f.jumps===0||now-f.seekAt>5000)){
    // Too far gone to creep back: jump, then leave it alone for a few seconds
    // so the device can actually fetch the part of the file it moved to.
    f.seekAt=now;
    f.seeking=true;
    try{audio.currentTime=Math.max(0,target)}catch(e){}
    try{audio.playbackRate=1}catch(e){}
    setTimeout(function(){if(partyState.follow===f)f.seeking=false},900);
    return;
  }
  if(Math.abs(dx)>1.5){
    // Between the two: too big to ease, too small to be worth a jump. Half a
    // step of speed keeps closing it without the click of a seek.
    try{audio.playbackRate=dx>0?(dx>3?1.1:1.05):(dx<-3?0.9:0.95)}catch(e){}
    return;
  }
  if(ev.playing&&partyState.tapUnlocked){
    try{audio.playbackRate=dx>0.25?1.03:(dx<-0.25?0.97:1)}catch(e){}
  }else{
    try{audio.playbackRate=1}catch(e){}
  }
}
function partyFollowReset(){if(partyState.follow){var f=partyState.follow;if(f.timer){clearInterval(f.timer)}if(f.meta){audio.removeEventListener('loadedmetadata',f.meta)}if(f.metaT){clearTimeout(f.metaT)}try{audio.playbackRate=1}catch(e){}partyState.follow=null}}
function paintRange(el){var mn=parseFloat(el.min||'0')||0,mx=parseFloat(el.max||'100')||100,v=parseFloat(el.value||'0')||0;var pct=mx>mn?Math.max(0,Math.min(100,((v-mn)/(mx-mn))*100)):0;el.style.setProperty('--fill',pct+'%')}
function showToast(s){var t=document.getElementById('toast');t.innerHTML=escapeHtml(s);t.className='toast show';clearTimeout(t._t);t._t=setTimeout(function(){t.className='toast'},2200)}
// Sleep timer. Pauses playback when a countdown ends, or at the end of the
// current track. It lives on the now-playing view and is purely local: it never
// touches the party, it just pauses this device.
function sleepOption(label,val,sel){return '<button class="btn-ghost" data-sleep="'+val+'" style="flex:1 1 auto;justify-content:center'+(sel?';border-color:var(--accent);color:var(--accent);background:rgba(var(--accent-rgb),.12)':'')+'">'+label+'</button>'}
function openSleepTimer(){
  var active=sleepDeadline>0||sleepAtEnd,curMin=sleepDeadline>0?sleepMinutes:0;
  var body='<div style="color:var(--text-dim);font-size:13px;line-height:1.5;margin-bottom:12px">Playback pauses when the timer ends, so you can drift off to an album.</div><div style="display:flex;flex-wrap:wrap;gap:8px">'+sleepOption('5 min','5',curMin===5)+sleepOption('10 min','10',curMin===10)+sleepOption('15 min','15',curMin===15)+sleepOption('20 min','20',curMin===20)+sleepOption('30 min','30',curMin===30)+sleepOption('45 min','45',curMin===45)+sleepOption('1 hour','60',curMin===60)+sleepOption('End of track','end',sleepAtEnd)+'</div>'+(active?'<button class="btn-danger" data-sleep="off" style="margin-top:12px;width:100%">Turn off sleep timer</button>':'');
  var back=openModal('Sleep timer',body,'Close','btn-ghost',null,true);
  back.addEventListener('click',function(e){var el=(e.target&&e.target.closest)?e.target.closest('[data-sleep]'):null;if(!el)return;var v=el.getAttribute('data-sleep');if(v==='off'){sleepCancel();showToast('Sleep timer off')}else if(v==='end'){sleepStartEnd()}else{sleepStart(parseInt(v,10))}back.remove()});
}
function sleepStart(min){if(!(min>0))return;sleepAtEnd=false;sleepMinutes=min;sleepDeadline=Date.now()+min*60000;if(sleepTimerId)clearInterval(sleepTimerId);sleepTimerId=setInterval(sleepTick,1000);refreshSleepUI();showToast('Sleep timer set for '+min+' min')}
function sleepStartEnd(){sleepAtEnd=true;sleepMinutes=0;sleepDeadline=0;if(sleepTimerId){clearInterval(sleepTimerId);sleepTimerId=null}refreshSleepUI();showToast('Will pause at the end of this track')}
function sleepCancel(){sleepAtEnd=false;sleepMinutes=0;sleepDeadline=0;if(sleepTimerId){clearInterval(sleepTimerId);sleepTimerId=null}refreshSleepUI()}
function sleepTick(){if(sleepDeadline&&Date.now()>=sleepDeadline){sleepFire('Sleep timer: playback paused');return}refreshSleepUI()}
function sleepFire(msg){sleepCancel();try{if(!audio.paused)audio.pause()}catch(e){}setPlayIcon(false);showToast(msg)}
function refreshSleepUI(){var b=document.getElementById('npSleepBtn');if(!b)return;var on=sleepDeadline>0||sleepAtEnd;b.className='np-ibtn'+(on?' active':'');if(sleepDeadline>0){var s=Math.max(0,Math.round((sleepDeadline-Date.now())/1000));b.title='Sleep timer: '+Math.floor(s/60)+':'+('0'+(s%60)).slice(-2)+' left'}else if(sleepAtEnd){b.title='Sleep timer: end of track'}else{b.title='Sleep timer'}}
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
// A fresh server has no music folder until the owner picks one in Settings.
// Only the host's page is ever told: /api/info adds musicDirSet to a host
// request, so a guest sees neither the settings wording nor the prompt.
var musicDirSet=null,musicPrompted=false;
function setMusicFolderState(set){
  if(typeof set!=='boolean'||musicDirSet===set)return;
  musicDirSet=set;
  if(set!==false)return;
  maybePromptMusicFolder();
  // The empty view may already be on screen with the generic wording, so
  // repaint it now that this browser knows it is the owner.
  if(appBooted&&currentView&&!tracks.length)renderView(currentView,currentParam);
}
function maybePromptMusicFolder(){
  if(musicPrompted||musicDirSet!==false)return;
  musicPrompted=true;
  openModal('Choose a music folder','<div style="font-size:13.5px;line-height:1.65;color:var(--text-faint)">Audiocove has no music folder yet, so there is nothing to play.<div style="height:8px"></div>Open <b style="color:var(--text)">Settings</b> and press <b style="color:var(--text)">Browse</b> to point it at the folder on this computer that holds your music. Every phone, tablet and TV on your network can then play it.</div>','Open Settings','btn-play',function(close){close();openSettings()});
}
function emptyLibraryMsg(){
  if(musicDirSet===false)return 'No music folder is chosen yet. Open Settings and press Browse to pick the folder that holds your music.';
  return 'No music yet. Put audio files in the music folder, then refresh.';
}
// Saving a folder is the moment the library should appear, so it is loaded here
// rather than left to the restart that follows: the restart reloads the page
// only once the server answers again, which on a large library is minutes, and
// until then the host was still looking at the empty page from before the save.
function adoptSavedMusicFolder(){
  setMusicFolderState(true);
  watchScanProgress();
  reloadLibrary();
}
function sec(title,cnt,body){return '<div class="sec"><div class="sec-title">'+escapeHtml(title)+(cnt?'<span class="cnt">'+cnt+'</span>':'')+'</div>'+body+'</div>'}
function playCount(id){return stats.plays[id]||0}
// trackIndexMap mirrors tracks by id. These two lookups used to walk the whole
// array, which on a large library turned every queue step, every "now playing"
// refresh and every recently-played render into a full scan of tens of thousands
// of entries.
var trackIndexMap=Object.create(null);
function trackById(id){var i=trackIndexMap[id];return (i===undefined)?null:tracks[i]}
function indexOfTrack(id){var i=trackIndexMap[id];return i===undefined?-1:i}
function updateNav(v){var map={home:'home',songs:'songs',albums:'albums',albumDetail:'albums',artists:'artists',artistDetail:'artists',folders:'folders',folderDetail:'folders',genres:'genres',genreDetail:'genres',favorites:'favorites',playlists:'playlists',playlistDetail:'playlists',recent:'recent',mixes:'mixes',nowplaying:'nowplaying',queue:'queue',party:'party',listening:'listening'};var id=map[v]||'home';var a=['home','songs','albums','artists','folders','genres','favorites','playlists','recent','mixes','nowplaying','queue','party','listening'];for(var i=0;i<a.length;i++){var e=document.getElementById('nav-'+a[i]);if(e)e.className='nav-item'+(a[i]===id?' active':'')}}
function toggleDrawer(){var sb=document.getElementById('sidebarEl'),ov=document.getElementById('drawerBackdrop');var open=sb.classList.toggle('open');if(ov)ov.classList.toggle('show',open)}
function closeDrawer(){var sb=document.getElementById('sidebarEl');if(sb)sb.classList.remove('open');var ov=document.getElementById('drawerBackdrop');if(ov)ov.classList.remove('show')}
function navigate(v,p,replace){p=p||null;closeDrawer();saveScroll();var hash='#'+v+(p?'/'+encodeURIComponent(p):'');if(historyOK&&!replace)window.history.pushState({view:v,param:p},'',hash);else if(!historyOK)window.location.hash=hash;scrollPositions[scrollKey(v,p)]=0;renderView(v,p)}
window.onpopstate=function(e){if(e.state&&e.state.view)renderView(e.state.view,e.state.param);else routeFromHash()};
function routeFromHash(){var h=window.location.hash.substring(1),parts=h.split('/'),v=parts[0]||'home';if((v==='albumDetail'||v==='playlistDetail'||v==='artistDetail')&&parts.length>1)renderView(v,decodeURIComponent(parts.slice(1).join('/')));else renderView(v,null)}
// The library arrives in pages instead of one huge response. On a large library
// a single payload is megabytes of JSON: the phone has to buffer all of it and
// parse it before anything renders, which is exactly the freeze we are trying to
// remove. Paging lets the first screen paint as soon as the first page lands,
// and the rest streams in behind it. Pages are also served gzipped, which cuts
// the bytes on the wire by roughly eight to one.
var LIB_PAGE=2000,libLoading=false,libToken=0,keepCurrentId=null;
function reindexTracks(){trackIndexMap=Object.create(null);for(var i=0;i<tracks.length;i++)trackIndexMap[tracks[i].id]=i}
function refreshSongs(after){
  if(libLoading)return;
  libLoading=true;
  var myToken=++libToken,got=0,first=true,done=false;
  function finish(){
    if(done)return;
    done=true;
    libLoading=false;
    if(after)after();
  }
  function fail(msg){
    if(done)return;
    done=true;
    libLoading=false;
    showToast(msg);
  }
  function loadPage(offset){
    var x=new XMLHttpRequest();
    x.open('GET','/api/songs?offset='+offset+'&limit='+LIB_PAGE,true);
    x.onload=function(){
      if(myToken!==libToken)return;
      if(x.status<200||x.status>=300){fail('Could not load music library');return}
      var d;
      try{d=JSON.parse(x.responseText)}catch(e){fail('Could not read library');return}
      var page=(d&&d.tracks)?d.tracks:(Array.isArray(d)?d:[]);
      if(first){
        // Keep the current song selected across a reload. The tracks array is
        // rebuilt, so the old index means nothing afterwards, but the id still
        // identifies the same song and the index can be looked up again once the
        // pages have landed. Without this, refreshing the library while music was
        // playing left the player with no current track and lost the resume
        // position on the next reload.
        var keepId=(currentTrackIndex>=0&&tracks[currentTrackIndex])?tracks[currentTrackIndex].id:null;
        tracks=[];
        currentTrackIndex=-1;
        keepCurrentId=keepId;
        first=false;
      }
      for(var i=0;i<page.length;i++)tracks.push(page[i]);
      got+=page.length;
      reindexTracks();
      // Older servers ignore the paging parameters and answer with a plain
      // array, which has no partial flag, so that also lands here and finishes.
      if(!d.partial||!page.length){
        if(keepCurrentId){
          var back=indexOfTrack(keepCurrentId);
          if(back>=0)currentTrackIndex=back;
        }
        // Songs have arrived, so whatever was being waited on is over.
        stopScanWatch();
        finish();
        return;
      }
      // Repaint with what has arrived so far, then ask for the next page. The
      // user sees the library grow rather than a blank screen.
      if(after)after();
      loadPage(got);
    };
    x.onerror=function(){if(myToken===libToken)fail('Connection error')};
    x.send();
  }
  loadPage(0);
}
// Pointing the server at a different folder means it reads the tag of every
// file before it has anything to serve, which on a large library over an
// external drive is minutes during which the page has nothing to show. That
// read used to look like a broken app, so the count of songs found so far is
// put on screen for as long as it is happening, and taken away when it is not.
var scanWatch=null;
function watchScanProgress(){
  if(scanWatch)return;
  scanWatch=setInterval(pollScanProgress,1000);
  pollScanProgress();
}
function stopScanWatch(){
  if(scanWatch){clearInterval(scanWatch);scanWatch=null}
  var o=document.getElementById('scanOverlay');
  if(o)o.remove();
}
// The overlay is built once and only its text is updated. Rebuilding it every
// poll would recreate the spinner, so the animation would stutter once a second.
function scanOverlay(sub){
  var o=document.getElementById('scanOverlay');
  if(!o){
    // A restart or shutdown may already be showing its own overlay; only one
    // full-screen message should ever be up.
    clearOverlay();
    o=document.createElement('div');
    o.id='scanOverlay';
    o.className='overlay';
    o.innerHTML='<div class="overlay-spin"></div><div class="overlay-title">Building your library</div><div class="overlay-sub" id="scanSub"></div>';
    document.body.appendChild(o);
  }
  var s=document.getElementById('scanSub');
  if(s)s.textContent=sub;
}
function pollScanProgress(){
  var x=new XMLHttpRequest();
  x.open('GET','/api/scanprogress',true);
  x.onload=function(){
    if(x.status<200||x.status>=300)return;
    var d;
    try{d=JSON.parse(x.responseText)}catch(e){return}
    // Busy means a scan is running, or nothing is indexed yet and none has
    // finished: a folder with no music in it is ready, not busy, so the page
    // does not sit behind a spinner forever.
    var busy=!!d.scanning||(!d.ready&&!d.songs&&!d.found);
    if(!busy){
      stopScanWatch();
      // The page loaded while the index was still empty. The periodic library
      // sync would normally notice the finished scan, but it samples the
      // revision every few seconds and can miss the one change it needs, so ask
      // for the library once more now that there is something to find.
      if(d.songs&&!tracks.length)reloadLibrary();
      return;
    }
    // During a scan the running count is what is moving, so it leads. Once it
    // stops, fall back to what the index holds.
    var n=d.scanning?d.found:d.songs;
    var sub=n?n+' songs so far. ':'';
    sub+='Reading tags can take a few minutes on a large folder. Playback resumes as soon as it is done.';
    scanOverlay(sub);
  };
  x.onerror=function(){};
  x.send();
}
function syncLibrary(){var x=new XMLHttpRequest();x.open('GET','/api/scancheck',true);x.onload=function(){if(x.status>=200&&x.status<300){try{var d=JSON.parse(x.responseText);if(d.rev===undefined&&d.news===undefined)return;var nd=(d.news===undefined?0:d.news);if(!syncSeen){syncSeen=true;libRev=d.rev||0;newsRev=nd;return}if(d.rev!==undefined&&d.rev!==libRev){libRev=d.rev;refreshSongs(function(){renderView(currentView,currentParam)})}if(nd!==newsRev){newsRev=nd;fetchNews()}}catch(e){}}};x.onerror=function(){};x.send()}
function fetchNews(){var x=new XMLHttpRequest();x.open('GET','/api/news',true);x.onload=function(){if(x.status>=200&&x.status<300){try{showLibraryNews(JSON.parse(x.responseText))}catch(e){}}};x.send()}
function showLibraryNews(n){var adds=(n.adds||[]).length,removed=n.removed||0;var msg=adds>0?'New music added. Refresh to update the library.':(removed>0?'Music removed. Refresh to update the library.':'');if(!msg)return;var t=document.getElementById('toast');clearTimeout(t._t);t.innerHTML='<div class="toast-line">'+msg+'</div><div class="toast-actions"><button class="toast-btn ghost" type="button">Dismiss</button><button class="toast-btn" type="button">Refresh</button></div>';t.className='toast show';var btns=t.getElementsByClassName('toast-btn');btns[0].onclick=function(e){if(e)e.stopPropagation();dismissNews()};btns[1].onclick=function(e){if(e)e.stopPropagation();dismissNews();refreshLibraryNow()};t._t=setTimeout(function(){t.className='toast'},10000)}
function dismissNews(){var t=document.getElementById('toast');clearTimeout(t._t);t.className='toast'}
// reloadLibrary re-reads the server's library and redraws the current view. It
// used to call location.reload(), which does nothing inside the Android WebView
// - the page keeps the same document, so the button looked dead. Re-fetching is
// also nicer than a full reload everywhere else: playback is not interrupted and
// the open view survives.
function reloadLibrary(after){
  libRev=-1;
  syncSeen=true;
  newsRev=-1;
  refreshSongs(function(){
    if(after)after();
    renderView(currentView,currentParam);
  });
}
function refreshLibraryNow(){
  reloadLibrary(function(){showToast('Library updated')});
  var x=new XMLHttpRequest();
  x.open('GET','/api/scancheck',true);
  x.onload=function(){
    if(x.status>=200&&x.status<300){
      try{
        var d=JSON.parse(x.responseText);
        libRev=d.rev||0;
        newsRev=(d.news===undefined)?0:d.news;
      }catch(e){}
    }
  };
  x.onerror=function(){};
  x.send();
}
function init(){applyTheme(readTheme());applyAccent(readAccent());attachRowLoader();setupTopBtn();initTvNavigation();refreshDlStatus();var tb=document.getElementById('themeBtn');if(tb)tb.onclick=toggleTheme;loadFavorites();loadMyName();loadPlaylists();loadStats();setInterval(syncLibrary,5000);pushStream();listenBoot();setupSeekSlider();bindProgressResync();loadVolume();audio.addEventListener('timeupdate',syncTimeUI);audio.addEventListener('loadedmetadata',syncTimeUI);audio.addEventListener('seeked',syncTimeUI);document.getElementById('muteBtn').onclick=toggleMute;document.getElementById('settingsBtn').onclick=openSettings;updateSettingsBtn();bindMediaSession();audio.addEventListener('play',function(){saveSession(true)});audio.addEventListener('pause',function(){saveSession(false);setPlayIcon(false);if(partyState.isDj)partyReportNow()});audio.addEventListener('ended',function(){
   // The sleep timer's "end of track" mode stops here instead of moving on.
   if(sleepAtEnd){sleepFire('Sleep timer: paused at the end of the track');return}
   // A guest hears the DJ's song finish and must do nothing at all. Any local
   // step forward here fought the party update arriving at the same moment,
   // which is what left a long-running party audibly jumping about.
   if(partyState.joined&&!partyState.isDj)return;
  if(loopMode===2){audio.currentTime=0;audio.play();saveSession(true);return}
  var next=queuePos+1;
  if(next>=queue.length&&loopMode===1)next=0;
  if(next<queue.length){playQueuePos(next);return}
  // The queue is finished. Rather than going silent, it keeps going on its own
  // with random songs so an album, an artist or a shuffled queue runs on
  // instead of stopping.
  if(keepPlayingOn()){
    playQueuePos(queuePos+1);
    return;
  }
  setPlayIcon(false);
  saveSession(false);
});var retryCount=0;audio.addEventListener('play',function(){retryCount=0;setPlayIcon(true);if(partyState.isDj)partyReportNow()});audio.addEventListener('error',function(){if(!audio.src)return;retryCount++;if(retryCount>6)return;setTimeout(function(){if(audio.paused){if(queuePos>=0&&queuePos+1<queue.length)playQueuePos(queuePos+1);else{audio.load();audio.play()}}},1500)});setInterval(function(){if(!audio.paused)saveSession(true)},5000);try{if(navigator.sendBeacon){setInterval(function(){navigator.sendBeacon('/api/keepalive')},15000);window.addEventListener('pagehide',function(){navigator.sendBeacon('/api/keepalive')})}}catch(e){}try{var devId=(function(){try{if(!localStorage.getItem('ac_cid'))localStorage.setItem('ac_cid',Math.random().toString(36).slice(2)+Date.now().toString(36));return localStorage.getItem('ac_cid')}catch(e){return 'd'+Math.random().toString(36).slice(2)+Date.now().toString(36)}})();(function pingConn(){try{if(navigator.sendBeacon){navigator.sendBeacon('/api/conn/ping',new Blob([JSON.stringify({id:devId})],{type:'application/json'}))}else{var xp=new XMLHttpRequest();xp.open('POST','/api/conn/ping',true);xp.setRequestHeader('Content-Type','application/json');xp.send(JSON.stringify({id:devId}))}}catch(e){}setTimeout(pingConn,12000)})();var pingGone=function(){try{if(navigator.sendBeacon){navigator.sendBeacon('/api/conn/ping',new Blob([JSON.stringify({id:devId,gone:true})],{type:'application/json'}))}else{var xg=new XMLHttpRequest();xg.open('POST','/api/conn/ping',true);xg.setRequestHeader('Content-Type','application/json');xg.send(JSON.stringify({id:devId,gone:true}))}}catch(e){}};window.addEventListener('pagehide',pingGone)}catch(e){}if(isLocal()){setInterval(function(){var xc=new XMLHttpRequest();xc.open('GET','/api/config',true);xc.onload=function(){if(xc.status>=200&&xc.status<300){try{var dc=JSON.parse(xc.responseText);var el=document.getElementById('connCount'),qn=document.getElementById('connCountNum');if(el&&qn){if(dc.connections!==undefined){qn.textContent=dc.connections||0;el.style.display='flex'}else{el.style.display='none'}}}catch(e){}}};xc.send()},5000)}var xhr=new XMLHttpRequest();xhr.open('GET','/api/info',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){try{applyServerInfo(JSON.parse(xhr.responseText))}catch(e){}}};xhr.onerror=function(){};xhr.send();refreshSongs(restoreSessionThenGo)}
function restoreSessionThenGo(){restoreSession();routeFromHash();
// Nothing loaded means the index is empty, which after a folder change means a
// scan is under way. Start watching it so the wait is explained rather than
// showing the empty-library message while the server reads every tag.
if(!tracks.length)watchScanProgress()}
function saveSession(playing){if(currentTrackIndex<0||!tracks.length||!audio.src)return;var t=tracks[currentTrackIndex];var ids=[];for(var i=0;i<queue.length;i++)ids.push(queue[i]);var s={id:t.id,time:audio.currentTime||0,dur:audio.duration||0,playing:!!playing,queueIds:ids,ts:Date.now()};try{localStorage.setItem('audiocoveSession',JSON.stringify(s))}catch(e){}}
function restoreSession(){var s=null;try{s=JSON.parse(localStorage.getItem('audiocoveSession')||'null')}catch(e){}if(!s||!s.id)return;var idx=findTrackIndex(s.id);if(idx<0)return;var t=tracks[idx];var q=[];if(Array.isArray(s.queueIds)){for(var i=0;i<s.queueIds.length;i++){if(findTrackIndex(s.queueIds[i])>=0&&q.indexOf(s.queueIds[i])<0)q.push(s.queueIds[i])}}if(!q.length)q.push(t.id);var p=q.indexOf(t.id);if(p<0)p=0;queue=q;queuePos=p;currentTrackIndex=idx;var img=document.getElementById('playerCover'),def=document.getElementById('defaultIcon');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};var coverUrl='/api/cover?path='+encodeURIComponent(t.id);img.src=coverUrl;setTextMarquee(document.getElementById('playerTitle'),t.title);setArtistLabel(document.getElementById('playerArtist'),t.artist);audio.src='/audio/'+t.urlPath;setPlayIcon(false);markPlaying(t.id);refreshNowPlayingUI();updateMediaSession(t,coverUrl);var resume=!!s.playing,needTime=s.time>0?''+s.time:'',applied=false,appliedTimer=null;function applySession(){if(applied)return;applied=true;if(appliedTimer){clearTimeout(appliedTimer);appliedTimer=null}audio.removeEventListener('loadedmetadata',applySession,false);var cur=tracks[currentTrackIndex];if(!cur||cur.id!==t.id)return;if(needTime){try{audio.currentTime=parseFloat(needTime)}catch(e){}}if(resume){setPlayLoading(true);audio.play().then(function(){setPlayLoading(false);setPlayIcon(true)}).catch(function(){setPlayLoading(false);setPlayIcon(false);showToast('Press play to resume last song')})}}if(audio.readyState>=1)appliedTimer=setTimeout(applySession,60);audio.addEventListener('loadedmetadata',applySession,false);if(currentView==='nowplaying')renderView('nowplaying',currentParam)}
function isLocal(){var h=location.hostname;return h==='localhost'||h==='127.0.0.1'||h==='::1'||h==='[::1]'}
// The server only hands out a host token to a browser that loaded the page
// locally, and the token is remembered per browser. That is what lets the owner
// drive their own server when they open it through the public address instead
// of the LAN address - a request from that browser is then treated as the host's,
// which is what makes listen parties start. Guests never receive a token.
var hostToken=(function(){var seeded=(typeof HOST_TOKEN!=='undefined'&&HOST_TOKEN)?HOST_TOKEN:'';if(seeded)try{localStorage.setItem('audiocoveHostToken',seeded)}catch(e){}var stored='';try{stored=localStorage.getItem('audiocoveHostToken')||''}catch(e){}return stored})();
// amHost is the server's own answer, not a guess from the address bar. The
// hostname cannot tell us: the owner may be on their laptop at home, or on their
// phone across town, and both are the host.
var amHost=false;function isHostClient(){return amHost||isLocal()}function updateSettingsBtn(){var h=isHostClient();var b=document.getElementById('settingsBtn');if(b)b.style.display=h?'inline-flex':'none';var r=document.getElementById('nav-refreshlibrary');if(r)r.style.display=h?'':'none'}
function hostHeaders(x){if(hostToken)try{x.setRequestHeader('X-Audiocove-Host',hostToken)}catch(e){}return x}
// Every request carries the token, added in one place so a new call site cannot
// forget it. Guests simply have no token, so nothing is attached for them.
(function(){
 var origOpen=XMLHttpRequest.prototype.open;
 var origSet=XMLHttpRequest.prototype.setRequestHeader;
 var origXHRSend=XMLHttpRequest.prototype.send;
 XMLHttpRequest.prototype.open=function(){
  try{this.__acSendHost=!!hostToken}catch(e){}
  return origOpen.apply(this,arguments)
 };
 XMLHttpRequest.prototype.setRequestHeader=function(name,value){
  if(/^x-audiocove-host$/i.test(name)&&hostToken)return origSet.call(this,'X-Audiocove-Host',hostToken);
  return origSet.apply(this,arguments)
 };
 XMLHttpRequest.prototype.send=function(){
  try{if(this.__acSendHost&&hostToken)this.setRequestHeader('X-Audiocove-Host',hostToken)}catch(e){}
  return origXHRSend.apply(this,arguments)
 };
})();
// claimHostAsOwner redeems the one-time code shown on the server machine. After
// this the session cookie itself is the host, so the party event stream (which
// cannot send a custom header) also sees the owner.
function claimHostAsOwner(code){
  var x=new XMLHttpRequest();x.open('POST','/api/host/pair',true);x.onload=function(){
   if(x.status===200){
     showToast('This browser is now the host');
     var inp=document.getElementById('partyPairInput');if(inp)inp.value='';
     // The server confirmed it, so this is true now; refreshHostStatus only
     // double-checks it against the server afterwards.
     amHost=true;updateSettingsBtn();
     refreshHostStatus();
     // The dialog was drawn for a guest, so it is redrawn now that this browser
     // is allowed to start and stop parties. Without this the code box stays on
     // screen and the Start button never appears.
     if(partyState.joined){partyFollowReset();partyState.joined=false;partyState.tapUnlocked=false}
     partyState.isDj=partyState.active;
     partyRenderPanel();
     refreshDlStatus();
   }
   else{var m='';try{m=JSON.parse(x.responseText).error||''}catch(e){}showToast(m||'That code was not accepted')}
  };x.onerror=function(){showToast('Could not reach the server')};x.setRequestHeader('Content-Type','application/json');x.send(JSON.stringify({code:code}))
}
// dlhost starts optimistic so the share button is not missing on the very first
// paint; refreshDlStatus corrects it from the server as soon as it answers.
function refreshHostStatus(){
 var x=new XMLHttpRequest();x.open('GET','/api/party/status',true);x.onload=function(){
  if(x.status!==200)return;var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){}
  amHost=!!d.host;updateSettingsBtn();
  // Only ever hide the pairing box when this browser is the host. Leave a
  // guest's visible state alone, or a closed box would be forced open again
  // on every status refresh.
  if(amHost){var pr=document.getElementById('partyPairRow');if(pr)pr.style.display='none';var pf=document.getElementById('partyPairForm');if(pf)pf.style.display='none'}
  if(amHost)var h=document.getElementById('partyHostBadge');if(amHost&&h)h.style.display='';
  var hv=document.getElementById('hostBadge');if(hv)hv.style.display=amHost?'':'none';
 };x.send()
}
function promptHostPairing(){
  // "I run this server" toggles the code field. The field is drawn hidden in
  // the dialog, so opening and closing it several times stays tidy instead of
  // piling the box back up on every view.
  if(pairFormVisible()){setPairFormVisible(false);return}
  setPairFormVisible(true);
  var inp=document.getElementById('partyPairInput');
  if(inp){inp.focus();if(inp.select)inp.select();return}
  var code=(prompt('Enter the pairing code shown on the server machine (Settings -> Drive listen parties from another device).','')||'').trim();
  if(code)claimHostAsOwner(code)
}
function applyServerInfo(info){var name=(info&&info.name)||'Audiocove';var port=(info&&info.port)||8085;var conn=(info&&info.conn)||(isLocal()?'local':'lan');window.__acTitle=name;setTitleTag(currentTrackIndex>=0&&!audio.paused);var b=document.getElementById('brandName');if(b)b.textContent=name;var tg=document.getElementById('footTag'),fn=document.getElementById('footName');if(conn==='local'){if(tg)tg.textContent='This computer is the server';if(fn)fn.textContent='Port '+port}else if(conn==='internet'){if(tg)tg.textContent='Streaming over the internet';if(fn)fn.textContent=location.host}else{if(tg)tg.textContent='Streaming on your network';if(fn)fn.textContent=location.host}if(info&&typeof info.musicDirSet==='boolean')setMusicFolderState(info.musicDirSet)}
function loadFavorites(){if(acct.user)return;try{var f=localStorage.getItem('audiocoveFavorites');if(f)favorites=JSON.parse(f)||{}}catch(e){favorites={}}}
function saveFavorites(){if(acct.user){var sent={},n=0;for(var k in favDirty){sent[k]=favDirty[k];n++}if(!n)return;favDirty={};acJSON('PUT','/api/account/favorites',{fav:sent},function(code,d){if(code>=200&&code<300&&d&&d.favorites){favorites=d.favorites}else{for(var r in sent)favDirty[r]=sent[r]}});return}try{localStorage.setItem('audiocoveFavorites',JSON.stringify(favorites))}catch(e){}}
function setFavorite(id,on){if(on)favorites[id]=true;else delete favorites[id];if(acct.user)favDirty[id]={on:!!on,t:Date.now()};saveFavorites()}
var plRev=-1,plHost=false,plFirstLoad=true,plStream=null,plPoll=null,plOwnNid=null,plSelf={};
function plCount(pl){return (pl&&pl.tracks)?pl.tracks.length:0}
function plTrackIds(pl){var out=[];if(pl&&pl.tracks)for(var i=0;i<pl.tracks.length;i++)out.push(pl.tracks[i].trackId);return out}
function plMine(pl){return plHost||!!(pl&&pl.mine)}
function plCanAdd(pl){return plHost||!!(pl&&pl.mine)||!!(pl&&pl.mode==='collab')}
function plCanEdit(pl){return plHost||!!(pl&&pl.mine)}
function plModeLabel(pl){return pl.mode==='collab'?'Collab':pl.mode==='private'?'Private':'Shared'}
function plModeBadge(pl){return '<span class="pl-badge pl-badge-'+escapeAttr(pl.mode||'host')+'">'+plModeLabel(pl)+'</span>'}
function plOwnerLabel(pl){return (pl&&pl.owner)?pl.owner:(plHost?'Host':'Someone')}
function plOwnerTag(pl){return '<span class="pl-owner">by '+escapeHtml(plOwnerLabel(pl))+'</span>'}
function plApi(method,path,body,onDone){var x=new XMLHttpRequest();x.open(method,path,true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){}onDone(x.status,d)};x.onerror=function(){showToast('Connection error')};x.send(body!==undefined&&body!==null?JSON.stringify(body):null)}
// The same identity the party uses names the person who added a song, so a
// device recognises its own picks and no one else's.
function plRefetch(){var x=new XMLHttpRequest();x.open('GET','/api/playlists?uid='+encodeURIComponent(partyDeviceId()),true);x.onload=function(){if(x.status<200||x.status>=300)return;var d={};try{d=JSON.parse(x.responseText)}catch(e){return}var changed=(typeof d.rev==='number'&&d.rev!==plRev);playlists=d.playlists||[];if(typeof d.rev==='number')plRev=d.rev;plHost=!!d.host;if(plFirstLoad){plFirstLoad=false;plMigrateLegacy();changed=true}if(changed)plApplyView()};x.onerror=function(){};x.send()}
function plApplyView(){if(currentView==='playlists'||currentView==='playlistDetail')renderView(currentView,currentParam);else if(currentView==='recent'&&recentTab==='playlists')renderView('recent',currentParam)}
function plMigrateLegacy(){if(!plHost||playlists.length)return;if(localStorage.getItem('audiocovePlaylistsImported'))return;var legacy=null;try{legacy=JSON.parse(localStorage.getItem('audiocovePlaylists'))||[]}catch(e){legacy=[]}localStorage.setItem('audiocovePlaylistsImported','1');if(!(legacy instanceof Array)||!legacy.length)return;var arr=[];for(var i=0;i<legacy.length;i++){var lp=legacy[i];if(!lp||!lp.name||!lp.ids||!lp.ids.length)continue;arr.push({name:lp.name,ids:lp.ids})}if(!arr.length)return;plApi('POST','/api/playlists/import',{playlists:arr},function(){showToast('Your playlists moved to the server')})}
function plIsSelfAdd(d){if(d.nid&&d.nid===plOwnNid)return true;var ts=plSelf[d.track];if(ts&&Date.now()-ts<9000){delete plSelf[d.track];return true}return false}
function plAddToast(ev){var t=ev.track?trackById(ev.track):null;var what=t?('"'+t.title+'"'+(t.artist?' by '+t.artist:'')):'A song';showToast((ev.by||'Someone')+' added '+what+' to '+(ev.playlist||'a playlist'))}
function plBindStream(){if(plStream)return;try{plStream=new EventSource('/api/playlists/stream');plStream.onmessage=function(e){var d={};try{d=JSON.parse(e.data)}catch(err){}if(typeof d.rev==='number'&&d.rev!==plRev)plRefetch();if(d.type==='add'&&!plIsSelfAdd(d))plAddToast(d)};plStream.onerror=function(){}}catch(e){}}
function loadPlaylists(){plRefetch();plBindStream();if(!plPoll){plPoll=setInterval(plRefetch,12000);document.addEventListener('visibilitychange',function(){if(!document.hidden)plRefetch()})}}
function savePlaylists(){plRefetch()}
function loadStats(){if(acct.user)return;try{var s=JSON.parse(localStorage.getItem('audiocoveStats'));stats=s&&s.plays?s:{plays:(s&&s.plays)||{},recent:(s&&s.recent)||[]}}catch(e){stats={plays:{},recent:[]}}}
function recordPlay(id){if(!id)return;stats.plays[id]=(stats.plays[id]||0)+1;var r=stats.recent;var ix=r.indexOf(id);if(ix>=0)r.splice(ix,1);r.unshift(id);if(r.length>60)r.length=60;if(acct.user){acJSON('POST','/api/account/play',{id:id},function(){});return}try{localStorage.setItem('audiocoveStats',JSON.stringify(stats))}catch(e){}}
function scrollKey(v,p){return (v||'')+'|'+(p||'')}var scrollPositions={};function saveScroll(){if(!currentView)return;var m=document.getElementById('mainContent');scrollPositions[scrollKey(currentView,currentParam)]=m?m.scrollTop:0}function renderView(view,param){saveScroll();rowJobs=[];currentView=view;currentParam=param||null;updateNav(view);closeTrackMenu();stopHeroRotation();var c=document.getElementById('mainContent');if(!tracks.length&&view!=='nowplaying'&&view!=='party'){c.innerHTML='<div class="view-header"><h2>'+escapeHtml(titleFor(view))+'</h2></div>'+emptyHtml(emptyLibraryMsg());return}if(view==='home'){renderHome(c)}else if(view==='songs'){renderTrackTable(c,filterList(tracks),'No songs match your search.','Songs','<button class="btn-play" id="playSongsBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="songsShuffleBtn">'+svg('shuffle')+' Shuffle</button>');var pS=document.getElementById('playSongsBtn');if(pS)pS.onclick=function(){var arr=filterList(tracks);if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};var sSb=document.getElementById('songsShuffleBtn');if(sSb)sSb.onclick=function(){var arr=filterList(tracks);playShuffledList(arr,'Shuffled '+arr.length+' songs')}}else if(view==='albums'){renderAlbums(c)}else if(view==='albumDetail'){renderAlbum(c,param)}else if(view==='artists'){renderArtists(c)}else if(view==='artistDetail'){renderArtist(c,param)}else if(view==='genres'){renderGenres(c)}else if(view==='genreDetail'){renderGenre(c,param)}else if(view==='folders'){renderFolders(c)}else if(view==='folderDetail'){renderFolder(c,param)}else if(view==='favorites'){renderFavorites(c)}else if(view==='playlists'){renderPlaylists(c)}else if(view==='playlistDetail'){renderPlaylist(c,param)}else if(view==='recent'){renderRecent(c)}else if(view==='mixes'){renderMixes(c)}else if(view==='nowplaying'){renderNowPlaying(c)}else if(view==='queue'){renderQueue(c)}else if(view==='listening'){renderListening(c)}else if(view==='party'){renderParty(c)}else if(view==='search'){renderSearch(c)}var st=scrollPositions[scrollKey(view,param)]||0;if(st)c.scrollTop=st}
function titleFor(v){var m={home:'Home',songs:'Songs',albums:'Albums',artists:'Artists',folders:'Folders',genres:'Genres',favorites:'Favorites',playlists:'Playlists',recent:'Recently Played',mixes:'Mixes',nowplaying:'Now Playing',mixes:'Mixes',nowplaying:'Now Playing',queue:'Queue',party:'Listen party',listening:'Listening'};return m[v]||'Music'}
function renderTrackTable(c,list,emptyMsg,title,actions){var header=title?'<div class="view-header"><h2>'+escapeHtml(title)+'</h2>'+(actions?'<div class="view-actions">'+actions+'</div>':'')+'</div>':'';if(!list.length){c.innerHTML=header+(searchQuery()?emptyHtml(emptyMsg):emptyHtml('No songs to show.'));return}c.innerHTML=header+'<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';renderTrackRows(list)}
// Rows are built a chunk at a time instead of all at once. Building every row
// up front is what actually freezes the tab on a large library: tens of
// thousands of DOM nodes with buttons and marquee spans each, synchronously, in
// one pass. Rendering the first screen and then topping it up as the user
// scrolls keeps every interaction responsive while still showing the whole
// list. Nothing is dropped or paginated away, it is just built on demand.
var ROW_CHUNK=300,rowJobs=[];
function attachRowLoader(){
  var m=document.getElementById('mainContent');
  if(!m||m._rowLoader)return;
  m._rowLoader=true;
  m.addEventListener('scroll',function(){
    if(!rowJobs.length)return;
    if(m.scrollTop+m.clientHeight>=m.scrollHeight-500){
      var jobs=rowJobs;
      rowJobs=[];
      for(var i=0;i<jobs.length;i++)jobs[i]();
    }
  });
}
/* Every view scrolls in the same element, so one control covers all of them.
It fades in once the list is far enough from the top that dragging back would
hurt, and fades out again the moment the scroller reaches the top, whatever
navigated it there. The player bar below it changes height between layouts,
so the gap is measured rather than guessed. */
var topBtn=document.getElementById('topBtn');
function positionTopBtn(){
  if(!topBtn)return;
  var pl=document.querySelector('.player');
  topBtn.style.bottom=((pl?pl.offsetHeight:80)+16)+'px';
}
function updateTopBtn(){
  if(!topBtn)return;
  var m=document.getElementById('mainContent');
  topBtn.classList.toggle('show',!!m&&m.scrollTop>400);
}
function setupTopBtn(){
  if(!topBtn||topBtn._bound)return;
  topBtn._bound=true;
  var m=document.getElementById('mainContent');
  if(!m)return;
  m.addEventListener('scroll',updateTopBtn);
  topBtn.onclick=function(){
    var reduce=window.matchMedia&&window.matchMedia('(prefers-reduced-motion:reduce)').matches;
    if(m.scrollTo)m.scrollTo({top:0,behavior:reduce?'auto':'smooth'});
    else m.scrollTop=0;
  };
  window.addEventListener('resize',positionTopBtn);
  positionTopBtn();
  updateTopBtn();
}
/* The lists are built as HTML strings in a dozen different renderers, so
rather than edit tabindex into every one of them, whatever lands in the middle
column is marked up here, once, and only the first time it is seen. */
var TV_CARDS='.album-card,.artist-card,.folder-card,.genre-card,.mix-card,.track-mini,.track-row';
function focusifyCard(el){
  if(!el||el.nodeType!==1||el.getAttribute('data-tvfocus')==='1')return;
  el.setAttribute('data-tvfocus','1');
  if(!el.hasAttribute('tabindex'))el.setAttribute('tabindex','0');
  // A card is a div pretending to be a button, so say so for anyone reading
  // it out. A row keeps its table role, since its cells are read in order.
  if(el.tagName!=='TR'&&!el.hasAttribute('role'))el.setAttribute('role','button');
}
function focusifyCards(root){
  if(!root||!root.querySelectorAll)return;
  var els=root.querySelectorAll(TV_CARDS);
  for(var i=0;i<els.length;i++)focusifyCard(els[i]);
}
function initTvNavigation(){
  var main=document.getElementById('mainContent');
  if(!main)return;
  focusifyCards(main);
  if(window.MutationObserver){
    var mo=new MutationObserver(function(muts){
      for(var i=0;i<muts.length;i++)focusifyCards(muts[i].target);
    });
    mo.observe(main,{childList:true,subtree:true});
  }
  // Some TV builds forget to bring a focused row into view inside a nested
  // scroller. Nearest is a no-op when it is already on screen.
  main.addEventListener('focusin',function(e){
    var el=e.target;
    if(!el||el===main||!el.scrollIntoView)return;
    el.scrollIntoView({block:'nearest',inline:'nearest'});
  });
  // Enter and space have to do what a click does, or the remote can land on a
  // card and then have nothing to do with it.
  addEventListener('keydown',function(e){
    var k=e.key,code=e.keyCode;
    if(k!=='Enter'&&k!==' '&&code!==13&&code!==32)return;
    var el=document.activeElement;
    if(!el||!el.matches)return;
    try{if(!el.matches(TV_CARDS))return}catch(err){return}
    e.preventDefault();
    if(el.click)el.click();
  });
  // The page itself never scrolls: the layout is height:100% with
  // overflow:hidden, and the list is the only thing that does. A TV has no
  // wheel to spin, so the arrows are pointed at it here.
  addEventListener('keydown',function(e){
    if(e.defaultPrevented)return;
    var t=e.target,tag=(t&&t.tagName||'').toLowerCase();
    if(tag==='input'||tag==='textarea'||tag==='select'||(t&&t.isContentEditable))return;
    // A dialog scrolls its own body, and the list behind it should stay put.
    if(document.querySelector('.modal-backdrop'))return;
    var k=e.key,code=e.keyCode,moved=0,step=140;
    if(k==='ArrowDown'||code===40)moved=step;
    else if(k==='ArrowUp'||code===38)moved=-step;
    else if(k==='PageDown'||code===34)moved=Math.max(step,(main.clientHeight||400)-48);
    else if(k==='PageUp'||code===33)moved=-Math.max(step,(main.clientHeight||400)-48);
    else if(k==='Home'||code===36||k==='End'||code===35)moved=k==='End'||code===35?1e7:-1e7;
    else return;
    // Once the remote is inside the list, the arrows belong to the browser:
    // it moves focus along the rows and brings each one into view. Scrolling
    // here as well would move the list twice for every press. Focus landing on
    // the scroller itself is excluded, because Fire OS does that and then
    // ignores it.
    var ae=document.activeElement;
    if(ae&&ae!==main&&main.contains(ae))return;
    var before=main.scrollTop;
    if(before===moved)return;
    main.scrollTop=moved;
    // Only swallow the key if the list actually moved, so a press at either
    // end can still reach whatever else wants it.
    if(main.scrollTop!==before)e.preventDefault();
  });
}
function buildTrackRow(t,n,source,mode,plId,plCtx){
  var isPlaying=tracks[currentTrackIndex]&&tracks[currentTrackIndex].id===t.id;
  var tr=document.createElement('tr');
  tr.className='track-row'+(isPlaying?' playing':'');
  tr.setAttribute('data-id',t.id);
  var fav=favorites[t.id];
  var acts;
  if(mode==='pl'){var dir=(plCtx&&plCtx.reorder)?'<button class="min-btn" data-x="up" title="Move up" aria-label="Move up">'+svg('up')+'</button><button class="min-btn" data-x="down" title="Move down" aria-label="Move down">'+svg('down')+'</button>':'';var del=(!plCtx||!plCtx.canDel||plCtx.canDel(t.id))?'<button class="min-btn" data-x="del" title="Remove from playlist" aria-label="Remove from playlist">'+svg('close')+'</button>':'';acts=dir+del+'<button class="fav-btn'+(fav?' faved shown':'')+'" data-x="fav" title="Favorite" aria-label="Favorite">'+(fav?svg('heart'):svg('heartOutline'))+'</button>'}
  else{acts='<button class="min-btn" data-x="add" title="More options" aria-label="More options">'+svg('dots')+'</button><button class="fav-btn'+(fav?' faved shown':'')+'" data-x="fav" title="Favorite" aria-label="Favorite">'+(fav?svg('heart'):svg('heartOutline'))+'</button>'}
  tr.innerHTML='<td class="idx-cell"><span class="idx">'+(n+1)+'</span><span class="row-play">'+svg('play')+'</span><span class="row-playing">'+svg('equalizer')+'</span></td><td class="track-title">'+escapeHtml(t.title)+'</td><td>'+artistLinkHtml(t.artist,'track-artist',false)+'</td><td>'+escapeHtml(t.album)+'</td><td class="acts-cell">'+acts+'</td>';
  tr.onclick=function(){playFromList(source,t.id,(mode==='pl'&&plId)?{type:'playlist',id:plId}:null)};
  var bs=tr.getElementsByTagName('button');
  for(var bi=0;bi<bs.length;bi++){bs[bi].onclick=function(e){if(e)e.stopPropagation();var x=this.getAttribute('data-x');if(x==='add')openTrackMenu(this,t);else if(x==='del')removeFromPlaylistId(plId,t.id);else if(x==='up')plMove(plId,t.id,-1);else if(x==='down')plMove(plId,t.id,1);else toggleFav(t.id,this)}}
  if(window.innerWidth<=640){
    var tc=tr.querySelector('.track-title'),ac=tr.querySelector('.track-artist');
    if(ac)setTextMarquee(ac,t.artist||'');
    setTextMarquee(tc,t.title||'');
  }
  return tr;
}
function renderTrackRows(list,queueSource,mode,plId,tbodyId,plCtx){
  var tbody=document.getElementById(tbodyId||'tBody');
  if(!tbody)return;
  var source=queueSource||list;
  tbody.innerHTML='';
  var n=0;
  function chunk(){
    // The view was replaced while we were waiting to be topped up.
    if(!tbody.isConnected)return;
    var frag=document.createDocumentFragment();
    var end=Math.min(n+ROW_CHUNK,list.length);
    for(;n<end;n++)frag.appendChild(buildTrackRow(list[n],n,source,mode,plId,plCtx));
    tbody.appendChild(frag);
    if(n<list.length)rowJobs.push(chunk);
  }
  chunk();
}
function tracksYear(list){if(!list||!list.length)return 0;var m={},best=0,bestN=0;for(var i=0;i<list.length;i++){var y=list[i]&&list[i].year;if(!y)continue;m[y]=(m[y]||0)+1;if(m[y]>bestN){bestN=m[y];best=y}}return best}
function albumTracks(key){var sep=key.indexOf('\u0000'),artist=sep>=0?key.substring(0,sep):'',album=sep>=0?key.substring(sep+1):key,arr=[];for(var i=0;i<tracks.length;i++)if(tracks[i].artist===artist&&tracks[i].album===album)arr.push(tracks[i]);return {artist:artist,album:album,tracks:arr}}
function albumKeysFromList(list){var m={},keys=[];for(var i=0;i<list.length;i++){var t=list[i];if(!t)continue;var key=albumKey(t.artist,t.album);if(!m[key]){m[key]=1;keys.push(key)}}return keys}
function albumGridHtml(keys){var html='<div class="album-grid">';for(var j=0;j<keys.length;j++){var item=albumTracks(keys[j]).tracks[0];if(!item)continue;html+='<div class="album-card az-item" data-az="'+escapeAttr(azLetter(item.album))+'" data-album="'+escapeAttr(item.album)+'" data-artist="'+escapeAttr(item.artist)+'"><div class="cover-wrap"><span class="cover-ph" aria-hidden="true">'+svg('note')+'</span><img src="/api/cover?path='+encodeURIComponent(item.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"><span class="cover-play" aria-hidden="true">'+svg('play')+'</span></div><div class="album-name">'+escapeHtml(item.album)+'</div><div class="album-artist">'+artistLinkHtml(item.artist,'art-clip')+'</div></div>'}return html+'</div>'}
// azLetter is the letter a name sorts under: its first letter, or # for a name
// that does not start with one, such as a leading digit or punctuation. The
// leading punctuation is skipped first so "(What Time Is It)" files under W
// rather than under nothing.
function azStrip(name){return String(name||'').replace(/^[^\p{L}\p{N}]+/u,'')}
function azLetter(name){
  var s=azStrip(name);
  if(!s)return '#';
  var c=s.charAt(0).toUpperCase();
  return c>='A'&&c<='Z'?c:'#';
}
// azCmp orders an A-Z list the same way the jump strip is laid out, so the
// order on screen and the order of the letters always agree. Sorting the raw
// names is not enough: a collation puts ".diedlonely" above "A-ha" because of
// the dot, while the letter it files under is D, and the strip looks for the
// first entry at or after a letter - so it would land on that one entry for
// everything from A to D. Leading punctuation is skipped, then the letter
// decides, then the name. '#' goes last because that is where the strip puts it.
function azCmp(a,b){
  var la=azLetter(a),lb=azLetter(b);
  if(la!==lb){
    if(la==='#')return 1;
    if(lb==='#')return -1;
    return la<lb?-1:1;
  }
  var sa=azStrip(a),sb=azStrip(b);
  if(sa!==sb)return sa.localeCompare(sb);
  return String(a).localeCompare(String(b));
}
// azLetters collects the letters a list actually occupies, so the jump bar
// shows no button that would lead nowhere. # goes last because it is by
// definition everything that is not a letter.
function azLetters(names){
  var seen={},out=[],i,l;
  for(i=0;i<names.length;i++){
    l=azLetter(names[i]);
    if(seen[l])continue;
    seen[l]=1;
    out.push(l);
  }
  out.sort(function(a,b){
    if(a==='#')return 1;
    if(b==='#')return -1;
    return a<b?-1:1;
  });
  return out;
}
// azBar is the A-Z strip shown above a long list. Clicking a letter scrolls to
// the first entry under it, which is what makes a long list navigable without
// dragging the scrollbar.
function azBar(names,label){
  var letters=azLetters(names);
  if(letters.length<2)return '';
  var h='<div class="azbar" role="navigation" aria-label="'+escapeAttr(label||'Jump to letter')+'">';
  for(var i=0;i<letters.length;i++)h+='<button class="az" data-az-jump="'+escapeAttr(letters[i])+'" title="Jump to '+escapeAttr(letters[i])+'">'+escapeHtml(letters[i])+'</button>';
  return h+'</div>';
}
// bindAzBar wires the strip to the entries below it. Each entry carries the
// letter it sorts under, so a jump scrolls to the first entry at or after the
// chosen letter. The list is a grid of uneven rows, so there is no fixed
// offset to compute: the entry is located and then scrolled to. The landed-on
// entry flashes so it is obvious where the list moved to.
function bindAzBar(root){
  if(!root)return;
  var bar=root.getElementsByClassName('azbar');
  if(!bar.length)return;
  // The strip belongs down the left-hand side rather than across the top, so it
  // and the grid it moves are put side by side in a flex row. Doing it here
  // means every view gets the layout without each one having to write it.
  var b0=bar[0];
  if(!b0.parentNode.classList.contains('azwrap')){
    var list=b0.nextElementSibling;
    if(list){
      var wrap=document.createElement('div');
      wrap.className='azwrap';
      b0.parentNode.insertBefore(wrap,b0);
      wrap.appendChild(b0);
      wrap.appendChild(list);
    }
  }
  var scroller=document.getElementById('mainContent')||document.body;
  var btns=bar[0].getElementsByClassName('az');
  for(var i=0;i<btns.length;i++){
    (function(b){
      b.onclick=function(){
        // Jumping while the strip is scrolled would leave the selected letter
        // out of sight, so it is brought back into view with the rest.
        try{b.scrollIntoView({block:'nearest'})}catch(e){}
        var want=b.getAttribute('data-az-jump')||'A';
        var items=scroller.getElementsByClassName('az-item'),target=null,j;
        // A letter that is actually on the page wins outright, whatever order
        // the list happens to be in. Only a letter with nothing under it falls
        // back to the first entry at or after it, and then to the end.
        var after=null;
        for(j=0;j<items.length;j++){
          var l=items[j].getAttribute('data-az')||'';
          if(l===want){target=items[j];break}
          if(!after&&l>want)after=items[j];
        }
        if(!target)target=after;
        if(!target&&items.length)target=items[items.length-1];
        if(!target)return;
        var sr=scroller.getBoundingClientRect(),tr=target.getBoundingClientRect();
        var top=scroller.scrollTop+(tr.top-sr.top)-8;
        if(top<0)top=0;
        if(scroller.scrollTo)scroller.scrollTo({top:top,behavior:'smooth'});
        else scroller.scrollTop=top;
        for(var k=0;k<items.length;k++)items[k].classList.remove('az-hit');
        // Reading a layout property forces the flash to restart if the same
        // letter is pressed twice in a row.
        void target.offsetWidth;
        target.classList.add('az-hit');
      };
    })(btns[i]);
  }
}
function bindAlbumGrid(root){if(!root)return;var cards=root.getElementsByClassName('album-card');for(var k=0;k<cards.length;k++){(function(card){card.onclick=function(){navigate('albumDetail',albumKey(card.getAttribute('data-artist'),card.getAttribute('data-album')))};var pp=card.querySelector('.cover-play');if(pp)pp.onclick=function(e){if(e)e.stopPropagation();playCardAlbum(card)}})(cards[k])}}
// Album keys are artist+album joined by a NUL, which sorts by artist. The jump
// bar works on the album title, so the grid is sorted by title instead. It is
// built by looking the album up rather than splitting the key, because the NUL
// is only a delimiter and the title is what is on screen.
function sortAlbumKeysByTitle(keys){
  var out=[];
  for(var i=0;i<keys.length;i++){
    var info=albumTracks(keys[i]),first=info.tracks[0];
    if(first)out.push({key:keys[i],title:info.album,artist:info.artist});
  }
  out.sort(function(a,b){return azCmp(a.title,b.title)||a.artist.localeCompare(b.artist)});
  var keys2=[];
  for(var j=0;j<out.length;j++)keys2.push(out[j].key);
  return keys2;
}
function renderAlbums(c){var q=searchQuery(),albums={},keys=[];for(var i=0;i<tracks.length;i++){var t=tracks[i];if(q&&t.album.toLowerCase().indexOf(q)<0&&t.artist.toLowerCase().indexOf(q)<0)continue;var key=albumKey(t.artist,t.album);if(!albums[key]){albums[key]=1;keys.push(key)}}if(!keys.length){c.innerHTML='<div class="view-header"><h2>Albums</h2></div>'+emptyHtml(q?'No matching albums.':'No albums yet.');return}keys=sortAlbumKeysByTitle(keys);var names=[];for(i=0;i<keys.length;i++)names.push(albumTracks(keys[i]).album);c.innerHTML='<div class="view-header"><h2>Albums</h2></div>'+azBar(names,'Jump to album')+albumGridHtml(keys);bindAlbumGrid(c);bindAzBar(c)}
function renderAlbum(c,key){var info=albumTracks(key||''),arr=filterList(info.tracks),first=info.tracks[0]||{},yr=tracksYear(info.tracks);if(!info.tracks.length){c.innerHTML='<div class="view-header"><h2>Album</h2></div>'+emptyHtml('Album not found.');return}c.innerHTML='<div class="album-header"><span class="cover-shell album-cover-large" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(first.id||'')+'" alt="" onerror="this.style.display=\'none\'"></span><div class="album-info"><h1>'+escapeHtml(info.album)+'</h1><p class="meta">'+artistLinkHtml(info.artist||'Unknown Artist')+' &bull; '+(yr?yr+' &bull; ':'')+info.tracks.length+' songs</p><div class="aa-btns"><button class="btn-play" id="playAlbumBtn">'+svg('play')+' Play album</button><button class="btn-ghost" id="addAlbumQ">'+svg('plus')+' Add to queue</button></div></div></div><div id="albumTableWrap"></div>';document.getElementById('playAlbumBtn').onclick=function(){if(info.tracks.length)playFromList(info.tracks,info.tracks[0].id)};document.getElementById('addAlbumQ').onclick=function(){var added=0;for(var k=0;k<info.tracks.length;k++){if(queue.indexOf(info.tracks[k].id)<0){queue.push(info.tracks[k].id);added++}}syncQueuePos();showToast(added?('Added '+added+' to queue'):'Already in queue')};var wrap=document.getElementById('albumTableWrap');if(!arr.length)wrap.innerHTML=emptyHtml('No matching tracks in this album.');else{wrap.innerHTML='<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';renderTrackRows(arr)}}
function artistList(){var m={};for(var i=0;i<tracks.length;i++){var a=tracks[i].artist;m[a]=(m[a]||0)+1}var arr=[];for(var k in m)arr.push({name:k,count:m[k]});arr.sort(function(a,b){return azCmp(a.name,b.name)});return arr}
function artistTracks(name){var out=[];for(var i=0;i<tracks.length;i++)if(tracks[i].artist===name)out.push(tracks[i]);return out}
// artistScope is what a click on one of an artist's albums queues. Normally
// that album and then the rest of the artist in album order, so the record
// that was tapped runs on into the next one instead of stopping at its last
// track. While a search is filtering the page it is the matching songs
// instead, so the queue matches what is actually on screen.
function artistScope(full,q,artist,album){
  if(q){
    var out=[];
    for(var i=0;i<full.length;i++)if(matchesQuery(full[i],q))out.push(full[i]);
    return out.length?out:full;
  }
  var run=artistRun(artist,album);
  return run.length?run:full;
}
function renderArtists(c){var q=searchQuery(),arr=artistList();var filtered=[];for(var i=0;i<arr.length;i++)if(!q||arr[i].name.toLowerCase().indexOf(q)>=0)filtered.push(arr[i]);if(!filtered.length){c.innerHTML='<div class="view-header"><h2>Artists</h2></div>'+emptyHtml(q?'No matching artists.':'No artists yet.');return}var names=[],j;for(j=0;j<filtered.length;j++)names.push(filtered[j].name);var h='<div class="view-header"><h2>Artists</h2></div>'+azBar(names,'Jump to artist')+'<div class="artist-grid">';for(j=0;j<filtered.length;j++){h+='<div class="artist-card az-item" data-az="'+escapeAttr(azLetter(filtered[j].name))+'" data-artist="'+escapeAttr(filtered[j].name)+'">'+artistAvatarHtml(filtered[j].name)+'<div class="artist-name">'+escapeHtml(filtered[j].name)+'</div><div class="artist-meta">'+filtered[j].count+' songs</div></div>'}h+='</div>';c.innerHTML=h;var cards=c.getElementsByClassName('artist-card');for(var k=0;k<cards.length;k++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[k])}bindAzBar(c)}
function renderArtist(c,name){var full=artistTracks(name);if(!full.length){c.innerHTML='<div class="view-header"><h2>Artist</h2></div>'+emptyHtml('Artist not found.');return}var q=searchQuery(),groups=[],map={};for(var i=0;i<full.length;i++){var t=full[i],an=t.album;if(!map[an]){map[an]=[];groups.push(an)}map[an].push(t)}var head='<div class="album-header">'+artistAvatarHtml(name,'av-large')+'<div class="album-info"><h1>'+escapeHtml(name)+'</h1><p class="meta">'+full.length+' songs</p><div class="view-actions" style="margin-left:0"><button class="btn-play" id="playArtistBtn">'+svg('play')+' Play all</button><button class="btn-ghost" id="shuffleArtistBtn">'+svg('shuffle')+' Shuffle all</button></div></div></div>';var blocks='',shown=0;for(var g=0;g<groups.length;g++){var trs=[];for(var j=0;j<map[groups[g]].length;j++){var t2=map[groups[g]][j];if(!q||matchesQuery(t2,q))trs.push(t2)}if(!trs.length)continue;var cover=trs[0],ty=tracksYear(trs);blocks+='<div class="aa-block" data-album="'+escapeAttr(groups[g])+'" data-artist="'+escapeAttr(name)+'" data-tbody="artistBody'+g+'"><div class="aa-head"><span class="cover-shell aa-cover" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(cover.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="aa-info"><div class="aa-title">'+escapeHtml(groups[g])+'</div><div class="aa-meta">'+(ty?ty+' &bull; ':'')+trs.length+' songs</div></div></div><table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="artistBody'+g+'"></tbody></table></div>';shown++}if(!shown){c.innerHTML=head+emptyHtml(q?'No matching songs.':'No songs yet.');return}c.innerHTML=head+blocks;document.getElementById('playArtistBtn').onclick=function(){playFromList(artistScope(full,q,name,''),full[0].id)};var shA=document.getElementById('shuffleArtistBtn');if(shA)shA.onclick=function(){playShuffledList(full,'Shuffled '+full.length+' songs')};var blocksEl=c.getElementsByClassName('aa-block');for(var b=0;b<blocksEl.length;b++){(function(block){var head2=block.querySelector('.aa-head');// Playing an album from an artist page queues the whole artist, not just this
// album. Stopping dead at the end of one album felt broken: you were listening
// to an artist and expected the rest of their music to follow.
head2.onclick=function(){var artist=block.getAttribute('data-artist'),album=block.getAttribute('data-album'),info=albumTracks(albumKey(artist,album));if(info.tracks.length)playFromList(artistScope(full,q,artist,album),info.tracks[0].id)};var trs=[];for(var r=0;r<full.length;r++){if(full[r].album===block.getAttribute('data-album')&&(!q||matchesQuery(full[r],q)))trs.push(full[r])}renderTrackRows(trs,artistScope(full,q,name,block.getAttribute('data-album')),'','',block.getAttribute('data-tbody'))})(blocksEl[b])}}
function renderPlaylists(c){var h='<div class="view-header"><h2>Playlists</h2><button class="btn-play" id="newPlBtn">'+svg('plus')+' New playlist</button></div>';if(!playlists.length){c.innerHTML=h+emptyHtml('No playlists yet. Create one to start building your library.');var nb0=document.getElementById('newPlBtn');if(nb0)nb0.onclick=createPlaylist;return}var grid='<div class="pl-grid">';for(var i=0;i<playlists.length;i++){var pl=playlists[i];grid+='<div class="pl-card" data-plid="'+pl.id+'"><div class="pl-art">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-name">'+escapeHtml(pl.name||'Untitled')+' '+plModeBadge(pl)+'</div><div class="pl-meta">'+plCount(pl)+' song'+(plCount(pl)===1?'':'s')+' '+plOwnerTag(pl)+'</div></div></div>'}grid+='</div>';c.innerHTML=h+grid;var cards=c.getElementsByClassName('pl-card');for(var j=0;j<cards.length;j++){var plid=cards[j].getAttribute('data-plid');(function(card,id){card.onclick=function(){if(id)navigate('playlistDetail',id)}})(cards[j],plid)}var nb=document.getElementById('newPlBtn');if(nb)nb.onclick=createPlaylist}
function getPlaylist(id){for(var i=0;i<playlists.length;i++)if(playlists[i].id===id)return playlists[i];return null}
function plModeOptions(sel){var opts=[['host','Shared - everyone sees it, only you add'],['collab','Collaborative - everyone can add'],['private','Private - only you can see it']];var h='<select id="newPlMode" class="modal-input">';for(var i=0;i<opts.length;i++)h+='<option value="'+opts[i][0]+'"'+(opts[i][0]===sel?' selected':'')+'>'+opts[i][1]+'</option>';return h+'</select>'}
function plCreateModal(defaultName,trackId,afterCreate){openModal('New playlist','<div>Playlist name:</div><input type="text" id="newPlName" class="modal-input" value="'+escapeAttr(defaultName||'New Playlist')+'" maxlength="60" autocomplete="off"><div style="font-size:12px;color:var(--text-faint);margin-top:12px">Who can add songs?</div>'+plModeOptions('host'),'Create','btn-play',function(){var inp=document.getElementById('newPlName');var nm=inp?inp.value.trim():'';if(!nm){showToast('Enter a name');return false}var sel=document.getElementById('newPlMode');var body={name:nm,mode:sel?sel.value:'host',owner:partyMyName(),uid:partyDeviceId()};if(trackId)body.tracks=[trackId];plApi('POST','/api/playlists',body,function(st,d){if(st>=200&&st<300){showToast('Playlist created');plRefetch();if(afterCreate)afterCreate(d.id||'');else navigate('playlistDetail',d.id||'')}else showToast(d.error||'Could not create the playlist')});return true})}
function createPlaylist(){plCreateModal('New Playlist','',null)}
function renderPlaylist(c,id){
  var pl=getPlaylist(id);
  if(!pl){c.innerHTML='<div class="view-header"><h2>Playlist</h2></div>'+emptyHtml('Playlist not found.');return}
  var prevInput=document.getElementById('plAddSearch');
  var prevVal=prevInput?prevInput.value:'';
  var prevFocus=!!prevInput&&document.activeElement===prevInput;
  var canEdit=plCanEdit(pl),canAdd=plCanAdd(pl);
  var head='<div class="plhead"><div class="pl-big">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-title" id="plName">'+escapeHtml(pl.name||'Untitled')+'</div><div class="pl-meta" id="plMeta">'+plCount(pl)+' songs '+plModeBadge(pl)+' '+plOwnerTag(pl)+'</div><div class="pl-actions"><button class="btn-play" id="plPlay">'+svg('play')+' Play</button>'+(canEdit?'<button class="btn-ghost" id="plRename">'+svg('edit')+' Rename</button><button class="btn-danger" id="plDelete">'+svg('trash')+' Delete</button>':'')+'</div></div></div>';
  var addBox=canAdd?'<div class="pl-add"><input type="text" id="plAddSearch" class="pl-add-search" placeholder="Search songs to add..." autocomplete="off"><div class="pl-addrows" id="plAddRows"></div></div>':'<div class="party-hint">Only '+escapeHtml(plOwnerLabel(pl))+' can add songs to this playlist.</div>';
  c.innerHTML=head+addBox+'<div id="plTracksWrap"></div>';
  var input=document.getElementById('plAddSearch'),ar=document.getElementById('plAddRows'),wrap=document.getElementById('plTracksWrap');
  function plRows(){var out=[],ids=plTrackIds(pl);for(var i=0;i<ids.length;i++){var tt=trackById(ids[i]);if(tt)out.push(tt)}return out}
  function mineBy(){var m={};for(var i=0;i<pl.tracks.length;i++)m[pl.tracks[i].trackId]=!!pl.tracks[i].mine;return m}
  function plListHtml(){var arr=plRows();if(!pl.tracks.length){wrap.innerHTML=emptyHtml(canAdd?'This playlist is empty. Search above to add songs.':'This playlist is empty.')}else{wrap.innerHTML='<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';var mb=mineBy();renderTrackRows(arr,arr,'pl',id,'tBody',{reorder:canEdit,canDel:function(tid){return canEdit||mb[tid]}})}}
  function renderAdd(){if(!input)return;var q=input.value.trim().toLowerCase();if(!q){ar.innerHTML='<div class="pl-addrow" style="color:var(--text-faint)">Type to search the library...</div>';return}var have={},ids=plTrackIds(pl);for(var h=0;h<ids.length;h++)have[ids[h]]=1;var found=[];for(var s=0;s<tracks.length;s++){var t=tracks[s];if(matchesQuery(t,q)&&!have[t.id])found.push(t)}if(!found.length){ar.innerHTML='<div class="pl-addrow" style="color:var(--text-faint)">No matches.</div>';return}var hh='';for(var u=0;u<found.length&&u<60;u++){hh+='<div class="pl-addrow" data-id="'+found[u].id+'"><span class="cover-shell pladd-thumb" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(found[u].id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(found[u].title)+'</div><div class="tm-artist">'+artistLinkHtml(found[u].artist,'art-clip')+'</div></div><button class="min-btn" title="Add to playlist" aria-label="Add to playlist">'+svg('plus')+'</button></div>'}ar.innerHTML=hh;var rows=ar.getElementsByClassName('pl-addrow');for(var w=0;w<rows.length;w++){(function(row){var btn=row.getElementsByClassName('min-btn')[0];btn.onclick=function(){plAddFromList(id,row.getAttribute('data-id'))}})(rows[w])}}
  document.getElementById('plPlay').onclick=function(){var arr=plRows();if(!arr.length){showToast('This playlist is empty');return}playFromList(arr,arr[0].id,{type:'playlist',id:id})};
  var rn=document.getElementById('plRename');
  if(rn)rn.onclick=function(){openModal('Rename playlist','<div>New name for &ldquo;'+escapeHtml(pl.name||'Untitled')+'&rdquo;:</div><input type="text" id="renameInput" class="modal-input" value="'+escapeAttr(pl.name||'Untitled')+'" maxlength="60" autocomplete="off">','Rename','btn-play',function(){var inp=document.getElementById('renameInput');var v=inp?inp.value.trim():'';if(!v){showToast('Enter a name');return false}plApi('POST','/api/playlists/'+encodeURIComponent(id)+'/update?uid='+encodeURIComponent(partyDeviceId()),{name:v},function(st,d){if(st>=200&&st<300){showToast('Playlist renamed');plRefetch()}else showToast(d.error||'Could not rename the playlist')});return true})};
  var del=document.getElementById('plDelete');
  if(del)del.onclick=function(){openModal('Delete playlist?','<div>Delete &ldquo;'+escapeHtml(pl.name||'Untitled')+'&rdquo;? This cannot be undone.</div>','Delete','btn-danger',function(){plApi('DELETE','/api/playlists/'+encodeURIComponent(id)+'?uid='+encodeURIComponent(partyDeviceId()),null,function(st,d){if(st>=200&&st<300){showToast('Playlist deleted');navigate('playlists');plRefetch()}else showToast(d.error||'Could not delete the playlist')});return true})};
  plListHtml();
  if(input){input.value=prevVal;input.oninput=renderAdd;renderAdd();if(prevFocus)input.focus()}
}
function plAddFromList(plId,tid){plSelf[tid]=Date.now();plApi('POST','/api/playlists/'+encodeURIComponent(plId)+'/tracks',{track:tid,name:partyMyName(),uid:partyDeviceId()},function(st,d){if(st>=200&&st<300){if(d&&d.nid)plOwnNid=d.nid;var queued=queueIfPlayingPlaylist(plId,tid);showToast((d&&d.duplicate?'Already in that playlist':'Added to playlist')+(queued?' and queued to play':''));plRefetch()}else{delete plSelf[tid];showToast(d.error||'Could not add that song')}})}
function plMove(plId,tid,delta){var cur=getPlaylist(plId);if(!cur)return;var ids=plTrackIds(cur);var i=ids.indexOf(tid);var j=i+delta;if(i<0||j<0||j>=ids.length)return;var tmp=ids[i];ids[i]=ids[j];ids[j]=tmp;plApi('POST','/api/playlists/'+encodeURIComponent(plId)+'/reorder?uid='+encodeURIComponent(partyDeviceId()),{trackIds:ids},function(st,d){if(st>=200&&st<300)plRefetch();else showToast(d.error||'Could not reorder')})}
function removeFromPlaylistId(plId,tid){plApi('DELETE','/api/playlists/'+encodeURIComponent(plId)+'/tracks',{track:tid,uid:partyDeviceId()},function(st,d){if(st>=200&&st<300){showToast('Removed from playlist');plRefetch()}else showToast(d.error||'Could not remove that song')})}
function renderRecent(c){var tabs=['songs','artists','albums','playlists'],labels=['Songs','Artists','Albums','Playlists'];var h='<div class="view-header"><h2>Recently Played</h2></div><div class="tabs">';for(var i=0;i<tabs.length;i++){h+='<button class="tab'+(recentTab===tabs[i]?' active':'')+'" data-tab="'+tabs[i]+'">'+labels[i]+'</button>'}h+='</div><div id="recentBody"></div>';c.innerHTML=h;var tabsEl=c.getElementsByClassName('tab');for(var k=0;k<tabsEl.length;k++){(function(tab){tab.onclick=function(){recentTab=tab.getAttribute('data-tab');renderRecent(document.getElementById('mainContent'))}})(tabsEl[k])}renderRecentBody(document.getElementById('recentBody'),c)}
function recentIds(){return stats.recent||[]}
// Favorites is split by songs and artists, the same way Recently Played is. The
// artist tab is what keeps a big collection browsable: an artist with forty
// hearted songs is one card instead of forty rows, and it is also where the
// jump bar earns its place on a large library.
function renderFavorites(c){
  var all=favoriteTracks();
  var h='<div class="view-header"><h2>Favorites</h2>';
  if(all.length)h+='<div class="view-actions"><button class="btn-play" id="favPlayBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="favShuffleBtn">'+svg('shuffle')+' Shuffle</button></div>';
  h+='</div>';
  if(!all.length){c.innerHTML=h+emptyHtml('No favorites yet. Tap the heart on a track.');return}
  h+='<div class="tabs"><button class="tab'+(favTab==='songs'?' active':'')+'" data-favtab="songs">Songs</button><button class="tab'+(favTab==='artists'?' active':'')+'" data-favtab="artists">Artists</button></div><div id="favBody"></div>';
  c.innerHTML=h;
  var tabsEl=c.getElementsByClassName('tab');
  for(var i=0;i<tabsEl.length;i++){(function(t){t.onclick=function(){favTab=t.getAttribute('data-favtab');renderFavorites(document.getElementById('mainContent'))}})(tabsEl[i])}
  var body=document.getElementById('favBody');
  var list=filterList(all);
  if(favTab==='artists'){
    var counts={},names=[];
    for(i=0;i<list.length;i++){
      var a=list[i].artist;
      if(!counts[a]){counts[a]=0;names.push(a)}
      counts[a]++;
    }
    names.sort(function(x,y){return azCmp(x,y)});
    if(!names.length){body.innerHTML=emptyHtml(searchQuery()?'No favorite artists match your search.':'No favorite artists yet.')}
    else{
      var g=azBar(names,'Jump to artist')+'<div class="artist-grid">';
      for(i=0;i<names.length;i++)g+='<div class="artist-card az-item" data-az="'+escapeAttr(azLetter(names[i]))+'" data-artist="'+escapeAttr(names[i])+'">'+artistAvatarHtml(names[i])+'<div class="artist-name">'+escapeHtml(names[i])+'</div><div class="artist-meta">'+counts[names[i]]+' favorite'+(counts[names[i]]===1?'':'s')+'</div></div>';
      body.innerHTML=g+'</div>';
      var cards=body.getElementsByClassName('artist-card');
      for(i=0;i<cards.length;i++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[i])}
      bindAzBar(body);
    }
  }else if(!list.length){body.innerHTML=emptyHtml(searchQuery()?'No matching favorites.':'No favorites yet.')}
  else{
    body.innerHTML='<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table>';
    renderTrackRows(list,list);
  }
  // Play and shuffle mean every favorite on either tab, so the button does not
  // change meaning when the tab does.
  var pb=document.getElementById('favPlayBtn'),sb=document.getElementById('favShuffleBtn');
  if(pb)pb.onclick=function(){var arr=filterList(all);if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};
  if(sb)sb.onclick=function(){var arr=filterList(all);playShuffledList(arr,'Shuffled '+arr.length+' songs')};
}
function renderRecentBody(body,c){if(!body)return;var t=recentIds(),list=[];for(var i=0;i<t.length;i++){var trk=trackById(t[i]);if(trk)list.push(trk)}if(recentTab==='songs'){if(!list.length){body.innerHTML=emptyHtml('Nothing played yet. Songs you play will appear here.');return}renderTrackTable(body,list,'No matching songs.','')}else if(recentTab==='artists'){var am={};for(var a=0;a<list.length;a++)am[list[a].artist]=1;var an=[];for(var ak in am){var cnt=0;for(var a2=0;a2<tracks.length;a2++)if(tracks[a2].artist===ak)cnt++;an.push({name:ak,count:cnt})}an.sort(function(x,y){return x.name.localeCompare(y.name)});if(!an.length){body.innerHTML=emptyHtml('Nothing played yet.');return}var h='<div class="artist-grid">';for(var a3=0;a3<an.length;a3++){h+='<div class="artist-card" data-artist="'+escapeAttr(an[a3].name)+'">'+artistAvatarHtml(an[a3].name)+'<div class="artist-name">'+escapeHtml(an[a3].name)+'</div><div class="artist-meta">'+an[a3].count+' songs</div></div>'}h+='</div>';body.innerHTML=h;var cards=body.getElementsByClassName('artist-card');for(var a4=0;a4<cards.length;a4++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[a4])}}else if(recentTab==='albums'){if(!list.length){body.innerHTML=emptyHtml('Nothing played yet.');return}var keys=albumKeysFromList(list);body.innerHTML=albumGridHtml(keys);bindAlbumGrid(body)}else{var hp='<div class="pl-grid">';for(var p=0;p<playlists.length;p++){var pl=playlists[p];hp+='<div class="pl-card" data-plid="'+pl.id+'"><div class="pl-art">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-name">'+escapeHtml(pl.name||'Untitled')+'</div><div class="pl-meta">'+plCount(pl)+' songs</div></div></div>'}if(!playlists.length)body.innerHTML=emptyHtml('No playlists yet. Create one and it will show up here.');else{hp+='</div>';body.innerHTML=hp;var pc=body.getElementsByClassName('pl-card');for(var pp=0;pp<pc.length;pp++){(function(card){card.onclick=function(){navigate('playlistDetail',card.getAttribute('data-plid'))}})(pc[pp])}}}}
function renderQueue(c){var h='<div class="view-header"><h2>Queue</h2>'+(queue.length?'<div class="view-actions"><button class="btn-ghost" id="saveQueuePlBtn">'+svg('plus')+' Save playlist</button><button class="btn-ghost" id="clearQBtn">'+svg('trash')+' Clear queue</button></div>':'')+'</div>';if(!queue.length){c.innerHTML=h+emptyHtml('Queue is empty. Use the plus button on any song to add it.');return}var rows='';for(var i=0;i<queue.length;i++){var t=trackById(queue[i]);if(!t)continue;var cur=currentTrackIndex>=0&&queue[i]===tracks[currentTrackIndex].id&&queuePos===i;rows+='<div class="q-row'+(cur?' cur':'')+'" data-qi="'+i+'" title="Play this"><span class="q-idx">'+(i+1)+'</span><span class="q-playing">'+svg('equalizer')+'</span><div class="q-info"><div class="q-title">'+escapeHtml(t.title)+'</div><div class="q-artist">'+artistLinkHtml(t.artist,'art-clip',false)+'</div></div><button class="min-btn" title="Remove from queue" aria-label="Remove from queue">'+svg('close')+'</button></div>'}c.innerHTML=h+'<div class="queue-list">'+rows+'</div>';var rowsEl=c.getElementsByClassName('q-row');for(var k=0;k<rowsEl.length;k++){(function(row){row.onclick=function(){playQueuePos(parseInt(row.getAttribute('data-qi'),10))};var del=row.getElementsByClassName('min-btn')[0];del.onclick=function(e){if(e)e.stopPropagation();removeFromQueue(parseInt(row.getAttribute('data-qi'),10))}})(rowsEl[k])}var sq=document.getElementById('saveQueuePlBtn');if(sq)sq.onclick=saveQueueAsPlaylist;var cb=document.getElementById('clearQBtn');if(cb)cb.onclick=clearQueue}
function syncQueuePos(){queuePos=currentTrackIndex>=0?queue.indexOf(tracks[currentTrackIndex].id):-1}
function playingPlaylist(){return queueSrc&&queueSrc.type==='playlist'?queueSrc.id:null}function queueIfPlayingPlaylist(plid,tid){if(plid&&playingPlaylist()===plid&&tid&&queue.indexOf(tid)<0){queue.push(tid);if(queueShuffled)origQueue.push(tid);if(currentView==='queue')renderView('queue',null);return true}return false}function addToQueue(id){if(queue.indexOf(id)>=0){showToast('Already in queue');return}queue.push(id);if(queueShuffled)origQueue.push(id);showToast('Added to queue');if(currentView==='queue')renderView('queue',null)}
function removeFromQueue(idx){if(idx<0||idx>=queue.length)return;var rid=queue[idx];queue.splice(idx,1);if(queueShuffled){var oi=origQueue.indexOf(rid);if(oi>=0)origQueue.splice(oi,1)}syncQueuePos();showToast('Removed from queue');if(currentView==='queue')renderView('queue',null)}
function clearQueue(){queue=[];queuePos=-1;queueSrc=null;queueShuffled=false;origQueue=[];setShuffleUI();setPlayIcon(!audio.paused);showToast('Queue cleared');if(currentView==='queue')renderView('queue',null)}
function findTrackIndex(id){return indexOfTrack(id)}
function playFromList(list,startId,src){if(partyState.joined&&!partyState.isDj)return;queue=[];for(var i=0;i<list.length;i++)queue.push(list[i].id);queueSrc=src||null;queueShuffled=false;origQueue=[];setShuffleUI();var pos=0;for(var j=0;j<queue.length;j++)if(queue[j]===startId){pos=j;break}playQueuePos(pos)}
function playQueuePos(pos){if(partyState.joined&&!partyState.isDj)return;if(!queue.length||pos<0||pos>=queue.length)return;queuePos=pos;var idx=findTrackIndex(queue[pos]);if(idx<0)return;currentTrackIndex=idx;var t=tracks[idx];recordPlay(t.id);setTextMarquee(document.getElementById('playerTitle'),t.title);setArtistLabel(document.getElementById('playerArtist'),t.artist);var img=document.getElementById('playerCover'),def=document.getElementById('defaultIcon');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};var coverUrl='/api/cover?path='+encodeURIComponent(t.id);img.src=coverUrl;audio.src='/audio/'+t.urlPath;setPlayIcon(false);markPlaying(t.id);refreshNowPlayingUI();setPlayLoading(true);audio.play().then(function(){setPlayLoading(false);setPlayIcon(true);updateMediaSession(t,coverUrl)}).catch(function(){setPlayLoading(false);setPlayIcon(false);updateMediaSession(t,coverUrl);showToast('Press play to start audio')});if(currentView==='nowplaying'||currentView==='queue')renderView(currentView,currentParam)}
function markPlaying(id){var rows=document.querySelectorAll('.track-row,.track-mini');for(var i=0;i<rows.length;i++){if(rows[i].getAttribute('data-id')===id)rows[i].classList.add('playing');else rows[i].classList.remove('playing')}}
function setTitleTag(playing){var base=window.__acTitle||'Audiocove';var t=(currentTrackIndex>=0&&tracks[currentTrackIndex])?tracks[currentTrackIndex]:null;document.title=(playing&&t)?(t.title+' - '+(t.artist||'Unknown artist')):base}
function setPlayIcon(playing){var pb=document.getElementById('playBtn');pb.innerHTML=svg(playing?'pause':'play');pb.setAttribute('aria-label',playing?'Pause':'Play');pb.setAttribute('title',playing?'Pause':'Play');var lp=document.getElementById('lyrFullPlay');if(lp){lp.innerHTML=svg(playing?'pause':'play');lp.setAttribute('aria-label',playing?'Pause':'Play');lp.setAttribute('title',playing?'Pause':'Play')}setTitleTag(playing)}
function setTextMarquee(el,text){if(!el)return;el.classList.remove('marq');el.textContent=text;if(window.innerWidth>860||!el.clientWidth)return;if(window.matchMedia('(prefers-reduced-motion: reduce)').matches)return;if(el.scrollWidth>el.clientWidth+2){el.innerHTML='<span class="m-wrap"><span class="m-text">'+escapeHtml(text)+'</span><span class="m-text" aria-hidden="true">'+escapeHtml(text)+'</span></span>';el.classList.add('marq')}}
var mqTimer=null;
addEventListener('resize',function(){if(mqTimer)clearTimeout(mqTimer);mqTimer=setTimeout(function(){mqTimer=null;var t=currentTrackIndex>=0?tracks[currentTrackIndex]:null;if(!t)return;setTextMarquee(document.getElementById('playerTitle'),t.title);setArtistLabel(document.getElementById('playerArtist'),t.artist);setTextMarquee(document.getElementById('npTitle'),t.title);setArtistLabel(document.getElementById('npArtist'),t.artist);setTextMarquee(document.getElementById('npAlbum'),t.album)},180)})
function refreshNowPlayingUI(){if(currentTrackIndex<0)return;var nt=document.getElementById('npTitle');if(!nt)return;var t=tracks[currentTrackIndex];setTextMarquee(nt,t.title);setArtistLabel(document.getElementById('npArtist'),t.artist);setTextMarquee(document.getElementById('npAlbum'),t.album);document.getElementById('npAlbum').setAttribute('data-key',albumKey(t.artist,t.album));var img=document.getElementById('npCover'),def=document.getElementById('npDef');img.style.display='none';def.style.display='block';img.onload=function(){img.style.display='block';def.style.display='none'};img.onerror=function(){img.style.display='none';def.style.display='block'};img.src='/api/cover?path='+encodeURIComponent(t.id);var lf=document.getElementById('lyrFull');if(lf){var lt=document.getElementById('lyrFulTitle');if(lt)lt.textContent=t.title;var la=document.getElementById('lyrFulArtist');if(la)la.textContent=t.artist;lastLyricIdx=-1;lyricLines=[];loadNPLyrics()}updateNpListenBadge()}
function togglePlay(){var pb=document.getElementById('playBtn');if(!audio.src)return;if(audio.paused){if(pb)pb.disabled=true;setPlayLoading(true);var pr=audio.play();if(pr&&typeof pr.then==='function'){pr.then(function(){setPlayLoading(false);if(partyState.joined&&!partyState.isDj){partyState.tapUnlocked=true;partyState.stall=0;partyUpdateControls()}else if(pb)pb.disabled=false}).catch(function(){setPlayLoading(false);if(pb)pb.disabled=false;showToast('Could not start playback')})}else{setPlayLoading(false);if(pb)pb.disabled=false}}else{audio.pause();setPlayIcon(false)}}
function nextTrack(){
  if(partyState.joined&&!partyState.isDj)return;
  if(!queue.length||queuePos<0)return;
  if(loopMode===2){audio.currentTime=0;return}
  // Next on the last song has to do exactly what the song ending does: grow the
  // queue with unheard songs and step into them. Jumping back to the top is
  // only right for repeat-all, or for a library that is already fully queued.
  if(queuePos+1>=queue.length){
    if(loopMode!==1&&keepPlayingOn()){playQueuePos(queuePos+1);return}
    playQueuePos(0);return;
  }
  playQueuePos(queuePos+1);
}
function prevTrack(){if(partyState.joined&&!partyState.isDj)return;if(!queue.length||queuePos<0)return;if(audio.currentTime>3)audio.currentTime=0;else playQueuePos((queuePos-1+queue.length)%queue.length)}
function setNpLoopState(){var bb=document.getElementById('loopBtn');if(bb)bb.className='ctrl-btn'+(loopMode>0?' active':'')}
function toggleLoop(){if(partyState.joined&&!partyState.isDj)return;loopMode=(loopMode+1)%3;audio.loop=(loopMode===2);setNpLoopState();var b=document.getElementById('loopBtn');if(b){var paths={0:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z',1:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4z',2:'M7 7h10v3l4-4-4-4v3H5v6h2V7zm10 10H7v-3l-4 4 4 4v-3h12v-6h-2v4zm-4-2V9h-1l-2 1v1h1.5v4H13z'};var titles={0:'Repeat off',1:'Repeat all',2:'Repeat one'};b.innerHTML='<svg viewBox="0 0 24 24"><path d="'+paths[loopMode]+'"/></svg>';b.title=titles[loopMode];b.setAttribute('aria-label',titles[loopMode])}}
function shuffleQueue(){if(partyState.joined&&!partyState.isDj)return;if(!queueShuffled){var src=queue.length?queue.slice():[];if(!src.length){for(var i=0;i<tracks.length;i++)src.push(tracks[i].id)}if(!src.length)return;origQueue=src.slice();var cur=currentTrackIndex>=0?tracks[currentTrackIndex].id:null;for(var j=src.length-1;j>0;j--){var k=Math.floor(Math.random()*(j+1)),tmp=src[j];src[j]=src[k];src[k]=tmp}queue=src;queueShuffled=true;setShuffleUI();if(cur){queuePos=queue.indexOf(cur);if(queuePos<0)queuePos=0;if(currentView==='queue')renderView('queue',null)}else{queuePos=0;playQueuePos(0)}showToast('Shuffle on')}else{if(origQueue.length)queue=origQueue.slice();queueShuffled=false;setShuffleUI();var cur2=currentTrackIndex>=0?tracks[currentTrackIndex].id:null;if(cur2){queuePos=queue.indexOf(cur2);if(queuePos<0)queuePos=0;if(currentView==='queue')renderView('queue',null)}else{queuePos=0}showToast('Shuffle off')}}
function toggleFav(id,btn){var fav=!favorites[id];setFavorite(id,fav);btn.innerHTML=fav?svg('heart'):svg('heartOutline');btn.className='fav-btn'+(fav?' faved shown':'');if(currentView==='favorites')renderView('favorites',null)}
var menuDocClose=false;function closeTrackMenu(){var ms=document.querySelectorAll('.track-menu');for(var i=0;i<ms.length;i++)ms[i].remove();if(menuDocClose){document.removeEventListener('click',closeTrackMenu);menuDocClose=false}}
function playNext(id){if(partyState.joined&&!partyState.isDj)return;if(queue.indexOf(id)>=0){showToast('Already in queue');return}var ins=(queuePos>=0&&queuePos<queue.length)?queuePos+1:queue.length;queue.splice(ins,0,id);if(queueShuffled){var cur=currentTrackIndex>=0?tracks[currentTrackIndex].id:null;var oc=cur?origQueue.indexOf(cur):-1;origQueue.splice(oc>=0?oc+1:origQueue.length,0,id)}showToast('Will play next');if(currentView==='queue')renderView('queue',null)}
function addToPlaylistById(plid,id){var pl=getPlaylist(plid);if(!pl)return;if(!plCanAdd(pl)){showToast('Only '+plOwnerLabel(pl)+' can add to that playlist');return}plAddFromList(plid,id)}
function newPlaylistWithTrack(id){var tk=trackById(id);plCreateModal(tk?tk.title:'New playlist',id,null)}
function openTrackMenu(btn,t){closeTrackMenu();var inQueue=queue.indexOf(t.id)>=0;var m=document.createElement('div');m.className='track-menu';var items='';if(!inQueue)items+='<button class="tm-item" data-a="queue">'+svg('plus')+' Add to queue</button>';items+='<button class="tm-item" data-a="next">'+svg('next')+' Play next</button>';if(inQueue)items+='<button class="tm-item" data-a="unqueue">'+svg('close')+' Remove from queue</button>';if(allowDownloads&&!dlhost)items+='<button class="tm-item" data-a="dl">'+svg('download')+' Download</button>';var addable=[];for(var pi=0;pi<playlists.length;pi++)if(plCanAdd(playlists[pi]))addable.push(playlists[pi]);items+='<div class="tm-sep"></div><div class="tm-head">Add to playlist</div>';for(var pj=0;pj<addable.length;pj++){items+='<button class="tm-item" data-a="pl" data-pl="'+addable[pj].id+'">'+svg('playlist')+' '+escapeHtml(addable[pj].name||'Untitled')+'</button>'}items+='<button class="tm-item" data-a="newpl">'+svg('plus')+' New playlist</button>';m.innerHTML=items;document.body.appendChild(m);var r=btn.getBoundingClientRect(),mw=m.offsetWidth;m.style.left=Math.max(6,Math.min(r.left+4,window.innerWidth-mw-8))+'px';var top=r.bottom+6;if(top+m.offsetHeight>window.innerHeight)top=Math.max(6,r.top-m.offsetHeight-6);m.style.top=top+'px';m.onclick=function(e){var it=e.target;while(it&&it!==m&&!it.getAttribute('data-a'))it=it.parentNode;if(!it||it===m)return;var a=it.getAttribute('data-a');if(a==='queue'){addToQueue(t.id)}else if(a==='next'){playNext(t.id)}else if(a==='unqueue'){var qi=queue.indexOf(t.id);if(qi>=0)removeFromQueue(qi)}else if(a==='dl'){downloadTrack(t.id)}else if(a==='pl'){addToPlaylistById(it.getAttribute('data-pl'),t.id)}else if(a==='newpl'){newPlaylistWithTrack(t.id)}closeTrackMenu()};setTimeout(function(){if(document.querySelector('.track-menu')){menuDocClose=true;document.addEventListener('click',closeTrackMenu,{once:true})}})}
function artistAvatarHtml(name,cls){return '<div class="avatar'+(cls?' '+cls:'')+'">'+svg('person')+'</div>'}
function openModal(title,bodyHtml,okText,okClass,onOk,noCancel,onClose){var back=document.createElement('div');back.className='modal-backdrop';back.innerHTML='<div class="modal"><div class="modal-head"><div class="modal-title">'+title+'</div><button class="modal-x" aria-label="Close" title="Close"><svg viewBox="0 0 24 24"><path d="M19 6.41 17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></button></div><div class="modal-body">'+bodyHtml+'</div><div class="modal-actions"><button class="'+okClass+'" data-x="ok">'+okText+'</button>'+(noCancel?'':'<button class="btn-ghost" data-x="cancel">Cancel</button>')+'</div></div>';function close(){if(back._closed)return;back._closed=true;back.remove();if(onClose)onClose()}back.addEventListener('click',function(e){if(e.target===back)close()});document.body.appendChild(back);var cxb=back.querySelector('[data-x="cancel"]');if(cxb)cxb.onclick=close;back.querySelector('.modal-x').onclick=close;var okb=back.querySelector('[data-x="ok"]');okb.onclick=function(){if(onOk&&onOk(close,okb)===false)return;close()};setTimeout(function(){back.classList.add('show')},10);return back}
function backupDownload(){var xhr=new XMLHttpRequest();xhr.open('GET','/api/backup',true);xhr.onload=function(){if(xhr.status<200||xhr.status>=300){showToast('Could not build a backup');return}var data={};try{data=JSON.parse(xhr.responseText)||{}}catch(e){data={}};data.app=data.app||'audiocove';data.playlists=playlists;data.favorites=favorites;data.stats=stats;var blob=new Blob([JSON.stringify(data,null,2)],{type:'application/json'}),url=URL.createObjectURL(blob),a=document.createElement('a'),d=new Date(),p2=function(n){return (n<10?'0':'')+n};a.href=url;a.download='audiocove-backup-'+d.getFullYear()+p2(d.getMonth()+1)+p2(d.getDate())+'.json';document.body.appendChild(a);a.click();document.body.removeChild(a);setTimeout(function(){URL.revokeObjectURL(url)},1000);showToast('Backup downloaded')};xhr.onerror=function(){showToast('Connection error')};xhr.send()}
function handleRestoreFile(input){
  var file=input.files&&input.files[0];if(!file)return;
  var fr=new FileReader();
  fr.onload=function(){
    var data=null;try{data=JSON.parse(fr.result)}catch(e){}
    if(!data||data.app!=='audiocove'||!data.library){showToast('That is not an Audiocove backup');input.value='';return}
    try{if(Array.isArray(data.playlists)&&plHost){var px=new XMLHttpRequest();px.open('POST','/api/playlists/import',true);px.setRequestHeader('Content-Type','application/json');px.send(JSON.stringify({replace:true,playlists:data.playlists}))}if(data.favorites&&typeof data.favorites==='object'){favorites=data.favorites;saveFavorites()}if(data.stats&&typeof data.stats==='object'){stats=data.stats;localStorage.setItem('audiocoveStats',JSON.stringify(stats))}}catch(e){}
    var xhr=new XMLHttpRequest();xhr.open('POST','/api/restore',true);xhr.setRequestHeader('Content-Type','application/json');
    xhr.onload=function(){input.value='';if(xhr.status>=200&&xhr.status<300){showToast('Backup restored');setTimeout(function(){location.reload()},700)}else{showToast('Could not restore the library')}};
    xhr.onerror=function(){input.value='';showToast('Connection error')};
    xhr.send(JSON.stringify({library:data.library}));
  };
  fr.readAsText(file);
}
function libTimeAgo(ts){if(!ts)return 'Never';var diff=Math.max(0,Math.floor(Date.now()/1000)-ts);if(diff<45)return 'Just now';if(diff<3600){var m=Math.floor(diff/60);return m+(m===1?' minute ago':' minutes ago')}if(diff<86400){var h=Math.floor(diff/3600);return h+(h===1?' hour ago':' hours ago')}var d=Math.floor(diff/86400);return d+(d===1?' day ago':' days ago')}
function libStatCell(n,label){return '<div style="min-width:60px"><div style="font-size:20px;font-weight:700;line-height:1.1">'+n+'</div><div style="font-size:11.5px;color:var(--text-faint);margin-top:2px">'+label+'</div></div>'}
function openLibraryRefresh(){var canRefresh=isHostClient();var back=openModal('Refresh library','<div id="libRefreshBody"><div style="color:var(--text-faint);font-size:13px">Loading library info...</div></div>','Close','btn-ghost',null,true);loadLibraryStats(back,canRefresh)}
function loadLibraryStats(back,canRefresh){var body=back.querySelector('#libRefreshBody');if(!body)return;var x=new XMLHttpRequest();x.open('GET','/api/library/stats',true);x.onload=function(){if(back._closed)return;var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){}if(x.status<200||x.status>=300){body.innerHTML='<div style="color:var(--text-faint);font-size:13px">Could not read the library. Try again in a moment.</div>';return}renderLibraryStats(back,d,canRefresh)};x.onerror=function(){if(back._closed)return;body.innerHTML='<div style="color:var(--text-faint);font-size:13px">Connection error.</div>'};x.send()}
function renderLibraryStats(back,d,canRefresh){var body=back.querySelector('#libRefreshBody');if(!body)return;var when=d.lastScan?new Date(d.lastScan*1000):null;var whenAbs=(when&&!isNaN(when.getTime()))?(' on '+when.toLocaleString()):'';var h='<div style="font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Last refreshed</div>';h+='<div id="libRefreshWhen" style="font-size:15px;margin-top:3px">'+escapeHtml(libTimeAgo(d.lastScan))+escapeHtml(whenAbs)+'</div>';h+='<div id="libRefreshStats" style="display:flex;gap:20px;flex-wrap:wrap;margin-top:18px">'+libStatCell(d.songs||0,'songs')+libStatCell(d.artists||0,'artists')+libStatCell(d.albums||0,'albums')+libStatCell(d.genres||0,'genres')+'</div>';h+='<div id="libRefreshStatus" style="margin-top:18px;font-size:12.5px;color:var(--text-faint);line-height:1.5">'+escapeHtml(d.scanning?('Scanning... '+(d.found||0)+' found so far'):'Audiocove watches your music folder and updates on its own. Refresh to rebuild the index right now, for example after adding files or editing tags.')+'</div>';if(canRefresh){h+='<div style="margin-top:16px"><button class="btn-play" id="libRefreshNow"'+(d.scanning?' disabled':'')+'>Refresh now</button></div>'}else{h+='<div style="margin-top:16px;font-size:12px;color:var(--text-faint)">Refreshing is only available on the computer running the server.</div>'}body.innerHTML=h;var b=back.querySelector('#libRefreshNow');if(b)b.onclick=function(){startLibraryRefresh(back,canRefresh)}}
function startLibraryRefresh(back,canRefresh){var b=back.querySelector('#libRefreshNow');if(b){b.disabled=true;b.textContent='Refreshing...'}var st=back.querySelector('#libRefreshStatus');if(st){st.textContent='Scanning... 0 found so far';st.style.color='var(--accent-2)'}var x=new XMLHttpRequest();x.open('POST','/api/library/refresh',true);x.onload=function(){if(back._closed)return;if(x.status<200||x.status>=300){showToast('Could not start the refresh');loadLibraryStats(back,canRefresh);return}setTimeout(function(){watchLibraryRefresh(back,canRefresh)},400)};x.onerror=function(){if(back._closed)return;showToast('Connection error');loadLibraryStats(back,canRefresh)};x.send()}
function watchLibraryRefresh(back,canRefresh){if(back._closed)return;var x=new XMLHttpRequest();x.open('GET','/api/scanprogress',true);x.onload=function(){if(back._closed)return;var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){}if(d.scanning){var st=back.querySelector('#libRefreshStatus');if(st){st.textContent='Scanning... '+(d.found||0)+' found so far';st.style.color='var(--accent-2)'}setTimeout(function(){watchLibraryRefresh(back,canRefresh)},800)}else{loadLibraryStats(back,canRefresh);showToast('Library refreshed')}};x.onerror=function(){if(!back._closed)setTimeout(function(){watchLibraryRefresh(back,canRefresh)},1200)};x.send()}
function openSettings(){var xhr=new XMLHttpRequest();xhr.open('GET','/api/config',true);xhr.onload=function(){var info={};try{info=JSON.parse(xhr.responseText)||{}}catch(e){}showSettingsModal(info)};xhr.onerror=function(){};xhr.send()}
var savedPort=8085;function showSettingsModal(info){var name=(info&&info.name)||'Audiocove',dir=(info&&info.musicDir)||'',port=(info&&info.port)||8085,curPort=Number(location.port)||8085;savedPort=Math.floor(port)||8085;var body='<div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px">Your name in listen parties</div><input type="text" id="settingsUserName" class="modal-input" value="'+escapeAttr(partyMyName())+'" maxlength="24" autocomplete="off"><div style="font-size:12px;color:var(--text-faint);margin-top:6px">This is the name other people see you by in a listen party.</div><div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin-top:14px">Server name</div><input type="text" id="settingsName" class="modal-input" value="'+escapeAttr(name)+'" maxlength="40" autocomplete="off"><div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin-top:14px">Music folder</div><div style="display:flex;gap:8px;align-items:flex-end"><input type="text" id="musicDirInput" class="modal-input" value="'+escapeAttr(dir)+'" placeholder="C:\\Music" autocomplete="off" style="flex:1"><button class="btn-ghost" id="settingsBrowse" title="Choose a folder on this computer"><svg viewBox="0 0 24 24" style="width:16px;height:16px;fill:currentColor"><path d="M10 4H4c-1.1 0-2 .9-2 2v12c0 1.1.9 2 2 2h16c1.1 0 2-.9 2-2V8c0-1.1-.9-2-2-2h-8l-2-2z"/></svg> Browse</button></div><div style="color:var(--text-faint);font-size:11px;text-transform:uppercase;letter-spacing:.8px;margin-top:14px">Port (applies after restart)</div><input type="number" id="settingsPort" class="modal-input" value="'+port+'" min="1" max="65535" step="1"><div style="margin-top:6px;font-size:12px;color:var(--text-faint);line-height:1.45">Some Wi-Fi routers can block the server from other devices on certain ports. <a href="javascript:void(0)" id="portHelpLink" style="color:var(--accent);cursor:pointer">Learn more...</a></div><div style="margin-top:8px;font-size:12px;color:var(--text-faint)">These settings only affect this server and are editable only from this computer. Other devices cannot change them.</div><div style="margin-top:12px;display:flex;align-items:center;gap:8px;font-size:13px;color:var(--text)"><input type="checkbox" id="settingsStop" '+(info.stopOnClose?'checked':'')+' style="width:16px;height:16px;accent-color:var(--accent);flex-shrink:0"><label for="settingsStop" style="cursor:pointer">Stop the server when I close this tab</label></div><div style="font-size:12px;color:var(--text-faint)">If the page on this computer is closed, the server stops after about a minute.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Startup</div><div style="margin-top:8px;display:flex;align-items:center;gap:8px;font-size:13px;color:var(--text)"><input type="checkbox" id="settingsAutostart" style="width:16px;height:16px;accent-color:var(--accent);flex-shrink:0"><label for="settingsAutostart" style="cursor:pointer">Start the server with Windows</label></div><div style="font-size:12px;color:var(--text-faint)">Keeps a server icon in the system tray and starts the server automatically when you sign in. This computer only.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Appearance</div><div style="margin-top:6px;display:flex;gap:8px"><button class="btn-ghost" id="themeLightBtn" style="flex:1">Light</button><button class="btn-ghost" id="themeDarkBtn" style="flex:1">Dark</button></div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Accent color</div><div id="settingsAccent" style="margin-top:8px;display:flex;gap:8px;flex-wrap:wrap">'+accentSwatchesHtml()+'</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Downloads</div><div style="margin-top:10px;display:flex;align-items:center;gap:8px;font-size:13px;color:var(--text)"><input type="checkbox" id="settingsDl" '+(info.allowDownloads?'checked':'')+' style="width:16px;height:16px;accent-color:var(--accent);flex-shrink:0"><label for="settingsDl" style="cursor:pointer">Allow other devices to download songs</label></div><div style="font-size:12px;color:var(--text-faint)">If off, the Download button is hidden and the server refuses downloads. Streaming is not affected.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Share online</div><button class="btn-ghost" id="shareOnlineBtn" style="margin-top:6px;width:100%">Make this library reachable from the internet</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">Gets a public address such as yourname.audiocove.space, protected by a password. Devices on your own network are unaffected.</div><button class="btn-ghost" id="pairDeviceBtn" style="margin-top:12px;width:100%">Drive listen parties from another device</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">Shows a one-time code to type into your phone, or into a browser using the online address, so you are the DJ there too.</div><div style="margin-top:12px;display:flex;align-items:center;gap:8px;font-size:13px;color:var(--text)"><input type="checkbox" id="settingsResume" '+((info&&info.resumeSharing)?'checked':'')+' style="width:16px;height:16px;accent-color:var(--accent);flex-shrink:0"><label for="settingsResume" style="cursor:pointer">Bring the share back automatically</label></div><div style="font-size:12px;color:var(--text-faint)">Off by default. When on, a server that was shared when it stopped will share again by itself after a restart or a crash, so nobody has to be there to press the button.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Library checking</div><input type="number" id="settingsWatch" class="modal-input" value="'+((info&&info.watchSeconds)?info.watchSeconds:15)+'" min="5" max="600" step="5"><div style="font-size:12px;color:var(--text-faint);margin-top:6px">How often the music folder is checked for changes, in seconds. It backs off on its own when nothing is happening, so a larger number saves drive activity on an external disk.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Other devices</div><button class="btn-ghost" id="netCheckBtn" style="margin-top:6px">'+svg('history')+' Check why other devices cannot connect</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">Shows the addresses to open from other devices and whether Windows Firewall allows them.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Server log</div><button class="btn-ghost" id="viewLogBtn" style="margin-top:6px">'+svg('history')+' View server log</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">See the server activity log and clear it if it grows.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Accounts</div><button class="btn-ghost" id="manageAccountsBtn" style="margin-top:6px;width:100%">'+svg('users')+' Manage accounts</button><div style="font-size:12px;color:var(--text-faint);margin-top:6px">See who has an account, change a password, or block someone. Blocking also stops a banned device from returning as a guest.</div><div style="margin-top:14px;font-size:11px;color:var(--text-faint);text-transform:uppercase;letter-spacing:.8px">Backup &amp; restore</div><div style="margin-top:6px;display:flex;gap:8px;flex-wrap:wrap"><button class="btn-ghost" id="backupBtn" style="flex:1">'+svg('download')+' Back up</button><button class="btn-ghost" id="restoreBtn" style="flex:1">'+svg('history')+' Restore</button></div><div style="font-size:12px;color:var(--text-faint);margin-top:6px">Saves your playlists, favorites, play counts and the library index to a file you keep. Restoring replaces them on this device and on the server.</div><input type="file" id="restoreFile" accept="application/json,.json" style="display:none"><div style="margin-top:16px;padding-top:14px;border-top:1px solid var(--border);display:flex;gap:10px;flex-wrap:wrap"><button class="btn-ghost" id="settingsRestart"><svg viewBox="0 0 24 24" style="width:16px;height:16px;fill:currentColor"><path d="M12 5V1L7 6l5 5V7c3.31 0 6 2.69 6 6s-2.69 6-6 6-6-2.69-6-6H4c0 4.42 3.58 8 8 8s8-3.58 8-8-3.58-8-8-8z"/></svg> Restart server</button><button class="btn-danger settings-shutdown" id="settingsShutdown"><svg viewBox="0 0 24 24" style="width:16px;height:16px;fill:currentColor"><path d="M13 3h-2v10h2V3zm4.83 2.17l-1.42 1.42C17.99 7.86 19 9.81 19 12c0 3.87-3.13 7-7 7s-7-3.13-7-7c0-2.19 1.01-4.14 2.58-5.41L6.17 5.17C4.23 6.82 3 9.26 3 12c0 4.97 4.03 9 9 9s9-4.03 9-9c0-2.74-1.23-5.18-3.17-6.83z"/></svg> Shut down server</button></div>';openModal('Settings',body,'Save settings','btn-play',function(close,okb){var un=document.getElementById('settingsUserName');var unv=un?un.value.trim():'';if(unv&&unv!==partyMyName())partySetName(unv);var inp=document.getElementById('musicDirInput');var v=inp?inp.value.trim():'';if(!v){showToast('Enter a music folder path');return false}var nm=document.getElementById('settingsName');var nv=nm?nm.value.trim():'';var pt=document.getElementById('settingsPort');var pv=pt?Math.floor(Number(pt.value)):0;if(!pv||pv<1||pv>65535){showToast('Enter a valid port (1-65535)');return false}var sc=document.getElementById('settingsStop');var scv=sc?sc.checked:true;var dl=document.getElementById('settingsDl');var dlv=dl?dl.checked:allowDownloads;var rs=document.getElementById('settingsResume');var rsv=!!(rs&&rs.checked);var wt=document.getElementById('settingsWatch');var wtv=wt?Math.floor(Number(wt.value)):0;if(!wtv||wtv<5||wtv>600){showToast('Enter a check interval between 5 and 600 seconds');return false}setSavingBtn(okb,true);var x=new XMLHttpRequest();x.open('PUT','/api/config',true);x.setRequestHeader('Content-Type','application/json');x.onload=function(){if(x.status>=200&&x.status<300){var d={};try{d=JSON.parse(x.responseText)}catch(e){}savedPort=d.port||savedPort;setSavingBtn(okb,false,'Save settings');adoptSavedMusicFolder();showToast('Settings saved - restarting server...');execRestart(pv)}else{setSavingBtn(okb,false,'Save settings');showToast('Could not save settings')}};x.onerror=function(){setSavingBtn(okb,false,'Save settings');showToast('Connection error')};x.send(JSON.stringify({musicDir:v,name:nv||name,port:pv,stopOnClose:scv,allowDownloads:dlv,resumeSharing:rsv,watchSeconds:wtv}));return false});var ncb=document.getElementById('netCheckBtn');if(ncb)ncb.onclick=networkCheck;var tl=document.getElementById('themeLightBtn');if(tl)tl.onclick=function(){applyTheme('light')};var td=document.getElementById('themeDarkBtn');if(td)td.onclick=function(){applyTheme('dark')};var aa=document.getElementById('settingsAccent');if(aa)aa.onclick=function(e){var el=e.target.closest?e.target.closest('[data-accent]'):null;if(el)applyAccent(el.getAttribute('data-accent'))};var plh=document.getElementById('portHelpLink');if(plh)plh.onclick=function(){window.open('/help#port','_blank','noopener')};var lb=document.getElementById('viewLogBtn');if(lb)lb.onclick=viewLog;var mab=document.getElementById('manageAccountsBtn');if(mab)mab.onclick=acctManageAccounts;var asb=document.getElementById('settingsAutostart');if(asb){var asg=new XMLHttpRequest();asg.open('GET','/api/autostart',true);asg.onload=function(){try{var d=JSON.parse(asg.responseText)||{};asb.checked=!!d.enabled}catch(e){}};asg.send();asb.onchange=function(){var want=asb.checked;var asp=new XMLHttpRequest();asp.open('POST','/api/autostart',true);asp.setRequestHeader('Content-Type','application/json');asp.onload=function(){try{var d=JSON.parse(asp.responseText)||{};asb.checked=!!d.enabled;showToast(asb.checked?'The server will start with Windows':'The server will no longer start with Windows')}catch(e){asb.checked=!want;showToast('Could not change the startup setting')}};asp.onerror=function(){asb.checked=!want;showToast('Connection error')};asp.send(JSON.stringify({enabled:want}))}}var bkb=document.getElementById('backupBtn');if(bkb)bkb.onclick=backupDownload;var rb=document.getElementById('restoreBtn');if(rb)rb.onclick=function(){var f=document.getElementById('restoreFile');if(f)f.click()};var rf=document.getElementById('restoreFile');if(rf)rf.onchange=function(){handleRestoreFile(this)};var br=document.getElementById('settingsBrowse');if(br)br.onclick=function(){if(br.disabled)return;br.disabled=true;var x=new XMLHttpRequest();x.open('POST','/api/pickfolder',true);x.onload=function(){br.disabled=false;var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){}if(d.cancelled){showToast('Folder selection cancelled');return}if(d.musicDir){var inp=document.getElementById('musicDirInput');if(inp)inp.value=d.musicDir;showToast('Folder selected')}else showToast('Could not open the folder dialog')};x.onerror=function(){br.disabled=false;showToast('Connection error')};x.send()};var rs=document.getElementById('settingsRestart');if(rs)rs.onclick=function(){openModal('Restart the server?','The server restarts in a moment. Everyone on the LAN briefly disconnects and comes back when it is ready.','Restart','btn-play',function(){execRestart(getSavedPort())})};var sd=document.getElementById('settingsShutdown');if(sd)sd.onclick=function(){openModal('Shut down the server?','This stops the server for everyone connected to it. You will not be able to use the player until it is started again.','Shut down','btn-danger',function(){execShutdown()})}}
function getSavedPort(){var pt=document.getElementById('settingsPort');var pv=pt?Math.floor(Number(pt.value)):0;return (pv>=1&&pv<=65535)?pv:(savedPort||8085)}
function aboutApp(){var body='<div class="about-logo"><span class="about-icon"><img src="/favicon.ico" alt="Audiocove" draggable="false"></span><div><div class="about-brand">Audiocove<span class="version">v1.0</span></div><div class="about-sub">A private music server for your home</div></div></div><div class="about-desc">Audiocove turns a folder of music on one computer into a private streaming service for your home. Leave the server running and every phone, tablet, TV or PC on your Wi-Fi can open the address and play the whole library.</div><div class="about-note">No cloud, no ads. Your music stays on your home network unless you choose to share it.</div><div class="about-cr">&copy; 2026 Exe Innovate. All rights reserved.</div>';var m=openModal('About Audiocove',body,'Got it','btn-play',null,true);var acts=m.querySelector('.modal-actions');if(acts){var ok=acts.querySelector('[data-x="ok"]');var mk=function(label,url){var b=document.createElement('button');b.className='btn-ghost';b.textContent=label;b.onclick=function(){window.open(url,'_blank','noopener')};return b};acts.insertBefore(mk('Donate','https://ko-fi.com/exeinn'),ok);acts.insertBefore(mk('Help','/help'),ok)}}
// Fire the callback at most once: a timeout is commonly followed by an error
// event, and a double callback would re-run onDown (blanking the page) or
// re-arm a poll that already finished. The cache-buster is the important part:
// without it the browser can satisfy this GET straight from its HTTP cache
// even though the server is gone, so every poll reports "up" and the page
// claims the shutdown failed after the server had actually stopped.
function serverUp(url,cb){var x=new XMLHttpRequest(),done=false;function fin(up){if(done)return;done=true;cb(up)}x.open('GET',url+(url.indexOf('?')<0?'?':'&')+'_probe='+Date.now()+'_'+Math.random().toString(36).slice(2),true);x.timeout=3000;try{x.setRequestHeader('Cache-Control','no-cache');x.setRequestHeader('Pragma','no-cache')}catch(e){}x.onload=function(){fin(x.status>=200&&x.status<500)};x.onerror=function(){fin(false)};x.onabort=function(){fin(false)};x.ontimeout=function(){fin(false)};x.send()}
function waitForAny(urls,onUp,onTimeout){var attempts=0,ended=false;function tick(){attempts++;var pending=urls.length;for(var i=0;i<urls.length;i++){(function(u){serverUp(u,function(up){if(ended)return;if(up){ended=true;onUp(u);return}pending--;if(pending===0){if(attempts>=25){ended=true;onTimeout();return}setTimeout(tick,500)}})})(urls[i])}}tick()}
function waitForDown(url,onDown,onTimeout,maxAttempts){var attempts=0,ended=false,limit=maxAttempts||25;function tick(){if(ended)return;attempts++;serverUp(url,function(up){if(!up){ended=true;onDown();return}if(attempts>=limit){ended=true;onTimeout();return}setTimeout(tick,500)})}tick()}
function showOverlay(title,sub){var o=document.getElementById('overlay');if(!o){o=document.createElement('div');o.id='overlay';o.className='overlay';document.body.appendChild(o)}o.innerHTML='<div class="overlay-spin"></div><div class="overlay-title">'+title+'</div>'+(sub?'<div class="overlay-sub">'+sub+'</div>':'')}
function clearOverlay(){var o=document.getElementById('overlay');if(o)o.remove()}
function execRestart(targetPort){var np=targetPort&&targetPort!==(Number(location.port)||8085);showOverlay('Restarting server...',np?'Opening the new address in a new tab...':'The page will reload automatically.');var freshTab=null;if(np){try{freshTab=window.open('about:blank','_blank');if(freshTab)freshTab.opener=null}catch(e){freshTab=null}}var s=new XMLHttpRequest();s.open('POST','/api/restart',true);s.send();var url=np?(location.protocol+'//'+location.hostname+':'+targetPort):location.origin;waitForAny([url],function(u){if(np){if(freshTab){try{freshTab.location.href=u;showOverlay('Restarted on the new port','The new address opened in a new tab. This tab can now be closed.');setTimeout(function(){try{window.close()}catch(e){}},500)}catch(e){window.location.href=u}}else{window.location.href=u}}else{window.location.href=u}},function(){clearOverlay();showToast('Server did not come back. Check the server log.')})}
// Set only on the machine that pressed "Shut down server". The shutdown
// event is broadcast to every connected device over /api/push, and only the
// owner's own tab already knows what happened, so it shows its own progress
// view from execShutdown instead of the "the host turned off the server"
// notice meant for listeners.
var selfStoppedServer=false;
function showStoppedScreen(){document.body.innerHTML='<div style="position:fixed;inset:0;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;color:var(--text-faint);text-align:center;background:var(--bg);z-index:300"><svg width="42" height="42" viewBox="0 0 24 24" fill="currentColor"><path d="M13 3h-2v10h2V3zm4.83 2.17l-1.42 1.42C17.99 7.86 19 9.81 19 12c0 3.87-3.13 7-7 7s-7-3.13-7-7c0-2.19 1.01-4.14 2.58-5.41L6.17 5.17C4.23 6.82 3 9.26 3 12c0 4.97 4.03 9 9 9s9-4.03 9-9c0-2.74-1.23-5.18-3.17-6.83z"/></svg><div style="font-size:15px">The server has been stopped.</div><div style="font-size:13px">You can close this tab now.</div></div>';setTimeout(function(){try{window.close()}catch(e){};location.href='about:blank'},900)}
// The stop request is the authority, not the poll. Once the server has
// answered /api/shutdown it is already on its way out, so a probe that never
// reached it means the probe failed (proxy, cache, half-open socket), not that
// the shutdown failed. Reporting "did not stop" there was wrong, and it left
// the page sitting on the overlay forever.
function execShutdown(){selfStoppedServer=true;stopAllPlayback();showOverlay('Shutting down...','Saving things and closing the server.');var s=new XMLHttpRequest(),accepted=false,unconfirmed=false;function confirm(){if(accepted){showStoppedScreen();return}if(unconfirmed){waitForDown(location.origin,showStoppedScreen,didNotStop,6);return}didNotStop()}function didNotStop(){clearOverlay();showToast('Server did not stop; try again.')}s.onload=function(){accepted=s.status>=200&&s.status<500};s.onerror=function(){unconfirmed=true};s.onabort=function(){unconfirmed=true};s.open('POST','/api/shutdown',true);s.send();waitForDown(location.origin,showStoppedScreen,confirm)}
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
// artistAlbums groups an artist's tracks into albums, keeping each album's
// tracks in library order and ordering the albums themselves by year and then
// by name. Without this the albums came out in whatever order the files were
// found in, so playing one record could jump into another part-way through
// instead of running cleanly into the next one.
function artistAlbums(name){
  var map={},order=[];
  for(var i=0;i<tracks.length;i++){
    var t=tracks[i];
    if(t.artist!==name)continue;
    var k=albumKey(t.artist,t.album);
    if(!map[k]){map[k]={key:k,album:t.album,year:0,tracks:[]};order.push(map[k])}
    map[k].tracks.push(t);
  }
  for(var j=0;j<order.length;j++)order[j].year=tracksYear(order[j].tracks);
  order.sort(function(a,b){
    // An album with no readable year sorts after the dated ones rather than
    // before them, since the dated ones are the ones in chronological order.
    if(a.year&&b.year&&a.year!==b.year)return a.year-b.year;
    if(a.year!==b.year)return a.year?-1:1;
    return a.album.localeCompare(b.album);
  });
  return order;
}
// artistRun is the queue for playing one of an artist's albums: the album that
// was tapped first, then the rest of that artist's records in album order.
// Stopping dead at the end of the tapped album is what people complained about -
// they were listening to an artist and expected the rest of their music to
// follow.
function artistRun(name,firstAlbum){
  var albums=artistAlbums(name),start=0,i;
  for(i=0;i<albums.length;i++)if(albums[i].album===firstAlbum){start=i;break}
  var out=[];
  for(i=0;i<albums.length;i++)out=out.concat(albums[(start+i)%albums.length].tracks);
  return out;
}
// keepPlayingOn is what a finished queue runs on into. It appends random songs
// that have not been heard yet to the real queue, so they appear in the queue
// view and can be skipped or removed like any other song. The pick is a plain
// random one rather than a match on genre, year or artist: the point is that
// the music never stops on its own, and matching kept steering every run back
// into the same handful of artists. It returns false only when the whole library
// has already been played in this queue, which is the signal to stop.
function keepPlayingOn(){
  // Never during a listen party. A guest must follow the host's playback, and the
  // host's own queue already decides what comes next for the room.
  if(partyState.joined||partyState.isDj)return false;
  if(!queue.length||!tracks.length)return false;
  // This runs for as long as the listener keeps going, so once the queue gets
  // long the songs already played are dropped from it. They can never be picked
  // again, and leaving them would grow the queue without end.
  if(queue.length>200){queue=queue.slice(queuePos+1);queuePos=-1}
  var heard={};
  for(var i=0;i<queue.length;i++)heard[queue[i]]=true;
  var fresh=[];
  for(var j=0;j<tracks.length;j++)if(!heard[tracks[j].id])fresh.push(tracks[j].id);
  // Everything in the library is already in this queue. Keep what is queued and
  // let it play round again rather than stopping dead.
  if(!fresh.length)return false;
  var want=20,added=0;
  while(added<want&&fresh.length){
    queue.push(fresh.splice(Math.floor(Math.random()*fresh.length),1)[0]);
    added++;
  }
  if(currentView==='queue')renderView('queue',null);
  return added>0;
}
function topArtistsN(n){var m={};for(var i=0;i<tracks.length;i++){var c=playCount(tracks[i].id);if(c>0)m[tracks[i].artist]=(m[tracks[i].artist]||0)+c}var arr=[];for(var k in m)arr.push({name:k,count:m[k]});arr.sort(function(a,b){if(b.count!==a.count)return b.count-a.count;return a.name.localeCompare(b.name)});return arr.slice(0,n)}
function topAlbumsN(n){var m={};for(var i=0;i<tracks.length;i++){var c=playCount(tracks[i].id);if(c>0){var key=albumKey(tracks[i].artist,tracks[i].album);m[key]=(m[key]||0)+c}}var arr=[];for(var k in m)arr.push({key:k,count:m[k]});arr.sort(function(a,b){if(b.count!==a.count)return b.count-a.count;return a.key.localeCompare(b.key)});return arr.slice(0,n)}
function recentTracks(n){var ids=recentIds(),out=[];for(var i=0;i<ids.length&&out.length<n;i++){var t=trackById(ids[i]);if(t)out.push(t)}return out}
var heroCache={key:'',list:[]};var heroIdx=0,heroTimer=null;
function heroKey(){return tracks.length+':'+(tracks.length?tracks[0].id:'')+':'+Math.floor(Date.now()/864e5)}
function heroPicks(n){
  if(!tracks.length)return [];
  var key=heroKey();
  if(heroCache.key===key&&heroCache.list.length)return heroCache.list;
  var out=[],seen={},artistTaken={},i;
  function take(t,strict){
    if(!t||out.length>=n||seen[t.id])return false;
    if(strict&&t.artist&&artistTaken[t.artist])return false;
    seen[t.id]=true;if(t.artist)artistTaken[t.artist]=true;out.push(t);return true;
  }
  var top=topTracksN(40,false);
  var recent=recentTracks(20);
  var fresh=[];
  for(i=0;i<tracks.length;i++)if(!playCount(tracks[i].id))fresh.push(tracks[i]);
  fresh=shuffled(fresh);
  var seq=[],max=Math.max(top.length,fresh.length,recent.length);
  for(i=0;i<max;i++){if(top[i])seq.push(top[i]);if(fresh[i])seq.push(fresh[i]);if(recent[i])seq.push(recent[i])}
  for(i=0;i<seq.length&&out.length<n;i++)take(seq[i],true);
  for(i=0;i<seq.length&&out.length<n;i++)take(seq[i],false);
  if(out.length<n){var all=shuffled(tracks);for(i=0;i<all.length&&out.length<n;i++)take(all[i],true)}
  if(out.length<n){var all2=shuffled(tracks);for(i=0;i<all2.length&&out.length<n;i++)take(all2[i],false)}
  heroCache={key:key,list:out};
  return out;
}
function renderHero(list){
  if(!list.length)return '';
  var kicks=['Suggested for you','Fresh from your library','More to explore','Worth another listen','Picked for you'];
  var h='<section class="hero" id="homeHero" aria-label="Suggested music">';
  h+='<div class="hero-slides">';
  for(var i=0;i<list.length;i++){
    var t=list[i],fav=!!favorites[t.id];
    var sub=escapeHtml(t.artist||'Unknown artist');
    if(t.album)sub+=' &middot; '+escapeHtml(t.album);
    if(t.year)sub+=' &middot; '+t.year;
    h+='<div class="hero-slide'+(i===0?' is-active':'')+'" data-id="'+escapeAttr(t.id)+'"'+(i===0?'':' aria-hidden="true"')+'>';
    h+='<img class="hero-bg" src="/api/cover?path='+encodeURIComponent(t.id)+'" alt=""'+(i===0?'':' loading="lazy"')+' onerror="this.style.display=\'none\'">';
    h+='<div class="hero-scrim"></div>';
    h+='<div class="hero-body">';
    h+='<img class="hero-art" src="/api/cover?path='+encodeURIComponent(t.id)+'" alt=""'+(i===0?'':' loading="lazy"')+' onerror="this.style.visibility=\'hidden\'">';
    h+='<div class="hero-text"><span class="hero-kicker">'+escapeHtml(kicks[i%kicks.length])+'</span>';
    h+='<h3 class="hero-title">'+escapeHtml(t.title)+'</h3>';
    h+='<div class="hero-sub">'+sub+'</div>';
    h+='<div class="hero-cta"><button class="btn-play" data-hero-play>'+svg('play')+'Play</button>';
    h+='<button class="hero-fav'+(fav?' faved':'')+'" data-hero-fav title="'+(fav?'Remove from favorites':'Add to favorites')+'" aria-label="'+(fav?'Remove from favorites':'Add to favorites')+'">'+svg(fav?'heart':'heartOutline')+'</button>';
    h+='</div></div></div></div>';
  }
  h+='</div>';
  if(list.length>1){
    h+='<button class="hero-arrow prev" data-hero-prev aria-label="Previous suggestion">'+svg('chevLeft')+'</button>';
    h+='<button class="hero-arrow next" data-hero-next aria-label="Next suggestion">'+svg('chevRight')+'</button>';
    h+='<div class="hero-dots">';
    for(var d=0;d<list.length;d++)h+='<button class="hero-dot'+(d===0?' on':'')+'" data-hero-dot="'+d+'" aria-label="Show suggestion '+(d+1)+'"></button>';
    h+='</div>';
  }
  h+='</section>';
  return h;
}
function heroGo(i){
  var root=document.getElementById('homeHero');if(!root)return;
  var slides=root.getElementsByClassName('hero-slide');if(!slides.length)return;
  heroIdx=((i%slides.length)+slides.length)%slides.length;
  for(var s=0;s<slides.length;s++){var on=s===heroIdx;slides[s].classList.toggle('is-active',on);slides[s].setAttribute('aria-hidden',on?'false':'true')}
  var dots=root.getElementsByClassName('hero-dot');
  for(var d=0;d<dots.length;d++)dots[d].classList.toggle('on',d===heroIdx);
}
function stopHeroRotation(){if(heroTimer){clearInterval(heroTimer);heroTimer=null}}
function startHeroRotation(){
  stopHeroRotation();
  var root=document.getElementById('homeHero');if(!root)return;
  if(root.getElementsByClassName('hero-slide').length<2)return;
  if(window.matchMedia&&window.matchMedia('(prefers-reduced-motion:reduce)').matches)return;
  heroTimer=setInterval(function(){if(!document.hidden)heroGo(heroIdx+1)},7000);
}
function bindHero(c){
  var root=document.getElementById('homeHero');if(!root){stopHeroRotation();return}
  heroIdx=0;
  var slides=root.getElementsByClassName('hero-slide');
  for(var i=0;i<slides.length;i++){
    (function(slide){
      var id=slide.getAttribute('data-id');
      var playBtn=slide.querySelector('[data-hero-play]');
      var favBtn=slide.querySelector('[data-hero-fav]');
      slide.onclick=function(){var t=trackById(id);if(t)navigate('albumDetail',albumKey(t.artist,t.album))};
      if(playBtn)playBtn.onclick=function(ev){if(ev)ev.stopPropagation();var t=trackById(id);if(!t)return;var info=albumTracks(albumKey(t.artist,t.album));var list=(info&&info.tracks&&info.tracks.length)?info.tracks:[t];playFromList(list,id)};
      if(favBtn)favBtn.onclick=function(ev){if(ev)ev.stopPropagation();var t=trackById(id);if(!t)return;var fav=!favorites[id];setFavorite(id,fav);favBtn.classList.toggle('faved',fav);favBtn.innerHTML=svg(fav?'heart':'heartOutline');favBtn.title=fav?'Remove from favorites':'Add to favorites';favBtn.setAttribute('aria-label',favBtn.title);showToast(fav?'Added to favorites':'Removed from favorites')};
    })(slides[i]);
  }
  var prev=root.querySelector('[data-hero-prev]'),nxt=root.querySelector('[data-hero-next]');
  if(prev)prev.onclick=function(){heroGo(heroIdx-1)};
  if(nxt)nxt.onclick=function(){heroGo(heroIdx+1)};
  var dots=root.getElementsByClassName('hero-dot');
  for(var d=0;d<dots.length;d++){(function(el){el.onclick=function(){heroGo(parseInt(el.getAttribute('data-hero-dot'),10)||0)}})(dots[d])}
  root.onmouseenter=stopHeroRotation;
  root.onmouseleave=startHeroRotation;
  root.onfocusin=stopHeroRotation;
  root.onfocusout=function(){startHeroRotation()};
  var sx=null;
  root.addEventListener('touchstart',function(e){sx=e.touches[0].clientX},{passive:true});
  root.addEventListener('touchend',function(e){if(sx===null)return;var dx=e.changedTouches[0].clientX-sx;sx=null;if(Math.abs(dx)>40)heroGo(heroIdx+(dx<0?1:-1))},{passive:true});
  startHeroRotation();
}
function renderHome(c){var rec=recentTracks(6),topS=topTracksN(6,false),topA=topArtistsN(10),topAl=topAlbumsN(10);var h='<div class="view-header"><h2>Home</h2><span class="count">'+tracks.length+' songs in library</span></div>';h+=renderHero(heroPicks(8));if(rec.length){var recHtml='';for(var r=0;r<rec.length;r++){var t=rec[r];recHtml+='<div class="track-mini" data-id="'+t.id+'"><span class="tm-art" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(t.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(t.title)+'</div><div class="tm-artist">'+artistLinkHtml(t.artist,'art-clip',false)+'</div></div><span class="tm-plays">'+playCount(t.id)+' plays</span></div>'}h+=sec('Recently played',rec.length+' songs','<div class="tm-grid">'+recHtml+'</div>')}if(topS.length)h+=sec('Your top songs','','<div class="tm-grid">'+topSongsHtml(topS)+'</div>');if(topA.length)h+=sec('Top artists',topA.length+'','<div class="card-scroll"><div class="artist-grid">'+topArtistsHtml(topA)+'</div></div>');if(topAl.length){var keys=[];for(var al=0;al<topAl.length;al++)keys.push(topAl[al].key);h+=sec('Top albums',topAl.length+'','<div class="card-scroll">'+albumGridHtml(keys)+'</div>')}if(!rec.length&&!topS.length){var starters=homeStarters(12);if(starters.length)h+=sec('Start with','Tap any song to begin','<div class="tm-grid">'+starterTracksHtml(starters)+'</div>')}c.innerHTML=h;bindHome(c,rec,topS);bindHero(c)}
function topSongsHtml(list){var s='';for(var i=0;i<list.length;i++){var t=list[i];s+='<div class="track-mini" data-id="'+t.id+'"><span class="tm-art" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(t.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(t.title)+'</div><div class="tm-artist">'+artistLinkHtml(t.artist,'art-clip',false)+'</div></div><span class="tm-plays">'+playCount(t.id)+' plays</span></div>'}return s}
function topArtistsHtml(arr){var s='';for(var i=0;i<arr.length;i++){s+='<div class="artist-card" data-artist="'+escapeAttr(arr[i].name)+'">'+artistAvatarHtml(arr[i].name)+'<div class="artist-name">'+escapeHtml(arr[i].name)+'</div><div class="artist-meta">'+arr[i].count+' plays</div></div>'}return s}
// homeStarters is the "Start with" fallback for a library with no play history
// yet: a spread of songs across artists so first-time listeners have something
// to tap instead of an empty home. Once anything has been played, the real
// Recently played / top sections take over.
function homeStarters(n){if(tracks.length<=n)return tracks.slice(0,n);var p=partyRandomReqPool(n);return (p&&p.length)?p:tracks.slice(0,n)}
function starterTracksHtml(list){var s='';for(var i=0;i<list.length;i++){var t=list[i];s+='<div class="track-mini" data-id="'+t.id+'"><span class="tm-art" aria-hidden="true">'+svg('note')+'<img src="/api/cover?path='+encodeURIComponent(t.id)+'" loading="lazy" alt="" onerror="this.style.display=\'none\'"></span><div class="tm-info"><div class="tm-title">'+escapeHtml(t.title)+'</div><div class="tm-artist">'+artistLinkHtml(t.artist,'art-clip',false)+'</div></div></div>'}return s}
function bindHome(c,rec,topS){var lists=[];if(rec.length)lists.push(rec);if(topS.length)lists.push(topS);var minis=c.getElementsByClassName('track-mini');for(var i=0;i<minis.length;i++){(function(row){row.onclick=function(){var id=row.getAttribute('data-id');playFromList(topSongsForHome(id),id)}})(minis[i])}var cards=c.getElementsByClassName('artist-card');for(var k=0;k<cards.length;k++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[k])}bindAlbumGrid(c)}
function topSongsForHome(id){var t=trackById(id);if(!t)return [];var out=[];for(var i=0;i<tracks.length;i++)if(tracks[i].artist===t.artist)out.push(tracks[i]);return out}
function openLyrics(){if(currentTrackIndex<0){showToast('Nothing is playing');return}if(document.getElementById('lyrFull'))return;var t=tracks[currentTrackIndex];var ov=document.createElement('div');ov.id='lyrFull';ov.className='lyr-full';ov.innerHTML='<div class="lyr-head"><button class="lyr-back" id="lyrBack" aria-label="Close" title="Close">'+svg('close')+'</button><div class="lyr-info"><div class="lyr-title" id="lyrFulTitle">'+escapeHtml(t.title)+'</div><div class="lyr-artist" id="lyrFulArtist">'+artistLinkHtml(t.artist,'art-clip')+'</div></div><button class="lyr-update" id="lyrUpdateBtn" style="display:none" onclick="updateLyrics()" title="Search LRCLIB for lyrics" aria-label="Update lyrics">Update lyrics</button></div><div class="lyr-body"><div class="np-lyrics-panel open" id="npLyricsPanel">Loading lyrics...</div></div><div class="lyr-foot"><button class="ctrl-btn play-main" id="lyrFullPlay" title="'+(audio.paused?'Play':'Pause')+'" aria-label="'+(audio.paused?'Play':'Pause')+'">'+svg(audio.paused?'play':'pause')+'</button></div>';function close(){ov.remove();lastLyricIdx=-1;lyricLines=[]}document.body.appendChild(ov);document.getElementById('lyrBack').onclick=close;document.getElementById('lyrFullPlay').onclick=togglePlay;lastLyricIdx=-1;lyricLines=[];loadNPLyrics()}function toggleNpFav(){if(currentTrackIndex<0)return;var id=tracks[currentTrackIndex].id,fav;if(favorites[id]){delete favorites[id];fav=false}else{favorites[id]=true;fav=true}saveFavorites();var b=document.getElementById('npFavBtn');if(b){b.innerHTML=svg(fav?'heart':'heartOutline');b.classList.toggle('active',fav);b.title=fav?'Unfavorite':'Favorite';b.setAttribute('aria-label',b.title)}}
function renderNowPlaying(c){if(currentTrackIndex<0){c.innerHTML=emptyHtml('Nothing is playing. Pick a song to get started.');return}var t=tracks[currentTrackIndex];c.innerHTML='<div class="np-stage"><div class="np-head"><span class="np-party-chip" id="npPartyChip" style="display:none"></span></div><div class="np-content"><div class="big-player"><div class="np-cover-wrap"><svg id="npDef" viewBox="0 0 24 24"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg><img id="npCover" src="" alt="Artwork"></div><div class="np-info"><div class="np-title" id="npTitle"></div><div class="np-artist artist-link" id="npArtist"></div><div class="np-album" id="npAlbum"></div><div class="np-actions"><button class="np-ibtn'+(favorites[t.id]?' active':'')+'" id="npFavBtn" title="Favorite" aria-label="Favorite">'+svg(favorites[t.id]?'heart':'heartOutline')+'</button><button class="np-ibtn" id="npLyricBtn" title="Lyrics" aria-label="Lyrics">'+svg('lyrics')+'</button><button class="np-ibtn" id="npSleepBtn" title="Sleep timer" aria-label="Sleep timer">'+svg('moon')+'</button><button class="np-ibtn" id="npMenuBtn" title="More options" aria-label="More options">'+svg('dots')+'</button></div><div class="np-listen-badge" id="npListenBadge" style="display:none"></div></div></div></div></div>';var npAlbumEl=document.getElementById('npAlbum');npAlbumEl.onclick=function(){navigate('albumDetail',npAlbumEl.getAttribute('data-key'))};document.getElementById('npFavBtn').onclick=toggleNpFav;document.getElementById('npLyricBtn').onclick=openLyrics;document.getElementById('npMenuBtn').onclick=function(){openTrackMenu(this,t)};document.getElementById('npSleepBtn').onclick=openSleepTimer;refreshNpPartyChip();refreshNowPlayingUI();refreshSleepUI()}
function refreshNpPartyChip(){var chip=document.getElementById('npPartyChip');if(!chip)return;if(partyState.active){chip.style.display='inline-flex';chip.innerHTML='<span class="dot"></span><svg viewBox="0 0 24 24"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5s-3 1.34-3 3 1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg>'+(partyState.listeners||0)+' listening';chip.title='Listen party is live'}else{chip.style.display='none'}}
var lyricLines=[];
function setLyricsUpdateVisible(v){var b=document.getElementById('lyrUpdateBtn');if(b)b.style.display=v?'inline-flex':'none'}
function setLyricsUpdateLabel(t){var b=document.getElementById('lyrUpdateBtn');if(b){b.disabled=t!=='Update lyrics';b.textContent=t}}
function renderLyricsInto(p,txt,synced,src){if(!txt||!String(txt).trim()){lyricLines=[];p.dataset.synced='0';p.innerHTML='<div class="lyr-note" style="padding:0">No lyrics found for this song.</div>';return}if(synced){renderSyncedLyrics(p,txt,src);return}p.innerHTML='';p.dataset.synced='0';p.textContent=txt;if(src==='lrclib'){p.insertAdjacentHTML('beforeend','<div class="lyr-note" style="padding:0">Lyrics provided by LRCLIB</div>')}p.style.display=''}
function loadNPLyrics(){var panel=document.getElementById('npLyricsPanel');if(!panel)return;if(currentTrackIndex<0)return;lastLyricIdx=-1;lyricLines=[];var id=tracks[currentTrackIndex].id;panel.style.display='';panel.dataset.synced='0';panel.innerHTML='<div style="color:var(--text-faint)">Loading lyrics...</div>';setLyricsUpdateVisible(false);var xhr=new XMLHttpRequest();xhr.open('GET','/api/lyrics?path='+encodeURIComponent(id),true);xhr.onload=function(){var p=document.getElementById('npLyricsPanel');if(!p)return;var d={};try{d=JSON.parse(xhr.responseText)}catch(e){d={}}var txt=(xhr.status>=200&&xhr.status<300)?(d.text||''):'';renderLyricsInto(p,txt,!!d.synced,d.source||'file');setLyricsUpdateVisible(d.source==='file'&&!!String(d.text||'').trim())};xhr.onerror=function(){var p=document.getElementById('npLyricsPanel');if(p)renderLyricsInto(p,'',false,'file')};xhr.send()}
// The embedded lyrics may be anything, so "Update lyrics" asks the server to
// force a fresh LRCLIB lookup. The server reports whether it reached the
// internet at all, and the on-screen lyrics are only swapped when it found
// something.
function lyricsNoInternet(){openModal('No internet connection','<div style="font-size:13px;color:var(--text-dim);line-height:1.6">Could not reach LRCLIB. Make sure the server has an internet connection, then try again.</div>','OK','btn-play')}
function updateLyrics(){if(currentTrackIndex<0)return;var id=tracks[currentTrackIndex].id;setLyricsUpdateLabel('Searching...');var xhr=new XMLHttpRequest();xhr.open('GET','/api/lyrics?path='+encodeURIComponent(id)+'&refresh=1',true);xhr.onload=function(){setLyricsUpdateLabel('Update lyrics');if(xhr.status<200||xhr.status>=300){showToast('Could not search for lyrics');return}var d={};try{d=JSON.parse(xhr.responseText)}catch(e){d={}}if(d.offline){lyricsNoInternet();return}if(!d.found||!String(d.text||'').trim()){showToast('No lyrics found on LRCLIB');return}var p=document.getElementById('npLyricsPanel');if(p){lastLyricIdx=-1;renderLyricsInto(p,d.text,!!d.synced,d.source||'lrclib')}setLyricsUpdateVisible(false);showToast('Lyrics updated')};xhr.onerror=function(){setLyricsUpdateLabel('Update lyrics');showToast('Connection error')};xhr.send()}
function renderSyncedLyrics(p,text,src){var re=/^\[(\d{1,3}):(\d{2})(?:\.(\d{1,3}))?\]\s*(.*)$/;var lines=text.split('\n');var html='';for(var i=0;i<lines.length;i++){var raw=lines[i].replace(/\r/g,'');var m=re.exec(raw);if(!m){if(raw.indexOf('[')===0)continue;lyricLines.push(-1);html+='<div class="lyr-line">'+(raw?escapeHtml(raw):'&nbsp;')+'</div>';continue}var sec=parseInt(m[1],10)*60+parseInt(m[2],10)+(m[3]?parseInt(m[3],10)/Math.pow(10,m[3].length):0);lyricLines.push(sec);html+='<div class="lyr-line">'+(m[4]?escapeHtml(m[4]):'&nbsp;')+'</div>'}p.innerHTML=html+'<div class="lyr-note">'+(src==='lrclib'?'Lyrics provided by LRCLIB':'Synced lyrics &mdash; highlighted line follows the song')+'</div>';p.dataset.synced='1';p.style.display='';updateLyricHighlight()}
var lastLyricIdx=-1;function updateLyricHighlight(){var p=document.getElementById('npLyricsPanel');if(!p||p.style.display==='none'||p.dataset.synced!=='1'||!lyricLines.length)return;var sc=p.closest('.lyr-body')||p;var t=audio.currentTime||0,idx=-1;for(var i=0;i<lyricLines.length;i++){if(lyricLines[i]>=0&&lyricLines[i]<=t)idx=i;else if(lyricLines[i]>t)break}if(idx===lastLyricIdx)return;lastLyricIdx=idx;var kids=p.children;for(var j=0;j<kids.length;j++){kids[j].classList.toggle('active',j===idx)}if(idx>=0){var el=kids[idx];var rel=el.getBoundingClientRect().top-sc.getBoundingClientRect().top;if(rel<sc.clientHeight/3||rel>sc.clientHeight*2/3){var target=sc.scrollTop+rel-sc.clientHeight/2+el.offsetHeight/2;if(target<0)target=0;if(target>sc.scrollHeight-sc.clientHeight)target=Math.max(0,sc.scrollHeight-sc.clientHeight);if(sc.scrollTo)sc.scrollTo({top:target,behavior:'smooth'});else sc.scrollTop=target}}}
function playCardAlbum(card){var artist=card.getAttribute('data-artist'),album=card.getAttribute('data-album'),info=albumTracks(albumKey(artist,album));if(info.tracks.length)playFromList(info.tracks,info.tracks[0].id)}
function genreList(){var m={};for(var i=0;i<tracks.length;i++){var g=(tracks[i].genre||'').trim()||'Unknown';m[g]=(m[g]||0)+1}var arr=[];for(var k in m)arr.push({name:k,count:m[k]});arr.sort(function(a,b){if(b.count!==a.count)return b.count-a.count;return a.name.localeCompare(b.name)});return arr}
function genreTracks(g){g=(g||'').trim()||'Unknown';var out=[];for(var i=0;i<tracks.length;i++){var gg=(tracks[i].genre||'').trim()||'Unknown';if(gg===g)out.push(tracks[i])}return out}
function renderGenres(c){var h='<div class="view-header"><h2>Genres</h2></div>';var list=genreList();if(!list.length){c.innerHTML=h+emptyHtml('No genre tags found in your music.');return}var grid='<div class="genre-grid">';for(var i=0;i<list.length;i++){grid+='<div class="genre-card" data-genre="'+escapeAttr(list[i].name)+'"><div class="genre-art">'+svg('tag')+'</div><div class="genre-name">'+escapeHtml(list[i].name)+'</div><div class="genre-meta">'+list[i].count+' '+(list[i].count===1?'song':'songs')+'</div></div>'}grid+='</div>';h+=sec('All genres',list.length,grid);c.innerHTML=h;var cards=c.getElementsByClassName('genre-card');for(var j=0;j<cards.length;j++){(function(card){card.onclick=function(){navigate('genreDetail',card.getAttribute('data-genre'))}})(cards[j])}}
function folderKids(dir){dir=dir||'';var prefix=dir?dir+'/':'';var subs={},songs=[],out=[];for(var i=0;i<tracks.length;i++){var id=tracks[i].id;if(dir&&id.substring(0,prefix.length)!==prefix)continue;var rest=id.substring(prefix.length);if(rest.indexOf('/')>=0){var seg=rest.substring(0,rest.indexOf('/'));subs[seg]=(subs[seg]||0)+1}else{songs.push(tracks[i])}}var names=Object.keys(subs).sort();for(var k=0;k<names.length;k++)out.push({name:names[k],count:subs[names[k]]});return {subs:out,songs:songs}}
function folderTracks(dir){dir=dir||'';var prefix=dir?dir+'/':'';var out=[];for(var i=0;i<tracks.length;i++){var id=tracks[i].id;if(!dir||id.substring(0,prefix.length)===prefix)out.push(tracks[i])}return out}
// folderGridHtml is the grid of subfolders, shared by the folder list and by
// each folder's own page. dir is the path being listed, so every card carries
// the full path of what it opens. Both pages get the jump bar too: a deep
// library holds hundreds of folders, which is just as long to scroll as a list
// of artists.
function folderGridHtml(subs,dir){
  if(!subs.length)return '';
  var names=[],i;
  for(i=0;i<subs.length;i++)names.push(subs[i].name);
  // Grouped by letter and no longer in whatever order the walk found them, so
  // the jump strip and the grid agree on which folder is the first D.
  var ord=subs.slice().sort(function(a,b){return azCmp(a.name,b.name)});
  var h=azBar(names,'Jump to folder')+'<div class="folder-grid">';
  for(i=0;i<ord.length;i++){
    var sub=ord[i];
    var cd=dir?dir+'/'+sub.name:sub.name;
    h+='<div class="folder-card az-item" data-az="'+escapeAttr(azLetter(sub.name))+'" data-dir="'+escapeAttr(cd)+'"><div class="folder-ic">'+svg('folder')+'</div><div class="folder-name">'+escapeHtml(sub.name)+'</div><div class="folder-meta">'+subs[i].count+' '+(subs[i].count===1?'song':'songs')+'</div></div>';
  }
  return h+'</div>';
}
function renderFolders(c){var k=folderKids('');var h='<div class="view-header"><h2>Folders</h2></div>';if(!k.subs.length&&!k.songs.length){c.innerHTML=h+emptyHtml('Your music is stored outside folders.');return}if(k.subs.length)h+='<div class="sec">'+folderGridHtml(k.subs,'')+'</div>';c.innerHTML=h;if(k.songs.length){h+='<div class="sec"><div class="sec-title">Songs<span class="cnt">'+k.songs.length+'</span></div><table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="fRootBody"></tbody></table></div>';c.innerHTML=h;renderTrackRows(k.songs,null,null,null,'fRootBody')}else{c.innerHTML=h}var cards=c.getElementsByClassName('folder-card');for(var j=0;j<cards.length;j++){(function(card){card.onclick=function(){navigate('folderDetail',card.getAttribute('data-dir'))}})(cards[j])}bindAzBar(c)}
function renderFolder(c,dir){dir=dir||'';var k=folderKids(dir),all=folderTracks(dir);var segs=dir?dir.split('/'):[];var name=segs.length?segs[segs.length-1]:'Folders';var h='<div class="folder-nav"><button class="btn-ghost btn-back" id="folderUpBtn" title="Go up one level" aria-label="Up one level">'+svg('back')+' Up</button><div class="crumbs"><span class="chip" data-dir="">All folders</span>';var acc='';for(var s=0;s<segs.length;s++){acc=acc?(acc+'/'+segs[s]):segs[s];h+='<span class="chip" data-dir="'+escapeAttr(acc)+'">'+escapeHtml(segs[s])+'</span>'}h+='</div><div class="view-actions"><button class="btn-play" id="folderPlayBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="folderShuffleBtn">'+svg('shuffle')+' Shuffle</button></div></div>';if(!k.subs.length&&!k.songs.length){c.innerHTML=h+emptyHtml('This folder is empty.');var pb0=document.getElementById('folderPlayBtn');if(pb0)pb0.onclick=function(){showToast('Nothing to play')};var sb0=document.getElementById('folderShuffleBtn');if(sb0)sb0.onclick=function(){showToast('Nothing to play')};var ub0=document.getElementById('folderUpBtn');if(ub0)ub0.onclick=function(){var p0=dir.indexOf('/')>=0?dir.substring(0,dir.lastIndexOf('/')):'';if(p0)navigate('folderDetail',p0);else navigate('folders')};var chips0=c.getElementsByClassName('chip');for(var bc=0;bc<chips0.length;bc++){(function(ch){ch.onclick=function(){var d=ch.getAttribute('data-dir');if(!d)navigate('folders');else navigate('folderDetail',d)}})(chips0[bc])}return}if(k.subs.length)h+='<div class="sec">'+folderGridHtml(k.subs,dir)+'</div>';if(k.songs.length){h+='<div class="sec"><div class="sec-title">Songs<span class="cnt">'+k.songs.length+'</span></div><table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="tBody"></tbody></table></div>'}c.innerHTML=h;var cards=c.getElementsByClassName('folder-card');for(var a=0;a<cards.length;a++){(function(card){card.onclick=function(){navigate('folderDetail',card.getAttribute('data-dir'))}})(cards[a])}bindAzBar(c);var chips=c.getElementsByClassName('chip');for(var b=0;b<chips.length;b++){(function(ch){ch.onclick=function(){var d=ch.getAttribute('data-dir');if(!d)navigate('folders');else navigate('folderDetail',d)}})(chips[b])}var pb=document.getElementById('folderPlayBtn');if(pb)pb.onclick=function(){var arr=all;if(!arr.length){showToast('Nothing to play');return}playFromList(arr,arr[0].id)};var sb=document.getElementById('folderShuffleBtn');if(sb)sb.onclick=function(){playShuffledList(all,'Shuffled '+all.length+' songs')};var ub=document.getElementById('folderUpBtn');if(ub)ub.onclick=function(){var parent=dir.indexOf('/')>=0?dir.substring(0,dir.lastIndexOf('/')):'';if(parent)navigate('folderDetail',parent);else navigate('folders')};if(k.songs.length)renderTrackRows(k.songs)}
function renderGenre(c,g){var all=genreTracks(g||''),arr=filterList(all);if(!all.length){c.innerHTML='<div class="view-header"><h2>Genre</h2></div>'+emptyHtml('Genre not found.');return}renderTrackTable(c,arr,'No matching songs.',g||'Unknown','<button class="btn-play" id="playGenreBtn">'+svg('play')+' Play</button><button class="btn-ghost" id="genreShuffleBtn">'+svg('shuffle')+' Shuffle</button>');var pg=document.getElementById('playGenreBtn');if(pg)pg.onclick=function(){playFromList(all,all[0].id)};var gs=document.getElementById('genreShuffleBtn');if(gs)gs.onclick=function(){playMixList(all,escapeHtml(g||'Unknown')+' mix',true)}}
var lastMix=[];
function shuffled(arr){var a=arr.slice();for(var i=a.length-1;i>0;i--){var k=Math.floor(Math.random()*(i+1));var tmp=a[i];a[i]=a[k];a[k]=tmp}return a}
function setShuffleUI(){var b=document.getElementById(shuffleBtnId);if(b)b.classList.toggle('active',!!queueShuffled)}
function playShuffledList(list,label){if(!list||!list.length){showToast('Nothing to play');return}var src=shuffled(list);playFromList(src,src[0].id);queueShuffled=true;origQueue=list.slice();setShuffleUI();if(label)showToast(label)}
function playMixList(list,label,shuffleIt){var src=list.slice();if(!src.length){showToast('Nothing to play here yet');return}lastMix=list.slice();if(shuffleIt)src=shuffled(src);playFromList(src,src[0].id);if(shuffleIt){queueShuffled=true;origQueue=list.slice();setShuffleUI()}showToast(label+' started')}
function smartMixCards(){var cards=[],top=topTracksN(30,false);if(!top.length)top=topTracksN(30,true);if(top.length)cards.push({k:'top',t:'Your top songs',s:'Your most-played tracks, remixed.',count:top.length,fn:function(){playMixList(top,'Top songs mix',true)}});var fav=favoriteTracks();if(fav.length)cards.push({k:'fav',t:'Favorites mix',s:'Everything you hearted, mixed.',count:fav.length,fn:function(){playMixList(fav,'Favorites mix',true)}});var fresh=[];for(var i=0;i<tracks.length;i++)if(!playCount(tracks[i].id))fresh.push(tracks[i]);if(fresh.length)cards.push({k:'fresh',t:'Fresh finds',s:'Songs you have not played yet.',count:fresh.length,fn:function(){playMixList(fresh,'Fresh finds mix',true)}});var rec=recentIds(),rd=[];for(var r=0;r<tracks.length;r++){var tt=tracks[r];if(playCount(tt.id)>=2&&rec.indexOf(tt.id)<0)rd.push(tt)}rd.sort(function(a,b){return playCount(b.id)-playCount(a.id)});if(rd.length>=4)cards.push({k:'redis',t:'Rediscover',s:'Played often before, not much lately.',count:rd.length,fn:function(){playMixList(rd,'Rediscover mix',true)}});var un=[];for(var u=0;u<tracks.length;u++){var ft=tracks[u];if(favorites[ft.id]&&playCount(ft.id)<=1)un.push(ft)}if(un.length>=4)cards.push({k:'under',t:'Underrated favorites',s:'Hearted but rarely played.',count:un.length,fn:function(){playMixList(un,'Underrated favorites mix',true)}});var am={},arTop=null,arMax=0;for(var a=0;a<tracks.length;a++){var atr=tracks[a],pc=playCount(atr.id);if(pc){am[atr.artist]=(am[atr.artist]||0)+pc;if(am[atr.artist]>arMax){arMax=am[atr.artist];arTop=atr.artist}}}if(arTop){var atr2=[];for(var b=0;b<tracks.length;b++)if(tracks[b].artist===arTop)atr2.push(tracks[b]);if(atr2.length>=4)cards.push({k:'art',t:escapeHtml(arTop)+' focus',s:'Everything by your most-played artist.',count:atr2.length,fn:function(){playMixList(atr2,arTop+' focus mix',true)}})}var gm={};for(var d=0;d<tracks.length;d++){var gt=tracks[d],gn=(gt.genre||'').trim(),gc=playCount(gt.id);if(!gn||!gc)continue;gm[gn]=(gm[gn]||0)+gc}var topG=null,tgMax=0;for(var g in gm)if(gm[g]>tgMax){tgMax=gm[g];topG=g}if(topG){var gts=genreTracks(topG);if(gts.length>=4)cards.push({k:'gen',t:escapeHtml(topG)+' mix',s:'Your most-listened genre, mixed.',count:gts.length,fn:function(){playMixList(gts,topG+' mix',true)}})}return cards}
function renderMixes(c){var madeForYou=smartMixCards();var h='<div class="view-header"><h2>Mixes</h2>'+(lastMix.length?'<button class="btn-ghost" id="saveMixBtn">'+svg('plus')+' Save last mix as playlist</button>':'')+'</div>';if(!madeForYou.length){c.innerHTML=h+emptyHtml('Play and favorite a few songs and smart mixes will appear here.');return}var grid='<div class="mix-grid">';for(var i=0;i<madeForYou.length;i++){grid+='<div class="mix-card" data-mix="'+madeForYou[i].k+'"><div class="mix-art">'+svg('sparkles')+'</div><div class="mix-name">'+madeForYou[i].t+'</div><div class="mix-sub">'+madeForYou[i].count+' songs &middot; '+madeForYou[i].s+'</div></div>'}grid+='</div>';h+=sec('Made for you',madeForYou.length,grid);var gl=genreList();if(gl.length){var chips='<div class="genre-chips">';for(var n=0;n<gl.length;n++){chips+='<button class="chip" data-genre="'+escapeAttr(gl[n].name)+'">'+escapeHtml(gl[n].name)+'</button>'}chips+='</div>';h+=sec('Genre mixes',gl.length,chips)}c.innerHTML=h;var cards=c.getElementsByClassName('mix-card');for(var q=0;q<cards.length;q++){(function(card){var mk=card.getAttribute('data-mix');card.onclick=function(){for(var w=0;w<madeForYou.length;w++)if(madeForYou[w].k===mk)madeForYou[w].fn()}})(cards[q])}var chipsEl=c.getElementsByClassName('chip');for(var z=0;z<chipsEl.length;z++){(function(chip){chip.onclick=function(){var gn=chip.getAttribute('data-genre');playMixList(genreTracks(gn),gn+' mix',true)}})(chipsEl[z])}var sb=document.getElementById('saveMixBtn');if(sb)sb.onclick=saveMixAsPlaylist}
function plSaveMany(defaultName,ids,done){if(!ids.length){showToast('Nothing to save');return}openModal('Save as playlist','<div>Keep these '+ids.length+' songs as a playlist for later?</div><input type="text" id="savePlName" class="modal-input" value="'+escapeAttr(defaultName)+'" maxlength="60" autocomplete="off"><div style="font-size:12px;color:var(--text-faint);margin-top:6px">'+ids.length+' songs will be included.</div>','Save','btn-play',function(){var inp=document.getElementById('savePlName');var nm=inp?inp.value.trim():'';if(!nm){showToast('Enter a name');return false}plApi('POST','/api/playlists',{name:nm,mode:'host',owner:partyMyName(),uid:partyDeviceId(),tracks:ids},function(st,d){if(st>=200&&st<300){showToast('Playlist created');if(done)done();plRefetch();navigate('playlists')}else showToast(d.error||'Could not create the playlist')});return true})}
function saveMixAsPlaylist(){var ids=[];for(var i=0;i<lastMix.length;i++)ids.push(lastMix[i].id);plSaveMany('My mix '+new Date().toLocaleDateString(),ids,function(){lastMix=[]})}
function saveQueueAsPlaylist(){plSaveMany('Queue '+new Date().toLocaleDateString(),queue.slice(),null)}
function networkCheck(){var modal=openModal('Check other devices','<div style="font-size:12px;color:var(--text-faint)">Checking the network...</div>','Close','btn-play',function(){return true},true);var box=modal.querySelector('.modal-body');var xhr=new XMLHttpRequest();xhr.open('GET','/api/network',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){try{showNetworkResult(JSON.parse(xhr.responseText),box)}catch(e){box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Could not read the result.</div>'}}else{box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Network check is only available on this computer.</div>'}};xhr.onerror=function(){box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Connection error.</div>'};xhr.send()}
function showNetworkResult(d,box){var h='';for(var i=0;i<d.urls.length;i++){h+='<div class="net-addr"><a href="'+d.urls[i]+'">'+escapeHtml(d.urls[i])+'</a></div>'}var ln='<div class="net-addr">Listening on all interfaces, port '+d.port+'</div>';var msg;if(d.lanCandidate){msg='<div style="color:var(--text-dim);font-size:12px;margin:8px 0">Your network looks fine. Try opening a network address from your phone or another computer.</div>'}else{msg='<div style="color:#fca5a5;font-size:12px;margin:6px 0">This computer is not on a LAN network, so other devices cannot reach it right now.</div>'}var fw='';if(d.firewallAllowed){fw='<div style="color:var(--accent-2);font-size:12px">Firewall: port '+d.port+' is allowed</div>'}else{fw='<div style="color:#fca5a5;font-size:12px">Firewall: port '+d.port+' is blocked for other devices</div><button class="btn-play" id="fwAddBtn" style="margin-top:8px;font-size:12px">Allow port '+d.port+' in firewall</button>'}box.innerHTML='<div style="font-size:13px;color:var(--text);margin-bottom:8px">Connect from another device using:</div>'+h+ln+fw+msg+'<div style="font-size:11px;color:var(--text-faint);margin-top:8px">Open any of the addresses above in a browser on the other device. If that fails, check the firewall and that both devices share the same Wi-Fi.</div>';var fb=document.getElementById('fwAddBtn');if(fb)fb.onclick=function(){addFirewallRule(d,box)}}
function addFirewallRule(d,box){box.innerHTML='<div style="font-size:12px;color:var(--text-faint)">Adding firewall rule...</div>';var xhr=new XMLHttpRequest();xhr.open('POST','/api/firewalladd',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){box.innerHTML='<div style="color:var(--accent-2);font-size:12px">Firewall rule added. Try connecting again - Windows may show a prompt to allow access.</div>'}else{box.innerHTML='<div style="color:#fca5a5;font-size:12px">Could not add the firewall rule. It may already exist, or you need to run the server as administrator once.</div>'}};xhr.onerror=function(){box.innerHTML='<div style="color:#fca5a5;font-size:12px">Connection error.</div>'};xhr.send(JSON.stringify({port:d.port}))}
function viewLog(){var xhr=new XMLHttpRequest();xhr.open('GET','/api/log?lines=500',true);xhr.onload=function(){var d={};try{d=JSON.parse(xhr.responseText)}catch(e){}var lines=d.lines||[];var body='<div style="display:flex;justify-content:space-between;align-items:center;gap:10px;margin-bottom:8px;flex-wrap:wrap"><span style="font-size:12px;color:var(--text-faint)">'+(d.total||0)+' lines, showing '+(lines.length||0)+'</span><button class="btn-danger" id="logClearBtn">'+svg('trash')+' Clear log</button></div><pre class="logbox">'+escapeHtml(lines.join('\n')||'Log is empty.')+'</pre>';var modal=openModal('Server log',body,'Close','btn-play',function(){return true},true);var cb=document.getElementById('logClearBtn');if(cb)cb.onclick=function(){clearLog(modal)}};xhr.onerror=function(){showToast('Could not read the log')};xhr.send()}
function clearLog(modal){var xhr=new XMLHttpRequest();xhr.open('DELETE','/api/log',true);xhr.onload=function(){if(xhr.status>=200&&xhr.status<300){showToast('Log cleared');if(modal)modal.remove()}else{showToast('Could not clear the log')}};xhr.onerror=function(){showToast('Could not clear the log')};xhr.send()}
function bindMediaSession(){if(!('mediaSession' in navigator))return;try{navigator.mediaSession.setActionHandler('play',function(){audio.play()});navigator.mediaSession.setActionHandler('pause',function(){audio.pause()});navigator.mediaSession.setActionHandler('previoustrack',prevTrack);navigator.mediaSession.setActionHandler('nexttrack',nextTrack);navigator.mediaSession.setActionHandler('seekto',function(d){if(d&&d.seekTime!=null&&isFinite(audio.duration))audio.currentTime=d.seekTime})}catch(e){}}
function updateMediaSession(t,coverUrl){if(!('mediaSession' in navigator)||!t)return;try{navigator.mediaSession.metadata=new MediaMetadata({title:t.title,artist:t.artist,album:t.album,artwork:[{src:location.origin+coverUrl,sizes:'512x512'}]})}catch(e){}}
function fmtTime(s){if(!isFinite(s))return'0:00';var m=Math.floor(s/60),sec=Math.floor(s%60);return m+':'+(sec<10?'0':'')+sec}
// The search box keeps a short list of recent queries and offers them back
// under the field. Typing must not re-run the search; it only updates the clear
// button and filters the suggestion list.
var searchHistoryKey='audiocoveSearchHistory',searchHistoryItems=[];
function readSearchHistory(){try{var a=JSON.parse(localStorage.getItem(searchHistoryKey)||'[]');return (a&&a.length)?a:[]}catch(e){return[]}}
function writeSearchHistory(a){try{localStorage.setItem(searchHistoryKey,JSON.stringify(a))}catch(e){}}
function addSearchHistory(q){q=(q||'').trim();if(!q)return;var a=readSearchHistory();for(var i=a.length-1;i>=0;i--)if(String(a[i]).toLowerCase()===q.toLowerCase())a.splice(i,1);a.unshift(q);if(a.length>8)a=a.slice(0,8);writeSearchHistory(a)}
function clearSearchHistory(){writeSearchHistory([]);renderSearchHistory();showToast('Search history cleared')}
function renderSearchHistory(){var i=document.getElementById('searchInput'),box=document.getElementById('searchHistory');if(!i||!box)return;var all=readSearchHistory(),cur=(i.value||'').trim().toLowerCase(),list=[];for(var k=0;k<all.length;k++)if(!cur||String(all[k]).toLowerCase().indexOf(cur)>=0)list.push(all[k]);searchHistoryItems=list;if(!list.length){box.style.display='none';box.innerHTML='';return}var h='<div class="sh-head"><span>Recent searches</span><button type="button" class="sh-clear" onmousedown="event.preventDefault()" onclick="clearSearchHistory()">Clear</button></div>';for(var j=0;j<list.length;j++)h+='<div class="sh-item" onmousedown="event.preventDefault()" onclick="searchHistoryPick('+j+')"><svg viewBox="0 0 24 24"><path d="M13 3a9 9 0 0 0-9 9H1l3.89 3.89.07.14L9 12H6a7 7 0 1 1 2.05 4.95l-1.42 1.42A9 9 0 1 0 13 3zm-1 5v5l4.28 2.54.72-1.21-3.5-2.08V8H12z"/></svg><span class="sh-q">'+escapeHtml(list[j])+'</span></div>';box.innerHTML=h;box.style.display='block'}
function onSearchFocus(){renderSearchHistory()}
function onSearchBlur(){setTimeout(hideSearchHistory,140)}
function hideSearchHistory(){var box=document.getElementById('searchHistory');if(box)box.style.display='none'}
function searchHistoryPick(k){var q=searchHistoryItems[k];if(q==null)return;var i=document.getElementById('searchInput');if(i)i.value=q;submitSearch()}
function onSearchInput(){syncSearchClear();renderSearchHistory()}
function syncSearchClear(){var b=document.getElementById('searchClear'),i=document.getElementById('searchInput');if(!b||!i)return;b.style.display=i.value?'inline-flex':'none'}
function clearSearch(){var i=document.getElementById('searchInput');i.value='';submitSearch();i.focus();hideSearchHistory()}
// Enter runs the search. An empty field while already on the results page just
// shows the prompt again; it must not bounce the user out to another view.
// Leaving the results page is done with the back button or the sidebar.
function submitSearch(){var i=document.getElementById('searchInput');appliedSearch=(i.value||'').toLowerCase().trim();syncSearchClear();hideSearchHistory();if(searchQuery()){addSearchHistory(i.value.trim());if(currentView!=='search'&&historyOK)window.history.pushState({view:'search',param:null},'','#search');renderSearch(document.getElementById('mainContent'))}else if(currentView==='search'){renderSearch(document.getElementById('mainContent'))}}
function renderSearch(c){c.scrollTop=0;currentView='search';currentParam=null;updateNav('search');var q=searchQuery();if(!q){c.innerHTML=emptyHtml('Type in the search bar to find tracks, artists and albums.');return}var songs=[],arts=[],smap={},albs=[],amap={},pls=[];for(var i=0;i<tracks.length;i++){var t=tracks[i];var mS=t.title.toLowerCase().indexOf(q)>=0,mA=t.artist.toLowerCase().indexOf(q)>=0,mAL=t.album.toLowerCase().indexOf(q)>=0;if(!mS&&!mA&&!mAL)continue;if(mS)songs.push(t);if(mA&&!smap[t.artist]){smap[t.artist]=1;arts.push(t.artist)}if(mAL&&!amap[albumKey(t.artist,t.album)]){amap[albumKey(t.artist,t.album)]=1;albs.push(albumKey(t.artist,t.album))}}for(var k=0;k<playlists.length;k++)if((playlists[k].name||'').toLowerCase().indexOf(q)>=0)pls.push(playlists[k]);var h='<div class="view-header"><h2>Results for &ldquo;'+escapeHtml(q)+'&rdquo;</h2></div>';if(!songs.length&&!arts.length&&!albs.length&&!pls.length){c.innerHTML=h+emptyHtml('Nothing matched your search.');return}var uid='sr'+Date.now();if(songs.length)h+=sec('Songs',songs.length,'<table class="track-table"><thead><tr><th></th><th>Title</th><th>Artist</th><th>Album</th><th></th></tr></thead><tbody id="'+uid+'s"></tbody></table>');if(arts.length){var ah='<div class="artist-grid">';for(var a=0;a<arts.length;a++){var ac=0;for(var x=0;x<tracks.length;x++)if(tracks[x].artist===arts[a])ac++;ah+='<div class="artist-card" data-artist="'+escapeAttr(arts[a])+'">'+artistAvatarHtml(arts[a])+'<div class="artist-name">'+escapeHtml(arts[a])+'</div><div class="artist-meta">'+ac+' songs</div></div>'}ah+='</div>';h+=sec('Artists',arts.length,ah)}if(albs.length)h+=sec('Albums',albs.length,albumGridHtml(albs));if(pls.length){var ph='<div class="pl-grid">';for(var p=0;p<pls.length;p++){ph+='<div class="pl-card" data-plid="'+pls[p].id+'"><div class="pl-art">'+svg('playlist')+'</div><div class="pl-info"><div class="pl-name">'+escapeHtml(pls[p].name||'Untitled')+'</div><div class="pl-meta">'+(pls[p].ids?pls[p].ids.length:0)+' songs</div></div></div>'}ph+='</div>';h+=sec('Playlists',pls.length,ph)}c.innerHTML=h;if(songs.length)renderTrackRows(songs,songs,'','',uid+'s');bindAlbumGrid(c);var cards=c.getElementsByClassName('artist-card');for(var v2=0;v2<cards.length;v2++){(function(card){card.onclick=function(){navigate('artistDetail',card.getAttribute('data-artist'))}})(cards[v2])}var pcs=c.getElementsByClassName('pl-card');for(var v3=0;v3<pcs.length;v3++){(function(card){card.onclick=function(){navigate('playlistDetail',card.getAttribute('data-plid'))}})(pcs[v3])}}
function escapeHtml(s){if(s===null||s===undefined)return'';return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;').replace(/'/g,'&#39;')}function escapeAttr(s){return escapeHtml(s).replace(/\u0000/g,'')}
// Every artist label in the app is a link to that artist. They are marked with
// data-go-artist and handled by one listener on the document, so labels built
// later, or swapped in by the player, need no extra binding. The attribute is
// deliberately not data-artist, which the album and artist cards already use
// for their own click target.
function goArtist(name){if(!name)return;navigate('artistDetail',name)}
function artistLinkHtml(name,cls,link){var n=name||'Unknown Artist';if(link===false)return '<span class="artist-link'+(cls?' '+cls:'')+'">'+escapeHtml(n)+'</span>';return '<span class="artist-link'+(cls?' '+cls:'')+'" data-go-artist="'+escapeAttr(n)+'" title="Go to '+escapeAttr(n)+'">'+escapeHtml(n)+'</span>'}
// Runs in the capture phase so it wins over the row or card underneath: these
// labels sit inside things that are themselves clickable, and pressing an
// artist name should open the artist, not start playing that song.
// Song lists play from the row: an artist name inside a track, mini or queue
// row must not hijack the tap and navigate away, so return early and let the
// row's own click handler run. Elsewhere (cards, headers, now playing) the
// artist stays a link.
document.addEventListener('click',function(e){var el=e.target&&e.target.closest?e.target.closest('[data-go-artist]'):null;if(!el)return;if(el.closest('.track-row,.track-mini,.q-row'))return;e.preventDefault();e.stopPropagation();var n=el.getAttribute('data-go-artist');if(!n)return;goArtist(n)},true)
function setArtistLabel(el,name){if(!el)return;if(name)el.setAttribute('data-go-artist',name);else el.removeAttribute('data-go-artist');setTextMarquee(el,name||'')}
// --- remote access + share password ---------------------------------------
// Uses only single/double quotes: this block lives inside a Go raw string,
// so a backtick would terminate it.

function acVal(id){var e=document.getElementById(id);return e?e.value.trim():''}

function acJSON(method,url,body,cb){
  var x=new XMLHttpRequest();
  x.open(method,url,true);
  if(body!==null&&body!==undefined)x.setRequestHeader('Content-Type','application/json');
  try{x.setRequestHeader('X-Audiocove-Device',partyDeviceId())}catch(e){}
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
    +'<div class="logo" style="width:56px;height:56px;margin:0 auto 16px"><img src="/favicon.ico" alt="Audiocove" draggable="false" style="width:100%;height:100%;object-fit:contain;border-radius:14px"></div>'
    +'<div style="font-size:24px;font-weight:600;color:var(--text,#fff);margin-bottom:6px">Audiocove</div>'
    +'<div style="font-size:13px;color:var(--text-faint,#888);margin-bottom:20px;line-height:1.5">This library is private.<br>Enter the password to listen.</div>'
    +'<input type="password" id="acLoginPw" autocomplete="current-password" placeholder="Password" style="width:100%;padding:12px 14px;font-size:16px;border-radius:10px;border:1px solid var(--border,#333);background:var(--panel,#16161c);color:var(--text,#fff);text-align:center;outline:none">'
    +'<div id="acLoginErr" style="min-height:18px;margin-top:8px;font-size:12px;color:#ff6b6b"></div>'
    +'<button type="submit" style="width:100%;margin-top:4px;padding:12px;font-size:15px;font-weight:600;border-radius:10px;border:0;background:var(--accent,#5b8cff);color:#fff;cursor:pointer">Unlock</button>'
    +'</form>';
  document.body.appendChild(back);
  var form=back.querySelector('form');
  var pw=back.querySelector('#acLoginPw');
  var err=back.querySelector('#acLoginErr');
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
    if(code>=200&&code<300&&s.required&&!s.authed){acShowLogin();return}
    acctBoot();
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
  }else if(st.wanted&&!st.nameTaken){
    // The host asked to be online but frpc is gone, so the supervisor is
    // retrying. Saying so is the difference between "waiting" and "broken".
    h+='<div style="font-size:13px;color:#fbbf24">Relay connection lost. Reconnecting...</div>';
    h+='<div style="font-size:11px;color:var(--text-faint);margin-top:6px">'+(st.restarts?('Attempt '+(st.restarts+1)):'Retrying shortly')+'</div>';
    if(st.error)h+='<div style="font-size:11px;color:var(--text-faint);margin-top:6px;word-break:break-word">'+escapeHtml(st.error)+'</div>';
    h+='<button class="btn-ghost" id="acToggle" style="margin-top:12px">Stop sharing</button>';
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
  h+='<input type="password" id="acPw" name="acSharePassword" class="modal-input" value="" placeholder="'+(d.passwordSet?'set - type to replace':'choose a password')+'" autocomplete="new-password" spellcheck="false">';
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
  });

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
 if(e.target&&e.target.closest&&e.target.closest('#pairDeviceBtn'))showPairCode();
});
acCheckAuth();
window.onload=function(){init();appBooted=true};
// Registering the shell worker is what lets Chrome offer "Install app".
// Failures are ignored on purpose: the app is fully usable without it.
if('serviceWorker' in navigator){
  navigator.serviceWorker.register('/sw.js').catch(function(){});
}
</script></body></html>`

