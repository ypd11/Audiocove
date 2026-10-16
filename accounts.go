package main

// User accounts let a person carry their favourites and play history across
// devices. Everything lives on the machine that runs the server: credentials in
// audiocove-accounts.json, one small data file per account under users/. Being
// a LAN app, passwords travel in the clear over the local network, so they are
// stored salted and hashed and never logged; that is the accepted tradeoff.
//
// This is deliberately separate from the share-password gate in main.go. That
// session (ac_session) says "you may listen"; an account session (ac_user) says
// "these favourites are yours". Keeping them apart means signing up for an
// account can never be used to slip past the share password.

import (
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/base64"
	"encoding/json"
	"errors"
	"net/http"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode"
	"unicode/utf8"
)

// ---- password hashing (PBKDF2-HMAC-SHA256, no external dependency) ----------

const (
	pbkdf2Iterations = 120000
	accountKeyBytes  = 32
)

// pbkdf2SHA256 derives a key the standard way: HMAC-SHA256 as the PRF, one
// block per output chunk, each block XOR-folding the iteration chain. It is
// hand-rolled only to avoid pulling in golang.org/x/crypto for one call.
func pbkdf2SHA256(password, salt []byte, iterations, keyLen int) []byte {
	mac := hmac.New(sha256.New, password)
	hLen := mac.Size()
	blocks := (keyLen + hLen - 1) / hLen
	out := make([]byte, 0, blocks*hLen)
	var idx [4]byte
	for block := 1; block <= blocks; block++ {
		mac.Reset()
		_, _ = mac.Write(salt)
		idx[0] = byte(block >> 24)
		idx[1] = byte(block >> 16)
		idx[2] = byte(block >> 8)
		idx[3] = byte(block)
		_, _ = mac.Write(idx[:])
		u := mac.Sum(nil)
		t := make([]byte, hLen)
		copy(t, u)
		for n := 1; n < iterations; n++ {
			mac.Reset()
			_, _ = mac.Write(u)
			u = mac.Sum(u[:0])
			for i := 0; i < hLen; i++ {
				t[i] ^= u[i]
			}
		}
		out = append(out, t...)
	}
	return out[:keyLen]
}

func hashAccountPassword(pw string) (salt, hash string) {
	raw := make([]byte, 16)
	if _, err := rand.Read(raw); err != nil {
		raw = []byte(time.Now().String())
	}
	dk := pbkdf2SHA256([]byte(pw), raw, pbkdf2Iterations, accountKeyBytes)
	return base64.StdEncoding.EncodeToString(raw), base64.StdEncoding.EncodeToString(dk)
}

func verifyAccountPassword(pw string, a *account) bool {
	salt, err := base64.StdEncoding.DecodeString(a.Salt)
	if err != nil {
		return false
	}
	want, err := base64.StdEncoding.DecodeString(a.Hash)
	if err != nil || len(want) == 0 {
		return false
	}
	got := pbkdf2SHA256([]byte(pw), salt, pbkdf2Iterations, len(want))
	return subtle.ConstantTimeCompare(got, want) == 1
}

// ---- accounts ---------------------------------------------------------------

var errAccountExists = errors.New("account already exists")

type account struct {
	ID      string           `json:"id"`
	Name    string           `json:"name"` // display name as typed, unique case-insensitively
	Salt    string           `json:"salt"` // base64
	Hash    string           `json:"hash"` // base64 PBKDF2
	Created int64            `json:"created"`
	Tokens  map[string]int64 `json:"tokens"`  // sha256(token) -> expiry (unix seconds)
	Devices map[string]bool  `json:"devices"` // device ids this account has signed in from
}

// accountDeviceCap bounds how many device ids we remember per account so the
// file cannot grow without limit when someone clears storage over and over.
const accountDeviceCap = 24

// requestDevice reads the device id the app attaches to every request. It is the
// same id used to hand out guest names, so banning a device also keeps a banned
// person from slipping back in as a guest.
func requestDevice(r *http.Request) string {
	d := strings.TrimSpace(r.Header.Get("X-Audiocove-Device"))
	if len(d) > 64 {
		d = d[:64]
	}
	return d
}

func (s *accountsStore) noteDeviceLocked(a *account, dev string) {
	if a == nil || dev == "" {
		return
	}
	if a.Devices == nil {
		a.Devices = map[string]bool{}
	}
	if a.Devices[dev] {
		return
	}
	if len(a.Devices) < accountDeviceCap {
		a.Devices[dev] = true
		s.saveLocked()
	}
}

type accountsStore struct {
	mu     sync.Mutex
	byName map[string]*account // lower(name) -> account
	byID   map[string]*account
	path   string
	loaded bool
}

var accounts = &accountsStore{byName: map[string]*account{}, byID: map[string]*account{}}

func (s *accountsStore) ensureLocked() {
	if s.loaded {
		return
	}
	s.loaded = true
	if s.path == "" {
		s.path = filepath.Join(configDir(), "audiocove-accounts.json")
	}
	data, err := os.ReadFile(s.path)
	if err != nil {
		return
	}
	var saved struct {
		Accounts []*account `json:"accounts"`
	}
	if json.Unmarshal(data, &saved) != nil {
		return
	}
	for _, a := range saved.Accounts {
		if a == nil || a.ID == "" || strings.TrimSpace(a.Name) == "" {
			continue
		}
		if a.Tokens == nil {
			a.Tokens = map[string]int64{}
		}
		if a.Devices == nil {
			a.Devices = map[string]bool{}
		}
		s.byName[strings.ToLower(a.Name)] = a
		s.byID[a.ID] = a
		// Re-arm the persisted sessions so a server restart does not sign
		// everyone out.
		now := time.Now().Unix()
		userSessMu.Lock()
		for tok, exp := range a.Tokens {
			if exp < now {
				delete(a.Tokens, tok)
				continue
			}
			userSessions[tok] = userSession{ID: a.ID, Exp: time.Unix(exp, 0)}
		}
		userSessMu.Unlock()
	}
}

func (s *accountsStore) saveLocked() {
	if s.path == "" {
		return
	}
	list := make([]*account, 0, len(s.byName))
	for _, a := range s.byName {
		list = append(list, a)
	}
	sort.Slice(list, func(i, j int) bool {
		if list[i].Created != list[j].Created {
			return list[i].Created < list[j].Created
		}
		return list[i].ID < list[j].ID
	})
	data, err := json.MarshalIndent(struct {
		Accounts []*account `json:"accounts"`
	}{list}, "", "  ")
	if err != nil {
		return
	}
	tmp := s.path + ".tmp"
	if err := os.WriteFile(tmp, data, 0600); err != nil {
		return
	}
	if err := os.Rename(tmp, s.path); err != nil {
		_ = os.Remove(tmp)
	}
}

func createAccount(name, password string) (*account, error) {
	key := strings.ToLower(name)
	salt, hash := hashAccountPassword(password)
	a := &account{
		ID:      newServerID(),
		Name:    name,
		Salt:    salt,
		Hash:    hash,
		Created: time.Now().Unix(),
		Tokens:  map[string]int64{},
		Devices: map[string]bool{},
	}
	accounts.mu.Lock()
	defer accounts.mu.Unlock()
	accounts.ensureLocked()
	if accounts.byName[key] != nil {
		return nil, errAccountExists
	}
	accounts.byName[key] = a
	accounts.byID[a.ID] = a
	accounts.saveLocked()
	return a, nil
}

// cleanAccountName trims and bounds a display name. It rejects control
// characters and names that are too short or too long, so a name is always
// something safe to show on a card.
func cleanAccountName(s string) (string, bool) {
	s = strings.TrimSpace(s)
	if n := utf8.RuneCountInString(s); n < 2 || n > 24 {
		return "", false
	}
	for _, r := range s {
		if unicode.IsControl(r) {
			return "", false
		}
	}
	return s, true
}

// ---- sessions ---------------------------------------------------------------

const userCookie = "ac_user"
const userSessionTTL = 180 * 24 * time.Hour

type userSession struct {
	ID  string
	Exp time.Time
}

var (
	userSessMu   sync.Mutex
	userSessions = map[string]userSession{} // sha256(token) -> session
)

// ---- admin re-authentication -------------------------------------------------

// Managing accounts is powerful, so it needs more than the ordinary session: the
// person has to prove they know the password of the account they are signed in
// with, and the whole feature is limited to a browser on the server computer.
// The proof is an admin cookie, kept only in memory and short-lived, so leaving
// the manager closed for a while forces the password again.
const adminCookie = "ac_admin"
const adminSessionTTL = 20 * time.Minute

type adminSession struct {
	ID  string // account id
	Exp time.Time
}

var (
	adminSessMu   sync.Mutex
	adminSessions = map[string]adminSession{} // sha256(token) -> session
)

func newAdminSession(accountID string) (string, error) {
	raw := make([]byte, 32)
	if _, err := rand.Read(raw); err != nil {
		return "", err
	}
	tok := base64.RawURLEncoding.EncodeToString(raw)
	exp := time.Now().Add(adminSessionTTL)
	adminSessMu.Lock()
	adminSessions[hashToken(tok)] = adminSession{ID: accountID, Exp: exp}
	adminSessMu.Unlock()
	return tok, nil
}

func currentAdmin(r *http.Request) (*account, bool) {
	// Hard gate first: a browser that is not on the server machine can never be
	// an admin, whatever cookie it carries.
	if !isLocal(r) {
		return nil, false
	}
	c, err := r.Cookie(adminCookie)
	if err != nil || c.Value == "" {
		return nil, false
	}
	h := hashToken(c.Value)
	adminSessMu.Lock()
	sess, ok := adminSessions[h]
	if ok && time.Now().After(sess.Exp) {
		delete(adminSessions, h)
		ok = false
	}
	if ok {
		sess.Exp = time.Now().Add(adminSessionTTL)
		adminSessions[h] = sess
	}
	adminSessMu.Unlock()
	if !ok {
		return nil, false
	}
	accounts.mu.Lock()
	defer accounts.mu.Unlock()
	accounts.ensureLocked()
	a := accounts.byID[sess.ID]
	if a == nil {
		return nil, false
	}
	return a, true
}

func setAdminCookie(w http.ResponseWriter, r *http.Request, tok string) {
	http.SetCookie(w, &http.Cookie{
		Name:     adminCookie,
		Value:    tok,
		Path:     "/",
		HttpOnly: true,
		Secure:   isSecureRequest(r),
		SameSite: http.SameSiteLaxMode,
		MaxAge:   int(adminSessionTTL.Seconds()),
	})
}

func clearAdminCookie(w http.ResponseWriter, r *http.Request) {
	http.SetCookie(w, &http.Cookie{
		Name:     adminCookie,
		Value:    "",
		Path:     "/",
		HttpOnly: true,
		Secure:   isSecureRequest(r),
		SameSite: http.SameSiteLaxMode,
		MaxAge:   -1,
	})
}

func newUserSession(a *account) (string, error) {
	raw := make([]byte, 32)
	if _, err := rand.Read(raw); err != nil {
		return "", err
	}
	tok := base64.RawURLEncoding.EncodeToString(raw)
	h := hashToken(tok)
	exp := time.Now().Add(userSessionTTL)

	userSessMu.Lock()
	userSessions[h] = userSession{ID: a.ID, Exp: exp}
	userSessMu.Unlock()

	accounts.mu.Lock()
	if a.Tokens == nil {
		a.Tokens = map[string]int64{}
	}
	now := time.Now().Unix()
	for t, e := range a.Tokens {
		if e < now {
			delete(a.Tokens, t)
		}
	}
	a.Tokens[h] = exp.Unix()
	accounts.saveLocked()
	accounts.mu.Unlock()
	return tok, nil
}

func dropUserSession(tok string) {
	if tok == "" {
		return
	}
	h := hashToken(tok)
	userSessMu.Lock()
	sess, ok := userSessions[h]
	delete(userSessions, h)
	userSessMu.Unlock()
	if !ok {
		return
	}
	accounts.mu.Lock()
	if a := accounts.byID[sess.ID]; a != nil {
		delete(a.Tokens, h)
		accounts.saveLocked()
	}
	accounts.mu.Unlock()
}

// currentAccount resolves the signed-in account for a request, if any, and
// slides its session expiry. Callers that only need to know "is anyone signed
// in" can ignore the token.
func currentAccount(r *http.Request) (*account, string, bool) {
	c, err := r.Cookie(userCookie)
	if err != nil || c.Value == "" {
		return nil, "", false
	}
	h := hashToken(c.Value)
	userSessMu.Lock()
	sess, ok := userSessions[h]
	if ok && time.Now().After(sess.Exp) {
		delete(userSessions, h)
		ok = false
	}
	if ok {
		sess.Exp = time.Now().Add(userSessionTTL)
		userSessions[h] = sess
	}
	userSessMu.Unlock()
	if !ok {
		return nil, "", false
	}
	accounts.mu.Lock()
	defer accounts.mu.Unlock()
	accounts.ensureLocked()
	a := accounts.byID[sess.ID]
	if a == nil {
		return nil, "", false
	}
	dev := requestDevice(r)
	accounts.noteDeviceLocked(a, dev)
	
	return a, c.Value, true
}

func setUserCookie(w http.ResponseWriter, r *http.Request, tok string) {
	http.SetCookie(w, &http.Cookie{
		Name:     userCookie,
		Value:    tok,
		Path:     "/",
		HttpOnly: true,
		Secure:   isSecureRequest(r),
		SameSite: http.SameSiteLaxMode,
		MaxAge:   int(userSessionTTL.Seconds()),
	})
}

func clearUserCookie(w http.ResponseWriter, r *http.Request) {
	http.SetCookie(w, &http.Cookie{
		Name:     userCookie,
		Value:    "",
		Path:     "/",
		HttpOnly: true,
		Secure:   isSecureRequest(r),
		SameSite: http.SameSiteLaxMode,
		MaxAge:   -1,
	})
}

// ---- per-account data -------------------------------------------------------

// favRec is one track's favourite state plus the moment it last changed, so two
// devices can agree on the newer answer instead of resurrecting an old one.
type favRec struct {
	On bool  `json:"on"`
	T  int64 `json:"t"`
}

type userData struct {
	Favorites map[string]favRec `json:"favorites"`
	Plays     map[string]int    `json:"plays"`
	Recent    []string          `json:"recent"`
	Rev       int64             `json:"rev"`
}

type userDataStore struct {
	mu  sync.Mutex
	dir string
}

var users = &userDataStore{}

const userRecentCap = 60

func (s *userDataStore) dirLocked() string {
	if s.dir == "" {
		s.dir = filepath.Join(configDir(), "users")
	}
	return s.dir
}

func (s *userDataStore) pathLocked(id string) string {
	return filepath.Join(s.dirLocked(), id+".json")
}

func (s *userDataStore) loadLocked(id string) *userData {
	d := &userData{Favorites: map[string]favRec{}, Plays: map[string]int{}, Recent: []string{}}
	if data, err := os.ReadFile(s.pathLocked(id)); err == nil {
		_ = json.Unmarshal(data, d)
	}
	if d.Favorites == nil {
		d.Favorites = map[string]favRec{}
	}
	if d.Plays == nil {
		d.Plays = map[string]int{}
	}
	if d.Recent == nil {
		d.Recent = []string{}
	}
	return d
}

func (s *userDataStore) saveLocked(id string, d *userData) {
	dir := s.dirLocked()
	if err := os.MkdirAll(dir, 0700); err != nil {
		return
	}
	data, err := json.MarshalIndent(d, "", "  ")
	if err != nil {
		return
	}
	tmp := s.pathLocked(id) + ".tmp"
	if err := os.WriteFile(tmp, data, 0600); err != nil {
		return
	}
	if err := os.Rename(tmp, s.pathLocked(id)); err != nil {
		_ = os.Remove(tmp)
	}
}

func (s *userDataStore) deleteLocked(id string) {
	_ = os.Remove(s.pathLocked(id))
}

func favoritesOn(d *userData) map[string]bool {
	out := map[string]bool{}
	for id, r := range d.Favorites {
		if r.On {
			out[id] = true
		}
	}
	return out
}

// totalPlays is the sum of every recorded play, for the account manager's
// usage summary.
func totalPlays(d *userData) int {
	n := 0
	for _, c := range d.Plays {
		n += c
	}
	return n
}

// ---- handlers ---------------------------------------------------------------

func readAccountBody(w http.ResponseWriter, r *http.Request, v any) bool {
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<20)).Decode(v); err != nil {
		plWriteErr(w, http.StatusBadRequest, "Bad request")
		return false
	}
	return true
}

func serveAccountSignup(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		Username string `json:"username"`
		Password string `json:"password"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	name, ok := cleanAccountName(req.Username)
	if !ok {
		plWriteErr(w, http.StatusBadRequest, "Pick a name between 2 and 24 characters.")
		return
	}
	if len(req.Password) < 4 {
		plWriteErr(w, http.StatusBadRequest, "Passwords need at least 4 characters.")
		return
	}
	dev := requestDevice(r)
	a, err := createAccount(name, req.Password)
	if errors.Is(err, errAccountExists) {
		plWriteErr(w, http.StatusConflict, "That name is taken.")
		return
	}
	if err != nil {
		plWriteErr(w, http.StatusInternalServerError, "Could not create the account.")
		return
	}
	accounts.mu.Lock()
	accounts.ensureLocked()
	accounts.noteDeviceLocked(a, dev)
	accounts.mu.Unlock()
	tok, err := newUserSession(a)
	if err != nil {
		plWriteErr(w, http.StatusInternalServerError, "Could not start a session.")
		return
	}
	setUserCookie(w, r, tok)
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "name": a.Name})
}

func serveAccountLogin(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	ip := requestIP(r)
	if authLockedOut(ip) {
		plWriteErr(w, http.StatusTooManyRequests, "Too many attempts. Try again shortly.")
		return
	}
	var req struct {
		Username string `json:"username"`
		Password string `json:"password"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	accounts.mu.Lock()
	accounts.ensureLocked()
	a := accounts.byName[strings.ToLower(strings.TrimSpace(req.Username))]
	accounts.mu.Unlock()
	dev := requestDevice(r)
	
	if a == nil || !verifyAccountPassword(req.Password, a) {
		authRecordFailure(ip)
		plWriteErr(w, http.StatusUnauthorized, "Wrong username or password.")
		return
	}
	authClearFailures(ip)
	accounts.mu.Lock()
	accounts.ensureLocked()
	accounts.noteDeviceLocked(a, dev)
	accounts.mu.Unlock()
	tok, err := newUserSession(a)
	if err != nil {
		plWriteErr(w, http.StatusInternalServerError, "Could not start a session.")
		return
	}
	setUserCookie(w, r, tok)
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "name": a.Name})
}

func serveAccountLogout(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	if c, err := r.Cookie(userCookie); err == nil {
		dropUserSession(c.Value)
	}
	clearUserCookie(w, r)
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func serveAccountMe(w http.ResponseWriter, r *http.Request) {
	a, _, ok := currentAccount(r)
	if !ok {
		plWriteJSON(w, http.StatusOK, map[string]any{"authed": false})
		return
	}
	plWriteJSON(w, http.StatusOK, map[string]any{"authed": true, "name": a.Name})
}

// serveAccountName renames the signed-in account. The username is the single
// display name: it is what the sidebar chip and the listening feed show, so
// renaming here changes everywhere the person appears.
func serveAccountName(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	a, _, ok := currentAccount(r)
	if !ok {
		plWriteErr(w, http.StatusUnauthorized, "Not signed in.")
		return
	}
	var req struct {
		Name string `json:"name"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	name, ok := cleanAccountName(req.Name)
	if !ok {
		plWriteErr(w, http.StatusBadRequest, "Pick a name between 2 and 24 characters.")
		return
	}
	accounts.mu.Lock()
	accounts.ensureLocked()
	key := strings.ToLower(name)
	if other := accounts.byName[key]; other != nil && other.ID != a.ID {
		accounts.mu.Unlock()
		plWriteErr(w, http.StatusConflict, "That name is taken.")
		return
	}
	delete(accounts.byName, strings.ToLower(a.Name))
	a.Name = name
	accounts.byName[key] = a
	accounts.saveLocked()
	accounts.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "name": a.Name})
}

func serveAccountData(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	a, _, ok := currentAccount(r)
	if !ok {
		plWriteErr(w, http.StatusUnauthorized, "Not signed in.")
		return
	}
	users.mu.Lock()
	d := users.loadLocked(a.ID)
	resp := map[string]any{
		"favorites": favoritesOn(d),
		"plays":     d.Plays,
		"recent":    d.Recent,
		"rev":       d.Rev,
	}
	users.mu.Unlock()
	plWriteJSON(w, http.StatusOK, resp)
}

// serveAccountFavorites merges the caller's favourite changes into the stored
// set. Each entry carries the moment it changed, so a newer "on" beats an older
// "off" and vice versa; the merged on-set comes back for the client to adopt.
func serveAccountFavorites(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPut {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	a, _, ok := currentAccount(r)
	if !ok {
		plWriteErr(w, http.StatusUnauthorized, "Not signed in.")
		return
	}
	var req struct {
		Fav map[string]favRec `json:"fav"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	users.mu.Lock()
	d := users.loadLocked(a.ID)
	for id, rec := range req.Fav {
		if id == "" {
			continue
		}
		if cur, exists := d.Favorites[id]; !exists || rec.T >= cur.T {
			d.Favorites[id] = rec
		}
	}
	d.Rev++
	users.saveLocked(a.ID, d)
	on := favoritesOn(d)
	rev := d.Rev
	users.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"favorites": on, "rev": rev})
}

// serveAccountPlay records one play of a track against the account. Plays are
// events, not a snapshot, so increments never collide and never double-count.
func serveAccountPlay(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	a, _, ok := currentAccount(r)
	if !ok {
		plWriteErr(w, http.StatusUnauthorized, "Not signed in.")
		return
	}
	var req struct {
		ID string `json:"id"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	id := strings.TrimSpace(req.ID)
	if id == "" {
		plWriteErr(w, http.StatusBadRequest, "Missing track id.")
		return
	}
	users.mu.Lock()
	d := users.loadLocked(a.ID)
	d.Plays[id]++
	rec := make([]string, 0, len(d.Recent)+1)
	rec = append(rec, id)
	for _, x := range d.Recent {
		if x != id {
			rec = append(rec, x)
		}
	}
	if len(rec) > userRecentCap {
		rec = rec[:userRecentCap]
	}
	d.Recent = rec
	d.Rev++
	users.saveLocked(a.ID, d)
	count := d.Plays[id]
	users.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "count": count})
}

// serveAccountAvailable answers whether a username can be taken. The signup
// form calls it live so a person learns the name is gone before they type a
// password; createAccount still enforces it at submit time.
func serveAccountAvailable(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	name := strings.TrimSpace(r.URL.Query().Get("name"))
	clean, ok := cleanAccountName(name)
	if !ok {
		plWriteJSON(w, http.StatusOK, map[string]any{"available": false, "reason": "invalid"})
		return
	}
	accounts.mu.Lock()
	accounts.ensureLocked()
	taken := accounts.byName[strings.ToLower(clean)] != nil
	accounts.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"available": !taken, "name": clean})
}

// ---- host account management ------------------------------------------------

// dropAllSessionsForAccount signs an account out everywhere. Used when a host
// changes an account's password or deletes it, so the change takes hold
// immediately instead of waiting for each cookie to expire.
func dropAllSessionsForAccount(id string) {
	userSessMu.Lock()
	for h, sess := range userSessions {
		if sess.ID == id {
			delete(userSessions, h)
		}
	}
	userSessMu.Unlock()
	adminSessMu.Lock()
	for h, sess := range adminSessions {
		if sess.ID == id {
			delete(adminSessions, h)
		}
	}
	adminSessMu.Unlock()
	accounts.mu.Lock()
	if a := accounts.byID[id]; a != nil {
		a.Tokens = map[string]int64{}
		accounts.saveLocked()
	}
	accounts.mu.Unlock()
}

// requireLocalAdmin is the gate every account-management endpoint passes
// through. It insists the request comes from the server computer itself and
// carries a live admin proof, so a guest, a paired device on the network, or a
// signed-in account that never re-entered its password is turned away.
func requireLocalAdmin(w http.ResponseWriter, r *http.Request) bool {
	if !isLocal(r) {
		plWriteErr(w, http.StatusForbidden, "Account management is only available on the server computer.")
		return false
	}
	if _, ok := currentAdmin(r); !ok {
		plWriteErr(w, http.StatusUnauthorized, "Confirm your password to manage accounts.")
		return false
	}
	return true
}

// serveAdminWhoami lets the management page decide what to show without leaking
// anything: whether anyone is signed in, what the account is called, and whether
// this browser has already proved the password. It is local-only, like the page.
func serveAdminWhoami(w http.ResponseWriter, r *http.Request) {
	if !isLocal(r) {
		plWriteErr(w, http.StatusForbidden, "Account management is only available on the server computer.")
		return
	}
	if r.Method != http.MethodGet {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	a, _, signedIn := currentAccount(r)
	_, admin := currentAdmin(r)
	name := ""
	if signedIn {
		name = a.Name
	}
	plWriteJSON(w, http.StatusOK, map[string]any{"signedIn": signedIn, "name": name, "admin": admin})
}

// serveAdminReauth trades the signed-in account's password for a short-lived
// admin cookie. Only the local server computer may call it, and only for an
// account that is already signed in here.
func serveAdminReauth(w http.ResponseWriter, r *http.Request) {
	if !isLocal(r) {
		plWriteErr(w, http.StatusForbidden, "Account management is only available on the server computer.")
		return
	}
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	ip := requestIP(r)
	if authLockedOut(ip) {
		plWriteErr(w, http.StatusTooManyRequests, "Too many attempts. Try again shortly.")
		return
	}
	a, _, ok := currentAccount(r)
	if !ok {
		plWriteErr(w, http.StatusUnauthorized, "Create or sign in to an account first.")
		return
	}
	var req struct {
		Password string `json:"password"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	if !verifyAccountPassword(req.Password, a) {
		authRecordFailure(ip)
		plWriteErr(w, http.StatusUnauthorized, "Wrong password.")
		return
	}
	authClearFailures(ip)
	tok, err := newAdminSession(a.ID)
	if err != nil {
		plWriteErr(w, http.StatusInternalServerError, "Could not start the manager.")
		return
	}
	setAdminCookie(w, r, tok)
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true, "name": a.Name})
}

// adminHTML is the whole account-management page. It is served only to a browser
// on the server computer and talks to the local-only /api/admin endpoints, so it
// carries no data of its own.
const adminHTML = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Manage accounts - Audiocove</title>
<link rel="icon" href="/favicon.ico">
<style>
:root{--bg:#0c0d10;--bg2:#15161b;--panel:#1a1c22;--border:rgba(255,255,255,.08);--text:#ececf2;--dim:#a2a3b0;--faint:#696a78;--accent:#10b981;--accent2:#34d399;--danger:#f43f5e;--on-accent:#052e21}
@media (prefers-color-scheme:light){:root{--bg:#f3f4f6;--bg2:#fff;--panel:#fff;--border:rgba(20,25,40,.14);--text:#181a20;--dim:#4b4e58;--faint:#7f8391;--accent:#059669;--accent2:#10b981;--on-accent:#fff}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--text);font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;-webkit-font-smoothing:antialiased}
.wrap{max-width:760px;margin:0 auto;padding:28px 20px 60px}
.top{display:flex;align-items:center;gap:12px;margin-bottom:6px}
.logo{width:40px;height:40px;border-radius:11px;overflow:hidden;display:flex;align-items:center;justify-content:center;flex-shrink:0}
.logo img{width:100%;height:100%;object-fit:contain;display:block}
h1{font-size:20px;font-weight:700;margin:0}
.sub{color:var(--faint);font-size:13px;margin-top:2px}
.card{background:var(--panel);border:1px solid var(--border);border-radius:14px;padding:20px;margin-top:20px}
input{width:100%;padding:11px 13px;font-size:15px;border-radius:10px;border:1px solid var(--border);background:var(--bg);color:var(--text);outline:none;margin-top:12px}
button{font:inherit;cursor:pointer;border-radius:10px;border:0;padding:11px 14px;font-weight:600}
.primary{background:var(--accent);color:var(--on-accent);width:100%;margin-top:12px}
.ghost{background:transparent;border:1px solid var(--border);color:var(--text)}
.danger{background:transparent;border:1px solid var(--danger);color:var(--danger)}
.small{font-size:13px;padding:8px 12px;font-weight:500}
.muted{color:var(--faint);font-size:12.5px;line-height:1.5}
.err{color:var(--danger);font-size:12.5px;min-height:16px;margin-top:8px}
.row{border-top:1px solid var(--border);padding:14px 0}
.row:first-child{border-top:0}
.rowhead{display:flex;align-items:center;justify-content:space-between;gap:10px}
.uname{font-weight:600;font-size:15px}
.meta{color:var(--faint);font-size:12.5px;margin-top:3px}
.stats{display:flex;gap:18px;margin-top:8px}
.stat b{display:block;font-size:16px;color:var(--text)}
.stat span{font-size:11.5px;color:var(--faint)}
.acts{display:flex;gap:8px;margin-top:12px;flex-wrap:wrap}
a.link{color:var(--accent);text-decoration:none}
</style>
</head>
<body>
<div class="wrap">
  <div class="top">
    <div class="logo"><img src="/favicon.ico" alt="Audiocove" draggable="false"></div>
    <div><h1>Manage accounts</h1><div class="sub" id="who">Loading...</div></div>
  </div>
  <div id="view"></div>
</div>
<script>
function esc(s){return String(s==null?'':s).replace(/[&<>"']/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]})}
function api(method,url,body,cb){var x=new XMLHttpRequest();x.open(method,url,true);if(body!==null&&body!==undefined)x.setRequestHeader('Content-Type','application/json');x.onload=function(){var d={};try{d=JSON.parse(x.responseText)||{}}catch(e){d={}}cb(x.status,d)};x.onerror=function(){cb(0,{})};if(body!==null&&body!==undefined)x.send(JSON.stringify(body));else x.send()}
function when(sec){if(!sec)return 'unknown';var d=new Date(sec*1000);return d.toLocaleDateString()}
var view=document.getElementById('view');
function load(){api('GET','/api/admin/whoami',null,function(code,d){if(code!==200){document.getElementById('who').textContent='Not available here';view.innerHTML='<div class="card"><div class="muted">'+esc((d&&d.error)||'Account management is only available on the server computer.')+'</div></div>';return}if(!d.signedIn){needAccount();return}document.getElementById('who').textContent='Signed in as '+d.name;if(!d.admin){askPassword(d.name);return}list()})}
function needAccount(){view.innerHTML='<div class="card"><h1 style="font-size:17px">You need an account</h1><div class="muted" style="margin-top:8px">Managing accounts is limited to a signed-in account for safety. Create an account or sign in to Audiocove, then come back here.</div><button class="primary" onclick="location.href='/'">Open Audiocove</button></div>'}
function askPassword(name){view.innerHTML='<div class="card"><h1 style="font-size:17px">Confirm it&rsquo;s you</h1><div class="muted" style="margin-top:8px">Enter the password for <b>'+esc(name)+'</b> to open the account manager. It stays unlocked for about 20 minutes on this computer.</div><input id="pw" type="password" autocomplete="current-password" placeholder="Your password"><div class="err" id="perr"></div><button class="primary" id="go">Open manager</button></div>';var i=document.getElementById('pw');i.focus();var go=document.getElementById('go');var submit=function(){var v=i.value||'';if(!v){document.getElementById('perr').textContent='Enter your password.';return}api('POST','/api/admin/reauth',{password:v},function(code,d){if(code>=200&&code<300){list()}else{document.getElementById('perr').textContent=(d&&d.error)||'Wrong password.'}})};go.onclick=submit;i.addEventListener('keydown',function(e){if(e.key==='Enter')submit()})}
function list(){view.innerHTML='<div class="card"><div class="muted">Loading...</div></div>';api('GET','/api/admin/accounts',null,function(code,d){if(code!==200){view.innerHTML='<div class="card"><div class="muted">'+esc((d&&d.error)||'Could not load accounts.')+'</div></div>';return}render(d)})}
function render(d){var accs=d.accounts||[];var h='<div class="card">';if(!accs.length){h+='<div class="muted">No accounts have been created yet.</div>'}for(var i=0;i<accs.length;i++){var a=accs[i];h+='<div class="row"><div class="rowhead"><div><span class="uname">'+esc(a.name)+'</span></div></div><div class="meta">Created '+when(a.created)+' &middot; '+a.devices+' device'+(a.devices===1?'':'s')+'</div><div class="stats"><div class="stat"><b>'+a.favorites+'</b><span>favourites</span></div><div class="stat"><b>'+a.plays+'</b><span>plays</span></div><div class="stat"><b>'+a.recent+'</b><span>recent</span></div></div><div class="acts"><button class="ghost small" data-act="pw" data-id="'+esc(a.id)+'" data-name="'+esc(a.name)+'">Change password</button><button class="danger small" data-act="del" data-id="'+esc(a.id)+'" data-name="'+esc(a.name)+'">Delete</button></div></div>'}h+='</div>';view.innerHTML=h;var b=view.getElementsByTagName('button');for(var j=0;j<b.length;j++){(function(bt){var act=bt.getAttribute('data-act');if(!act)return;bt.onclick=function(){act2(act,bt.getAttribute('data-id'),bt.getAttribute('data-name'))}})(b[j])}}
function post(url,body,msg){api('POST',url,body,function(code,d){if(code>=200&&code<300){if(msg)alert(msg);list()}else alert((d&&d.error)||'Could not do that')})}
function act2(act,id,name){if(act==='del'){if(confirm('Delete '+name+'? Their favourites and play history are removed.'))post('/api/admin/account/delete',{id:id},'Account deleted')}else if(act==='pw'){var np=prompt('New password for '+name+' (at least 4 characters):');if(np===null)return;if((np||'').length<4){alert('At least 4 characters.');return}post('/api/admin/account/password',{id:id,password:np},'Password changed')}}
load();
</script>
</body>
</html>`

func serveAdminPage(w http.ResponseWriter, r *http.Request) {
	if !isLocal(r) {
		http.NotFound(w, r)
		return
	}
	if r.Method != http.MethodGet {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	w.Header().Set("Cache-Control", "no-store")
	_, _ = w.Write([]byte(adminHTML))
}

func serveAdminAccounts(w http.ResponseWriter, r *http.Request) {
	if !requireLocalAdmin(w, r) {
		return
	}
	if r.Method != http.MethodGet {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	type acctRow struct {
		id, name string
		created  int64
		devices  int
	}
	accounts.mu.Lock()
	accounts.ensureLocked()
	rows := make([]acctRow, 0, len(accounts.byName))
	for _, a := range accounts.byName {
		rows = append(rows, acctRow{a.ID, a.Name, a.Created, len(a.Devices)})
	}
	accounts.mu.Unlock()
	sort.Slice(rows, func(i, j int) bool { return rows[i].name < rows[j].name })
	list := make([]map[string]any, 0, len(rows))
	users.mu.Lock()
	for _, a := range rows {
		d := users.loadLocked(a.id)
		list = append(list, map[string]any{
			"id":        a.id,
			"name":      a.name,
			"created":   a.created,
			"devices":   a.devices,
			"favorites": len(favoritesOn(d)),
			"plays":     totalPlays(d),
			"recent":    len(d.Recent),
		})
	}
	users.mu.Unlock()
	plWriteJSON(w, http.StatusOK, map[string]any{"accounts": list})
}

func serveAdminAccountPassword(w http.ResponseWriter, r *http.Request) {
	if !requireLocalAdmin(w, r) {
		return
	}
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		ID       string `json:"id"`
		Password string `json:"password"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	if len(req.Password) < 4 {
		plWriteErr(w, http.StatusBadRequest, "Passwords need at least 4 characters.")
		return
	}
	accounts.mu.Lock()
	accounts.ensureLocked()
	a := accounts.byID[strings.TrimSpace(req.ID)]
	if a == nil {
		accounts.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such account.")
		return
	}
	a.Salt, a.Hash = hashAccountPassword(req.Password)
	a.Tokens = map[string]int64{}
	accounts.saveLocked()
	accounts.mu.Unlock()
	dropAllSessionsForAccount(a.ID)
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func serveAdminAccountDelete(w http.ResponseWriter, r *http.Request) {
	if !requireLocalAdmin(w, r) {
		return
	}
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		ID string `json:"id"`
	}
	if !readAccountBody(w, r, &req) {
		return
	}
	id := strings.TrimSpace(req.ID)
	accounts.mu.Lock()
	accounts.ensureLocked()
	a := accounts.byID[id]
	if a == nil {
		accounts.mu.Unlock()
		plWriteErr(w, http.StatusNotFound, "No such account.")
		return
	}
	delete(accounts.byName, strings.ToLower(a.Name))
	delete(accounts.byID, id)
	accounts.saveLocked()
	accounts.mu.Unlock()
	dropAllSessionsForAccount(id)
	plWriteJSON(w, http.StatusOK, map[string]any{"ok": true})
}

