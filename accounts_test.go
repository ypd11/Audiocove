package main

import (
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"path/filepath"
	"strings"
	"testing"
)

func resetAccountsForTest(t *testing.T) {
	t.Helper()
	accounts.mu.Lock()
	accounts.byName = map[string]*account{}
	accounts.byID = map[string]*account{}
	accounts.path = filepath.Join(t.TempDir(), "audiocove-accounts.json")
	accounts.loaded = true
	accounts.mu.Unlock()

	userSessMu.Lock()
	userSessions = map[string]userSession{}
	userSessMu.Unlock()

	users.mu.Lock()
	users.dir = t.TempDir()
	users.mu.Unlock()

	authClearFailures("203.0.113.9")
	authClearFailures("127.0.0.1")
}

// callAccount runs a handler and returns the recorder plus the account cookie it
// set, if any.
func callAccount(t *testing.T, h http.HandlerFunc, r *http.Request) (*httptest.ResponseRecorder, *http.Cookie) {
	t.Helper()
	rec := httptest.NewRecorder()
	h(rec, r)
	var cookie *http.Cookie
	for _, c := range rec.Result().Cookies() {
		if c.Name == userCookie && c.Value != "" {
			cookie = c
		}
	}
	return rec, cookie
}

func signupForTest(t *testing.T, name, pw string) (*httptest.ResponseRecorder, *http.Cookie) {
	t.Helper()
	return callAccount(t, serveAccountSignup, guestRequest(http.MethodPost, "/api/account/signup",
		`{"username":`+jsonString(name)+`,"password":`+jsonString(pw)+`}`))
}

func jsonString(s string) string {
	b, _ := json.Marshal(s)
	return string(b)
}

func decodeMap(t *testing.T, rec *httptest.ResponseRecorder) map[string]any {
	t.Helper()
	var out map[string]any
	if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil {
		t.Fatalf("decode %q: %v", rec.Body.String(), err)
	}
	return out
}

func TestAccountSignupLoginLogout(t *testing.T) {
	resetAccountsForTest(t)

	rec, cookie := signupForTest(t, "alice", "hunter2")
	if rec.Code != http.StatusOK {
		t.Fatalf("signup: %d %s", rec.Code, rec.Body.String())
	}
	if cookie == nil {
		t.Fatal("signup did not set an account cookie")
	}
	if cookie.HttpOnly != true {
		t.Error("account cookie must be HttpOnly")
	}

	// The cookie identifies the account.
	me := guestRequest(http.MethodGet, "/api/account/me", "")
	me.AddCookie(cookie)
	rec, _ = callAccount(t, serveAccountMe, me)
	if out := decodeMap(t, rec); out["authed"] != true || out["name"] != "alice" {
		t.Fatalf("me = %v, want authed alice", out)
	}

	// A duplicate name (case-insensitive) is refused.
	rec, _ = signupForTest(t, "ALICE", "whatever")
	if rec.Code != http.StatusConflict {
		t.Fatalf("duplicate signup: got %d, want 409", rec.Code)
	}

	// Wrong password is refused and does not sign in.
	bad := guestRequest(http.MethodPost, "/api/account/login", `{"username":"alice","password":"nope"}`)
	rec, _ = callAccount(t, serveAccountLogin, bad)
	if rec.Code != http.StatusUnauthorized {
		t.Fatalf("wrong password: got %d, want 401", rec.Code)
	}
	if c := rec.Result().Cookies(); len(c) != 0 {
		t.Error("a failed login should not set a cookie")
	}

	// Right password signs in.
	rec, login := callAccount(t, serveAccountLogin, guestRequest(http.MethodPost, "/api/account/login",
		`{"username":"alice","password":"hunter2"}`))
	if rec.Code != http.StatusOK || login == nil {
		t.Fatalf("login: %d %s (cookie %v)", rec.Code, rec.Body.String(), login)
	}

	// Logout clears the session.
	out := guestRequest(http.MethodPost, "/api/account/logout", "")
	out.AddCookie(login)
	rec, _ = callAccount(t, serveAccountLogout, out)
	if rec.Code != http.StatusOK {
		t.Fatalf("logout: %d %s", rec.Code, rec.Body.String())
	}
	_, _, ok := currentAccount(out)
	if ok {
		t.Error("the session should be gone after logout")
	}
}

func TestAccountPasswordIsSaltedAndHashed(t *testing.T) {
	resetAccountsForTest(t)
	signupForTest(t, "bob", "correct horse")
	accounts.mu.Lock()
	a := accounts.byName["bob"]
	accounts.mu.Unlock()
	if a == nil {
		t.Fatal("account was not created")
	}
	if a.Hash == "correct horse" || strings.Contains(a.Hash, "correct") {
		t.Fatal("password was stored in the clear")
	}
	if a.Salt == "" {
		t.Fatal("password was not salted")
	}
	if !verifyAccountPassword("correct horse", a) {
		t.Fatal("the correct password should verify")
	}
	if verifyAccountPassword("correct horse ", a) {
		t.Fatal("a wrong password must not verify")
	}
}

func TestAccountFavoritesMergeByTimestamp(t *testing.T) {
	resetAccountsForTest(t)
	_, cookie := signupForTest(t, "carol", "pass")

	put := func(body string) map[string]any {
		t.Helper()
		r := guestRequest(http.MethodPut, "/api/account/favorites", body)
		r.AddCookie(cookie)
		rec, _ := callAccount(t, serveAccountFavorites, r)
		if rec.Code != http.StatusOK {
			t.Fatalf("favorites: %d %s", rec.Code, rec.Body.String())
		}
		return decodeMap(t, rec)
	}
	on := func(m map[string]any) map[string]bool {
		out := map[string]bool{}
		if favs, ok := m["favorites"].(map[string]any); ok {
			for k, v := range favs {
				if v == true {
					out[k] = true
				}
			}
		}
		return out
	}

	if got := on(put(`{"fav":{"songA":{"on":true,"t":1000},"songB":{"on":true,"t":1000}}}`)); !got["songA"] || !got["songB"] {
		t.Fatalf("initial favourites = %v", got)
	}
	// A newer unfavourite removes songA.
	if got := on(put(`{"fav":{"songA":{"on":false,"t":2000}}}`)); got["songA"] || !got["songB"] {
		t.Fatalf("after unfavourite = %v", got)
	}
	// A stale favourite must not resurrect songA.
	if got := on(put(`{"fav":{"songA":{"on":true,"t":1500}}}`)); got["songA"] {
		t.Fatalf("a stale change resurrected a removed favourite: %v", got)
	}
	// A newer favourite brings it back.
	if got := on(put(`{"fav":{"songA":{"on":true,"t":3000}}}`)); !got["songA"] {
		t.Fatalf("a newer favourite should win: %v", got)
	}
}

func TestAccountPlayCountsAndRecent(t *testing.T) {
	resetAccountsForTest(t)
	_, cookie := signupForTest(t, "dave", "pass")

	play := func(id string) {
		t.Helper()
		r := guestRequest(http.MethodPost, "/api/account/play", `{"id":`+jsonString(id)+`}`)
		r.AddCookie(cookie)
		rec, _ := callAccount(t, serveAccountPlay, r)
		if rec.Code != http.StatusOK {
			t.Fatalf("play %s: %d %s", id, rec.Code, rec.Body.String())
		}
	}
	play("a")
	play("a")
	play("b")

	r := guestRequest(http.MethodGet, "/api/account/data", "")
	r.AddCookie(cookie)
	rec, _ := callAccount(t, serveAccountData, r)
	out := decodeMap(t, rec)

	plays, _ := out["plays"].(map[string]any)
	if plays["a"] != float64(2) || plays["b"] != float64(1) {
		t.Fatalf("plays = %v, want a:2 b:1", plays)
	}
	recent, _ := out["recent"].([]any)
	if len(recent) < 2 || recent[0] != "b" || recent[1] != "a" {
		t.Fatalf("recent = %v, want b then a", recent)
	}
}

func TestAccountDataPersistsAcrossRestart(t *testing.T) {
	resetAccountsForTest(t)
	_, cookie := signupForTest(t, "erin", "pass")

	r := guestRequest(http.MethodPut, "/api/account/favorites", `{"fav":{"songX":{"on":true,"t":5}}}`)
	r.AddCookie(cookie)
	callAccount(t, serveAccountFavorites, r)

	// Simulate a server restart: forget everything held in memory, then reload
	// from the same files.
	accounts.mu.Lock()
	accounts.byName = map[string]*account{}
	accounts.byID = map[string]*account{}
	accounts.loaded = false
	accounts.mu.Unlock()
	userSessMu.Lock()
	userSessions = map[string]userSession{}
	userSessMu.Unlock()

	// Logging in again must still work (credentials survived)...
	rec, login := callAccount(t, serveAccountLogin, guestRequest(http.MethodPost, "/api/account/login",
		`{"username":"erin","password":"pass"}`))
	if rec.Code != http.StatusOK || login == nil {
		t.Fatalf("login after reload: %d %s", rec.Code, rec.Body.String())
	}
	// ...and the favourites came back with it.
	dr := guestRequest(http.MethodGet, "/api/account/data", "")
	dr.AddCookie(login)
	rec, _ = callAccount(t, serveAccountData, dr)
	out := decodeMap(t, rec)
	favs, _ := out["favorites"].(map[string]any)
	if favs["songX"] != true {
		t.Fatalf("favourite did not survive a restart: %v", favs)
	}
}

func TestAccountRename(t *testing.T) {
	resetAccountsForTest(t)
	_, cookie := signupForTest(t, "frank", "pass")

	rename := func(name string) *httptest.ResponseRecorder {
		t.Helper()
		r := guestRequest(http.MethodPost, "/api/account/name", `{"name":`+jsonString(name)+`}`)
		r.AddCookie(cookie)
		rec, _ := callAccount(t, serveAccountName, r)
		return rec
	}

	if rec := rename("frankie"); rec.Code != http.StatusOK {
		t.Fatalf("rename: %d %s", rec.Code, rec.Body.String())
	}
	accounts.mu.Lock()
	_, old := accounts.byName["frank"]
	got := accounts.byName["frankie"]
	accounts.mu.Unlock()
	if old {
		t.Error("the old name should no longer be indexed")
	}
	if got == nil || got.Name != "frankie" {
		t.Fatalf("rename did not take: %v", got)
	}

	// The login index follows the new name.
	rec, _ := callAccount(t, serveAccountLogin, guestRequest(http.MethodPost, "/api/account/login",
		`{"username":"frankie","password":"pass"}`))
	if rec.Code != http.StatusOK {
		t.Fatalf("login under the new name failed: %d %s", rec.Code, rec.Body.String())
	}

	// A name that belongs to someone else is refused.
	signupForTest(t, "gina", "pass")
	if rec := rename("gina"); rec.Code != http.StatusConflict {
		t.Fatalf("rename onto a taken name: got %d, want 409", rec.Code)
	}
}

func signupDeviceForTest(t *testing.T, name, pw, dev string) (*httptest.ResponseRecorder, *http.Cookie) {
	t.Helper()
	r := guestRequest(http.MethodPost, "/api/account/signup",
		`{"username":`+jsonString(name)+`,"password":`+jsonString(pw)+`}`)
	r.Header.Set("X-Audiocove-Device", dev)
	return callAccount(t, serveAccountSignup, r)
}

func TestAccountAvailableCheck(t *testing.T) {
	resetAccountsForTest(t)
	signupForTest(t, "alice", "pass")

	check := func(name string) bool {
		t.Helper()
		rec, _ := callAccount(t, serveAccountAvailable, guestRequest(http.MethodGet, "/api/account/available?name="+name, ""))
		if rec.Code != http.StatusOK {
			t.Fatalf("available(%s): %d %s", name, rec.Code, rec.Body.String())
		}
		return decodeMap(t, rec)["available"] == true
	}
	if check("alice") {
		t.Error("a taken name must not be available")
	}
	if check("ALICE") {
		t.Error("name availability must be case-insensitive")
	}
	if !check("alicia") {
		t.Error("a free name should be available")
	}
}

// adminCookieForTest creates an account on the server machine and exchanges its
// password for an admin cookie, the way the manager page does.
func adminCookieForTest(t *testing.T, name, pw, dev string) *http.Cookie {
	t.Helper()
	_, user := signupDeviceForTest(t, name, pw, dev)
	if user == nil {
		t.Fatalf("signup %s did not set a user cookie", name)
	}
	r := hostRequest(http.MethodPost, "/api/admin/reauth", `{"password":`+jsonString(pw)+`}`)
	r.AddCookie(user)
	rec := httptest.NewRecorder()
	serveAdminReauth(rec, r)
	if rec.Code != http.StatusOK {
		t.Fatalf("admin reauth: %d %s", rec.Code, rec.Body.String())
	}
	for _, c := range rec.Result().Cookies() {
		if c.Name == adminCookie && c.Value != "" {
			return c
		}
	}
	t.Fatal("reauth did not set an admin cookie")
	return nil
}

func adminPostForTest(t *testing.T, h http.HandlerFunc, path, body string, admin *http.Cookie) *httptest.ResponseRecorder {
	t.Helper()
	r := hostRequest(http.MethodPost, path, body)
	if admin != nil {
		r.AddCookie(admin)
	}
	rec := httptest.NewRecorder()
	h(rec, r)
	return rec
}

func TestAdminEndpointsRequireLocalAdmin(t *testing.T) {
	resetAccountsForTest(t)
	// A remote browser is refused outright.
	for _, h := range []http.HandlerFunc{serveAdminAccounts, serveAdminAccountDelete, serveAdminAccountPassword} {
		rec := httptest.NewRecorder()
		h(rec, guestRequest(http.MethodPost, "/api/admin/accounts", `{"id":"x"}`))
		if rec.Code != http.StatusForbidden {
			t.Errorf("admin handler served a remote browser: got %d, want 403", rec.Code)
		}
	}
	// A local browser that never proved the password is refused too.
	for _, h := range []http.HandlerFunc{serveAdminAccounts, serveAdminAccountDelete, serveAdminAccountPassword} {
		rec := httptest.NewRecorder()
		h(rec, hostRequest(http.MethodPost, "/api/admin/accounts", `{"id":"x"}`))
		if rec.Code != http.StatusUnauthorized {
			t.Errorf("admin handler served an unconfirmed local browser: got %d, want 401", rec.Code)
		}
	}
}

func TestAdminReauthRequiresAccount(t *testing.T) {
	resetAccountsForTest(t)
	// Local, but nobody signed in: refused.
	rec := httptest.NewRecorder()
	serveAdminReauth(rec, hostRequest(http.MethodPost, "/api/admin/reauth", `{"password":"x"}`))
	if rec.Code != http.StatusUnauthorized {
		t.Fatalf("reauth without an account: got %d, want 401", rec.Code)
	}
	// Remote, even signed in: refused.
	_, user := signupDeviceForTest(t, "alice", "pass", "dev1")
	r := guestRequest(http.MethodPost, "/api/admin/reauth", `{"password":"pass"}`)
	r.AddCookie(user)
	rec = httptest.NewRecorder()
	serveAdminReauth(rec, r)
	if rec.Code != http.StatusForbidden {
		t.Fatalf("reauth from remote: got %d, want 403", rec.Code)
	}
}

func TestAdminChangePasswordAndDelete(t *testing.T) {
	resetAccountsForTest(t)
	admin := adminCookieForTest(t, "boss", "bosspw", "devboss")

	rec, _ := signupDeviceForTest(t, "alice", "oldpw", "dev1")
	if rec.Code != http.StatusOK {
		t.Fatalf("signup: %d %s", rec.Code, rec.Body.String())
	}
	accounts.mu.Lock()
	id := accounts.byName["alice"].ID
	accounts.mu.Unlock()

	// The host sets a new password.
	if rec := adminPostForTest(t, serveAdminAccountPassword, "/api/admin/account/password",
		`{"id":`+jsonString(id)+`,"password":"newpw"}`, admin); rec.Code != http.StatusOK {
		t.Fatalf("change password: %d %s", rec.Code, rec.Body.String())
	}
	if rec, _ := callAccount(t, serveAccountLogin, guestRequest(http.MethodPost, "/api/account/login", `{"username":"alice","password":"oldpw"}`)); rec.Code != http.StatusUnauthorized {
		t.Fatalf("old password still worked: %d", rec.Code)
	}
	if rec, _ := callAccount(t, serveAccountLogin, guestRequest(http.MethodPost, "/api/account/login", `{"username":"alice","password":"newpw"}`)); rec.Code != http.StatusOK {
		t.Fatalf("new password rejected: %d %s", rec.Code, rec.Body.String())
	}

	// Deleting removes the account entirely.
	if rec := adminPostForTest(t, serveAdminAccountDelete, "/api/admin/account/delete", `{"id":`+jsonString(id)+`}`, admin); rec.Code != http.StatusOK {
		t.Fatalf("delete: %d %s", rec.Code, rec.Body.String())
	}
	if rec, _ := callAccount(t, serveAccountLogin, guestRequest(http.MethodPost, "/api/account/login", `{"username":"alice","password":"newpw"}`)); rec.Code != http.StatusUnauthorized {
		t.Fatalf("a deleted account should not log in: %d", rec.Code)
	}
	accounts.mu.Lock()
	_, still := accounts.byName["alice"]
	accounts.mu.Unlock()
	if still {
		t.Error("the deleted account is still in the store")
	}
}
