//go:build windows

package main

import (
	"os"
	"runtime"
	"syscall"
	"unsafe"
)

// A notification-area (system tray) icon so the server can be used without a
// console window: open the player, toggle "Start with Windows", restart, quit.
// Everything here is optional; if any of the Win32 calls are missing the tray
// simply never appears and the server behaves exactly as before.

const (
	nimAdd    = 0
	nimDelete = 2

	nifMessage = 0x1
	nifIcon    = 0x2
	nifTip     = 0x4

	wmTrayIcon = 0x8000 + 1 // WM_APP + 1

	wmLButtonUp     = 0x0202
	wmLButtonDblClk = 0x0203
	wmRButtonUp     = 0x0205
	wmContextMenu   = 0x007B
	wmCommand       = 0x0111
	wmDestroy       = 0x0002
	wmClose         = 0x0010

	mfString    = 0x0000
	mfSeparator = 0x0800
	mfChecked   = 0x0008

	tpmRightButton = 0x0002
	tpmReturnCmd   = 0x0100

	lrDefaultSize  = 0x0040
	idiApplication = 32512

	smCXSmIcon = 49

	trayID = 1
)

type pointT struct{ x, y int32 }

type msgT struct {
	hwnd    uintptr
	message uint32
	wParam  uintptr
	lParam  uintptr
	time    uint32
	pt      pointT
}

type wndClassExT struct {
	cbSize        uint32
	style         uint32
	lpfnWndProc   uintptr
	cbClsExtra    int32
	cbWndExtra    int32
	hInstance     uintptr
	hIcon         uintptr
	hCursor       uintptr
	hbrBackground uintptr
	lpszMenuName  uintptr
	lpszClassName uintptr
	hIconSm       uintptr
}

type notifyIconDataT struct {
	cbSize           uint32
	hWnd             uintptr
	uID              uint32
	uFlags           uint32
	uCallbackMessage uint32
	hIcon            uintptr
	szTip            [128]uint16
}

var (
	procRegisterClassExW      = user32.NewProc("RegisterClassExW")
	procCreateWindowExW       = user32.NewProc("CreateWindowExW")
	procDefWindowProcW        = user32.NewProc("DefWindowProcW")
	procGetMessageW           = user32.NewProc("GetMessageW")
	procTranslateMessage      = user32.NewProc("TranslateMessage")
	procDispatchMessageW      = user32.NewProc("DispatchMessageW")
	procCreatePopupMenu       = user32.NewProc("CreatePopupMenu")
	procAppendMenuW           = user32.NewProc("AppendMenuW")
	procTrackPopupMenu        = user32.NewProc("TrackPopupMenu")
	procDestroyMenu           = user32.NewProc("DestroyMenu")
	procGetCursorPos          = user32.NewProc("GetCursorPos")
	procLoadIconW             = user32.NewProc("LoadIconW")
	procPostQuitMessage       = user32.NewProc("PostQuitMessage")
	procUnregisterClassW      = user32.NewProc("UnregisterClassW")
	procRegisterWindowMessage = user32.NewProc("RegisterWindowMessageW")
	procGetSystemMetrics      = user32.NewProc("GetSystemMetrics")
	procShellNotifyIconW      = shell32.NewProc("Shell_NotifyIconW")
)

var trayWndProc = syscall.NewCallback(trayWindowProc)

type trayHooks struct {
	open            func()
	toggleAutostart func()
	restart         func()
	shutdown        func()
	autostartOn     func() bool
}

var (
	trayClassName = syscall.StringToUTF16Ptr("AudiocoveTrayWnd")
	trayTip       = syscall.StringToUTF16Ptr("Audiocove")
	taskbarMsg    uintptr
	trayWindow    uintptr
	trayIconH     uintptr
	trayNid       notifyIconDataT
	trayHooksCur  trayHooks
)

// startTray spins up the tray on its own locked OS thread. It is safe to call
// once; a message loop there stays alive for the life of the process.
func startTray(h trayHooks) {
	trayHooksCur = h
	go trayRun()
}

func trayRun() {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()

	hInst, _, _ := procGetModuleHandleW.Call(0)

	wc := wndClassExT{
		lpfnWndProc:   trayWndProc,
		hInstance:     hInst,
		lpszClassName: uintptr(unsafe.Pointer(trayClassName)),
	}
	wc.cbSize = uint32(unsafe.Sizeof(wc))
	procRegisterClassExW.Call(uintptr(unsafe.Pointer(&wc)))

	hwnd, _, _ := procCreateWindowExW.Call(
		0,
		uintptr(unsafe.Pointer(trayClassName)),
		0, 0, 0, 0, 0, 0,
		0, 0, hInst, 0,
	)
	if hwnd == 0 {
		return
	}
	trayWindow = hwnd

	cx, _, _ := procGetSystemMetrics.Call(smCXSmIcon)
	if cx == 0 {
		cx = 16
	}
	hIcon, _, _ := procLoadImageW.Call(hInst, 1, imageIcon, cx, cx, 0)
	if hIcon == 0 {
		hIcon, _, _ = procLoadIconW.Call(0, idiApplication)
	}
	trayIconH = hIcon

	trayNid = notifyIconDataT{
		hWnd:             hwnd,
		uID:              trayID,
		uFlags:           nifMessage | nifIcon | nifTip,
		uCallbackMessage: wmTrayIcon,
		hIcon:            hIcon,
	}
	trayNid.cbSize = uint32(unsafe.Sizeof(trayNid))
	copy(trayNid.szTip[:], syscall.StringToUTF16("Audiocove"))

	taskbarMsg, _, _ = procRegisterWindowMessage.Call(uintptr(unsafe.Pointer(syscall.StringToUTF16Ptr("TaskbarCreated"))))
	procShellNotifyIconW.Call(nimAdd, uintptr(unsafe.Pointer(&trayNid)))

	var m msgT
	for {
		r, _, _ := procGetMessageW.Call(uintptr(unsafe.Pointer(&m)), 0, 0, 0)
		if int32(r) <= 0 {
			break
		}
		procTranslateMessage.Call(uintptr(unsafe.Pointer(&m)))
		procDispatchMessageW.Call(uintptr(unsafe.Pointer(&m)))
	}

	procShellNotifyIconW.Call(nimDelete, uintptr(unsafe.Pointer(&trayNid)))
	procUnregisterClassW.Call(uintptr(unsafe.Pointer(trayClassName)), hInst)
}

func trayWindowProc(hwnd, msg, wParam, lParam uintptr) uintptr {
	if taskbarMsg != 0 && msg == taskbarMsg {
		if trayIconH != 0 {
			procShellNotifyIconW.Call(nimAdd, uintptr(unsafe.Pointer(&trayNid)))
		}
		return 0
	}
	switch msg {
	case wmTrayIcon:
		switch uint32(lParam) & 0xffff {
		case wmLButtonUp, wmLButtonDblClk:
			if trayHooksCur.open != nil {
				go trayHooksCur.open()
			}
		case wmRButtonUp, wmContextMenu:
			showTrayMenu()
		}
		return 0
	case wmCommand:
		trayCommand(uint32(wParam) & 0xffff)
		return 0
	case wmClose:
		return 0
	case wmDestroy:
		procPostQuitMessage.Call(0)
		return 0
	}
	r, _, _ := procDefWindowProcW.Call(hwnd, msg, wParam, lParam)
	return r
}

func showTrayMenu() {
	var pt pointT
	procGetCursorPos.Call(uintptr(unsafe.Pointer(&pt)))
	hm, _, _ := procCreatePopupMenu.Call()
	if hm == 0 {
		return
	}
	appendTrayMenu(hm, mfString, 1, "Open Audiocove")
	flags := uintptr(mfString)
	if trayHooksCur.autostartOn != nil && trayHooksCur.autostartOn() {
		flags |= mfChecked
	}
	appendTrayMenu(hm, flags, 2, "Start with Windows")
	procAppendMenuW.Call(hm, mfSeparator, 0, 0)
	appendTrayMenu(hm, mfString, 3, "Restart server")
	appendTrayMenu(hm, mfString, 4, "Shut down server")

	procSetForegroundWindow.Call(trayWindow)
	cmd, _, _ := procTrackPopupMenu.Call(hm, tpmRightButton|tpmReturnCmd, uintptr(pt.x), uintptr(pt.y), 0, trayWindow, 0)
	procDestroyMenu.Call(hm)
	trayCommand(uint32(cmd))
}

func trayCommand(id uint32) {
	switch id {
	case 1:
		if trayHooksCur.open != nil {
			go trayHooksCur.open()
		}
	case 2:
		if trayHooksCur.toggleAutostart != nil {
			go trayHooksCur.toggleAutostart()
		}
	case 3:
		if trayHooksCur.restart != nil {
			go trayHooksCur.restart()
		}
	case 4:
		if trayHooksCur.shutdown != nil {
			go trayHooksCur.shutdown()
		}
	}
}

func appendTrayMenu(hm, flags, id uintptr, text string) {
	p := syscall.StringToUTF16Ptr(text)
	procAppendMenuW.Call(hm, flags, id, uintptr(unsafe.Pointer(p)))
}

const (
	hkeyCurrentUser = 0x80000001
	keySetValue     = 0x0002
	keyQueryValue   = 0x0001
	regSZ           = 1
	runKeyPath      = `Software\Microsoft\Windows\CurrentVersion\Run`
	runValueName    = "Audiocove"
)

var (
	advapi32             = syscall.NewLazyDLL("advapi32.dll")
	procRegOpenKeyExW    = advapi32.NewProc("RegOpenKeyExW")
	procRegSetValueExW   = advapi32.NewProc("RegSetValueExW")
	procRegDeleteValueW  = advapi32.NewProc("RegDeleteValueW")
	procRegQueryValueExW = advapi32.NewProc("RegQueryValueExW")
	procRegCloseKey      = advapi32.NewProc("RegCloseKey")
)

func openRunKey(access uint32) uintptr {
	p, _ := syscall.UTF16PtrFromString(runKeyPath)
	var h uintptr
	r, _, _ := procRegOpenKeyExW.Call(hkeyCurrentUser, uintptr(unsafe.Pointer(p)), 0, uintptr(access), uintptr(unsafe.Pointer(&h)))
	if r != 0 {
		return 0
	}
	return h
}

// autostartEnabled reports whether this executable is registered to launch at
// sign-in for the current user.
func autostartEnabled() bool {
	h := openRunKey(keyQueryValue)
	if h == 0 {
		return false
	}
	defer procRegCloseKey.Call(h)
	name, _ := syscall.UTF16PtrFromString(runValueName)
	var typ, size uint32
	r, _, _ := procRegQueryValueExW.Call(h, uintptr(unsafe.Pointer(name)), 0, uintptr(unsafe.Pointer(&typ)), 0, uintptr(unsafe.Pointer(&size)))
	return r == 0
}

// setAutostart adds or removes the Run entry. It starts silently (-noopen) so a
// login just puts the icon in the tray instead of opening a browser.
func setAutostart(enable bool) {
	h := openRunKey(keySetValue)
	if h == 0 {
		return
	}
	defer procRegCloseKey.Call(h)
	name, _ := syscall.UTF16PtrFromString(runValueName)
	if !enable {
		procRegDeleteValueW.Call(h, uintptr(unsafe.Pointer(name)))
		return
	}
	exe, err := os.Executable()
	if err != nil {
		return
	}
	val, _ := syscall.UTF16FromString(`"` + exe + `" -noopen`)
	procRegSetValueExW.Call(h, uintptr(unsafe.Pointer(name)), 0, regSZ, uintptr(unsafe.Pointer(&val[0])), uintptr(len(val)*2))
}

func toggleAutostart() { setAutostart(!autostartEnabled()) }
