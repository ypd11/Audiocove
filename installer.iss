[Setup]
AppId={{C6B9F2E1-8C4D-4E56-9A83-7F2D9A6043E1}
AppName=Audiocove
AppVersion=1.0
AppPublisher=Exe Innovate
AppPublisherURL=https://audiocove.space
AppSupportURL=https://audiocove.space
AppUpdatesURL=https://audiocove.space
DefaultDirName={userappdata}\Audiocove
DefaultGroupName=Audiocove
OutputDir=site
OutputBaseFilename=Audiocove-Setup
Compression=lzma
SolidCompression=yes
UninstallDisplayIcon={app}\audiocove-server.exe
; The app keeps its config, log and index next to the exe, so the whole install
; belongs to one user's AppData. Asking for elevation would put those files in
; the elevating account's profile instead of the one actually using the server.
PrivilegesRequired=lowest
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible
WizardStyle=modern

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Files]
Source: "audiocove-server.exe"; DestDir: "{app}"; Flags: ignoreversion
; The app reads this folder at runtime: the favicon and PWA icons it serves to
; every phone and TV, and frpc.exe which "Share online" starts to make the
; server reachable from the internet. Installing only the exe left all of it
; missing.
Source: "assets\*"; DestDir: "{app}\assets"; Flags: recursesubdirs ignoreversion

[Icons]
Name: "{group}\Audiocove"; Filename: "{app}\audiocove-server.exe"; WorkingDir: "{app}"
Name: "{group}\Uninstall Audiocove"; Filename: "{uninstallexe}"; WorkingDir: "{app}"
Name: "{userstartup}\Audiocove"; Filename: "{app}\audiocove-server.exe"; WorkingDir: "{app}"

[Run]
Filename: "{app}\audiocove-server.exe"; Description: "Launch Audiocove now"; Flags: nowait postinstall skipifsilent

[UninstallDelete]
Type: files; Name: "{app}\audiocove-server.log"
Type: files; Name: "{app}\audiocove-config.json"
Type: files; Name: "{app}\audiocove-config.json.bak"
Type: files; Name: "{app}\audiocove-playlists.json"
Type: files; Name: "{app}\audiocove-names.json"
Type: files; Name: "{app}\audiocove-accounts.json"
Type: files; Name: "{app}\audiocove-broadcast.json"
Type: files; Name: "{app}\audiocove-online.json"
Type: files; Name: "{app}\library-index-*.json"
