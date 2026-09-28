# Builds audiocove-server.exe as a Windows GUI app.
#
# -H windowsgui sets the PE subsystem to GUI instead of console, so double
# clicking the exe never flashes a black command window. Everything the app
# would have printed goes to audiocove-server.log beside the exe instead.
#
# Run:  .\build.ps1
param(
    [string]$OutDir = "."
)

$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot

$out = Join-Path $OutDir "audiocove-server.exe"

Write-Host "Building $out ..."
go build -trimpath -ldflags "-H windowsgui -s -w" -o $out .

if ($LASTEXITCODE -ne 0) {
    Write-Error "build failed"
    exit 1
}

$size = "{0:N1} MB" -f ((Get-Item $out).Length / 1MB)
Write-Host "OK  $size"

# Confirm the subsystem really is GUI (2) and not console (3), so a stray
# `go build` without these flags cannot quietly ship a console window again.
$bytes = [System.IO.File]::ReadAllBytes($out)
$peOff = [BitConverter]::ToInt32($bytes, 0x3C)
$subsystem = [BitConverter]::ToUInt16($bytes, $peOff + 0x5C)
if ($subsystem -ne 2) {
    Write-Error "PE subsystem is $subsystem, expected 2 (GUI). A console window will appear."
    exit 1
}
Write-Host "PE subsystem: GUI (no console window)"
