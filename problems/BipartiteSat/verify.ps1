param([switch]$Record, [switch]$ChecksOnly, [switch]$Baseline)
$ErrorActionPreference = 'Stop'
$python = Join-Path $HOME '.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe'
if (-not (Test-Path -LiteralPath $python)) {
    $python = (Get-Command python -CommandType Application -ErrorAction Stop).Source
}
function Invoke-BipartiteCheck {
    param([string]$Script, [string[]]$Extra)
    $program = Join-Path $PSScriptRoot $Script
    & $python -B -X utf8 $program @Extra
    if ($LASTEXITCODE -ne 0) { throw "$Script failed with exit code $LASTEXITCODE." }
}
$flags = @()
if ($Record) { $flags += '--record' }
if ($Baseline) {
    if ($ChecksOnly) { $flags += '--checks-only' }
    Invoke-BipartiteCheck -Script 'tools/verify.py' -Extra $flags
    return
}
if ($ChecksOnly) { Invoke-BipartiteCheck -Script 'tools/check.py' -Extra @() }
Invoke-BipartiteCheck -Script 'tools/general_check.py' -Extra $flags
if (-not $ChecksOnly) { Invoke-BipartiteCheck -Script 'tools/prove.py' -Extra $flags }
