# LatticeCore helper for Windows PowerShell.
#   .\scripts\run.ps1 test | bench | results | results-quick | demo | all
param([string]$Command = "all")
$ErrorActionPreference = "Stop"
Set-Location (Join-Path $PSScriptRoot "..")

function Invoke-Go { param([string[]]$GoArgs) & go @GoArgs; if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE } }

switch ($Command) {
  "test"          { Invoke-Go @("vet", "./..."); Invoke-Go @("test", "./...") }
  "bench"         { Invoke-Go @("test", "-run", "^$", "-bench", ".", "-benchmem", "./...") }
  "results"       { Invoke-Go @("run", "./cmd/lcbench", "-out", "results") }
  "results-quick" { Invoke-Go @("run", "./cmd/lcbench", "-out", "results", "-quick") }
  "demo"          { Invoke-Go @("run", "./cmd/lcdemo", "-out", "results") }
  "all" {
    Invoke-Go @("vet", "./...")
    Invoke-Go @("test", "./...")
    Invoke-Go @("run", "./cmd/lcdemo", "-out", "results")
    Invoke-Go @("run", "./cmd/lcbench", "-out", "results")
  }
  default { Write-Error "usage: .\scripts\run.ps1 {test|bench|results|results-quick|demo|all}"; exit 2 }
}
