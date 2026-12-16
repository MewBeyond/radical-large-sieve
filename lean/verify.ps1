param(
    [switch]$UseEnvironment
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$Utf8 = [Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $Utf8
$OutputEncoding = $Utf8
$root = [IO.Path]::GetFullPath($PSScriptRoot)
$project = Split-Path -Parent $root
$work = Join-Path $project 'work'
$build = Join-Path $work ('verify-' + [Guid]::NewGuid().ToString('N'))
$log = [System.Collections.Generic.List[string]]::new()
function Write-VerificationLine([string]$Line) {
    $log.Add($Line)
    Write-Host $Line
}
function Get-SourceDigest([string]$File) {
    return (Get-FileHash -Algorithm SHA256 -LiteralPath $File).Hash.ToLowerInvariant()
}
$modules = 'Numbers Base Grid Domain Magnitude Rows Plane Basis Mark Scale Fractions Cluster Arcs Tones Parseval Variation Sampling Main Powers NormalForm PolyValues Polynomial Audit'.Split(' ')
$audit = 'TruncatedVojtaMovingTargets affine_interface_exact admissible_unbounded moving_target_rows critical_count gallagher_sampling signal_interval modulus_exact energy_interval polynomial_exact integral_normalization Normalized.multiplicity radical_large_sieve zhao_power_moduli_large_sieve h_full_large_sieve linear_power_poly_large_sieve'.Split(' ')
$files = @($modules | ForEach-Object { 'Radical/' + $_ + '.lean' }) + @('Check.lean')
$bound = @($files) + @('verify.ps1', 'lean-toolchain', 'README.md')
Push-Location -LiteralPath $root
try {
    # The scan also covers comments. A file outside the build list is a failure.
    $seen = @(Get-ChildItem -LiteralPath $root -File -Recurse -Force -Filter '*.lean' |
        ForEach-Object { [IO.Path]::GetRelativePath($root, $_.FullName).Replace('\','/') })
    if (Compare-Object -ReferenceObject $files -DifferenceObject $seen -CaseSensitive) {
        throw 'Unexpected or missing Lean source file.'
    }
    $bad = '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b'
    foreach ($file in $seen) {
        $text = [IO.File]::ReadAllText((Join-Path $root $file))
        if ($text -cmatch $bad) { throw "Disallowed token in $file" }
        if ($text -cmatch '(?m)^\s*(set_option|#eval|#reduce|run_cmd|initialize)\b') {
            throw "Unexpected diagnostic or option in $file"
        }
    }
    $digest = @{}
    foreach ($file in $bound) { $digest[$file] = Get-SourceDigest $file }
    Write-VerificationLine "Source scan PASS ($($files.Count) files, including comments)"
    if ($UseEnvironment) {
        $lean = (Get-Command lean -CommandType Application | Select-Object -First 1).Source
        if (-not $env:LEAN_PATH) { throw 'Supply the 4.24.0 dependency search path.' }
    } else {
        $setup = Join-Path (Split-Path -Parent $project) 'lonely_runner/round199/setup.ps1'
        . $setup
        $modulesDir = Join-Path $work 'ml/.lake/build/lib/lean'
        if (-not (Test-Path -LiteralPath (Join-Path $modulesDir 'Mathlib/Analysis/InnerProductSpace/Calculus.olean'))) {
            throw 'Missing local cache supplement. Use -UseEnvironment with Mathlib 4.24.0 instead.'
        }
        $env:LEAN_PATH = $modulesDir + [IO.Path]::PathSeparator + $env:LEAN_PATH
    }
    $version = (& $lean --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '^Lean \(version 4\.24\.0,') {
        throw 'Lean 4.24.0 is required.'
    }
    Write-VerificationLine $version
    New-Item -ItemType Directory -Path (Join-Path $build 'Radical') -Force | Out-Null
    New-Item -ItemType Directory -Path (Join-Path $build 'tmp') -Force | Out-Null
    $env:TMP = $env:TEMP = Join-Path $build 'tmp'
    $env:MATHLIB_CACHE_DIR = $env:LAKE_HOME = $env:ELAN_HOME = $env:XDG_CACHE_HOME = $env:TEMP
    $env:LEAN_NUM_THREADS = '4'
    $env:LEAN_PATH = $build + [IO.Path]::PathSeparator + $env:LEAN_PATH
    Write-VerificationLine 'Fresh build with -DwarningAsError=true'
    foreach ($name in $modules) {
        $file = "Radical/$name.lean"
        $output = Join-Path $build "Radical/$name.olean"
        $lines = @(& $lean -DwarningAsError=true -o $output $file 2>&1)
        if ($LASTEXITCODE -ne 0 -or $lines.Count -ne 0 -or -not (Test-Path -LiteralPath $output)) {
            $lines | ForEach-Object { Write-Host $_ }
            throw "Compile or diagnostic failure in $file"
        }
        Write-VerificationLine "PASS $file"
    }
    $result = @(& $lean -DwarningAsError=true Check.lean 2>&1 | ForEach-Object { $_.ToString() })
    if ($LASTEXITCODE -ne 0 -or ($result -match '(?i)(error|warning):')) {
        $result | ForEach-Object { Write-Host $_ }
        throw 'Statement audit failed.'
    }
    $lists = @($result | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' })
    if ($lists.Count -ne $audit.Count) { throw 'Missing or extra kernel-dependency reports.' }
    for ($i = 0; $i -lt $audit.Count; $i++) {
        $expected = "'RadicalSieve.$($audit[$i])' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if ($lists[$i] -cne $expected) { throw "Unexpected dependency report: $($lists[$i])" }
    }
    foreach ($line in $result) {
        if ($line -match '([a-zA-Z]:[\\/]|[\\/]Users[\\/]|[\\/]home[\\/])') { throw 'Non-relative path in diagnostic.' }
        Write-VerificationLine $line
    }
    Write-VerificationLine "PASS Check.lean ($($audit.Count) exact dependency lists, four main theorems)"
    foreach ($file in $bound) {
        if ((Get-SourceDigest $file) -cne $digest[$file]) { throw "Input changed during replay: $file" }
    }
    New-Item -ItemType Directory -Path logs, certs -Force | Out-Null
    [IO.File]::WriteAllText((Join-Path $root 'logs/verify.log'), ($log -join [char]10) + [char]10, $Utf8)
    $manifest = @(foreach ($file in ($bound + @('logs/verify.log') | Sort-Object)) {
        "$(Get-SourceDigest $file)  $file"
    })
    [IO.File]::WriteAllText((Join-Path $root 'certs/files.sha256'), ($manifest -join [char]10) + [char]10, $Utf8)
    foreach ($row in $manifest) {
        $pair = $row -split '  ',2
        if ((Get-SourceDigest $pair[1]) -cne $pair[0]) { throw "Digest mismatch for $($pair[1])" }
    }
    Write-Host "PASS $($manifest.Count) SHA-256 entries"
} finally {
    Pop-Location
}
