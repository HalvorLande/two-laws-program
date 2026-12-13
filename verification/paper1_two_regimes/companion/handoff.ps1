# CRP-1 delayed use, open comparison, dependent input, projection, image and route probes. Read the pinned sources
# into a fresh build directory. Never change the companion checkout.
param([Parameter(Mandatory=$true)][string]$Repository, [switch]$Point, [switch]$Suffix, [switch]$Choice, [switch]$Image, [switch]$Routes)
$ErrorActionPreference = 'Stop'
if (@(@($Point,$Suffix,$Choice,$Image,$Routes) | Where-Object { $_ }).Count -gt 1) { throw 'Select one probe per run' }
$repo = (Resolve-Path -LiteralPath $Repository).Path
$base = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$commit = '2f7145be3ce89fa282378fb5fd59014fc309363a'
$probeName = if ($Point) { 'point' } elseif ($Suffix) { 'suffix' } elseif ($Choice) { 'choice' } elseif ($Image) { 'image' } elseif ($Routes) { 'routes' } else { 'handoff' }
$build = Join-Path $base ("_build/paper1/$probeName-" + [Guid]::NewGuid().ToString('N').Substring(0,12))
Write-Output "Probe $build"
New-Item -ItemType Directory -Path $build | Out-Null
$archive = Join-Path $build 'src.tar'
git -C $repo archive --format=tar --output=$archive $commit -- .cargo/config.toml Cargo.toml Cargo.lock rust-toolchain.toml crates xtask scripts/law-v2-isolation.Cargo.lock
if ($LASTEXITCODE -ne 0) { throw 'Failed to extract pinned Rust tree' }
tar -xf $archive -C $build
if ($LASTEXITCODE -ne 0) { throw 'Failed to extract archive' }
$files = @{
    'experiments/pen-contextual-rules/Cargo.toml' = '2A52161B925AED348E32D13D465E46D35F9FE1CD48C578E6658A56B8FC7D5136'
    'experiments/pen-contextual-rules/Cargo.lock' = '2C7DB6EBD3AE33D4B23E6FF52ED14998158A74DFAD305EF262D7290A62418D5A'
    'experiments/pen-contextual-rules/src/main.rs' = 'B9734900CB33CA7E3BAEACBE96A8F9C4501AD22F9BB82E03CD4D5D111C19EB57'
    'experiments/pen-contextual-rules/src/syntax.rs' = 'C2717978026BED638B316FA81B903B0E497EE8565B26F5EF61FBEAA539359796'
    'experiments/pen-unit-audit/src/proof.rs' = 'C7BC112D1B2CC3B273ECA7C2C151C2F938522D7CB3B289C2A22D13279F06C129'
}
foreach ($entry in $files.GetEnumerator()) {
    $copy = Join-Path $build $entry.Key
    New-Item -ItemType Directory -Path (Split-Path $copy -Parent) -Force | Out-Null
    Copy-Item -LiteralPath (Join-Path $repo $entry.Key) -Destination $copy
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $copy).Hash -ne $entry.Value) {
        throw "Unexpected companion source $($entry.Key)"
    }
}
$probe = Join-Path $build 'experiments/pen-contextual-rules'
# The private CRP World and its methods are available to child modules only.
# Build a parallel binary with the unchanged checker prefix and a new driver.
# The identity computation still reads the original, unedited main.rs.
$crp = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $probe 'src/main.rs')
$entryPoint = $crp.IndexOf('fn run(out: &Path)')
if ($entryPoint -le 0) { throw 'CRP-1 entry point missing' }
$driver = $crp.Substring(0, $entryPoint) + "mod $probeName; fn main() -> Result<(), String> { ${probeName}::dispatch() }"
$encoding = [Text.UTF8Encoding]::new($false)
[IO.File]::WriteAllText((Join-Path $probe 'src/driver.rs'), $driver, $encoding)
Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$probeName.rs") -Destination (Join-Path $probe "src/$probeName.rs")
[IO.File]::AppendAllText((Join-Path $probe 'Cargo.toml'), "`n[[bin]]`nname = '$probeName'`npath = 'src/driver.rs'`n", $encoding)

# Give Cargo a private cache. Copy just the locked crates and their
# sparse-index records, never credentials, hooks or user configuration.
$cargoHome = if ($env:CARGO_HOME) { $env:CARGO_HOME } else { Join-Path $HOME '.cargo' }
$cached = 'index.crates.io-1949cf8c6b5b557f'
$sourceRegistry = Join-Path $cargoHome 'registry'
$localRegistry = Join-Path $build 'cargo/registry'
$index = 'index/' + $cached
$cache = 'cache/' + $cached
New-Item -ItemType Directory -Path (Join-Path $localRegistry $cache), (Join-Path $localRegistry $index) | Out-Null
Copy-Item -LiteralPath (Join-Path $sourceRegistry "$index/config.json") -Destination (Join-Path $localRegistry $index)
$lockText = Get-Content -Raw -LiteralPath (Join-Path $probe 'Cargo.lock')
foreach ($match in [regex]::Matches($lockText,'(?m)^name = "([\w-]+)"\r?\nversion = "([^"]+)"\r?\nsource = "registry\+https://github.com/rust-lang/crates.io-index"')) {
    $name = $match.Groups[1].Value
    $filename = $name + '-' + $match.Groups[2].Value + '.crate'
    $prefix = if ($name.Length -le 2) { [string]$name.Length } elseif ($name.Length -eq 3) { "3/$($name[0])" } else { $name.Substring(0,2) + '/' + $name.Substring(2,2) }
    $relative = "$index/.cache/$prefix/$name"
    $dest = Join-Path $localRegistry $relative
    New-Item -ItemType Directory -Path (Split-Path $dest -Parent) -Force | Out-Null
    Copy-Item -LiteralPath (Join-Path $sourceRegistry $relative) -Destination $dest
    Copy-Item -LiteralPath (Join-Path $sourceRegistry "$cache/$filename") -Destination (Join-Path $localRegistry $cache)
}
New-Item -ItemType Directory -Path (Join-Path $build 'tmp') | Out-Null

$save = @{}
foreach ($key in @('CARGO_HOME','TEMP','TMP','CARGO_PROFILE_DEV_OPT_LEVEL','CARGO_PROFILE_DEV_DEBUG','CARGO_INCREMENTAL')) {
    $save[$key] = [Environment]::GetEnvironmentVariable($key, 'Process')
}
Push-Location $build
try {
    $env:CARGO_HOME = Join-Path $build 'cargo'
    $env:TEMP = Join-Path $build 'tmp'
    $env:TMP = $env:TEMP
    $env:CARGO_PROFILE_DEV_OPT_LEVEL = '0'
    $env:CARGO_PROFILE_DEV_DEBUG = '0'
    $env:CARGO_INCREMENTAL = '0'
    if ($Point -or $Suffix -or $Image -or $Routes) {
        cargo +1.88.0 run --quiet --offline --locked --manifest-path experiments/pen-contextual-rules/Cargo.toml --target-dir target --bin $probeName
        if ($LASTEXITCODE -ne 0) { throw "Probe failed at $probeName" }
        $boundary = Join-Path $build "$probeName-boundary.json"
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $boundary).Hash -ne 'CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A') {
            throw 'Unexpected four-grant CRP-1 boundary'
        }
        $report = Join-Path $build "$probeName.json"
        if ($Routes) {
            if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne 'E3CDF00FE3AB35425F2CB3F3B8E774BAD7CCC5CAD19FD5F00F81E3EEE701DDDF') {
                throw 'Unexpected route receipt'
            }
            Write-Output "Verified dependent transport routes against $commit. Receipt at $report"
            return
        }
        if ($Image) {
            if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne 'CCC0A45153B14D54576F6DB3B8379C97B4713C94C916444F9C2F935E603AF3F3') {
                throw 'Unexpected image receipt'
            }
            Write-Output "Verified contextual images against $commit. Receipt at $report"
            return
        }
        if ($Suffix) {
            if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne '6C85479074986CD62C46F7F347E0E623D6E1BF748BACEB37182A1E43DC71048B') {
                throw 'Unexpected dependent input receipt'
            }
            Write-Output "Verified dependent input clients against $commit. Receipt at $report"
            return
        }
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne 'DBAE4C36E675CC75D7BA1D338C7FB996D969C3B7412AF4E958F348068CD22FCB') {
            throw 'Unexpected open Unit receipt'
        }
        Write-Output "Verified open Unit clients against $commit. Receipt at $report"
        return
    }
    foreach ($stage in @('issue','request','receive','compare')) {
        cargo +1.88.0 run --quiet --offline --locked --manifest-path experiments/pen-contextual-rules/Cargo.toml --target-dir target --bin $probeName -- $stage
        if ($LASTEXITCODE -ne 0) { throw "$probeName stage failed at $stage" }
        if ($Choice) {
            if ($stage -eq 'issue') {
                if ((Get-FileHash -Algorithm SHA256 -LiteralPath 'choice-boundary.json').Hash -ne 'CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A') {
                    throw 'Unexpected four-grant CRP-1 boundary'
                }
                if ((Get-FileHash -Algorithm SHA256 -LiteralPath 'choice-commitments.json').Hash -ne 'E82EF1502E735E9DD6ADCAE957EB309548E464AEA964092B8CCDA2BCC74E31E1') {
                    throw 'The two earlier client substitutions changed'
                }
            }
            continue
        }
        if ($stage -eq 'issue') {
            $wire = Join-Path $build 'boundary.json'
            if ((Get-FileHash -Algorithm SHA256 -LiteralPath $wire).Hash -ne '9DC3F1EE7344995233CCA659BBE3393D3314D84C20A7180064B5C2D976381254') {
                throw 'Wire differs from the archived CRP-1 state before Functions'
            }
            # This separate client premise fixes b0 in the existing
            # public context. It gives the receiver no new module.
            $prior = Join-Path $build 'premise.json'
            if ((Get-FileHash -Algorithm SHA256 -LiteralPath $prior).Hash -ne 'E57B339727BA0B3F3062DA74E1C2A871008B9F3BD14F22F16B8700FF093E3D5B') {
                throw 'Fixed contextual premise changed'
            }
        }
    }
    if ($Choice) {
        $report = Join-Path $build 'choice.json'
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne '0B0ACC792170571F3D5BE2C4481A891DFD378CB1A9C69DC483F6C0080135DF66') {
            throw 'Unexpected projection receipt'
        }
        Write-Output "Verified projection commitments against $commit. Receipt at $report"
        return
    }
    $report = Join-Path $build 'handoff.json'
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne 'DD7B6F1575E1A3103B45C5FEB9B8EA3F0147F95C3946AA20C0D01B0B21802EB3') {
        throw 'Unexpected handoff receipt'
    }
    Write-Output "Verified CRP-1 handoff against $commit. Receipt at $report"
} finally {
    Pop-Location
    foreach ($key in $save.Keys) { [Environment]::SetEnvironmentVariable($key, $save[$key], 'Process') }
}
