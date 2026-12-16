# Concrete predicates over nested Unit uses, replayed from the archived generic call.
# As in handoff.ps1, the original sources and compiler identity stay unchanged.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$probeName = 'transport'
$repo = (Resolve-Path -LiteralPath $Repository).Path
$base = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$commit = '2f7145be3ce89fa282378fb5fd59014fc309363a'
$build = Join-Path $base ("_build/paper1/$probeName-" + [Guid]::NewGuid().ToString('N').Substring(0,12))
Write-Output "Probe $build"
New-Item -ItemType Directory -Path $build | Out-Null
$archive = Join-Path $build 'src.tar'
git -C $repo archive --format=tar --output=$archive $commit -- .cargo/config.toml Cargo.toml Cargo.lock rust-toolchain.toml crates xtask scripts/law-v2-isolation.Cargo.lock
if ($LASTEXITCODE -ne 0) { throw 'Failed to extract pinned Rust tree' }
tar -xf $archive -C $build
if ($LASTEXITCODE -ne 0) { throw 'Failed to extract archive' }
$files = @{
    'docs/open_s0/pen_unit_audit/result.json' = 'D50F43E251EBE00BB611B286F1ECE775C059D893A20A501DEDAEACAE46963662'
    'docs/open_s0/pen_unit_audit/public_state.json' = '142E5807F304D340D55EF2CD2DE6D03303EDDF9A41913954E6F1BB1C35C25DF5'
    'docs/open_s0/pen_unit_audit/package.json' = 'A04D7569914EB8C4C84238E9A3F44A19B3DA886E53477CE5F3BF9FE1BB692720'
    'docs/open_s0/pen_contextual_rules/result.json' = 'DEDB2CFA2694A6A8C466DFF773A43098DFCA6310207F378EC8754CB37A3B7111'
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
$driver = $crp.Substring(0, $entryPoint) + "#[allow(dead_code)] mod generic; fn main() -> Result<(), String> { generic::transport::dispatch() }"
$encoding = [Text.UTF8Encoding]::new($false)
[IO.File]::WriteAllText((Join-Path $probe 'src/driver.rs'), $driver, $encoding)
# Reuse generic.rs only as a driver library (archive reconstruction and typed maps).
$helpers = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $PSScriptRoot 'generic.rs')
$helpers += "`n#[path = `"transport.rs`"] pub(crate) mod transport;`n"
[IO.File]::WriteAllText((Join-Path $probe 'src/generic.rs'), $helpers, $encoding)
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
    cargo +1.88.0 build --quiet --offline --locked --manifest-path experiments/pen-contextual-rules/Cargo.toml --target-dir target --bin transport
    if ($LASTEXITCODE -ne 0) { throw 'Native probe compilation failed' }
    $exe = Join-Path $build 'target/debug/transport.exe'
    if (-not (Test-Path -LiteralPath $exe)) { $exe = Join-Path $build 'target/debug/transport' }
    & $exe issue
    if ($LASTEXITCODE -ne 0) { throw 'Issuing replay inputs failed' }
    & $exe replay
    if ($LASTEXITCODE -ne 0) { throw 'Dependent transport controls failed' }
    $expected = @{
        'source.json' = 'B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B'
        'graph.json' = '5839B69034251F2C1E1659A34864A7C15ED9BF4CD89C1BCA8E6B85130C29BE39'
        'retraction.json' = '2F9CFA921164DD9A7E22EB1740F25BCBCB98C82601B6422207ED1377E522B0AE'
    }
    foreach ($entry in $expected.GetEnumerator()) {
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $entry.Key).Hash -ne $entry.Value) {
            throw "Unexpected dependent transport output in $($entry.Key)"
        }
    }
    Write-Output "Verified all three outputs against $commit in $build"
} finally {
    Pop-Location
    foreach ($key in $save.Keys) { [Environment]::SetEnvironmentVariable($key, $save[$key], 'Process') }
}
