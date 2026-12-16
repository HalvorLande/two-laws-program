# Replay the B3 Use/Compute comparison before and after GF2 against the pinned checker.
# As in handoff.ps1, the original sources and compiler identity stay unchanged.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$probeName = 'positive'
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
    cargo +1.88.0 build --quiet --offline --locked --manifest-path experiments/pen-contextual-rules/Cargo.toml --target-dir target --bin positive
    if ($LASTEXITCODE -ne 0) { throw 'Native probe compilation failed' }
    $exe = Join-Path $build 'target/debug/positive.exe'
    if (-not (Test-Path -LiteralPath $exe)) { $exe = Join-Path $build 'target/debug/positive' }
    & $exe basis
    if ($LASTEXITCODE -ne 0) { throw 'B3 probe failed' }
    & $exe generated
    if ($LASTEXITCODE -ne 0) { throw 'GF2 probe failed' }
    $expected = @{
        'basis.json' = '4A77A343C317ABB09DFF9CFD49A712E12EC37AC4ABDCFD81BD323DA23A90351A'
        'generated.json' = '5303C1AF1DEE4B9CA98AE48F3F026190D0FAB8B54DA5DF597B43AB45C6E0C0C2'
    }
    foreach ($entry in $expected.GetEnumerator()) {
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $entry.Key).Hash -ne $entry.Value) {
            throw "Unexpected positive probe result in $($entry.Key)"
        }
    }
    Write-Output "Verified both records against $commit in $build"
} finally {
    Pop-Location
    foreach ($key in $save.Keys) { [Environment]::SetEnvironmentVariable($key, $save[$key], 'Process') }
}
