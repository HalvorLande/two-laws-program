# Replay an offline CRP-1 higher-order receipt exercise against the pinned checker.
# As in handoff.ps1, neither the original sources nor the compiler identity changes.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$probeName = 'functional'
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
New-Item -ItemType Directory -Path (Join-Path $probe 'src/functional') | Out-Null
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'unary.rs') -Destination (Join-Path $probe 'src/functional/unary.rs')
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
    cargo +1.88.0 run --quiet --offline --locked --manifest-path experiments/pen-contextual-rules/Cargo.toml --target-dir target --bin functional -- issue
    if ($LASTEXITCODE -ne 0) { throw 'Function receipt issuer failed' }
    $exe = Join-Path $build 'target/debug/functional.exe'
    if (-not (Test-Path -LiteralPath $exe)) { $exe = Join-Path $build 'target/debug/functional' }
    Push-Location (Join-Path $build 'receiver')
    try {
        & $exe receive
        if ($LASTEXITCODE -ne 0) { throw 'Function receipt application failed' }
    } finally {
        Pop-Location
    }
    & $exe check
    if ($LASTEXITCODE -ne 0) { throw 'Function receipt verification failed' }
    $receipts = @{
        'four.json' = 'CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A'
        'functional.json' = '2E64788BF2F3E653BD359780172D18B64DD96511DFCEE91946F082D20AF2B493'
        'issuer.json' = '4D27272D3B375180E731091CBEE1BE0243D850E6E6C0920738BE425E78F348A3'
        'receiver/answers.json' = '509A3301FA750D12BF77E649B76B2E708EDA04458265CB832E8A84F1EBB6D2CD'
        'receiver/expressions.json' = '75908BEC1364ED6E2B5DDFCF66646387EF07EABC0F468DCBF289CD80E10E961B'
        'receiver/five.json' = '7CD4B54919A34D9690D45A9205D83C6B83F12E23EB3EAB03057A2BA3CFD3BA0B'
    }
    foreach ($entry in $receipts.GetEnumerator()) {
        $path = Join-Path $build $entry.Key
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash -ne $entry.Value) {
            throw "Unexpected functional receipt at $path"
        }
    }
    Write-Output "Verified the higher-order receipt panel against $commit in $build"
    & $exe unary-issue
    if ($LASTEXITCODE -ne 0) { throw 'Unary receipt issue failed' }
    Push-Location (Join-Path $build 'unary')
    try {
        & $exe unary-read
        if ($LASTEXITCODE -ne 0) { throw 'Unary receipt delivery failed' }
    } finally {
        Pop-Location
    }
    & $exe unary-check
    if ($LASTEXITCODE -ne 0) { throw 'Unary receipt verification failed' }
    $unary = @{
        'unary-issuer.json' = '245445F5EA7948782F16C3F40D2DB10BE1CD9ABB13158AD31C71EBCCEFE630EB'
        'unary/answers.json' = 'B6BF2BE9BC2C8EB8BDB260A9B6A75E4372F5651B326DBC3FEC5F6020FF257E48'
        'unary/four.json' = $receipts['four.json']
        'unary/q.json' = '1560C28BD30631784DBE4BCB185FB2899674DF88FDC34DCC50EC029B43B7DD2F'
    }
    foreach ($entry in $unary.GetEnumerator()) {
        $path = Join-Path $build $entry.Key
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash -ne $entry.Value) {
            throw "Unexpected unary receipt at $path"
        }
    }
    Write-Output "Verified the four-grant unary panel in $build"
} finally {
    Pop-Location
    foreach ($key in $save.Keys) { [Environment]::SetEnvironmentVariable($key, $save[$key], 'Process') }
}
