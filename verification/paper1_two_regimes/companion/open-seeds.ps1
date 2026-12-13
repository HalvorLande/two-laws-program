# Optional native probe of B3 and the opt-in UPA-1 beta/transport checker.
# Expects Rust 1.88.0, Agda 2.8.0, Git, tar, and the locked crates cached
# locally. Only read from the companion checkout. All builds and receipts
# go into one new directory under this project's ignored build tree.
[CmdletBinding(DefaultParameterSetName='Seeds')]
param(
    [Parameter(Mandatory=$true,ParameterSetName='Seeds')]
    [Parameter(Mandatory=$true,ParameterSetName='Receiver')]
    [Parameter(Mandatory=$true,ParameterSetName='Action')]
    [Parameter(Mandatory=$true,ParameterSetName='Composition')][string]$Repository,
    [Parameter(ParameterSetName='Receiver')][switch]$Receiver,
    [Parameter(ParameterSetName='Action')][switch]$Action,
    [Parameter(ParameterSetName='Composition')][switch]$Composition
)
$ErrorActionPreference = 'Stop'
$probeName = if ($Receiver) { 'receiver' } elseif ($Action) { 'action' } elseif ($Composition) { 'composition' } else { 'open-seeds' }
$digest = @{
    'open-seeds' = '9D4B76F9135FF406D1DDDD65B8FCC4A66279A93F879C242159E32E77114CB6EA'
    'receiver'   = 'BE51B9D94CA4286D598B380B9628BC10D626C2B900859A46F8F8B360CFC812CE'
    'action'     = 'EFA4C4511A4E856A1510559A190BA1E790ED42857163B12C381E88E6F35C662A'
    'composition' = 'FA5ADD2366183FB2F49CF9B4F5FAD71BBD9FFE7D29063CFA5660B8E21A7B5179'
}
$repo = (Resolve-Path -LiteralPath $Repository).Path
$base = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$commit = '2f7145be3ce89fa282378fb5fd59014fc309363a'
$build = Join-Path $base ('_build/paper1/deliver-' + [Guid]::NewGuid().ToString('N').Substring(0,12))
Write-Output "Probe $build"
New-Item -ItemType Directory -Path $build | Out-Null
$archive = Join-Path $build 'src.tar'
git -C $repo archive --format=tar --output=$archive $commit -- .cargo/config.toml Cargo.toml Cargo.lock rust-toolchain.toml crates xtask scripts/law-v2-isolation.Cargo.lock
if ($LASTEXITCODE -ne 0) { throw 'Failed to extract pinned Rust tree' }
tar -xf $archive -C $build
if ($LASTEXITCODE -ne 0) { throw 'Failed to extract archive' }
$probe = Join-Path $build 'experiments/pen-unit-audit'
New-Item -ItemType Directory -Path (Join-Path $probe 'src') | Out-Null
$files = @{
  'Cargo.toml' = 'c7f58f2a363baa27d5ff5b1a81d5869c54e28a34a9680c498d7549ee6f28b3f3'
  'Cargo.lock' = 'd72481867a3caa0d74deed5aad657d8ae29d621739e56cbf5de561c711f52c53'
  'src/proof.rs' = 'c7bc112d1b2cc3b273eca7c2c151c2f938522d7cb3b289c2a22d13279f06c129'
}
foreach ($entry in $files.GetEnumerator()) {
    $inputFile = Join-Path $repo ('experiments/pen-unit-audit/' + $entry.Key)
    $copy = Join-Path $probe $entry.Key
    Copy-Item -LiteralPath $inputFile -Destination $copy
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $copy).Hash -ne $entry.Value) {
        throw "Unexpected UPA-1 file $($entry.Key)"
    }
}
$packet = Join-Path $probe 'package.json'
Copy-Item -LiteralPath (Join-Path $repo 'docs/open_s0/pen_unit_audit/package.json') -Destination $packet
if ((Get-FileHash -Algorithm SHA256 -LiteralPath $packet).Hash -ne 'a04d7569914eb8c4c84238e9a3f44a19b3da886e53477ce5f3bf9fe1bb692720') {
    throw 'Unexpected UPA-1 packet'
}
Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$probeName.rs") -Destination (Join-Path $probe 'src/main.rs')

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
    cargo +1.88.0 run --quiet --offline --locked --manifest-path experiments/pen-unit-audit/Cargo.toml --target-dir target
    if ($LASTEXITCODE -ne 0) { throw "$probeName probe failed" }
    $report = Join-Path $build "$probeName.json"
    if (!(Test-Path -LiteralPath $report -PathType Leaf)) { throw 'Probe report missing' }
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $report).Hash -ne $digest[$probeName]) {
        throw "$probeName replay produced a different receipt"
    }
    if ($Composition) {
        # Pass only one certificate from the saved report to a new process.
        # Keep the pinned Cargo environment for authority reconstruction.
        $proof = node -e "process.stdout.write(JSON.stringify(require('./composition.json').open.dependent))"
        if ($LASTEXITCODE -ne 0) { throw 'Could not extract guarded certificate' }
        $judgment = $proof | cargo +1.88.0 run --quiet --offline --locked --manifest-path experiments/pen-unit-audit/Cargo.toml --target-dir target -- --replay
        if ($LASTEXITCODE -ne 0) { throw 'Guarded certificate replay failed' }
        $judgment | node -e "require('node:assert/strict').deepEqual(JSON.parse(require('node:fs').readFileSync(0,'utf8')), require('./composition.json').open.dependent.request.conclusion)"
        if ($LASTEXITCODE -ne 0) { throw 'Replayed a different guarded conclusion' }
        Write-Output 'Replayed the saved dependent certificate in a fresh process.'
    }
    Write-Output "Verified B3 and UPA-1 with companion commit $commit. Receipt at $report"
} finally {
    Pop-Location
    foreach ($key in $save.Keys) { [Environment]::SetEnvironmentVariable($key, $save[$key], 'Process') }
}
