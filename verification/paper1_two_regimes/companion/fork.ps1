# Replay a shared Unit commitment and RCS-1 records against the pinned checker.
# As in handoff.ps1, neither the original sources nor the compiler identity changes.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$probeName = 'fork'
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
    'docs/open_s0/pen_replacement_sharing/result.json' = 'A6D20B71D3DD8E8BA9686D0E708BE986C03A3ABDCC4484AB2B1B427D5ADA0E31'
    'experiments/pen-replacement-sharing/Cargo.toml' = 'A5358EC53A728D686E791CC3AE6EE4D49BA91E41109C1B03DD58E0F04F010462'
    'experiments/pen-replacement-sharing/Cargo.lock' = 'F4BDE6800576F3D01789BDDD911F828B8DD6F6162DB25B77EC6EBDD35B5573CD'
    'experiments/pen-replacement-sharing/src/main.rs' = '6A1EFAEFD04946036D12FE08FB3F7237C8535043040BA75EA451B9D7691C397C'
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
$probe = Join-Path $build 'experiments/pen-replacement-sharing'
# Use the complete RCS-1 interpreter and replace only its main driver.
$rcs = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $probe 'src/main.rs')
$entryPoint = $rcs.IndexOf('fn main() -> Result<(), String>')
if ($entryPoint -le 0) { throw 'RCS-1 entry point missing' }
$driver = $rcs.Substring(0, $entryPoint) + "mod $probeName; fn main() -> Result<(), String> { ${probeName}::dispatch() }"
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
    cargo +1.88.0 run --quiet --offline --locked --manifest-path experiments/pen-replacement-sharing/Cargo.toml --target-dir target --bin fork -- issue
    if ($LASTEXITCODE -ne 0) { throw 'Fork issuer failed' }
    $exe = Join-Path $build 'target/debug/fork.exe'
    if (-not (Test-Path -LiteralPath $exe)) { $exe = Join-Path $build 'target/debug/fork' }
    foreach ($map in @('constant','dependent','opaque')) {
        & $exe image $map
        if ($LASTEXITCODE -ne 0) { throw "Fork image failed at $map" }
    }
    & $exe replay
    if ($LASTEXITCODE -ne 0) { throw 'Fork replay failed' }
    $checks = @{
        'fork-wire.json' = '8C821E8BDA2FF496613DC84B5D96923F0E261085E36B538563A308DABD8C0AE6'
        'constant.json' = '7227E3FA99FD66B99F406B743BB769D8077108F1466FB9024D3D0F2C43278D9D'
        'dependent.json' = '726D91F6133E841CBE4F11BD5BCCDD82711F61D1EDDF2A1BD74900A336B473CC'
        'opaque.json' = 'C74C23E26DD707D10575765637EE3686A57EA9A148AE0E9849473B791AE810F0'
        'fork.json' = '4B73D49B3C99802531038A2E6076C6CAE98C8C882C7F058C41B7ED821165184D'
        'spines.json' = 'A900E2C89C40F48115B64AAFED6C8E5417BE93165252923E8EBAD36B26826B34'
        'alias.json' = '43BAA92B656BF9CC32175FBC99F57100267878569010539358900B748910B845'
    }
    foreach ($entry in $checks.GetEnumerator()) {
        $path = Join-Path $build $entry.Key
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash -ne $entry.Value) {
            throw "Unexpected fork data at $path"
        }
    }
    Write-Output "Verified all seven outputs including RCS-1 shared references, depth-four spines and open queries against $commit in $build"
} finally {
    Pop-Location
    foreach ($key in $save.Keys) { [Environment]::SetEnvironmentVariable($key, $save[$key], 'Process') }
}
