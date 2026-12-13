# Use only the LambdaUnit sources from the same revision as the native probe.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$tree = '0f6274c475f2e5f5f6f447310f4135b68f67a991'
$source = (Resolve-Path -LiteralPath $Repository).Path
$base = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$build = Join-Path $base ('_build/paper1/typed-' + [guid]::NewGuid().ToString('N').Substring(0,12))
New-Item -Path $build -ItemType Directory | Out-Null
$tar = Join-Path $build 'src.tar'
git -C $source archive --format=tar --output=$tar $tree -- LawV2/LambdaUnit
if ($LASTEXITCODE -ne 0) { throw 'Could not archive pinned LambdaUnit tree' }
tar -xf $tar -C $build
if ($LASTEXITCODE -ne 0) { throw 'Could not extract pinned LambdaUnit tree' }
Push-Location $build
try {
    foreach ($module in @('CompositionBridge.agda','CompositionClient.agda','CompositionDependent.agda','CompositionLocal.agda','HandoffClient.agda','RoutesClient.agda','ReverseClient.agda','OriginClient.agda')) {
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot $module) -Destination $build
        agda --transliterate --no-libraries -i . --warning=error $module
        if ($LASTEXITCODE -ne 0) { throw "Mixed typing proof failed in $module" }
        Write-Output "Verified $module against atomic agda tree $tree"
    }
} finally {
    Pop-Location
}
