# Optional bridge to the archived Cubical Agda definitions. Work in
# a fresh build directory so Agda never writes to the source checkout.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$tree = 'b7672421fe6a9a5e0b950cc03c419d357d048bd4'
$source = (Resolve-Path -LiteralPath $Repository).Path
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$build = Join-Path $root ('_build/paper1/seal-' + [guid]::NewGuid().ToString('N'))
New-Item -Path $build -ItemType Directory | Out-Null
$zip = Join-Path $build 'agda.zip'
git -C $source archive --format=zip --output=$zip $tree
if ($LASTEXITCODE -ne 0) { throw "Archived agda tree $tree unavailable in $source" }
$lib = Join-Path $build 'agda'
Expand-Archive -LiteralPath $zip -DestinationPath $lib
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'SealingWitness.agda') -Destination $build
Push-Location $build
try {
    agda --transliterate --no-default-libraries -l cubical-0.9 -i . -i agda SealingWitness.agda
    if ($LASTEXITCODE -ne 0) { throw 'Sealing bridge failed' }
    Write-Output "Verified SealingWitness.agda against coherence-depth agda tree $tree"
} finally {
    Pop-Location
}
