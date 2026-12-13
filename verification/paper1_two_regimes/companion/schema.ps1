# Optional check of the three safe E-1 sources from the pinned atomic tree.
# Build in an isolated directory. The source checkout stays read-only.
param([Parameter(Mandatory=$true)][string]$Repository)
$ErrorActionPreference = 'Stop'
$tree = 'f29f95bde3e78140250ee395b5f5ab5bdc79bd74'
$source = (Resolve-Path -LiteralPath $Repository).Path
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$build = Join-Path $root ('_build/paper1/schema-' + [guid]::NewGuid().ToString('N'))
New-Item -Path $build -ItemType Directory | Out-Null
$zip = Join-Path $build 'schema.zip'
git -C $source archive --format=zip --output=$zip $tree Schema2.agda KernelBridge.agda CountingLemmas.agda
if ($LASTEXITCODE -ne 0) { throw "Archived Schema2 sources unavailable in tree $tree in $source" }
$lib = Join-Path $build 'agda'
Expand-Archive -LiteralPath $zip -DestinationPath $lib
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'SchemaAmalgamation.agda') -Destination $build
Push-Location $build
try {
    agda --transliterate --no-default-libraries -i . -i agda SchemaAmalgamation.agda
    if ($LASTEXITCODE -ne 0) { throw 'Schema2 amalgamation proof failed' }
    Write-Output "Verified SchemaAmalgamation.agda against atomic agda tree $tree"
} finally {
    Pop-Location
}
