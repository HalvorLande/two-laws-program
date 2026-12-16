# Run from any directory with Node.js, Agda and cubical-0.9 available.
param([string]$Source, [string]$SealReceipt, [string]$CoherenceDepth, [string]$Atomic, [string]$OpenSeeds)
$ErrorActionPreference = 'Stop'
if ($Source) {
    $path = (Resolve-Path -LiteralPath $Source).Path
    if ((Get-FileHash -LiteralPath $path -Algorithm SHA256).Hash -ne
        '18E02EC41F1670E90086F0472CD7274251A1756187C91F261097E9651E95D6BA') { throw 'Source receipt changed' }
    $wire = Get-Content -Raw -LiteralPath $path | ConvertFrom-Json
    $acts = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'b3.json') | ConvertFrom-Json
    if ($wire.actual_frame_count -ne 1 -or $acts.Count -ne 3 -or
        $wire.frame.source_declarations.Count -ne 2 -or $wire.frame.introductions.Count -ne 1 -or
        $wire.code.universe_level -ne $acts[0].sort -or $wire.code.constructors.Count -ne 1 -or
        $wire.code.constructors[0].arguments.Count -ne $acts[2].arguments.Count) { throw 'Boundary mismatch' }
    Write-Output "Checked archived source $($wire.boundary)"
    node (Join-Path $PSScriptRoot 'choice-source.mjs') $path
    if ($LASTEXITCODE -ne 0) { throw 'Archived Use and Compute inventory mismatch' }
}
if ($SealReceipt) {
    node (Join-Path $PSScriptRoot 'sealing.mjs') (Resolve-Path -LiteralPath $SealReceipt).Path
    if ($LASTEXITCODE -ne 0) { throw 'Archived H3/H4 seal check failed' }
}
if ($CoherenceDepth) {
    & (Join-Path $PSScriptRoot 'companion/check.ps1') -Repository $CoherenceDepth
}
if ($Atomic) {
    node (Join-Path $PSScriptRoot 'retain-archive.mjs') $Atomic
    if ($LASTEXITCODE -ne 0) { throw 'V22 retention check failed' }
    & (Join-Path $PSScriptRoot 'companion/schema.ps1') -Repository $Atomic
}
if ($OpenSeeds) {
    & (Join-Path $PSScriptRoot 'companion/mixed.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/open-seeds.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/open-seeds.ps1') -Repository $OpenSeeds -Receiver
    & (Join-Path $PSScriptRoot 'companion/open-seeds.ps1') -Repository $OpenSeeds -Action
    & (Join-Path $PSScriptRoot 'companion/open-seeds.ps1') -Repository $OpenSeeds -Composition
    & (Join-Path $PSScriptRoot 'companion/handoff.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/handoff.ps1') -Repository $OpenSeeds -Point
    & (Join-Path $PSScriptRoot 'companion/handoff.ps1') -Repository $OpenSeeds -Suffix
    & (Join-Path $PSScriptRoot 'companion/handoff.ps1') -Repository $OpenSeeds -Choice
    & (Join-Path $PSScriptRoot 'companion/handoff.ps1') -Repository $OpenSeeds -Image
    & (Join-Path $PSScriptRoot 'companion/handoff.ps1') -Repository $OpenSeeds -Routes
    & (Join-Path $PSScriptRoot 'companion/selector.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/downstream.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/functional.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/link.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/observe.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/retention.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/positive.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/consumer.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/branches.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/specialize.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/fork.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/generic.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/transport.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/point-return.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/reflect.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/coverage.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/readout.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/fun-index.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/project.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/represent.ps1') -Repository $OpenSeeds
    & (Join-Path $PSScriptRoot 'companion/behave.ps1') -Repository $OpenSeeds
}
Push-Location (Join-Path $PSScriptRoot '../..')
try {
    node --version
    node --test verification/paper1_two_regimes/test.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Independent audit failed' }
    node verification/paper1_two_regimes/run.mjs --emit
    if ($LASTEXITCODE -ne 0) { throw 'Census mismatch' }
    node verification/paper1_two_regimes/comparisons.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Comparison diagnostic failed' }
    node verification/paper1_two_regimes/resistance.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Resistance diagnostic failed' }
    node verification/paper1_two_regimes/reconciliation.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Reconciliation diagnostic failed' }
    node verification/paper1_two_regimes/occlusion.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Occlusion diagnostic failed' }
    node verification/paper1_two_regimes/amalgamation.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Amalgamation diagnostic failed' }
    node verification/paper1_two_regimes/delivery.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Delivery diagnostic failed' }
    node verification/paper1_two_regimes/receiver.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Receiver diagnostic failed' }
    node verification/paper1_two_regimes/action.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Comparison action diagnostic failed' }
    node verification/paper1_two_regimes/composition.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Composition diagnostic failed' }
    node verification/paper1_two_regimes/handoff.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Delayed-use diagnostic failed' }
    node verification/paper1_two_regimes/point.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Open Unit diagnostic failed' }
    node verification/paper1_two_regimes/suffix.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Dependent input diagnostic failed' }
    node verification/paper1_two_regimes/choice.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Projection choice diagnostic failed' }
    node verification/paper1_two_regimes/image.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Substitution image diagnostic failed' }
    node verification/paper1_two_regimes/routes.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Transport route diagnostic failed' }
    node verification/paper1_two_regimes/origin.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Client origin diagnostic failed' }
    node verification/paper1_two_regimes/retain.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Retention and open selection diagnostic failed' }
    node verification/paper1_two_regimes/covariant.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Covariant integration and founding selection diagnostic failed' }
    agda --version
    $files = Get-ChildItem -File -Path 'proofs/agda/LawV2/*.agda','proofs/agda/Wall1/*.agda'
    foreach ($file in $files) {
        if (Select-String -Path $file.FullName -Pattern 'OPTIONS.*--cubical(\s|$)' -Quiet) {
            agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda $file.FullName
        } else {
            agda --transliterate --no-libraries -i proofs/agda $file.FullName
        }
        if ($LASTEXITCODE -ne 0) { throw "Failed $($file.Name)" }
        Write-Output "PASS $($file.Name)"
    }
    agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda -i _build/paper1 _build/paper1/Replay.agda
    if ($LASTEXITCODE -ne 0) { throw 'Generated proof failed' }
    Write-Output "Verified $($files.Count) modules and generated Replay.agda"
} finally {
    Pop-Location
}
