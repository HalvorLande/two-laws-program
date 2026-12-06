# Machine-Checked Agda Proofs (`LawV2`)

This directory contains the 13 self-contained production Agda modules backing **Paper 1** (*Constructive Idealism and the $M_{10}$ Horizon*).

- **Compiler tested:** Agda `2.8.0`
- **Pragma on every module:** `{-# OPTIONS --safe --without-K #-}`
- **Postulates:** **0**
- **External library dependencies:** **None** (uses only `Agda.Builtin.*`, `Agda.Primitive`, and sibling `LawV2.*` modules; no `agda-stdlib` required).

> **Fail-closed authority note:** The provisional probe `H3Compatibility.agda` (`ORACLE_ONLY_PROVISIONAL`) is intentionally excluded from this release. Only the 13 verified production `LawV2` modules are included. As documented in Paper 1 and in `SelfContainmentGenerativity.agda`, these modules establish the Split Theorem, exact contextual/cubical/modal/jet/fiberwise-transport debt structure, and the $M_{10}$ stage-genericity boundary without overclaiming an already-closed global Law 1 activation rule.

## Module Map

| Module | Core Formal Content |
|---|---|
| `SelfContainmentGenerativity.agda` | **Split Theorem** separating CL5-active self-containment debts ($\gamma > 0$) from sterile local $C_{\mathrm{iface}}$-only discharges ($\gamma = 0$), sharpness countermodel for quotient compatibility, and all four $(\nu, \gamma)$ quadrants |
| `CapabilityCarrierAndQuotient.agda` | Capability carriers, quotients, and invariant capacity accounting |
| `ContextualInternalizationAndCensus.agda` | Contextual internalization profile (`compile-CI-profile`) and universal equation port taxonomy |
| `DiagonalInternalizationV2.agda` | Diagonal / equality internalization obligations under constitutive profiles |
| `KanAndUnivalenceInternalizationV3.agda` | Open-box Kan composition and equivalence/univalence internalization obligations |
| `ModalInternalizationV4.agda` | Cohesion / modal operator internalization obligations |
| `DifferentialJetInternalizationV5.agda` | Differential jet modality internalization obligations |
| `FiberTransportDebtV6.agda` | **$M_{10}$ Holonomy Wall:** fiberwise horizontal transport debt beyond the jet tower and Def. A.8(2) stage-genericity boundary |
| `GenericSubstitutionNaturality.agda` | Substitution naturality for generic stage interfaces |
| `IndexedInterfaceClassifier.agda` | Indexed interface classification across structural stages |
| `ResponseCompleteness.agda` | Demand-response completeness conditions for debt discharge |
| `TranscriptParityAndBootstrap.agda` | Transcript parity and bootstrap coherence checks |
| `WeakeningMarginalProvenance.agda` | Provenance-honest marginal accounting under weakening |

## Verification

From inside `proofs/agda/`:

```bash
# Unix / macOS
for f in LawV2/*.agda; do agda "$f"; done

# Windows PowerShell
Get-ChildItem LawV2\*.agda | Sort-Object Name | ForEach-Object { agda $_.FullName; if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE } }
```

Or from the repository root:

```bash
python verify_all.py --agda
```
