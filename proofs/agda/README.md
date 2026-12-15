# Machine-checked Agda proofs for Paper 1

The production suite in [`LawV2`](LawV2/) contains 13 self-contained modules for **Paper 1** (*Constructive Idealism and the $M_{10}$ Horizon*). The following specifications apply to that suite.

- **Compiler tested:** Agda `2.8.0`
- **Pragma on every module:** `{-# OPTIONS --safe --without-K #-}`
- **Postulates:** **0**
- **External library dependencies:** **None** (uses only `Agda.Builtin.*`, `Agda.Primitive`, and sibling `LawV2.*` modules; no `agda-stdlib` required).

The provisional probe `H3Compatibility.agda` (`ORACLE_ONLY_PROVISIONAL`) remains excluded. The production suite proves the Split Theorem and checks debt compilers conditional on their supplied inputs. A global activation rule remains open.

The [representation and minimality proofs](SelectionDepth/README.md#representation-and-minimality) support Paper 0 §4. Six modules use Agda built-ins and sibling modules with `--safe --without-K`. They cover finite record tests, the lower bound, history reconstruction, two classifications of reports and the effect of independently observable eligibility.

The [SelectionDepth formal note](SelectionDepth/README.md) also connects Paper 0 to the LMCS depth theorem. It checks when a binary comparison forces a choice of origin, when finite histories stabilize, and how closed comparisons can require three old layers. Three Cubical Agda modules use `cubical-0.9` for the univalence and equivalence arguments. [Third.agda](SelectionDepth/Third.agda) uses `--safe --without-K` and built-ins only.

The [Wall 1 research note and 127 modules](Wall1/README.md) cover the two-regime implementation of selection, essential use, both adjoints to reindexing and the fixed-jet payment contract. [When does actualization owe a path?](Wall1/Paths.md) gives the dependent substitution test and two classifications of a repeatable event. [Commitment and public resistance](Wall1/Commitment.md) tests the interaction of irreversible updates and reversible transport. [Reconciliation](Wall1/Reconciliation.md) proves when one overlap forces inequivalent comparisons. [Occlusion](Wall1/Occlusion.md) identifies the public guarantees that can force their admission. [Sealing](Wall1/Sealing.md) distinguishes cumulative equations from persistent access to a fixed observation. [Independent extension](Wall1/Amalgamation.md) constructs joint contexts and tests when a private program can run after a promise. [Delivery](Wall1/Delivery.md) derives a two-position transfer from substitution-uniform recovery and tests the obstruction from a third commitment. [Receiver access](Wall1/Receiver.md) locates the executable reader of the dependent computation and proves when an old answer must occupy a specific position. [Comparison action](Wall1/Action.md) derives an identity-function test, studies which old answers it can distinguish and checks the limits of the authenticated rule. [Composition](Wall1/Composition.md) tests when independently verified premises share the right to specialize a dependent client. [Delayed use](Wall1/Handoff.md) proves when a prior commitment can be reconstructed after retirement and when a single public type represents a family of responses. [Open Unit comparisons](Wall1/Point.md) tests the two proposed equations and gives a criterion for returning independent inputs to the point. [Dependent inputs](Wall1/Suffix.md) separates the preservation of independent evidence, extending a point client and representing its program. [Projection choice](Wall1/Choice.md) identifies the minimal record for two structural programs and when preparing their shared evaluator goes beyond the existing responses. [Images of substitutions](Wall1/Image.md) proves when normalized records can use an existing context and characterizes the generic Unit section by its one remaining dependent call. [Computation routes](Wall1/Routes.md) compares two verified transport orders, their instance histories and the extra conditions for coherence. [Reverse transport](Wall1/Reverse.md) tests whether forward composition supplies an inverse and checks both round trips with an arrow predicate. [Multi-site client origin](Wall1/Origin.md) tests independent handoffs, alternative implementations and when later observations distinguish alignments. [Retention and open selection](Wall1/Retain.md) tests the archived pair and proves when a new command exposes an earlier symmetry. [Covariant integration](Wall1/Covariant.md) proves the stabilizer criterion and tests founding selection and contextual internalization. [Opaque access](Wall1/Opaque.md) proves which observations are possible for a uniform receiver. Twenty-two of the research modules require `cubical-0.9`. The [full replay instructions](../../verification/paper1_two_regimes/README.md) include optional checks against the companion calculus, an archived seal and the native open-input checker.

## Production module map

| Module | Core Formal Content |
|---|---|
| `SelfContainmentGenerativity.agda` | **Split Theorem** separating CL5-active self-containment debts ($\gamma > 0$) from sterile local $C_{\mathrm{iface}}$-only discharges ($\gamma = 0$), sharpness countermodel for quotient compatibility, and all four $(\nu, \gamma)$ quadrants |
| `CapabilityCarrierAndQuotient.agda` | Capability carriers, quotients, and invariant capacity accounting |
| `ContextualInternalizationAndCensus.agda` | Contextual internalization profile (`compile-CI-profile`) and universal equation port taxonomy |
| `DiagonalInternalizationV2.agda` | Diagonal / equality internalization obligations under constitutive profiles |
| `KanAndUnivalenceInternalizationV3.agda` | Open-box Kan composition and equivalence/univalence internalization obligations |
| `ModalInternalizationV4.agda` | Cohesion / modal operator internalization obligations |
| `DifferentialJetInternalizationV5.agda` | Differential jet modality internalization obligations |
| `FiberTransportDebtV6.agda` | Conditional transport debt compiler with supplied use and non-internalization flags. [Connection.agda](Wall1/Connection.agda) specifies the indexed payment and the checks required of a public replay. |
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
