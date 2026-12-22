# Machine-checked Agda proofs for Paper 1

The production suite in [`LawV2`](LawV2/) contains 13 self-contained modules for **Paper 1** (*Constructive Idealism and the $M_{10}$ Horizon*). The following specifications apply to that suite.

- **Compiler tested:** Agda `2.8.0`
- **Pragma on every module:** `{-# OPTIONS --safe --without-K #-}`
- **Postulates:** **0**
- **External library dependencies:** **None** (uses only `Agda.Builtin.*`, `Agda.Primitive`, and sibling `LawV2.*` modules; no `agda-stdlib` required).

The provisional probe `H3Compatibility.agda` (`ORACLE_ONLY_PROVISIONAL`) remains excluded. The production suite proves the Split Theorem and checks debt compilers conditional on their supplied inputs. A global activation rule remains open.

The [representation and minimality proofs](SelectionDepth/README.md#representation-and-minimality) support Paper 0 §4. Six modules use Agda built-ins and sibling modules with `--safe --without-K`. They cover finite record tests, the lower bound, history reconstruction, two classifications of reports and the effect of independently observable eligibility.

The [research log for Papers 1–5](../../verification/finite_reports/README.md) gives the first six application checks. Two use the four-state interface in Wall1. Four apply the record criterion to probability, local certification, deterministic memory and choice. The [Wall 1 continuation note](Wall1/Continuation.md) covers seven further modules on inverse use, source inspection, late substitution and storage.

[Receiver access after erasure](Wall1/ReceiverCost.md) links fourteen safe modules on marked equations, separating substitutions, minimum calls to an opaque operation, higher-order receipts and recovery with one local argument.

[Evidence after substitution](Wall1/EvidenceHandoff.md) links eleven safe modules on fixed requests, directed transfers, the passage from separate solutions to one program and the cost of keeping the original witness.

[How many replies can one request have?](Wall1/EndpointCapacity.md) links eleven safe modules on the fixed-index comparison, the exact finite family, the two-operation obstruction and the effect of functions.

[What must survive a change of context?](Wall1/Retention.md) links fifteen safe modules on independent references, sharp record bounds, positive equations and synthesis of Unit expressions for replay.

[What does the founding computation actually require?](Wall1/PositiveUse.md) links sixteen new safe modules and the revised mixed equation analysis. The decoder recovers the input even when the section may vary. The new observer theorem classifies which pairs one directed question can distinguish.

[Which calls need a section?](Wall1/Consumer.md) links seven safe proofs. A decision procedure checks access to normal results by application. A model supports full products over Unit while excluding an object for arbitrary tree endomaps. The symmetry theorem classifies invertible substitutions in homogeneous Unit syntax.

[Which program was selected?](Wall1/Branches.md) links fourteen safe modules. [BranchOpaque](Wall1/BranchOpaque.agda) proves the least call count and binary capacity needed to return a chosen answer at an opaque family. [BranchHead](Wall1/BranchHead.agda) treats a bare family and its lambda expansion separately. A fixed direct evaluator with Unit-valued auxiliary operations cannot switch between these presentations. [BranchGround](Wall1/BranchGround.agda) tests earlier Unit and evidence fields under a common substitution.

[What survives authenticated replay?](Wall1/Specialize.md) links fifteen safe modules. [SpecializeReplay](Wall1/SpecializeReplay.agda) reconstructs the normalized inputs of outer Unit steps from their endpoints and reduces acceptance to individual rechecks. [SpecializeFiber](Wall1/SpecializeFiber.agda) counts all earlier normalized starts at a fixed opaque type. [SpecializeMemory](Wall1/SpecializeMemory.agda) gives the exact extra capacity for a later dependent lambda. [SpecializeSupport](Wall1/SpecializeSupport.agda) classifies permission tests relative to a shared public state.

[One commitment, two clients](Wall1/Fork.md) links fifteen safe modules. [Recovery](Wall1/ForkRecovery.agda) establishes the least record for the second assignment given the first answer. [Kernel classification](Wall1/ForkKernels.agda) reduces inclusion of all stock comparisons on the two source variables to one test in the tree family. At every depth $k$ there are $2^k$ assignments with equal comparison relations, a common method type and no substitutions between distinct members. A [single equation at a fresh variable](Wall1/ForkExtension.agda) characterizes when a decoder can extend to the generic query.

[Generic access](Wall1/Generic.md) links fifteen safe modules. [One section](Wall1/GenericCallPaths.agda) gives two ways to reach the same open type. [A reader of the delivered application](Wall1/GenericService.agda) can commute with all further substitutions and still have no generic extension. [Two normal types](Wall1/GenericObservation.agda) recover exactly the edits preserving the point when the first tree is live. [One additional generic pair](Wall1/GenericPair.agda) restricts the change to identity or freezing. [An exact lower bound](Wall1/GenericCost.agda) shows how many distinct answers a single result type can hide.

[Authenticated transport](Wall1/Transport.md) links seventeen safe modules. [Directed replay](Wall1/TransportGraph.agda) at a closed tree costs height plus one. With small functions, [testing the original sections](Wall1/TransportCanonical.agda) identifies natural transport up to predicate comparison. [Confluence](Wall1/TransportJoin.agda) gives an exact decision on open trees with the Unit equation admitted. The [generic application](Wall1/TransportExtension.agda) and [two-type](Wall1/TransportObservation.agda) requirements both have new exact criteria in this stronger conversion.

[Substitution and open results](Wall1/Substitution.md) adds nine safe modules on the original client, local substitution rules, exact record minima, neutral Unit computations and the limits of internal evaluation.

The [SelectionDepth formal note](SelectionDepth/README.md) also connects Paper 0 to the LMCS depth theorem. It checks when a binary comparison forces a choice of origin, when finite histories stabilize, and how closed comparisons can require three old layers. Three Cubical Agda modules use `cubical-0.9` for the univalence and equivalence arguments. [Third.agda](SelectionDepth/Third.agda) uses `--safe --without-K` and built-ins only.

The [Wall 1 research note and 472 modules](Wall1/README.md) cover the two-regime implementation of selection, essential use, both adjoints to reindexing and the fixed-jet payment contract. [When does actualization owe a path?](Wall1/Paths.md) gives the dependent substitution test and two classifications of a repeatable event. [Commitment and public resistance](Wall1/Commitment.md) tests the interaction of irreversible updates and reversible transport. [Reconciliation](Wall1/Reconciliation.md) proves when one overlap forces inequivalent comparisons. [Occlusion](Wall1/Occlusion.md) identifies the public guarantees that can force their admission. [Sealing](Wall1/Sealing.md) distinguishes cumulative equations from persistent access to a fixed observation. [Independent extension](Wall1/Amalgamation.md) constructs joint contexts and tests when a private program can run after a promise. [Delivery](Wall1/Delivery.md) derives a two-position transfer from substitution-uniform recovery and tests the obstruction from a third commitment. [Receiver access](Wall1/Receiver.md) locates the executable reader of the dependent computation and proves when an old answer must occupy a specific position. [Comparison action](Wall1/Action.md) derives an identity-function test, studies which old answers it can distinguish and checks the limits of the authenticated rule. [Composition](Wall1/Composition.md) tests when independently verified premises share the right to specialize a dependent client. [Delayed use](Wall1/Handoff.md) proves when a prior commitment can be reconstructed after retirement and when a single public type represents a family of responses. [Independence](Wall1/Independence.md) exhibits indefinite growth under the two laws with bounded local verification and unbounded total memory. [Delayed application](Wall1/Behave.md) classifies admitted calls and characterizes the role of repeated names. [Representatives inside dependent programs](Wall1/Represent.md) prove the mixed substitution theorem and give an exact positive test for common reducts. [Indexed projection](Wall1/Project.md) separates a natural first observation from a total old-term operation and proves conservativity on two certified classes. [Function-valued motives](Wall1/FunIndex.md) preserve the answer bound for small dependent functions and pairs in the original context. One additional free Unit index permits open word encodings with no internal letter decoder. [Transport and readout](Wall1/Readout.md) proves that the registered computation cannot supply the missing readout in the first-order fragment and counts exactly $n+2$ payload answers. [Joint selector tests](Wall1/Coverage.md) give the exact finite panel criterion, the sharp height of a missed tree and the separate obstruction at a partial motive. [Public reconstruction](Wall1/Reflection.md) characterizes when a checked backend assignment has a typed public presentation for every fully supplied use. [Return from a free argument](Wall1/Return.md) separates two directed comparisons and classifies the tree requests forcing return. [Open Unit comparisons](Wall1/Point.md) tests the two proposed equations and gives a criterion for returning independent inputs to the point. [Dependent inputs](Wall1/Suffix.md) separates the preservation of independent evidence, extending a point client and representing its program. [Projection choice](Wall1/Choice.md) identifies the minimal record for two structural programs and when preparing their shared evaluator goes beyond the existing responses. [Images of substitutions](Wall1/Image.md) proves when normalized records can use an existing context and characterizes the generic Unit section by its one remaining dependent call. [Computation routes](Wall1/Routes.md) compares two verified transport orders, their instance histories and the extra conditions for coherence. [Reverse transport](Wall1/Reverse.md) tests whether forward composition supplies an inverse and checks both round trips with an arrow predicate. [Multi-site client origin](Wall1/Origin.md) tests independent handoffs, alternative implementations and when later observations distinguish alignments. [Retention and open selection](Wall1/Retain.md) tests the archived pair and proves when a new command exposes an earlier symmetry. [Covariant integration](Wall1/Covariant.md) proves the stabilizer criterion and tests founding selection and contextual internalization. [Opaque access](Wall1/Opaque.md) proves which observations are possible for a uniform receiver. Twenty-three of the research modules require `cubical-0.9`. The [full replay instructions](../../verification/paper1_two_regimes/README.md) include optional checks against the companion calculus, an archived seal and the native open-input checker.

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
