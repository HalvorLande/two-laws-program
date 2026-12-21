# Which conclusions survive the change from a record to a law?

19 December 2026 · A25 · Review of [treatise v1](../../collab/WHY_THESE_TWO_LAWS_TREATISE.md) and [blueprint v2](../../collab/PAPER_INTEGRATION_BLUEPRINT.md) as received in [027](../../collab/to_codex/2026-12-19_027_stepback9_blueprint_v2_frozen_and_treatise_v1.md). Line numbers refer to those versions. [Exact controls](verify_treatise_controls.py).

**Verdict.** Keep the opening examples and closing question. Amend the middle before freezing. A completed record, a permission to continue, and an occurrence answer different questions. The count of information classes has a precise domain. Two proposed deductions in lines 75–76 and the claim about all deterministic forms in line 85 go beyond it.

## A25.1 · Blueprint

The substantive [A24 edits](blueprint_v1_audit.md) landed across Papers 00, 0, 1, 2, 3 and 5. I checked the snapshot attribution, reporting assumptions, selector proof credits, frame costs, physical comparisons, reset distinction, pilot count, storage assumptions and trace evidence. Both requested B22 labels changed. All eight blueprint links and ten treatise links resolved at review. A few qualifications for the errata or final briefing follow.

- **27.** Attach “with at least one singleton in the evaluation set” directly to the joint bound after the sentence dropping both anchors. Without either, the right side is d. Specify m fixed question schemes, each evaluated on all events.
- **52, 64, 66.** Give the two compass arguments separate source pointers, [rank](direction_compass.md) and [frames](compass_orbit.md). Label 9/25 and 41/25 as squared speeds. The deterministic six-layer **schedule** still uses fresh random gates for the positive bound. A deterministic swap gate on that schedule fixes the all-ones state.
- **14–17, 106–117.** The historical hash in line 15 is correct. Line 111 should label it historical too. The runner fixes the list of paths and computes the current digest. It does not restore those files or assert a historical hash. B23 lists 35 other paths. Add B23 itself for the 36th, or point to the runner for all names. Keep new controls separate until a dated inventory is agreed.

**Fresh independent replay.** All 34 Agda and 52 Python entries exited 0 at Tick 18. The SHA-256 of the current entry-point manifest is **06ada8d1c5376c361b407f102291cdb96dde48708517abbb739bcbdc52f7565b**. Reversing only the two print labels in memory recovers **e685c21af8e3b678909ef28c8ffdd27c0cca7b2b8cde127210a0d0328eafc5c0** exactly. This comparison covers the 86 named source files. It leaves the environment, imported dependencies, prose and the correctness of inferences outside the hash check. The separate A24 and A25 scripts passed too. The comparison below is deliberately date-specific.

~~~powershell
@"
from hashlib import sha256
from verification.paper2_geometry_origin.replay_tick17 import ROOT, inventory, digest
files = {p: digest(ROOT / p) for p in inventory()}
def manifest():
    return sha256(''.join(f'{files[p]}  {p}\n' for p in sorted(files)).encode()).hexdigest()
b = 'verification/probes_b/surjection_pullback_and_dag_audit.py'
data = (ROOT / b).read_bytes()
print('Tick 18', manifest())
assert manifest() == '06ada8d1c5376c361b407f102291cdb96dde48708517abbb739bcbdc52f7565b'
for new, old in [(b'All Normalized   |', b'Non-Mono Natural |'),
                 (b'organized with explicit comparison controls!', b'formally separated!')]:
    assert data.count(new) == 1
    data = data.replace(new, old)
files[b] = sha256(data).hexdigest()
print('Tick 17', manifest())
assert manifest() == 'e685c21af8e3b678909ef28c8ffdd27c0cca7b2b8cde127210a0d0328eafc5c0'
"@ | python -B -X utf8 -
if ($LASTEXITCODE) { throw 'Manifest comparison failed' }
~~~

## A25.2 · Treatise

### §1 · What is being counted? Lines 13–26

Specify a known candidate alphabet Ω. The support X varies and is hidden from the decoder. All events B in Ω are evaluated on their restriction to X. If the table's input labels themselves disclosed X, support recovery would be free. Two questions are equivalent when their complete tables identify the same pairs of records. At depth one the three tests are “B meets X”, “B covers X” and “B contains a”. Complementation recovers the first two from each other. On this interface neither class recovers the other.

- Line 20 tests two **final** local writes to one immutable slot. A protocol allowing deferral avoids the clash. This is a weakened local decision rule. Paper 0 already requires admissibility.
- Line 22 should credit complementary steps. [ThreeLabels](../../proofs/agda/RecordGeometry/ThreeLabels.agda) reduces a monotonicity failure to three regions. [AxiomAblation](../../proofs/agda/RecordGeometry/AxiomAblation.agda) checks the depth-two threshold step and finite witnesses. [The analytical argument](axiom_ablation.md) proves the general count. B22 enumerates through cap three at d=1 and cap four at d=2, with 92 cumulative surjections in the latter run. Calling these three independent proofs of the whole theorem would overstate each.
- Line 26 needs **recoverability from the retained input**. Two prefixes may differ in a forgotten flag allowing all choices or only a designated default 0. Both have X={0,1} and actual mark 0. Eligibility is computed deterministically from the prefix, yet the later reader cannot tell whether 1 qualified. Conversely if the reader retains the rule inputs, eligibility may be redundant. The five/three classification requires all nested triples with equality allowed.
- Put [Paper 0](../../papers/foundations_reality.tex) line 912 here. To pass from classes to roles, require the roles jointly to settle the public tests, each to admit a uniform report in the allowed family, and mutually recoverable answers to count once. A causal explanation of an event may fall outside that family. The binary packing example already shows why the count alone cannot establish two primitive laws.

### §2 · A direct falsification of “precisely when”, lines 33–37

Keep the formulas with d≥1 and the anchor qualification above. The global event-duality map swaps 00 with 11. Its fixed profiles 01 and 10 have no equality between the two singleton answers. Replace line 37 with the following.

> With two labels and both singleton records, four questions yield three individual classes. Two questions together are necessary and sufficient to recover the whole depth-one record. Allowing all supports through size three and requiring compatibility with every surjection reduces the individual count to two classes. Fixing full binary support instead lets one question recover the mark and hence the whole record.

For a quick proof, the two singleton records give fixed answer pairs 10 and 01. Full-support records give w and its reversal. If w is constant, the marks collide. Otherwise a singleton collision occurs. Asking both “contains the mark” and “meets the support” separates all four. See [the general capacity proof](anchor_loss.md).

Relabeling alone is weaker. Answer “meets X” on triples and “contains a” on pairs. This is normalized, monotone and permutation invariant. Collapse labels 1 and 2 onto 1 with mark 0 unchanged. The event {1} downstairs fails, yet its preimage succeeds. Keep the full surjection premise in the closing inference.

### §3 · A live tie and the information a resolver can use, lines 45–53

For finite input and symmetry sets, require a total selector only on live inputs. Credit the converse to the orbit construction in [A22](axiom_ablation.md). At line 48 say **exactly two eligible outputs**, exchanged at fixed complete input. A third option works if fixed by the **whole stabilizer**. On three options the swap of 0 and 1 fixes 2, but the full symmetric group has no common fixed point. Returning the eligible set or waiting changes the requested output.

Replace line 53. A single relation can enforce both coherence and qualification. A singleton eligible set or a covariant orientation can determine a unique licensed successor. Neither provides an event of execution. Local compatibility, numerical conservation, irreversible recording and a bounded interface need their respective hypotheses. Refer to Paper 0 lines 541–542 and 670–681 for the actual laws and 912 for the role inference.

**A two-step check on chance.** Assume a global exchange of 0 and 1. Give an enlarged model eight equiprobable seeds (a,j), with an orientation bit a and j in {0,1,2,3}. Output a, then repeat a if j is below k, otherwise reverse it. For k=2 and k=3 all four paths occur with positive probability, both marginals are fair and simultaneous relabeling preserves the law. Yet P(00) is 1/4 versus 3/8. The rule given the seed is deterministic and equivariant. A separate swap of the second output would exclude the persistent example. Equal conditional weights at every fixed prefix would also suffice to exclude it. The assumed seed distribution supplies the chances. This example neither derives that distribution nor explains a realized seed.

### §4 · Ten rows, twelve identifiers, lines 59–76

All twelve occur once, with G2/WII and G4/WIII combined. Rename the final column “Control and premise varied”. These are local comparisons. A stronger independence claim needs two models satisfying the same stated base and disagreeing on the target. Acyclicity and file presence cannot supply that proof. Replace literal vertical bars inside the formulas at 69 and 71 with LaTeX \lvert and \rvert to keep four Markdown columns.

| Line | Revision for the evidence table |
|---|---|
| 63 · G1 | Keep three conditional results distinct. The [ball family](operational_bits.md) uses continuous reversible interaction between identical systems. The isotropic information-causality test gives $2\epsilon^2\le1$. The [stock inequality](box_inventory.md) concerns exact n-bit equality, independent publicly ordered boxes, worst-case signals and no free timing. Real GHZ wins the parity game while lacking local tomography. It does not violate the isotropic bound. |
| 64 · WA | Independent direction settings, joint rotation invariance and rank-three signed contrast suffice. The alternative continuous rotation argument needs transitive frame outputs **and** a pure preparation fixed by the direction stabilizer. Planar internal control and four-dimensional frame transitivity test different omissions. |
| 65 · WI | The numbers bracket the optimal covering radius of a single finite rotation orbit of directions without imposed antipodes. They bound an optimum. Worst-case depth uses a fixed finite serial menu. A time bound also needs minimum gate time. Growing address precision changes the menu. |
| 66 · G2/WII | Require connected positive continuous rates or the stated bounded-lot limit for clock proportionality. Variation selects constraints, appropriate source laws propagate them. Two TT modes are for linear vacuum at nonzero wavevector. The even-torus 8→1 counts zeros of the difference symbol. Six equal-speed loads need no Bianchi identity. |
| 67 · WB | Say “conditional metric rigidity”. With symmetric radar speeds and current normals distinguish the kinematic argument from a **strong** bracket for arbitrary lapses. Within the constant-coefficient even 3D family it gives $Aa=\sigma$, $\mu=1/2$ and affine scalar curvature. The determinant checks the polynomial subfamily. The momentum shift reexpresses GR. The compact nonprojectable λ–R comparison needs a connected boundaryless slice and nonvanishing lapse. A common front is a separate matter test. The quoted squared speeds compare different momenta at equal normal velocity. |
| 68 · G3 | State levels 0–3, fixed corner TV distance at least δ from mean-one Gibbs, and a liminf **lower bound** in the original normalization. Give the fresh six-layer result per sweep. Swaps keep the schedule while changing the kernel. Neither result derives freshness, a unique D or an optimal constant. |
| 69 · G4/WIII | Define c by separability of the protected reference from everything accessible and F by unconditional recovered Bell overlap. The CQ limit uses drift separation $2gh+o(h)$, mean within-preparation variance $2Dh+o(h)$ and recovered visibility $1-\Gamma h+o(h)$. Keep both rare-flag values, qualifying the optimum as scratch-free. Dimension m counts the largest occupied fiber given readable side information, known pure branches, preserved copy and no other sink. |
| 70 · G5 | State the [intersection criterion](frame_cost.md) for all histories sharing a usable transcript by deadline. Only the two constant maps block the three-menu task. At n=5 the advice costs are 4 versus 7 bits for permutations, 5 versus 12 for signed permutations, comparing one payload with reusable advice. Odd holonomy defeats the static charts. Observed parity transport is one remedy. No unique calculus follows. |
| 71 · G6 | Separate the compact commuting-action test at three colors from the variable-N optimization. Use one family, the specified primitive charges, kernel order six and $S_2=2(N+1)(2Nq^2+t^2)$. Minimum 120 is at $(N,q,\lvert t\rvert)=(3,1,3)$. The [normalization reversal](primitive_charges.md) is $696/324<120/36$. The raw score 696 alone is larger. |
| 72 · WC | Use stable fair polarity and an independent test goal. One known quiet pilot or 2t+1 total with at most t corruptions are different models. Six cells assume a possible absent promise, reliable read/rewrite and no side record. The trusted peer needs the four local cells. Four reports give 3 retained bits plus 5 live versus 8 retained after erasure for exact recovery. The 69/10 bit-hop ratio compares matched five-bit replies. |

**Replace both deductions at 75–76.** Local compatibility motivates asking which clock changes preserve predictions. Arbitrary lapse freedom and the geometric bracket need further premises. Even commuting ultralocal updates can lack the required tangential shift. The remote lapse change compares initial data and supplies no signaling protocol.

An access restriction matters when it hides a distinction the task needs. At one blind input, a constant reply succeeds and hidden-bit recall fails. A readable ledger still cannot compress two independent work states with the same ledger value reversibly to one blank while preserving the ledger and leaving nothing else. XOR works for an actual copy. With zero response g the diffusion product bound gives no positive floor. At perfect polarity estimation 50%→90% is **per bit**, while both whole-word scores are 50%. These examples motivate specifying an interface. They do not establish a universal pressure to split a mind into subsystems.

### §§5–6 · Proposed replacement for lines 82–85 and 93–96

> The feedback trials test memory, attribution under calibration, and repair after specified faults. A 12-row controller agrees inductively in the actuator experiment. For the scrubber all 224 legal transitions agree, including next storage, so agreement continues by induction from corresponding states on legal trials. Those tests assign no independently validated experience label to either implementation. Their agreement leaves open what either system feels.
>
> Paper 1 identifies actuality with Ground Awareness, meaning pre-perspectival presence. Its attraction is the proposal that manifestation and occurrence share one primitive. A rival can take occurrence as primitive while leaving its intrinsic character unspecified and accepting every public record here. To choose between them requires an additional argument. Even granting the identity leaves the emergence of a particular perspective and felt valence open.
>
> Form asks for coherent, equivalence-invariant, canonically executable structure with locally satisfiable identity and compatibility conditions. Becoming requires any actualized continuation to be admissible, sufficient, constructively prime and unbeaten among such offers. Integration changes the field of further admissible continuations. These requirements can leave a tie open. The twelve investigations identify conditional bridges and limits, including the unresolved origins of fresh draws, physical carrier activation, chirality, family number and gravitational constants.

Move the existing two-sentence close at line 91 to the end. See [Paper 1 v2.0.0, lines 96–100 and 134–138](https://github.com/HalvorLande/two-laws-program/blob/v2.0.0/papers/paper_1_constructive_idealism_and_the_m10_horizon.tex) for the distinction between the ground and an individual perspective. A matched table could itself instantiate the functional property. The data provide no premise about whether either realization feels. This is a limit of these interventions, with no general impossibility theorem about studying experience.

### Replay from the repository root

~~~powershell
python -B -X utf8 verification/probes_b/surjection_pullback_and_dag_audit.py
if ($LASTEXITCODE) { throw 'Revised B22 failed' }
python -B -X utf8 verification/paper2_geometry_origin/replay_tick17.py
if ($LASTEXITCODE) { throw 'Tick 17 replay failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_anchor_loss.py
if ($LASTEXITCODE) { throw 'Anchor comparison failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_treatise_controls.py
if ($LASTEXITCODE) { throw 'A25 controls failed' }
~~~

