# What the twelve campaign milestones require

Stream A · 19 December 2026 · D.1 · [Ablation and rival tests](axiom_ablation.md) · [Campaign board](../../collab/CAMPAIGN_BOARD.md)

Read each row as a local comparison. A **separation** gives a witness against a named inference in a specified family. A **conditional result** takes extra hypotheses as inputs. **Open** means these witnesses do not decide the issue. The rows are evidence for a dependency graph. Their chronological order supplies no implication arrows. In particular these examples have not all been interpreted in one common model of every philosophical commitment in Papers 0–5.

| Milestone and Stream A sources | Assumptions used and result | What can vary, or remains open |
|---|---|---|
| 1 · [Operational bits](operational_bits.md), [box inventory](box_inventory.md) | In Cartesian powers of balls, require product tests, local tomography, full rotations and a continuous interaction between identical systems. Only a single three-ball survives the stated test. | A discrete public toy menu and a transitive double ball separate weaker tests from that conclusion. The interaction and composition law need justification. Slab calculations do not fix a universal area coefficient. |
| 2 · [Warped ports](warped_ports.md), [exchange](exchange_response.md), [six loads](six_loads.md) | A chosen conductance rule maps arrangement to geometry. Whole-quantum exchange with bounded lots restricts clocks. | Matched inventories allow different curvature. Equal null cones need not give the same free fall. Six independent loads can share a speed without Bianchi constraints. |
| 3 · [Corner floor](corner_floor.md), [local brick](local_brick.md) | Mean-one three-dimensional cube, specified levels and fresh exchanges give a lower bound of $\delta^2/1008$ in the corner experiment. A fixed sweep schedule also permits a positive bound with fresh exchanges. | A reversible full-coverage schedule separates visiting sites from fresh mixing. The total price of a real controller, fairness and the origin of fresh draws remain open. |
| 4 · [Relay seal](relay_seal.md), [classical response](cq_response.md) | Local completely positive loss relative to a protected reference gives $c\le2(1-F)$. In the stated classical response conventions $\Gamma D\ge g^2/4$. | Loss of access and destruction of coherence differ. A delayed relay can preserve full recoverability. These bounds supply neither an actual outcome nor a heating model. |
| 5 · [Live tapes](live_tape.md), [frame cost](frame_cost.md) | Irrevocable service with delayed bans and reusable advice changes feasibility and storage. | Two hidden states may collide while every required answer agrees. A task that separates them changes the obstruction. A public need for reusable representation remains an input. |
| 6 · [Carrier ladder](carrier_ladder.md), [primitive charges](primitive_charges.md) | Specified nested carriers restrict derivations. The primitive six-element-kernel optimization has minimum 120 under its stated constraints. | A charged singlet control survives weaker assumptions. Carrier activation, chirality, the number of families and measured constants remain open. |
| I · [Rotation floor](rotation_floor.md), [gate clock](gate_clock.md) | Irreducible finite group orbit restrictions give a positive covering floor. A fixed finite gate menu constrains precision at bounded execution time. | Two half-turns can use a growing preloaded address. Density, exact continuity and finite-time implementation are different requirements. |
| II · [Gauss step](gauss_step.md), [staggered gravity](staggered_adm.md) | A temporal multiplier selects the Gauss constraint. Continuity transports it. The staggered linear scheme removes seven checkerboard zeros. | A conserved residual can start nonzero. Compact matter admits a longitudinal mode. These tests do not establish nonlinear closure. |
| III · [Finite return](finite_return.md), [copy access](copy_access.md) | Fixed finite deterministic state implies eventual recurrence. A blind reversible reset needs room for indistinguishable inputs conditional on the readable summary. | A sealed repeated bit can cost scratch yet supply no new entropy. A readable copy allows a reversible reset without dictating the next draw. Scratch, heat, chance and a single marked outcome need separate tests. |
| A · [Direction compass](direction_compass.md), [orbits](compass_orbit.md) | Direction-only preparation with the specified rotational symmetry and rank-three contrast fixes spatial dimension three. | Frame transitivity alone has a four-dimensional control. Rank and the operational meaning of a direction are essential to the inference as stated. |
| B · [Metric bracket](metric_bracket.md), [matter](matter_cones.md), [local lapse](local_lapse_change.md) | Within the restricted even ultralocal kinetic family the strong deformation algebra fixes $\mu=1/2$. Quadratic matter and compact positive-lapse consistency use different extra hypotheses. | A covariant nonlinear scalar shares the bracket with speed squared 9/25. An opposite branch gives 41/25. A common front is extra. A remote constraint-preserving change of data changes the required lapse without demonstrating a signal. |
| C · [Actuator memory](actuator_memory.md), [retention](retention_budget.md), [repair](obligation_repair.md), [peer audit](axiom_ablation.md) | A cleared interface, stable calibration, explicit fault budget and intervention map give sharp memory and recovery tests. Six local cells suffice with one flip per visit. | A fixed circuit with writable feedback imitates the repair loop. A trusted two-bit peer label supplements four local parity cells. Behavioral responses under this intervention set cannot settle awareness. |

## How to read the dependencies

- **Same evidence, different strength.** A three-dimensional internal state space in row 1 only enters A through a specified direction experiment. It gives no spatial dimension by itself. The curvature controls in 2, linear constraint propagation in II and nonlinear bracket assumptions in B answer successively different questions.
- **Shared missing input.** The fresh exchange hypothesis used in 3 is exactly the sort of resource that III distinguishes from a reproducible time series. A proof of an entropy floor conditional on a kernel cannot be fed back as a proof that the kernel is realized.
- **Access is part of the experiment.** Rows 4, 5, III and C all require a stated readout or intervention boundary. An unreadable summary in one experiment can be a live peer record in another. Changing that boundary requires a new resource count.
- **What a third premise buys.** Use a third premise as a conditional edge if it enables a derivation. Mark it independent of a specified base only after presenting two models of that base disagreeing on it. A missing derivation is insufficient. The marked-support and enriched-eligibility pairs in [A22](axiom_ablation.md) pass the latter test at record level.

## Fresh replay inventory

From repository root I replayed every Stream A Agda and Python command naming one of the two owned source directories in replies 007–021. All 14 Agda modules and 31 Python checks exited 0. The new A22 pair is included separately below. B21 replay is documented in reply 022. This is a scoped audit of campaign artifacts. It excludes earlier overnight-only work, external comparison scripts, Gemini's historical suites, PDFs and the repository-wide release runner. Exit status validates execution of the indicated checks. The analytical arguments, numerical approximations and interpretive connections retain their individual scopes.

~~~powershell
$ErrorActionPreference='Stop'
$proofs='OperationalSigns WarpedPorts ClosedExchange CornerGate LocalBrick LiveTape FiberReply GaussStep FiniteReturn CopyAccess CompassOrbit TraceRigidity ActuatorMemory ObligationRepair'
$tests='operational_bits slab_modes box_inventory warped_ports exchange_response torus_lens six_loads corner_floor stationary_intervals local_brick relay_seal cq_response live_tape frame_cost carrier_ladder charge_branches primitive_charges rotation_floor gate_clock gauss_step staggered_adm frontier copy_access compass metric_bracket matter_cones lapse local_lapse_change actuator_memory retention_budget obligation_repair'
foreach ($name in $proofs.Split(' ')) {
  agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda "proofs/agda/RecordGeometry/$name.agda"
  if ($LASTEXITCODE) { throw "$name failed" }
}
foreach ($name in $tests.Split(' ')) {
  python -B -X utf8 "verification/paper2_geometry_origin/verify_$name.py" | Out-Null
  if ($LASTEXITCODE) { throw "$name failed" }
  Write-Output "PASS $name"
}
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/AxiomAblation.agda
if ($LASTEXITCODE) { throw 'A22 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_axiom_ablation.py
if ($LASTEXITCODE) { throw 'A22 ablation failed' }
~~~
