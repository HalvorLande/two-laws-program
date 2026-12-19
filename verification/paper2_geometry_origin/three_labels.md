# Three labels suffice to test event monotonicity

19 December 2026 · A23.1 · [Proof](../../proofs/agda/RecordGeometry/ThreeLabels.agda) · [Counts](verify_three_labels.py) · [Bridge controls](verify_bridge_controls.py) · [Earlier classification](axiom_ablation.md) · [Editorial notes](paper_integration_notes.md)

## Why the threshold is three at every depth

Let a register have a finite nonempty support X. Require a Boolean event question to be extensional, reject the empty event, accept the full event and commute with pullback along surjections, with the register pushed forward. The permitted family must include those images. A witness of failed monotonicity would be a pair of nested events $A\subseteq B$ with answers yes and no, respectively.

Partition X into **inside A**, **added by B**, and **outside B**. All three regions must be inhabited. Otherwise the small event is empty, the events coincide, or the large event is full. Mapping each label to its region gives a surjection onto three labels. The two queries are pullbacks of the first singleton and the first two labels. Thus the same failure occurs on three labels. Conversely global monotonicity includes this test. No bound on nesting depth entered the proof.

[ThreeLabels.Reduce.monotone](../../proofs/agda/RecordGeometry/ThreeLabels.agda) checks the reduction including the three missing-region cases. It takes an explicit region search, normalization, extensionality, pushforward and pullback compatibility, and the three-label inequality as hypotheses. It requires no equality of functions. A finite enumeration supplies the search. The choice of register semantics and the counts below are separate.

For the unrestricted nested layers of A22, each nontrivial event already has a two-label indicator image. A normalized assignment to these binary types extends to all supports by indicator evaluation. Pulling back twice gives the same type as pulling back the composite, and surjectivity preserves whether an event is empty or full. Consequently three labels suffice to settle the entire question classification. Three are necessary even at depth one. The rule “yes on the full event, otherwise yes only on a nonempty event missing the mark” respects pullback, and is monotone on supports of size at most two. On three labels with mark 0 it accepts {1} and rejects {0,1}.

## A sharp count below the threshold

Keep the candidate alphabet fixed at two labels, allow singleton and double supports, and include all $d\ge1$ nested layers above the mark, with equality allowed. There are d possible first layers where the second label enters. For each, the two singleton answers in mark-first order can be any two bits. The two singleton events are incomparable. The $4^d$ assignments are all natural and monotone on that domain.

The two singleton-support records have different fixed answer profiles. Whenever the two answers differ on a double support, the recovery partition identifies which singleton record it matches and fixes the orientation. Equal answers give either 00 or 11. These groups may be globally interchanged without changing the partition, and the partition determines everything else. The interchange fixes exactly the $2^d$ assignments with no equal pair. Thus the number of recovery classes is $(4^d+2^d)/2$.

| Depth | Cap two, questions / classes | Cap three or higher, questions / classes |
|---:|---:|---:|
| 1 | 4 / 3 | 3 / 2 |
| 2 | 16 / 10 | 5 / 3 |
| 3 | 64 / 36 | 7 / 4 |
| 4 | 256 / 136 | 9 / 5 |
| 5 | 1,024 / 528 | 11 / 6 |
| 6 | 4,096 / 2,080 | 13 / 7 |

The [enumeration](verify_three_labels.py) checks these partitions with variable supports, using binary images independently of [B22's raw equations](../probes_b/surjection_pullback_and_dag_audit.py). Inclusion-exclusion confirms 4, 17 and 92 total surjections through sizes 2, 3 and 4. The number 256 counts all maps from four labels to four labels before filtering. Only 24 of those are onto.

At depth two, **restricting the eligible set to size at most two** while allowing equality of layers leaves six questions in four classes at caps three and four. The extra interior vector 0101 becomes impossible when $E=X=\{0,1,2\}$ with mark 0 is admitted. The inclusion {1} into {0,1} forces the missing middle inequality. Strict nesting alone is a different restriction and generally fails closure under surjections. B22's executable rows 240–244 get the unrestricted threshold right. Its opening comment at lines 13–16 still gives the old threshold. The “Non-Mono Natural” column counts all normalized natural assignments before filtering, including monotone ones.

## How far the bridge checks go

[B22's Agda schema](../../proofs/agda/SelectionDepth/DyadAblationAndBridgeDAG.agda) correctly requires two inhabitants of the same base with opposite truth values for a predicate. Its three instantiations are proofs about the fields actually encoded. The [additional controls](verify_bridge_controls.py) evaluate concrete examples without treating labels as mathematical evidence.

| Pair | Agda checks | Additional check and remaining scope |
|---|---|---|
| Compass, lines 133–155 | Internal dimension equals three, spatial dimension may be two or three. | For both interfaces the same $U=(I-iX\otimes X)/\sqrt2$ is unitary of determinant one and maximally entangles the initial 00 state. Planar and spherical Pauli preparations give signed contrast matrices $I_2$ and $I_3$ on their axes. The full formula is a dot product, hence the axes attain the rank bound. Only the spherical interface meets the rank-three premise. See [compass](direction_compass.md). |
| Clock, lines 164–185 | Six layers with two kernel tags. Positive floor is assigned by cases to the tags. | On one open side-three cube, both schedules have six disjoint-edge layers covering 54 edges. Swaps preserve the all-ones point mass. The fresh nine-ticket rule gives probabilities $(1,7,1)/9$ at the first edge, hence positive entropy. Later independent mixtures of permutations cannot reduce it by concavity. This is a finite contrast. See [the sweep bound](local_brick.md) for the general argument. The asymptotic coefficient $1/1008$ belongs to [the other clock](corner_floor.md). |
| Scalar, lines 188–211 | A Boolean closure field is true and the supplied speed numerator varies. | Direct symbolic differentiation of $(y^2+z)/2$ and $\sqrt{(1+y^2)(1+z)}-1$ gives $2f_y f_z=y$ in both cases. At zero spatial gradient the linearized Hamilton equations give $c_s^2=2f_z f_{yy}$. At $y=4/3$ the values are 1 and 9/25, with flat homogeneous GR traces $4\sqrt3/3$ and 2 respectively. See [matter](matter_cones.md) for the common bracket assumptions. |

B22 Python Part 3 checks named dependency IDs, 32 distinct file paths and a topological ordering of 12 nodes. Neighboring entries in that ordering need not be connected by an edge. The six pairs are printed text. For pairs four and five use the [three-menu example](frame_cost.md) and [readable versus sealed reset](copy_access.md) with the observation map explicit. For pair six replace “opposite qualia” with **indistinguishable answers and next stores under two implementations**. Neither implementation has an independently established phenomenal label. Even an exact graph of operational implications cannot supply one.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ThreeLabels.agda
if ($LASTEXITCODE) { throw 'A23 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_three_labels.py
if ($LASTEXITCODE) { throw 'A23 threshold audit failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_bridge_controls.py
if ($LASTEXITCODE) { throw 'A23 bridge controls failed' }
~~~
