# What changes if the singleton records disappear?

19 December 2026 · A24.1 · [B23 proof and check](../probes_b/two_label_burnside_and_batch_audit.py) · [Independent controls](verify_anchor_loss.py) · [Three-label theorem](three_labels.md)

**Verdict.** B23's duality and count are correct when both singleton records are among the possibilities. Removing both changes the count. A second distinction is useful for Paper 0. The number of different information classes of individual questions can greatly exceed the smallest number needed together.

## Exact change in the count

Fix candidate labels 0 and 1, nesting depth $d\ge1$, equality of adjacent layers allowed, and every normalized natural monotone question in the two-label domain. Compare records by the answers to **all events**. Decoding may recode an entire answer table. The empty and full answers are fixed, so write just the answers on {0} and {1}.

For each layer k where the second label first enters, let $w_k$ be this two-bit profile when the mark is 0. Relabelling gives its reversal $R w_k$ for mark 1. A question is any d-letter word with letters 00, 01, 10, 11. This uses the **profile for mark 0** as the letter, the reverse of B23's pair order. If using the increasing event-type indices in A23, first entry at layer k has missed-mark type $d+1-k$, with complementary type $d+k$. Reversing all layer indices has no effect on the count.

Let D swap 00 with 11 and fix 01 and 10. It acts simultaneously at all layers and is precisely event duality $Q^*(B)=1-Q(\Omega\setminus B)$, with events restricted to the support. R swaps 01 with 10 and fixes 00 and 11.

**With both singleton records.** The singleton profiles are 10 and 01. The partition therefore identifies exactly which oriented histories have those answers. Only the two remaining blocks are unnamed. They can be swapped globally by D. This remains true if only one of the two unnamed blocks occurs. The resulting orbits have count $(4^d+2^d)/2$. The code checks d=1 through 5 in B23, and the proof works for every positive d.

**One singleton kept for scoring.** Its profile pins one orientation. The reversed partner of every two-label history then pins the other. The same count holds. This is a restriction of the evaluation sample, since a family containing only one named singleton is not closed under label exchange.

**Full support only.** The two marks at each k remain distinct inputs. The partition tells us whether their outputs coincide. Coincidence identifies letters from {00,11}. On these layers, grouping by equal answer fixes their labels up to D. On the other layers the paired histories occupy two distinct blocks whose names may now be exchanged by R. The two operations are independent, commute and preserve the partition. This proves both directions of the orbit criterion even if one type of layer is absent. The fixed-word counts for identity, D, R and DR are $4^d,2^d,2^d,0$ respectively. Hence
$$
C_{\rm full}(d)=\frac{4^d+2^{d+1}}4 .
$$
Already at d=1, asking about the mark and asking about its opposite discriminate exactly the same two full-support records. Each is self-dual. They are in different D-orbits and become mutually recoverable only after the singleton anchors disappear. The opposite-mark question does not extend monotonically to the unrestricted three-label domain.

| d | Individual questions | Classes with both singletons | Classes with neither |
|---:|---:|---:|---:|
| 1 | 4 | 3 | 2 |
| 2 | 16 | 10 | 6 |
| 3 | 64 | 36 | 20 |
| 4 | 256 | 136 | 72 |
| 5 | 1,024 | 528 | 272 |
| 6 | 4,096 | 2,080 | 1,056 |
| 7 | 16,384 | 8,256 | 4,160 |

## How many questions suffice together?

Ask m fixed questions on **every event**, retaining each full answer table. For a given layer k, the two marked histories give an ordered pair of m-bit columns and its reversal. The columns must differ to recover the mark. Distinct layers must use distinct unordered pairs or some two histories will coincide. Thus $\binom{2^m}{2}$ pairs are available. If either singleton is included, its known column pair of all zeros and all ones must be reserved, since one of the orientations would coincide with that singleton. All remaining pairs are free. Assign one per layer and read each row as one admissible question. This achieves the bound.

The minimum m is therefore the first integer satisfying
$$
\binom{2^m}{2}\ \ge\ d+\mathbf1_{\text{a singleton is included}} .
$$

At d=2 with both singletons, there are ten individual information classes yet only **two questions** suffice to distinguish the six records. For example take the two words (10,11) and (01,10) in the profile convention above. With full support only and d=1, **one** suffices because possibility is already given. If questions must extend to arbitrary finite supports under all surjections, their extra two-label freedom disappears. The [unrestricted result](axiom_ablation.md) then needs all $d+1$ layer classes. The reporting convention and the domain matter even with the same two printed labels.

[The checker](verify_anchor_loss.py) compares every partition fiber with its predicted orbit for zero, one and two anchors through d=7. It tests the two self-dual rivals, the two-question example and constructions around the first five capacity thresholds. The upper bound is combinatorial and assumes no extra side information or adaptive choice of question family.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_anchor_loss.py
if ($LASTEXITCODE) { throw 'A24 anchor controls failed' }
~~~
