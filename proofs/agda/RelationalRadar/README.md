# Two clocks can agree on causal order without agreeing on a time zero

[Timing.agda](Timing.agda) checks the order calculation for direct light signals in a flat 1+1 window. The result concerns **which conclusions are sound**. A separate argument must charge for producing, matching and retaining records and bound how often they give an answer.

## What the detectors have to share

Assume stationary endpoints $L,R$, light speed one and flashes between the endpoints. The world model gives a flash $(t,x)$ two arrival times

$$
a_L=(t+x)-L,\qquad a_R=(t-x)+R.
$$

Each endpoint sees both flashes. The records specify which reception belongs to which flash. Each endpoint uses one strictly increasing clock throughout the experiment. The two clock functions may differ, and their reading types may be unrelated. Neither the endpoints' coordinates nor a transformation between their clocks is an input to the decoder.

For each event, record its two local readings separately from those for the other event. Compare each reading only with the other reading from that endpoint. When both readings increase, the second flash is chronologically later. Two decreases certify the past. Opposed strict signs certify spacelike separation. Any tie yields **unknown**, including a true null pair. Exchanging the endpoints changes no answer (`exchange`).

This uses a distributed pair of readings per event. It changes the sensing arrangement in the [finite records paper](../../../verification/paper2_cohesive_pilot/continuity_and_finite_records.tex), where each laboratory observes one event. To retain the paper's communication constraint, both contributions to each event's record must be charged before comparing the pair. A detector that sees both events and sends only their order would evade that constraint.

## What Agda checks

- `Window.Clocks.without-synchrony` proves equality of the decoder on the clock readings and on $u=t+x$, $v=t-x$. It uses strict increase of translations and the two independent clocks. The geometry, direct propagation formulas and identification of the null signs with causal classes are supplied.
- `Pair.quantized` and `Window.Clocks.finite` show that independent nondecreasing encoders can only preserve the answer or produce **unknown**. Each endpoint must apply the same encoder to both flashes. Finite alphabets are a special case. Applying `Pair.quantized` to a monotone map from finer reports to coarse reports also proves that a strict coarse certificate persists under that refinement.
- `Scale.gap` proves the one-axis implication $x\le h<\ell\le y\Rightarrow x<y$. It can be used for separated supports of uncertain readings. Comparing the indices of overlapping noisy cells directly has no such guarantee.
- `Scale` takes a strict transitive order with explicit trichotomy. This models comparable readings and conditional reasoning about exact values. It supplies no decision procedure for arbitrary synthetic real numbers. `Controls` instantiates the assumptions on integers.

## Which information cannot simply be omitted?

Set $L=0$, $R=4$. Here the four readings are grouped by endpoint. Their order within a column follows the named flashes.

| Flashes $(t,x)$ | Left | Right | Relation of second to first |
|---|---|---|---|
| $a=(2,1), b=(4,1)$ | 3, 5 | 5, 7 | Future |
| $a=(2,1), c=(2,3)$ | 3, 5 | 5, 3 | Spacelike |
| $d=(3,0), e=(3,2)$ | 3, 5 | 7, 5 | Spacelike |

`Controls.one-end-insufficient` compares the first two rows. `Controls.unmatched` compares the first and third rows, whose two sorted lists agree after removing the matching. `Controls.reset` adds four to the right reading for $c$ alone, reproducing the first row exactly. In each case no decoder can give both required strict answers on identical input. A sound decoder may abstain.

A *fixed* shift of four on the left instead reverses the cross-clock comparison of the two readings of $a$ (`cross-before`, `cross-after`). It preserves every within-clock comparison. Finally, `monotone-erasure` and `no-coverage` show that an encoder reporting a constant at one end makes this decoder abstain on every pair. Soundness alone therefore gives no resolution rate, calibration budget or metric reconstruction.

## Reproduce

Run from the repository root with Agda 2.8.0 and the registered Cubical library. The module uses `--safe --cubical --guardedness` and no local postulates.

```powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RelationalRadar/Timing.agda
```
