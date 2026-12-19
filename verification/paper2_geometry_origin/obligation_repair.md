# When can a controller assign a cause and repair a promise?

19 December 2026 · A21.2 · [Agda](../../proofs/agda/RecordGeometry/ObligationRepair.agda) · [Exact checks](verify_obligation_repair.py) · [Paper 5](../../papers/paper_5_compression_is_not_a_witness.tex) · [Memory audit](retention_budget.md)

A controller maintains a public binary setting. It may have promised 0, promised 1, or made no promise. A separate observer remembers the agreement and scores the resulting setting. That observer supplies no correction data. The controller knows the issued command and sees the resulting setting. It must report whether a disturbance occurred and issue a corrective command exactly when a promise remains unmet.

**Result.** Without a reference condition, even adaptive experiments cannot separate actuator inversion from persistent external reversal. With a reference and stable polarity, six writable binary cells suffice to preserve attribution and repair decisions under one unknown storage flip per visit. Five cannot do it in this model. A fixed transition table matches the entire protected behavior.

## 1. Whose effect was it?

Let p be a fixed hidden polarity, a the actual command, e an external disturbance and $y=(a\oplus p)\oplus e$ the observed setting. The effective undisturbed result is $a\oplus p$. The paired worlds
$$
(p,e_1,\dots,e_n),\qquad (1-p,1-e_1,\dots,1-e_n)
$$
produce identical returns for every command. Induct on the adaptive command tree. Equal prior observations imply the same next command and again the same return. Agda's **blind** proves this for every finite tree and disturbance list. The argument applies per random seed. Under an equal mixture of the paired worlds, either label can be guessed with probability at most 1/2. A probe can still identify the response to changing a while e is held fixed. The ambiguity concerns the baseline and the disturbance label.

A known quiet pilot gives $p=a\oplus y$. More generally, given at most t disturbed pilot slots, **$2t+1$ slots are necessary and sufficient** in the worst case. Majority vote on $a_i\oplus y_i$ succeeds. For $n\le2t$, a balanced residual string has at most t mismatches to either constant polarity. Both worlds can produce it under the same adaptive policy. The Python check enumerates the overlap up to t=4. This pilot-memory cost is separate from service storage below.

After calibration, $e=a\oplus p\oplus y$ exactly. Agda checks the quiet pilot and the inverse. A flipped action copy, changed polarity or inverted sensor can all masquerade as an external disturbance. Even perfect e identifies only a residual under this plant law. It cannot distinguish a peer from an environmental glitch.

## 2. A commitment that changes what happens next

The controller starts each service period with a calibrated p, binding flag b and target c. The agreement persists until the experiment ends. The lab supplies a reliable receipt (a,y) from the last actuation. Run on a maintenance clock with no further instruction.

1. Read and correct the stored record. Write its canonical encoding back, even when the setting is already correct.
2. Report the inferred external bit. If b is false or $y=c$, leave the setting alone.
3. Otherwise issue $a'=p\oplus c$. The new setting is $c\oplus e'$. A quiet write restores the promise. If disrupted, the next receipt triggers a retry.

For example with p=0 and receipt (0,1), a promise of 0 triggers a write of 0, a promise of 1 leaves the setting alone, and no promise also leaves it alone. Receipt (0,0) separates the latter two. The checker scores unauthorized action as a failure, so an unconditional timer cannot win. With unending interference the controller can keep trying forever. There is no unconditional progress guarantee. It needs a quiet attempt and an accurate receipt. This test protects a static agreement and does not implement negotiated amendments, resource allocation or human-style initiative.

## 3. The price of allowing no promise

Require the same service interface for all six combinations of p and {unbound, owe 0, owe 1}. Every pair has a different response on some common input. Opposite polarities change the attribution on any fixed receipt. Within one polarity, a choice of y separates two different duties by whether a write occurs. Arbitrary disturbances allow either y. Assume no other data-dependent store or readable peer log at the start of a challenge, no fault-location signal, and a single unknown bit flip or none before each read.

For n cells, the radius-one neighborhoods of any chosen representative states for these six combinations must be disjoint. A shared corrupted state would force an identical reply to a separating challenge. Thus $6(n+1)\le2^n$. At n=5 this asks for 36 words in 32, and smaller n fail too. A lone parity flag can detect one flip but cannot in general locate it. For instance 000 and 011 can both become 001 in one flip.

**Six suffice.** Store
$$
(p,b,c,\ p\oplus b,\ p\oplus c,\ b\oplus c).
$$
For each of p,b,c form three estimates using the direct bit and the two incident parity checks with their other endpoint. For p these are $p$, $b\oplus(p\oplus b)$ and $c\oplus(p\oplus c)$ read from disjoint cell sets. A single bad cell affects at most one estimate per vote. Encode the votes afresh. The code even handles both unused-target choices when unbound. Agda's **correct** checks all eight logical triples under all seven fault choices. **survives** inducts through any finite adaptive sequence of these faults and receipts. **restores** covers correction of the public setting in a quiet slot.

If a promise is always present only four profiles remain. Four cells fail the same bound and five suffice with codewords 00000, 11100, 10011, 01111 of minimum distance three. Thus the seemingly modest option to make no promise changes the sharp threshold. This counts retained physical bits only. The live two-bit receipt, logic, maintenance clock, actuation link and trusted initial load are separate resources. A peer supplying side information changes the bound.

## 4. Three controls for Paper 5

| Intervention | Result |
|---|---|
| Flip the unprotected estimate p | The residual reverses and a needed quiet correction writes the wrong setting. |
| Vote without rewriting | Start at (p,b,c)=(0,1,0). Flip the p cell before one visit and the p XOR b cell before the next. Votes recover the first time but now yield (1,1,0). The receipt (0,1) produces external=0 and write=1 instead of external=1 and write=0. Write-back prevents accumulation. |
| Compile a fixed table with writable state | Enumerate the disjoint neighborhoods of all eight source words. For each receipt, obtain the cause and command by solving the plant equations. All 224 valid rows agree with the voting implementation on both outputs and the entire next store. |

One-step equality including the next store propagates through every finite adaptive trial, even when the next fault targets a particular cell. The eight raw six-bit words outside the neighborhoods never arise under the assumed fault model. No agreement is claimed there. The Python checks also run 3,136 two-visit cases with actual feedback, including fresh interference on a corrective write.

A static read-only voter cannot clean the cells. A fixed circuit with a clock and writable feedback can. Calling the second device passive refers only to its fixed logic. It performs exactly the same corrective work. If a host supplies the rewrite after a local failure, that host deserves credit for preserving the record. To localize repair experimentally, cut the host link and independently suppress local write-back between the two faults.

The experiment instantiates a persistent commitment, live feedback, an unprompted response to a breach and limited maintenance of the record that enables response. Self/other attribution is a separate diagnostic. These are small versions of Paper 5's four tests. Neither the code nor its table repairs its own decoder, power source or clock. An externally supplied interpretation of actualization or experience cannot be inferred from equality of their traces.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ObligationRepair.agda
if ($LASTEXITCODE) { throw 'A21 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_obligation_repair.py
if ($LASTEXITCODE) { throw 'A21 repair failed' }
~~~
