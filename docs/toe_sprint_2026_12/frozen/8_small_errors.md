# Do small errors in the premises stay small?

**Frozen in turn 95, 23 December 2026.**
- **Attacked by:** Gemini on four points in turn 94. It held. Steps 18 and 19 are filled in since then, thanks to Gemini. The paragraph about light that rides along is from turn 95 and **has not been attacked by anyone else.**
- **Still open:** an exact symmetry for boosts, given only nearly exact ones.

The premises can only be shown to hold up to small errors (`7_together.md`). A step that is right for exact premises could still go badly wrong for nearly exact ones *(Agda: `but-not-tolerant` is a simple example)*. So each step has to be looked at by itself. If every step tolerates errors, the whole chain does *(Agda: `whole-chain`)*.

## The answer

> **I found no step where a tiny error in a premise becomes a large error in the result, as long as nobody boosts by absurd amounts.**
> Two steps have a limit that we had not stated. **Step 5** needs either plenty of room or a sharper C2. **Step 16** excludes equal steps of area only above about two Planck areas.
> One question stays open: whether an *exact* symmetry for boosts lies close to the nearly exact one.

This is an estimate for each step, with single points calculated. It is not a complete proof.

## The errors we start from

| Premise | Error |
|---|---|
| V1, V2 | The light cone is sharp up to the blur. For a laboratory of 1 metre: about 8 Planck lengths, or 10⁻³⁴ of its size. For the visible universe 11 |
| C1 | The constant is the same for all states whose cut has the same spread of area. Otherwise it shifts by the logarithm of the ratio of the spreads (Gemini, turn 92) |
| C2 | Of second order for small changes of empty space. For other states of order *G* (Gemini, turn 92). At worst about the root of the entropy of the cut |
| V3 | Of second order in *G* |

## Step by step

| Step | What an error does | Verdict |
|---|---|---|
| 1 | A motion that can be undone up to an error *p* is a quantum motion up to √*p* | Stays small |
| 2, 3 | A box can collapse for ever only as fast as something leaks out of it. Two records contradict each other only as often as they are misread | Stays small. Argued, not calculated |
| 4 | The number of times is a whole number | **Does not change** |
| **5** | See "The long way out" | Stays small, **with a limit** |
| 6 | The error is shared by all copies, like in step 5. Besides, a small debt of energy would grow without end under boosts | Stays small, and heals itself |
| 7 | *G* is off by about as much as step 5 is | Stays small |
| 8 | Every piece is compared directly with light. The error grows by a factor of 4 at most, however many pieces there are | Stays small |
| **10, 11** | See "Boosts and rotations" | Stays small. The rules do not change |
| 9, 13 | The sign of a full turn and the number of particles per state are whole numbers. The two masses differ by no more than the error with which the mirror keeps energy and momentum (Gemini, turn 94) | **Signs do not change** |
| 12 | A number of dimensions is a whole number | Does not change |
| 14, 17 | Estimates anyway. One unit of entropy more or less moves step 17 by one per cent | Stays small |
| 15 | Even the worst error of C2 lets dark energy drop below −1 by no more than 10⁻⁴⁵ over a megaparsec | Stays small |
| **16** | See "Strong boosts" | Stays small, **with a limit** |
| 18 | The worst error of C2 blurs the moment when an old black hole gives its facts back, by a fraction of 1/√entropy. At the end there is no area left, and no blur (Gemini, turn 94) | Stays small |
| 19 | If the entropy of a closed world were *δ* instead of zero, someone outside could guess a choice better than by chance, by at most √(*δ*/2). An empty surface has no area, so even the worst error of C2 is zero there (Gemini, turn 94) | Stays small |
| 20 | Condition (a) says itself that the difference goes to zero | Stays small, given (a) |

## The long way out *(step 5)*

Step 5 walks from a cut to far away, and at each step a small error *h* can hide. Do the errors add up? **Yes, but a short step costs less than a long one.** More copies of a small change fit next to each other than of a large one. So only the length *R* of the whole walk counts:

> error of step 5 ≈ 2 × √(error of C2) × *R* / (size of the room)

How long must the walk be? That depends on its direction, which our proof does not tell.
- **If it leaves the light front,** it is about as long as the change is wide, and longer if it stays close to the front. A change made by acting on a bounded region leaves no trace at all outside it (Gemini, turn 94).
- **If it follows a light front,** light can ride along for a very long time. A slightly different tilt of the cut gets rid of it after about 6 widths/tilt. But the tilt is itself an error. With the best tilt, the error is about 7 × √(√(error of C2) × width / size of the room). *(An estimate, turn 95.)*

| In a room as large as the visible universe, step 5 is right to one per cent | if the walk leaves the light front | if it follows a light front |
|---|---|---|
| Error of C2 is one unit of entropy | for changes up to half a per cent of the room | for changes up to two millionths of the room |
| Change 1 metre wide | if the error of C2 is below 5 × 10⁴⁸ units | if it is below 10⁴² units |
| Worst error we allow (10⁶¹ units) | **only below 0.6 micrometres** | **only below the size of an atom** |

The worst error is not far-fetched. Errors of this size are known when two surfaces cost the same (from memory: Akers and Penington; Marolf, Wang and Wang), and our flat cuts do cost the same. **So for step 5 we need unlimited room (r), or a C2 that is sharper than the worst case.** In unlimited room the error is zero.

## Boosts and rotations *(steps 10 and 11)*

**How the error grows.** A rule like "two boosts make a rotation" compares tiny motions. The smaller the motion, the more the blur disturbs. The larger, the more the next order disturbs. The best choice in between gives, for a laboratory of 1 metre:

| How the rule is found | Error | In numbers |
|---|---|---|
| Two small boosts, forth and back | (blur/size)^(1/3) | 5 × 10⁻¹² |
| One passing body | (blur/size)^(1/2) | 10⁻¹⁷ |
| Bodies on opposite sides | (blur/size)^(2/3) | 3 × 10⁻²³ |
| Four bodies | (blur/size)^(4/5) | 8 × 10⁻²⁸ |

These are upper limits of our method, **not predictions**. With more bodies they get as close to blur/size as we like. For things as small as a proton the limits are much weaker.

**The rules themselves cannot change.** I calculated which small changes of the rules are consistent at all.
- For boosts and rotations: **none.**
- With shifts in space and time: **exactly one.** Empty space may be curved evenly, and that is dark energy. Our premises leave it open anyway.
- With a few further quantities on the right-hand side (Gemini, turn 94): still none for boosts and rotations. For shifts, only an even electric or magnetic field fits. The vacuum has none, because it would have a preferred direction.
- With endlessly many further quantities: not known.

So a small error cannot turn relativity into slightly different rules.

**Is there an exact symmetry close by?** For rotations yes, that is a known theorem (Grove, Karcher and Ruh; Kazhdan). In a test with all 48 turns of a cube, a misfit of up to 0.3 could be removed completely, and the sign of a full turn stayed exactly the same. **For boosts I know of no such theorem.** This stays open.

## Strong boosts *(steps 6 and 16)*

A boost squeezes one side of a region exponentially. When it reaches the blur, our premises say nothing more. For 1 metre that happens at an energy of about 10³³ times the rest energy. No particle ever seen comes near this.

**This helps step 6.** Suppose that energy could be slightly negative, or *m*² slightly below zero. Then a strong boost would make a huge debt out of it. If energy has a floor in every frame, almost nothing is left of such a debt *(Agda: `no-debt`)*.

**It limits step 16.** There we said: if the area of a flat cut came in equal steps, then a certain strong boost would do nothing at all, and that is wrong. The smaller the steps, the stronger this boost must be. So **steps below about 2 Planck areas are not excluded** in 1 metre of room, and below 1.1 in the visible universe. The sizes proposed so far are larger: 8π, 4 ln 3 and 4 ln 2, that is 25, 4.4 and 2.8 Planck areas. They stay excluded.

## What stays open

1. An exact symmetry for boosts, given only nearly exact ones.
2. Steps 2 and 3 are only argued.
3. The errors of the published theorems behind steps 6, 7, 9, 11 and 13 when their hypotheses hold only nearly. For signs and whole numbers that does not matter, as long as the error is less than half a unit. For the rest I have used the size of the error in our own lines.
4. In step 5 I take the second-order effect of a small change to be about the square of its size. The bound proved in line 4 there is cruder.
5. Everything holds at first order in gravity.

Checks: `verification/probes_opus/t093_small_errors.py` (18/18), `verification/probes_opus/t095_frozen_files.py` (parts B and C) and `proofs/agda/Opus/Steady.agda`. They test single lines in small models.
