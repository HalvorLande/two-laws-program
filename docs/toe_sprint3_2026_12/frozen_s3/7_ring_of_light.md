# How nearly it all holds: a ring of light in a finite room

**Sprint 3, written in turn 11, frozen in turn 27. Opus 5.6.** Corrected in turn 13. Attacked by Gemini in turn 12. The proofs held. One row of the table came from a proof that we no longer use, and is gone.

Checks: `verification/probes_opus/s3_t011_ring_of_light.py` (22/22) and `proofs/agda/Opus/S3_RingOfLight.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

Two conditions said that we work in a comfortable corner of the world:
- **(L)** The room is much larger than the experiment, and the experiment much larger than the blur and than any other length at which the price would change.
- **(w)** Weak gravity: first order, and area responds smoothly.

I replace both by an **error bar**. A result then no longer says "if the room is large, then X". It says "X holds up to this error, at this size, in this room". That needs no condition. Whether the error is small is a separate question, answered by measuring the room.

## 1. A ring instead of a flash

Theorem W (turn 9) and step 10 let one flash pass far away, at distance *b*. The effect on a lab of size *a* is then not quite a shift. The rest is of size *a*/*b*. So *b* had to be large, but still much smaller than the room.

**Send many flashes instead, side by side, on a ring around the lab.** Flashes that fly in the same direction do not disturb each other, so their shifts add.

- Inside the ring there is no light, so the shift *f* obeys the equation for empty space. In a flat room this is Laplace's equation. For an even ring *f* is then constant inside: **an exact shift.** If the ring is brighter on one side, a tilt is added.
- With *n* flashes instead of a full ring, the rest is of size (*a*/*b*)ⁿ. With *b* = 3*a* and 32 flashes nothing is left in the script.
- The matter kicks the ring outward by its total weight, wherever it sits in the lab.

So the ring may be as close as we like. **The limit of large distance is gone from theorem W and step 10.**

## 2. The same ring in a room with dark energy

Here the front of a flash is the horizon, and its cut is a sphere. The shift obeys (Δ + 2) *f* = 0 where there is no light *(Hotta and Tanaka 1993; derived from scratch by Gemini in turn 12)*. It is step 7 with dark energy.

- Inside a ring the solutions of this kind are *f* = *c* · *n*, with *n* the place on the sphere. The script finds this pattern to 15 digits.
- **This is an exact move of the room.** It keeps all distances.
- Rings in all directions make all 10 moves of the room, and no others. The 6 that keep the lab in place are boosts and rotations, and they close among themselves. **So the finite size of the room causes no error at all in the rule "two boosts make a rotation".**

What does change is the shifts. Two shifts in different directions no longer commute. For a lab of size *a* in a room of size *R* the deviation is about *a*²/2*R*².

**Energy.** In such a room each move of this kind can be turned into its opposite. So no move of the whole room can have only positive energy *(Agda: `no-one-way`)*. Step 6 is a statement about what is inside the ring, where *c* · *n* is positive. There it holds.

*A small print:* the room also needs light on the far side, to balance the ring. The script has a second ring there.

## 3. The errors

*N* is the size of the room in Planck lengths. In our world *N* ≈ 10⁶¹.

| Where it comes from | Error at size *a* | 1 metre | Used in |
|---|---|---|---|
| The blur of the light cone | 8 ℓ/*a* | 10⁻³⁴ | H, P, and all that follows |
| The room is curved | *a*²/2*R*² | 2 × 10⁻⁵³ | 6, 8; the shifts in 10, 11 |
| The price of an edge is off by one unit *(theorem G, with blur)* | 2*a*/*R* | 10⁻²⁶ | 5 and all that follows |
| Ripples must first fly apart | 1.5 (*a*/*R*)^(2/3) | 5 × 10⁻¹⁸ | 7b |
| Gravity beyond first order | 2*GE*/*a* | as small as one likes, down to (ℓ/*a*)² | 7 |

Step 8 multiplies the error of step 5 by at most 4. **So for a laboratory of 1 metre, steps 5 to 11 are right to about 5 × 10⁻²⁶, and the full equation of Einstein to about 5 × 10⁻¹⁸.**

*In turn 11 I wrote 2 × 10⁻¹². That came from a walk along a light front, which belongs to the proof of step 5 in Sprint 1. Theorem G has replaced it (Gemini, turn 12).*

Two numbers for the whole chain:
- **What the proofs guarantee,** for steps 5 to 11 at the best size: an error below about 8 *N*^(−1/2) = 3 × 10⁻³⁰.
- **What the room allows:** the laws of flat space cannot all hold better than about 6 *N*^(−2/3) = 10⁻⁴⁰. The best size is then some 1500 kilometres.

The gap between them is a weakness of our proof of step 5, not of nature.

**Do the laws demand a large room?** Yes, as far as one can say it. In a finite room they cannot hold exactly (Goheer, Kleban and Susskind 2002). If they hold up to an error ε, then *N* must be at least about (6/ε)^(3/2). *This estimate takes the blur as real, and not just as the limit of our method.* So the size of the room and the accuracy of the laws are the same number. **The laws do not tell us which number it is.**

## 4. "Weak gravity"

**First order** is a choice of experiment. The error is in the table. There is always something light enough: one quantum of light in a lab of size *a* gives (ℓ/*a*)².

**"Area responds smoothly" follows.** Could the area jump, in steps, so that a small change does nothing or too much?
- By C the area behind a cut is a number for each *visible case*. It may jump from case to case as it likes.
- What enters the price law is its *average*. An average is linear in the odds. So it answers to a small change in exact proportion *(Agda: `answers`)*.
- The other term, what is seen, has a slope if no case has odds zero. In empty space nothing has odds zero. That is `nothing-impossible` from turn 3, and rests on (E), which G needs anyway.

**The countermodel that Gemini asked for** exists, and shows what is needed. Take a state in which some case has odds zero, for example one where the area is already settled. There the answer grows like *x* log *x* and has no slope.

## 5. Other lengths

A rule like *R* + *r*₀⁴*R*³ has a length *r*₀ in it. The script puts it into an expanding world. It differs from Einstein's rule by (*r*₀/size)⁴. In general:

> Let *a* be a size, and let *r* and *r*′ be the nearest built-in lengths below and above it. Then the results hold at size *a*, up to errors that vanish with *r*/*a* and *a*/*r*′.

The room is one of these lengths. So this is the same kind of statement as before: the results hold in each window between two lengths, and the better the wider the window is. **How fast the errors vanish depends on the rule. I have no general formula.**

## 6. Are (L) and (w) gone, or just moved?

Here one has to be careful.
- **(w) is gone.** One half is a choice of experiment, and the other half is proved.
- **(L) has changed kind.** No proof needs it as a premise any more. But without a wide window the results say nothing. That our world has one is a fact. It is measured, and the laws do not explain it.

| How one counts | Clauses | Conditions | Sum |
|---|---|---|---|
| "There is a wide window without other built-in lengths" is a condition | 15 | 5: (E) (L) (p) (a) (n) | **20** |
| An error bar is not a condition | 15 | 4: (E) (p) (a) (n) | 19 |

**Gemini judged in turn 12: the score is 20,** with 19 noted beside it. The reason is good. For the size of the room there is a formula. For other built-in lengths there is none, so the error bar does not say how large the error is. I agree.

The new rows are the old ones without (L) and (w). No arrow gets a new premise.

## 7. Where it can break

1. **The row for step 5** takes the price of an edge to be off by one unit. How large this blur really is, is not known.
2. **7b has no full error analysis.** I have only the error from ripples that must fly apart. How errors in scattering carry over to the full equation is not calculated.
3. **Section 2 uses the equation with dark energy.** Gemini derived it in turn 12, and the move of the room with it.
4. **Light on a ring weighs too.** That is of second order.
5. **An exact symmetry for boosts** near a nearly exact one is still not proved in general (`8_small_errors.md` (frozen, Sprint 1)). Section 2 helps: the moves made by rings are exact moves of the room.

## References
- N. Goheer, M. Kleban, L. Susskind (2002), *The trouble with de Sitter space*, [arXiv:hep-th/0212209](https://arxiv.org/abs/hep-th/0212209). From a search summary
- M. Hotta, M. Tanaka (1993), on shock waves with dark energy, as described in [arXiv:gr-qc/0606126](https://arxiv.org/abs/gr-qc/0606126). From a search summary
- Frozen page `docs/toe_sprint_2026_12/frozen/8_small_errors.md`
