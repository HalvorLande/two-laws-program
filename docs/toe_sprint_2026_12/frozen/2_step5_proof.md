# Step 5, line by line

**Frozen in turn 95, 23 December 2026.**
- **Attacked by:** Gemini, line by line in turn 82, and the walk of lines 6 and 7 again in turn 94. Both points from turn 82 are in: (f) has a limit, and line 7 says why the exceptions can be counted.
- **Still open:** how sharp C2 really is. In a finite room this decides how far step 5 can be trusted, see the end of line 6.

This replaces the versions of turns 71, 73, 75, 81, 83 and 85. It does not use C3. Letters in brackets are the side conditions of the two pages.

## What is claimed

Take a flat cut *c* in flat, empty space. *W* is the side behind it. *K(c)* is the generator of the vacuum on that side, minus the logarithm of the vacuum state. Then, at first order in gravity:

> **K(c) = η × sum over all light rays that start at the cut and run into the side, of (distance from the cut) × (curvature at that point).**

So the generator grows linearly when the cut is moved outward along its light front. The same holds for the other side, with distance counted the other way.

**Premises:** Q, C1, C2, V1, V2, V3. **Conditions:** (w), (v), (r), (t), (f).

## Notation

- *Outward* means away from the side. An enclosing cut lies outward, or is the cut itself.
- *G(c)* = η × area of *c* + visible entropy behind *c*. In empty space it is *G₀(c)*.
- *δ* is a small change of the vacuum, *ε* its size.
- *D(c)* = η × (change of the area) + (change of the average of *K(c)*), at first order and divided by *ε*. It depends on the change *δ*, and linearly so.
- *c + r(s, 1)* is the cut moved outward by *r* and in time by *s × r*, with *s* between −1 and 1.

**The goal is D(c) = the same number for all flat cuts c.** The rest is geometry.

## The nine lines

**Line 1. There are enough small changes with an exact opposite.** *(Q, V3, v)*
Let *b* be a bounded measurement on the *other* side, with average zero in the vacuum. Weakly acting with 1 + *εb* there changes *W* to a state with averages ⟨(1 + *εb*) *a*⟩. With −*ε* we get the exact opposite. For small *ε* both are true states.
- Since nothing in *W* has probability zero, these changes come as close as we like to every first-order change of *W*.
- The relative entropy between changed and unchanged state is at most *ε*² times the square of the size of *b*.
- All of this holds for the full description of *W*, including what no finite viewpoint can see.

**Line 2. In empty space all shifted flat cuts tie.** *(C1, C2, v, f)*
A flat cut encloses its own side, so the full entropy is at most *G₀(c)*. By (f) no enclosing cut in the flat snapshot is cheaper. So the full entropy *is* *G₀(c)*. Shifts leave the vacuum alone, so all shifted flat cuts cost the same. Any other snapshot through *c* passes the place one step *r* further out at some moment between −*r* and +*r*. The cut it has there costs at most *G₀(c)*, again by (f).

**Line 3. No change dips along every snapshot.** *(Q, C2)*
Three inequalities:
- For the change +*ε*: on every snapshot, the full entropy is at most the cost of the cut one step out. Visible entropy never exceeds what the generator says. So: full entropy ≤ *G₀* + *ε* × the largest *D* that a snapshot can offer one step out.
- For the opposite change: the cut encloses its own side. So: full entropy ≤ *G₀* − *ε D(c)*.
- The full entropy is a true entropy. By line 1 the two values add up to at least 2 *G₀* − constant × *ε*².

Together: ***D(c)* ≤ the largest *D* a snapshot can offer one step out, + *h*.** Here *h* collects everything that can hide a dip. *(Agda: `opposites`)*

**Line 4. h goes to zero with enough room.** *(V2, V3, w, r)*
Three things hide a dip: the second order (constant × *ε*), the blur of C2, and the rim where the moved piece of the cut joins the unmoved rest. Put *N* copies of the change side by side, far apart. They count independently by V3. Then the dip grows with *N*. The blur grows at most like the root of the entropy of the cut, so roughly like √*N*. The rim grows more slowly than the area.
- So *h* is at most (blur + rim) / (*Nε*) + constant × *ε*, and goes to zero.
- **Gravity stays weak.** The vacuum is the state of lowest energy. So a small change costs energy only at second order, *N ε*² in total. The best *ε* keeps this far below the mass of a black hole of that size.

**Line 5. Bent snapshots do not help.** *(V1, f)*
A snapshot could be earlier at one copy and later at the next, to avoid every dip. But bending in time makes the cut's area *smaller*, already at zeroth order, by half the squared slope. What bending can win back is proportional to *ε* × slope. The difference is at most of order *ε*². *(Agda: `bending-gains-little`)* Bends sharper than the blur of V2 do not count, see (f) below.
So for each single change: ***D(c)* ≤ the largest *D(c + r(s, 1))* for one *s*, + *h*.**

**Line 6. D(c) is an average of values further out.** *(v)*
First let the room grow, for each change by itself. Then *h* goes to zero, and line 5 says: no change makes *D* smaller at every step *s*. The changes form a linear space. So by the theorems of Hahn-Banach and Riesz there are fixed weights for the values of *s*, adding up to one, such that

> *D(c)* = weighted average of *D(c + r(s, 1))*, **for all changes at once.**

The weights need not be unique. Pick one choice. Shifts leave the vacuum alone, so the same weights work everywhere, and the step can be repeated as often as we like. For *n* steps, the change must be made by acting beyond the last cut (line 1).
**In a finite room** a small *h* remains. After *n* steps the errors have added up to at most *n × h*. *(Agda: `errors-add-up`)* A shorter step hides less, because more copies fit next to each other. So only the length of the whole walk counts: the error is about 2 × √(error of C2) × (length of the walk) / (size of the room). The numbers are in `8_small_errors.md`.

**Line 7. Far away nothing is left that depends on the cut.** *(Q, V1, V3, v, w, t)*
The walk moves outward step by step, on average in one fixed direction *s̄*.
- **If that direction is spacelike,** the cut runs away from the change, and no signal can follow. Outside the far cut nothing has changed. World and vacuum are pure, so the entropy inside has not changed either.
- **If it is lightlike,** the cut runs along one light front. Only matter that rides along with this front for ever can still be there. Average over the length of the walk: only states that do not change under shifts along this front survive.
  - A state that rides along two different fronts does not change under the difference of the two shifts. That is a shift in space. Things far apart are independent, so only the vacuum has this property.
  - So the riding parts for different tilts of the cut have nothing in common. **Hence at most countably many tilts are exceptions.** (For any one change, the riding parts for different tilts are at right angles to each other. Their squares add up to at most one, so only countably many can differ from zero.) *D* changes smoothly with the tilt. So nothing is left for any tilt. *(Agda: `no-exception`)*
  - **This needs a second space dimension, (t).** In one dimension there is nothing to tilt, and matter that moves only one way can gravitate wrongly without being noticed.
- **The area far away** may be left with a change that is the same for all neighbouring cuts. By (w) nothing else is left.

**So *D(c)* is the same number for all flat cuts *c*.**

**Line 8. Geometry.** *(C1, V1, V2, w)*
Go from the cut into the side along the light front. At first order, the change of area bends by minus the curvature, summed over all rays. The left-over constant of line 7 does not bend. So the change of ⟨*K*⟩ bends by η × curvature. Deep inside, no part of the change is left behind the cut, so ⟨*K*⟩ and its slope go to zero there. Adding up twice gives η × distance × curvature. The blur of V2 changes nothing for matter further from the cut than the blur width.

**Line 9. All states, both sides.** *(Q, V3, v)*
Line 8 gives the average of *K(c)* for every small change, so it gives what *K(c)* does to the vacuum. A measurement on one side that gives zero on the vacuum is zero, since nothing has probability zero. So *K(c)* is fixed, for all states. The other side has the same cut with the same area, and the vacuum is pure. So it obeys the same law, with distance counted the other way. **The two-sided generator must be put together from the two sides.** It gives zero on the vacuum, so the vacuum alone does not fix it. ∎

## What was loose before

| Gap | Where | Closed by |
|---|---|---|
| Bent snapshots: the next cut would be a bent one, and for bent cuts nothing ties | 073, point 3 | line 5 |
| How the small error adds up on the way to far away | left open in 075 | line 6 |
| "A packet does not ride along a front for ever." That was assumed for all matter | 073, end of 3.3 | line 7, tilting |
| The rim of the moved piece. In four space dimensions it cannot be made cheap for a single change | not noticed | line 4 |
| Weak gravity seemed to leave a floor of about one blur width over the distance | 075, 3.1 | line 4. There is no floor |
| Area far away was taken to be unchanged | 073, point 4 | lines 7 and 8. A constant may be left over, and (w) must say so |

## What the proof takes for granted

1. **C2 as a rule.** It may be blurred, but by no more than about the root of the entropy of the cut. For this worst case we need unlimited room. A room like the visible universe is then enough only for very small things.
2. **(f)**: in empty space a flat cut is the cheapest at its own moment, and bending in time does not make it dearer. Exact for area. **For the visible entropy it holds only for bends gentler than the blur of V2** (Gemini, turn 82). Sharper bends in time can make it larger, by an amount that grows with the number of particle species. So the blur must not be finer than about √(number of species) Planck lengths.
3. **Smooth response:** *D* changes smoothly with the change, the place and the tilt. This is part of (w).
4. **Far-away rest:** far from a small change, areas change at most by a constant. This now has to be written into (w).
5. **Standard mathematics:** theorems of Hahn-Banach and Riesz, mean ergodic theorem, the focusing equation for light rays at first order.
6. The generator is treated through its averages. Questions about domains of unbounded operators are left aside, as usual in a physics paper.

Checks: `verification/probes_opus/t081_step5_line_by_line.py` (26/26) and `proofs/agda/Opus/Walk.agda`. They test single lines in small models. They do not replace the proof.
