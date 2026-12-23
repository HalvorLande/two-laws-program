# Steps 6, 7 and 8, line by line

**Frozen in turn 95, 23 December 2026.**
- **Attacked by:** Gemini, line by line in turn 86. Since then line 2 covers charged pieces, and gravity waves may be the only light.
- **Still open:** second order in gravity, and Borchers' theorem when its hypotheses hold only nearly.

This replaces the versions of turns 85 and 87 and the arguments of turns 41, 43 and 73. It does not use C3. Letters in brackets are the side conditions of the two pages.

## What is claimed

> **Step 6.** The vacuum gives no work: energy minus momentum along any light ray is never negative.
> **Step 7.** Einstein's equation holds at first order, with *G* = 1/(4*ħη*) and one free constant, dark energy.
> **Step 8.** Everything obeys *E*² = *m*² + *p*², with one top speed, that of light.

| | Rests on | Conditions |
|---|---|---|
| Steps 6 and 8 | Q, step 5, V1 | (v), (r), (m) |
| Step 7 | Q, steps 5 and 6, V1 | (v) |

**Steps 6 and 8 come out together, in lines 1 to 6. Neither uses step 7.**

## Notation

- *K(c)* is the two-sided generator of a flat cut *c*. By step 5 it is *η* × the sum over a light front through *c* of (distance from the cut) × (curvature along the ray). Distance to the right counts positive, to the left negative.
- A **piece** is a particle or a whole body that flies freely. *E*, *p* are its energy and momentum, *v* = ∂*E*/∂*p* is its velocity. **Nothing is assumed about how *E* depends on *p*.**
- The **weight** of a piece is *η* × the total of the curvature it makes (time part of Einstein's combination). Its **flow** is the space part.
- *k* = (1, *n*) is a light ray in the direction *n*.
- **Light** stands for anything that runs along the light cone, in every direction. V1 includes that there is such a thing.

## The nine lines

**Line 1. Everything weighs.** *(Q, 5)*
World and vacuum are pure. So the average of *K(c)* is the difference of two relative entropies:

> ⟨*K(c)*⟩ = (how well can the right side tell the state from the vacuum) − (the same for the left side).

- Let *c* move to the right. The right side shrinks and the left side grows. A smaller side never tells more. So ⟨*K(c)*⟩ can only fall, and **the total curvature along any light ray, summed over a front, is never negative.**
- Take a piece that some detector can notice. Far to the right of *c* the value is positive, far to the left it is negative. So it is not constant. **Whatever can be noticed weighs something.**

**Line 2. Weight moves with its piece.** *(5, m)*
- The linear part of Einstein's combination is symmetric and conserved **for every ripple of space, by algebra alone.** So weight and flow are kept, and the flux through a front is weight − *n* · flow.
- So ⟨*K(c)*⟩ is linear in the place and the moment of the cut. By line 1 it is positive when the piece is on the right and negative when it is on the left. **Hence it is zero exactly on the path of the piece.** That fixes the ratio of the slopes: **flow = weight × velocity.**
- **Charged pieces** have a far field, which both sides notice. Its share grows without limit on each side, with the logarithm of the room. But it is the same on both sides, so it cancels in the difference (Gemini, turn 86).
- This holds up to the width of the wave packet. It grows like time × spread of velocity, and the spread can be as small as we like.

**Line 3. Light bends around everything.** *(V1, v, r)*
By line 1, a piece makes curvature along every light ray that is not parallel to its own path. By V1, light follows the curved cone. So a wide ring of parallel light around the piece is bent inward on average, in proportion to the total curvature. Light on different sides is bent to different sides.
- Shifts in space and time leave the vacuum alone, so energy and momentum are kept. Light gets a kick *δ*, and the piece gets −*δ*. Energy is kept, so *δ* is square to the difference of the two velocities. **By letting light pass on all sides, one gets kicks in all these directions.**
- The same holds for two rays of light that are not parallel.
- **The order in gravity.** The kick is of first order, so the weight changes at second order. Is the weight still kept there? Yes. Line 2 holds for every ripple, and far away space is almost flat. Before and after, the pieces are far apart, so the total is the sum of the pieces. Gravity waves carry away only third order.

**So the condition "everything can collide with everything" is not needed.**

**Line 4. One rule for everything.** *(Q, m)*
Let *f_A(p)* be the weight (or one component of the flow) of piece *A* with momentum *p*. The sum over all pieces is kept in each gentle collision. So for each pair

> slope of *f_A* − slope of *f_B* = *λ_AB* × (velocity of *A* − velocity of *B*).

At first every pair may have its own *λ*. Now take *A* and two rays of light, with three velocities that do not lie on one line. The three differences of slopes add up to zero, and so do the three differences of velocities. **Two sides of a triangle are independent, so all three *λ* agree.** Different light rays always form such triangles. So there is one *λ* for the whole world. *(Agda: `one-factor`, `one-rule`)* Adding up along the momentum:

> *f_A* = *λE* + *c* · *p* + *s_A*, **with the same *λ* and *c* for everything.** The rest *s_A* is kept in all collisions: a charge.

This needs two space dimensions. In one dimension all velocities lie on one line.

**Line 5. Light fixes the rule.** *(V1)*
Write (weight, flow) = *L*(*E*, *p*) + *s*, with one matrix *L* for everything. For light, (weight, flow) = weight × *k* by line 2, a lightlike vector. Change the momentum of light a little. A lightlike vector that stays lightlike changes only square to itself. The energy law of light says that the change of (*E*, *p*) is square to *k*, too, and otherwise free. So **every light ray is an eigenvector of *L*** (transposed, with one minus sign for time). A matrix with that property is a number times one:

> **(weight, flow) = *κ* × (*E*, *p*) + *s*.** What weighs is energy, and what flows is momentum.

*(Agda: `one-multiple`)*

**Line 6. One energy law.** *(V1, v, m)*
- Lines 2 and 5 give (*κp* + *s*) = (*κE* + *s₀*) × ∂*E*/∂*p*. Integrate: (*E* + *a*)² − (*p* + *b*)² = *m*². The shifts *a* and *b* belong to a charge that is kept. Only neutral states can be made from the vacuum, and there the shifts cancel. So they are a convention, and we set them to zero. **This is step 8.**
- No piece is faster than light (V1), so *m*² ≥ 0. Weights are positive (line 1), so *κ* > 0 and *E* > 0. Hence *E* ≥ |*p*| for every piece.
- In the end every state consists of pieces that fly apart (m), and energy and momentum add up. **So energy minus momentum along any light ray is never negative, for all states. This is step 6.**

**Line 7. The factor is 2π.** *(5, 6, V1, v)*
A shift along *k* takes the right side into itself (V1), leaves the vacuum alone, and by step 6 its generator is never negative. By Borchers' theorem, *K(c)* then changes by exactly 2π/*ħ* × (energy − momentum along *k*) per unit of shift, for all states. By step 5 it changes by *η* × total curvature along *k*. **So *κ* = 2π/*ħ*, with weight counted in units of *η*.**

**Line 8. From flat sides to single points.** *(5)*
Totals are not enough. Two densities can be kept, have the same totals and still differ at a point. But step 5 gives more: bending ⟨*K(c)*⟩ twice along the front gives *η* × curvature along *k*, summed over the flat cut *c* alone. For every wave in space and time and every ray *k* there is a flat cut that sees this wave along *k*. So the generators of the flat sides fix the curvature **along every light ray, at every point.**
- *What is the content here?* The generator of a side belongs to the quantum state of matter. It is minus the logarithm of the vacuum on that side, and knows nothing of geometry. *(ħ/2π)* × its density is the **energy density *T***. Of all densities with the right totals, it is this one that bends space.

**Line 9. Einstein's equation.** *(V1)*
Curvature along every light ray fixes the curvature up to a multiple of the metric. Einstein's combination is conserved, and so is the energy density, with the right choice of this multiple. So the multiple is the same everywhere:

> **Einstein's combination + Λ × metric = (2π/*ħη*) × *T*.** Compare with 8π*G*: ***G* = 1/(4*ħη*).** The constant Λ stays open. ∎

## What was loose before

| Gap | Where | Closed by |
|---|---|---|
| "Only energy, momentum and charges are kept in collisions." That was tested with 13 to 16 trial functions, not proved | 041, 3.3 | line 4 |
| "Everything can collide with everything" was a condition | 043, 073 | line 3 |
| Weight moves with the velocity of its piece. That was taken for granted | 073, 3.5 | line 2 |
| Kicks by gravity are of first order, so the change of weight is of second order. Everything else was first order | not noticed | line 3 |
| Steps 6 and 8 seemed to come one after the other. In truth the energy law comes first | two pages | lines 5 and 6 |
| "In the end everything consists of free pieces" was used silently | 041 to 083 | now it is condition (m) |

## What the proof takes for granted

1. **(m), in its new meaning:** in the end everything consists of pieces that fly apart, and the energy of each piece depends on its momentum only. Bodies with inner heat are fine: the heat counts as a label.
2. **V1 includes light:** something runs along the cone in every direction. Gravity waves will do. Their weight shows in the shear of light rays. For a given energy it is of first order in *G*, just as for light (Gemini, turn 86). "Curvature" then has to include the square of the shear.
3. **Unlimited room (r)** for "far apart" and "far away". Dark energy is left aside there.
4. **Borchers' theorem** for sharp sides. With the blur of V2 we use it for shifts much larger than the blur.
5. **Averages:** a wave packet of light much narrower than its distance to the piece, and kicks much larger than nothing but smaller than its spread. The rules are used for averages, and those add up exactly.
6. Everything that step 5 takes for granted, first of all weak gravity (w).

Checks: `verification/probes_opus/t085_steps_6_7_8.py` (22/22) and `proofs/agda/Opus/OneRule.agda`. They test single lines. They do not replace the proof.
