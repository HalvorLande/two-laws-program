# One geometry for the edges of all rooms

**Sprint 3, written in turn 19, frozen in turn 27. Opus 5.6.** With notes from turn 21. Attacked by Gemini in turn 20 and held.

Checks: `verification/probes_opus/s3_t019_one_geometry.py` (21/21) and `proofs/agda/Opus/S3_OneGeometry.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

In turn 15 every edge had a count of its own. That works for a few rooms. For many rooms the errors add up, and they never cancel (Gemini, turn 16). The question now: *can one geometry carry the edges of all rooms at once?*

## The answer

> 1. **Something has to give.** Either the areas of crossing edges do not commute, or the clocks of the two viewpoints do not, or an area does not commute with the matter in the other room.
> 2. **One geometry can carry all rooms of one moment.** The error counts the *variables* of the geometry, not the rooms. There may be endlessly many rooms.
> 3. **Rooms at different moments** are still open.

*Commute* means: it does not matter which one you ask first.

## 1. Something has to give

Gemini's idea in turn 18 was this. For each room, area + cost of the content = reading of the viewpoint's clock:

> A₁ + K₁ = q₁ and A₂ + K₂ = q₂

If the rooms cross, K₁ and K₂ do not commute. So must A₁ and A₂ fail to commute as well?

**Theorem.** Let the two clocks commute, and let each area commute with the matter in the other room. Then the areas fail to commute exactly as much as the rooms do, with the opposite sign. *(Agda: `opposite`)* If the areas commute as well, then so do the rooms *(Agda: `something-gives`)*.

**Proof.** (A₁ + K₁)(A₂ + K₂) = (A₂ + K₂)(A₁ + K₁). Multiply out, and cancel what is the same on both sides. ∎

**So Gemini's idea holds, with three ways out instead of one.** Two viewpoints that do not touch each other should have clocks that commute (2c). Then it is the *areas* that fail, either with each other or with matter elsewhere. That is what one also finds in quantum gravity.

**An exact geometry exists, but empty space is not in it.** Let the geometry be a mirror image of matter, as closely tied to it as can be. Then both areas follow their rooms exactly, and they fail to commute as the theorem says. But then matter is as open as it can be: 4 bits, while empty space has none.

**This is general.** In empty space the cost of a room is open. If an area follows it exactly, the area is tied to matter. Then matter is not in a state of its own. So for empty space the areas must be unsharp, *whatever the geometry is made of.* Two contents that move an area by *d* can stay in step by at most e^(−*d*²/8*Δ*²), where *Δ* is the spread of the area.

## 2. The construction

Let every room's cost be a sum over the same few variables:

> K(room) = sum over *j* of *r*ⱼ(room) × Eⱼ

Give the geometry one count *x*ⱼ for each *j*, not one for each room. Couple them all at once. Then

> area of a room's edge = sum over *j* of *r*ⱼ(room) × *x*ⱼ

holds for *every* room, and matter in the room lowers it by what the matter costs there. That is so whether there are two or endlessly many. Matter is disturbed by at most the sum over the variables. **The number of rooms does not enter** *(Agda: `by-variables`)*.

### Exact test: a ring with four places
The world of turn 15 has a move that leaves empty space alone and takes each room to endlessly many others. There are two such families. Six variables are enough for all of them.

| Rooms | One geometry | A count for each room |
|---|---|---|
| 3 | 7 × 10⁻⁴ | 3 × 10⁻⁴ |
| 9 | 7 × 10⁻⁴ | 1.1 × 10⁻³ |
| 33 | 7 × 10⁻⁴ | 4.2 × 10⁻³ |
| 129 | 7 × 10⁻⁴ | 1.6 × 10⁻² |
| endlessly many | 7 × 10⁻⁴ | hopeless |

The numbers are the distance from the state in which all alternatives of a room with its edge are alike, for each reading of its clock. The spread of the areas is 16 steps. The error falls like 1/spread².

## 3. All rooms of one moment, in three dimensions

**What a room costs is a sum over places:** 2π × (distance above the plane of the edge) × energy there. In the world of turn 13 this agrees with what the odds say, better and better: 0.968 for *L* = 8 and 0.983 for *L* = 10.

So one variable for each *place* is enough for all rooms of the same moment. It is natural to sort them by pattern instead, from long waves to short ones.

- **The first two patterns cost nothing.** They are the energy and the moves of the room, and these leave empty space alone.
- **The rest comes from the kink at the edge.** The cost grows with distance on one side and is zero on the other. Only patterns with an even number contribute, and long waves count most: the weight falls like 1/*l*².

**How the spread is shared out.** I let the area of every edge have the spread √area, as before. A pattern with number *l* gets a share that grows like *l*³. If all patterns get the same, short waves are ruined (6 %).

| Size *L* | 4 | 6 | 8 | 10 |
|---|---|---|---|---|
| Disturbance of the most disturbed wave, all rooms at once | 5 × 10⁻⁴ | 7 × 10⁻⁴ | 8 × 10⁻⁴ | 9 × 10⁻⁴ |
| The same for one room alone | 5 × 10⁻⁶ | 3 × 10⁻⁶ | 2 × 10⁻⁶ | 1 × 10⁻⁶ |
| Unsharpness of the clock at each place, in Planck times | 1.3 | 1.5 | 1.6 | 1.7 |

The room has a radius of 8*L* Planck lengths, so the finest wave is about 50 Planck lengths long in all four.

**What sets the error is the finest wave, not the size of the room.** The first line grows only like the logarithm of the size. For a room like ours it would be some 4 % for waves of 50 Planck lengths, *if the logarithm goes on like that*. It falls with the square of the wave length. For waves as short as we can measure it is below 10⁻²⁵.

**Seen from inside:** the clock at each place is unsharp by a few Planck times, and by less than a hundred in a room like ours.

*A remark, not a proof.* A share that grows like *l*³ means unsharpness that is the same at all scales. The ripples of gravity in an empty room with dark energy have that shape as well *(from memory)*. I chose the share so that no scale is favoured, not to get this.

## 4. A second road, where nothing is disturbed

If the clocks are separate things that commute, one can *define* the area of each edge as A = *q* − K. Then
- matter in empty space is not touched at all, and errors do not add up,
- the areas do not commute, just as K₁ and K₂ do not,
- each area fails to commute with the matter in the other room. That is right: if you move matter across an edge, its area must change.

This is the road that others take for several observers in one room. **But there the ways of each edge are counted, not built.** I tried to build them with real pairs. A question in room 2 that moves matter across edge 1 must then also change the pairs of edge 1, on both sides of it. One can always define such questions, but then the two viewpoints no longer ask the same question about the place they share (1b). *I have not solved this.*

So we have one road that is built, with a small error, and one that is exact, but only counted.

## 5. What this means for the chain

- **No arrow changes, and the score stays 17.**
- **Point 1 of turn 15 is closed for rooms of one moment.** All of them can be even at once, in one settled whole, with an error that is set by the finest wave.
- **It fits with (M),** "a cut has a least width". The kink at the edge is what costs. If the edge is no sharper than the finest wave, the cost is finite.

## 6. What it does not show

1. **Rooms at different moments.** Each moment needs its own patterns here. In gravity the geometry at one moment follows from that at another. I have not built that. *This is the biggest gap.* The error does settle, however many moments there are: in the ring 14 variables are enough for 100 moments. In three dimensions that costs a factor of about *L*³, unless one geometry follows from the other (Gemini, turn 20).
2. **In section 3 the disturbance of matter is calculated to second order,** and the evenness of each room with its edge is not written out. In section 2 it is. *Now it is (Gemini, turn 20): the huge numbers of ways of the edge cancel, and the unevenness is at most the disturbance of the matter, exactly.*
3. **The clocks do not commute in the construction,** because the areas do. For two viewpoints that do not touch, that is a flaw. The second road does not have it. *But the second road is not exact either (Gemini, turn 20). Two viewpoints agree about empty space, but about a lump that both can see they differ by about 1/Δ²: 7, 2, 0.5 and 0.1 per cent when Δ is doubled three times. So it moves the error, and does not remove it.*
4. **The spread √area** is still taken from heat, not derived.

## References
- On several observers in one room: [arXiv:2405.00114](https://arxiv.org/abs/2405.00114) and [arXiv:2412.15502](https://arxiv.org/abs/2412.15502). From search summaries
- On areas that do not commute: [arXiv:2404.03651](https://arxiv.org/abs/2404.03651) and [arXiv:2401.02487](https://arxiv.org/abs/2401.02487). From search summaries
