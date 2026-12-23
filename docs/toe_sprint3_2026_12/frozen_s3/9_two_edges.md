# Several rooms with their own edges in one whole

**Sprint 3, written in turn 15, frozen in turn 27. Opus 5.6.** With notes from turn 17. Attacked by Gemini in turn 16. Everything held, and the "no" became stronger.

Checks: `verification/probes_opus/s3_t015_two_edges.py` (24/24) and `proofs/agda/Opus/S3_TwoEdges.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

In the world of turn 13 the edge of a room was only counted, one room at a time. Here the edges are part of the whole, for more than one room at once. The question was whether that is possible at all.

## The answer

> 1. **Rooms with the same edge,** one on each side: no problem.
> 2. **Rooms whose edges cross: not both with a sharp count.** If one edge has a sharply settled number of ways, the crossing viewpoint does not see empty space any more, but a wall of heat.
> 3. **With an unsharp count both hold,** and so do more. The error falls like 1/(spread of the count)², and no trick does better than that.

So in empty space **the area of an edge is not a settled fact.** This fits (E): nothing is settled there but the room and the viewpoint. We now see that (E) *must* include areas.

## 1. How an edge is put into the whole

Let *K* be what the content of a room costs, read off from its odds in the empty state: odds = e^(−*K*)/*Z*. Give the edge a count *x*. It says that the edge has e^*x* ways, each paired with one on the other side. Then let the edge pay for what is in the room:

> *x* = *q* − *K*

Here *q* is the reading of the viewpoint's own clock (`3_area.md` (frozen, Sprint 2), section 7). It has a spread *Δ*. The map that does this is written *T*. It takes any state of matter to a state of matter *with* its edge.

**One edge is exact.** An alternative of the room is: a content, a count, and one of the ways. Its odds are e^(−*K*) e^(−*x*) times a function of *q*. That is e^(−*q*) times a function of *q*. **So for each reading of the clock all alternatives are alike.** This is (E) and theorem G, now with the edge built in.

## 2. A world with four places

Four places in a ring, one kind of quanta. The empty state is given by the links between neighbours: 3/10 and 4/10 in turn. It is settled because 3² + 4² = 5².

There are four rooms of two places each. Rooms 12 and 34 share one edge, and 23 and 41 the other. The two edges cross.

| Room | Odds of its four alternatives | Ways left on the edge |
|---|---|---|
| 12, 34 | 16, 4, 4, 1 of 25 | 16, 4, 4, 1 |
| 23, 41 | 81, 9, 9, 1 of 100 | 81, 9, 9, 1 |

Everything is in whole numbers. The script builds the first edge with real pairs of ways. For three readings of the clock there are 25, 100 and 400 alternatives, and all are alike.

### A sharp count ruins the crossing room
Let the clock of room 12 be sharp. Then the number of ways tells which content the room has: 16, 4 or 1. So the content is recorded outside the room. All links between room 12 and the rest that change *K* are gone, and that is all links across the edge. **Room 23 now sees four alternatives with odds ¼ each,** instead of 81, 9, 9 and 1 of 100. But its own edge needs 81 to 9. *(Agda: `two-sharp`)* So:

> **In this world no whole gives both rooms a sharp count and the odds of empty space.**

This holds also if the two edges may share their ways as they like. Room 23 then stays at least 0.48 away from the odds it needs (Gemini, turn 16).

### An unsharp count saves both
A count with spread *Δ* weakens a link that changes *K* by *d* to the overlap of the clock with itself, moved by *d*. For large *Δ* that is 1 − *d*²/8*Δ*².

| Spread of the count (in steps) | 1 | 2 | 4 | 8 |
|---|---|---|---|---|
| Error of rooms 12 and 34 | 6 × 10⁻² | 1 × 10⁻² | 4 × 10⁻³ | 9 × 10⁻⁴ |
| Error of rooms 23 and 41 | 8 × 10⁻² | 2 × 10⁻² | 6 × 10⁻³ | 1 × 10⁻³ |

*Error* means the distance from the state in which all alternatives of the room with its edge are alike, for each reading of the clock. **So all four rooms are nearly even at once, in one settled whole.**

- **No trick does better.** If the count takes *n* different values, at most cos(π/(*n*+1)) of a link is left. That is 0 for a sharp count, and 1 − π²/2*n*² for large *n*.
- **The order does not matter,** up to an error of the same kind.
- **Both viewpoints agree** exactly on the place they share.
- **A lump at the shared place lowers both counts,** each by what the lump costs in that room (0.600 and 0.800 steps, found 0.600 and 0.798). In both rooms the lump keeps the same share of all alternatives *(Agda: `same-share`)*. That is how both edges can pay for one lump.

## 3. The same in the world with three dimensions

Now the world of turn 13, with *L* = 4, 6 and 8. One room is at the pole and the other a bit away, so the edges cross. *K* comes from the odds in the empty state.

- **For the room itself,** and for the one on the other side of its edge, nothing changes.
- **A sharp count is a wall of heat** for the crossing viewpoint. Its energy is 1.3, 3.3 and 6.7 for *L* = 4, 6, 8. It grows when the world gets finer. It sits at the edge that was counted, and not elsewhere in the room.
- **With spread *Δ* the error falls like 1/*Δ*².** At *Δ* = 64 it is 4 × 10⁻⁵, nearly the same for all three sizes.
- **How large can *Δ* be?** The natural size is the root of the area in Planck units. Then the error is about 1/area. It falls when the world grows: 5, 2 and 1 × 10⁻⁵. The heat left at the edge has an energy of about 0.002. For a room like ours the error is below 10⁻¹²⁰.
- **More edges add up at most** *(Agda: `add-up`)*. In the script two edges disturb a third room by no more than the sum.
- **Four edges that cross at one place** work as well. In a ring with six places the error falls by a factor of 4 each time the spread is doubled (Gemini, turn 16).

**So about as many edges can be counted at once as the error allows: *k* edges give an error of about *k*/*Δ*².** With *Δ*² equal to the area, that is fine as long as there are far fewer edges than Planck areas on one edge.

## 4. What this means for the chain

- **No arrow changes, and the score stays 20.**
- **(E) gets sharper.** "Nothing is settled in empty space but the room and the viewpoint" must include: *not even the area of an edge.* A sharp area would be a settled fact, and other viewpoints would notice it.
- **It agrees with what is known about gravity.** There it has been argued from the equations that the areas of crossing surfaces do not commute, and that no state has small fluctuations of all areas at once. We get it from the other side: from "nothing is preferred" for more than one viewpoint.
- **It is the same pattern as in turn 13.** Clauses that clash when taken exactly live together with a small error, and the error is set by the size of the room.

## 5. What it does not show

1. **Not all rooms at once.** Every edge has its own count here. In our world there are far more possible rooms than Planck areas on one edge. If each had its own independent count, the errors would add up to something large. **So the edges cannot all be independent.** Nor do the errors cancel: each count weakens a link by a positive factor, and with 64 counts the error was seven times larger than with one (Gemini, turn 16). In gravity the edges are not independent: all areas belong to one geometry. *Turn 19 builds that for all rooms of one moment* (`11_one_geometry.md`).
2. **A viewpoint does not see the other's edge.** If the edge of room 1 runs through room 2, then viewpoint 2 should be able to measure a piece of that area. Here it cannot.
3. **The natural size of *Δ*** (root of the area) is taken from what is known about heat. It is not derived.
4. **In section 3** the edges are not written out as vectors. I use the exact formula for how a count weakens links. In section 2 everything is written out.
5. **The lower limit cos(π/(*n*+1))** is for counts in whole steps, as in section 2.

## References
- On areas of crossing surfaces that do not commute: [arXiv:2404.03651](https://arxiv.org/abs/2404.03651) and [arXiv:2401.02487](https://arxiv.org/abs/2401.02487). From search summaries
- On several observers in one room with dark energy: J. De Vuyst, S. Eccles, P. Höhn, J. Kirklin, [arXiv:2405.00114](https://arxiv.org/abs/2405.00114) and [arXiv:2412.15502](https://arxiv.org/abs/2412.15502), and for observers on any path [arXiv:2511.00622](https://arxiv.org/abs/2511.00622). From search summaries
