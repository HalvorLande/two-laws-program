# One geometry for all rooms at all moments, and what an edge counts

**Sprint 4. Frozen in turn 23. Opus 5.6.** Written in turns 11, 13 and 15, attacked by Gemini in turns 12, 14, 16, 18, 20 and 22. No outside physicist has checked this.

**No row of the chain rests on this page.** It is about the finite picture: how the rooms of different viewpoints, at different moments, fit together.

**Words.** The *cost* K of an alternative of a room is −ln of its odds in empty space. By *flow* it is 2π × (distance from the edge) × (energy). The *openness* S is the mean of K in empty space. By J it is a fixed number times the area of the edge. The *factor* is (spread of K)² / S.

## 1. Geometry cannot be a thing of its own

> **Theorem.** Let the whole consist of matter and a geometry, each with alternatives of its own, and let each move act on both. If every move leaves the whole alone, then matter is in its empty state, and matter and geometry share nothing.

*Uses* C, *rel*, and (E) through G: only the empty state of matter is left alone by all moves.

1. Look at matter alone. Its table of odds is left alone by every move, since the whole is.
2. Take all states of matter that have the same odds *p* > 0. *(Matter by itself has a list of independent states, with odds that add up to 1.)* There are finitely many independent ones, at most 1/*p*. The moves carry them into each other.
3. Finitely many states cannot carry a boost. Let *N* be the generator of a shift along a light ray, or of a turn that keeps a light ray. A boost by *s* turns *N* into e^*s* × *N*, but it does not change which values *N* can have. A finite list of numbers that stays the same when all are multiplied by e^*s*, for every *s*, holds only zeros. So *N* = 0. These moves together give all the others. *(In flat space the shifts alone do not, Gemini, turn 12.)*
4. Only the empty state of matter is left alone by all moves. So it is the only one with odds above zero. A part that is settled by itself shares nothing with the rest. ∎

**And if matter and geometry cannot be split into two parts?** Then line 2 does not bite. But by step 6 neither part has energy below zero, and the whole has none at all. So each part has none, and again they share nothing (Gemini, turn 12).

**In words:** if geometry were a second thing beside matter that kept track of it, empty space would not be empty. A geometry that keeps track of matter must be *made of* what is there.

**This corrects Sprint 3.** Page 11 there built such a geometry beside matter and said that long waves are hardly disturbed. It is the other way round: they are disturbed most. See `withdrawn.md`.

## 2. The geometry that is made of what is there

> **A = q − K:** the area of an edge is what the far end reads, minus what the room costs.

**Claim.** To first order in the strength of gravity there is one function of place and moment that gives the area at every edge, at every moment, for every viewpoint.

**Proof, for edges that are flat and parallel.** Let *u* and *v* run along the two directions of light, and let *uu*, *vv*, *uv* be the energies summed over the plane.
1. By step 7 the area bends as ∂*u*∂*u* A = −*uu*, ∂*v*∂*v* A = −*vv*, ∂*u*∂*v* A = +*uv*, in units with 8πG = 1.
2. These three can be solved together exactly when energy is kept: ∂*v uu* + ∂*u uv* = 0 and ∂*u vv* + ∂*v uv* = 0.
3. Then it does not matter through which moments one goes from one edge to another *(Agda `S4_AnyRoad: any-road`)*.
4. Integrated from the edge to the far end, line 1 gives A = far value − sum of (distance from the edge × energy). By *flow* that sum is what the room costs. ∎

| Test | Result |
|---|---|
| Four ways from one edge to another, five random waves | differ by 3 × 10⁻⁷ |
| The same if a fifth of the pressure is left out | differ by 0.38 |
| A = far value − cost, at six edges at six moments | misfit 10⁻⁶ |
| Six curved, tilted and crossing rooms at different moments, two moving lumps and a ripple (Gemini, turn 12) | Einstein's equation holds along one solution, to 4 × 10⁻⁷ |

*For a curved edge in flat space* the area alone depends on how places are named. What does not is the area at a fixed volume, and that is what the last test compares. *That the area at a fixed volume then matches the cost, to 2 × 10⁻¹⁴, tests only the calculation: it is an identity that holds for every geometry. The number that tests physics is the one in the table.* At the edge of a room with dark energy this extra care is not needed.

**At all orders.** With 7b in full there is still one area function, whichever way one goes. But the simple formula A = q − K fails when ripples pull on each other, at the fourth power of their strength (Gemini, turn 12, two ripples that collide head on). Strong flat waves also pull light together until the area is zero after a finite time. There the one function ends.

**Three worries that came to nothing**
- *Light from one edge meets another edge.* Then the two areas do not commute. But all areas are questions about one state, and nothing has to be made less sharp to fit in one more room or moment.
- *Slow growth of the blur, like √(Planck length × time).* It does not happen. *K* does not change in the time of its own viewpoint, so the area of its edge commutes with itself at all moments *(Agda: `own-time`)*. A free thing spreads because its place does not.
- *Matter in two places at once.* Each alternative has its own function. There is one question with two answers, not one geometry in the middle.

## 3. What an edge counts

**The edge has no ways of its own.** If matter in the whole is settled and left alone, it shares nothing with extra ways. Then the odds of (alternative, way) are products, and extra ways cannot make unlike alternatives alike *(Agda `S4_NoOtherWays: beside`)*. The ways of an edge are the short waves of what is there. D and J never mention anything beside matter.

- **All alternatives of a room with the same reading of K have the same odds,** e^(−K). That is exact, for every room at every moment, in one and the same settled whole.
- **Content takes away ways.** Of N(K) alternatives with cost K, those with a lump of sharp cost κ in the room are N(K − κ), e^(−κ) times as many to first order.
- **When is "the same reading" right?** A room left to itself keeps its reading, by *flow* and 0b alone. That covers lumps that arise by themselves. A lump put in by hand raises the reading. To compare an empty room with one that holds a mass one needs step 7: area + cost is the same in both (Gemini, turn 14).

**Rooms that cross** need nothing new. A question in the overlap is one question, with the same odds from both rooms *(Agda: `same-answer`)*.

**One limit.** No lump has a sharp cost in two rooms, unless the two costs are equal: with a sharp cost κ the odds are 1/(1 + e^κ), and the odds are the same from both rooms *(Agda: `sharp-twice`)*. What does hold for both is that the missing openness is the mean cost.

## 4. The factor one

Put a mass M in the middle of a room with dark energy. With *x* = 2πM / S, Einstein's equation gives

> area / area of the empty room = 1 − x − x²/2 − 5x³/8 − …

The first term is step 7. The second says: **spread² of K = openness, factor one.** This holds in every dimension of space from two up (Gemini, turn 14). The radius of an edge is then unsharp by 0.28 Planck lengths, whatever the size of the room.

**Free matter does not give one by itself.**

| Short waves cut off how | Factor |
|---|---|
| Spin one half, alike in all directions | 0.19 |
| Spin 0, alike in all directions | 3.6 |
| Only waves *along* the edge | 1.0 |
| At a fixed distance from the edge, the same for all who move (Gemini) | 3 |

So the factor one is a demand from Einstein's equation on the short waves. It follows from 7b and is no new condition.

**A finite world that meets it.** Five kinds of matter with spin one half and eighteen without spin, with a plain cut. The factor is 0.980, 0.995 and 1.000 for sizes 16, 32 and 64 (Gemini, turn 18), for all edges at once. Boosts leave the empty state alone, exactly, so it is the same for moving edges (Gemini, turn 16). *These numbers of kinds are an example. They say nothing about which matter there is.*

**Third order.** Einstein's 5/8 comes from the hole that forms when the mass is large: the room can shrink to a third of its area and no further. In a world with fixed places no hole forms. Counting there gives 1/2 for waves along the edge, and 0.82 for the mix. In two dimensions of space Einstein, too, gives 1/2 (Gemini, turn 14).

**Places that do not bend cannot obey J2.** By J2 the price per area is the same in every state. A lump takes away ways. If the edge keeps its area, the price has changed *(Agda `S4_MixedKinds: fixed-places`)*. So a world with fixed places obeys J2 only as far as the lump is small beside the openness of the edge. For a gram one metre from the edge of a room like ours that is one part in 10⁸². **This is where our finite worlds end and gravity begins.**

## 5. What this does not show

1. **No finite world with places that bend is built.** That is the open problem of quantum gravity, and we have not solved it.
2. **No finite world with forces at every place** is built either. Only free matter was counted.
3. **Clocks.** Two viewpoints that both see a lump still differ by about 1/Δ² (`frozen_s3/11_one_geometry.md`).

## References
- J. de Boer, J. Järvelä, E. Keski-Vakkuri, [arXiv:1807.07357](https://arxiv.org/abs/1807.07357), on spread and openness. *From a search summary*

Checks: `s4_t011_two_moments.py`, `s4_t013_ways_of_the_edge.py`, `s4_t015_all_edges.py`, `S4_AnyRoad.agda`, `S4_NoOtherWays.agda`, `S4_MixedKinds.agda`. Gemini's: `s4_toe_t012`, `t014`, `t016` and `t018`.
