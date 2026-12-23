# One finite world in which all 15 clauses hold, up to stated errors

**Sprint 3, written in turn 13, frozen in turn 27. Opus 5.6.** With notes from turn 15. Attacked by Gemini in turn 14 and held. Three of the 15 clauses (0d, 0h, 2d) have since turned out to carry nothing. That they hold too does no harm.

Checks: `verification/probes_opus/s3_t013_one_world.py` (29/29) and `proofs/agda/Opus/S3_OneWorld.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

At the end of Sprint 2 the largest open objection was: *there is no known world in which all clauses hold, not even nearly. For each group there is one, for all at once there is none.* Here is one.

## 1. The world

- **The room.** Space is a sphere with three dimensions, and it expands. This is a room with dark energy (de Sitter space).
- **What lives there.** One kind of matter with spin one half and no mass, and its antimatter.
- **It is finite.** Only waves with energy up to *L* + 3/2 are kept (in units of 1/radius). I call the waves with equal energy a *shell*. There are 2(*L*+1)(*L*+2)(*L*+3)/3 single states, so the whole world has 2 to that power many. For *L* = 8 that is 2⁶⁶⁰.
- **The whole** is in one settled state: the empty one, with no quanta.
- **A viewpoint** sits at a place, faces some way, moves somehow, and has half of the sphere as its room. The edge of the room is its horizon.
- **The law of motion** is that of free quanta. There is one, and it is the same for all.

**Everything is explicit.** Every state, move and room is a finite matrix that the script writes down. The same world is computed in two ways: with all directions (*L* up to 10), and sorted by spin about the pole (*L* up to 64). For *L* = 8 both give the same numbers.

## 2. Why the moves nearly fit

A room of this kind has 10 moves: 6 turns and shifts on the sphere, and 4 boosts. It is known that no finite quantum world can have all ten exactly. So where does the error sit?

> **Theorem.** In this world
> 1. the 6 turns and shifts are exact,
> 2. all 10 moves leave the empty state exactly alone,
> 3. two boosts make the right turn, **exactly, for every state with no quantum in the last shell.**

**Proof.** A boost is *k* = ½(*X e* + *e X*), with *e* the energy and *X* one of the four coordinates on the sphere.
- *X* changes the energy by one step up or down, or turns a positive energy into the same negative one. In the second case the two terms of *k* cancel. So a boost never mixes matter with the filled sea. That gives 2.
- So a boost moves a quantum by exactly one shell. Below the last shell, the cut-off world and the endless one agree. That gives 3. By the same reason, any chain of *p* moves is exact for all that starts at least *p* shells below the last *(Agda: `exact-below`)*.
- Turns stay within a shell. That gives 1. ∎

**So the misfit is no smear over the whole world. It sits in the last shell,** at the smallest lengths the world has. A lump of a given size hardly reaches it, and the less so the larger *L* is.

## 3. The 15 clauses

All in the same world with *L* = 8. The last column shows how the error falls when the world grows.

| Clause | What is tested | Error, *L* = 8 | For larger *L* |
|---|---|---|---|
| **0a** settled whole | The whole is in one clear state. A room is exactly as open as all the rest | exact | |
| **0b** nothing outside | Moving the whole does nothing, for all 10 moves | exact | |
| **0c** finite: questions | Finitely many states | exact | |
| **0d** finite: reach | What gets further than light | 5 × 10⁻⁴ | 4 × 10⁻⁹ at 64 |
| **0e** faces some way | Half a turn makes the smallest thing another. A full turn changes its sign | exact | |
| **0f** can move | Two boosts, forth and back, are the right turn | 2 × 10⁻³ | 3 × 10⁻⁴ at 10 |
| **0g** really open | No list of answers fixed in advance gives the shared odds: 2.41, where 2 is the limit | holds | the same |
| **0h** gets settled | A flash tells which way a spin points, and leaves the room. The part that can be called back | 2 × 10⁻⁴ | 5 × 10⁻⁹ at 64 |
| **0i** two are enough | Two alike things change each other little by little. No third is touched | exact | |
| **1a** the same | A few rooms together reach every single state. Nothing is left that nobody can see | exact | |
| **1b** fits together | Two viewpoints about what both can read | 2 × 10⁻⁵ | 7 × 10⁻⁶ at 10 |
| **2a** nothing preferred | What comes next for a moving viewpoint is the moved version of what comes next for one at rest | 3 × 10⁻³ | 6 × 10⁻⁴ at 10 |
| **2b** nothing ruled out | Every question in a room has odds above zero, also the rarest | exact | |
| **2c** at hand | What two regions share that do not touch, compared with the price of their edges | 1 × 10⁻³ | 4 × 10⁻⁵ at 64 |
| **2d** stays settled | The most that any act inside the room can do to the flash, at any later time | 1 × 10⁻² | 7 × 10⁻⁵ at 64 |

**So no contradiction can be derived from the 15 clauses, unless the argument needs them to better than these errors** *(Agda: `no-proof`)*. The errors fall as the world grows, in every row that has one.

**Worlds that should fail do fail.** A settled direction everywhere breaks 0b. Warmth everywhere breaks 0a and 2a. Newton's law of motion breaks 0d, at every size.

### How to read some rows
- **0h and 2d** are two readings of one number. The flash that has left the room is what settles the fact. Nobody in the room can bring it back.
- **2c.** The clause says "whatever else is known". The whole is settled, so what two regions share is the same whether nothing else is known or everything. With a part of the belt in between known, it falls in the same way (Gemini, turn 14: from 2.5 × 10⁻³ to 1.3 × 10⁻⁵). *Only the share of the price falls.* What is shared does not go away: it stays at about 0.005, as it does for matter without mass.
- **0f, 2a, 0d** depend on the question. For lumps with sharp edges the error falls slowly. That is the blur.
- **0i and 0c could not fail here** (Gemini, turn 14). 0i holds as something that *can* be done to two things in any quantum theory with complex numbers. In this free world nothing does it by itself. 0c holds because the world is made finite.
- **1a** has the usual exception: whether the total number of quanta is even or odd cannot be told by anyone, so it counts for nothing.

## 4. What else holds there

- **Warm edges.** The odds for a lump in a room are those of a warm room, with the temperature 1/2π that goes with a boost. The error in the odds is at most 9 × 10⁻⁴ at *L* = 8 and 16, and 4 × 10⁻⁶ at 64. The temperature that fits best is off by 3 per cent at *L* = 8, and by less than a tenth of a per cent at 64.
- **The price of a cut** grows like (*L* + 3/2)², so like area in units of the blur. The factor is 0.40 at *L* = 8 and 0.37 at 64.
- **Matter and antimatter, spin one half, Pauli's principle, three dimensions** are in the world from the start. They are what the chain leads to.

### Gravity
Matter alone is even less than the laws ask for, since the chain leads to gravity. To first order it can be added by *counting*:
- Let the edge of a room have as many ways to be as its area says: exp(π*N*²) when the room is empty, with *N* = 8*L*, so a blur of 8 Planck lengths. Let it have fewer when there is matter inside, by the factor that the warmth gives.
- Then no alternative is preferred when the edge is counted, and still the visible odds are uneven. This is (E), and theorem G in a world with whole numbers.
- Matter that is too heavy for the room would leave less than one way. Such states drop out. Their odds are below e^(−6000) for *L* = 8.

**This is a count and not a construction.** I give the number of ways for each room. Turn 15 builds the edges of a few rooms into one whole (`9_two_edges.md`). All rooms at once is still open.

## 5. What this shows, and what it does not

**It shows** that the 15 clauses can hold together, in one explicit world with three dimensions of space, light cones, boosts, quantum theory and a finite number of states. The errors are stated and fall.

**It does not show:**
1. **That gravity can be built this way.** See section 4. Beyond first order there is nothing here. So the conditions (n) and (a), about holes and about electric forces, are not tested. (p) holds, since the charge has no field of its own.
2. **That all this holds exactly somewhere.** It cannot: a finite world has no exact boosts. The laws hold only as nearly as the room is large.
3. **That the laws are true.** The world is standard physics with a cut-off. The chain leads to standard physics, so it would be odd if it failed.
4. **How things interact.** The quanta are free. A record is made by something that leaves, not by one thing that measures another.
5. **A whole with many things in it.** Gemini tested 0a, 0b and 2a with a quantum and its opposite in the room (turn 14). They hold, the error of 2a falls from 5 × 10⁻² to 8 × 10⁻⁴ for *L* = 4 to 8, and the pair counts as a ground. More than that is not tested.
6. **The rows with three-dimensional tests** go only up to *L* = 10. That the errors go on falling follows from the theorem in section 2 for 0f and 2a. For 1b it is seen in the numbers only, and there not in every step.

## References
- M. Parikh, E. Verlinde (2004), *De Sitter holography with a finite number of states*, [arXiv:hep-th/0410227](https://arxiv.org/abs/hep-th/0410227), and M. Parikh, *De Sitter space with finitely many states: a toy story*, [arXiv:hep-th/0403140](https://arxiv.org/abs/hep-th/0403140). They too have finitely many states of matter in such a room, and note that these carry only the turns exactly. From a search summary
- V. Chandrasekaran, R. Longo, G. Penington, E. Witten, [arXiv:2206.10780](https://arxiv.org/abs/2206.10780): the empty room as the state of largest entropy
- N. Goheer, M. Kleban, L. Susskind, [arXiv:hep-th/0212209](https://arxiv.org/abs/hep-th/0212209): the clash between a finite room and exact boosts
