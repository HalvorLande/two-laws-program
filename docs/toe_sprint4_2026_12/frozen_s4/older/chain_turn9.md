> **An older version, kept for the scripts.** The chain as it stood in turn 9. The current one is `1_chain.md`.

# The chain as it stands after turn 9

**Sprint 4, turn 9. Opus 5.6.** Not frozen. The numbers come from `verification/probes_opus/s4_t009_a_hostile_reading.py`, part 5.

40 rows, no circle, longest path 16. **12 clauses and 2 conditions: 14.** (E) is needed for 30 rows and (L) for 29. Names of clauses and conditions are those of `frozen_s3/1_chain.md`. (B) is gone: it is the row *cone*. Steps 10 and 11 are gone: they are the row *rel*, and *flow*.

Rows marked * were changed in Sprint 4.

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point |
|---|---|---|---|---|---|---|
| odds | What is open has odds, the same in alike situations, and odds mix | 0g 2a |  |  | Theorem | That every kind of situation has odds of its own |
| U | Two alike things alone act on each other in a fair way, the same however described | 0b 0i 1a 2a | odds |  | Paper, Agda `S2_FewerSentences: same-however-described, indecision-is-fair`, `S3_FewerClauses: moved-is-same` | "Two are enough" is what brings in complex numbers |
| C | **Quantum theory,** with Born's rule | 0c 2a 2b | odds U |  | Paper | "Nothing is preferred" must also hold for clear pairs |
| 1 | **Nothing is lost, and there are finitely many states** | 0a 0c | C |  | Theorem | That today depends on yesterday at all |
| X | Turns are the rotations of a ball. **Space has three dimensions** | 0c 0e 1a 2a | C |  | Paper | Facing some way must show in the smallest thing |
| moves | All changes of viewpoint come little by little | 0c 0f 1a | X |  | Paper | That finitely many numbers say where one is |
| edge | **Something always stays out of reach,** and it has at least as many ways to be as all that can be reached | 0a 0g 1b | C | (E) | Paper, Agda `S3_FewerClauses: out-of-reach`, `S3_HardQuestions: bits-outside, all-settled` | It counts bits. A viewpoint that gathers less than half of everything would never notice |
| H | **One light cone for all, one time, and no way back** | 0f 1b 2a 2c | edge moves | (E) (L) | Paper, Agda `S3_FewerClauses: none-at-once, no-way-back, not-all-speeds`, `S3_HardQuestions: limit-needs-error, one-piece` | Moving viewpoints must be alike up to a share smaller than (own travel) / (size of the room) |
| rel * | **Relativity for all matter, in the empty room.** What comes next, and how likely, is the same for viewpoints that move differently | 2a 1b | C H moves | (E) | Paper, Agda `S4_EverythingMoves` | It is put in, not derived: for viewpoints that move differently, 2a *is* Einstein's principle of relativity |
| P | **The two sides of a cut are independent,** given what both can read | 0c 1b 2b | C H | (L) | Theorem, Agda `S2_TwoSides: shared-is-kept` | Only for regions further apart than the blur |
| S | The rest can read a body's energy, momentum, spin, centre of mass and charge | 0a 0b 1a | C moves |  | Paper, Agda `S2_TwoSides: turn-the-rest`, `S3_FewerClauses: moved-is-same, outside-is-one` | Only nearly true for boosts. That the list is complete is not proved |
| cone * | **One light cone for everything, also where matter bends it.** A far-reaching influence has the same strength for all | 0c 1a | rel S P C | (L) | Paper, Agda `S4_NoCollisions`. Known theorems | That a relation nobody can ask about is not there (1a). First order. Up to (built-in length)/(distance) |
| D | What is shared across a cut adds up, and does not grow with volume | 0a 2c | C H |  | Paper, Agda `S2_AreaLaw: two-parts, area-law, only-links` | "At hand" is a strong demand, and it leaves matter aside |
| J | **It is a multiple of the area** | 0c 2a | D H | (E) | Paper | That the price of a cut is finite |
| J2 | **The price per area is the same everywhere and in every state** | 2a 2c | J | (L) | Paper, Agda `S2_SamePrice: same-price` | A field with a settled value at the cut would be a ground for another price |
| Z | **In the small, every place looks like empty space** | 2a | C J | (E) | Theorem, Agda `S2_FewerSentences: grounds-fade` | Weak in numbers, and about most places, not all. Much too weak to say how light is bent: for that there is *cone*. Used by *hole* only |
| G | **Area answers to energy** | 0a 0b 0c 0e 1a 2a 2c | C H J2 |  | Paper, Agda `S2_NothingPreferred: hides, second-law`, `S2_SamePrice: area-answers`, `S3_WholeRoom: nothing-hidden, nobody-can-tell`, `S3_EmptyRoom: one-empty, nothing-impossible`, `S3_RingOfLight: answers` | That the state where nothing is settled is also our vacuum. This is (E), and it comes in with H and J2 |
| T | Something travels as close to the top speed as one can tell | 2c | D G H S | (L) | Theorem, Agda `S2_TwoSides: not-from-afar` | Dark energy leaves room for a mass of about 1/horizon. Nothing rests on it any more |
| 2 | A sealed box cannot collapse for ever |  | 1 |  | Agda `SealedBox: never-merged` | What counts as sealed |
| 3 | Viewpoints that compare agree on what happened | 1b | 1 C |  | Agda `Gluing: glue`, `Meeting: always-agree` | Records that are almost but not quite clear |
| 5 * | The generator behind a flat cut grows linearly with distance |  | C G H P cone | (L) | Paper | The flat cut must be the edge of a viewpoint's patch |
| 6 * | The vacuum gives no work |  | C H 5 cone |  | Paper, Agda `S3_NoPieces: never-below` | The sign: that energy has a floor and not a ceiling is a choice of words for the direction of time's *i*. Was: a flash of light far away |
| 7 | **Einstein's equation, first order,** with G = 1/(4ħη) |  | C H 5 6 |  | Paper | Rests on step 5 |
| flow * | **The flow of a flat side is 2π times the boost along it** |  | rel C P S 5 7 |  | Paper, Agda `S4_ShortRoad: flow-follows, same-flow` | Leans on S for boosts, which is only nearly true |
| 8 * | **One top speed for everything, E² = m² + p²** |  | rel H 6 |  | Paper | None of its own. Nothing rests on it |
| M | There is a least distance from a cut. Closer than that, things cannot be pinned down at the natural cost | 2a 2c | C J 7 |  | Paper | That the least distance is tiny is the value of η |
| reach * | From any half space or cone, the empty state reaches everything | 0c 0e | C H rel 6 | (E) | Theorem, Agda `S3_BigQuestions: reaches-all` | Energy is never negative only nearly, in a finite room |
| 7b * | **Einstein's equation in full** | 1a 2c | 7 rel cone C J2 P | (L) | Theorem, Agda `S3_EmptyRoom: weighs-itself`. Counted by script at second and third order | From fourth order on it leans on known theorems. No action is assumed |
| dark | **Dark energy is positive** | 0c 2a | edge H 7b | (E) | Paper, Agda `S3_HardQuestions: no-last-moment, outgrows` | "Finite" must hold for the whole life of a viewpoint that goes on for ever. Viewpoints that end give no bound |
| 9 * | **Antimatter exists, with the same mass** |  | H J P S reach rel flow |  | Theorem | Says nothing about far-reaching fields whose carriers are charged |
| 13 * | **Pauli's principle** |  | H J P S X reach rel flow |  | Theorem | Gives at most *d* per state. That *d* = 1 is measured |
| 20 | The same for electrons and protons | 0a 0b 0c | 9 13 P |  | Paper, Agda `S3_LooseWorlds: endless-only` | The world next door obeys only what 9 and 13 need, not all the laws: 17 forbids it. And the error is known to first order in α only |
| 15 * | **Dark energy below w = −1 must be paid for in openness.** An even, lasting part of the world that keeps to itself is not below −1 | 2b | 6 7 flow |  | Paper, and a known theorem | The theorem is known for fields, and our sides fulfil its premise. Bounds a part with *much* openness only weakly |
| 16 * | No extra noise from spacetime. No equal steps of area above about 2 Planck areas |  | C cone J 5 7 rel flow |  | Paper | Uses the measured strength of gravity |
| kept | In a finite room, what can be asked from now on can also be asked from any later moment on | 0c 1a | H | (E) | Paper, Agda `S3_NoBags: same-size, nothing-lost` | "Finite" must hold for the whole life of the room |
| hole * | From outside, a hole has as many ways to be as its area says, and no small thing has many hidden ways | 1a 1b 2a 2b | 5 7b C J Z flow | (E) | Paper, Agda `S2_OldHoles: ways-follow-price`, `S3_NoBags: both-count, hovers` | That the edge of an old hole still looks like empty space from outside |
| 17 | No charge without a field of its own is kept exactly |  | hole |  | Estimate | That the neutron is exactly neutral needs holes of four Planck lengths |
| 18a | Nothing that falls into a hole is lost for good | 0a | P 1 kept |  | Paper | Says nothing about when it comes back |
| 18b | It comes back with the radiation, before the hole is gone | 0a 2c | 18a hole kept C | (E) | Paper, Agda `S2_OldHoles: old-hole`, `S3_LooseWorlds: one-state, nearly, takes-none` | Nobody may change the inside of an old hole from far away. Not proved. And for the last few bits the area is only a few Planck lengths wide |
| 19 | Facts exist only for a viewpoint | 0a 0b | 1 |  | Agda `NoOutside: settled-at-a-place, both-at-once` | It says where facts are, not why a certain one comes out |

**Results that nothing else rests on:** T, 2, 3, 8, M, dark, 20, 15, 16, 17, 18b, 19.
