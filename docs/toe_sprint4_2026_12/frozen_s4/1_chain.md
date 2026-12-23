# From three laws to physics: the whole chain

**Sprint 4. Frozen in turn 23, corrected in turn 25. Opus 5.6.** Attacked by Gemini in turns 2 to 22. No outside physicist has checked any of it.

The table in section 3 is read by a script (`verification/probes_opus/s4_t019_first_drafts.py`). It follows every arrow back to the laws.

## 1. The three laws

The wording is that of Sprint 3. Nothing in it has changed.

> **Law 0 (Appearance).** There is one settled whole *(0a)*. It appears only from within *(0b)*, to finite viewpoints: finitely many questions settle what one can know *(0c)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*. Two alike can change each other, little by little, without a third *(0i)*.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same *(1a)*. What appears to different viewpoints must fit together *(1b)*.
>
> **Law 2 (Becoming).** Nothing is preferred *(2a)*, and nothing is ruled out *(2b)*, without a ground. A ground must be settled, and it must be at hand: what does not touch shares nothing *(2c)*.

**What the words mean, exactly.** These are not extra laws. But the chain rests on them, so they stand here and not in a footnote.

1. **"Open" (0g)** means that no method can win without limit by betting on it. That gives odds (`2_first_row.md`). *That the other answer was possible, too, is not enough.*
2. **"Settled", "open" and "shared"** are then counted in bits. They do not say how hard it is to find something out. *Can tell* means: some viewpoint could, however large, skilled and patient.
3. **"Preferred" (2a).** Take two choices with equally many alternatives. If nothing settled and at hand tells them apart, then a move turns one into the other, alternative by alternative. A move keeps what is settled, the odds, what can be reached, and what can be told apart. The same goes for two viewpoints, and there a move also keeps what comes next and how likely. **For viewpoints that move differently this is Einstein's principle of relativity.**
4. **How nearly.** In a finite room the clauses cannot all hold exactly. Each of them fails for as few bits as the room forces (`3_relativity.md`, section 4).

*Three clauses of Sprint 2 are not needed: 0d, 0h and 2d (`frozen_s3/12_out_of_reach.md`). So the codes have gaps.*

## 2. What is not in the laws

| Code | In words | Kind | Results that need it |
|---|---|---|---|
| (E) | The vacuum we know is what the laws call empty: nothing is settled there but the room and the viewpoint | **Claim about the world** | 30 |
| (L) | There is a wide window of sizes without any other built-in length | **Fact about sizes** | 29 |

**The score: 12 clauses and 2 conditions, 14 in all.** Beside it stand:
- **15** for a reader who counts points 1, 2 and 4 of section 1 as a demand of their own.
- **16** for a reader who also counts what steps 9 and 13 are about: things whose far-reaching field, gravity aside, is at most electric.

(B), *where matter bends the light cone a little, it stays one light cone for everything*, was the third condition in Sprint 3. It is now the row *cone*.

**Numbers and kinds** are not derived: the value of η, how large dark energy is, masses, and which matter and forces there are.

## 3. The chain

**Status.** *Agda*: the logical core is machine-checked, the physical reading is not. *Theorem*: a published theorem applied here. *Paper*: our own proof at the level of a physics paper. *Estimate*: order of magnitude.

**Proof.** s1 to s4 are the frozen folders of Sprint 1 to 4, the next number is the number of the page. So "s3/12 §1" is `frozen_s3/12_out_of_reach.md`, section 1. **Older pages speak of (B) and of steps 10 and 11. Read *cone* for (B), *rel* for 11, and *rel* with *flow* for 10.**

Rows marked * have changed since Sprint 3.

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| odds * | What is open has odds, the same in alike situations, and odds mix | 0g 2a |   |   | Paper, Agda `S2_EveryRun: no-law-of-frequency` | **That there are odds at all is put in,** by the meaning of "open". If it only means "the other answer was possible, too", nothing follows | s4/2 |
| U | Two alike things alone act on each other in a fair way, the same however described | 0b 0i 1a 2a | odds |   | Paper, Agda `S2_FewerSentences: same-however-described, indecision-is-fair`, `S3_FewerClauses: moved-is-same` | "Two are enough" is what brings in complex numbers | s2/6 §2 |
| C * | **Quantum theory,** with Born's rule | 0c 1a 2a 2b | odds U |   | Paper | "Nothing is preferred" must also hold for clear pairs | s2/2 §4, §5 |
| 1 | **Nothing is lost, and there are finitely many states** | 0a 0c | C |   | Theorem | That today depends on yesterday at all | s2/2 §6, s4/8 §3 |
| X | Turns are the rotations of a ball. **Space has three dimensions** | 0c 0e 1a 2a | C |   | Paper | Facing some way must show in the smallest thing | s2/6 §3 |
| moves | All changes of viewpoint come little by little | 0c 0f 1a | X |   | Paper | That finitely many numbers say where one is | s2/6 §3 |
| edge | **Something always stays out of reach,** and it has at least as many ways to be as all that can be reached | 0a 0g 1b | C | (E) | Paper, Agda `S3_FewerClauses: out-of-reach`, `S3_HardQuestions: bits-outside, all-settled` | It counts bits. A viewpoint that gathers less than half of everything would never notice | s3/12 §1, s3/13 §1 |
| H | **One light cone for all, one time, and no way back** | 0f 1b 2a 2c | edge moves | (E) (L) | Paper, Agda `S3_FewerClauses: none-at-once, no-way-back, not-all-speeds`, `S3_HardQuestions: limit-needs-error, one-piece` | Moving viewpoints must be alike up to a share smaller than (own travel) / (size of the room) | s2/4 §1, s3/12 §2, s3/13 §2 |
| rel * | **Relativity for all matter, in the empty room.** What comes next, and how likely, is the same for viewpoints that move differently | 2a 1b | C H moves | (E) | Paper, Agda `S4_EverythingMoves: short-list-is-not-enough` | **It is put in, not derived:** for viewpoints that move differently, 2a *is* Einstein's principle of relativity. And in a finite room it holds only nearly | s4/3 §2 |
| P | **The two sides of a cut are independent,** given what both can read | 0c 1b 2b | C H | (L) | Theorem, Agda `S2_TwoSides: shared-is-kept` | Only for regions further apart than the blur | s2/5 §2 |
| S | The rest can read a body's energy, momentum, spin, centre of mass and charge | 0a 0b 1a | C moves |   | Paper, Agda `S2_TwoSides: turn-the-rest`, `S3_FewerClauses: moved-is-same, outside-is-one` | Only nearly true for boosts. That the list is complete is not proved, and *cone* and *flow* do not need it | s2/5 §3 |
| cone * | **One light cone for everything, also where matter bends it.** A far-reaching influence has the same strength for all | 0c 1a | rel S P C | (L) | Paper, and known theorems. Agda `S4_NoCollisions: left-alone, adds-up, keeps-relative, nothing-to-ask` | It needs *rel* to better than ℓ/*a*. That a relation nobody can ask about is not there (1a). First order. Up to (built-in length)/(distance) | s4/4 §2 |
| D | What is shared across a cut adds up, and does not grow with volume | 0a 2c | C H |   | Paper, Agda `S2_AreaLaw: two-parts, area-law, only-links` | "At hand" is a strong demand, and it leaves matter aside | s2/3 §1 |
| J | **It is a multiple of the area** | 0c 2a | D H | (E) | Paper | That the price of a cut is finite | s2/4 §4 |
| J2 | **The price per area is the same everywhere and in every state** | 2a 2c | J | (L) | Paper, Agda `S2_SamePrice: same-price`, `S4_MixedKinds: fixed-places` | A field with a settled value at the cut would be a ground for another price | s2/1 §6 |
| Z | **In the small, every place looks like empty space** | 2a | C J | (E) | Theorem, Agda `S2_FewerSentences: grounds-fade` | Weak in numbers, and about most places, not all. Much too weak to say how light is bent: for that there is *cone*. Used by *hole* only | s2/6 §6 |
| G | **Area answers to energy** | 0a 0b 0c 0e 1a 2a 2c | C H J2 |   | Paper, Agda `S2_NothingPreferred: hides, second-law`, `S2_SamePrice: area-answers`, `S3_WholeRoom: nothing-hidden, nobody-can-tell`, `S3_EmptyRoom: one-empty, nothing-impossible`, `S3_RingOfLight: answers` | That the state where nothing is settled is also our vacuum. This is (E), and it comes in with H and J2 | s2/3 §7, s3/2 §1, s3/3 §4 |
| T | Something travels as close to the top speed as one can tell | 2c | D G H S | (L) | Theorem, Agda `S2_TwoSides: not-from-afar` | Dark energy leaves room for a mass of about 1/horizon. Nothing rests on it any more | s2/5 §4 |
| 2 | A sealed box cannot collapse for ever |   | 1 |   | Agda `SealedBox: never-merged` | What counts as sealed | Agda, s1/1 |
| 3 | Viewpoints that compare agree on what happened | 1b | 1 C |   | Agda `Gluing: glue`, `Meeting: always-agree` | Records that are almost but not quite clear | Agda, s1/1 |
| 5 * | The generator behind a flat cut grows linearly with distance |   | C G H P cone | (L) | Paper | The flat cut must be the edge of a viewpoint's patch | s1/2, s2/3 §8 |
| 6 * | The vacuum gives no work |   | C H 5 cone |   | Paper, Agda `S3_NoPieces: never-below` | That energy has a floor and not a ceiling is a choice of words for the sign of *i* | s4/4 §5 |
| 7 | **Einstein's equation, first order,** with G = 1/(4ħη) |   | C H 5 6 |   | Paper | Rests on step 5. The number 2π comes in here, by a known theorem (Borchers) | s1/3, s4/5 §4 |
| flow * | **The flow of a flat side is 2π times the boost along it** | 1a | rel C P S 5 7 |   | Paper, Agda `S4_ShortRoad: flow-follows, same-flow`, `S4_HalfTurn: nothing-beside, flow-is-boost` | Leans on S for boosts, which is only nearly true. And, like *cone*, on 1a | s4/5 §2 |
| 8 * | **One top speed for everything, E² = m² + p²** |   | rel H 6 |   | Paper | None of its own. Nothing rests on it | s4/3 §5 |
| M | There is a least distance from a cut. Closer than that, things cannot be pinned down at the natural cost | 2a 2c | C J 7 |   | Paper | That the least distance is tiny is the value of η | s3/5 §3 |
| reach * | From any half space or cone, the empty state reaches everything | 0c 0e | C H rel 6 | (E) | Theorem, Agda `S3_BigQuestions: reaches-all` | Energy is never negative only nearly, in a finite room | s3/5 §1 |
| 7b * | **Einstein's equation in full** | 1a 2c | 7 rel cone C J2 P | (L) | Theorem, Agda `S3_EmptyRoom: weighs-itself`. Counted by script at second and third order | From fourth order on it leans on known theorems, and one of them assumes an action. Before that none is assumed | s4/6 §2 |
| dark | **Dark energy is positive** | 0c 2a | edge H 7b | (E) | Paper, Agda `S3_HardQuestions: no-last-moment, outgrows` | "Finite" must hold for the whole life of a viewpoint that goes on for ever. Viewpoints that end give no bound | s3/12 §3, s3/13 §4 |
| 9 * | **Antimatter exists, with the same mass** |   | H J P S reach rel flow |   | Theorem | Says nothing about far-reaching fields whose carriers are charged | s1/5, s3/5 §2, s3/10 §3 |
| 13 * | **Pauli's principle** |   | H J P S X reach rel flow |   | Theorem | Gives at most *d* per state. That *d* = 1 is measured | s1/5, s3/5 §2, s3/10 §3 |
| 20 | The same for electrons and protons | 0a 0b 0c | 9 13 P |   | Paper, Agda `S3_LooseWorlds: endless-only` | The world next door obeys only what 9 and 13 need, not all the laws: 17 forbids it. And the error is known to first order in α only | s1/6, s3/10 §2, s3/13 §6 |
| 15 * | **Dark energy below w = −1 must be paid for in openness.** An even, lasting part of the world that keeps to itself is not below −1 | 2b | 6 7 flow |   | Paper, and a known theorem | The theorem is known for fields, and our sides fulfil its premise. Bounds a part with *much* openness only weakly | s4/8 §1 |
| 16 * | No extra noise from spacetime. No equal steps of area above about 2 Planck areas |   | C cone J 5 7 rel flow |   | Paper | Uses the measured strength of gravity | s4/8 §2 |
| kept | In a finite room, what can be asked from now on can also be asked from any later moment on | 0c 1a | H | (E) | Paper, Agda `S3_NoBags: same-size, nothing-lost` | "Finite" must hold for the whole life of the room | s3/4 §2 |
| hole * | From outside, a hole has as many ways to be as its area says, and no small thing has many hidden ways | 1a 1b 2a 2b | 5 7b C J Z flow | (E) | Paper, Agda `S2_OldHoles: ways-follow-price`, `S3_NoBags: both-count, hovers` | That the edge of an old hole still looks like empty space from outside | s3/4 §1, s2/7 §5 |
| 17 | No charge without a field of its own is kept exactly |   | hole |   | Estimate | That the neutron is exactly neutral needs holes of four Planck lengths | s3/4 §4 |
| 18a | Nothing that falls into a hole is lost for good | 0a | P 1 kept |   | Paper | Says nothing about when it comes back | s3/4 §2 |
| 18b | It comes back with the radiation, before the hole is gone | 0a 2c | 18a hole kept C | (E) | Paper, Agda `S2_OldHoles: old-hole`, `S3_LooseWorlds: one-state, nearly, takes-none` | Nobody may change the inside of an old hole from far away. Not proved. And for the last few bits the area is only a few Planck lengths wide | s3/10 §1, s2/7 §5 |
| 19 | Facts exist only for a viewpoint | 0a 0b | 1 |   | Agda `NoOutside: settled-at-a-place, both-at-once` | It says where facts are, not why a certain one comes out | Agda, s1/1 |

**Results that nothing else rests on:** T, 2, 3, 8, M, dark, 20, 15, 16, 17, 18b, 19.

40 rows, no circle, longest path 16.

**What changed since Sprint 3**

| Row | Change | Why |
|---|---|---|
| *odds* | A proof page, and a clear sense of "open" | It had none, and all other rows stand on it |
| C | and 1a | Two situations with the same odds for all questions are the same |
| *rel*, *cone* | New | 2a has contained relativity for all matter since Sprint 2. From it, (B) follows |
| 10, 11 | Gone | They are *rel*. What is left of them is *flow* |
| *flow* | New | Steps 9, 13, 15, 16 and *hole* need it by name. It uses 1a directly |
| 5, 6, 8 | *cone* or *rel* where (B) stood. 6 and 8 do not need T | (B) is gone |
| *reach* | *rel* where 8 stood | Shorter |
| 7b | *rel* and *cone* where 8 and 11 stood | A new proof, without anything that flies apart |
| 15 | Says less, and names 2b and *flow* | The old claim was too strong |
| 16 | and C, *cone* | They were used and not named |

## 4. What carries how much

Take one clause away and see which of the 40 results fall. *Fall* means that this proof no longer works, not that the result becomes false.

| Clause | Falls | Clause | Falls | Clause | Falls |
|---|---|---|---|---|---|
| 0a settled whole | 35 | 0f can move | 31 | 1b fits together | 31 |
| 0b from within | 39 | 0g really open | 40 | 2a nothing preferred | 40 |
| 0c finite questions | 38 | 0i two are enough | 39 | 2b nothing ruled out | 38 |
| 0e faces some way | 32 | 1a the same | 39 | 2c at hand | 29 |

- **Ten results need no condition at all:** odds, U, C, 1, X, moves, S, 2, 3 and 19.
- **Gravity and relativity need every clause.**

## 5. Where physics may still be hiding

1. **2a, for viewpoints that move.** It is the principle of relativity. It was put in, in Sprint 2, and we said so too quietly.
2. **How nearly 2a holds.** *Cone* needs it to better than ℓ/*a*, that is 10⁻³⁵ for one metre. No finite world with forces at every place is known to be that good.
3. **0g.** That what is open has odds is what the word is taken to mean.
4. **(E).** Most of gravity rests on it, and the light cone. It cannot be derived: a settled ether obeys all clauses.
5. **(L).** The world has very different sizes. The laws do not explain it.
6. **0i** is the clause that looks most like physics.
7. **1a in *cone* and *flow*.** A relation that nobody can ask about is not there. Whoever rejects this keeps (B) as a condition.
8. **7b** leans on known theorems from the fourth order on.
9. **J2 and fields that wake up.** In a dense star a field can wake up that is zero in empty space. It changes masses, not the light cone. That everything falls alike does not follow.
10. **Old holes.** Nobody may be able to change the inside of an old hole from far away. That is a demand, not a proof.
11. **The formal Law 0 of Paper 1** differs from the wording above in two places (`0_what_sprint4_shows.md`, last section but two).
12. **No outside physicist has checked any of this.**
