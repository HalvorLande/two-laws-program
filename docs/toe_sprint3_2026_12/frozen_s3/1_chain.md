# From three laws to physics: the whole chain

**Sprint 3, frozen in turn 27, with small corrections in turn 29. Opus 5.6.** Attacked by Gemini in turns 22, 24, 26 and 28, and by myself in turn 23, as a hostile reader would. What changed in turns 23 and 27 is listed below the table. The table in section 3 is read by a script (`verification/probes_opus/s3_t023_hard_questions.py`). It follows every arrow back to the laws.

## 1. The three laws

> **Law 0 (Appearance).** There is one settled whole *(0a)*. It appears only from within *(0b)*, to finite viewpoints: finitely many questions settle what one can know *(0c)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*. Two alike can change each other, little by little, without a third *(0i)*.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same *(1a)*. What appears to different viewpoints must fit together *(1b)*.
>
> **Law 2 (Becoming).** Nothing is preferred *(2a)*, and nothing is ruled out *(2b)*, without a ground. A ground must be settled, and it must be at hand: what does not touch shares nothing *(2c)*.

**"Preferred", exactly.** Take two choices with equally many alternatives. If nothing settled and at hand tells them apart, then a move turns one into the other, alternative by alternative. A move keeps what is settled, the odds, what can be reached, and what can be told apart. The same goes for two viewpoints, and there a move also keeps what comes next and how likely.

**"Settled", "open" and "shared", exactly.** They are counted in bits. They do not say how hard it is to find something out. *Can tell* means: some viewpoint could, however large, skilled and patient (`13_hard_questions.md`, section 1).

**Three clauses of Sprint 2 are not needed** (turn 21, proofs in `12_out_of_reach.md`). The codes are kept as they were, so there are gaps.

| Clause | Why it can go |
|---|---|
| 0d "in a finite time only a finite part can have reached it" | Follows: arrows *edge* and H |
| 2d "what is settled stays settled" | What the chain used of it follows: arrow H |
| 0h "some of it gets settled" | No result needs it. The laws cannot forbid it either |

The sentences may well stay in the text of the laws. They are true, but they carry nothing.

**0b stays** (Gemini, turn 22). Five proofs use that every viewpoint is within, so the sentence must have a number. Before it read "nothing outside it".

## 2. What is not in the laws

| Code | In words | Kind | Results that need it |
|---|---|---|---|
| (E) | The vacuum we know is what the laws call empty: nothing is settled there but the room and the viewpoint | **Claim about the world** | 29 |
| (L) | There is a wide window of sizes without any other built-in length | **Fact about sizes** | 28 |
| (B) | Where matter bends the light cone a little, it stays one light cone for everything | **Assumption about bent space.** Named in turn 27 (`13_hard_questions.md`, section 5) | 18 |

**The score: 12 clauses and 3 conditions, 15 in all.** Until turn 26 it was 14, because (B) was used without being named. Two sentences are not counted, and a reader should know them:
- *"Settled", "open" and "shared" are counted in bits* (section 1). Whoever counts this as a demand of its own gets 16.
- *What 9 and 13 are about* (below). Whoever counts this as a condition also gets 16, and 17 with both.

**Numbers and kinds.** Not derived: the value of η, how large dark energy is, masses, and which matter and forces there are.

**What 9 and 13 are about.** Things whose far-reaching field, gravity aside, is at most electric. In Sprint 2 this was condition (p). It says what the results speak of, not how the world is.

## 3. The chain

**Status.** *Agda*: the logical core is machine-checked, the physical reading is not. *Theorem*: a published theorem applied here. *Paper*: our own proof at the level of a physics paper. *Estimate*: order of magnitude.

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point |
|---|---|---|---|---|---|---|
| odds | What is open has odds, the same in alike situations, and odds mix | 0g 2a | | | Theorem | That every kind of situation has odds of its own |
| U | Two alike things alone act on each other in a fair way, the same however described | 0b 0i 1a 2a | odds | | Paper, Agda `S2_FewerSentences: same-however-described, indecision-is-fair`, `S3_FewerClauses: moved-is-same` | "Two are enough" is what brings in complex numbers |
| C | **Quantum theory,** with Born's rule | 0c 2a 2b | odds U | | Paper | "Nothing is preferred" must also hold for clear pairs |
| 1 | **Nothing is lost, and there are finitely many states** | 0a 0c | C | | Theorem | That today depends on yesterday at all |
| X | Turns are the rotations of a ball. **Space has three dimensions** | 0c 0e 1a 2a | C | | Paper | Facing some way must show in the smallest thing |
| moves | All changes of viewpoint come little by little | 0c 0f 1a | X | | Paper | That finitely many numbers say where one is |
| edge | **Something always stays out of reach,** and it has at least as many ways to be as all that can be reached | 0a 0g 1b | C | (E) | Paper, Agda `S3_FewerClauses: out-of-reach`, `S3_HardQuestions: bits-outside, all-settled` | It counts bits. A viewpoint that gathers less than half of everything would never notice |
| H | **One light cone for all, one time, and no way back** | 0f 1b 2a 2c | edge moves | (E) (L) | Paper, Agda `S3_FewerClauses: none-at-once, no-way-back, not-all-speeds`, `S3_HardQuestions: limit-needs-error, one-piece` | Moving viewpoints must be alike up to a share smaller than (own travel) / (size of the room) |
| P | **The two sides of a cut are independent,** given what both can read | 0c 1b 2b | C H | (L) | Theorem, Agda `S2_TwoSides: shared-is-kept` | Only for regions further apart than the blur |
| S | The rest can read a body's energy, momentum, spin, centre of mass and charge | 0a 0b 1a | C moves | | Paper, Agda `S2_TwoSides: turn-the-rest`, `S3_FewerClauses: moved-is-same, outside-is-one` | Only nearly true for boosts. That the list is complete is not proved |
| D | What is shared across a cut adds up, and does not grow with volume | 0a 2c | C H | | Paper, Agda `S2_AreaLaw: two-parts, area-law, only-links` | "At hand" is a strong demand, and it leaves matter aside |
| J | **It is a multiple of the area** | 0c 2a | D H | (E) | Paper | That the price of a cut is finite |
| J2 | **The price per area is the same everywhere and in every state** | 2a 2c | J | (L) | Paper, Agda `S2_SamePrice: same-price` | A field with a settled value at the cut would be a ground for another price |
| Z | **In the small, every place looks like empty space** | 2a | C J | (E) | Theorem, Agda `S2_FewerSentences: grounds-fade` | Weak in numbers, and about most places, not all. Much too weak to say how light is bent: for that there is (B) |
| G | **Area answers to energy** | 0a 0b 0c 0e 1a 2a 2c | C H J2 | | Paper, Agda `S2_NothingPreferred: hides, second-law`, `S2_SamePrice: area-answers`, `S3_WholeRoom: nothing-hidden, nobody-can-tell`, `S3_EmptyRoom: one-empty, nothing-impossible`, `S3_RingOfLight: answers` | That the state where nothing is settled is also our vacuum. This is (E), and it comes in with H and J2 |
| T | Something travels as close to the top speed as one can tell | 2c | D G H S | (L) | Theorem, Agda `S2_TwoSides: not-from-afar` | Dark energy leaves room for a mass of about 1/horizon |
| 2 | A sealed box cannot collapse for ever | | 1 | | Agda `SealedBox: never-merged` | What counts as sealed |
| 3 | Viewpoints that compare agree on what happened | 1b | 1 C | | Agda `Gluing: glue`, `Meeting: always-agree` | Records that are almost but not quite clear |
| 5 | The generator behind a flat cut grows linearly with distance | | C G H P | (L) (B) | Paper | The flat cut must be the edge of a viewpoint's patch |
| 6 | The vacuum gives no work | | C H T 5 | (L) (B) | Paper, Agda `S3_NoPieces: fair-light, energy-weighs, never-below` | That a flash far away shifts everything alike |
| 7 | **Einstein's equation, first order,** with G = 1/(4ħη) | | C H 5 6 | | Paper | Rests on step 5 |
| 8 | **One top speed for everything, E² = m² + p²** | | C H T 5 | (L) (B) | Paper, Agda `S3_NoPieces: energy-weighs` | Uses that light can be made to pass everything |
| M | There is a least distance from a cut. Closer than that, things cannot be pinned down at the natural cost | 2a 2c | C J 7 | | Paper | That the least distance is tiny is the value of η |
| reach | From any half space or cone, the empty state reaches everything | 0c 0e | C H 6 8 | (E) | Theorem, Agda `S3_BigQuestions: reaches-all` | Energy is never negative only nearly, in a finite room |
| 10 | Two boosts combine to a rotation | | C H T 5 6 7 8 reach | (L) (B) | Paper | The heavy body that passes must be far away |
| 11 | **The full symmetry of relativity for all matter** | | H P 10 | | Paper, Agda `S3_BigQuestions: moved-too` | Nearly exact, not known to be exact |
| 7b | **Einstein's equation in full** | | 7 8 11 C J2 P | (L) | Theorem, Agda `S3_EmptyRoom: weighs-itself` | The known theorem is proved in powers of the strength of gravity. No full error analysis |
| dark | **Dark energy is positive** | 0c 2a | edge H 7b | (E) | Paper, Agda `S3_HardQuestions: no-last-moment, outgrows` | "Finite" must hold for the whole life of a viewpoint that goes on for ever. Viewpoints that end give no bound |
| 9 | **Antimatter exists, with the same mass** | | H J P S 11 reach | | Theorem | Says nothing about far-reaching fields whose carriers are charged |
| 13 | **Pauli's principle** | | H J P S X 11 reach | | Theorem | Gives at most *d* per state. That *d* = 1 is measured |
| 20 | The same for electrons and protons | 0a 0b 0c | 9 13 P | | Paper, Agda `S3_LooseWorlds: endless-only` | The world next door obeys only what 9 and 13 need, not all the laws: 17 forbids it. And the error is known to first order in α only |
| 15 | No lasting, even dark energy below w = −1 | | 6 7 | | Paper | Only if dark energy keeps to itself |
| 16 | No extra noise from spacetime | | J 5 7 11 | | Paper | Uses the measured strength of gravity |
| kept | In a finite room, what can be asked from now on can also be asked from any later moment on | 0c 1a | H | (E) | Paper, Agda `S3_NoBags: same-size, nothing-lost` | "Finite" must hold for the whole life of the room |
| hole | From outside, a hole has as many ways to be as its area says, and no small thing has many hidden ways | 1a 1b 2a 2b | 5 7b C J Z | (E) | Paper, Agda `S2_OldHoles: ways-follow-price`, `S3_NoBags: both-count, hovers` | That the edge of an old hole still looks like empty space from outside |
| 17 | No charge without a field of its own is kept exactly | | hole | | Estimate | That the neutron is exactly neutral needs holes of four Planck lengths |
| 18a | Nothing that falls into a hole is lost for good | 0a | P 1 kept | | Paper | Says nothing about when it comes back |
| 18b | It comes back with the radiation, before the hole is gone | 0a 2c | 18a hole kept C | (E) | Paper, Agda `S2_OldHoles: old-hole`, `S3_LooseWorlds: one-state, nearly, takes-none` | Nobody may change the inside of an old hole from far away. Not proved. And for the last few bits the area is only a few Planck lengths wide |
| 19 | Facts exist only for a viewpoint | 0a 0b | 1 | | Agda `NoOutside: settled-at-a-place, both-at-once` | It says where facts are, not why a certain one comes out |

**Changes of rows in turns 23 and 27** (reasons in `13_hard_questions.md`)

| Row | Change | Why |
|---|---|---|
| U, S, G, 19, 20 | 0b is back | They use that every viewpoint is within |
| H | and 2c | Space could be in two pieces |
| 5, 6, 8, 10 | and (B) | They use that light follows bent space. The table gave the credit to 7b, which rests on them: **a circle.** In turn 23 I put Z there, but Z is too weak. So it is a condition |
| *dark* | and 0c | It speaks of a whole life |

## 4. Where the premises of Sprint 1 went

| Premise | Where a proof starts from it, it comes from | Comes out again later, stronger |
|---|---|---|
| Q | C | |
| N | 1 | |
| C1 | J J2 | |
| C2 | G 1 | hole |
| V1 | X H T (B) | 7b |
| V2 | (L) | M |
| V3 | P S | |
| Three dimensions | X | |

Until turn 23 this table had only one column, with 7b and M in it. Both rest on step 5, which starts from V1 and V2. So the two columns must be kept apart.

## 5. What carries how much

Take one clause away and see which of the 39 results fall. *Fall* means that this proof no longer works, not that the result becomes false.

| Clause | Falls | Clause | Falls | Clause | Falls |
|---|---|---|---|---|---|
| 0a settled whole | 34 | 0f can move | 30 | 1b fits together | 30 |
| 0b from within | 38 | 0g really open | 39 | 2a nothing preferred | 39 |
| 0c finite questions | 37 | 0i two are enough | 38 | 2b nothing ruled out | 37 |
| 0e faces some way | 31 | 1a the same | 38 | 2c at hand | 28 |

- **Ten results need no condition at all:** odds, U, C, 1, X, moves, S, 2, 3 and 19.
- **Gravity and relativity need every clause.**

## 6. Where physics may still be hiding

1. **2a does many jobs.** It is one principle, but one has to say what counts as a preference. The list is not the same for viewpoints and for alternatives (`2_whole_room.md`, section 4).
2. **(E): our vacuum is the state where nothing is settled.** Most of gravity rests on it, and since turn 21 also the light cone. It cannot be derived: a settled ether obeys all clauses (turn 3). It is meant in bits. If it only said "nobody would notice", then a world without a light cone would pass (turn 23).
3. **(L): the world has very different sizes.** The laws do not explain it.
4. **0i** is the clause that looks most like physics.
5. **(B): bent light.** Something could bend light in another way than a curved space does, as strongly as gravity, and we have found nothing above step 5 that forbids it. The simplest case is light that splits into two rays, as in a crystal. A known theorem excludes that, but it needs step 11, which rests on (B). *With* (B), small changes give one smooth curved space, and that is proved. For large changes nothing is proved, and 7b has to carry it.
6. **7b** uses a theorem that starts from empty space and adds up powers of the strength of gravity. *That everything falls alike* is not derived. *That light and all other influences share one cone, also where space is bent,* is (B).
7. **J2 and fields that wake up.** In a dense star a field can wake up that is zero in empty space. There the price per area can differ by a third (Gemini, turn 24). The settled matter is then the ground at hand, so 2a is not broken. One can instead measure lengths so that the price is the same everywhere, as J2 does. Then masses change from place to place. It is the same world. So this is the loophole of point 6 seen from the other side, and the laws do not close it.
8. **What serves as light.** Steps 6, 8 and 10 need something that travels at the top speed (T). If nothing else does, weak ripples of gravity will do (Gemini, turn 24).
9. **Rooms at different moments** have no common description yet (`11_one_geometry.md`).
10. **Old holes.** Nobody may be able to change the inside of an old hole from far away, while it is there. That is a demand, not a proof (`4_no_bags.md`, section 3).
11. **The formal Law 0 of Paper 1 has a clause that clashes with *edge*:** no two viewers are ever parted for good (`among` in `LawZero.agda`). The wording above does not have it. See `12_out_of_reach.md`, section 8.
12. **No outside physicist has checked any of this.**
