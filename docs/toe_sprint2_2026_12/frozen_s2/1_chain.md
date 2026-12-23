# From three laws to physics: the whole chain

**Frozen in turn 27.** **Sprint 2, version of turn 27. Opus 5.6.** It includes Gemini's corrections from turns 24 and 26. The table in section 3 is read by a script (`verification/probes_opus/s2_t023_follow_the_arrows.py`). It follows every arrow back to the laws.

## 1. The three laws

> **Law 0 (Appearance).** There is one settled whole *(0a)*, and nothing outside it *(0b)*. It appears only from within, to finite viewpoints: finitely many questions settle what one can know *(0c)*, and in a finite time only a finite part can have reached it *(0d)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*, **and some of it gets settled** *(0h)*. Two alike can change each other, little by little, without a third *(0i)*.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same *(1a)*. What appears to different viewpoints must fit together *(1b)*.
>
> **Law 2 (Becoming).** Nothing is preferred *(2a)*, and nothing is ruled out *(2b)*, without a ground. A ground must be settled, and it must be at hand: what does not touch shares nothing *(2c)*. What is settled stays settled *(2d)*.

**"Preferred", exactly.** Take two choices with equally many alternatives. If nothing settled and at hand tells them apart, then a move turns one into the other, alternative by alternative. A move keeps what is settled, the odds, what can be reached, and what can be told apart. The same goes for two viewpoints, and there a move also keeps what comes next and how likely. *To be different is not to be preferred:* two alternatives may leave different things behind. *(Proof and tests: `8_nothing_preferred.md` and Agda `S2_OnePrinciple`)*

*(0h) is back in turn 23. The script showed that steps 2, 3 and 19 use it and that no clause said it. Paper 1 has it: "plays out open choices".*

## 2. What is not in the laws

**Conditions.** They say when the results are good, or what a word means.

| Code | In words | Kind | Results that need it |
|---|---|---|---|
| (E) | The vacuum we know is what the laws call empty: nothing is settled there but the room and the viewpoint | **Claim about the world** | 25 |
| (A) | What a viewpoint sees and what its edge hides make up its whole room | Meaning of "room" | 18 |
| (L) | The room is much larger than the experiment, and the experiment much larger than the blur and than any other length at which the price would change | **Fact about sizes** | 25 |
| (w) | Weak gravity: first order, and area responds smoothly | Approximation | 18 |
| (v) | One neutral vacuum, in which nothing on one side of a cut has probability zero | Claim about the world | 16 |
| (m) | Left alone, everything flies apart in pieces long before the size of the room matters, and the energy of each depends on its momentum only | Claim about matter | 15 |
| (k) | What can be measured in a region can be put together from small parts of it | Claim about matter | 6 |
| (p) | The charge fits into a bounded region and has no long-range field | Restricts the result | 3 |
| (a) | An electric force with a very long but finite range would give the same measurements | Not proved by anyone | 1 |
| (x) | Near a cut matter behaves like fields down to the blur | Claim about matter | 17 |
| (b) | What holds at the edge of a viewpoint's patch also holds for a small ball, at every place, inside matter too | Extension, not proved | 5 |
| (u) | A hole that shrinks away leaves nothing with many hidden ways, and the rule for its heat holds almost to the end | **Claim about the world** | 3 |

**Numbers and kinds.** Not derived: the value of η, how large dark energy is, masses, and which matter and forces there are.

## 3. The chain

**Status.** *Agda*: the logical core is machine-checked, the physical reading is not. *Theorem*: a published theorem applied here. *Paper*: our own proof at the level of a physics paper. *Estimate*: order of magnitude.

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point |
|---|---|---|---|---|---|---|
| odds | What is open has odds, the same in alike situations, and odds mix | 0g 2a | | | Theorem | That every kind of situation has odds of its own |
| U | Two alike things alone act on each other in a fair way, the same however described | 0b 0i 2a | odds | | Paper, Agda `S2_FewerSentences: same-however-described, indecision-is-fair` | "Two are enough" is what brings in complex numbers |
| C | **Quantum theory,** with Born's rule | 0c 2a 2b | odds U | | Paper | "Nothing is preferred" must also hold for clear pairs |
| 1 | **Nothing is lost, and there are finitely many states** | 0a 0c | C | | Theorem | That today depends on yesterday at all |
| X | Turns are the rotations of a ball. **Space has three dimensions** | 0c 0e 1a 2a | C | | Paper | Facing some way must show in the smallest thing |
| moves | All changes of viewpoint come little by little | 0c 0f 1a | X | | Paper | That finitely many numbers say where one is |
| H | **One light cone for all, one time** | 0d 0f 1b 2a 2d | moves | (E) (L) | Paper, Agda `S2_LightCone: no-return, no-reach, no-share` | "Finite reach" is close to what we want to show |
| P | **The two sides of a cut are independent,** given what both can read | 0c 1b 2b | C H | (L) | Theorem, Agda `S2_TwoSides: shared-is-kept` | Only for regions further apart than the blur |
| S | The rest can read a body's energy, momentum, spin, centre of mass and charge | 0b 1a | C moves | | Paper, Agda `S2_TwoSides: turn-the-rest` | Only nearly true for boosts. That the list is complete is not proved |
| D | What is shared across a cut adds up, and does not grow with volume | 0a 2c | C H | | Paper, Agda `S2_AreaLaw: two-parts, area-law, only-links` | "At hand" is a strong demand, and it leaves matter aside |
| J | **It is a multiple of the area** | 0c 2a | D H | (E) | Paper | That the price of a cut is finite |
| J2 | **The price per area is the same everywhere and in every state** | 2a 2c | J | (L) | Paper, Agda `S2_SamePrice: same-price` | A field with a settled value at the cut would be a ground for another price |
| M | A cut has a least width | 2c | C H J | (x) | Paper | That the width is tiny is the value of η |
| Z | **In the small, every place looks like empty space** | 2a | C J | (E) | Theorem, Agda `S2_FewerSentences: grounds-fade` | Weak in numbers, and about most places, not all |
| G | **Area answers to energy** | 0c 0e 2a | C H J2 | (E) (A) (w) | Paper, Agda `S2_NothingPreferred: hides, second-law`, `S2_SamePrice: area-answers` | That our vacuum is the state where nothing is settled |
| T | Something travels as close to the top speed as one can tell | 2c | D G H S | (L) | Theorem, Agda `S2_TwoSides: not-from-afar` | Dark energy leaves room for a mass of about 1/horizon |
| 2 | A sealed box cannot collapse for ever | 0h | 1 | | Agda `SealedBox: never-merged` | What counts as sealed |
| 3 | Viewpoints that compare agree on what happened | 0h 1b | 1 C | | Agda `Gluing: glue`, `Meeting: always-agree` | Records that are almost but not quite clear |
| 5 | The generator behind a flat cut grows linearly with distance | | C G H M P | (A) (L) (v) (w) | Paper | The flat cut must be the edge of a viewpoint's patch |
| 6 | The vacuum gives no work | | C H 5 | (L) (m) (v) | Paper | Condition (m) holds only nearly, since G needs a room of finite size |
| 7 | **Einstein's equation, first order,** with G = 1/(4ħη) | | C H 5 6 | (v) (w) | Paper | Rests on step 5 |
| 7b | **Einstein's equation in full** | | 7 Z | (L) (b) | Paper | Condition (b). Z covers most places, not all, and a small ball is not a viewpoint's edge |
| dark | Dark energy is positive | 0c | G 7b | (E) | Estimate | Checked for a single mass only |
| 8 | **One top speed for everything, E² = m² + p²** | | C H T 5 | (L) (m) (v) | Paper | Uses that light can be made to pass everything |
| 10 | Two boosts combine to a rotation | | C H T 5 6 7 8 | (L) (k) (v) | Paper | The heavy body that passes must be far away |
| 11 | **The full symmetry of relativity for all matter** | | H P 10 | | Paper | Nearly exact, not known to be exact |
| 9 | **Antimatter exists, with the same mass** | | H J P S 11 | (k) (p) (v) | Theorem | Condition (p) |
| 13 | **Pauli's principle** | | H J P S X 11 | (k) (p) (v) | Theorem | Gives at most *d* per state. That *d* = 1 is measured |
| 20 | The same for electrons and protons | | 9 13 | (a) | Paper | Condition (a) |
| 15 | No lasting, even dark energy below w = −1 | | 6 7 | | Paper | Only if dark energy keeps to itself |
| 16 | No extra noise from spacetime | | J 5 7 11 | | Paper | Uses the measured strength of gravity |
| hole | From outside, a hole has as many ways to be as its area says | 2a | 5 7b Z | (u) | Paper, Agda `S2_OldHoles: ways-follow-price` | A bag inside, with hidden ways, obeys all the laws. Only (u) removes it |
| 17 | Neutral means exactly neutral | | hole | (u) | Estimate | Uses holes of four Planck lengths |
| 18 | Old holes give back what they took | 0a | P 1 hole | (u) | Paper, Agda `S2_OldHoles: old-hole` | Empty edge and settled whole pull in opposite directions (the firewall puzzle) |
| 19 | Facts exist only for a viewpoint | 0a 0b 0h | 1 | | Agda `NoOutside: settled-at-a-place, both-at-once` | It says where facts are, not why a certain one comes out |

*Steps 4 and 12 of Sprint 1 are now parts of H and X. Step 14 (at most four dimensions) is replaced by X.*

## 4. Where the premises of Sprint 1 went

| Premise | Now |
|---|---|
| Q | C |
| N | 1 |
| C1 | J J2 |
| C2 | G hole 1 |
| V1 | X H T Z |
| V2 | M |
| V3 | P S |
| Three dimensions | X |

Seven conditions of Sprint 1 are gone: (t), (f), (g), (e), (h), (s) and (c). (r) has become (L). New are (E), (A), (x) and (b).

## 5. What carries how much

Take one clause away and see which of the 35 results fall. *Fall* means that this proof no longer works, not that the result becomes false.

| Clause | Falls | Clause | Falls | Clause | Falls |
|---|---|---|---|---|---|
| 0a settled whole | 27 | 0f can move | 27 | 1b fits together | 26 |
| 0b nothing outside | 34 | 0g really open | 35 | 2a nothing preferred | 35 |
| 0c finite questions | 33 | 0h gets settled | 3 | 2b nothing ruled out | 33 |
| 0d finite reach | 25 | 0i two are enough | 34 | 2c at hand | 23 |
| 0e faces some way | 28 | 1a the same | 28 | 2d stays settled | 25 |

- **Ten results need no condition at all:** odds, U, C, 1, X, moves, S, 2, 3 and 19. Among them are quantum theory and the three dimensions.
- **Gravity and relativity now need every clause except 0h.** In Sprint 1 they did not use Laws 0, 1 and 2 at all.
- **The condition that carries most is (E),** together with (L): 25 of 35 each.

## 6. Two arrows that are new in this version

**J2, the same price everywhere.** Until now "the price η is the same in every state" was an input, and most of gravity hung on it. It follows from Law 2 read as it stands. Suppose two small cells of a cut had different prices. That would need a ground, and the ground would have to be at hand, at the cell. Where no matter touches the cut, there is none. So the prices are equal. Matter that does touch the cut is counted as visible. **What is left at the cell is curvature.** It makes a difference of about (size of the cell / radius of curvature)², which goes away for small cells. *(Agda: `same-price`)* This takes for granted that no other built-in length is much larger than a cell. A law with a very large extra term in the curvature would break it (Gemini, turn 24). That is now part of condition (L).

*Another way out remains.* A field that has a settled value at the cut would be a ground there, and then the price may vary from place to place. Theories of this kind are known (Brans and Dicke, 1961). One can always choose the measure of length so that the price is the same again. Then Einstein's equation holds, but the masses of things vary with the field. **So the laws do not say that everything falls alike.** That such a field is not seen is a measured fact.

Then area *must* answer. The number of ways that are left depends on the matter. It is also η × area with a fixed η. So if two states of matter leave different numbers of ways, the areas differ *(Agda: `area-answers`)*. **Geometry cannot stay as it is.**

**7b, the full equation.** Step 7 is about small changes of flat, empty space. By Z every small enough region looks like that. In such a region the full equation *at one place* is the same as the first-order equation (script). So the first-order equation, used at every place, is the full one. Jacobson used this step in 1995 and 2015. **It needs condition (b)** (Gemini, turn 24): theorem G is about the edge of a viewpoint's patch, and here it is used for a small ball, also inside matter.

This also mends the hole theorem. It needs the law for heat and area of *large* holes, which step 7 alone does not give (Gemini, turn 22).

## 7. Where physics may still be hiding

1. **2a does many jobs.** Ten arrows use "nothing is preferred" directly. In turn 25 it got one exact form, and it is one principle. But one has to say what counts as a preference. Too short a list gives nothing. Too long a list would forbid gravity: if even the number of hidden ways had to be alike, no cut could answer to matter.
2. **(E): our vacuum is the state where nothing is settled.** Most of gravity rests on it. It is a claim about the world, not a law.
3. **(L): the world has very different sizes.** The laws hold together only because of that (turn 21 and Gemini, turn 22). They do not explain it.
4. **0d and 0i** are the two clauses that look most like physics.
5. **(u): nothing with many hidden ways is left of old holes.** The laws allow a bag.
6. **Two regimes in one chain** (Gemini, turn 26). Theorem G needs a room of finite size. Steps 6, 8 and 10 use pieces that fly apart for ever. Both hold only nearly. For a laboratory of one metre the mismatch is at most about 10⁻²⁶. That these small errors stay small through steps 6, 8 and 10 is argued, not proved.
7. **There is no known world in which all clauses and conditions hold,** not even nearly. For each group of clauses there is one. For all at once there is none. Taken exactly, the clauses contradict each other (turn 21).
8. **Old holes.** Step 18 uses a settled whole and an edge that looks empty. For an old hole these two pull in opposite directions. We say that no viewpoint sees both. That is a choice, not a proof. It touches only the last block: hole, 17 and 18.
9. **The old steps 5 to 20** are our own proofs at the level of a physics paper. No outside physicist has checked them.
