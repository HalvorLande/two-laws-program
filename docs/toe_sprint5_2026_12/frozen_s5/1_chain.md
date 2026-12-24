# From three laws to physics: the whole chain

**Sprint 5. Frozen in turn 43. Opus 5.6.** The old rows were attacked in Sprints 1 to 4, the new ones by Gemini in turns 2 to 42, and by seven fresh readers in turns 31, 33, 35, 37, 39, 41 and 43. No outside physicist has checked any of it.

The tables in section 3 are read by a script (`verification/probes_opus/s5_t023_drafts.py`). It follows every arrow back to the laws.

## 1. The three laws

> **Law 0 (Appearance).** There is one settled whole *(0a)*. It appears only from within *(0b)*, to finite viewpoints: finitely many questions settle what one can know *(0c)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*. Some of it gets settled, and what has happened can be told from chance *(0h)*. Two things that are alike can change each other, little by little, without a third *(0i)*.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same *(1a)*. What appears to different viewpoints must fit together *(1b)*.
>
> **Law 2 (Becoming).** Nothing is preferred *(2a)*, and nothing is ruled out *(2b)*, without a ground. A ground must be settled, and it must be at hand: what does not touch shares only what it has brought with it *(2c)*.

**Three changes since Sprint 4.**

| Clause | Was | Is | Why |
|---|---|---|---|
| 0h | Not there | *Some of it gets settled, and what has happened can be told from chance* | Without it the proof of odds has a hole (`2_who_can_bet.md`, section 1). And we know of no other clause that forbids a world without a true trace (`3_beginning.md`, section 4) |
| 2c | *What does not touch shares nothing* | *What does not touch shares only what it has brought with it* | Read as it stood, it was false: things that have parted share. It was meant for empty space only, and did not say so (`2_who_can_bet.md`, section 7) |
| 0i | *Two alike* | *Two things that are alike* | Clearer. Nothing else changes |

**What the words mean, exactly.** These are not extra laws. But the chain rests on them, so they stand here and not in a footnote.

1. **"Open" (0g)** means that no method can win without limit by betting on it. That gives odds. *That the other answer was possible, too, is not enough.*
2. **"Settled", "open" and "shared"** are then counted in bits. They do not say how hard it is to find something out. *Can tell* means: some viewpoint could, however large, skilled and patient, *as far as a finite room allows* (`2_who_can_bet.md`, section 5).
3. **"Settled" is said of two things.** The *whole* is settled: nothing about it is left open, for there is nobody outside for whom it could be. For a *viewpoint* much is open. "Some of *it* gets settled" speaks of what was open to a viewpoint.
4. **"Preferred" (2a).** Take two choices with equally many alternatives. If nothing settled and at hand tells them apart, then a move turns one into the other, alternative by alternative. A move keeps what is settled, the odds, what can be reached, and what can be told apart. The same goes for two viewpoints, and there a move also keeps what comes next and how likely. **This clause carries four things:**
   - Alike choices have alike odds. At a first moment this is said of the state itself, too: a room is not in one of several ways if none of them has a ground (`3_beginning.md`, section 2).
   - Viewpoints that move differently are alike. **This is Einstein's principle of relativity.**
   - There is one rule for all steps, and no moment counts more than another.
   - Nothing is its own ground. Otherwise the clause would forbid nothing. And a rule is a ground for what it brings about, not for what it only lets stand (`4_order_and_true_traces.md`, section 1).
5. **"Can be told from chance" (0h)** means that somewhere there is a *true trace*: something settled that tells of a past with better odds than chance. *Chance* is what the odds of that past, given the same trace, would be if all ways counted alike. Once nothing is lost (row *1*), there is one exactly where there is order (`4_order_and_true_traces.md`, section 3).
6. **"Touch" (2c).** Two things touch if one can act on the other without anything between them. *What has never been together* has brought nothing, so it shares nothing. *In empty space* there is nothing that could have brought anything, so there what does not touch shares nothing, whatever else is known.
7. **"Can move" (0f)** means also: go on steadily, slower or faster than another.
8. **How nearly.** In a finite room the clauses cannot all hold exactly. Each of them fails for as few bits as the room forces (`frozen_s4/3_relativity.md`, section 4).
9. **"At some moment" (0e)** means that a life is counted in steps. Each counts as one, also when the room comes back to what it was. Between two moments there are finitely many (`3_beginning.md`). *This is said of the moments of one life.* The rows from *moves* on compare viewpoints whose clocks differ by as little as one likes. How the two fit we have not shown.
10. **"Room"** is said of two things. The *room so far* is all that can have reached a viewpoint. It never gets smaller. *Pasts*, *order*, *price* and *ends* speak of it, and there a ground is asked for (`3_beginning.md`, section 1). The *room* that a viewpoint has around it now, up to its edge, can get smaller. J, G, *dark* and page 6 speak of that one.

*0d and 2d are not needed (`frozen_s3/12_out_of_reach.md`). So the codes have gaps.*

## 2. What is not in the laws

| Code | In words | Kind | Results that need it |
|---|---|---|---|
| (E) | The vacuum we know is what the laws call empty: nothing is settled there but the room and the viewpoint | **Claim about the world** | 35 |
| (L) | There is a wide window of sizes without any other built-in length | **Fact about sizes** | 34 |

**The score: 13 clauses and 2 conditions, 15 in all.** Sprint 4 said 14. Counted rightly it was 15 as well, since its first row leaned on 0h without saying so. **So for a reader who does not count what is said about grounds and steps (section 1, points 4 and 9), nothing has been added since Sprint 4 but the saying of it. And 15 new rows have come out.** Beside it stand:
- **14** for a reader who says that "really open" already means that one can keep an account of one's bets.
- **16** for a reader who counts points 1, 2 and 8 of section 1 as a demand of their own.
- **17** for a reader who also counts what steps 9 and 13 are about: things whose far-reaching field, gravity aside, is at most electric.

*Whoever counts what is said about grounds in point 4 as a demand of its own adds one to each. Whoever counts the steps of point 9 as one, too, adds another.*

**Numbers and kinds** are not derived: the value of η, how large dark energy is, how large the first room was, masses, and which matter and forces there are.

## 3. The chain

**Status.** *Agda*: the logical core is machine-checked, the physical reading is not. *Theorem*: a published theorem applied here. *Paper*: our own proof at the level of a physics paper. *Estimate*: order of magnitude.

**Proof.** s1 to s5 are the frozen folders of Sprint 1 to 5, the next number is the number of the page. So "s3/12 §1" is `frozen_s3/12_out_of_reach.md`, section 1. **Older pages speak of (B) and of steps 10 and 11. Read *cone* for (B), *rel* for 11, and *rel* with *flow* for 10.**

### The 40 rows of Sprint 4

Rows marked * have changed since then.

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| odds * | What is open has odds, the same in alike situations, and odds mix | 0g 0h 2a |   |   | Paper, Agda `S2_EveryRun: no-law-of-frequency` | **That there are odds at all is put in,** by the meaning of "open". And they are never quite sharp (row *sharp*). That an account can be kept of every kind of question is 2b, and row C has it | s5/2 §2 |
| U | Two alike things alone act on each other in a fair way, the same however described | 0b 0i 1a 2a | odds |   | Paper, Agda `S2_FewerSentences: same-however-described, indecision-is-fair`, `S3_FewerClauses: moved-is-same` | "Two are enough" is what brings in complex numbers | s2/6 §2 |
| C | **Quantum theory,** with Born's rule | 0c 1a 2a 2b | odds U |   | Paper | "Nothing is preferred" must also hold for clear pairs | s2/2 §4, §5 |
| 1 * | **Nothing is lost, and there are finitely many states** | 0a 0c 0h 2a 2b | C |   | Theorem | That there is one rule for all steps (2a), and that a room can be open between two sizes (2b) | s2/2 §6, s4/8 §3, s5/2 §4 |
| X | Turns are the rotations of a ball. **Space has three dimensions** | 0c 0e 1a 2a | C |   | Paper | Facing some way must show in the smallest thing | s2/6 §3 |
| moves | All changes of viewpoint come little by little | 0c 0f 1a | X |   | Paper | That finitely many numbers say where one is | s2/6 §3 |
| edge | **Something always stays out of reach,** and it has at least as many ways to be as all that can be reached | 0a 0g 1b | C | (E) | Paper, Agda `S3_FewerClauses: out-of-reach`, `S3_HardQuestions: bits-outside, all-settled` | It counts bits. A viewpoint that gathers less than half of everything would never notice | s3/12 §1, s3/13 §1 |
| H | **One light cone for all, one time, and no way back** | 0f 1b 2a 2c | edge moves | (E) (L) | Paper, Agda `S3_FewerClauses: none-at-once, no-way-back, not-all-speeds`, `S3_HardQuestions: limit-needs-error, one-piece` | Moving viewpoints must be alike up to a share smaller than (own travel) / (size of the room) | s2/4 §1, s3/12 §2, s3/13 §2 |
| rel | **Relativity for all matter, in the empty room.** What comes next, and how likely, is the same for viewpoints that move differently | 2a 1b | C H moves | (E) | Paper, Agda `S4_EverythingMoves: short-list-is-not-enough` | **It is put in, not derived:** for viewpoints that move differently, 2a *is* Einstein's principle of relativity. And in a finite room it holds only nearly | s4/3 §2 |
| P | **The two sides of a cut are independent,** given what both can read | 0c 1b 2b | C H | (L) | Theorem, Agda `S2_TwoSides: shared-is-kept` | Only for regions further apart than the blur | s2/5 §2 |
| S | The rest can read a body's energy, momentum, spin, centre of mass and charge | 0a 0b 1a | C moves |   | Paper, Agda `S2_TwoSides: turn-the-rest`, `S3_FewerClauses: moved-is-same, outside-is-one` | Only nearly true for boosts. That the list is complete is not proved, and *cone* and *flow* do not need it | s2/5 §3 |
| cone | **One light cone for everything, also where matter bends it.** A far-reaching influence has the same strength for all | 0c 1a | rel S P C | (L) | Paper, and known theorems. Agda `S4_NoCollisions: left-alone, adds-up, keeps-relative, nothing-to-ask` | It needs *rel* to better than ℓ/*a*. That a relation nobody can ask about is not there (1a). First order. Up to (built-in length)/(distance) | s4/4 §2 |
| D * | What is shared across a cut adds up, and does not grow with volume | 0a 2c | C H | (E) | Paper, Agda `S2_AreaLaw: two-parts, area-law, only-links` | Speaks of empty space, and leaves matter aside | s2/3 §1 |
| J | **It is a multiple of the area** | 0c 2a | D H | (E) | Paper | That the price of a cut is finite | s2/4 §4 |
| J2 | **The price per area is the same everywhere and in every state** | 2a 2c | J | (L) | Paper, Agda `S2_SamePrice: same-price`, `S4_MixedKinds: fixed-places` | A field with a settled value at the cut would be a ground for another price | s2/1 §6 |
| Z | **In the small, every place looks like empty space** | 2a | C J | (E) | Theorem, Agda `S2_FewerSentences: grounds-fade` | Weak in numbers, and about most places, not all. Much too weak to say how light is bent: for that there is *cone*. Used by *hole* only | s2/6 §6 |
| G | **Area answers to energy** | 0a 0b 0c 0e 1a 2a 2c | C H J2 |   | Paper, Agda `S2_NothingPreferred: hides, second-law`, `S2_SamePrice: area-answers`, `S3_WholeRoom: nothing-hidden, nobody-can-tell`, `S3_EmptyRoom: one-empty, nothing-impossible`, `S3_RingOfLight: answers` | That the state where nothing is settled is also our vacuum. This is (E), and it comes in with H and J2 | s2/3 §7, s3/2 §1, s3/3 §4 |
| T | Something travels as close to the top speed as one can tell | 2c | D G H S | (L) | Theorem, Agda `S2_TwoSides: not-from-afar` | Dark energy leaves room for a mass of about 1/horizon. Nothing rests on it any more | s2/5 §4 |
| 2 | A sealed box cannot collapse for ever |   | 1 |   | Agda `SealedBox: never-merged` | What counts as sealed | Agda, s1/1 |
| 3 | Viewpoints that compare agree on what happened | 1b | 1 C |   | Agda `Gluing: glue`, `Meeting: always-agree` | Records that are almost but not quite clear | Agda, s1/1 |
| 5 | The generator behind a flat cut grows linearly with distance |   | C G H P cone | (L) | Paper | The flat cut must be the edge of a viewpoint's patch | s1/2, s2/3 §8 |
| 6 | The vacuum gives no work |   | C H 5 cone |   | Paper, Agda `S3_NoPieces: never-below` | That energy has a floor and not a ceiling is a choice of words for the sign of *i* | s4/4 §5 |
| 7 | **Einstein's equation, first order,** with G = 1/(4ħη) |   | C H 5 6 |   | Paper | Rests on step 5. The number 2π comes in here, by a known theorem (Borchers) | s1/3, s4/5 §4 |
| flow | **The flow of a flat side is 2π times the boost along it** | 1a | rel C P S 5 7 |   | Paper, Agda `S4_ShortRoad: flow-follows, same-flow`, `S4_HalfTurn: nothing-beside, flow-is-boost` | Leans on S for boosts, which is only nearly true. And, like *cone*, on 1a | s4/5 §2 |
| 8 | **One top speed for everything, E² = m² + p²** |   | rel H 6 |   | Paper | None of its own. Nothing rests on it | s4/3 §5 |
| M | There is a least distance from a cut. Closer than that, things cannot be pinned down at the natural cost | 2a 2c | C J 7 |   | Paper | That the least distance is tiny is the value of η | s3/5 §3 |
| reach | From any half space or cone, the empty state reaches everything | 0c 0e | C H rel 6 | (E) | Theorem, Agda `S3_BigQuestions: reaches-all` | Energy is never negative only nearly, in a finite room | s3/5 §1 |
| 7b | **Einstein's equation in full** | 1a 2c | 7 rel cone C J2 P | (L) | Theorem, Agda `S3_EmptyRoom: weighs-itself`. Counted by script at second and third order | From fourth order on it leans on known theorems, and one of them assumes an action. Before that none is assumed | s4/6 §2 |
| dark * | **Dark energy is positive** | 0c 2a | edge H 7b | (E) | Paper, Agda `S3_HardQuestions: no-last-moment, outgrows` | The room must last longer than light needs to cross it. It need not last for ever | s3/12 §3, s3/13 §4 |
| 9 | **Antimatter exists, with the same mass** |   | H J P S reach rel flow |   | Theorem | Says nothing about far-reaching fields whose carriers are charged | s1/5, s3/5 §2, s3/10 §3 |
| 13 | **Pauli's principle** |   | H J P S X reach rel flow |   | Theorem | Gives at most *d* per state. That *d* = 1 is measured | s1/5, s3/5 §2, s3/10 §3 |
| 20 | The same for electrons and protons | 0a 0b 0c | 9 13 P |   | Paper, Agda `S3_LooseWorlds: endless-only` | The world next door obeys only what 9 and 13 need, not all the laws: 17 forbids it. And the error is known to first order in α only | s1/6, s3/10 §2, s3/13 §6 |
| 15 | **Dark energy below w = −1 must be paid for in openness.** An even, lasting part of the world that keeps to itself is not below −1 | 2b | 6 7 flow |   | Paper, and a known theorem | The theorem is known for fields, and our sides fulfil its premise. Bounds a part with *much* openness only weakly | s4/8 §1 |
| 16 | No extra noise from spacetime. No equal steps of area above about 2 Planck areas |   | C cone J 5 7 rel flow |   | Paper | Uses the measured strength of gravity | s4/8 §2 |
| kept * | In a finite room, what can be asked from now on can also be asked from any later moment on | 0c 1a | H | (E) | Paper, Agda `S3_NoBags: same-size, nothing-lost` | Only as long as the room lasts | s3/4 §2 |
| hole | From outside, a hole has as many ways to be as its area says, and no small thing has many hidden ways | 1a 1b 2a 2b | 5 7b C J Z flow | (E) | Paper, Agda `S2_OldHoles: ways-follow-price`, `S3_NoBags: both-count, hovers` | That the edge of an old hole still looks like empty space from outside | s3/4 §1, s2/7 §5 |
| 17 | No charge without a field of its own is kept exactly |   | hole |   | Estimate | That the neutron is exactly neutral needs holes of four Planck lengths | s3/4 §4 |
| 18a * | Nothing that falls into a hole is lost for good | 0a | P 1 kept |   | Paper | The hole must be gone before the room ends. Says nothing about when it comes back | s3/4 §2 |
| 18b * | It comes back with the radiation, before the hole is gone | 0a 2c | 18a hole kept C | (E) | Paper, Agda `S2_OldHoles: old-hole`, `S3_LooseWorlds: one-state, nearly, takes-none` | Nobody may change the inside of an old hole from far away. Not proved. And for the last few bits the area is only a few Planck lengths wide. And the hole must be gone before the room ends | s3/10 §1, s2/7 §5 |
| 19 | Facts exist only for a viewpoint | 0a 0b | 1 |   | Agda `NoOutside: settled-at-a-place, both-at-once` | It says where facts are, not why a certain one comes out | Agda, s1/1 |

### 15 new rows

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| whole | **The whole has no date.** What can have a beginning is the past of a viewpoint | 0a 0b 1a |   |   | Paper, Agda `S3_FewerClauses: moved-is-same` | Does not say that there is no first event | s5/3 §1 |
| pasts | The past of a viewpoint is a beginning with nothing, or a room with more than one way that has always been the same and never starts to grow | 0a 0c 0e 0g 1a 2a 2c | C 1 |   | Paper, Agda `S5_Beginning: two-pasts, returns`, `S5_Order: been-here, no-late-start` | The room so far must be finite, and between two moments there are finitely many steps. And that sharing takes an act, so that at a first moment nothing is shared yet. And that 2a is said of the state itself, and not only of the odds. And that no moment is preferred for what comes from elsewhere, either | s5/3 §2 |
| throat | What comes after a throat with *d* ways shares at most 2 ln *d* with what came before |   | C 1 |   | Paper, Agda `S5_Beginning: never-smaller, throat` | None of its own | s5/3 §3 |
| order | **The order of a room as a whole comes only from growth within,** here or elsewhere. A stranger brings none | 0a 2a 2b 2c | C 1 |   | Paper, Agda `S5_Order: order-balance, strangers-only, sealed` | Does not count in how an answer came out. Says nothing about how much of it shows place by place. Grounds are asked for in the room so far. What counts as one: a rule is one for what it brings about. A stranger is something of which neither the rule nor anything at hand says anything | s5/4 §1 |
| price | A true trace must be paid for with order. Where nothing is settled there is none |   | C 1 |   | Paper | None of its own | s5/4 §2 |
| ends | **Whoever has a true trace has a beginning.** In an endless time in one finite room, nothing can be told in the end but what is kept for ever there | 0c 0e 0h 1a 2a 2c | C 1 pasts order price |   | Paper | That a life is counted in steps, and that all of them count alike. In physics this is the measure problem. And that a rule is no ground for what it only lets stand | s5/4 §3 |
| arrow | **Light and memory are one arrow.** Where a life begins with nothing, it points away from there. Along it heat can fall only by what those who meet share already, as long as nobody counts in how an answer came out. The growth of lengths is no arrow | 0e 2c | C 1 |   | Paper, Agda `S5_Arrow: nested, no-return, common-past, never-below` | The words *so far*, and 2c, look back. They give light and memory their direction. Heat is counted place by place | s5/5 §1, §2, §3 |
| sharp | A closed room that can hold *N* bits can settle at most *N* answers with even odds if it is settled at the start, and never more than 2*N*. **So from settled answers alone, odds near one half are never sharper than about 1/(4√*N*)** |   | C 1 |   | Paper, Agda `S5_Beginning: never-smaller` | Counts all that has left the room as part of it. Says nothing about what is not settled until the end. There one can do much better | s5/2 §5 |
| shrink | A closed room can go over into a smaller one only by paying with order |   | C 1 |   | Paper | The chance is for one step, and the room must be closed. Order is counted by the most likely way, and "empty" speaks of the odds over all moments | s5/6 §1 |
| fill | A flat room in which heat rules is full to the share 4/3 × (warmth of an empty room of this size) / (warmth of the heat) |   | 7b J flow | (L) | Paper | Uses the area rule for a room that is not empty | s5/6 §5 |
| down | In any one step dark energy goes up with a chance of at most e^(−*n*), where *n* is how much less the new room can hold |   | shrink J 7b dark |   | Paper | All ways of the room must be alike. It speaks of steps and rests on *moves*, and how the two fit is not shown (section 1, point 9). Does not say which room comes next. That there is more than one kind of empty room is allowed (2b), not shown | s5/6 §3 |
| hot | *If* a small, nearly empty room ends everywhere at once, and the new room is flat, its dark energy becomes matter, which is hot once it is stirred |   | 7b 6 | (L) | Paper | That there was such a room is assumed, and that the new one is flat. **And that it ended everywhere at once:** a step by chance makes bubbles, and it takes a clock | s5/6 §4 |
| tilt | *If* the first growth was in such a room, and its pace changed slowly, its gravity waves are not stronger at shorter wavelengths |   | 15 7b flow J |   | Paper, and the usual calculation | That there was such a room is assumed. And it speaks only for waves from the empty room itself, not from later events | s5/6 §7 |
| next | **There is a next step, as long as there is more to come.** From one way to be there is only up, and a step that is open comes in the end | 0e 2a 2b | C 1 shrink |   | Paper | That there is a larger room than ours is not said. And that the step has the same chance at every moment and is not called back | s5/6 §2 |
| pace | A room grows at a pace between 0 and 3, set by what fills it. For quanta without a length of their own it is 2 |   | 7b 15 H dark | (L) | Paper | For a flat, even room, and matter whose pressure depends on its density only | s5/6 §6 |

**55 rows, no circle, longest path 16.**

**Results that nothing else rests on:** T, 2, 3, 8, M, 20, 16, 17, 18b, 19, whole, throat, ends, arrow, sharp, fill, down, hot, tilt, next and pace.

**What changed in the old rows**

| Row | Change | Why |
|---|---|---|
| *odds* | and 0h | Whoever bets must keep an account |
| *1* | and 0h, 2a | That today depends on yesterday now has a ground |
| *D* | (E) by name | The clause 2c says "nothing" only where space is empty. It had (E) already, by way of H |
| *dark*, *kept*, *18a*, *18b* | Say less | A room need not last for ever (*next*) |

## 4. What carries how much

Take one clause away and see which of the 55 results fall. *Fall* means that this proof no longer works, not that the result becomes false.

| Clause | Falls | Clause | Falls | Clause | Falls |
|---|---|---|---|---|---|
| 0a settled whole | 50 | 0f can move | 36 | 1a the same | 54 |
| 0b from within | 54 | 0g really open | 54 | 1b fits together | 36 |
| 0c finite questions | 52 | 0h can be told from chance | 54 | 2a nothing preferred | 54 |
| 0e faces some way | 41 | 0i two are enough | 53 | 2b nothing ruled out | 52 |
| | | | | 2c at hand | 38 |

- **20 results need no condition at all:** odds, U, C, 1, X, moves, S, 2, 3, 19, whole, pasts, throat, order, price, ends, arrow, sharp, shrink and next.
- **The beginning is among them.** *Ends* rests on all clauses but 0f and 1b, and on neither condition.
- **Gravity and relativity need every clause.**

## 5. Where physics may still be hiding

1. **2a.** It carries four things (section 1, point 4). One of them is the principle of relativity.
2. **How nearly 2a holds.** *Cone* needs it to better than ℓ/*a*, that is 10⁻³⁵ for one metre. No finite world with forces at every place is known to be that good.
3. **0g.** That what is open has odds is what the word is taken to mean.
4. **0h.** It asks that something gets recorded, and for order somewhere. That order is not eternal is then derived, but only for one who counts all moments alike. In physics that is disputed.
5. **(E).** Most of gravity rests on it, and the light cone. Since this sprint it also says that in empty space nothing has been brought from afar. It cannot be derived: a settled ether obeys all clauses, and it lasts the longer, the larger the room is.
6. **(L).** The world has very different sizes. The laws do not explain it, and growth does not either: a whole can be finite, and there can be a built-in length at every size (`6_first_rooms.md`, section 9).
7. **0i** is the clause that looks most like physics.
8. **1a in *cone*, *flow* and *whole*.** What nobody can ask about is not there. Whoever rejects this keeps (B) of Sprint 3 as a condition.
9. **7b** leans on known theorems from the fourth order on.
10. **J2 and fields that wake up.** In a dense star a field can wake up that is zero in empty space. It changes masses, not the light cone.
11. **Old holes.** Nobody may be able to change the inside of an old hole from far away. That is a demand, not a proof.
12. **The formal Law 0 of Paper 1** differs from the wording above in two places (`frozen_s4/0_what_sprint4_shows.md`, "Two decisions for Halvor").
13. **No outside physicist has checked any of this.**
