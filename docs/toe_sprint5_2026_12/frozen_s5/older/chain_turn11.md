# The chain with 0h: a working copy

**Since turn 23 the chain is `frozen_s5/1_chain.md` (draft).** This copy is kept as it was attacked in turn 22. Row *sharp* says less now, and 2c has a new wording there.

**Sprint 5, turn 11, with the changes of turns 13, 15, 17, 19 and 21. Opus 5.6. DRAFT.** The first 12 new rows were checked by Gemini in turn 12. *Next* and *pace* are from turn 15, checked in turn 16. *Arrow* is from turn 17, checked in turn 18. **Row *odds* has a new arrow since turn 19, and row *1* since turn 21.** *Sharp* is from turn 21. No outside physicist has checked any of this. It holds only what is new or changed. The other rows stand as in `frozen_s4/1_chain.md`. A script reads both and follows all arrows (`verification/probes_opus/s5_t011_chain.py`).

## 1. Law 0

> **Law 0 (Appearance).** There is one settled whole *(0a)*. It appears only from within *(0b)*, to finite viewpoints: finitely many questions settle what one can know *(0c)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*. **Some of it gets settled, and what has happened can be told from chance *(0h)*.** Two alike can change each other, little by little, without a third *(0i)*.

Laws 1 and 2 are unchanged.

**What 0h means, exactly.**
1. *Before there are odds:* somewhere an account can be kept. Something was blank, and is now one way or the other according to what came. Row *odds* needs this.
2. *When there are odds:* somewhere there is a *true trace.* It is something settled that tells of a past which costs at least one bit more than the trace, with odds nearer to sure than to chance. *Chance* is what the odds would be if all ways counted alike. That past could have been otherwise, and is not kept for ever anyway. Row *ends* needs this.

**A point on "nothing is preferred" (2a).** It holds for moments as for places. A viewpoint knows only by its traces which moment it is. And a thing is no ground for itself, for then 2a would forbid nothing.

**The score: 13 clauses and 2 conditions, 15 in all.** Sprint 4 had 14, but its first row leaned on 0h without saying so (turn 19). Beside it stand 16 and 17, for the same two readers as before, and 14 for one who says that "really open" already means that one can keep an account of one's bets.

## 2. Old rows that change

**Two get a new arrow:**

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| odds | What is open has odds, the same in alike situations, and odds mix | 0g 0h 2a |   |   | Paper, Agda `S2_EveryRun: no-law-of-frequency` | That there are odds at all is put in, by the meaning of "open". And they are never quite sharp (row *sharp*) | turn 19 §2, §4 |
| 1 | **Nothing is lost, and there are finitely many states** | 0a 0c 0h 2a | C |   | Theorem | That there is one rule for all steps. This is 2a. *That today depends on yesterday* now comes from 0h | turn 21 §2 |

**Four say less.** Their arrows do not change.

| Id | Result | Weakest point now |
|---|---|---|
| dark | Dark energy is positive | The room must last longer than light needs to cross it. "For ever" is not needed, and by *ends* it is not true |
| kept | In a finite room, what can be asked from now on can also be asked from any later moment on | Only as long as the room lasts |
| 18a | Nothing that falls into a hole is lost for good | The hole must be gone before the room ends |
| 18b | It comes back with the radiation, before the hole is gone | The same, besides the old point about the inside of an old hole |

## 3. New rows

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| whole | **The whole has no beginning and no history.** Only a viewpoint can have one | 0a 0b 1a |   |   | Paper, Agda `S3_FewerClauses: moved-is-same` | "History" means something that a viewpoint could tell | turn 1 §1 |
| pasts | The past of a viewpoint is a beginning with nothing, or a room that has always been the same and never starts to grow | 0c 0e 0g 2a 2c | C 1 |   | Paper, Agda `S5_Beginning: two-pasts, returns`, `S5_Order: been-here, no-late-start` | Speaks of all that can have reached the viewpoint, and that must be finite. Takes from row 1 that today follows yesterday | turn 1 §2, turn 3 §1 |
| throat | What comes after a throat with *d* ways shares at most 2 ln *d* with what came before |   | C 1 |   | Paper, Agda `S5_Beginning: never-smaller, throat` | None of its own | turn 1 §4 |
| order | **Order comes only from growth within.** What comes from elsewhere brings none | 2a 2b 2c | C 1 |   | Paper, Agda `S5_Order: order-balance, strangers-only, sealed` | "Nothing at hand says anything about it" is meant strictly. "At hand" is who has acted on whom, without lengths | turn 3 §2 |
| price | A true trace must be paid for with order. Where nothing is settled there is none |   | C 1 |   | Paper | None of its own | turn 5 §2 |
| ends | **Whoever has a true trace has a beginning, and no part of its life is an endless time in one finite room** | 0c 0e 0h 1a 2a 2c | C 1 pasts order price |   | Paper | That all moments count alike. In physics this is the measure problem. Takes from row 1 that today follows yesterday | turn 7 §1, §2 |
| arrow | **Light, memory and heat are one arrow,** and it points away from the beginning. The growth of lengths is no arrow | 2c | C 1 order |   | Paper, Agda `S5_Arrow: nested, no-return, common-past, never-below` | Heat is counted place by place, for one who does not follow what is shared | turn 17 §1, §2, §3 |
| sharp | A room that can hold *N* bits can settle at most *N* fair answers. So odds are never sharper than about 1/(3√*N*) |   | C 1 |   | Paper, Agda `S5_Beginning: never-smaller` | For settled answers. Many uses of one and the same thing go another way | turn 21 §3 |
| shrink | A closed room can go over into a smaller one only by paying with order |   | C 1 |   | Paper | The chance is for one step, and the room must be closed | turn 9 §1 |
| fill | A flat room with heat is full to the share 4/3 × (warmth of an empty room of this size) / (warmth of the heat) |   | 7b J flow | (L) | Paper | Uses the area rule for a room that is not empty | turn 1 §6 |
| down | From one empty room to the next, dark energy goes down |   | shrink J 7b dark |   | Paper | That there is more than one kind of empty room is allowed (2b), not shown | turn 9 §1 |
| hot | *If* a small empty room ends, its dark energy becomes heat |   | 7b 6 | (L) | Paper | That there was such a room is assumed | turn 9 §2 |
| tilt | *If* the first growth was in such a room, its gravity waves are not stronger at shorter wavelengths |   | 15 7b flow J |   | Paper, and the usual calculation | Only for waves from the empty room itself, not from later events | turn 9 §4 |
| next | **There is a next step.** From one way to be there is only up, and a step that is open comes in the end | 2a 2b | C 1 shrink |   | Paper | That the step has the same chance at every moment and is not called back. An exact cancelling of two ways out would stop it | turn 15 §2 |
| pace | A room grows at a pace between 0 and 3, set by what fills it. For quanta without a length of their own it is 2 |   | 7b 15 H | (L) | Paper | For a flat, even room | turn 15 §3 |

## 4. What the script finds

- **55 rows, no circle, longest path 16.**
- **The beginning needs no condition.** *Ends* rests on all clauses but 0f and 1b, and neither on (E) nor on (L). So it holds also where lengths mean nothing. *I had put H into its proof in turns 1, 3 and 7. It is not needed* (section 5).
- **20 rows need no condition now:** odds, U, C, 1, X, moves, S, 2, 3, 19, whole, pasts, throat, order, price, ends, arrow, sharp, shrink and next.
- **0h stands at the root.** Row *odds* needs it, so without it only *whole* is left.

| Clause | Falls | Clause | Falls | Clause | Falls |
|---|---|---|---|---|---|
| 0a settled whole | 50 | 0f can move | 36 | 1a the same | 54 |
| 0b from within | 54 | 0g really open | 54 | 1b fits together | 36 |
| 0c finite questions | 52 | 0h can be told from chance | 54 | 2a nothing preferred | 54 |
| 0e faces some way | 39 | 0i two are enough | 53 | 2b nothing ruled out | 52 |
| (E) | 35 | (L) | 34 | 2c at hand | 38 |

## 5. Why H is not needed for the beginning, nor for the arrow

1. *The room so far never gets smaller.* What had reached me yesterday has reached me today by way of yesterday. That is only the joining of two steps. It does not matter how fast anything goes.
2. *A room that has always been the same never starts to grow.* This speaks of one room and its states.
3. *Nothing can be settled in a mean state that never changes.* In turn 7 I said that its ground lies in the state *before,* by H. But the state is the same at all moments, so it does not matter where in time the ground lies.

*A test:* let time run in a circle, which H forbids. Then every moment comes again, and the room so far is always the same. If there is order in it, that order is its own ground. So *ends* says that there is no true trace, without a word from H.

*Arrow* does not need H either (turn 17): where a room so far has really grown, there is no way back. This follows, and nobody has to put it in.

## 6. What does not follow

| Statement | What it takes |
|---|---|
| All we see has a past in common | 2c, and a measurement: far places in the sky share something |
| There was a small empty room before the hot phase | The same measurement. Two worlds without it obey all 15: one that is hot from the start, and one that goes in one jump into a large cold room (Gemini, turn 10) |
| The last room is large | (L). It has no ground |
| Our sky is uneven by 10⁻⁵ | Nothing we have |
