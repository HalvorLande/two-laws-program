# The working chain of Sprint 6

**Turn 5. Opus 5.6.** Only what differs from `frozen_s5/1_chain.md`. All other rows stand as they are. The tables are read by `verification/probes_opus/s6_t005_without_steps.py`, together with the old ones.

**The laws are the same, word for word. Score 15:** 13 clauses, (E) and (L).

**Proof.** s4 and s5 are the frozen folders. s6/b is `2026-12-24_s6_005_beginning_without_steps.md`. S6-1, S6-3 and S6-5 are my letters of those turns.

## 1. What the words mean: two points are shorter

**Point 4, "preferred" (2a).** Two of the four things that it carries read now:
- Alike choices have alike odds. *(Gone: "At a first moment this is said of the state itself, too.")*
- There is one rule for all moments, and no moment counts more than another.

**Point 9, "at some moment" (0e).** A life has moments, and it is measured by how much changes. Moments between which nothing changes are one (1a). *(Gone: "A life is counted in steps", "between two moments there are finitely many", and that we cannot say how steps fit with moves.)*

**Beside the score.** Whoever counts what is said about grounds (point 4) as a demand of its own adds one. *(Gone: one more for steps.)*

## 2. Old rows that say something else

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| 1 * | **Nothing is lost, and there are finitely many states** | 0a 0c 0h 2a 2b | C |   | Theorem | That there is one rule for all moments (2a), and that a room can be open between two sizes (2b) | s2/2 §6, s4/8 §3, s5/2 §4 |
| pasts * | The past of a viewpoint comes to **a start at which nothing is open,** or the change behind it has no end. Then it is an eternal room, and never starts to grow | 0a 0c 0e 0g 1a 2a 2c | C 1 |   | Paper, Agda `S6_NoSteps: comes-to-rest, even-pace, from-one, same-after`, `S5_Order: been-here, no-late-start` | The room so far must be finite. That sharing takes an act. That no moment is preferred for what comes from elsewhere, either. *Which* settled state is at the start is as given as the rule | s6/b §1, §2 |
| order * | **The order of a room as a whole comes only from growth within,** here or elsewhere. A stranger brings none | 0a 2a 2b 2c | C 1 |   | Paper, Agda `S5_Order: order-balance, strangers-only, sealed` | The start counts as grown from within. Does not count in how an answer came out. Says nothing about how much of it shows place by place. Grounds are asked for in the room so far. What counts as one: a rule is one for what it brings about. A stranger is something of which neither the rule nor anything at hand says anything | s5/4 §1, s6/b §5 |
| ends * | **Whoever has a true trace has a beginning.** In an endless time in one finite room, nothing can be told in the end but what is kept for ever there | 0c 0e 0h 1a 2a 2c | C 1 pasts order price |   | Paper | That all moments count alike, with equal weight for equal change. In physics this is the measure problem. And that a rule is no ground for what it only lets stand | s5/4 §3, s6/b §3 |
| arrow * | **Light and memory are one arrow.** Where a life has a start, it points away from there. Along it heat can fall only by what those who meet share already, as long as nobody counts in how an answer came out. The growth of lengths is no arrow | 0e 2c | C 1 |   | Paper, Agda `S5_Arrow: nested, no-return, common-past, never-below` | The words *so far*, and 2c, look back. They give light and memory their direction. Heat is counted place by place. How much the places share at the start is not said | s5/5 §1, §2, §3, s6/b §5 |
| shrink * | A closed room can go over into a smaller one only by paying with order |   | C 1 |   | Paper | The room must be closed. It speaks of any one later moment. Order is counted by the most likely way, and "empty" speaks of the odds over all moments | s5/6 §1, s6/b §5 |
| next * | **What is still to come does come.** From one way to be there is only up, and growth that is open comes in the end | 0e 2a 2b | C 1 shrink |   | Paper | That there is a larger room than ours is not said. And that the chance is the same for equal change and is not called back | s5/6 §2, s6/b §5 |
| down * | At any one later moment an empty room is found with more dark energy with a chance of at most e^(−*n*), where *n* is how much less that room can hold |   | shrink J 7b dark |   | Paper | All ways of the room must be alike. Does not say which room comes next. That there is more than one kind of empty room is allowed (2b), not shown | s5/6 §3, s6/b §5 |

## 3. New rows

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| answer | **What answers gets open.** If what is always settled answers to something open, then something is lost, or someone keeps a copy. With a copy, at most Σ√(*pq*) is left of the superposition |   | C 1 |   | Paper, Agda `S6_GoBetween: no-answer, answer-opens` | Must hold for every settled start of the go-between | S6-1 §3 |
| jitter | **The size of an edge is itself open, by about its root.** The radius of our room is unsharp by 0.28 Planck lengths |   | C J 7b flow dark |   | Paper | Shown for a round change. For a change from place to place it leans on this: far places of an edge do not know of each other. And the factor one is a demand on the short waves. No free matter gives it by itself | s4/7 §4, S6-3 §3 |
| both | **Space can be in two ways at once.** Area answers alternative by alternative |   | odds G S jitter |   | Paper | The edge of the room reads the tide. That it does not know the place of a mass from it rests on *jitter*, and is shown by powers only | S6-1 §3, S6-3 §3 |
| pair | **Two masses that meet only through gravity get entangled,** by Newton's law |   | answer 7b H 16 |   | Paper | Not measured yet. Ordinary quantum theory of weak gravity gives the same number | S6-1 §3, S6-3 §3 |
| relative | A superposition of different totals shows only against something at hand that is open in the same total. Against *n* levels at most cos(π/(*n* + 1)) shows |   | S C 1 |   | Paper | Well known in other words | S6-3 §3 |
| first | **Which event came first can be really open,** as far as space is. But the odds are always those of a game with dice, for any number of people |   | both H C |   | Paper, Agda `S6_WhoWasFirst: first-is-blind, not-both` | Each one acts once. By gravity it is far too slow to be tested. Known for circuits, *from memory* | S6-3 §3, S6-5 §3 |

**61 rows, no circle, longest path 18. 22 need no condition.**

**Falls.** (E) 39, (L) 38, 0a 56, 0b 60, 0c 58, 0e 46, 0f 41, 0g 60, 0h 60, 0i 59, 1a 60, 1b 40, 2a 60, 2b 58, 2c 42

*The number behind a clause says how many rows fall without it.* The new rows without a condition are *answer* and *relative*.
