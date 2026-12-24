# The working chain of Sprint 6

**Turn 15. Opus 5.6.** Only what differs from `frozen_s5/1_chain.md`. All other rows stand as they are. The tables are read by `verification/probes_opus/s6_t015_two_facts.py`, together with the old ones.

**The laws are the same, word for word. Score 15:** 13 clauses, (E) and (L).

**Proof.** s4 and s5 are the frozen folders. s6/b is `2026-12-24_s6_007_beginning.md`, s6/h is `2026-12-24_s6_007_old_holes.md`, s6/c is `2026-12-24_s6_009_first_room.md`, s6/z is `2026-12-24_s6_011_two_sizes.md` and s6/f is `2026-12-24_s6_015_two_facts.md`. S6-1, S6-3, S6-5 and S6-7 are my letters of those turns.

## 1. What the words mean: two points are shorter

**Point 4, "preferred" (2a).** Two of the four things that it carries read now:
- Alike choices have alike odds. *(Gone: "At a first moment this is said of the state itself, too.")*
- There is one rule for all moments, and no moment counts more than another.

**Point 9, "at some moment" (0e).** A life has moments, and it is measured by the clock of its own rule. The stretches of a life can be laid end to end, and there is one rule for all moments, so equal stretches do the same (2a). A stretch in which nothing changes, and nothing can begin, is no stretch (1a). *(Gone: "A life is counted in steps", "between two moments there are finitely many", and that we cannot say how steps fit with moves.)*

**Beside the score.** Whoever counts what is said about grounds (point 4) as a demand of its own adds one. *(Gone: one more for steps.)*

## 2. Old rows that say something else

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| 1 * | **Nothing is lost, and there are finitely many states** | 0a 0c 0h 2a 2b | C |   | Theorem | That there is one rule for all moments (2a), and that a room can be open between two sizes (2b) | s2/2 §6, s4/8 §3, s5/2 §4 |
| pasts * | The past of a viewpoint has **a start,** or it is an eternal room that never starts to grow. Every start can be told as one way to be, and one act of the rule | 0a 0c 0e 0g 1a 2a 2c | C 1 |   | Paper, Agda `S6_NoSteps: comes-to-rest, even-pace, from-one, same-after`, `S5_Order: been-here, no-late-start` | The room so far must be finite. That no moment is preferred for what comes from elsewhere, either. *Which* act is the first is as given as the rule, and so is how much order it brings | s6/b §1, §2 |
| order * | **The order of a room as a whole comes only from growth within,** here or elsewhere. A stranger brings none | 0a 2a 2b 2c | C 1 |   | Paper, Agda `S5_Order: order-balance, strangers-only, sealed` | The first act counts as growth from within. If it brings a mirror image as well, the room is open by what the two share. Does not count in how an answer came out. Says nothing about how much of it shows place by place. Grounds are asked for in the room so far. What counts as one: a rule is one for what it brings about. A stranger is something of which neither the rule nor anything at hand says anything | s5/4 §1, s6/b §5 |
| ends * | **Whoever has a true trace has a beginning.** In an endless time in one finite room, nothing can be told in the end but what is kept for ever there | 0c 0e 0h 1a 2a 2c | C 1 pasts order price |   | Paper | That all moments count alike, with equal weight for equal stretches. In physics this is the measure problem. And that a rule is no ground for what it only lets stand | s5/4 §3, s6/b §3 |
| arrow * | **Light and memory are one arrow.** Where a life has a start, it points away from there. Along it heat can fall only by what those who meet share already, as long as nobody counts in how an answer came out. The growth of lengths is no arrow | 0e 2c | C 1 |   | Paper, Agda `S5_Arrow: nested, no-return, common-past, never-below` | The words *so far*, and 2c, look back. They give light and memory their direction. Heat is counted place by place. How much the places share at the start is not said | s5/5 §1, §2, §3, s6/b §5 |
| shrink * | A closed room can go over into a smaller one only by paying with order |   | C 1 |   | Paper | The room must be closed. It speaks of any one later moment. Order is counted by the most likely way, and "empty" speaks of the odds over all moments | s5/6 §1, s6/b §5 |
| next * | **What is still to come does come.** From one way to be there is only up, and growth that is open comes in the end | 0e 2a 2b | C 1 shrink |   | Paper | That there is a larger room than ours is not said. And that the chance is the same in equal stretches and is not called back | s5/6 §2, s6/b §5 |
| 18b * | It comes back with the radiation, before the hole is gone | 0a 2c | 18a hole kept C | (E) | Paper, Agda `S2_OldHoles: old-hole`, `S3_LooseWorlds: one-state, nearly, takes-none` | What is behind the edge of an old hole is then not the partner of what comes out (*inside*). For the last few bits the area is only a few Planck lengths wide. And the hole must be gone before the room ends | s3/10 §1, s2/7 §5 |
| hot * | *If* a small, nearly empty room ends everywhere at once, and the new room is flat, its dark energy becomes matter, which is hot once it is stirred |   | 7b 6 | (L) | Paper | That there was such a room is assumed, and that the new one is flat. **And that it ended everywhere at once:** a step by chance makes bubbles. A room that grows little by little can do it (*spots*) | s5/6 §4 |
| down * | At any one later moment an empty room is found with more dark energy with a chance of at most e^(−*n*), where *n* is how much less that room can hold |   | shrink J 7b dark |   | Paper | All ways of the room must be alike. Does not say which room comes next. That there is more than one kind of empty room is allowed (2b), not shown | s5/6 §3, s6/b §5 |

## 3. New rows

| Id | Result | Laws | Rests on | Conditions | Status | Weakest point | Proof |
|---|---|---|---|---|---|---|---|
| answer | **What answers gets open.** If what is always settled answers to something open, then something is lost, or someone keeps a copy. With a copy, at most Σ√(*pq*) is left of the superposition |   | C 1 |   | Paper, Agda `S6_GoBetween: no-answer, answer-opens` | Must hold for every settled start of the go-between | S6-1 §3 |
| jitter | **The size of an edge is itself open, by about its root.** The radius of our room is unsharp by 0.28 Planck lengths |   | C J 7b flow dark |   | Paper | The factor one is a demand on the short waves. No free matter gives it by itself. That it holds place by place is shown for a flat edge | s4/7 §4, S6-3 §3, S6-7 §3 |
| both | **Space can be in two ways at once.** Area answers alternative by alternative |   | odds G S jitter |   | Paper | The edge of the room reads the tide. That it does not know the place of a mass from it rests on *jitter*, and is shown by powers only | S6-1 §3, S6-3 §3 |
| pair | **Two masses that meet only through gravity get entangled,** by Newton's law |   | answer 7b H 16 |   | Paper | Not measured yet. Ordinary quantum theory of weak gravity gives the same number | S6-1 §3, S6-3 §3 |
| relative | A superposition of different totals shows only against something at hand that is open in the same total. Against *n* levels at most cos(π/(*n* + 1)) shows |   | S C 1 |   | Paper | Well known in other words | S6-3 §3 |
| first | **Which event came first can be really open,** as far as space is. But the odds are always those of a game with dice, for any number of people |   | both H C |   | Paper, Agda `S6_WhoWasFirst: first-is-blind, not-both` | Each one acts once. By gravity it is far too slow to be tested. Known for circuits, *from memory* | S6-3 §3, S6-5 §3 |
| inside | **The inside of an old hole is not promised to look empty.** What comes out late is paired with what came out before. So what one meets behind the edge agrees with it no more than by chance | 1b 2b | C H 18b |   | Paper, Agda `S6_OldHole: cannot-pair-twice` | Someone must be able to work on the radiation in time, as far as a finite room allows. For a hole so large that nobody ever could, the laws leave both ways open. What is met there instead, no row says | s6/h |
| drift | **A room whose size changes by chance, in small pieces, grows:** in the mean by half its spread² | 2a | C 1 |   | Paper | All ways of a size must be alike, so a push must have been forgotten. Small means also: small against the stretch of sizes over which the chances change | s6/c §2 |
| spots | *If* the first room grew little by little, by *n* per crossing (natural units, 1.44 bits each), it ended everywhere together, up to √(2/*n*) crossings for each crossing, and these add up like independent throws. **The spots on our sky then count its growth: *n* = 10⁹** | 2c | drift J 7b | (L) | Paper, and the usual calculation | That there was such a room, and that its size could change in small pieces, is assumed. The jitter of the edge counts only when the clock is read. So the room must grow fast at its end, if its size is what ends it. Ordinary inflation with one field says the same | s6/c §1, §3 |
| ratio | *If* its size was its only clock, its gravity waves get weaker towards shorter lengths by 1/8 of (their strength / the strength of the spots) |   | spots J flow | (L) | Paper, and the usual calculation | Known for inflation with one field. No such waves have been seen | s6/c §3 |
| size | **Whoever has only one side of an edge cannot tell "its size is open" from "it has one size, and nobody knows which".** So nobody finds the own room open between two sizes | 0b 1a | C G flow |   | Paper | An edge is where nothing comes back, and what one never crosses. For a hole it holds only until the radiation has brought it back. Two empty rooms with different dark energy have the same energy inside. For them it takes the trace behind the edge | s6/z §1 |
| late | **In the end a closed room is found in its commonest way to be,** but for a share e^(−difference). So an ether lasts only where the room can hold more with it | 2a | C 1 |   | Paper | Nothing at hand may tell the ways apart. It is close to *shrink* and *down* | s6/f §2 |
| engine | *If* there are holes, **all kinds of things that fall in have the same top speed.** With two speeds a hole would move heat from cold to hot without end, and then something would be lost |   | C 1 |   | Paper, Agda `S6_Engine: no-room, engine-stops` | Takes the warmth of the edge for each kind from the usual calculation. The way out is a hole that hides nothing. The same only up to √(life of the hole / age of the room) | s6/f §4 |

**68 rows, no circle, longest path 18. 25 need no condition.**

**Falls.** (E) 43, (L) 42, 0a 63, 0b 67, 0c 65, 0e 50, 0f 45, 0g 67, 0h 67, 0i 66, 1a 67, 1b 44, 2a 67, 2b 65, 2c 46

*The number behind a clause says how many rows fall without it.* The new rows without a condition are *answer*, *relative*, *drift*, *late* and *engine*.
