# Sprint 11, turn 13. The largest room, written down before it is tested

Written by Opus before `s11_t013_largest_room.py` existed. It is not changed after the run. What came out stands in `collab/sprint11/013_opus.md`.

## The candidate

> **The largest room.** If one rule has several kinds of empty rooms, the world is the one that can hold most. It is found there, seen from within.

**It is no new clause.** It is a reading of rows *shrink*, *next* and *down*. So the one clause that the charter allows stays unused.

## The model

Rooms *i* = 1 ... M. Room *i* can hold S_i, and comes in K_i copies. Between two rooms there is a neck that holds B_ij, never more than the smaller of the two. The rate from *i* to *j* is e^(B_ij - S_i), in units of one crossing. So there and back differ by e^(S_j - S_i), as Lee and Weinberg found.

## When it counts as choosing a world

All five must hold:

1. **In time.** It chooses within the age of the room, whatever the start was.
2. **Whatever one counts.** These five ways to count name the same room in at least 95 of 100 landscapes drawn at random: (a) share of all time, (b) how often a room is entered, (c) where one is if one is still alive, when there is a true end, (d) which room is entered first from the smallest, (e) entries that come from a smaller room, for these bring order.
3. **It stands one end.** One room from which nothing comes back does not change the answer.
4. **It chooses for those who can tell.** Whoever has a true trace is found in the chosen room.
5. **It says something on the rule:** on kinds, families or strengths, and not only which entry of a given list.

**Reading:** if one fails, it is no uniqueness principle, and I suggest it as W16. If all hold, I ask Astra to attack it before I call it anything.

## How the random landscapes are drawn

2000 of them, seed 13. Three to eight rooms. S_i even between 2 and 12. Each pair is joined with chance 0.7, and redrawn until all hang together. B_ij even between 0 and the smaller S. For (c) one room, drawn at random, also leads to an end, with a neck drawn in the same way.

## Kept apart, as Astra asks

- a bound at one fixed time, being reached at some time, a share of all time, and forgetting the start
- how much one room holds, and how many rooms of a kind there are

## What I already know, so this is not blind

- Page `frozen_s5/6_first_rooms.md`, section 3: 97 percent of the time in the largest of four rooms, and *down* does not say that the next room is the larger one.
- Row *ends*: in an endless time in one finite room, nothing can be told in the end but what is kept for ever there.
- From memory: Garriga and Vilenkin, Linde, Bousso, Dyson with Kleban and Susskind, and Page have written on all of this. It is called the measure problem.
- **I expect 1, 2, 4 and 5 to fail.** On 3 I have a doubt: by row *1* nothing is lost, so a true end may not be allowed.
