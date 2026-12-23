# Something always stays out of reach, and three clauses that carry nothing: the proofs

**Sprint 3, written in turn 21, frozen in turn 27. Opus 5.6.** With notes from turns 22 and 23. Attacked by Gemini in turn 22 and held, except that 0b stays (section 4). Attacked by myself in turn 23: see `13_hard_questions.md`.

Checks: `verification/probes_opus/s3_t021_whole_chain.py` (23/23) and `proofs/agda/Opus/S3_FewerClauses.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

The task was to check all arrows and all 15 clauses from the top. In Sprint 2 each clause was tested against the others *in its own group* (one thing; places, moments and speeds; the whole). Nobody had tested across the groups, or together with (E). **Across the groups, four clauses seemed not to be needed.** *After turn 22 it is three: 0d, 2d and 0h.*

**The rule I kept to:** no clause and no condition may be read more widely than in Sprint 2.

## 1. Something always stays out of reach

> **Theorem (edge).** No viewpoint can be reached by everything. What stays out of reach has at least as many ways to be as all that can be reached.

It rests on 0a, 0g and 1b, on quantum theory (C), and on (E).

**Proof.** Suppose that everything could reach a viewpoint.
1. *To be reached is to be told.* If what happens at a place can make a difference to me, then somebody there can answer yes or no by making that difference or not, as many times as needed. So I can be told whatever anyone finds, at any place. The accounts fit together (1b).
2. *Then I can know the state of the whole.* In quantum theory the answers of all places, asked one by one and then compared, fix the state of everything.
3. *The whole is settled* (0a). For a settled whole with *D* alternatives, add up (average)² over all such comparisons. The sum is exactly *D* − 1.
4. *In the empty room nothing is settled* (E). All alternatives are alike, and the sum is 0.
5. So *D* = 1, and nothing is open. That is against 0g. ∎ *(Agda: `out-of-reach`)*

*Added in turn 23:* "open" and "settled" are counted in bits. Each single comparison may differ by only 1/√*D*, and that nobody would notice.

**How much stays out of reach.** Let a room have *D* alternatives, and all the rest *D*′. In a settled whole the sum for the room is at least *D*/*D*′ − 1. It is zero only if *D*′ is at least *D*. *In the script:* twelve random wholes of six places all stay above this bound, and a whole made of pairs meets it: 0, 0, 0, 3, 15, 63 for rooms of one to six places.

**Could the viewpoint itself be what is out of reach?** It cannot step outside and ask about itself. But (E) says that the viewpoint *is* settled. And with three alike viewpoints, each would need at least as many ways to be as the two others together. Then they have only one.

**In plain words:** *the whole is settled, and yet the empty room is open. Both can be true only because nobody ever sees the whole.*

## 2. The light cone without "finite reach" and "stays settled"

Theorem H (Sprint 2) used two clauses for this:
- *finite reach (0d)* against Newton's world,
- *stays settled (2d)* against Euclid's world, a second time, and influence from outside the cone.

**Now the edge does both jobs.** Let P be the set of all displacements from which something can reach a viewpoint.
- P is closed under sums: if *a* can reach *b* and *b* can reach *c*, then *a* can reach *c*.
- P looks the same to all viewpoints (2a, (E)).
- The own past of every viewpoint lies in P.

**Lemma 1.** *Nothing reaches at the same moment.* Suppose (0, *x*) lies in P. Turn it: all (0, *y*) of the same length are in P. Two of these add up to any shorter or longer one. Add the own past: **everything earlier is in P.** Step by step, everything has reached the viewpoint, against the edge. ∎ *(Agda: `none-at-once`)*

**Lemma 2.** *There is no way back.* Suppose something later, *f*, lies in P. Take two viewpoints that move differently (0f). Their own pasts *p* and *q* can be chosen just as far back as *f* lies ahead. Then *p* + *f* and *q* + *f* are both at the same moment, and at least one of them is not zero. That is against lemma 1. ∎ *(Agda: `no-way-back`)*

**Now go through the worlds:**

| World | What goes wrong |
|---|---|
| Newton: every speed can be added | The own pasts of all viewpoints already fill everything earlier *(Agda: `not-all-speeds`)* |
| Euclid: time turns into space | A quarter turn of the own past lies at the same moment: lemma 1 |
| A second time | Turn one time into the other, and the past becomes the future: lemma 2 |
| Light cone, and something from outside it | For some viewpoint it is at the same moment: lemma 1 |
| Nobody can move | Not excluded. Here 0f is needed |
| **Light cone** | **Nothing** |

*The script* builds P for each world and asks which displacements can be put together from it. The light cone leaves something earlier out of reach, and Newton and Euclid do not. **Add one single displacement beyond the cone, and everything is reached.** There is nothing between "a cone" and "all".

**So the direction of time is not put in either.** That one cannot come back to one's own past follows, because then those who move could be told everything at once.

**This also mends a hole in Sprint 2.** The clause 0d said that "only a finite part" can have reached a viewpoint. If the whole is finite, then all of it is a finite part. So 0d did not exclude Newton's world in a finite whole. The edge does.

**What is left of 2d?** No row used it but H. The place where it might be hidden is step P, where one question is asked twice, and the second answer agrees with the first. But that is a property of the gentlest way to ask. Quantum theory has such a way (C), and nothing rules it out (2b). The sentence has two more meanings, and both are covered:
- *Two records of the same fact never contradict each other.* That is step 3.
- *A record is never lost.* That is not true, and never was (Agda `Meeting: second-chance`). If all records of a fact are lost, nobody can tell.

**And of 0d?** After H it is a theorem: in a time *t*, only what lies within *ct* can have reached a viewpoint. That is what *reach* (turn 7) needs.

**The old worlds that broke only 0d and only 2d** break the edge too:
- *Newton's world:* see above.
- *Time that runs in a circle.* The old test used the world that is bent like a saddle, where all speeds are alike. I had only tested its speeds nearby. There light from endlessly far arrives after a quarter of the round, *π*/2. So everything is reached.

## 3. Dark energy is positive

There are three kinds of empty world in which all places, moments, directions and speeds are alike. The script follows light in each:

| Empty world | What has reached a viewpoint that goes on for ever |
|---|---|
| Flat, no dark energy | Everything |
| Negative dark energy | Everything, after a time *π*/2 |
| **Positive dark energy** | Only what lies within one radius |

By the edge, only the third is possible. By 7b that is Einstein's equation with positive dark energy. ∎

In Sprint 1 this was an estimate, checked for one mass. Now it is a proof at the level of the others. *How large* dark energy is does not follow.

**Hostile question:** "But in flat space the edge theorem would then be false?" Yes, for someone who lives for ever. So flat empty space breaks (E): one who waits long enough can find out that the whole is in one definite state.

## 4. "Nothing outside" rules out no world, but the sentence is still needed

Suppose there were something outside the whole. There are two cases.
- *Someone can tell.* Then it is part of what appears, and belongs to the whole.
- *Nobody can tell.* Then with it and without it are the same (1a). In Agda: it has only one state *(`outside-is-one`)*.

**So 0b excludes descriptions that leave something out, but no world.** And what it was used for follows directly:

| Arrow | What it used | Now |
|---|---|---|
| U | Turn both of a pair, and nothing about them has changed | "Without a third" (0i), and nobody can tell (1a) *(Agda: `moved-is-same`)* |
| S | Move everything, and nothing has changed | The whole contains all viewpoints (0a), and none can tell (1a) |
| G | There is nowhere else to ask | The room, its edge and the rest are the whole (0a) |
| 19 | Nobody sees the whole from outside | The whole contains all viewpoints (0a) |
| 20 | No wave without end | The whole is finite (0c) and has no edge (0a) |

**The old world that broke only 0b** was a ring of pairs that point somewhere. Seen from within, two pairs far apart still point *alike*. The script averages over all turns of everything and finds that they share 0.704 bits. So that world also breaks 2c or (E). Pairs that prefer nothing share 0.

*This is the weakest of the four.* The text of Law 0 says "it appears only from within". I take that to be the meaning of "whole", together with "a viewpoint is somewhere" (0e). Someone may say that this is 0b under another name. **Then the count is 14 and not 13.** *Gemini's verdict in turn 22: it is 14. The two lemmas `outside-is-one` and `moved-is-same` take for granted that every viewpoint is within. So the sentence does work, and must have a number. I agree.*

## 5. "Some of it gets settled" is not used

I read the four Agda modules behind steps 2, 3 and 19 again. Every statement begins with "for every". *For every* history of a sealed box, *for every* two records, *for every* place in a history. Such statements also hold in a world where nothing ever happens *(Agda: `nothing-happened`)*. So 0h is not a premise of any of them. That was my mistake in turn 23 of Sprint 2.

**It does not follow from the others.** An empty room that stays empty for ever obeys them all. But the laws cannot *forbid* that something gets settled. A ban would need a ground (2b), and a ground is something settled (2c) *(Agda: `no-ban`)*.

*For Halvor:* the question whether Law 0 may say "and some of it gets settled" no longer matters for the results. It can be said, since it is true. It does not count.

## 6. The others stay

| Clause | A world that breaks it and keeps the rest of its group | Tried in this turn |
|---|---|---|
| 0a settled whole | Warmth everywhere | |
| 0c finite questions | Endlessly many levels | (E) and 2a give finitely many alternatives in an empty room: endlessly many equal odds cannot add up to one. But C needs 0c before there is a room, and balls with endless dimension have only two clear alternatives. **Open** |
| 0e faces some way | Points without spin in five dimensions | |
| 0f can move | **All viewpoints at rest,** with a top speed. (Carroll's world is no good example any more: if one neighbour can reach, everything can) | "Nothing is ruled out" (2b), said of viewpoints, would give it. But then 2b is read more widely, and 0i would go the same way. **I do not do it** |
| 0g really open | Only one alternative | |
| 0i two are enough | Quantum theory with real numbers | See 0f |
| 1a the same | **A fair die with hidden faces** *(new)* | |
| 1b fits together | A viewpoint that always reports the opposite | |
| 2a nothing preferred | A loaded die, an ether | |
| 2b nothing ruled out | Ten dimensions with banned questions | |
| 2c at hand | Pairs with places far away | |

**1a has a countermodel after all.** In Sprint 2 I wrote that no world could break it in a way that anyone would notice. *That was wrong.* Take a fair die with ten faces. Five of them all show a six, and nobody can tell them apart. All ten faces are alike, so 2a holds. Yet the six comes up five times as often as the others. **Without 1a, 2a says nothing at all:** every loaded die is a fair die with hidden faces.

## 7. The table

- 39 rows: 38 old ones, and *edge*.
- The script builds what each row should be: the frozen table of Sprint 2, then every "new rows" table of turns 1 to 17 in order, then the conditions that have fallen, then the changes of this turn. It compares this with the chain page, cell by cell.
- **One old row was wrong.** In the table that I used from turn 11, G lacked 0a, 0b, 1a and 2c, and still had (E). No count depended on it.
- No circles. No clause and no condition is idle. 47 lemmas are named, and all are there.
- Ten tables with a planted error are all rejected.

| Clauses | Conditions | Sum |
|---|---|---|
| **12: 0a 0b 0c 0e 0f 0g 0i 1a 1b 2a 2b 2c** | **2: (E) (L)** | **14** *(verdict of turn 22)* |
| 11, if "only from within" is part of 0a | 2 | 13 |

## 8. Where it can break

1. **"To be reached is to be told"** (section 1, line 1). A viewpoint has finite room. It can be told *anything*, but not everything at the same time. The proof needs only the first: (E) says that no question at all has a preferred answer. *Gemini found one single comparison that is at least 1/√(*D* + 1) (turn 22). That is very small. See turn 23, section 1.*
2. **(E) carries more now.** The light cone rests on it in a new way. The words of (E) are unchanged, and G, *hole* and *one-empty* already used them in the same strict sense. But whoever doubts (E) now loses the light cone twice.
3. **"Step by step"** (section 2). P is about places very close by. That everything is then reached far away too uses that space is in one piece. *Closed in turn 22: two pieces would share something without touching, against 2c. So H uses 2c.*
4. **In a finite room, changes of speed work only nearly.** ~~The edge argument is not delicate: *D* − 1 against 0.~~ *That was wrong, see turn 23, section 1. The smallest error that matters is now calculated there, in section 2.*
5. **Dark energy** (section 3) speaks of a viewpoint that goes on for ever. *So it needs 0c for a whole life (turn 23, section 4).*
6. **"Nothing outside"** (section 4), as said there.
7. **It clashes with the older, formal Law 0.** `LawZero.agda` (Paper 1, "living measures among them") has a clause `among`: any viewer must, arbitrarily late, repeat what any other wrote. So no two viewers are ever parted for good (Sprint 1, turn 17). If that holds for *all* viewpoints there are, then everything reaches everyone, and the edge theorem says that the empty room cannot be open. **Both cannot be true.** The wording of Law 0 that the chain has used since Sprint 2 does not contain `among`. If the papers and the chain are to be joined, `among` must speak only of viewpoints that can still reach each other. *That is for Halvor to decide.*

## References
- **A forerunner of section 2:** *The relativity of indeterminacy*, [arXiv:2101.04134](https://arxiv.org/abs/2101.04134), and *Towards an information description of space-time*, [arXiv:2208.13738](https://arxiv.org/abs/2208.13738). They go from "a finite volume holds finitely much information" and the principle of relativity to a greatest speed, the same for all. Our reason is another one, a settled whole and an open room, but the result is close. From a search summary
- That empty space with dark energy is the state where all alternatives are alike: Chandrasekaran, Longo, Penington, Witten, [arXiv:2206.10780](https://arxiv.org/abs/2206.10780). From a search summary
- That finite room and positive dark energy belong together is an old idea (Banks, Fischler, Bousso, around 2000). *From memory.* Two short searches did not show the argument in section 1. That does not mean that it is new
- J.-M. Lévy-Leblond (1976), on the list of possible worlds. As in Sprint 2
