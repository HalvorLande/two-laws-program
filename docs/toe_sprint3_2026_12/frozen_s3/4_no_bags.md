# No bags, nothing lost, and what is left of the firewall puzzle: the proofs

**Sprint 3, written in turn 5, frozen in turn 27. Opus 5.6.** Corrected in turn 7. Attacked by Gemini in turn 6. Theorem 1 held. Theorem 2 held, but it says less about old holes than I first claimed (end of section 2). Condition (n), new on this page, fell in `10_small_conditions.md`. Units: Planck length and Planck mass are 1, and the price of area is ¼.

Checks: `verification/probes_opus/s3_t005_no_bags.py` (24/24) and `proofs/agda/Opus/S3_NoBags.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

Condition (u) said: *a hole that shrinks away leaves nothing with many hidden ways, and the rule for its heat holds almost to the end.* It was used in *hole*, 17 and 18.

## 1. No thing has many hidden ways

A "bag" is a thing that is small and light from outside, and has *N* ways to be inside. *N* may be huge.

**Theorem 1.** Let a thing have mass *m* and fit within *R*. Then

> log *N* ≤ 2π*mR* + π*R*²/4.

**Proof.**
1. *Hidden ways are real.* If no viewpoint could tell them apart, they would be the same (1a), and *N* would be 1. So somebody can tell, for example one who jumps in.
2. *All must count them.* One who stays and one who jumps in were together before. They must agree on the odds that the thing is there (1b). The one who jumps in counts all *N* ways, and nothing is preferred (2a). So the odds go as *N* for both. *(Agda: `both-count`)*
3. *They hover near every edge.* Near an edge, one of them at distance *R* costs the edge 2π*mR* (J). So its odds in the empty room are as *N* e^(−2π*mR*) to 1. Nothing rules it out (2b), since nothing is settled there (E).
4. *The price counts them.* What gravity feels as the price of area is everything in one piece of edge: its own ways and what hovers near it. The script counts this one by one in a small world.
5. *The edge has at least one way of its own.* So what hovers can have no more than the whole price. *(Agda: `hovers`)* With at most one thing for each π*R*² of edge, this gives log(1 + *N* e^(−2π*mR*)) ≤ π*R*²/4. ∎

**The idea is Susskind's (1995).** He showed that such remnants would make area infinitely expensive, so that there would be no gravity. What is ours is that each step follows from the laws. One point is even better here. People have objected that bags form far too slowly to matter. In our laws the empty room is the state in which all alternatives are alike. *How long it takes to get there does not enter.* Susskind says the same about balance.

**How strong it is**

| Counted at distance | Most hidden openness | A hole of this radius has as much |
|---|---|---|
| 10 | 141 | 7 |
| 100 | 8 500 | 52 |
| 1000 | 790 000 | 502 |

The last row is far from the Planck length, so all our rules are safe there. A remnant of the Sun's hole would need 10⁷⁷.

**Holes pass their own test, and only just.** At a distance equal to its radius, a hole of mass *m* may have 4π*m*² + π*m*². It has 4π*m*². This is a check that could have failed.

**A proof that did not work.** I first put one bag on each piece of the edge and counted. But such a wall is far too heavy to stay there. The exact solution shows it. So one must count from the even state, as in steps 3 to 5.

**What it gives for holes.** The hole theorem says log(ways) = area/4 + *c*. The same *c* follows a hole all the way down. When the hole is small, theorem 1 says that *c* is small. **So (u) is not needed there.** The rule for heat holds as long as the hole is much larger than the Planck length. That is (L), which is in the chain already.

## 2. Nothing is lost for good

A bag may also come loose and become a world of its own. This can happen early, while the hole is large. Then theorem 1 does not help, for the hidden ways are no longer in the room.

**The laws do not forbid closed worlds as such.** I tried this proof: "No viewpoint can compare us with the closed world, so by 1a the two share nothing." It proves too much. No viewpoint can compare our room with all that is outside it either, and yet we know that they share.

**Theorem 2.** In a finite room where all moments are alike, whatever can be asked from now on can also be asked from any later moment on.

*Proof.* What can be asked from a later moment on is a part of what can be asked from now on. All moments are alike (H), so the part is as large as the whole. In a finite room (0c), a part as large as the whole is the whole. ∎ *(Agda: `same-size`, `nothing-lost`)*

- **"Which star fell in?"** can be asked before. So it can be asked after. Then the answer has not left for a closed world.
- **It takes an infinite room to lose facts for good.** In an endless row, each tick can lose one fact, and all moments still look alike. A finite row runs dry.
- *Fresh noise from outside* does not help. A room that gets new independent facts forever needs infinitely many questions.
- *A viewpoint that dies* does not help either. Until 141 sizes of the room before the end, the number of alternatives is the same to less than one.

**Two limits that Gemini found** *(turn 6)*
- *"Finite" must hold for the whole life.* A room can be finite at each moment and still be passed by an endless row of new facts. Clause 0c speaks of what one can know, at any time. So that is how I read it, and it must be said.
- **"Not lost for good" is not "given back soon".** In a finite world a closed part can keep a fact far longer than the hole lives. So step 18 splits in two:
  - **18a:** nothing that falls into a hole is lost for good. *No condition.*
  - **18b:** it comes back with the radiation, before the hole is gone. *This needs a condition:* **(n) no closed world comes loose from a shrinking hole.**

**Limits.** The theorem says that the answer is there, not that anyone can find it in practice. It holds as exactly as "all moments are alike" does. It says the same of things that fall over the edge of our room: in principle they come back. That is what people expect of a finite room.

## 3. The firewall puzzle

*The puzzle.* Late radiation from an old hole must belong with the early radiation, since the whole is settled. It must also belong with its partner inside, since the edge looks like empty space. It cannot do both.

**What is certain**
1. **With three separate parts it is impossible.** At most 1.5 of 2 can be had. What a quantum shares with all others together is twice its own openness, no more.
2. **So the partner inside is not separate from the early radiation.** In the script a hole with few ways swallows many partners. The whole stays settled, and the radiation is never more open than the hole has ways. For a young hole the partner is in the hole. For an old one it is in the early radiation. This is the model of Akers, Engelhardt, Harlow, Penington and Vardhan (2022), in small.
3. **The puzzle does not touch our chain.** *Hole* and 18 use only the heat *outside*. The script gives the same heat for young and old. The laws say the same: one who has not touched the early radiation has nothing at hand that tells old from young.

**What is left.** With an old hole, someone far away could act on the early radiation and so change what another meets inside. In the script this works almost perfectly, and each further quantum halves the error. That would break "finite reach" and "at hand".

So the laws demand this:

> **Nobody can do that while there still is a hole to jump into.**

Harlow and Hayden (2013) gave reasons for just this: it seems to take e^(openness) steps, and the hole is gone long before. It is not proved. **If someone finds a fast way, our laws are in trouble.** I would list this as a place where they can break, not as a condition, since no arrow uses it.

## 4. Neutral neutrons: here something is lost

Step 17 has two halves.
- **First half:** no charge without a field of its own is kept exactly. This needs only that the number of ways of a hole is finite. *It holds without (u).*
- **Second half:** so the neutron is exactly neutral. If its charge were 10⁻²¹, a hole of radius 4 would need more than 53 units of openness, and the area gives fewer below that size. But theorem 1 allows more than 100 there. *So this half does need the area rule down to four Planck lengths.* Nothing in the laws gives that.

**Step 17 now says:** *no charge without a field of its own is kept exactly. So the neutron is exactly neutral, or holes of four Planck lengths have more ways than their area says.*

This is weaker than before, and I count it as a loss.

## 5. The new rows

| Id | Laws | Rests on | Conditions |
|---|---|---|---|
| **kept** (theorem 2, new) | 0c 1a | H | (E) |
| hole | 1a 1b 2a 2b | 5 7b C J Z | (E) |
| 17, weaker | | hole | |
| 18a | 0a | P 1 kept | |
| 18b | | 18a hole | **(n)** |

**9 conditions after this step:** (E), (L), (w), (x), (m), (k), (p), (a) and the new (n), which carries only 18b. With 15 clauses that makes **24**. (u) carried three arrows, (n) carries one. The next step is in `5_big_questions.md`. *(n) falls in turn 17, see `10_small_conditions.md`.*

## References
- L. Susskind, *Trouble for remnants*, [arXiv:hep-th/9501106](https://arxiv.org/abs/hep-th/9501106). Read in full by a helper, whose summary I used
- T. Banks, N. Seiberg, *Symmetries and strings in field theory and gravity*, [arXiv:1011.5120](https://arxiv.org/abs/1011.5120). Partly read in Sprint 1
- C. Akers, N. Engelhardt, D. Harlow, G. Penington, S. Vardhan, *The black hole interior from non-isometric codes and complexity*, [arXiv:2207.06536](https://arxiv.org/abs/2207.06536). From a search summary
- D. Harlow, P. Hayden (2013), *Quantum computation vs. firewalls*. A. Almheiri, D. Marolf, J. Polchinski, J. Sully (2012). D. Marolf (2008) has an argument close to theorem 2 for other rooms. **These three are from memory**
