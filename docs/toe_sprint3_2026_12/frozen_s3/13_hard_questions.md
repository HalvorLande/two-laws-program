# Hard questions to the whole chain: what held, what did not

**Sprint 3, written in turn 23, frozen in turn 27, with small corrections in turn 29. Opus 5.6.** Attacked by Gemini in turns 24, 26 and 28. Everything held but section 5. It was corrected twice, and **condition (B) came in there.** In turn 28 (B) held.

Checks: `verification/probes_opus/s3_t023_hard_questions.py` (40/40) and `proofs/agda/Opus/S3_HardQuestions.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

I read my own chain as someone who wants it to fail. **In turn 23 the score stayed at 14. In turn 27 it became 15,** because of section 5. Five things did not hold as they were written.

| Target | Verdict |
|---|---|
| *Edge* | **Holds, if one counts bits.** My words "the argument is not delicate" were wrong (section 1) |
| The light cone, when moving viewpoints are only nearly alike | **Holds,** and now with a number (section 2) |
| Space in two pieces | A clause was missing in H: 2c (section 3) |
| Dark energy | A clause was missing: 0c (section 4) |
| Steps 5 to 11 | **The table had a circle, and behind it stood an assumption that nobody had named.** It is now condition (B) (section 5) |
| Step 20 | One of its two ways out **falls.** The other one stands (section 6) |
| 18b | Holds. One caveat added (section 7) |
| 0b in U, S, G, 19, 20 | Back, as Gemini said in turn 22 |

## 1. The edge: a settled whole can look open to everyone who is small

*Edge* says: the whole is settled, the empty room is open, so the room is not the whole. In turn 21 I wrote that this is "*D* − 1 against 0" and therefore not delicate.

**The attack.** The sum *D* − 1 is spread over *D*² comparisons. So a typical answer is about 1/√*D*. Gemini's witness from turn 22 has the same size: one comparison is at least 1/√(*D* + 1). For a room like ours nobody could ever see that.

So here is a world that seems to break the theorem. Take Newton's world, finite, with everything within reach, and let the whole be settled in a way without any pattern.

| Who asks | What they find |
|---|---|
| Asks every place, compares the answers | The best comparison fades like 1/√*D*: 0.65, 0.45, 0.26, 0.15 for 4, 6, 8, 10 places |
| Gathers less than half of all places | Next to nothing. With 3 of 14 places one can tell 3 per cent of the time, with 7 of 14 it is 41 |
| Gathers more than half | It is plain: 75 per cent with 8, 98 with 10 |
| Lets pairs act on each other, step by step, and then asks each place "up or down?" | **Sure, in one go.** But it takes about 4*D* steps |

*(That small parts of a large settled whole look open is well known: Popescu, Short and Winter 2006.)*

**What follows.** If "nothing is settled" (E) only meant "nobody small would notice", then this world would pass, and there would be no light cone.

**Why the theorem still stands.** Settled, open and shared are counted in bits. They do not say how hard something is to find out. Then the theorem is short and robust:

> (bits outside the room) + (settled bits in the room) ≥ (bits of the room). *(Agda: `bits-outside`)*

So nothing is outside only if *every* bit of the room is settled *(Agda: `all-settled`)*. 280 random wholes obey the bound, and some meet it.

**Is this a new demand, smuggled in now? No. The area law has needed it since Sprint 2.** In the same patternless world, two parts that do not touch share 4 bits, although no simple comparison shows it. And what a part shares grows with its volume. Step D excludes this world by "what does not touch shares nothing", *counted in bits*. Whoever reads the laws as "nobody would notice" loses the area law, and with it gravity.

**It fits with 1a.** "What no viewpoint can tell apart is the same" speaks of what a viewpoint *can* do, however large, skilled and patient. Nothing rules such a viewpoint out (2b). The last row of the table shows how it would do it.

**I have written this into section 1 of the chain page.** It is a reading that 29 of 39 arrows rest on.

**Is it one more input?** *Gemini's verdict in turn 24: no, but it must be said beside the score.* In quantum theory these are the plain meanings of the three words. The other reading would need a new number: how large, or how patient, a viewpoint may be. Whoever still wants to count it gets one more, and two more if (p) is counted as well.

**Also for a whole that is only nearly settled** the count holds: (openness outside) ≥ (openness of the room) − (openness of the whole). Gemini checked 50 random cases.

## 2. How small can the error be, and how large the top speed?

In a finite room moving viewpoints are only nearly alike. So a hostile reader asks: could Newton's world be right, with speeds that simply add, up to some large limit?

**Set-up.** Let the fastest influence have speed *V*, the same both ways. Let speeds combine with a constant *K*, as in theorem H: *K* = 0 is Newton, *K* > 0 a light cone, *K* < 0 a world where time turns into space. Someone who moves with speed *u* compares the fastest things forward and backward. They differ by the share

> (*u*/*V*) · |1 − *V*²*K*| / (1 − *u*²*K*).

This is zero only if *K* = 1/*V*². For *K* = 0 it is *u*/*V*, and for *K* < 0 more.

**Now the edge.** In the life *T* of a viewpoint, the fastest influence does not get across the whole room, size *R*. So *V* is at most *R*/*T*.

> **Theorem H, with errors.** If moving viewpoints are alike up to a share smaller than *uT*/*R*, there is a light cone. Its constant is right up to error × *V*/*u*. *(Agda: `limit-needs-error`, `small-error-excludes`)*

In words: **the error must be smaller than (own travel) / (size of the room).** The script goes through all *V* and *K*. With *uT*/*R* = 0.01, an error of 0.0101 lets Newton in, and 0.0099 does not.

**In our room** *R*/*T* is about the speed of light. So a motion decides if it is faster than error × *c*:

| Error, for a laboratory of 1 metre | Slowest motion that decides |
|---|---|
| Blur of the light cone, 10⁻³⁴ | 4 × 10⁻²⁶ m/s |
| Worst error of steps 5 to 11, 5 × 10⁻²⁶ | 10⁻¹⁷ m/s |
| The same, but only with clocks, where the effect is (*u*/*c*)² | 0.07 mm/s |

**What this does not do.**
- The errors in the table come from the chain itself. So this shows that the chain agrees with itself. It is (L) that says that they are small.
- **Several influences** (Gemini, turn 24). If one has speed *c*, a faster one can be faster by at most the share error × *c*/2*u*. One that is clearly slower is found at once.
- **Other directions** (Gemini, turn 24). Forward and backward is the sharpest test. Across the motion the effect is only of second order. And two motions in different directions, in one order and in the other, differ by a turn if there is a light cone, and not at all in Newton's world.
- An influence that is faster but *so weak* that nobody notices it in a lifetime is not excluded by measuring. It is excluded only by the exact reading in section 1.

## 3. Space in two pieces

H goes step by step: if something at the same moment can reach, then its neighbours can, and so on. That works only if space is in one piece. Newton's world could have two pieces, each open because the other one is out of reach.

*Gemini closed this in turn 22:* the two pieces would have to share 2 log *D* bits without touching, against 2c. I agree. It is the same lemma as for loose worlds *(Agda: `one-piece`)*. **So H uses 2c, and now says so.** The count for 2c goes from 24 to 28.

## 4. Dark energy

The proof of turn 21 speaks of a viewpoint that goes on for ever. A hostile reader asks where the laws say that there is one, and what happens if the whole is endless.
1. *There is no last moment.* All moments are alike in the empty room (2a). So if one of them is not the last, none is *(Agda: `no-last-moment`)*.
2. *The room of a whole life is finite.* That is 0c, "finitely many questions settle what one can know", for the whole life. Step *kept* reads it in the same way. **This was missing in the row.**
3. In a flat world, and in one with negative dark energy, everything reaches this viewpoint. If there are endlessly many alternatives, that is against 0c *(Agda: `outgrows`)*. If there are finitely many, the room is the whole, against *edge*.

So only positive dark energy is left. ∎ **For a viewpoint that ends, the proof gives nothing.**

## 5. A circle in the table, and behind it an assumption without a name

**What was wrong.** In Sprint 1 the premise V1 had several parts. One of them was: *bent space is a smooth curved space, light follows it, and in the small every place looks like empty space.* The proofs of steps 5, 6, 8 and 10 use it. In Sprint 2 this part was credited to arrow Z, but the rows of those steps did not say so. In turn 3 I gave step 7b a new proof without Z. After that, the table of premises said: V1 comes from 7b. **But 7b rests on 7, 8 and 11, and these rest on 5.** A script now looks for such circles. It found this one, and a small one: V2 was said to come from M, which also rests on step 5.

**The first repair, in turn 23,** was to put Z into the four rows. Z rests on none of these steps, so the circle was gone. **But Z is too weak for the job.** *(Turn 27. Gemini found in turn 26 that something was missing. How much is my own calculation.)*

**How weak?** Change the empty room by a small amount *e*, with waves of size *R*.
1. The squares of the shifts of the odds, added up over all small places, are at most λ*e*². Here λ is the largest eigenvalue of the table of what the places share. It is 1 only if they share nothing. In a ring of 4, 6, 8 and 10 linked places it is 2.9, 4.0, 4.9 and 5.9.
2. So a place of size *r* is shifted by at most about *e r*/*R*, since what places share falls with distance. *(The script: 1.48 × e r/R for waves without mass in three dimensions.)* This is what Z says for small changes.
3. **Gravity is much weaker than that.** The same change bends the light cone by about *e* (ℓ/*R*)², with ℓ the Planck length. The smallest place there is has the size ℓ, and there Z still allows *e* ℓ/*R*. **For one metre that is 10³⁴ times too much.**

So something could bend the light cone in another way than a curved space does, as strongly as gravity itself, and Z would not notice. There are two ways:
- **Another shape.** How much faster light is in each direction is a pattern on a sphere. A curved space can give only the 9 simplest patterns. Finer ones are possible. *(Gemini, turn 26: a cone of fourth degree has 35 numbers. A change of description removes 10 of them, and 25 are left.)*
- **Two cones.** Two influences could be bent differently, as in a crystal *(Gemini, turn 26: 10 numbers are left)*.

**So this is an assumption, and now it has a name:**

> **(B)** Where matter bends the light cone a little, it stays one light cone for everything.

It says no more than V1 did in Sprint 1. But since Sprint 2 it was missing from the count. **By our own rule it must be counted. So the score is 15, not 14.** For the same reason the 27 of Sprint 2 should have been 28.

**Can (B) be derived? Not yet.**
- *A known theorem points that way.* An influence that reaches far and has a direction needs a source that is kept in all collisions. With relativity, only energy and momentum are of that kind (Weinberg 1965). And two kinds of gravity cannot act on each other (Boulanger and others 2001). If they do not, nobody can tell that the second one is there, and by 1a it is not. **But these theorems need relativity for all matter. That is step 11, and it rests on steps 5 to 10. It would be the same circle again.**
- *Gemini tried every row above step 5 in turn 28,* and found no way either.
- *An influence of short range* would bring a built-in length, and (L) excludes that.
- *(L) does not give (B) (turn 29, in the script).* Take the most general wave equation for light that is linear and has no more than two derivatives. It contains no length. Light sees 19 numbers of it. Nine of them make a curved space. **The other 10 split light into two rays with their own speeds, the same for all colours.** These are the 10 that Gemini counted. So nothing in the wave equation itself forbids two cones. Whether matter could make them, under all twelve clauses, we do not know.
- *Another shape without a split* needs more derivatives, if light obeys an equation of this kind. Then the effect grows with 1/(wave length)², and its strength is a length squared. So the 25 patterns of fourth degree look less dangerous than the two rays. *(An argument, not in the script.)*
- *Measurements agree with (B) very well.* In 2017 ripples of gravity and light from the same event arrived within two seconds of each other, after more than a hundred million years.

**What follows from (B).**

> **Small changes of the empty room give one smooth curved space.**

*Proof.*
1. By (B) the light cone at a place is given by nine numbers. The price of area gives the tenth (*J2*).
2. Each of these numbers answers to a small change in proportion. The arrival time of a flash, for example, is an average. Now, moving everything leaves the empty state alone (*C*, *moves*). So to move the question is to move the change back. **The answers then hold just those waves that the change holds, and no shorter ones.** *The script tests this also for numbers that are not averages. At second order it fails.*
3. What is even near a place is 10 numbers, and what grows evenly is 40. Exactly as many are only a change of description. At the next order there are 100, and 80 are a change of description. The 20 that are left are the curvature.
4. So near each place space differs from flat space only by terms of the size (size of the place / shortest wave in the change)². ∎

*Gemini tested point 2 in turn 26 for the openness of a region, to 15 digits. It asked in what sense the nine numbers are answers to questions. They need not be. To answer in proportion, and to move along, is enough.*

**What this does not say.** Nothing about large changes: there 7b has to carry it, with its own weak points. Nothing about a place that holds a whole quantum of light: it is not small in this sense. And not that all *bodies* fall alike: a field may still change masses from place to place.

**V2** is not a premise that needs a source. Step 5 only needs that the width of a cut is small against the experiment. That is (L). M comes out later.

**Other circles?** The script takes the premises that stand in the frozen proofs of steps 5 to 11, 9 and 13, and follows each to where it comes from now. There are no more.

## 6. Step 20: one of two ways out falls

Step 20 compares our world with one next door, where light has a finite range. Step 17 forbids such a world: it has an exactly kept charge without a far-reaching field. The frozen proof of Sprint 1 named two ways out.

**The second way fails.** There light gets its mass as in a superconductor. Then new things with charge 2*e* come along. With a range of 10¹³ metres they weigh less than about 4 × 10⁻¹⁹ eV, so almost nothing. They would weaken the electric charge between the size of an atom and the range by 8 per cent, and by *more* the longer the range is: 11 per cent for 10²⁶ metres. **So this neighbour never comes close to our world.** *(First order in α. The bound on the mass is an estimate.)*

*Could one save it?* Only with new things of a tiny charge, say a millionth of the electron's (Gemini, turn 24). Then the 8 per cent become 2 × 10⁻¹⁴. But the limit of an endless range fails there too, and nobody has seen such things.

**The first way stands,** but one must say exactly what it is. The world next door is not a world that obeys all our laws. It is a help in the calculation: matter and light, without holes. Steps 9 and 13 do not use step 17 or anything about holes (script). They need relativity, independent sides, and finitely many kinds of charge in a ball. For matter with this kind of light, these are taken over from our world by the exact form in turn 17.

*A hostile reader has support here.* It has been argued that light with a tiny mass is not possible together with quantum gravity at all: [arXiv:1808.09966](https://arxiv.org/abs/1808.09966), Reece 2019. If so, our own light has no mass at all, and "perhaps the range is finite" (line 5 of the frozen proof) is no way out either.

## 7. Step 18b

I went through the proof again and found no new hole. The caveats, all of them:
- Nobody may change the inside of an old hole from far away. *Demanded, not proved.*
- "Finite" must hold for the whole life of the room (*kept*).
- Contact is taken as zero for something with no path to us.
- *New:* "before the hole is gone" means all but the last few bits. When these come, the hole is only a few Planck lengths wide, and there the area rule is not known to hold.

## 8. Also tried, and held

- **Does S need "settled"?** Yes. An open whole also looks the same however turned, but then the rest can read nothing: 0 instead of 1 in the script. The row had 0a since turn 21, now with this reason.
- **Does *edge* need 0b?** No. The theorem also holds for a viewpoint outside.
- **Do 9 and 13 depend on dark energy or on holes?** No.

## 9. Where it can break

1. **The reading in section 1.** It is the most important sentence of this turn.
2. **Condition (B)** in section 5. If it is false, steps 5 to 11 fall, and with them the equation of Einstein.
3. **Section 6:** that the world next door has what 9 and 13 need is taken over from the usual theory of light with a mass. It is not proved from the laws.

## References
- S. Popescu, A. Short, A. Winter, *Entanglement and the foundations of statistical mechanics*, [arXiv:quant-ph/0511225](https://arxiv.org/abs/quant-ph/0511225). From a search summary
- M. Reece, *Photon masses in the landscape and the swampland*, [arXiv:1808.09966](https://arxiv.org/abs/1808.09966). From a search summary
- How to turn any settled state into "all up" with steps on pairs: M. Möttönen and others (2005). **From memory**
- S. Weinberg (1965), and N. Boulanger, T. Damour, L. Gualtieri, M. Henneaux (2001), as in `3_empty_room.md`. The event of 2017 is GW170817. **From memory**
