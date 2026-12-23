# Two conditions that can go, and one list that cannot: the proofs

**Sprint 3, written in turn 1, frozen in turn 27. Opus 5.6.** Attacked by Gemini in turn 2. Sections 1, 2 and 4 held. **Section 3 is withdrawn as a proof of step 7b.** The proof that counts is in `3_empty_room.md`, section 2.

Checks: `verification/probes_opus/s3_t001_cut_and_paste.py` (23/23) and `proofs/agda/Opus/S3_WholeRoom.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

## 1. (A): what one sees and what the edge hides are the whole room

**What theorem G really needs.** Sort the alternatives of a room by what is seen, *m*. Each *m* has L(*m*) alternatives on the edge, and H(*m*) alternatives that are neither seen nor on the edge. If all D alternatives are alike, the odds of *m* are L(*m*) H(*m*) / D. So

> log L(*m*) − log(odds of *m*) = log D − log H(*m*).

**Lemma A1.** "What matter costs, the edge pays" holds for all *m* **exactly if** H(*m*) is the same for all *m*. *(Agda: `law-then-even`, `even-then-law`)*

So (A) asked for more than G needs. Hidden things do no harm as long as they do not depend on what is seen.

**Lemma A2.** H(*m*) = 1.

*Proof.* The room of a viewpoint is what can be asked within its patch, together with what its edge shares with the rest. Let two alternatives differ only in a hidden part.
- It is not seen: no question that can be asked anywhere in the patch tells them apart.
- It is not on the edge: it touches nothing beyond, so it shares nothing with what is beyond (2c). No question asked there tells them apart.
- There is nowhere else to ask (0b).

So no viewpoint can tell them apart, and then they are the same alternative (1a). ∎ *(Agda: `nobody-can-tell`)*

**A second road, by counting.** Let X be the hidden part, K what is seen together with the edge, and O the rest.
- The whole is settled (0a): S(KO) = S(X), and S(XKO) = 0.
- X does not touch O (2c): S(XK) + S(KO) = S(XKO) + S(K).
- So S(XK) + S(X) = S(K).
- In empty space all alternatives are alike (E): S(XK) = S(K) + average of log H.
- Together: average of log H + S(X) = 0. Both are at least zero, so both are zero. ∎ *(Agda: `nothing-hidden`)*

**Worlds where it fails** (script). If the hidden part is shared with the rest without touching it, the law is off by log 2 or log 3, and clause 2c is broken. If it is shared with nobody, the whole is not settled, and 0a is broken. In 12 random worlds the hidden amount is never larger than these two defects together.

**What about a bag inside a hole?** Someone who falls in can count what is in the bag. But that viewpoint is no longer in the patch. For the one outside, the bag lies *beyond* an edge, the edge of the hole. An edge can have several pieces. So the bag is part of O, and G holds. It still troubles the arrow *hole*, and there (u) was still needed until turn 5.

## 2. (b), as it was meant, is false for a short life

The hope was that a small ball is the patch of a viewpoint that lives for a short time. Then theorem G would hold for the ball. **It does not, if what is held fixed is the length of the life.**

**An exact example.** Take a universe filled evenly with light. Its size grows like √t. A viewpoint at rest lives from 1 − ℓ to 1 + ℓ. The edge of what it can reach and be reached from has the area **4πℓ² exactly, as in empty space.** But there is energy inside. So "area pays for energy" is false here, although Einstein's equation holds.

**In general,** to first order in curvature, for a ball of radius ℓ:

| Held fixed | Change of area / area | Gives Einstein? |
|---|---|---|
| Length of life | −R ℓ²/18 | **No.** R is zero for light |
| Volume | −G₀₀ ℓ²/15 | Yes, for matter that has no length of its own (Jacobson 2015) |

The first row is the known result by Gibbons and Solodukhin (R τ²/72 with τ = 2ℓ). The script finds both rows for random curvature.

**The laws do not say that volume is what one should hold fixed.** So (b) cannot be had this way. For matter with a length of its own there is a further problem (Casini, Galante and Myers 2016).

## 3. *Withdrawn:* cut and paste as a proof of 7b

*It fails where a field has woken up inside a dense star, and the layer must also hold the matter that makes the tide (Gemini, turn 2). It is kept because it still works elsewhere, and because the two parts at the end, on (L) and on the outer edge, do not depend on it.*

**Theorem 7b, new proof.** Let *p* be a place in any world of the chain, also inside matter. Let B be a small ball around *p* with radius ℓ. It is much larger than the blur and any other built-in length, and much smaller than the radius of curvature *r* at *p*.

1. **Cut.** By P and S the two sides of a cut are independent, apart from what both can read: energy, momentum, spin, centre of mass and charge. So the state of B can go together with any outside that has the same five.
2. **Paste.** One such outside is our empty room. Nothing rules it out (2b). By Z the empty space between the pieces of matter in B is the same as ours.
3. **The pasted world is nearly empty space.** B bends space by about (ℓ/*r*)². Joining it to the empty room costs an energy of about 6*ħ*/ℓ for each kind of matter. That bends space by about (Planck length/ℓ)². For ℓ = one thousandth of a millimetre and 118 kinds this is 10⁻⁵⁵.
4. **So arrow 7 holds in the pasted world.** There flat cuts are edges of patches in a huge room, and they can go through B in all directions. Arrow 7 gives the first-order equation at every place in B, with a relative error of about (ℓ/*r*)².
5. **Back again.** Nobody within B can tell if they are in the pasted world or in the first one. So what holds in B there also holds here (1a).
6. **Smaller and smaller.** The first-order equation at one place is the full equation there (Sprint 2, turn 23). Let ℓ shrink. The error goes away, as far as the blur allows. ∎

**Why no volume appears.** Only flat cuts through B are used, never the edge of B. For flat cuts the generator is the boost for every kind of matter, whether it has a length of its own or not. So the problem with such matter does not come up.

**No circle.** 7 rests on C, H, 5 and 6. P rests on C and H. S rests on C and *moves*. Z rests on C and J. None of them uses 7b.

### What the pasting costs

For a free field without mass I computed it. Two empty worlds lie side by side. In a layer from ℓ to 2ℓ one turns gently from the first to the second. Then the inside is as before, the outside is empty, and they share nothing. The energy is 5.99, 6.09 and 6.11 in units of *ħ*/ℓ, for 8, 16 and 24 cells across. **So it stays finite.** A careless cut costs more and more with finer cells.

### Why (L) is still needed

Take the world with R + *b*R³ in place of R.
- Its first-order law about empty space is exactly Einstein's.
- So arrow 7 is true there, and the pasting works too.
- But inside dust it breaks Einstein's equation by −256*b*/(9*t*⁴), **however small the region.**

Here *b* is a built-in length to the fourth power. (L) says that such lengths are far smaller than the experiment. Then the breach is far too small to see. *So the danger from extra curvature terms sits in (L), not in (b).*

### A world where only the outer edge obeys

Could the law hold for the edge of the universe and fail locally? Not at first order. Viewpoints are everywhere and face every way (0e, 0f), so there is a flat edge through every place in every direction. The script checks this in a small space of 125 places: all flat cuts together fix every place. The cuts of a single viewpoint fix only 31 numbers out of 125. **So the independence model exists only if there is one privileged viewpoint, and 2a forbids that.**

## 4. 2a must have two lists

The list of what counts as a preference has four items: odds, what can be reached, what can be told apart, what comes next. I tried all 16 lists on eight small worlds: an even ring, two loaded rings, a fair die, two alike things that trade places, a loaded die, a die that gets stuck, and the square.

- **For viewpoints,** every right list has *what comes next* on it.
- **For alternatives,** exactly one list is right: the first three. *What comes next* is not on it.
- **So no single list is right for both.**

**The reason in Agda** (`frozen`). If what comes next were the same for all alternatives, and one of them stays as it is, then nothing ever happens. In quantum theory one always stays.

**Can one escape by speaking only of simple things that are alone?** Then two alike things would be no problem, for each is at hand for the other. But nature answers no. Neutrinos have three alternatives, and they change into each other on their way through empty space. Some mixtures stay as they are, others do not.

**The reason in words.** An alternative is a way a thing can be *at a moment*. What follows from it belongs to what it is. A viewpoint is not a way a thing can be. It goes on from moment to moment, and what comes next is how the world treats it. So the two lists follow from one rule:

> **Everything that is open to a viewpoint, or among alternatives at one moment, must be the same.**

This is a clearer way to say it. It is not a proof that 2a is right, and it adds nothing to the laws.

## 5. The new rows

*The row for G was older than its proof. It is corrected in the next page and in turn 21.*

| Id | Laws | Rests on | Conditions |
|---|---|---|---|
| G | 0b 0c 0e 1a 2a 2c | C H J2 | (E) (w) |
| 5 | | C G H M P | (L) (v) (w) |
| 7b | 1a 2b | 7 P S Z | (L) (x) |

No row needs a clause or a condition that it did not need before. **15 clauses and 10 conditions, 25 in all.** In Sprint 2 it was 27.

## 6. Where it can break

- **That joining has a finite cost is shown for a free field only.** From search summaries: for all matter it is an open question. I count it under (x), *matter behaves like fields*. **So (x) now carries more than before.** This is the weakest point of section 3.
- **Z covers most places, not all.** The new proof does not change that.
- **A field that has another settled value inside the star than here.** To paste one must bring it back to our value in the layer. That bends space by an amount that does *not* get smaller with ℓ. Z and "one vacuum" (v) exclude such fields. They are the same kind of field that J2 does not exclude.
- **P is about odds, and geometry is something one measures.** I use that the state of B decides all measurements within B, also of lengths.
- **In lemma A2,** "touches nothing beyond, so shares nothing" is taken for everything that is not seen. Theorem D made the same demand. Seen matter may share at a distance.
- **What is "the room"?** With another meaning of the word, (A) could be false. The meaning here is the one that makes D finite (0c): what can be asked in the patch, together with the edge.

## References
- G. Gibbons, S. Solodukhin, [arXiv:hep-th/0703098](https://arxiv.org/abs/hep-th/0703098): areas and volumes of small diamonds
- T. Jacobson, [arXiv:1505.04753](https://arxiv.org/abs/1505.04753): small balls with fixed volume
- H. Casini, D. Galante, R. Myers, [arXiv:1601.00528](https://arxiv.org/abs/1601.00528): trouble for some kinds of matter
- S. Aretakis, S. Czimek, I. Rodnianski, [arXiv:2107.02441](https://arxiv.org/abs/2107.02441), and S. Czimek, I. Rodnianski, [arXiv:2210.09663](https://arxiv.org/abs/2210.09663): joining regions in Einstein's theory. The first finds that ten numbers stand in the way, related to energy, momentum, spin and centre of mass. **That is the list of theorem S.** They assume Einstein's equation, so this is a check and not a proof
- C. Fewster (2016), *The split property for quantum field theories in flat and curved spacetimes*: when two regions can be made independent

All known to us from search summaries, not from reading the papers in full.
