# The beginning without steps, and what is behind the edge of an old hole

**Sprint 6. Frozen in turn 31. Opus 5.6.** From turns 5 and 7, attacked by Gemini in turns 6 and 8. No outside physicist has checked it. Sections 1 to 5 take the place of section 2 of `frozen_s5/3_beginning.md` and of lemma 1 in `frozen_s5/4_order_and_true_traces.md`. Section 6 takes the place of section 3 of `frozen_s3/4_no_bags.md`.

**The question about the beginning.** Sprint 5 counted a life in steps. But viewpoints can differ by as little as one likes (row *moves*). *How do the two fit?* We could not say.

**The answer in short.** Steps are not needed. A life is measured by the clock of its own rule. Then the proof gets shorter, and it says a little less: whoever has a true trace of what was, has **a start.** That it was "a beginning with nothing" is one way to tell any start.

## 1. Two kinds of past

**Words.** The *room so far* of a viewpoint at a moment is all that can have reached it by then. The moments may lie like whole numbers, like the points of a line, or otherwise.

**The clock.** Outside the whole there is no clock (0b). But there is one rule for all moments (2a). So the stretches of a life can be laid end to end, and equal stretches do the same. *This is the only clock we need: the rule's own.* Where nothing is lost, equal stretches change a room by equal amounts *(Agda `S6_NoSteps: even-pace`)*, so there it shows how much changes. A stretch in which nothing changes, and nothing can begin, is no stretch (1a).

> **Theorem (pasts).** Follow the past of a viewpoint back. Either it has **a start.** Or, by the clock of the rule, it has none. Then, but for cases whose odds are nothing, one comes to **an eternal room:** always the same, settled at every moment, and it never starts to grow.

*Proof.*
1. *Going back, the room so far never gets larger.* What had reached me earlier has also reached me now, by way of then.
2. *So from some moment back it is always the same room.* It has finitely many ways (0c), and a whole number cannot always have been smaller still *(Agda `S6_NoSteps: comes-to-rest`, for moments in any order)*. Call this room R.
3. *If the stretch behind has an end,* that is the start. Whether the life has this moment itself, or only comes as close to it as one likes, nobody can tell (1a).
4. *If it has none, growth does not start.* Nothing new has come in, so whether it starts depends on the state of R alone (2a, 2c). In a finite room every state then splits into two parts. In the first, growth never starts. In the second it starts sooner or later, for sure. *(Take the map that says "one more stretch, and it has not started". On the first part it loses nothing, and on the second it loses everything in time.)* After waiting without end only the first part is left. *That someone has waited without end in the second has the odds nothing. No clause says that such things do not occur. So the theorem says it.*
5. *Then R is settled.* All that has ever acted on it is in it (line 1). Each stretch takes it into itself without loss (line 4 and row *1*), so nothing that shares with it has come forth from it. So it has no past in common with anything outside, and shares nothing (2c). The whole is settled (0a). So R is, at every moment. ∎

It rests on 0a, 0b, 0c, 0e, 1a, 2a, 2c, C and row *1*, and on no condition.

*A circle in time* is of the second kind. It does not matter whether a round is counted once or many times, for all that follows uses the mean, and the mean is the same. *The past of the textbooks,* which by their clock runs from 0 to 1 without its 0, has a start if the rule keeps that clock. It has none if the rule goes like 1/*t*, for then ever more happens towards 0.

## 2. Every start is a beginning with nothing, told in another way

> **Theorem (start).** No start, taken by itself, can be told from this: *one way to be, and one act of the rule. The act brings forth the room, and with it all that the room shares with.*

*Proof.* At the start the room may share with something. The two can only have brought this with them from the start itself (2c). Take together all that shares there. It is settled, since the whole is (0a). From one way to be there is an act without loss that leads to it *(Agda `S6_NoSteps: from-one`)*. After it, every question at every moment has the same answer in both *(`same-after`)*. So they are the same (1a). ∎

**So "the beginning with nothing" is always one of the ways to tell it.** That is all that these words can mean.

**What this does not explain,** and did not in Sprint 5 either:
- *Which act it is.* That is as given as the rule. It can bring as much as one likes.
- *How much order there was at the start.* The act can bring forth a room and its mirror image. Then the room is open from the start, by what the two share (Gemini, turn 6). Order comes only from acts of the rule (*order*), and the first act is one of them.
- *Order that shows place by place.* Even a settled start can look warm at every place (Gemini, turn 4).

## 3. The mean over a life

**Lemma 1.** *In a finite room whose life has no start or no end, what a viewpoint can expect, given only its trace, is the mean over all moments, with equal weight for equal stretches. This mean is the same at every moment.*

*Proof.* Nothing but its trace tells a viewpoint which moment it is. So no moment is preferred (2a), and the weights stay as they are when all is moved along by the rule. Only equal weight for equal stretches does that. Over a stretch *T*, moving all by *s* changes the mean by at most 2*s*/*T*. ∎

*Ends* follows as before: without a start, all that is settled in the mean has been the same for ever, has no ground, and so is not there (lemma 2 in `frozen_s5/4_order_and_true_traces.md`). Then there is no true trace. **So whoever has a true trace has a start,** but for cases whose odds are nothing.

*No law says any more that somebody has one.* That we have is a fact about us, and nobody can doubt it and trust the memory that led to the doubt.

## 4. What changes in other rows

- ***Order.*** What comes forth from within brings all the order that it can hold, unless a mirror image comes forth with it that is out of reach. The first act counts as such growth. A stranger brings none.
- ***Arrow.*** Light and memory as before. For heat, the words "at the beginning it is nothing" are gone. A meeting lowers it by at most what those who meet share already, from any start.
- ***Shrink* and *down*** hold for any one later moment, however far off. *Each way of the room goes somewhere, with odds that add up to one. So all ways together bring at most* d *into a room with* d *ways.*
- ***Next.*** From one way to be there is only up. In a larger room the chance to grow is the same in equal stretches. If it is not called back, growth comes.

## 5. What falls away

| In Sprint 5 | Now |
|---|---|
| A life is counted in steps, and between two moments there are finitely many | Not needed. Steps are allowed, and so is a life without them |
| Each step counts as one, also when the room comes back | Not needed |
| Nothing is preferred in *the state itself* at a first moment, and not only in the odds | Not needed |
| Steps and changes of viewpoint as small as one likes do not fit | They do |
| Sentence 2, "it is a beginning with nothing: one way to be" | *A start. Every start can be told as one way to be, and one act of the rule* |

*For a reader who counts readings as demands:* Sprint 5 had one more for steps and one more for grounds. **Now the one for steps is gone, and there are two for grounds:** a rule is a ground for what it brings about, and it is not one for what it only lets stand. The first of them came from 0h in Sprint 5.

## 6. What is behind the edge of an old hole

**What we said until now.** Radiation that comes out of an old hole is paired with the radiation from before (18b). If the partner of a late wave were also what one meets behind the edge, then someone far away could act on it, and so send messages into the hole faster than light. *So we demanded: nobody can do that in time. And we wrote: if someone finds a fast way, our laws are in trouble.*

**They are not.** What is in trouble is only the thought that the inside of an old hole looks empty. No row says that it does.

> **Theorem (inside).** Let a wave come out of a hole, and let it be paired with something outside. Then what one meets behind the edge is not its partner. The two agree no more than by chance.

*Proof.* Let one person fall in and meet what is behind the edge. Let another work on what is outside, and fall in later. The two can then compare.
1. *What they do does not touch.* So neither can change the odds of the other (H, 2c). And no order of the two acts is the right one: if the odds showed one, it would be preferred (2a). So the odds are the same whichever is told first.
2. *This holds for whatever the second person does,* for nothing rules any act out (2b). So what is outside and what is behind the edge are two things, and not one thing in two places. *In the script:* were they one, the first would find a pair for sure if told first, and in 1 of 4 cases if told last.
3. *A wave cannot be paired with two things* (C). It has two questions that go against each other. If it answers like the one thing in the first question, it does not answer like the other thing in the second *(Agda `S6_OldHole: cannot-pair-twice`)*. ∎

It rests on 2a, 2b, 2c, C and H. With 18b it speaks of old holes, **as long as somebody can do in time what the second person does.** Only small holes are like that (section 7).

**How much of each one can have.** The two shares add up to at most 1.5. If the wave is wholly paired outside, 1/4 is left for the inside, and that is chance.

| Paired outside | 0.25 | 0.40 | 0.55 | 0.70 | 0.85 | 1.00 |
|---|---|---|---|---|---|---|
| Inside, at most | 1.00 | 0.97 | 0.91 | 0.80 | 0.63 | 0.25 |

## 7. Does this go against anything we have?

- **"In the small, every place looks like empty space" (Z)** speaks of most places, not of all. *Hole* uses it only for how the edge looks from outside. That stays: a single wave looks the same, whatever it is paired with.
- **The rule for what comes next.** Followed back in time, a pair at the edge comes from ever closer to it. For a hole like the sun's it comes from within one Planck length after 1.7 milliseconds. So close to an edge no row says how things look (M). So no row promises that the pair belongs together.
- **Holes in the sky** are all young. One like the sun's gets old after 10⁶⁷ years. For a young hole the wave can be paired with what is behind the edge, and then the inside can look empty. *So nothing that is seen today is touched, and nothing we could see tests this.*
- **The edge of our own room** is like that of a young hole. What lies beyond it has ways enough for all that comes from there (*edge*).

**The other way out.** Many physicists prefer another answer: the partner inside *is* the radiation outside, and nobody can unlock it in time (Harlow and Hayden 2013). Our words leave this open where "can" fails. We say *can tell as far as a finite room allows*. If unlocking takes about e^(openness of the hole) acts, and the room ends before, then nobody ever could.

But Oppenheim and Unruh (2014) say that the work can be done before the hole is made. They conclude that one could then send messages faster than light. **By our laws one cannot. So for such a hole the inside is not empty.**

*For which holes?* The work done before still takes about e^(openness) acts, if there is no shorter way. So it beats the life of the hole, and not that of the room.

| If the room lasts | Holes up to this radius can be unlocked |
|---|---|
| as long as ours has until now | 7 Planck lengths |
| as long as people can trust their memory (`frozen_s5/4_order_and_true_traces.md`, section 4) | 0.6 m |

*For a hole like the sun's neither is enough.* There the laws leave both ways open.

*And holes of a few Planck lengths tell nothing.* So close to an edge no row says how things look (M), and the proof speaks of a hole much larger than that. **So if unlocking really takes that many acts, and no room lasts far longer than ours has until now, there may be no hole of which** *inside* **says anything.** *That it takes so many is a well-founded guess, and not proved.*

## 8. Where it can break

**The beginning**
1. **What counts as a ground.** Section 2 says that whatever is there at a start is brought about by an act in one way of telling. *Can every preference be told so?* No. One that has stood for ever has no first act. And two strangers that come in two different ways cannot both be told so, for there is one rule. Whoever finds this too cheap can leave section 2 out. What *pasts* says of the two kinds of past, and the first half of *ends*, do not use it.
2. **All moments count alike** (section 3). In physics this is the measure problem, as before.
3. **The room so far must be finite.** This is 0c.
4. **Something from elsewhere** (section 1, line 4). As in Sprint 5.

**Old holes**

5. **Someone must be able to do it,** as far as a finite room allows. For a hole so large that nobody ever could, the laws leave both ways open.
6. **The second person must be near,** with the radiation, and must fall in soon after the first. There is room for that: one can draw the two acts so that they do not touch and the two still meet inside. All the early radiation needs at least 2.4 radii of the hole, by Bekenstein's bound on how much openness fits in. *But it is enough to bring the one partner of the wave.*
7. **What one meets there instead,** no row says. *Not empty* means here only: not the partner of what came out.
8. **18b** rests on (E), and on the count of ways of a hole.

**Sources.** J. Oppenheim and W. Unruh, *Firewalls and flat mirrors*, [arXiv:1401.1523](https://arxiv.org/abs/1401.1523), *from the abstract*. D. Harlow and P. Hayden (2013), *from memory*. A. Almheiri, D. Marolf, J. Polchinski and J. Sully (2012), who first showed that the three cannot all hold, *from memory*. For the other way out: C. Akers and others, [arXiv:2207.06536](https://arxiv.org/abs/2207.06536), *from a search summary*.

Checks: `s6_t003_totals_order_and_change.py` (part 5), `s6_t005_without_steps.py` (parts 3 and 4), `s6_t007_old_holes.py` (parts 1 to 4), `s3_t005_no_bags.py`, Agda `S6_NoSteps`, `S6_OldHole`, `S5_Order`. Gemini's: `s6_toe_t004`, `s6_toe_t006`, `s6_toe_t008`.
