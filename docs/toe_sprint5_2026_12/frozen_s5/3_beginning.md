# The beginning

**Sprint 5. Frozen in turn 43. Opus 5.6.** Attacked by Gemini in turns 2, 4, 12, 24, 26, 32, 36, 38, 40 and 42, and by seven fresh readers in turns 31, 33, 35, 37, 39, 41 and 43. *Theorem* whole *says less since then, and line 3 of section 2 is new.* No outside physicist has checked any of this.

This page holds the rows *whole*, *pasts* and *throat*. None of them needs a condition. So they hold also where lengths mean nothing.

**Words.** The *room so far* of a viewpoint at a moment is all that can have reached it by then. A room has *D* ways to be, and ln *D* is what it can hold. *Openness* is what is really open in it. *Order* is what it can hold minus its openness. Both are counted for the room as a whole, and without counting in how an answer came out. What shows when one looks at one place at a time is another matter (`5_one_arrow.md`, section 3).

**A life is counted in steps.** *This is how we read "at some moment" (0e). It does not follow from the other clauses* (Gemini, turn 38). One step is what the rule does once. It must change something, for what nobody can tell from standing still is standing still (1a). Each step counts as one, also when the room comes back to what it was. Between two moments there are finitely many. *This is said of the moments of one life.* The rows from *moves* on compare viewpoints whose clocks differ by as little as one likes. How the two fit we have not shown. *Take the past of the textbooks, which by the clock runs from 0 to 1 without its 0.* If ever more steps lie towards 0, it is endless here, though it is short. If not, it has a first step.

## 1. The whole has no date

> **Theorem (whole).** The whole has no date. *When* it began, and what was *before* it, ask for nothing. What can have a beginning is the past of a viewpoint.

*Proof.* Nothing is outside the whole (0a, 0b). So move everything in time, with all viewpoints. No viewpoint can tell. So nothing has moved (1a) *(Agda `S3_FewerClauses: moved-is-same`)*. A time at which the whole was not there yet would be outside it, too. ∎ It rests on 0a, 0b and 1a.

*What this does not say:* that there is no first event. If the pasts of all viewpoints begin at one and the same event, then they can tell each other so, and moving everything leaves that event where it is.

So "what was there before the beginning of everything?" asks for nothing. The question that is left: **what does a viewpoint find when it follows its own past back?**

*This is close to a remark by Halvor in the first turn:* perhaps the Big Bang is what a viewpoint finds when it looks back. The hot phase itself is more than that. All who compare must agree on it (row *3*).

**Is the world growing, or is it coming into view?** Let a room grow by one and the same rule at every step, without loss. Then there is a fixed settled whole, with one law that never changes, in which this room is all that has reached a viewpoint. Everything the viewpoint can ask has the same odds in both. So by 1a the question asks for nothing. *Growth is how much of the whole has come to a viewpoint.* In both pictures the new ways are set by what is at hand, by way of the rule. *Neither explains why they come in settled.* In the one it is part of the rule. In the other it is part of the start. So we have to say where a ground is asked for: **in the room so far.** There it must be at hand (2c), and nobody ever has the fixed whole before them (0b). Whoever asks for a ground in the fixed whole finds that its order was always there and has none. They lose *order* and *ends*. A whole whose parts come in without such a ground is another world, and there they are strangers (`4_order_and_true_traces.md`, section 1). The steps of the growth have been put in this way before (Cotler and Strominger 2022).

## 2. There are only two kinds of past

> **Theorem (pasts).** The past of a viewpoint is either **a beginning with nothing,** or a room so far with more than one way, which has always been the same and never starts to grow: **an eternal room.**

*Where nothing changes there is no waiting.* Such a room has one moment, and so a first one. By line 3 it has one way to be.

*Proof.*
1. *Going back, the room so far never gets larger.* What had reached me earlier has also reached me now, by way of then. This is only the joining of two steps.
2. *So from some moment on it stays the same, or there is a first moment.* The room so far has finitely many ways (0c). A whole number that never gets larger comes to a smallest value and stays there *(Agda `S5_Beginning: two-pasts` has the heart of it: it cannot get smaller at every step)*.
3. *At a first moment there is one way to be.* Say there are *d*. No step has led there, so no rule has set anything, and nothing was settled before. So none of them has a ground, and all are alike (2a, *said here of the state itself, and not only of the odds*). But the whole is settled (0a). So the room would share all that is open in it with something else. That cannot be: at a first moment nothing has acted on anything yet, so the room has never been together with anything, and shares nothing (2c). So *d* = 1.
4. *A room that has been the same for ever does not start to grow.* Nothing new has come in for ever, so one step makes the room into itself without loss (row *1*). If growth starts, then because of something settled and at hand (2a, 2c). So whether it starts depends only on the state of the room. *The date is no ground. And something that comes from elsewhere is no way out:* before it comes, nothing at hand tells of it. So for this viewpoint no moment is preferred (2a), and the chance that it comes now depends only on the state of the room, too.
   - *Without chance:* the state of now has been there before. If it sets growth off now, it had done so then *(Agda `S5_Order: been-here, no-late-start`)*.
   - *With chance:* let *K* be a step in which it does not start. *K* never makes a state longer. In a finite room it splits the states in two: a part where *K* loses nothing, and a part where it loses everything in time. A room that has waited for ever, with odds that are not nothing, lies in the first part. There the chance to start is zero, at every later moment. ∎

It rests on 0a, 0c, 0e, 0g, 1a, 2a, 2c, C and row *1*. *In the script* a room of ten ways is calm in 99.9 % of all steps. The largest chance to have waited 500 steps is 0.45, for 2000 steps 10⁻¹¹, for 8000 steps 10⁻⁵⁴.

**An eternal room shares nothing.** What has ever acted on it is in it (line 1). And each step makes it into itself without loss (line 4), so nothing that shares with it comes forth from it. So it has no past in common with anything outside, and shares nothing (2c). The whole is settled (0a). So the room is settled at every moment, and goes round. Which way it is in now has the moment before as its ground. That it goes round these ways and no others has none. So in the mean all its ways count alike (`4_order_and_true_traces.md`, section 3). *That can only be if no two of them go round at the same pace. With any other rule 2a leaves no such room.*

*Before us:* Mithani and Vilenkin (2012) show for certain models that an eternal seed would have collapsed long ago.

## 3. No end in a point, and no small bounce

> **Theorem (throat).** If the way from before to after leads through a room with *d* ways, then what comes after shares at most 2 ln *d* with what came before, and at most *d* alternatives can still be told apart.

It rests on C and row *1* only *(Agda `S5_Beginning: never-smaller, throat`)*.

1. **No singularity in which all ends.** If two alternatives are open, they do not go through a point.
2. **A bounce must be wide, or it is a beginning.** If nothing is to be lost, the throat has at least as many ways as were open before. By J, which needs (E), that is an area. For the heat in our room alone the radius is at least 1.6 × 10⁹ m, twice the sun.
3. **With a thin throat nobody can tell a bounce from a birth,** but for at most 2 ln *d*. With one way in the throat they are the same, by 1a. So a birth from nothing, a bounce through one way, and a limit without time are one picture and not three.

**How many moments are there near the beginning?** A clock with *n* ways tells at most *n* moments apart *(Agda `S5_Beginning: moments`)*. When the room so far has one way, there is not even a "then".

## 4. What the laws allow without 0h

In an eternal room there is no history.
- *Every state had one before it, and every state comes back* *(Agda `S5_Beginning: returns, always-before`)*, in quantum theory as nearly as one likes (Poincaré).
- *Order that shows now, place by place,* shows again *t* steps later with the same chance as it showed *t* steps before. The order of the room as a whole never changes.
- *Traces are worthless.* Of all that hold a trace with cost κ, of a past with cost *K*, the share that had such a past is at most e^(κ − *K*).

**We know of no clause that forbids a world without a true trace.** Two small examples are built. *Neither has viewpoints that fly past each other (0f), light (L), or an edge with an area (E). So it is not proved that 0h is independent of the rest.*
- **One step, and then nothing more.** The one way to be at the start brings forth a room and its mirror image. That is the past they have in common, so they can share (2c). After that neither acts on the other, and nothing of the image ever reaches the room. All ways of the room are alike at every moment, wherever one goes in it. The small world of page 7 looks like this after its first step.
- **Round and round.** The room is all there is. As a whole it faces no way, and it is settled at every moment. It has gone round all its ways for ever. No trace in it tells which moment it is. So all that a viewpoint can expect is the mean, and there all ways are alike.

In the first there is a beginning, and nothing comes of it. In the second there is none. So we cannot conclude from Sprint 4 that anything is ever recorded, or that there was a beginning. This is why 0h is there, also after odds have been given.

*Until turn 39 the example was an eternal room that shares with something outside.* That is against 2c (section 2). For one who is inside, such a room and one that goes round are the same (1a).

| World | Past | Obeys the 13 clauses, as far as we have looked? |
|---|---|---|
| One step, and then nothing more | Beginning | No. No true trace (0h) |
| Goes round all its ways for ever | Eternal room | No. No true trace (0h) |
| One yes or no for ever | Beginning | No. A fact and a paper do not both fit in it, so nothing can be recorded (0h, first half) |
| Grows by strangers only | Beginning | No. There is never a true trace (page 4) |
| Two worlds that grow away from one first moment | Beginning, on either side | **Yes.** By section 2 they share nothing. Each is a world of its own |
| Shrinks to a point | Any | No, if more than one alternative is open (row *1*) |
| **Grows from nothing, from within** | Beginning | **Yes, up to stated errors** (page 7) |

## 5. Where it can break

1. **A past without a finite room so far.** By 0c finitely many questions settle what one can know. Whoever allows an endless room so far has a third kind of past. So has one who does not count a life in steps, but lets moments lie as close as the points of a line.
2. **"The date is no ground"** is 2a, read for moments.
3. **That sharing takes an act** (section 2, line 3). Someone may allow a first moment at which the room already shares with what lies beyond it. Then there is one more kind of past: a beginning with *d* ways, all alike. *Little would change.* Nothing is settled there, and there is no order either. So *order* and *ends* stand as they are.
4. **Something from elsewhere** (section 2, line 4). Think of a room that has waited for ever, and of another one, with a beginning of its own, that reaches it. For the one that waited this has no odds, since it could as well have come at any moment before. Someone who starts from the other side may count otherwise, and 1b does not force the two to agree before they meet (Gemini, turn 36). *That is the measure problem once more* (`4_order_and_true_traces.md`, section 6).
5. **A beginning is not a wall.** That the room so far has one way to be says that nothing came before *for this viewpoint*. It does not say what the whole is like. By section 1 that question asks for nothing.
6. **Where a ground is asked for** (section 1). Someone may ask for it in the fixed whole.
7. **That 2a is said of the state itself** (section 2, line 3). Whoever says it of the odds only can have a first moment with several ways, settled in one of them without a ground. That is the old riddle again.

## References
- A. Mithani, A. Vilenkin, *Did the universe have a beginning?*, [arXiv:1204.4658](https://arxiv.org/abs/1204.4658). *From a search summary*
- L. Susskind, *Was there a beginning?*, [arXiv:1204.5385](https://arxiv.org/abs/1204.5385). It answers that a beginning may lie so far back that it does not matter. *From a search summary*
- J. Cotler, A. Strominger, *The Universe as a Quantum Encoder*, [arXiv:2201.11658](https://arxiv.org/abs/2201.11658). *From a search summary*

Checks: `s5_t001_beginning.py`, `s5_t003_order_from_within.py`, `s5_t015_the_next_step.py` (part on growing and coming into view), `s5_t031_fresh_reader.py`, `s5_t035_third_reader.py`, `s5_t037_fourth_reader.py`, `s5_t039_worlds_without_a_trace.py`, `S5_Beginning.agda`, `S5_Order.agda`.
