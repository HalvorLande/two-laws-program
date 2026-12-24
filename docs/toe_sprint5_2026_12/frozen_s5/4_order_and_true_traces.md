# Order, true traces, and why there was a beginning

**Sprint 5. Frozen in turn 43. Opus 5.6.** Attacked by Gemini in turns 4, 6, 8, 12, 20, 24, 26 and 34, and by seven fresh readers in turns 31, 33, 35, 37, 39, 41 and 43. *What is said about grounds in section 1, and in lemma 2, is from turn 33. Gemini attacked it in turn 34, and it held.* No outside physicist has checked any of this.

This page holds the rows *order*, *price* and *ends*. None of them needs a condition. The words are those of `3_beginning.md`.

## 1. Order comes only from growth within

The old riddle of the beginning is: *why was the world in such good order at the start?* It is the wrong question. At the start there is one way to be. Nothing is there to be put in order, or to be in disorder. The question is **where order comes from later.**

New ways come into the room so far. There are three kinds.

| Kind | What it does to the openness | What it does to order |
|---|---|---|
| **From within:** it comes forth with the step, and its state is set by what is at hand | Nothing | Brings all it can hold |
| **A stranger:** neither the rule nor anything at hand says anything about it | Brings all it can hold | Brings none |
| **The other half** of something that is here already, if something at hand tells how the two belong together | Takes some away | Brings more than it can hold |

> **Theorem (order).** Order gained = new ways − the openness they bring. Stirring changes nothing. **A stranger brings no order.**

*Proof.* A step without loss keeps what is open (row *1*). The room then holds ln *k* more, and the openness has grown by what the new ways brought *(Agda `S5_Order: order-balance, sealed`)*. *From within:* new ways that come forth with the step, and touch nothing outside, share nothing with it (2c). The whole is settled (0a). So they cannot be open, and come in settled. In which way is set by the rule of the step. *A stranger* has never been together with me, so we share nothing (2c). Neither the rule nor anything at hand says anything about it, so nothing is ruled out (2b) and nothing is preferred (2a): all its ways are alike *(Agda `S5_Order: strangers-only`)*. ∎ It rests on 0a, 2a, 2b, 2c, C and row *1*.

**When is a rule a ground?** *A rule is a ground for what it brings about, and not for what it only lets stand.* It can be one, for it is settled, and it is at hand always: there is one rule for all steps (2a). *What a step brings about* is the order that is there after it even if all ways were alike before (Gemini, turn 34). A step from within brings about ln *k*, whatever the rule is and whatever was there before. A step without loss in a room that stays as large brings about none, for it turns alike ways into alike ways.

The first half is forced by 0h. If the rule were no ground for the state of new ways, all their ways would be alike in every world, and there would never be any order. The second half is lemma 2 below. Both are a reading of 2a, and the beginning hangs on them.

**And what is the ground of the rule?** We have none. *Why this rule and no other* is open, as it is for numbers and kinds (`1_chain.md`, section 2). But the order of the room as a whole does not hang on it. Whatever the rule is, a room that has grown from within is settled, and holds all the order it can. What a stranger brings, and the weights in an eternal room, come *on top of* the rule: with one and the same rule they could be otherwise, and that could be told. So they need a ground of their own.

**What began elsewhere, by the same rule,** stands between the first two kinds. We share nothing. But the rule says how it has grown, and what the rule says of it is order for me, too. What nothing says is how old it is, or how it lies to me. All that is alike for me, and brings none. *So all order comes from growth within, here or elsewhere.*

**Where a room has an edge,** new ways touch what lies beyond it, and share with it. That part of them is open, and brings no order (`7_small_world.md`, section 2, has numbers).

*Two halves that both come from elsewhere* are strangers, if nothing at hand tells how they belong together. Then all the ways in which they could are alike, and the two bring nothing. If something at hand does tell, then the two together are of the first kind.

**A stranger may be in perfect order for itself. That does not help me.** Copy a fact onto a paper that is settled in a way for which I have no ground. Then the paper tells nothing.

*For comparison only, in the room around us today, which is not the room so far:* it can hold 2 × 10¹²², counted like ln *D*. The openness of the heat in it is 3 × 10⁸⁸, and with black holes counted by their area at most about 10¹⁰⁴. So of all that it can hold, at most about one part in 10¹⁸ is open today. **The order of the room as a whole is the growth since the beginning, minus what strangers have brought.**

**What we live on is the part that shows place by place.** It is less by all that is shared (`5_one_arrow.md`, section 3). A room that has grown from within and is stirred hard still has all its order as a whole, and next to none place by place. So for much of it to show, the rule must bring new places that are settled one by one, and stir them slowly. *That our rule is like this we do not derive.* The old riddle is mostly about this kind of order. Half of the answer holds for it, too: with one way to be there was nothing to put in order.

*Before us:* that order can grow because the room outgrows what is in it is an old thought (Layzer 1975, Frautschi 1982).

## 2. What a true trace costs

> **Theorem (price).** ln(odds of the past, given its trace) ≤ order at hand + rarity of the trace − cost of the past.

*Order* is counted here by the most likely way: ln(*D* × its odds). *Rarity* is the logarithm of one over the odds of the trace.

*Proof.* "The past and its trace" is at most as likely as the past. The past has *a* of *D* ways, and each is at most as likely as the most likely way. So its odds are at most e^(order − cost). Divide by the odds of the trace. ∎ It rests on C and row *1*.

## 3. Whoever has a true trace has a beginning

> **A true trace** is something settled that tells of a past with better odds than chance. *Chance* is what the odds of that past, given the same trace, would be if all ways counted alike.

**There is a true trace exactly where there is order.** *This uses that nothing is lost (row* 1*). Order is counted here in the odds that a viewpoint can expect, given only its trace. In a room without a first or last moment these are the odds of the mean state (lemma 1). A room that goes round all its ways is in order at every moment, and yet there is none in the mean.* If all ways are alike, the odds are chance, by definition. If they are not, let the past be the likeliest way of all, and let the trace be true of what came from it and of what came from the least likely one. Chance is one half, and the odds are better. *(If past and trace are asked about by one and the same question, the room must have at least three ways, or such a trace says nothing.)*

*What the word does not say:* that the trace was made by the past, or that the two share anything. If the past is likely for itself, a paper that has nothing to do with it is a "true trace" as well. For the beginning this is enough, and it makes *ends* stronger. Whoever wants a memory asks for more.

> **Theorem (ends).** *A viewpoint with a true trace has a beginning.* And in an endless time in one finite room, nothing can be told in the end but what is kept for ever there:
>
> ln(odds of the past, given its trace) ≤ order that is kept for ever + rarity of the trace − cost of the past.

It rests on 0c, 0e, 0h, 1a, 2a, 2c, C, *1*, *pasts*, *order* and *price*. It does not rest on (E), on (L), or on the light cone.

**Lemma 1.** *In a finite room whose life has no first or no last moment, what a viewpoint can expect, given only its trace, is given by the mean state over all moments. This mean state is exactly the same at every moment.*

*Proof.* A viewpoint is at *some* moment (0e). What it has at hand is its trace, and nothing else tells it which moment it is. So no moment is preferred (2a), and all count alike. The stretch without end outweighs everything else. *We count steps here, and not states that differ* (`3_beginning.md`). The mean over a stretch of *T* steps changes by at most 2/*T* when all is moved by one step. ∎ *So all that is settled in the mean state is something that the rule never changes.*

**Lemma 2.** *What has been settled, and exactly the same, at every moment for ever has no ground.*

*Proof.* A ground must be settled and at hand (2c). But whatever moment one takes, there was never anything else at hand for it than the very same thing (1a), and the rule. The rule lets it stand. But a rule without loss always lets another stand, too: the one in which all ways are alike (row *1*). *(For a room that is settled at every moment this is said of the mean. If the rule keeps the mean from being even, no such room is left at all.)* So the rule does not say why it is this one. The thing would be its own ground. **If that counted as a ground, 2a would forbid nothing:** every preference could point to itself. So it does not count. ∎

*Proof of the theorem, the beginning.* Let the past have no first moment. By lemma 1 the odds are those of the mean state, and all that is settled there has been the same for ever. By lemma 2 it has no ground. So no way is preferred (2a), all count alike, and nothing is settled in the mean state. So there is no true trace. With 0h there is one somewhere. So there the past has a first moment. By *pasts* it is a beginning with nothing, and by *order* some of what came in had grown from within, here or elsewhere.

*An example.* In a world that goes round three states for ever, each state has the one before it as its ground. But that the world goes round this circle, and no other, has none. The rule may well tell a state that stays from states that go round. Then uneven weights could stand for ever, with order and without a beginning. But it lets the even ones stand just as well, and does not say which.

*The bound.* Let the future have no last moment. By lemma 1 the odds are those of the mean state. Its order is just what the rule for the steps never changes. Put it into *price*. ∎

**Four worlds, counted in full with ten bits.** The trace says: *the fact was 1, and all papers were blank.*

| World | Odds that the trace is true | Chance |
|---|---|---|
| Goes round all its ways for ever | 1/512 | 1/512 |
| Strangers only | 1/512 | 1/512 |
| A world that has gone round three states for ever | 1. *But that it goes round this circle is its own ground, against 2a* | 1/512 |
| Grown from within | 1 | 1/512 |

## 4. And the end?

In turn 7 I claimed more: *whoever has a true trace also has an end.* **That does not follow.** Two worlds began, last for ever in one finite room, and keep true traces for ever:
- **A small circle** (Gemini, turn 24). The beginning left the world in 8 states out of 1024 that go round for ever. Seeing one of them tells which was there a step ago.
- **A thing that is written in something the rule never changes.** It happened once, and its trace is true for ever.

Both are paid for by order that is kept for ever. *What is not paid for in this way is lost:* what has come once comes again for ever by chance, in every finite room, and drowns what came early.

**How exactly must the writing be kept?** In small rooms a leak drowns it that is the smaller, the more ways the room has, about like 1/√(ways). In our last room that is one part in 10^(7 × 10¹²¹). *So for all purposes: exactly.*

**Our own room will be empty in the end.** If that lasted for ever, false memories would arise by chance, endlessly often, and nearly all memories would be false, ours too. In physics this is known as the problem of Boltzmann's brains, and there is no agreed answer. What the chain says is this:
1. *By 17, nothing is kept exactly in our room but energy, spin, and charges with a field of their own.* That is far too little to pay for a memory. *(17 is an estimate, and it needs both conditions.)*
2. *By 0e and 2a the moments of our history count no more than those of the end.*
3. **So either the empty time ends, or our memories tell nothing.**
4. *If there is a larger room, the empty time ends by* next: staying for ever would need a ground. The laws do not say that there is one (`6_first_rooms.md`, section 9).

| The end of our room must come | Planck times | Why |
|---|---|---|
| later than | 10⁶¹ | light must have time to cross the room (*dark*) |
| earlier than, for people to trust their memory | 10^(2 × 10⁶⁹) | the cost of a false thinker of 1.5 kg |

*This is an argument, not a row of the chain.* It takes the room around us as if it were a closed one, and *ends* speaks only of those. Nobody will ever measure it from this bound. Page, and De Simone and others, get a much shorter time, since they count all the space that grows beyond the horizon. Here there is only what a viewpoint can reach (0b).

*How can a room end if all its moments are alike?* By chance, at every moment with the same odds. Then no moment is preferred, and the room does not grow old.

## 5. Can a weaker sentence than 0h do?

| Sentence | A world that obeys it and has no beginning |
|---|---|
| *Something is open* (0g) | A room that goes round all its ways for ever |
| *Someone has a memory* | The same room: memories turn up there by chance |
| *Some trace is better than chance* | **None. This is 0h** |

**So, once nothing is lost (row *1*), the second half of 0h asks for no more than this: somewhere there is order.** *The first half asks that something gets recorded* (`2_who_can_bet.md`, section 3). Until turn 25 I asked for more: a past that costs one bit more than its trace, odds nearer to sure than to chance, and a past that is not kept for ever. All three were there for the sake of the end. They are not needed for the beginning, and they do not give the end.

## 6. Where it can break

1. **All moments count alike (lemma 1).** This is the most disputed step. In physics it is known as the measure problem. *To know the moment without a trace of it* is no way out: to tell endlessly many moments apart takes endlessly many questions (0c), and a clock that nobody can find is a preference without a ground (2a). Two ways out are left (Gemini, turn 26). One can refuse to average at all, and take the odds of the one moment that is. Or one can weigh an endless line of moments unevenly. Whoever does so keeps a world that has moved for ever in one pure state and never repeats.
2. **What counts as a ground** is read out of 2a: nothing is its own ground, and a rule is none for what it only lets stand. *Whoever counts this as a demand of its own adds one to the score.* The world of three states shows that it is needed. Whoever lets the rule count here, too, keeps eternal rooms with order, and loses *ends*. And one can turn it round: the rule itself has no ground, and we take it as given. *Where* a ground is asked for is a choice, too: in the room so far, and not in the fixed whole (`3_beginning.md`, section 1).
3. **0h is close to what it explains.** Someone may say: you have put in the arrow and got out the arrow. What goes in is that there is order *somewhere,* and that 2c and the words *so far* look back. What comes out is a beginning with nothing, growth from within, and that light and memory point away from there.
4. **How much order there is** does not follow. We have 10¹²². Nor does it follow how much of it shows place by place.
5. **The end** of our own room rests on 17, which is an estimate, and on there being a larger room.

## References
- K. Boddy, S. Carroll, J. Pollack, *De Sitter space without dynamical quantum fluctuations*, [arXiv:1405.0298](https://arxiv.org/abs/1405.0298). They say that nothing happens in such a room as long as nothing records it. *From a search summary*
- D. Layzer, *The Arrow of Time*, Scientific American 233 (1975), 56. *From memory*
- S. Frautschi, *Entropy in an Expanding Universe*, Science 217 (1982), 593. *From memory*
- D. Page, *Is our universe likely to decay within 20 billion years?*, [arXiv:hep-th/0610079](https://arxiv.org/abs/hep-th/0610079). *From a search summary*
- A. De Simone and others, [arXiv:0808.3778](https://arxiv.org/abs/0808.3778). *From a search summary*

Checks: `s5_t003_order_from_within.py`, `s5_t005_true_traces.py`, `s5_t007_no_endless_room.py`, `s5_t019_who_can_bet.py`, `s5_t025_the_end.py`, `s5_t031_fresh_reader.py`, `s5_t033_second_reader.py`, `s5_t035_what_a_rule_brings_about.py`, `s5_t035_third_reader.py`, `s5_t037_fourth_reader.py`, `s5_t039_worlds_without_a_trace.py`, `s5_t043_seventh_reader.py`, `S5_Order.agda`.
