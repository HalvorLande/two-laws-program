# Who can bet? Odds, yesterday, and what does not touch

**Sprint 5. Frozen in turn 43. Opus 5.6.** Attacked by Gemini in turns 20, 22, 24, 26 and 36, and by seven fresh readers in turns 31, 33, 35, 37, 39, 41 and 43. *Section 3 says less since turns 25 and 35, and section 5 since turn 35.* No outside physicist has checked any of this.

This page is about the root of the chain: the rows *odds*, *1* and *sharp*, and three places where the laws asked for more than they said.

## 1. The first row had a hole

"What is open to it is really open" (0g) has to mean: there are prices at which *no method that can be carried out, betting step by step, gets rich without limit* (`frozen_s4/2_first_row.md`). All other rows but *whole* stand on this.

**But who can carry out such a method?** Whoever bets step by step must know what they have. That is an account of what has happened. We know of no clause of Sprint 4 that forbids a world where nothing is ever blank, so that nothing can be written down. The world with a single step is one (`3_beginning.md`, section 4).

> **Countermodel.** Nobody can keep an account. No clause of Sprint 4 that we know of forbids this, with the full reading of "open", **and there are no odds.** The answers may swing for ever: a share of 1/3 for a long time, then 2/3 for a longer time, and so on. Nobody can tell this from a fair coin. Nobody can tell a fair coin from one that falls nine times in ten on one side, either. By 1a all odds between 0 and 1 are then the same.

So Sprint 4 leaned on something that it did not say. It is the clause that Sprint 2 had, and that Sprint 3 dropped because no row seemed to use it:

> **0h.** Some of it gets settled, and what has happened can be told from chance.

**The score of Sprint 4 was 14. Counted rightly it was 15.** Sprint 5 has 15, too.

## 2. The proof, with the missing line

> **Theorem (odds).** Where an account can be kept, and in every situation like it, what is open has odds, the same in alike situations. The odds of all answers to a question add up to 1, and they mix like odds.

It rests on 0g, 0h and 2a.

1. *Somewhere a method can be carried out (0h).* Something was blank there, and is now one way or the other according to what came.
2. *There are prices (0g)* at which no such method gets rich without limit.
3. *The price belongs to the situation (2a).* Alike situations have the same price, also where nobody can keep an account. So one such place is enough for each kind of question. *That an account can be kept of every kind is 2b, and row C has it.*
4. *The prices of all answers to one question add up to 1.* Otherwise one wins for sure, at every try. In a finite room there are only so many tries, so this holds as nearly as the room allows (`1_chain.md`, section 1, point 8).
5. *They mix.* Let a coin decide which of two situations comes. The price of an answer must then be the mean of its two prices, weighed by the odds of the coin. Whoever gives another price loses the difference for sure. *The coin need not come from elsewhere:* whatever it shares with the answer is in the two prices already. ∎

**Lines 2 and 3 are put in,** by what 0g and 2a mean. Nothing here derives from less that there is such a thing as "how likely".

## 3. The two halves of the sentence

*Told from chance* speaks of odds, and odds need 0h. **It is no circle, for the two halves do different work.**

| Half | Needs odds? | Used by |
|---|---|---|
| *Some of it gets settled.* Somewhere something was blank, and is now one way or the other according to what came | No | *odds*, *1* |
| *What has happened can be told from chance.* Somewhere there is a **true trace** | Yes | *ends* |

**A true trace** is something settled that tells of a past with better odds than chance. *Chance* is what the odds of that past, given the same trace, would be if all ways counted alike. Once we know that nothing is lost (section 4), there is one exactly where there is order (`4_order_and_true_traces.md`, section 3). **Neither half gives the other.** Three ways, one of them settled, and nothing ever changes: there is order, and nothing gets recorded. *(This is an example for the sentence only, and not a lawful world.)* A world that goes round all its ways for ever: papers get written, and none is true more often than by chance.

*Why one should believe it.* Whoever doubts it has no ground to trust the memory that led to the doubt. This is an argument for the clause, not a proof of it.

## 4. Yesterday and today

Row *1* says that nothing is lost. The theorem behind it (`frozen_s2/2_quantum_theory.md`, section 6) leaves two kinds of steps: those that lose nothing, and the *constant* step, which gives the same state whatever there was before. Since Sprint 2 it was taken for granted that today depends on yesterday at all.

**Now 0h gives it, with 2a.** Somewhere something was blank, and is now one way or the other according to what came (0h, first half). After a constant step nothing is one way or the other according to what came before it, whatever state it brings out. So not all steps are constant. By 2a there is one rule for all steps. So none is. ∎

*Could the one rule be constant at one size of the room only?* A room that is open between that size and another would then lose a part and keep a part. The theorem allows all or nothing. This takes it that a room can be open between two sizes: nothing rules it out (2b).

## 5. How sharp odds are

> **Theorem (sharp).** A closed room that can hold *N* bits, and is settled at the start, can settle at most *N* answers with even odds. If it is open at the start, it can settle at most *N* + its openness, so never more than 2*N*. So from settled answers alone, odds near one half are never sharper than about 1/(4√*N*).

*Proof.* Nothing is lost (row *1*). So two different rows of answers leave the room, together with the other halves of what was open in it, in two different ways, also when the answers are forgotten. There are 2^*n* rows of *n* answers. If the room was settled at the start there are no other halves, and 2^*N* ways *(Agda `S5_Beginning: never-smaller`)*. If it was open, count in bits (Gemini, turn 36). The rows are all alike likely, so they are open by *n* bits, over the room and the other halves together. Two things together are never more open than the two added up (C). The room holds at most *N*. The other halves are as open as the room was at the start, for nothing has touched them. So *n* ≤ *N* + openness. To tell odds of ½ + *d* from ½ − *d* takes about 0.1/*d*² tries. ∎ It rests on C and row *1*.

In our last room this is about 10⁻⁶². *Four limits to it:*
- **Closed.** If the coins leave the room, a counter of 21 bits can settle a million answers. Counted with all that has left it, the room is closed again, and the bound holds. In our last room nothing new comes in once it is full, so there the number stands.
- **Even odds.** An answer that is nearly sure takes less than one bit. So odds near 0 or 1 can be known more sharply.
- **Settled.** Someone may use one and the same thing many times and settle nothing until the end. Then the error falls like 1/(number of uses), and it can be smaller by many powers of ten (Gemini, turn 22).
- **The account binds less.** An account of *b* bits finds out prices that are wrong by more than about 2^(−*b*), however long one goes on (Hellman and Cover 1970 have the best that any finite memory can do). To count *N* tries takes only log *N* bits.

## 6. What someone must be able to do

All 42 pages of proof of Sprints 1 to 4 were searched for words for something that *someone does.*

| Word | Where it carries weight | What gives it |
|---|---|---|
| bet | *odds* | 0h |
| yesterday | *1* | 0h and 2a |
| clock | *G*: the viewpoint's own clock | 0h: a clock is an account of moments |
| try many times, however patient | *odds*, C, and 1a everywhere | 0h, 2a and 2b, but only so many times (section 5) |
| throw a coin and forget it | *odds*, C | 0g. That there is a coin for every two situations is 2b, and row C has it |
| compare, record | *3*, *19*, *18b* | 1b and 0h |

*The search finds words, not thoughts.* A demand that hides without any of them is not found.

## 7. What does not touch

**Another hole, found when this page was written.** Law 2 used to say: *what does not touch shares nothing.* The rows use it in three ways:

| Use | What it says | Rows |
|---|---|---|
| **A ground is at hand** | What makes a difference here is settled here | J2, M, 7b, pasts and ends |
| **Never together** | What has never been together shares nothing | order and arrow |
| **Empty space** | In empty space, what does not touch *now* shares nothing, whatever else is known | H, D, G, T and 18b |

*(Pasts* uses the second sense as well, for the first moment.*)*

**Read as it stood, the sentence is false.** Two things that have been together and have parted can share two bits a light year apart. The pages of Sprint 3 knew this and said that the clause is "about the empty room". The law did not say so.

> **2c, new wording.** A ground must be settled, and it must be at hand: what does not touch **shares only what it has brought with it.**

**It covers all three.**
- *Never together:* they have nothing to bring. So they share nothing.
- *Empty space:* nothing is settled there but the room and the viewpoint (E). So nothing is there that could have brought anything. So what does not touch shares nothing.
- *Things that have parted* may share what they shared when they were together.

*In an exact small world* of six places the price of a cut is the number of links across it, plus the things that have been brought and whose other half is on the other side. Without such things, what does not touch shares nothing, whatever else is known. With them this is false, and the price goes with the content and not with the edge. **So row *D* needs (E), and now says so.** It had (E) already by way of H. No count changes.

*Two fine points.* A world that comes loose from a shrinking hole may take with it what it shared before. The new wording allows that, and the old one did not. Row *18b* does not lean on this: that no fact is lost to such a world comes from *kept* and (E) (Gemini, turn 24).

And let A share with C, and B with D, and let C and D meet. Then A and B still share nothing. But for one who knows how that meeting went, they do. That one has it from both, by way of C and D.

## 8. Where it can break

1. **That there are odds at all** is put in, by the meaning of "open".
2. **The countermodel in section 1** leans on 1a: a swinging that nobody can tell is not there.
3. **"One rule for all steps"** (section 4) is read out of 2a.
4. **Section 7 puts more weight on (E).** "Empty" now also means that nothing has been brought from afar. As before, *D* speaks of the links of space and leaves matter aside: in the vacuum we know, fields share a little over any distance.

## References
- M. E. Hellman, T. M. Cover, *Learning with Finite Memory*, Ann. Math. Statist. 41 (1970). *From a search summary*
- V. Vovk, A. Takemura, G. Shafer, *Defensive forecasting* (2005). *From memory*

Checks: `s5_t019_who_can_bet.py`, `s5_t021_hidden_words.py`, `s5_t023_what_touches.py`, `s5_t031_fresh_reader.py`, `s5_t033_second_reader.py`, `s5_t035_third_reader.py`, `s5_t037_fourth_reader.py`, `S2_EveryRun.agda`.
