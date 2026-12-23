# One clause at a time, and old black holes: the proofs

**Frozen in turn 27.** **Sprint 2, version of turn 21. Opus 5.6.** **Attacked by Gemini in turn 22.** Two of my claims were wrong and are corrected here: that a bag inside a hole breaks the laws (section 5), and that one clause of Law 1 is not needed (section 4). Two conditions are added (sections 3 and 5). The rest held.

The wording of the laws in section 1 is that of turn 21. The final one is in `1_chain.md`. This page replaces sections 4, 5 and 7 of `6_fewer_sentences.md`.

## 1. The three laws, corrected

Changes since turn 19 are in bold.

> **Law 0 (Appearance).** There is one **settled** whole, and nothing outside it. It appears only from within, to finite viewpoints. A viewpoint is somewhere, at some moment, and faces some way, and it can move. What is open to it is really open. Two alike can change each other, **little by little,** without a third.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same. What appears to different viewpoints must fit together.
>
> **Law 2 (Becoming).** Nothing is preferred, and nothing is ruled out, without a ground. **A ground must be settled, and it must be at hand: what does not touch shares nothing.** What is settled stays settled.

**Three corrections:**
1. **"Settled" is back** (Gemini, turn 20). A whole that is completely open looks the same from every viewpoint, and nothing is outside it. So "settled" does not follow.
2. **"At hand" is back.** I claimed that contact follows for links. It does not, see section 2.
3. **"Little by little" is needed for pairs,** see section 4.

So of the 13 sentences only one still follows from the others: "little by little" for viewpoints (theorem X).

## 2. Contact does not follow

Gemini found that theorem Y proves too much: it would make neighbours share nothing as well. **The trouble goes deeper. Theorem Y also fails for regions that do not touch.**

**Countermodel.** Take a settled whole with ten places, in a state drawn at random. In the script:
- Every place is completely open, and so is every two places together, neighbours or not. Nothing is preferred.
- The entropy of a region is that of the rest. So the whole is settled.
- Still the entropy grows with the *volume* of a region, up to one half.
- As soon as enough is known about the rest, two places share about one bit.

So "nothing is preferred" gives "they share nothing" only as long as nothing else is known. Contact says: *whatever else is known.* That is a clause of its own.

**This also touches the net-free chain of turn 20.** There "the whole is settled" was to remove the volume term. In the countermodel the whole is settled, and there is a volume term. The settled whole does it only *together with contact*.

**The net can still go.** With contact as a clause, the chain is: contact makes the price add up, the settled whole removes the volume term, and theorem J makes it a multiple of the area. No links are needed. **So there is no assumption about structure left.** Paper 1 already has the thought: grounds must lie in "the immediate structural relations".

## 3. Can all clauses hold at once?

**Exactly: no.** In a finite room no change of speed can stretch all sizes alike, because the sum of all sizes cannot change (turn 13). So these cannot all hold exactly:
- viewpoints are finite,
- they can move,
- nothing is preferred, so all speeds are alike,
- there is one whole.

**As far as a finite viewpoint can tell: yes.** In the script a room has 200 steps of size. A viewpoint in the middle is stretched step by step. Until it comes near the edge of the room, the error is about 10⁻¹⁶.

**So the laws need Law 1 to be free of contradiction.** "Alike" has to mean "no viewpoint can tell them apart". That is what Law 1 says. This is a second task for Law 1, and an important one.

**It takes a large room** (Gemini, turn 22). With only 8 steps of size, two changes of speed already give an error of 0.26. So the room must be much larger than the experiment, and the experiment much larger than the blur. The laws do not explain why the world has such different sizes.

**One thing to be careful about.** "Cannot be told apart" does not carry over from step to step. Many small changes that nobody notices can add up to one that everybody notices. That is what happens at the edge of the room.

## 4. Breaking one clause at a time

A strict test: a world must break **one** clause and keep **all the others**. I have sorted the clauses in three groups. The script builds each world and checks every clause in the group.

**One thing**

| World | Breaks only |
|---|---|
| Complex quantum theory | nothing |
| One yes or no beside a label | nothing preferred |
| Ten dimensions, some questions banned | nothing ruled out |
| Real quantum theory | two are enough |
| Quantum theory with endlessly many levels (not in the script) | finite: questions |

**Places, moments and speeds**

| World | Breaks only |
|---|---|
| Light cone, three dimensions, spin | nothing |
| Newton's world | finite: reach |
| Carroll's world | can move |
| Points without spin in five dimensions | faces some way |
| An ether | nothing preferred |
| Time that runs in a circle | stays settled |

**The whole**

| World | Breaks only |
|---|---|
| Neighbours in pairs that prefer no direction | nothing |
| Nothing settled at all | settled |
| Pairs that point somewhere | nothing outside |
| Only one alternative | really open |
| Loaded pairs | nothing preferred |
| Pairs with places far away | at hand |

**So within each group no clause follows from the others.** What is not shown is a world for *all* clauses in all groups at once. That would be a complete theory of nature.

**"Little by little" for pairs.** A pentagon has five clear states. All are alike, and all clear pairs are alike. Two pentagons can trade places, which is a change that needs no third. But they can only do it in one jump. So "two are enough" without "little by little" does not give quantum theory.

### "Must fit together" is needed too

I first claimed that this clause follows from "one whole". **That was wrong** (Gemini, turn 22). My lemma `fits-by-itself` assumes that two accounts of the same whole agree on what both can read. That *is* the clause. Without it there is a countermodel: one settled whole, and two viewpoints of which one always reports the opposite of the other.

What is left is a division of labour. "One whole" says that there is something for the accounts to be about. "Fit together" says that they are true to it. Neither gives the other: three things can be described two by two in ways that fit, with no whole behind them (script).

**And the first half of Law 1 has no countermodel at all.** A world that broke it would differ from ours in a way nobody can notice. It is a rule for how to read the other laws.

## 5. Old black holes without C2

C2 said how open one side of a cut really is: take the smallest price on each snapshot, islands included, and then the largest of these. It was used in four steps:

| Step | What it needs | Where that comes from now |
|---|---|---|
| 5, gravity | The price of a cut's own edge | "Nothing is preferred" (turn 11) |
| 17, neutral means neutral | A small hole has few ways to be | The hole theorem, with the old condition (u) |
| 18, old holes postpone facts | The radiation is not more open than the hole has ways left | The hole theorem and "settled whole" |
| 19, closed worlds | A closed world as a whole is settled | "Settled whole", directly |

**The hole theorem.** Assume, for a viewpoint that stays outside:
1. *Near its edge a hole looks like empty space.* So it gives off heat, at the temperature that belongs to its size.
2. *Nothing is preferred.* So the odds of giving off a quantum and of taking it back are as the numbers of ways afterwards and before.
3. *The law for heat and area of holes,* as large as they are. Step 7 gives it only for weak gravity (Gemini, turn 22). The full equation gives it for all: arrow 7b in `1_chain.md`.

Then the logarithm of the number of ways of the hole is η × area, up to a constant.

**Proof.** By 1, giving off the energy *E* is rarer than taking it up by the factor e^(−*E*/*T*). By 2 this factor is the ratio of the numbers of ways. So log(ways) falls by *E*/*T*. By 3, *E*/*T* is η × the loss of area. Add up over any chain of exchanges *(Agda: `ways-follow-price`)*. ∎

**A test that could have failed.** For a charged hole there are many roads from one hole to another, through different masses and charges. The number of ways can only depend on where one ends. The script tries four random roads. All give the area. With the temperature of an uncharged hole the roads disagree.

**What follows for old holes.** The whole is settled. So the radiation is exactly as open as all the rest. The rest is the hole and what lies between. So

> openness of the radiation ≤ η × area of the hole + a constant + what lies between.

*(Agda: `old-hole`)* As the hole shrinks, this goes down. The facts come back. This is the content of step 18, and it needs neither snapshots nor islands.

**So C2 is no longer a premise,** if (u) holds. The full formula with snapshots and islands is *not* derived. It is just not needed.

### Where the hole theorem can break

- **Hidden ways.** Picture a hole with a large bag inside, holding many more alternatives than its edge can. From outside one sees only the ways that take part in the exchange. I first said that this breaks "nothing is preferred". **That was wrong** (Gemini, turn 22). Let all ways be alike, those of the bag too. The bag then multiplies every count by the same number, and that number drops out of all odds. So the bag is the constant in the theorem, and it obeys all three laws. Only condition (u) removes it: a hole that shrinks away leaves nothing with many hidden ways. **This is a claim about the world, and the weakest link.**
- **"Looks like empty space near the edge" is disputed for old holes.** The quantum that comes out must belong with the earlier radiation (settled whole), and also with its partner inside (empty space). It cannot do both. This is the known firewall puzzle. Our answer is the one from section 3: no viewpoint sees both. That is a choice, not a proof.
- **The constant** can be found only if the rule holds down to the smallest holes. That is the old condition (u).
- **For someone falling in,** the count may be different. Bousso and Penington found that a region in a world with gravity can have two different answers, one largest and one smallest.

## 6. What we now assume, all of it

| | Clauses | Of which new or sharper than in Paper 1 |
|---|---|---|
| Law 0 | One settled whole. Nothing outside. Finite: questions and reach. Somewhere, at some moment, facing some way. Can move. Really open. Two are enough, little by little | Settled, nothing outside, finite, facing, can move, two are enough |
| Law 1 | The same if nobody can tell. Fits together | The first |
| Law 2 | Nothing preferred. Nothing ruled out. Grounds at hand. Stays settled | Nothing preferred, nothing ruled out, at hand |

**Outside the laws there are only numbers and kinds:** the value of η, dark energy, masses, and which matter and forces there are.

**Conditions we still use** (small effects, the vacuum, that a hole behaves the same down to small sizes) are about *when* the results are good approximations. They are listed in the frozen chain.

## References
- D. Page (1993): a small part of a random settled whole is almost completely open
- R. Bousso, G. Penington, [arXiv:2208.04993](https://arxiv.org/abs/2208.04993) and [arXiv:2302.07892](https://arxiv.org/abs/2302.07892): how open a region is in a world with gravity, and that there can be two answers
- Chakravarty and others, [arXiv:2010.03575](https://arxiv.org/abs/2010.03575): bags inside holes, and why their alternatives may be counted too often
- N. Goheer, M. Kleban, L. Susskind, [arXiv:hep-th/0212209](https://arxiv.org/abs/hep-th/0212209): the clash in section 3
- The step from heat to number of ways is an old argument for the entropy of black holes. It is not ours

The papers with links are known to us from search summaries, not from reading them in full. Page's result is from memory.
