# "Nothing is preferred", said once: the proofs

**Frozen in turn 27.** **Sprint 2, version of turn 27. Opus 5.6.** Attacked by Gemini in turn 26. The form held. The list of what counts as a preference was too short for viewpoints, and is longer now (section 4).

Ten arrows of the chain use the clause "nothing is preferred without a ground". The question was whether it is one principle, or several under one name. Gemini found the place where it might split (turn 24): *everything has the same standing* on the one hand, *anything can be turned into anything else* on the other.

## 1. The exact form

**Words.**
- A *choice* is a list of open alternatives that one question can tell apart for sure.
- A *situation* is a viewpoint (where, when, facing which way, moving how), or a choice that is open to it, together with what is settled at hand.
- A *move* turns one situation into another and can be undone. It keeps what is settled, and it keeps **the odds, what can be reached, and what can be told apart.** Between viewpoints it also keeps **what comes next, and how likely.**

> **2a.** Take two viewpoints, or two choices with equally many alternatives. If nothing settled and at hand tells them apart, then a move turns one into the other, alternative by alternative.

## 2. The two halves are one sentence

**Theorem.** For any two situations *x* and *y* these say the same:
1. A move turns *x* into *y*.
2. Every property that moves keep is had by *y* if *x* has it.

**Proof.** From 1 to 2: that is what "keep" means. From 2 to 1: "can be reached from *x* by a move" is itself such a property. *x* has it, so *y* has it. ∎ *(Agda: `joined-is-same`, `same-is-joined`)*

So "no property prefers *x* over *y*" and "*x* can be turned into *y*" are one demand. This is Leibniz's old principle: two things that agree in everything are not two kinds of thing.

**The word "every" does the work.** A short list of properties is not enough. In the script 49 cells have the same number of neighbours, and any two neighbours have the same number in common, as do any two that are not neighbours. Still there is no move between some of them. Three or four cells together tell them apart.

**The square** (Gemini's example) has only one state in its middle, so *that* property prefers nothing. But neighbours and opposite corners can be told apart in different ways. So the square breaks the sentence. The two halves seemed to come apart only because one property was checked in the first half and all of them in the second.

**One at a time is enough.** Suppose the next alternative can always be exchanged while the earlier ones stay. Then any two choices of equal length can be turned into each other *(Agda: `step-by-step`)*. The same goes for viewpoints: first the place, then the direction, then the speed.

## 3. The ten uses

| Arrow | What is alike | What it uses | What else it needs |
|---|---|---|---|
| odds | The same situation, met twice | Same odds | |
| U | What an undecided thing may do to another | Same reach | 0b |
| C | Choices with one and with two alternatives | **A move** | 2b: the move can really be made |
| X | Directions, seen in the smallest thing | **A move** | 0e: turning shows |
| H | Places, directions, speeds | **A move** | 0f: one can move |
| J | Pieces of a cut with the same shape | Same odds | |
| J2 | Cells of a cut that nothing touches | Same odds | 2c: only what is at hand counts |
| Z | Alternatives in an empty cell | Same odds | |
| G | All alternatives of an empty room | Same odds | (E) |
| hole | All ways with the same energy | Same odds | |

The price of a cut counts openness. That depends on odds only, so J and J2 need no word about prices.

**Three helpers were hidden in the clause.** They are now where they belong:
- *That a move can really be made* is not 2a. A die that nobody can turn is fair too. It is "nothing is ruled out" (2b) for changes, and "can move" (0f) for viewpoints.
- *That only the neighbourhood counts* is "at hand" (2c). J2 needs it. When there is a stone somewhere, hardly any move of the whole world joins two cells: seven kinds of cells in a ring of twelve. Moves of neighbourhoods join all cells that do not touch the stone.
- *That a ground counts.* With the energy settled, choices at the same energy are still alike. Choices at different energies are not (script).

## 4. What counts as a preference

**This is the real choice in 2a.** The list is: odds, what can be reached, what can be told apart. For viewpoints, what comes next is on it too.

**Too short a list gives too little.** Each of the three can go wrong alone, with the other two in order (script):

| World | Prefers by |
|---|---|
| A fair die | nothing |
| The square | what can be told apart |
| A die that gets stuck | what can be reached |
| A loaded die | odds |

**Too long a list forbids gravity.** Suppose that moves must also respect how a viewpoint groups the alternatives into "I see a stone" and "I see none". Then all groups would have equally many alternatives *(Agda: `too-strict`)*. The number of hidden ways would not depend on the matter. No cut could answer, and there would be no gravity. In the script only 4 of 11 ways to group six alternatives survive: those with equal groups.

**Why the middle is not picked to fit:**
- The sentence speaks of single alternatives, and of choices with equally many of them. "I see a stone" is not one alternative. It is a group of many. Groups of different size have a different number of alternatives, so the sentence says nothing about them.
- The three things on the list are those that Law 0 speaks of: what is open (odds), questions (told apart), moving and finite reach (reached).

> **To be different is not to be preferred.**

### What comes next (Gemini, turn 26)

Gemini found two worlds that pass the first three items and are loaded all the same: a ring of four places with fast and slow links, and a ring of three where one way round is eight times as likely as the other. In both, all places have the same odds in the long run, and all can be reached.

**Gemini is right, for viewpoints.** Someone who sits in the first ring sees a fast link on one side and a slow one on the other. So their two directions differ without a ground. Theorem H had used this all along: "the same speed in all directions" is about what comes next. **Now it is said.**

**For alternatives it would be too much.** Gemini proposed to put it on the list for everything. Then nothing could ever happen:

*Lemma.* Suppose that, for every two clear alternatives *x* and *y*, the odds of finding *y* after *x* are the same. Then the law of motion does nothing. *Proof.* Every law of motion in quantum theory has a clear state *x* that stays as it is. For this *x* the odds are zero. So they are zero for all pairs, and every clear state stays as it is. ∎

It would also forbid what two alike things do to each other (0i), and it would forbid near and far. In the script two alike things trade places: one clear state of the pair stays, and another moves.

**Why the difference has a reason.** What follows after an alternative belongs to what that alternative *is*. A thing with fast and slow links between its states is not loaded. Molecules are like that. What comes next *for a viewpoint* is how the world treats it.

**Left and right.** Should a world without grounds look the same in a mirror? Ours does not: the weak force tells left from right. The sentence does not ask for it. In three dimensions no turn and no change of speed makes a viewpoint its own mirror image (script). So a viewpoint and its mirror image are not two viewpoints of one world. On a ring it is different, since there the two ways round *are* the two directions.

*One reading of this, to be taken with care:* a heavy thing is not less favoured than a light one. It leaves fewer ways for the rest. By theorem G that is what its energy *is*.

## 5. Verdict

**One principle, not two.** It has one form and one meaning in all ten places. But:
1. **It speaks of two kinds of things,** viewpoints and what is open to them. A world can obey it for one and break it for the other: quantum theory with an ether, or a loaded die in relativity.
2. **One has to say what counts as a preference.** Our list has reasons, but it is a list, and it is not the same for the two kinds of things. This is the least satisfying point.
3. **It is a "for all" sentence.** Each instance is a claim of its own that could be false. That is no weakness. It is what makes the sentence strong.

**It does not give quantum theory alone.** A fair die obeys it. So do quantum theory with real numbers or with quaternions, and balls of any dimension. A theorem by Barnum and Hilgert comes close to saying that this is about all there is. Complex numbers come from "two are enough", and the die goes because it cannot change little by little.

## 6. Where it can break

- **The list in section 4.** It was too short once. It may be so again. And someone could argue for another one, with "how many ways are left" on it. Then the chain ends before gravity.
- **"Told apart for sure".** The sentence is about clear alternatives. Quantum theory also has pairs that overlap. They are alike if the overlap is the same, but we do not ask for that.
- **For viewpoints it holds only as far as one can tell** (turn 21).
- **Theorem C uses choices with one and two alternatives only.** The sentence asks for any number. That is more than we need.

## References
- H. Barnum, J. Hilgert, [arXiv:1904.03753](https://arxiv.org/abs/1904.03753): bodies where all choices of equal length are alike (known to us from a search summary)
- The "one at a time" step is well known from the study of highly symmetric structures (Fraïssé). From memory
