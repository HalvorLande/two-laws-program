# Fewer sentences: what follows from what

**Frozen in turn 27.** **Sprint 2, version of turn 19, corrected in turn 21. Opus 5.6.**
- Theorems U, X and Z were attacked by Gemini in turn 20 and held.
- Sections 4 and 5 are withdrawn and cut.
- Section 7 has an old wording of the laws. The current one is in `1_chain.md`.

**The task.** Halvor wants no loose assumptions: everything should be part of the three laws (passed on by Gemini in turn 18). After turn 17 we had 13 loose sentences. This page asks which of them follow from the others, and which must stand in the laws.

**The result:**

| Of the 13 sentences | Which |
|---|---|
| Follow from others | Little by little. *(Turn 19 also said: whole is settled, contact. Both withdrawn)* |
| Become one sentence | O and E |
| Shrink to a smaller one | L |
| Must stand in the laws | The rest |

"Curved space looks like empty space in the small" was a 14th, left over from Sprint 1. It follows too, in a weak form.

## 1. One sentence for O, E and R

> **Nothing is preferred, and nothing is ruled out, without a ground.**

This is the old principle of sufficient reason. Paper 1 already asks for grounds in Law 2 (the Localizability Requirement).

**First half: nothing is preferred.** Applied to the odds, this is O. Applied to clear states, it is the first half of E: every clear state can be turned into any other. Applied to clear *pairs*, it is the second half of E.

**Why it should hold for pairs.** A clear pair says "one or the other", and nothing more. If two such pairs still differed in kind, the difference would have no ground.

**This is more than saying it about single states.** Gemini's square shows it. All four corners are alike. But two neighbours share a question to which both surely say yes, and two opposite corners do not. The script finds the same in all regular polygons: with an odd number of corners the clear pairs are alike, with an even number they are not. So E is not *proved* from the narrow O. **It is the same sentence, applied more widely.**

**Second half: nothing is ruled out.** This is R: what can be asked without contradiction can be asked. It does not follow from the first half. The body with ten dimensions from turn 1 leaves all alternatives alike, and still rules out consistent questions.

It also covers Gemini's point about theorem P. A question can be asked in the gentlest way, without an extra disturbance. To rule that out would need a ground.

## 2. Theorem U: what is left of "like can act on like"

L said three things about how one thing drives a change in another of its kind: it does not depend on how the two are described, it averages over mixtures, and complete indecision drives nothing.

**Theorem U.** Let two alike things be all there is. Then all three follow from "no outside", "open means open" and "nothing is preferred". What remains of L is one short sentence:

> **Two are enough.** Two alike things can make a difference to each other without a third.

**Proof.**
1. *Same however described.* There is nothing outside the pair to compare with. So turning both changes nothing about what they do to each other. *(Agda: `same-however-described`)*
2. *Averages.* A mixture is a coin toss about which state is there (F). To first order, the effect of a coin toss is the average of the effects.
3. *Indecision drives nothing.* Complete indecision is alike in all descriptions. So what it drives must be alike in all descriptions *(Agda: `indecision-is-fair`)*. The only candidate is one special turn, one way rather than the other. That would be preferred without a ground. ∎

**"Two are enough" is a real demand.** The script counts what a pair can do when it is alone:

| World | What two alike things alone can do |
|---|---|
| Real quantum theory, three and four levels | **Nothing at all** |
| Complex quantum theory, two and three levels | Exactly one thing: the exchange |

*Why.* What a pair does must look the same after both are turned. In real quantum theory only three things do: "nothing", "swap" and "project on the matching pair". All three are symmetric, but a change over time needs something antisymmetric. In complex quantum theory *i* times "swap" does it.

**So complex numbers are what it takes for two alike things, alone in the world, to have a history.** I have not seen it put this way, but it may be known.

## 3. Theorem X: "little by little" follows, and three dimensions come cheaper

**Theorem X.** Assume:
1. the smallest thing is one yes or no (BF1),
2. facing some way is elementary: every turn shows in the smallest thing,
3. nothing is preferred: turns reach all its clear states,
4. what turns come as near as you like to is also a turn (a finite viewpoint could not tell the difference).

Then the turns are exactly the rotations of an ordinary ball. There are turns as small as you like, and space has three dimensions.

**Proof.**
- *Which turns.* The clear states of the smallest thing form a sphere, and its reversible changes are the rotations of this sphere (BF1). By 2 the turns are among these. By 4 they form a closed group. There are only a few kinds: finitely many turns, turns about one axis (perhaps with flips), or all. By 3 only "all" will do. Finitely many turns always miss some states: the best one has 60 turns and misses by up to about 30 degrees (script).
- *Three dimensions.* Take a small displacement. Turns act on it, and by 3 they reach all its directions. The rotations of a ball can do this only for three dimensions. In four dimensions there is one more way, but there a full turn moves every displacement and does not show in the smallest thing. That is against 2. In one dimension the two directions are never linked, and in two dimensions such turns do nothing. ∎

**What is gained since turn 15.** Theorem K took for granted that turns are continuous and that space has some number of dimensions in which they act. Now both come out.

**The other moves.** Take one displacement. Turn it a little and undo the original. What is left is a small displacement. The same goes for a change of speed (script). And speed and place together give a shift in time. **So if there is one displacement and one change of speed, there are such moves as small as you like, in all directions.** That was "little by little".

**What is still used:** that finitely many numbers say which viewpoint one has. This is "a viewpoint is finite", used about its place and speed.

## 4 and 5. Withdrawn

Two claims stood here: that "the whole is settled" follows from "nothing outside", and that "at hand" follows from "nothing is preferred" (theorem Y). Both are wrong. See `9_withdrawn.md` and section 2 of `7_one_clause_at_a_time.md`.

## 6. Theorem Z: in the small, everything looks like empty space

Call the *loss* of a room how far it is from completely open: log D minus its entropy. Settling something always costs a loss.

**Theorem Z.** Let a room be made of *n* independent cells.
1. The losses of the cells add up to no more than the loss of the room.
2. In a cell with loss *d* no question can get odds that differ from those in empty space by more than √(*d*/2).

So on average the cells differ from empty space by at most √(loss / 2*n*).

**Proof.** 1 holds because the entropy of the whole is at most the sum of the entropies of its parts. 2 is Pinsker's inequality. *(Counting in Agda: `grounds-fade`)* ∎

**In plain words:** *a finite number of grounds, spread over ever more cells, becomes unnoticeable in most of them.* This is what "curved space looks like empty space in the small" says. It also says that the constants of nature are the same everywhere, since empty cells are alike.

**How many cells?** Rooms go with area. So a region of size *R* holds at most about (*R*/*r*)² independent cells of size *r*.

**Fields fade much faster.** A warm bath is at rest in one way only, so it is a ground for preferring a speed. The script measures how well one can notice it in a row of cells: each time the size is halved, the loss falls by a factor of about 16.

**What this does not give:**
- **The numbers are weak.** One kilogram in a room of one metre: the general bound says something only for cells below about 10⁻²³ metres.
- **It is about most cells, not every cell.** Someone can sit right next to a stone.
- **An ether can still be there.** If it is settled anew in every cell down to the very smallest, the loss grows as fast as the number of cells. It then uses up a fixed share of all room. We have no law against that. It would only mean that what we call empty is not empty.

## 7. A proposal for the three laws

Clauses that are new or sharper than in Paper 1 are in bold.

> **Law 0 (Appearance).** There is one whole, **and nothing outside it**. It appears only from within, to finite viewpoints. A viewpoint is **somewhere, at some moment, and faces some way, and it can move**. What is open to it is really open. **Two alike can make a difference to each other without a third.**
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same. What appears to different viewpoints must fit together.
>
> **Law 2 (Becoming).** **Nothing is preferred, and nothing is ruled out, without a ground.** Only what has been settled is a ground. What is settled stays settled.

**"Finite"** is used in two ways: finitely many questions settle what a viewpoint can know, and in a finite time only a finite part of the world can have reached it. **"Faces some way"** is meant as something elementary: it shows already in the smallest thing.

### Each clause is needed

For each clause there is a world without it, where a result fails:

| Clause | A world without it | What fails |
|---|---|---|
| Nothing outside | Massive particles on a fixed stage, without gravity | The rest cannot read the energy of a body |
| Finite: questions | Balls with endlessly many dimensions | Finite quantum theory |
| Finite: reach | Newton's world | A greatest speed |
| Faces some way | Points without spin in five dimensions | Three dimensions |
| Can move | Everything stays where it is (Carroll's world) | The light cone |
| Really open | A rule that fixes each step | Honest odds |
| Two are enough | Real quantum theory | Complex numbers |
| Fit together | Friends whose records never meet | One history |
| Nothing preferred | The square, or an ether | Quantum theory, the light cone |
| Nothing ruled out | The body with ten dimensions | Quantum theory |
| Stays settled | Four dimensions of space and no time | One time |

**A caution.** Each world shows that the *result* needs the clause. We have not checked that each world obeys *all* the other clauses at once. That would be the strict test of independence.

## 8. What the laws do not give

| Not given | Why |
|---|---|
| **The value of η,** so the size of the Planck length | It is a number with nothing to compare it to. Only ratios can have a ground |
| The value of dark energy, that is, the size of the room | The laws say finite, not how large |
| Which kinds of matter and forces there are, and their masses | Nothing so far points to them |
| **The rest of C2:** largest over snapshots, and islands | Needed only for old black holes, steps 17 to 19. Not tried yet |
| That finite viewpoints exist at all | It is what Law 0 says |

**On η:** if everything is measured in Planck lengths, η is not a free number. It says how we count. What is free is then how large everything else is compared to it. So this is one unknown ratio for each mass, and one for dark energy.

## 9. Where it can break

- **Section 1 is partly wording.** To put two sentences into one is only progress if the one sentence has a reason of its own. I think it has. But the two halves are independent, so honest counting gives two.
- **"Two are enough" may look chosen to fit.** Its philosophical ground is that nothing outside a pair is needed for something to happen in it. That is close to "no outside", but it does not follow from it.
- **Theorem U assumes that a pair is described as in ordinary quantum theory,** where the counting is done. Steps 1 to 3 hold more widely.
- **Theorem X, premise 4,** is an idealization. Without it the turns still come as near as you like to every rotation.
- **Section 4 needs quantum theory first.** That is fine, since BF1 does not use "the whole is settled" for quantum theory, only for "nothing is lost".
- **Theorem Z compares with completely open cells.** With the echo and the clock from turns 12 and 14 this holds only nearly.

## References
- T. Jacobson, [arXiv:1505.04753](https://arxiv.org/abs/1505.04753): small balls in empty space have the largest entropy, and gravity follows. Theorem Z is near this in spirit
- M. P. Müller, C. Ududec, [arXiv:1110.3516](https://arxiv.org/abs/1110.3516): the second half of E, called bit symmetry
- We searched for the statement about real quantum theory in section 2 and did not find it

All known to us from search summaries, not from reading the papers in full.
