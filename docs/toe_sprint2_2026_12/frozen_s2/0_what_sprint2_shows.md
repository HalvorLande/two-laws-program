# What Sprint 2 shows, and what it does not

**Frozen in turn 27, corrected in turn 29 (see the end of `9_withdrawn.md`). Opus 5.6, with five objections written by Gemini in the role of a hostile physicist.**

## In short

Sprint 1 rested on Law 0 and on 7 premises from physics that nobody could explain. It also left open why space has three dimensions. Sprint 2 asked if these 8 things follow from three laws that do not speak of physics. **With 12 conditions beside the laws, they do, at the level of a physics paper.** The laws alone give 10 of the 35 results. The other 25, among them all of gravity and relativity, also need conditions. Two of these are claims about our world that we cannot explain.

This is a reconstruction. We knew the answer and looked for the least that leads to it. It predicts nothing new.

## What it shows

1. **Quantum theory with complex numbers, and three dimensions of space,** follow from the clauses alone, if the clauses are read as we read them. No condition is needed.
2. **One clause does ten jobs.** "Nothing is preferred without a ground" gives equal odds, equal directions, equal speeds, the price per area, and why area must answer to matter. In Sprint 1 each of these was a premise or a part of one.
3. **Gravity now hangs together with the laws.** In Sprint 1 it did not use them at all.
4. **What each clause carries is known.** A script reads the chain and counts it.

## What it does not show

1. That the laws are true.
2. That another set of clauses would not do as well.
3. The strength of gravity, the size of dark energy, any mass, and which matter and forces exist.
4. That everything falls alike. A field that changes masses from place to place is allowed.
5. That there is a world where everything we assume holds at once.
6. That everything can be put into the laws. That was the wish. **12 conditions still stand beside them.**

## How solid the 35 results are

| Kind | Number | Which |
|---|---|---|
| The logic is fully machine-checked (Agda) | 3 | 2, 3, 19 |
| Rests on a published theorem, applied by us | 7 | odds, 1, P, Z, T, 9, 13 |
| Our own proof, at the level of a physics paper | 23 | U, C, X, moves, H, S, D, J, J2, M, G, 5, 6, 7, 7b, 8, 10, 11, 20, 15, 16, hole, 18 |
| Estimate | 2 | dark, 17 |

**No physicist from outside has checked any of this.** Agda also checks the bookkeeping in 11 of the other results. It never checks that the words mean what we say they mean.

---

## Answers to the five objections

### 1. "You translated physics axioms into plain English"

**Partly true.** Four clauses are close to physics: finite reach (0d), facing some way (0e), two are enough (0i), at hand (2c). We added 0e and 0i *because* the result failed without them. And the number of inputs did not go down: Sprint 1 had 8 premises (Law 0 among them) and 15 conditions, now there are 15 clauses and 12 conditions.

**What is left of the claim.** A translation gives back what was put in. None of the four says by itself what physics says. Finite reach allows worlds with a preferred speed. "At hand" allows a price that grows with volume. "Two are enough" is obeyed by things that can only trade places in one jump. The physics comes out only when several clauses act together. Complex numbers and the number three were not put in anywhere.

**So the fair word is reconstruction, not derivation from nothing.** Whether the clauses are more basic than the physics is a judgement. We think 2a, 2b, 1a and 1b are. For 0d and 0i we would not insist.

### 2. "The heavy lifting for gravity is done by three claims about our universe"

**True.** Without (E), that our vacuum is the state where nothing is settled, 25 of 35 results fall. Without (L), that the world has very different sizes, 25 fall too. Without (b), about small balls, 5 fall, among them the full equation of Einstein.

**(E) is also false in worlds where gravity holds,** namely those without dark energy or with a negative one. So our road to gravity is one road. It cannot be the reason for gravity in general. For the other worlds we have only theorem F, which offers three possibilities and gravity is one of them.

**What comes from the laws** is this: that the price of a cut goes with area, that it is the same everywhere, and that area *must* answer. Jacobson had to assume the first two in 1995. **What comes from the conditions** is that our world is of the kind where this applies.

### 3. "Your laws contradict each other"

**True, if they are taken exactly.** Finite viewpoints, equal speeds and one whole cannot all hold exactly. And we know of no world in which all clauses hold at once, not even nearly.

**What we can say:**
- "As far as a viewpoint can tell" can be made exact. Allow an error *e* in all odds. After *n* steps the error is at most *n* times *e*. So small errors do add up, but only one by one.
- For a laboratory of one metre, speeds can be changed by 60 steps of *e* before the size of the room shows. The fastest particle ever seen is at 27.
- The longest road through the chain has 17 arrows. **We have no bound on the error for the whole chain.** For Sprint 1's steps we looked at each and found none that makes a small error large. That is not a proof.

No complete theory of quantum gravity in a world like ours is known to anyone. That explains the gap. It does not close it.

### 4. "No new predictions, and endless freedom"

**True.** There is no number we predict that standard physics does not. The laws allow other forces, other masses, other families of particles. They do not explain why ours are as they are.

**What could count against us,** although mostly shared with standard physics: a true collapse in a sealed box, a signal faster than light, a fourth dimension of space for matter, lasting dark energy below −1, a charge that is not conserved. One more is closer to us: **if dark energy fades to nothing, (E) is false,** and our road to gravity is closed. That it changes, as there are hints of, would not be enough. That would not refute gravity, only our explanation of it.

**What the work is good for:** it shows what depends on what. It says for each piece of physics which simple demand would have to fail for it to fail. That is order, not discovery.

### 5. "Your checks only verify the wiring"

**True.** The script checks that every arrow has a source and that nothing is circular. Agda checks bookkeeping. Neither checks steps 5 to 20, which are the hardest physics. See the table above.

**Two regimes.** Theorem G needs a room of finite size. Steps 6, 8 and 10 need pieces that fly apart for ever. Both hold only nearly. For a laboratory of one metre the mismatch is at most about 10⁻²⁶. That this stays small through steps 6, 8 and 10 is argued, not proved. **The seam sits between G and step 6.**

**Old holes.** That the edge looks empty and that the whole is settled pull in opposite directions for an old hole. We say that no viewpoint sees both. That is a choice. We have not solved the firewall puzzle. It touches the last block only: hole, 17 and 18.

---

## What is worth doing next

1. Let a physicist who works on quantum gravity read theorem G, J2 and condition (b). If they fail, most of gravity goes with them.
2. Let someone who works on the foundations of quantum theory read theorem C. It may be new, or it may be known.
3. Prove (b), or show that it cannot be had.
