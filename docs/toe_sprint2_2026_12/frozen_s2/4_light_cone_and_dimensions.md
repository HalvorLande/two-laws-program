# The light cone, what a net cannot do, and three dimensions: the proofs

**Frozen in turn 27.** **Sprint 2, version of turn 15. Opus 5.6.**
- Sections 1 to 5 were attacked by Gemini in turn 14 and held. Four points are corrected or sharpened.
- Section 6 (three dimensions) was attacked by Gemini in turn 16 and held. Theorem L now says "at rest" instead of "with finitely many levels" *(corrected in turn 17)*.

The proofs about quantum theory are in `2_quantum_theory.md`, those about area and the answer of the net in `3_area.md`.

## 0. The premises, in words

- **O. Given what has been settled, nothing else is preferred** (turn 11). In empty space nothing is settled but the room and the viewpoint. So no place, no moment, no direction, no plane and no speed is preferred.
- **Little by little.** Any viewpoint can be turned into any other in small steps, and finitely many numbers say which one it is. *Exactly:* the changes of viewpoint form a connected, locally compact group. **This is an input.** It is close to what BF1 already asks of questions.
- **Motion.** Viewpoints can move relative to each other.
- **Before and after.** What is settled before is not settled after, and all viewpoints agree on which came first. *(Law 0: settling cannot be undone. Law 1: viewpoints cohere.)*
- **Finite reach.** In a finite time only a finite part of the world can have reached a viewpoint. *(Law 0: viewpoints are finite.)*

## 1. Theorem H: the light cone

**Theorem H.** Under these premises there is one speed *c*, the same for all viewpoints, such that what can come before an event is exactly its past light cone (up to the edge of the cone).

**Proof.** Let (t, x) be the time and the place of one event as seen from another *very close by*. So the argument also holds in de Sitter space (Gemini, turn 14). It is for two or more space dimensions. In one dimension light could have two different speeds, unless left and right are alike.

*Step 1: the changes are linear.* No place and no moment is preferred, so equal displacements stay equal. Continuous maps that do this are linear.

*Step 2: distance obeys Pythagoras.* The rotations around a viewpoint form a compact group that takes any direction to any other. Average any product of vectors over it. The result is unchanged by all rotations. So is the distance, and both have the same shape in every direction. So they agree up to a factor.

*Step 3: there is only one time.* Suppose that (0, x) could lie before. By a half turn (0, −x) could too. But that is the opposite, which lies after. **A second time would be a preferred direction.**

*Step 4: two numbers.* A small change of speed *v* must turn with *v*. Up to a rotation this leaves only

> x changes by *a* *v* t, and t changes by *b* (*v*·x).

In 2, 3, 4 and 5 dimensions a count gives exactly these two (script). In three dimensions there is one more without mirror symmetry, and it is a rotation.

*Step 5: four worlds.*

| *a*, *b* | World | What removes it |
|---|---|---|
| *a* = 0 | Nothing ever moves (Carroll) | Motion |
| *a*, *b* with opposite signs | Time turns into space (Euclid) | Before and after: half a turn takes the past moment (−1, 0) to (1, 0) |
| *a* ≠ 0, *b* = 0 | Every speed can be added (Newton) | Finite reach: (−1, 0) goes to (−1, x) for every x |
| ***a*, *b* with the same sign** | **Light cone, *c*² = *a*/*b*** | – |

*Step 6: the past is the cone.* A viewpoint has a past of its own: (−1, 0) lies before. All changes of viewpoint and all sums fill the inside of the past cone. Suppose that something outside the cone lay before. There is a viewpoint for which it is at the same moment. A half turn takes it to its opposite, which would lie before too. That is excluded. ∎

*(Logic in Agda: `S2_LightCone.agda`, `no-return` for steps 3, 5 and 6, `no-reach` for Newton's world.)*

**Each condition is needed.** Drop one, and exactly one more world comes in.

**This way of reasoning is old.** That the principle of relativity alone leaves only a few kinds of world was seen by Ignatowski in 1910, and Lévy-Leblond made the list. Ours are the grounds: O, "settling cannot be undone" and "viewpoints are finite". We put no speed in, and we do not mention light.

**Smoothness.** A connected, locally compact group acting on a space with finitely many dimensions is a smooth group (Hilbert's fifth problem, solved by Gleason, Montgomery and Zippin). So empty space is smooth. This uses "little by little", and does not explain it.

## 2. A regular net prefers directions, at every scale

**Theorem I, part 1.** In a net that repeats itself, with finitely many links in each cell, the price of a large flat cut cannot be the same in all directions.

**Proof.** The least number of links cut equals the greatest flow through the cut (max-flow min-cut). Averaged over cells, the possible flows form a polytope. The price in direction *n* is the largest value of *n*·flow on this polytope. So it is linear in *n* over small ranges of direction. On a sphere no linear function is constant over an open range, in two or more dimensions. ∎

| Net | Dearest / cheapest direction |
|---|---|
| Square | 1.41 |
| Triangles, honeycomb | 1.15 |
| Cubes, diamond | 1.73 |
| Close packing | 1.29 |

**Long waves do not help.** On the cubic net the speed of long waves becomes the same in all directions. The price of a cut does not. Since the price fixes the strength of gravity, gravity would depend on direction.

**Random links do help.** With links in random directions the spread falls like 1/√(number of links).

## 3. No net with finitely many links can leave all speeds alike

**Theorem I, part 2.** Let each event have finitely many links on average, with any odds one likes. In a world with a light cone, these odds cannot be the same for all viewpoints.

**Proof for links in time.** The speeds have room for endlessly many separate ranges, all alike by a change of viewpoint. Each holds the same share of the links. Finitely many links cannot be shared equally among endlessly many ranges, unless each share is zero. *(Agda: `no-share`.)*

**Proof for any links.** Take a boost along *e*, again and again. It stretches every displacement without limit, except those at right angles to *e* and to time. Odds that do not change under it can only sit on these (Poincaré recurrence). This holds for every *e* and every viewpoint. Only the displacement zero is left. ∎

**One can see it directly.** Add up all links in time at one event. The sum points somewhere in time, and this is a preferred speed. Directions in space can balance to nothing. Speeds never can.

**Theorem D does not need a net.** Contact can be stated for smooth regions: S(A) + S(B) = S(A ∪ B) + S(A ∩ B), if what A has alone and what B has alone do not touch. Volume and area both obey it, and "the whole is settled" removes the volume (Gemini, turn 14).

**This also holds for nets in superposition,** since the average number of links in a range of speeds is all that is used. **Events strewn at random** prefer no speed. But then each has endlessly many near neighbours. Bombelli, Henson and Sorkin proved this in 2006.

**What follows.** A net of places as a thing in the world breaks O: its middle speed would be settled without a ground. **So there is no net of the world. There is only the account that a viewpoint makes of a cut.** Theorem D and theorem G need no more than that.

## 4. The price is a multiple of the area

**Theorem J.** Let the price of a flat cut be finite, additive over separate pieces, and the same for pieces of the same shape. Then it is a constant times the area.

**Proof.** Cut a square with side 1 into *n*^(d−1) equal squares. Each costs the same share. So the price of a square with rational side is η × its area, and larger pieces do not cost less, so this holds for all sides. Any piece can be filled with small squares. ∎

- **"The same for the same shape" is O** on a flat cut.
- **"Additive" is contact** (theorem D).
- A flat cut looks the same to all viewpoints that move at right angles to it. So its price cannot depend on the speed of anything that crosses it. **Only the place on the cut is left to count, and that is area.**

This explains what the version of turn 11 left open: why links form an area. It holds for flat cuts. Bent cuts are flat in the small.

## 5. A finite room can be turned but not boosted

**Lemma.** In a room with finitely many alternatives every reversible action of the boosts is trivial.

**Proof.** Among the changes of viewpoint there are always two with *i*[K, N] = N: a boost K stretches N. In a finite room take the trace of N² = N·*i*[K, N]. It is zero, since the trace does not care about order. N is Hermitian, so N = 0. The boosts and rotations form a simple group, so then all of them do nothing. ∎

Rotations do fit in a finite room. **So directions can be changed within one viewpoint. To change speed is to go to another viewpoint.**

**This is a problem for O.** Goheer, Kleban and Susskind showed in 2002 that three things cannot hold together exactly:
1. each viewpoint has finite room,
2. all viewpoints are exactly alike,
3. there is one common description of several viewpoints.

We need 1 for theorem G and 2 for theorem H. **So 3 must go, or 1 and 2 hold only nearly.** Step 19 of the frozen chain already says that in a closed world facts exist only for a viewpoint. That fits giving up 3. But it is a choice, not a proof.

**It is not quite enough** (Gemini, turn 14). A single viewpoint with room D is never rid of a small echo: on average over long times it is at least 1/D². Exact de Sitter symmetry wants it to die out. So all equalities between viewpoints can hold only up to corrections of this size. For a room as large as ours that is far beyond any measurement. The claim of turn 11 that dark energy never fades assumed that 1 holds exactly. It should be read with this in mind.

## 6. Theorem K: three dimensions

BF1 gives quantum theory. In it the smallest thing is one yes or no, and its clear states form a sphere. So far this sphere has nothing to do with space.

### The premises

- **One yes or no.** The smallest thing has two levels. *(BF1)*
- **Turning shows in the smallest thing.** If the viewpoint turns, this makes a difference to a single smallest thing at rest, whichever way it turns. **This is the new input.**
- **O.** No clear state of the smallest thing is preferred in empty space. *Exactly:* any clear state can be reached from any other by turning.

### The theorem

**Theorem K.** Then space has exactly three dimensions.

**Proof.** In *d* dimensions there are *d*(*d* − 1)/2 independent turns. A thing with two levels has three independent reversible changes. Every turn makes a difference, so *d*(*d* − 1)/2 is at most 3. All clear states can be reached, so nothing less than all three will do. Hence *d*(*d* − 1)/2 = 3, and *d* = 3. ∎ *(Counting in Agda: `three`.)*

**What each premise removes:**

| Dimensions | What goes wrong |
|---|---|
| 1 | There are no turns |
| 2 | One turn. It never leads from the pole of the sphere to its equator, so the pole is preferred |
| **3** | **Fits** |
| 4 | Three of the six turns do nothing to such a thing. One needs a second, mirrored kind |
| 5 and 6 | All clear states can be reached, but the smallest thing that turns has four levels, not two |
| 7 and more | At least eight levels, and turns do not reach all clear states |

### As a bonus: the smallest thing faces one way

In three dimensions each clear state of the smallest thing belongs to one direction. Which way it faces is all there is to it.

**Theorem L.** Call a clear state a *pointer* if all turns about a direction leave it alone, and it differs from the state that faces the opposite way. Among elementary things at rest, pointers exist in three dimensions only.

"At rest" is needed. A *moving* point without spin faces the way it moves, in any number of dimensions. Elementary things at rest always have finitely many levels, so this need not be asked for (Gemini, turn 16).

**Proof.**
- *d* = 2: elementary things have one level. All directions give the same state.
- *d* = 3: spin states along a direction are pointers, for every spin above zero.
- *d* ≥ 4: the turns about a direction are made of turns of the form *a b a*⁻¹ *b*⁻¹. So they can give a state no sign or phase. The pointer would be left alone exactly. An elementary thing has at most one such state (a known theorem on spheres). Turn the direction round: the new state is left alone too. So it is the same state. ∎ *(Agda: `no-sign`, `same-both-ways`.)*

So here one need not ask for the *smallest* thing. Any elementary thing will do.

**The same without quantum theory.** For directions to be the whole room of states of something, the sphere of directions needs an oriented area that turns leave alone. Only the ordinary sphere has one.

### Like acts on like gives directions

Two smallest things have only one way to act on each other that prefers nothing: the exchange. Many alike things that face one way then turn another one about that way (script: the error falls from 0.22 to 0.013 for 4 to 64 things). So a direction can be *made* of many smallest things. Dakić and Brukner showed this in 2013. It is principle L from BF1 together with O.

### Can the new input be derived? No

**Countermodel.** Take a world in five dimensions where all things are points without spin. O, L, Law 0 and quantum theory can hold. A direction exists only as a relation between places. Then turning does not show in any single smallest thing. So **the laws as they stand do not fix the number of dimensions.**

**Ways to point in other dimensions,** and what they cost:
- **Two different kinds together,** one that does not turn and one that does. This works with *d* + 1 levels in any dimension. But it does not last. Unless both have exactly the same energy, the pointer turns over by itself.
- **Many things together.** Large bodies can point in any dimension, for a long time.
- **Half a pointer.** In five dimensions an elementary thing can answer "this way or that way". Then one more yes or no stays open.

**What the input says in plain words:** *which way one faces is something elementary, and not only a relation between many things.* Law 0 could be sharpened to say so: "a viewpoint is somewhere, at some moment, and faces some way". In nature it is true: all known matter is made of things with spin one half.

## 7. What is left of V1

| Part of V1 | Status |
|---|---|
| Squares of distances add up | From O for directions |
| Exactly one time, with a minus sign | From O, before and after, finite reach |
| One top speed for all influence | Same |
| Smooth | From "little by little" |
| Empty space has finitely many dimensions and no gaps | **Input** ("little by little") |
| Curved space looks like empty space in the small | **Input.** The usual equivalence principle |
| Something really travels at the top speed, in every direction | See theorem T in `5_two_sides.md` |
| Viewpoints can move | **Input,** hardly in doubt |
| Three dimensions | From BF1, O and one new **input:** turning shows in the smallest thing |

## 8. Where it can break

- **"Finite reach" is close to what we want.** It forbids endless speed, but it does not say that there is one greatest speed for all. That comes from O. **Finite room does not give it:** a viewpoint could feel the sum of endlessly many things without telling them apart (Gemini, turn 14).
- **"No speed is preferred" in empty space is part of the reading "nothing is settled but the room and the viewpoint".** A world with an ether at rest breaks no law. It has one more thing settled.
- **"No plane is preferred" is probably not needed.** In four dimensions there is a smaller group that treats all directions alike, but not all planes. As soon as boosts have an effect on time, they generate the missing turns (Gemini, turn 14). Not checked in other dimensions.
- **Section 1 is about flat space.** With finite room, empty space is de Sitter space. The argument then holds in the small.
- **Section 3 says nothing about nets that have a preferred speed so small in effect that nobody has noticed.** It says that they need a ground, and we have none.

## References
- M. P. Müller, Ll. Masanes, [arXiv:1206.0630](https://arxiv.org/abs/1206.0630): three dimensions and quantum theory from the smallest carriers of direction. **The closest forerunner of theorem K.** They start without quantum theory
- B. Dakić, Č. Brukner, [arXiv:1307.3984](https://arxiv.org/abs/1307.3984): directions as many alike things, and pairwise action leaves only three dimensions
- J.-M. Lévy-Leblond (1976), *One more derivation of the Lorentz transformation*, American Journal of Physics 44, 271. H. Bacry and J.-M. Lévy-Leblond (1968), *Possible kinematics*, Journal of Mathematical Physics 9, 1605
- L. Bombelli, J. Henson, R. Sorkin, [arXiv:gr-qc/0605006](https://arxiv.org/abs/gr-qc/0605006): strewn events prefer no speed, and no net with finitely many links can be read off from them
- N. Goheer, M. Kleban, L. Susskind, [arXiv:hep-th/0212209](https://arxiv.org/abs/hep-th/0212209): finite entropy and exact de Sitter symmetry exclude each other
- J. Tits, H. Freudenthal and H. C. Wang (1950s) on the Helmholtz-Lie problem: which spaces have no preferred place or direction. Overview of later work in [arXiv:2501.03382](https://arxiv.org/abs/2501.03382)
