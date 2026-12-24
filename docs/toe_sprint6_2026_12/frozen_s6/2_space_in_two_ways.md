# Space in two ways at once

**Sprint 6. Frozen in turn 31. Opus 5.6.** From turns 1, 3, 5 and 7, attacked by Gemini in turns 2, 4, 6 and 8. No outside physicist has checked it.

**The question.** A mass can be at two places at once. Its gravity bends space. *Is space then bent in two ways at once, or does it follow some mean, or does the mass have to choose?* This is where quantum theory and gravity are said to clash.

**The answer in short.** Space is bent in two ways at once. Whatever answers to something open gets open itself. And each way of space has its own places, its own light cone and its own order of events. **We find no clash, as long as gravity is weak.** And the edge of the room does not give a mass away.

*Names in italics, and codes like 7b or 16, are rows of* `1_chain.md`.

## 1. What answers gets open

> **Theorem (answer).** A go-between M has a list of places where it can be. M and a thing Q take a step together in which nothing is lost. If it is settled after the step at which place M is, for every settled start of M and every state of Q, then where M ends does not depend on Q.

*Proof.* Suppose M ends at one place for the state *a* of Q, and at another for *b*. By C, Q can also be open between *a* and *b*, and the step takes both along. Then M is open. ∎ *(Agda `S6_GoBetween: no-answer, answer-opens`)*

**So what is always settled can push, but it cannot be pushed.** Space is pushed: area answers to energy (G). So space is not always settled.

*What if something is lost?* By row *1* nothing is. But M may stay settled because somebody else keeps a copy.

> **Theorem (the price of a settled answer).** Let *p* and *q* be the odds for where M ends, when Q is at *a* or at *b*. Then at most Σ√(*pq*) is left of the superposition of *a* and *b*.

*Proof.* Count the copies in. Then nothing is lost, and the two branches overlap by at most Σ√(*pq*). ∎ If M tells *a* from *b* for sure, nothing is left.

Row *answer* rests on C and *1*, and on no condition.

## 2. Gravity entangles two masses

> **Theorem (pair).** Two masses that meet only through gravity can get entangled, if nobody else has a copy of where they are.

*Proof.* B falls differently for the two places of A (7b). Nothing is lost (*1*). Without a copy the change is Σ |*a*⟩⟨*a*| ⊗ *U*ₐ. The two *U*ₐ differ by more than a phase, so some state of B ends in two different ways, and A and B are entangled. That nobody has a copy is row 16, empty space makes no extra noise, and section 3: the edge of the room has none, either (*both*). ∎

*Once nobody has a copy, Newton's law and "nothing is lost" are enough.* **And why does this say something about space?** A and B do not touch. By 2c and H something must carry the influence, no faster than light. By section 1 that something is open.

**How well must one shield the masses?** Gravity turns the two against each other by φ. Each one is blurred by all else: what is left of its superposition is e^(−A) and e^(−B).

> If each has a blur of its own, the two are entangled exactly if **sinh A × sinh B < sin²(φ/2).**

*Proof.* Turn one half over (Peres and Horodecki; exact for two times two). The matrix splits in two blocks, and the lower eigenvalue is below zero exactly under this condition. ∎

**The least blur that a settled space must make.** A go-between that remembers can blur both masses together, and needs less than that (Gemini, turn 2). So here is a bound for all of them. Let *a* and *b* be what is left of the two superpositions, and ±*x* and ±*y* the turns that each mass gets from the two places of the other. *(So* x *is half the difference, and φ above is 2*x*.)* Then for any settled go-between

> |*a* + *b* e^(i(*x* − *y*))| + |*a* − *b* e^(i(*x* + *y*))| ≤ 2.

*Proof.* Turn both masses over with half odds; that changes none of the four numbers. Let *c* be what is left when both places differ, in the mean. The state has no negative odds, so 1 + *c* is at least the first term. A settled go-between never entangles, so the state with one half turned over has none either, and 1 − *c* is at least the second term. Add. ∎

*If both masses pull alike and are blurred alike,* it says: blur ≥ ln(1 + |sin(φ/2)|).

| Two masses of 10⁻¹⁴ kg, each at two places 0.25 mm apart, 0.2 mm between them, for 2.5 s | |
|---|---|
| Turn φ | 0.31 |
| Least blur of each, if space is always settled | 0.145 |
| Blur that our chain cannot avoid, from gravity and the edge of the room | 10⁻⁵² |

**So this is a test that the chain can fail** (`5_signs.md`, section 3). *But ordinary quantum theory of weak gravity gives the same numbers.*

## 3. What the edge knows, and how sharp it is

**The best attack we found is on ourselves.** By G the edge of the room pays for the energy in front of it, alternative by alternative. A mass at one place looks different from the edge than a mass at another. *Then the edge has a copy, and nothing is left of any superposition.* But molecules are seen to interfere.

> **Theorem (no copy).** As long as nothing of it leaves the room, the edge learns where a thing is only from ripples, of gravity and of light. There are far too few of them.

*Proof.*
1. *The totals are the same.* Whoever puts a mass at two places does it with a laboratory that recoils, and a motor that pays or gains. So energy, momentum, spin and centre of mass are exactly the same in both branches (S). What the edge pays in all is the same.
2. *Each piece of the edge has the same size, too.* The edge is made of rays of light, and *a piece* is a bundle of them. The rays of an edge come to rest in the end, and neither spread nor close. So by 7b a bundle changes its size only by the energy that crosses it. The laboratory stays inside, so nothing crosses. The tide of the mass stretches a piece one way and squeezes it the other way by as much. *In the script the shape changes by* ε *and the size only by* ε².
3. *So only the shape is left.* A shape that changes is a ripple. Let the mass be moved by *d*, at a distance *L* from the middle of its laboratory. That changes the tide by about *GmLd*/(*c*²*R*³). Its square times the area of the edge, in Planck areas, is the number of ripples: (*m*/*m*_P)²(*Ld*/*R*²)². A thing with charge *q* tells by its electric field, too, with about (*q*²/137)(*d*/*R*)² ripples of light. Row 16 says that empty space makes no other noise.
4. *Standing still counts, too.* A tide that stands still does not pull at the edge at all. (*Worked out for the edge of a hole. For the edge of a room the reason is the same: what stands still does not change along the rays.*) But the edge is warm. So a stretch that is put on, held for a time, and taken off costs ripples in proportion to that time. The number is for each crossing. *Both are in* `s6_t025_what_the_edge_learns.py`. ∎

| One gram over one metre | Ripples in each crossing |
|---|---|
| In a laboratory of one metre | 3 × 10⁻⁹⁶ |
| With the whole Earth as its laboratory | 1 × 10⁻⁸² |
| With one electron too many | 3 × 10⁻⁵⁵ |

The heat inside the room tells even less, about 10⁻²¹⁸ (Gemini, turn 24). *Lines 3 and 4 are from powers only.* Danielson, Satishchandran and Wald have worked it out for horizons (*from memory*).

*Until turn 22 we had another way out:* that the edge must be unsharp, or no heavy mass could be at two places. **That was wrong.** We took the tide for a change of size. And we read the bound of section 1, which says how much is left *at most*, as if it said how much *is* left. The first fresh reader found the second mistake.

**The edge is not sharp all the same.**

> **Theorem (jitter).** The size of an edge is not sharp. Its spread² grows like its area.

*Proof.*
1. What is behind an edge has a flow of its own, 2π times the boost (*flow*). It is not the same for all ways, or nothing would ever happen on that side. So what is shared across the edge has a spread.
2. Take two different places on the light sheet that makes the edge. *Some moves keep the sheet, and shift one place against the other along the light by as much as one likes.* So how the energy at the two varies together does not depend on this shift. A boost along the light stretches the shift, and makes the energy larger or smaller. So it does depend on the shift, unless it is nothing. **So it is nothing** (*rel*, for an edge that is flat on this scale, which takes (L)). Then spread² adds up place by place, like the area (J).
3. Area answers alternative by alternative (G). So the size of the edge has the same spread. ∎

**How much?** Put a mass M in the middle of a room with dark energy. With *x* = 2πMR/(openness of the edge), Einstein's equation (7b) gives

> area / area of the empty room = 1 − *x* − *x*²/2 − …

The first term is G. The second tells the spread. The edge is a warm thing. The odds that it has given away the energy *E* go like e^(the openness that is left + 2π*RE*). *(Every bit of energy that is out is worth 2πR of openness there: that is what its warmth means.)* The first term, −*x*, goes out against this. What is left is a bell curve, and −*x*²/2 sets its width: **spread² = openness, factor one.** *Then the radius of an edge is unsharp by 1/(2√π) = 0.28 Planck lengths, however large it is.*

*This holds for edges in empty space.* With dark energy below zero it is one, too, in any number of dimensions (script). *It cannot be read off a hole:* a hole gets colder when it takes in energy, so its openness bends the other way, and there is no bell curve. If the spread is the same at every edge, place by place, it is one there as well. *That we have not shown.*

**What is not derived.** The factor one is demanded by 7b. Free matter does not give it by itself: alike in all directions it gives 0.19 or 3.6, and with a cut at a fixed distance 3 (`frozen_s4/7_many_rooms.md`, section 4). A mixture of five kinds with spin one half and eighteen without does give it, in a finite world that has been counted. *But nothing says why it should be that mixture.* So it is a demand on the short waves.

*Is the size open, or has it one value that nobody knows?* Whoever is on one side of the edge cannot tell (`4_first_room_and_sizes.md`, section 5).

## 4. Space in two ways

> **Theorem (both).** Let a mass be open between two places. Then space is open as well: the area of a cut between the mass and its laboratory is open between two values.

*Proof.* Take the edge of somebody who flees, at the moment when the mass is in front of it and the laboratory behind it. By G the area of such an edge plus the heat in front of it is one number *for each alternative,* and not only in the mean. How much the mass counts there goes with its distance from the edge. So two places give two areas, and the area is open where the place is (C, *odds*). ∎

*Is that a copy of the place?* No. The area follows the place, alternative by alternative. When the two places are brought together again, the two areas are one again. *Can it be seen?* Whoever does not flee can go round this cut. So row *size*, which hides the size of one's own edge, does not hide this one.

**The edge of the room is another matter.** It has the mass and the laboratory on the same side, and so the same size in both branches (section 3).

**Why not the mean?** If gravity answered to the mean of the energy, then what happens would not be the mix of what happens for each alternative. That is against C and *odds*.

| How far space is open, at a cut with the mass on one side and its laboratory on the other | |
|---|---|
| Two places of 10⁻¹⁴ kg, 0.25 mm apart | 1.8 × 10²⁶ Planck areas |
| 172 000 atomic units, 133 nm apart (done in 2025, see `5_signs.md`, section 3) | 2.7 × 10¹⁵ Planck areas |
| How far the two light cones differ, for the 10⁻¹⁴ kg | 2 × 10⁻⁶ Planck times |

*The two light cones differ by more than a Planck time only for more than a Planck mass.* Below that nothing in the rows on light needs to be touched.

**Penrose's worry** *(from memory)* is that two geometries have no common places and moments, so that a superposition of them has no clear energy, and falls. For us, places are compared through things at hand. A difference that nobody can ask about is none (1a). Far away the two branches agree, since the totals are the same, and what differs falls off as 1/*r*³. **So there is a common clock, and no ground for a collapse.**

## 5. Different totals

> **Theorem (relative).** A superposition of different totals shows only against something at hand that is open in the same total. If that has *n* levels, at most cos(π/(*n* + 1)) of it shows.

*Proof.* The whole has no total of its own (0b), and the rest reads the total of each body (S). So a thing that is open between totals shares this with the rest. Nothing is lost (*1*), so by section 1 nothing is left of the superposition for whoever has the thing alone. With a partner at hand, what shows is the largest eigenvalue of a chain of *n* links. ∎ That is 0, 0.50, 0.87 and 0.99 for 1, 2, 5 and 20 levels. *Well known in other words.*

*So two masses with different totals bring nothing new. They need a partner, and that is all.* For the size of your own edge there is no such partner. What follows from that is in `4_first_room_and_sizes.md`, section 5.

## 6. Which came first

If each way of space has a light cone of its own, one event can come first in one way and last in the other. *Then what happened first is itself open.* Can one use this?

> **Theorem (first).** Let any number of people act once each. Who is next may hang on all that has happened, and may be open. Then the odds are always those of a classical game with dice.

*Proof.* Go through it act by act. After each act, "who has acted, and who is next" has a clear answer in each way of space, for each has its own order (*both*, H). So one can add up the odds of these answers. What is there after an act hangs only on those who have acted (H). Now play a game with dice: throw one for who is next, with the odds that belong here, and then one for what they find. Act by act it has the same odds. ∎ *(Agda for two people: `S6_WhoWasFirst: first-is-blind, not-both`)*

**What this bans.** In the game of Oreshkov, Costa and Brukner a coin says which of two people must guess the setting of the other. It is won at most 3 times in 4. "All three guess right" in the game of Baumeler, Feix and Wolf is won at most 3 times in 4, too. There are worlds on paper, without an order in any branch, that win the first with 0.85 and the second always. *They are not among ours.*

**And yet the order is really open.** If someone asks afterwards how space was, one question tells for sure whether two acts can be swapped, if it is promised that they either can, or change sign when they are. A coin toss about the order could not. *If someone writes down who was first, it is no longer open* (section 1).

**Can gravity do it?** Two clocks must differ by the time light needs between them, so one waits *c d*²/(*G M*). That is 1.4 billion years for one kilogram over 0.1 m. *Allowed, and no experiment.*

*Known for circuits* (Wechs and others 2021, Purves and Short 2021, *from memory*). What is ours is that the laws leave no more than that.

## 7. What is ruled out

| Rival | What it breaks | Needs a condition? |
|---|---|---|
| Gravity answers to the *mean* of the energy | *odds*: odds would not mix | No |
| Space is always settled, and answers without loss | C and *1* | No |
| Space is always settled and jitters at random, as a basic law (Oppenheim) | *1*: the whole would not stay settled | No |
| The same, with the loss hidden in something larger | 16 and 6: the jitter is too large, by 51 powers of ten in the example of section 2 | (E) and (L) |
| Things settle by themselves because of their gravity (Diósi, Penrose) | *1* as a basic law, 16 otherwise | No, or (E) and (L) |
| Gravity comes from a warm bath with a state of rest | The bath is an ether | (E) |

*Gravity from a warm bath in an "empty" world obeys the laws.* It is (E) that says we are not in it.

## 8. Where it can break

1. **The number of ripples** that tell the edge where a mass is (section 3) is from powers only.
2. **The factor one** in *jitter* is a demand and not a result, and it is found only for edges in empty space.
3. **Place by place** in *jitter* is shown for an edge that is flat on this scale.
4. **Row G is first order,** and all of this is for weak gravity. For a mass at rest in the middle the size of the edge is known exactly, for each mass (`4_first_room_and_sizes.md`, section 8).
5. **In *first*** each person acts once.
6. **No new number.** What the chain adds is that there is no way back: if the two masses do not get entangled, though blurred little enough, one of the rows under *pair* is false.

**Sources.** Bose and others (2017), [arXiv:1707.06050](https://arxiv.org/abs/1707.06050), *read*. On horizons and superpositions: Danielson, Satishchandran and Wald (2022), *from memory*. That a piece of a light sheet changes its size only by what crosses it is Raychaudhuri's equation. On edges place by place: Casini, Testé and Torroba, [arXiv:1703.10656](https://arxiv.org/abs/1703.10656), *from a search summary*. Oreshkov, Costa and Brukner (2012), *from memory*.

Checks: `s6_t001_two_places_at_once.py`, `s6_t003_totals_order_and_change.py`, `s6_t005_without_steps.py` (parts 1 and 2), `s6_t007_old_holes.py` (part 5), `s6_t021_pages.py` (part 3), `s6_t025_what_the_edge_learns.py`. Gemini's: `s6_toe_t002`, `s6_toe_t004`, `s6_toe_t006`, `s6_toe_t024`, `s6_toe_t026`.
