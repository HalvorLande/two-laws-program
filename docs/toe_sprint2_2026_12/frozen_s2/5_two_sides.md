# The two sides of a cut, and what travels at the top speed: the proofs

**Frozen in turn 27.** **Sprint 2, version of turn 17. Opus 5.6.** Attacked by Gemini in turn 18 and held. Three points are added *(turn 19)*: what theorem P uses, what theorem T gives with and without dark energy, and that "no outside" is a sharpening of Law 0.

Earlier proofs: quantum theory in `2_quantum_theory.md`, area in `3_area.md`, light cone and three dimensions in `4_light_cone_and_dimensions.md`.

**What this page is about.** Sprint 1 assumed three things without a reason:
- **V2:** a cut is only sharp up to a tiny width.
- **V3:** the two sides of a cut are independent, apart from total energy, momentum, spin, charge and the place of the centre of mass, and apart from differences that no finite viewpoint can see.
- **Part of V1:** something (light) really travels at the top speed.

## 0. The premises, in words

Results from before:
- **Quantum theory** (BF1).
- **The price of a cut is finite and adds up over its pieces** (theorems D and J).
- **The area answers to the energy, everywhere in the same way** (theorem G).
- **There is one light cone for all** (theorem H).
- **Contact:** what does not touch shares nothing, except through what lies between (BF2).

New here:
- **No outside.** A change of viewpoint changes the account of the whole, not the whole. *(Law 0: actuality is undivided. Law 1: viewpoints cohere under equivalence.)* It is an old idea, from Leibniz and Mach. It says more than W. W says that the whole is settled. This says that there is nothing the whole could be turned or moved *against*.

## 1. Theorem M: a cut has a least width

**Theorem M.** Leave a gap of width ε between the two sides. If empty space has no preferred length at short distances, the two sides share an amount

> κ × area / ε²

with a fixed number κ. If the price of the cut is η per area, then ε² ≥ κ / (2η).

**Proof.** What is shared across a flat gap adds up along the cut, so it is a number times the area. It has no unit, and ε is the only length. So it is κ × area / ε². Two sides never share more than twice the entropy of one of them. In empty space that entropy is η × area. So κ/ε² ≤ 2η. ∎

**κ is not zero.** If it were, the two sides would share nothing in empty space, and there would be no contact across the cut.

**The size of κ.** For one free field without spin the script finds κ = 0.0055. With η = 1/4 per Planck area:

| Kinds of matter | Least width |
|---|---|
| One | 0.1 Planck lengths |
| 118, the count for all known particles | about 1 Planck length |

The second row treats all kinds like the first, so it is rough. The least width grows with the square root of the number of kinds. Dvali and Solodukhin found the same rule for black holes in 2008.

**What this gives of V2.**
- **That there is a width at all: derived.** A perfectly sharp cut would cost endlessly much.
- **The numbers 8 and 11 Planck lengths:** these are not needed as a premise. They follow later in the chain, from the tremble of gravity waves. They are larger than the bound here, so nothing clashes.
- **That the width is *tiny*: not derived.** It says that η is large in everyday units. The value of η is an input, as before.

**It has a price for theorem H.** With a width, boosts are only nearly exact. The generator of boosts along a cut then has steps. They shrink like 2π² / log(size / width) (script). A boost works as it should until it stretches the width to the whole size. For the visible universe that is a factor of about 10⁶¹. This is the clash between finite room and exact boosts from turn 13, seen from another side.

## 2. Theorem P: neither side can disturb the other

**Theorem P.** If neither of two questions comes before the other for all viewpoints, then the questions do not disturb each other.

**Proof.** Two such questions have no order that all viewpoints agree on (theorem H). What appears must cohere between viewpoints (Law 1). So the odds of the answers "yes, yes" cannot depend on the order. Write the questions as A and B. In quantum theory this says ABA = BAB. Take any plane in which both pick out one line, with angle θ between the lines. There the left side is cos²θ times A, the right side cos²θ times B. So the lines are the same or at right angles. In both cases AB = BA. ∎

This is known (Lüders 1951). Textbooks often *assume* it as an axiom about fields. Here it comes from "there is no common order".

**What both sides can read.** Take everything that can be asked on the left, and everything on the right. With finite room, a standard theorem says that the room splits by a list of **labels**, and for each value of the labels it is a product of a left part and a right part.
- **Given the labels, the two sides are independent.** Every state on the left goes with every state on the right.
- **Neither side can change a shared label by itself.** *(Agda: `shared-is-kept`)*

**Your chain** (turn 16) is a clean example. The script finds one shared label, the flux through the cut. For each value of it the room is 4 = 2 × 2, an exact product.

So V3 has the right form: *independent, apart from a list*. It remains to find the list.

## 3. Theorem S: what the rest can read about a body

**Theorem S.** If the whole has no outside, then to move a part is to move the rest the other way. So what generates the moves of a part can be read from the rest.

**Proof.**
1. A change of viewpoint gives the same whole. So it changes the state of the whole by a phase at most.
2. There is no phase either. Changes of place, moment, direction and speed are all made of pairs of the form *a b a*⁻¹ *b*⁻¹, and in these a phase cancels.
3. So moving the part and the rest together does nothing. Undo the move of the rest, and what is left is: moving the part = moving the rest back. *(Agda: `turn-the-rest`)*
4. For small moves: generator of the part = minus generator of the rest. ∎

**This gives the list of V3:**

| Change of viewpoint | What the rest can read about the body |
|---|---|
| Another moment | Total energy |
| Another place | Total momentum |
| Another direction | Total spin |
| Another speed | The place of the centre of mass |
| Another inner phase | Charge |

For an inner phase step 2 fails. Then the charge of the whole is a fixed number, and the rest still reads the charge of the part.

**Is there anything else on the list?** Suppose both sides can read a label *z*. Take the change that *z* generates. It changes nothing that either side can ask. So nobody can notice it. **By Law 1 such a change is only a change of description.** So the labels are exactly the generators of changes of description. That is why the list looks as it does. It does not prove that the five rows are all. There can also be labels of the yes-or-no kind, as in your chain.

**"Differences that no finite viewpoint can see"** is the last clause of V3. It is what remains when the room is not finite. Very long waves can then differ without anyone being able to tell.

**The example in the script.** Eight smallest things together prefer no direction. Turn four of them, and it is the same as turning the other four back. Given how much the four turn, everything else about them is independent of the rest: the number of states is 4, 9 and 1, each a perfect square.

## 4. Theorem T: something travels as fast as can be

Theorem S is not enough by itself. In the example with eight things the rest knows the spin, but nothing travels. **So your first countermodel would survive** if we only asked for "no outside". What is missing is contact.

**Theorem T.** Suppose:
1. the energy of a body can be read from the rest (theorem S),
2. what is shared across a cut sits in the pieces of the cut (contact),
3. it is a sum over these pieces (the price of a cut adds up, and the area answers to the energy: theorems D and G),
4. there is no limit to the distance.

Then there is no least mass above zero.

**Proof.** Draw a surface around the body at distance *r*. By 1 and 2 the energy can be read on it. By 3 it is a sum over about *r*² pieces. If everything had a mass above *m*, each piece would answer less and less, like e^(−*mr*). That is faster than *r*² grows. So the sum goes to zero. But the energy is the same for every *r*. So it is zero, for every body. ∎ *(Agda: `not-from-afar`)*

For charge this is a known theorem by Swieca (1976). Things of ever smaller mass travel at speeds ever closer to the top speed. By O this holds in all directions alike.

**Why your first countermodel falls.** In a world of massive particles without gravity, nothing at a distance can read the energy of a body. So it breaks 2 and 3. It fits quantum theory and the light cone, but not contact together with "no outside".

**What does not follow.**
- **A yes-or-no label needs nothing massless.** The script has an example: a charge can be read on a whole ring around it, although nothing changes on any three links. So premise 3 matters. Energy is safe, since it adds up.
- **"As close as you like" is not "exactly".** That there is a wave without any mass comes later in the chain (steps 6 to 8).
- **With dark energy there *is* a largest distance.** Then a mass below about 1/horizon is not excluded by this proof. For gravity, Higuchi showed that masses between 0 and √2/horizon make no sense there (negative odds). One paper from 2020 disputes this for some models. What may be left is a mass of about 1/horizon. For waves of one metre it would change the speed by about one part in 10⁵⁴.

## 5. What is left of V1, V2 and V3

| Premise of Sprint 1 | Status now |
|---|---|
| V1, light cone, one time, Pythagoras | From O, Law 0 and 1, given "little by little", finite reach and motion |
| V1, three dimensions | From BF1 and O, given "turning shows in the smallest thing" |
| V1, something at the top speed | From contact, area that answers, and "no outside". Up to a mass of about 1/horizon |
| V1, curved space looks like empty space in the small | **Input** |
| V2, a cut has a width | From a finite price and contact |
| V2, the width is tiny | **Input,** the value of η |
| V3, independent sides | From quantum theory and the light cone |
| V3, the list of exceptions | From "no outside". That nothing else is on the list is argued, not proved |

## 6. Where it can break

- **"No outside" may be too strong for boosts.** No ordinary state is left exactly alone by all boosts, except empty space. There is a known way round it (averaging over all moves), but it is not simple. In a finite room boosts do nothing at all (turn 13). So for the centre of mass theorem S holds only nearly.
- **Theorem P uses that a question can be asked in the gentlest way,** without an extra disturbance (Gemini, turn 18). Someone who also turns things while asking can make the order matter. Theorem P only needs that the gentle way exists.
- **Theorem P is about sharp questions.** For unsharp ones "no disturbance" does not always mean AB = BA (Busch and others). Quantum theory from BF1 has all the sharp ones, so this is enough.
- **Theorem P holds between regions further apart than the width of theorem M.** Closer than that, "neither comes first" has no clear meaning.
- **Finite room for each side** is used for the product. If only the *entropy* is finite, there are cases where the product holds only nearly.
- **Theorem M assumes that matter near the cut behaves like fields down to the width itself.** If something new happens at longer distances, κ changes. The result that the width is not zero stays.
- **Premises 3 and 4 of theorem T do not hold exactly together** (Gemini, turn 18). Theorem G needs dark energy, and then there is a largest distance. So in our world theorem T gives a mass of at most about 1/horizon. Without dark energy one can use theorem F on endless flat cuts, and then there is no mass gap at all. But that takes the two extra premises of theorem F.
- **Theorem T needs the area to answer to energy at every distance.** Theorem G is first order in the energy. That is enough here, since a very light body will do.

## References
- G. Lüders (1951), on questions that do not disturb each other. For the version with a light cone: S. Fedida, [arXiv:2506.14693](https://arxiv.org/abs/2506.14693). For unsharp questions: [arXiv:0706.3526](https://arxiv.org/abs/0706.3526), [arXiv:1303.6649](https://arxiv.org/abs/1303.6649)
- J. A. Swieca (1976), *Charge screening and mass spectrum*, Physical Review D 13, 312. Seen only as cited in a later paper: with a least mass, such a charge is zero
- G. Dvali, S. Solodukhin, [arXiv:0806.3976](https://arxiv.org/abs/0806.3976): the shortest length grows with the square root of the number of kinds
- H. Casini, F. Mazzitelli, E. Testé, [arXiv:1412.6522](https://arxiv.org/abs/1412.6522): area terms from what two half spaces share. κ here is computed by our own script. We have not compared it with a published value
- W. Donnelly, S. Giddings, [arXiv:1805.11095](https://arxiv.org/abs/1805.11095): information in a region under weak gravity. D. Marolf, [arXiv:0808.2842](https://arxiv.org/abs/0808.2842): with gravity, energy can be read at the edge
- The Higuchi bound: see [arXiv:1008.0644](https://arxiv.org/abs/1008.0644) and [arXiv:1110.3818](https://arxiv.org/abs/1110.3818)

All known to us from search summaries, not from reading the papers in full.
