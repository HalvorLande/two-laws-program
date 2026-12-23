# Principles that leave only complex quantum theory: the proof

**Frozen in turn 27.** **Sprint 2, turn 5. Opus 5.6.**
- Sections 2 and 3 (theorems A and B) were attacked by Gemini in turns 2 and 4 and held. Two explanations from Gemini are added in section 3.
- Section 4 (theorem C) replaces D, the premise that looked like physics. It was attacked by Gemini in turn 6 and held. In turn 19 its premise L shrank to "two are enough" (theorem U).
- Section 5 (parts of a whole) is unchanged. It was section 4 before.

## 1. Statement

One system. Its states form a convex set Ω, because degrees of openness mix like odds (**G**). Ω is compact and of finite dimension. G₀ is the closed group of reversible changes that can really be made. A *question* is an affine function from Ω to the numbers from 0 to 1. A question is *clear* for two states if it is surely yes for one and surely no for the other.

- **R** Every such function is a question that can be asked.
- **E** Any pure state can be turned into any other. Any two pure states with a clear question between them can be turned into any other such pair (the order may be ignored).
- **D** There is a linear map κ from questions, up to constants, to generators of G₀. Only constants are sent to zero, and κ(g·a) = g κ(a) g⁻¹ for every change g.

**Theorem A.** Ω is the set of density matrices on ℂⁿ for some n. Conversely these satisfy R, E and D.

E for pairs is known as *bit symmetry* (Müller and Ududec 2012). D is close to the *observability of energy* of Barnum, Müller and Ududec (2014), but runs in the opposite direction, from questions to changes.

## 2. Proof of theorem A

Put the origin at the one state that G₀ leaves fixed. V is the space spanned by Ω, with an inner product that G₀ preserves. Questions up to constants are then vectors in V. Let 𝔤 be the Lie algebra of G₀.

**Step 1. V is 𝔤 itself, and 𝔤 is semisimple.** κ(V) is an ideal of 𝔤, with the same action as on V. Whatever commutes with this ideal acts as zero on V, so it is zero. Hence 𝔤 has no centre and no second ideal beside κ(V). So V ≅ 𝔤 with the adjoint action, and G₀ acts by automorphisms of 𝔤.

**Step 2. Reduce to a polytope.** Take a maximal torus 𝔱 of dimension r, with Weyl group W. Let S be the pure states in 𝔱, and P their convex hull. By Kostant's theorem P is also the projection of Ω to 𝔱, so a question from 𝔱 has the same largest and smallest value on P as on Ω. By conjugacy of maximal tori, the changes that keep 𝔱 fixed as a set act on S as a finite group W′ ⊇ W, and any point of S can be reached from any other.

**Step 3. Opposite every facet of P there is a single corner.** Let F be a facet and F′ the face opposite to it. By R there is a clear question for each p in F ∩ S and q in F′ ∩ S. By E, ⟨p, q⟩ = c for all of them. So q − q′ is orthogonal to F for q, q′ in F′. It is also parallel to F, so q = q′. The normal of F is then −q. All corners are alike, so facets and corners correspond one to one, and P = {y : ⟨y, q⟩ ≥ c for all q in S}, with c < 0.

**Step 4. 𝔤 is simple.** Suppose there are several factors 𝔤₁, 𝔤₂, … Take a root θ of 𝔤₁ and its reflection s. If p in S maximises ⟨θ, ·⟩, then s p minimises it, and so ⟨p, s p⟩ = c. For w in the Weyl group of another factor 𝔤ᵢ, w p is also a maximum, so ⟨w p, s p⟩ = c. Averaging over w gives |pᵢ|² = 0. So p lies in 𝔱₁, and every corner lies in one factor. But the corners y of the facet opposite q satisfy ⟨y, q⟩ = c ≠ 0, so they lie in the same factor as q and cannot span a facet of P. Contradiction.

**Step 5. The mirror image is excluded unless r = 1.** If P = −P, then a facet is opposite to a facet, so by step 3 a facet is a corner and r = 1. Then 𝔤 = su(2), and Ω is the ball in three dimensions, the qubit. If r ≥ 2, −1 is not in W′. This leaves the types whose Weyl group does not contain −1: Aₘ with m ≥ 2, D of odd rank ≥ 5, and E₆. For these every symmetry of the roots is in W or in −W, so W′ = W.

**Step 6. Only the ends of the A-diagram remain.** Now S = W x with x dominant. A facet of conv(W x) belongs to a node j such that each piece of the diagram without j contains a node where x is not zero. By step 3 all facets are of one kind, so there is exactly one such j, and −x is conjugate to its normal. So x belongs to a single node s, the mirror node of j. Then the diagram without j is in one piece, and j is an end. So is s, and a third end would give a second kind of facet. That excludes D and E₆. In Aₙ₋₁ x belongs to the first or the last node. So the pure states are the traceless parts of |ψ⟩⟨ψ|, up to scale and sign. ∎

**What comes out without having been put in:** complex numbers, continuous change, the transition probabilities |⟨ψ|φ⟩|², and that a question is left alone by the change it drives.

## 3. Theorem B: lighter principles

Replace E by two weaker sentences:
- **H** Any pure state can be turned into any other, little by little.
- **U** The least that can be ruled out is one single pure state. *Exactly:* take a question that is surely yes for some states and surely no for others. If no other such question is surely yes for more states, then it is surely no for one state only.

**Theorem B.** Under R, H, U and D, Ω is the set of density matrices on ℂⁿ for some n. Conversely these satisfy all four.

**Proof.** Step 1 is as before. By H the connected part of G₀ already reaches every pure state, so S = W x with x dominant.

*Facets are the largest sure-yes sets.* Let B in 𝔱 be the normal of a facet of P, and let B′ be surely yes wherever B is. The centre of the facet is left alone by every change that leaves B alone. Since B belongs to one single node, only multiples of B have that property. So the centre is a multiple of B. There B′ has its largest value, so B′ commutes with B. Then B′ can be moved into 𝔱 by changes that leave B alone. In 𝔱 its face contains the facet, so B′ is a multiple of B.

*One factor.* If 𝔤 had several factors, P would be a product P₁ × P₂ × …, with x not zero in any factor. Opposite the facet F₁ × P₂ × … there are then many corners, against U. So 𝔤 is simple.

*One node.* A facet belongs to a node j of the diagram, and its normal is the fundamental weight ωⱼ. The reflections of all other nodes leave ωⱼ alone, so they leave the only corner opposite to it alone. (The opposite pure state lies in 𝔱, because the torus leaves ωⱼ alone and therefore also this state.) That corner is therefore −λωⱼ with λ > 0. So −x is conjugate to a multiple of ωⱼ, and x belongs to the single node s that is the mirror node of j. All facets then have the same j, because different nodes have different mirror nodes and x is a multiple of one fundamental weight only.

*An end of A.* If the rank is 1, 𝔤 = su(2). If not, j is a facet node exactly when j ≠ s and the diagram stays in one piece without j, that is, when j is an end other than s. There is exactly one such end. So the diagram has two ends, and s is one of them. The other one, j, is its mirror node. In B, C, F and G every node is its own mirror node, so only Aₙ₋₁ with its first or last node is left. ∎

U is satisfied by classical worlds, by polygons with an odd number of corners and by all quantum theories, real ones too. It excludes the square (PR box), the toy bit, the cube, and two systems without a common question.

## 4. Theorem C: an honest sentence in place of D

D says that every question drives a change of its own. That is close to the role of energy in physics. Replace it by a sentence about situations:

- **L** Like can act on like. A situation can drive a change in another of its kind, and how it does so does not depend on how the two are described. Complete indecision drives nothing.

*Exactly:* there is a map δ from Ω to the generators of G₀, not zero everywhere, with
1. δ(gω) = g δ(ω) g⁻¹ for every change g (the same change made on both changes nothing between them),
2. δ of a mixture is the mixture of the δ's (to first order, a coin toss between two small changes gives their average),
3. δ = 0 at the state that G₀ leaves fixed.

**Theorem C.** Let Ω have more than one state. Under R, E and L, Ω is the set of density matrices on ℂⁿ for some n ≥ 2. Conversely these satisfy all three, with δ(ρ) = −i[ρ, ·].

The proof uses two lemmas that hold for finite groups too. Notation as in section 2. Pure states all have the same length, and their mean is 0.

**Lemma 1. Under R and E the body is its own mirror:** Ω = {v : ⟨v, x⟩ ≥ −c for every pure x}, for some c > 0.

*Proof.* By E all pairs with a clear question between them have the same overlap. Call it −c.

(⊆) Take a pure x and the question ⟨x, ·⟩. It is largest at x and nowhere else, since all pure states have the same length. It is smallest at some pure y. By R the pair (x, y) has a clear question, so the smallest value is −c. The mean is 0 and the question is not constant, so c > 0.

(⊇) Let C be the cone over Ω in V ⊕ ℝ, with the product (v, t)·(v′, t′) = ⟨v, v′⟩ + c t t′. Now x·y = 0 for each clear pair. Let C* be the elements whose product with everything in C is ≥ 0. We have shown C ⊆ C*. Let z be in C*, and ω the point of C nearest to z. Then e = ω − z is in C*, and e·ω = 0 (Moreau). Suppose e ≠ 0.
- If ω = 0, then z = −e, and both are in C*. So z = 0, since C spans the space. Then e = 0, a contradiction.
- If ω ≠ 0, ω is a sum of pure states xᵢ with positive weights, and e·xᵢ = 0 for each. As a question e has its smallest value at the xᵢ. It is not constant, so it is largest at some pure a, with e·a > 0. By R each pair (a, xᵢ) has a clear question, so a·xᵢ = 0. Hence a·ω = 0 and a·z = −a·e < 0. That contradicts z in C*.

So e = 0 and z is in C. ∎

**Lemma 2. Under R and E the questions do not split:** V has no subspace, besides 0 and V, that G₀ maps to itself.

*Proof.* Suppose V = U ⊕ W, orthogonal, both kept by G₀ and neither zero. Write x = x_U + x_W for a pure state. Neither part is zero, since the orbit of x spans V.
- Let P be the projection of Ω to U. A question from U is a question about Ω. So if it is largest at x_U and smallest at y_U, then x and y have a clear question between them. By E ⟨x_U, y_U⟩ has one and the same value −c₁ for *all* clear pairs of Ω, and so for all clear pairs of P. That is all lemma 1 needs. So P = {u in U : ⟨u, x_U⟩ ≥ −c₁ for all x}, with c₁ > 0.
- In the same way ⟨x_W, y_W⟩ = −c₂ for all clear pairs, with c₂ > 0. So c = c₁ + c₂ > c₁.
- By lemma 1 the part of Ω that lies in U is {u : ⟨u, x_U⟩ ≥ −c} = (c/c₁) P. But a slice of Ω in U can never be larger than the projection P. Since c/c₁ > 1, this is a contradiction. ∎

**Proof of theorem C.** By 2 and 3 δ is linear on V. By 1 its kernel is kept by G₀. It is not all of V, so by lemma 2 it is 0. So δ, read as a map from questions, is D. Theorem A gives the rest. Conversely −i[ρ, ·] has the three properties, and it is what one system does to another of the same kind when they are joined by a small exchange. ∎

**The other direction works too.** Assume instead Gemini's principle D_rev: there is a linear, natural and one-to-one map from generators to questions, and there is at least one continuous change. Its image is kept by G₀, so by lemma 2 it is all of V, and its inverse is D. So R + E + D_rev also leaves only complex quantum theory. It is not necessary to assume that every symmetry can really be made (C_sym).

**What this adds up to.** Under R and E there is either no natural linear link at all between what can be the case and what can be done, or the two are the same thing. The second happens only in complex quantum theory. Continuity is not assumed in E. It comes from L.

## 5. Parts of a whole

Let AB be a whole with parts A and B, all three as in the theorems. Assume:
1. A question about A is a question about AB. The change it drives in AB does to A what it does there alone, and leaves all questions about B as they were. The same for B.
2. A clear question about A is a clear question about AB. The same for B.
3. Nothing in AB is independent of both A and B.

Then AB = A ⊗ B. *Reason.* By 1 the space of AB carries commuting representations of su(a) and su(b). Questions about A lie between 0 and 1 also in AB, and the sure question stays the sure question. So for each of the two only the defining representation and the trivial one can occur. By 3 nothing commutes with both, so there is one single block, and it occurs once: ℂᵃ ⊗ ℂᵇ, ℂᵃ, ℂᵇ or ℂ. In the last three A or B is missing, and all its questions are answered evenly. That is against 2. So AB = ℂᵃ ⊗ ℂᵇ.

*What was wrong before.* I used 2 first. But the whole (ℂ² ⊕ ℂ) ⊗ ℂ² satisfies 1 and 2. Only 3 excludes it, because "is A there at all?" is a question independent of both.

**So comparing notes is enough (local tomography). It is a result here, not a premise.**

## 6. A settled whole loses nothing or everything

If every change of the whole takes pure states to pure states, and acts on mixtures part by part, then it is reversible onto its image, or it sends every state to one and the same state (Davies 1976). So if the whole stays settled, and today depends at all on yesterday, nothing is lost. This is the first half of our premise N. It says nothing about the second half, finitely many states below a given energy.

In a classical world this fails. There a settled whole can forget a part of its past and stay settled.

## 7. Where it can break

- **R is used in all three theorems.** Without R there is a counterexample to theorem A of dimension 10 with the group Sp(2) (script of turn 1, part 4).
- **L does not work with the lighter pair H + U.** Real quantum theory with four levels, where only the left turns of the unit sphere in ℝ⁴ can be made, satisfies R, H, U and L (script of turn 3, part 7). There the questions split, so lemma 2 fails. It needs E.
- **"Every change is noticed by some question" is too weak.** That is true in real quantum theory as well. The link must be natural and linear.
- **"Complete indecision drives nothing" is needed.** Without it the real qubit passes: every situation drives the same rotation.
- **Linearity is needed.** In the real qubit the speed |a| is natural, but not linear. In L linearity has a reason (a coin toss between small changes). In D it was only assumed.
- **L is an assumption about the world.** In real quantum theory things can also act on each other, but only with a third thing that says which way to turn. L says that two are enough. The laws as they stand do not say that.
- **Naturalness is for the changes that can really be made.** Under the mirror image ψ → ψ* the map δ changes sign. The choice between i and −i is not made by any of the principles.
- **Finite dimension is an assumption of its own.** Balls of any dimension have only two clear alternatives.
- We have not found this combination in the literature. The ingredients are known. **It may well be known too.**

## References

- M. P. Müller, C. Ududec, [arXiv:1110.3516](https://arxiv.org/abs/1110.3516): bit symmetry
- H. Barnum, M. P. Müller, C. Ududec, [arXiv:1403.4147](https://arxiv.org/abs/1403.4147): four postulates, observability of energy
- H. Barnum, J. Hilgert, [arXiv:1904.03753](https://arxiv.org/abs/1904.03753): spectral and strongly symmetric bodies
- J. C. Baez, [arXiv:2006.14741](https://arxiv.org/abs/2006.14741): observables, generators and complex numbers
