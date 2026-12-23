# What weighs is energy, also where nothing flies apart: the proofs

**Sprint 3, written in turn 9, frozen in turn 27. Opus 5.6.** With notes from turn 11. Attacked by Gemini in turn 10 and held.

Checks: `verification/probes_opus/s3_t009_no_pieces.py` (13/13) and `proofs/agda/Opus/S3_NoPieces.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

Condition (m) said: *left alone, everything flies apart in pieces long before the size of the room matters, and the energy of each depends on its momentum only.*

It was used in steps 6 and 8, and since turn 3 also in 7b. Through these it reached 16 results. It is not true of every thinkable world. In some worlds there are no pieces at all, only waves that spread. And a star or an atom does not fly apart.

## 1. Steps 6 and 8 without pieces

**What stays from the old proof** (`3_steps6_7_8_proof.md` (frozen, Sprint 1)): line 1. For *any* state, the generator of a flat cut can only fall when the cut moves along a ray. So the total curvature along any ray is never negative. I call it the **weight along the ray**, *W*. For a body it is weight minus flow.

**What is new** replaces lines 2 to 4 and the last part of line 6.

**Theorem W.** For every state of matter, and for every light ray *k*:

> weight along *k* = κ × (energy − momentum along *k*), with the same κ for everything.

**Proof.** Let a flash of light pass the matter along *k*, far away at distance *b*. Gravity is weak.
1. **The flash shifts the matter.** After the flash the matter is in flat space again, only shifted along *k*. The shift is *w* × *s*(*b*), where *w* is the weight of the flash and *s* is the same function for all. A shift is a move, and moves act on everything alike (H). The generator of this move is energy minus momentum along *k*. Call it *P*. So the passing is the operator exp(*i w s*(*b*) *P*).
2. **So the matter kicks the flash.** That operator depends on the place *b* of the flash. In quantum theory this *is* a kick: *w s′*(*b*) *P*. No separate law of action and reaction is needed. It holds for every state of the matter.
3. **Geometry gives the same kick in another way.** The flash follows the light cone, and that is bent by the matter. *(This is where condition (B) is used, see `13_hard_questions.md`, section 5.)* Far away, the bending depends on one number only, the weight along *k*: angle = *s′*(*b*) *W*. The flash has energy *e* and as much momentum. So the kick is *e s′*(*b*) *W*.
4. **Both must be the same:** *w P* = *e W*.
5. **Now let the matter be another flash,** flying in another direction *(for the same direction both sides are zero; Gemini, turn 10)*. Then *w*₁*e*₂ = *e*₁*w*₂. So all light has the same ratio κ = *w*/*e* *(Agda: `fair-light`)*. Hence *W* = κ*P* for all matter *(Agda: `energy-weighs`)*. ∎

**Step 6** follows at once. *W* is never negative (line 1), and κ is positive. **So energy minus momentum along any ray is never negative, in any state.** *(Agda: `never-below`)*

**Step 8.** Take a thing whose energy depends on its momentum only. That is what "a thing in flight" *means*, and not a claim about the world. By line 2 of the old proof its flow is weight × velocity. By theorem W, weight is energy and flow is momentum. So *p* = *E* × d*E*/d*p*, and this has only one kind of solution: ***E*² = *m*² + *p*².**

For everything else step 8 now says: *energy is at least momentum, and nothing is faster than light.* That is all that steps 10, 11 and *reach* use.

**What the script tests**
- The generator of a cut only falls, for random states.
- A cloud whose parts fly freely and one that is bound together bend light alike, once the light passes far away. Only the weight along the ray counts.
- A field that pulls on itself and is never in pieces: what crosses a light front is energy minus momentum, to 0.6 percent.
- Kick and counter-kick agree in every state of the matter.
- A thing with all masses at once has no piece that keeps its shape. Still its energy is never below its momentum.

**This is simpler than before.** The old proof needed collisions, triangles of velocities and a count of what is kept. The idea is close to that of step 10 (Sprint 1, turn 83), where the same argument gives tilts. I had not seen that shifts come first, and that they give steps 6 and 8.

**A circle to avoid.** In step 10 the passing body *tilts* the matter. That a tilt acts in the right way must be proved, with *reach*, and *reach* needs steps 6 and 8. Here we need only *shifts*. They are moves from the start. So there is no circle.

## 2. Arrow 7b without pieces

(m) was used there for two things.
- *The ripples must fly apart,* so that one can speak of scattering. They do: by steps 7 and 8 they run at the speed of light, and at long distances they hardly feel each other.
- *A star is made of pieces that once were far apart.* **This is not needed.** Matter comes in only through its energy and momentum, by step 7 in the form of theorem W, for all states. And there is only one law of motion for all states (C). What the ripples fix is the law, not the state.

So 7b now says: the only law at long distances that has such ripples, with any matter, is Einstein's.

*There are also roads without any scattering* (Deser 1970, Wald 1986). They assume from the start that the law is local and comes from an action. We do not need them, but they point the same way.

## 3. A correction to turn 7

The proof of M, *a cut has a least width*, uses that a thing with energy *E* at distance *r* costs the edge 2π*rE*. I wrote that this comes from J. **It comes from step 7.** So M rests on C, J and 7, and needs (L) and (w) as well. Nothing else rests on M, so nothing else changes.

The same formula is used in theorem 1 of turn 5 (*no bags*). There step 7 was among the premises already, through 7b.

## 4. The new rows

| Id | Laws | Rests on | Conditions |
|---|---|---|---|
| 6 | | C H T 5 | (L) |
| 8 | | C H T 5 | (L) |
| 7b | | 7 8 11 C J2 P | (L) |
| M | 2a 2c | C J 7 | |

**6 conditions:** (E) 28, (L) 28, (w) 20, (p) 3, (a) 1, (n) 1, of 38 arrows. With 15 clauses that makes **21**.

## 5. Where it can break

1. **Step 1 of theorem W** says that to cross the flash is to be shifted, *and nothing else.* If the flash also turned something inside the matter, the weight could contain a charge: *W* = κ*P* + charge. For a neutral whole this drops out, as in the old proof. For a single charged body it is a convention where one puts the zero of energy.
2. **The limit of large distance.** *(Removed in turn 11: with a ring of flashes the shift is exact inside.)* Besides the shift there is a small tilt and a small stretching. They fall as (size of the matter)/*b* compared to the kick. So the room must be large. This is (L), and it is the known seam.
3. **Light must exist** and run along the cone in every direction (T). Ripples of gravity will do.
4. **First order in gravity,** as before.
   *Is step 7 used in secret, for the shift and for the bending? No (Gemini, turn 10).* By step 5, empty space outside the matter has no first-order curvature of the kind that weighs. Geometry alone then gives both the shift and the bending, with the same function.
5. **In 7b:** that ripples in empty space fix the law also inside a star. This rests on "one law for all states". A law with a term that shows only where matter is dense would have to bring a length or a new field. The first is excluded by (L), and the second counts as matter.

## References
- S. Weinberg (1965), as in `3_empty_room.md`
- S. Deser (1970), *Self-interaction and gauge invariance*, [arXiv:gr-qc/0411023](https://arxiv.org/abs/gr-qc/0411023). From a search summary, which also mentions a critic who says that the proof shows existence, not uniqueness
- R. Wald (1986), on spin 2 and general covariance. From a search summary
- That a shock wave shifts what it meets is due to Dray and 't Hooft (1985). **From memory**
