# The empty room, and another road to the full equation: the proofs

**Sprint 3, written in turn 3, frozen in turn 27. Opus 5.6.** Attacked by Gemini in turn 4. All held but one: the weaker wording of (E) in section 5 is withdrawn. Condition (m), which section 2 still names, fell in `6_no_pieces.md`, and (k) in `5_big_questions.md`.

Checks: `verification/probes_opus/s3_t003_empty_room.py` (17/17) and `proofs/agda/Opus/S3_EmptyRoom.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

## 1. What Gemini broke in turn 2

**The cut and paste of turn 1 does not work in every world of the chain.**
- *Tides.* Step 2 said that the outside must have the same energy, momentum, spin, centre of mass and charge. That is not enough. The layer must also hold the matter that makes the tide inside. Gemini built such a layer. That it always exists does not follow from P and S.
- *Fields that wake up in dense stars* (Damour and Esposito-Farèse 1993). I wrote that Z and (v) exclude a field with another value inside a star than here. **That was wrong.** Such a field is zero in empty space and does not show at first order. In a dense star it takes a value of its own. Bringing it back to zero in the layer bends space by about a tenth, however small the region.

So the cut and paste is a proof only for places where no such field has woken. I withdraw it as a proof of 7b.

**But the field does not break 7b itself.** Measure lengths so that the price of area is the same everywhere. J2 does this already. Then Einstein's equation holds *exactly* in that world, with the energy of the field counted. What changes from place to place are the masses of things. That is the loophole we know from J2: the laws do not say that everything falls alike.

## 2. Arrow 7b by another road

**The idea.** Do not carry the first-order law from place to place. Ask which full laws can have it as their first order.

**Theorem 7b.** Rests on 7, 8, 11, C, J2 and P, with conditions (L) and (m).

1. *Ripples.* By 7, empty space can carry ripples of curvature that swing in two ways. By C they come in quanta. By 7 and 8 they have no mass.
2. *They pull on everything alike.* In 7 all energy counts, also that of ripples.
3. *Relativity holds* for everything near empty space (11), and things far apart are independent (P).
4. **Known theorem:** at distances much longer than any built-in length, there is only one theory of such ripples that obeys quantum theory and relativity. It is Einstein's, with any matter one likes. (Weinberg 1965. By other roads Feynman, Deser 1970, and Boulanger, Damour, Gualtieri and Henneaux 2001.)
5. *Stars too.* A star is made of pieces that once were far apart (m). So it obeys the same theory. A field that wakes up in it is part of the matter. ∎

**The heart of step 4, checked by computer.** Two ripples meet a piece of matter. Relativity fixes the result up to one number. There are two ways to get it:

| What runs in between | Strength |
|---|---|
| Matter | (weight of matter)² |
| A ripple | (weight of matter) × (weight of gravity itself) |

Both must give the same number. In 40 random cases the shapes agree to six digits. **So gravity weighs itself exactly as it weighs everything else.** *(Agda: `weighs-itself`)* This is what turns the first-order law into the full one.

**Where (L) comes in.** There is one other way three ripples can meet. It has four more powers of momentum, so it brings a length to the fourth power. That is the *b* in R + *b*R³ from turn 1. (L) removes it.

**What is better than before**
- **It holds at every place,** not only at most places. Z is no longer used, so Gemini's first point from Sprint 2, turn 24, is met.
- No pasting, no layer, no tide, no cost of joining.
- Most of it is a published theorem.

**What it costs.** Arrow 11 needs (k). So five results now need (k) as well: 7b, dark, hole, 17 and 18. The number of conditions does not grow.

**Where it can break**
- The known theorem is proved in powers of the strength of gravity, starting from empty space. That the sum describes a star is the usual view in physics, not a proof.
- Padmanabhan (2004) argues that some of these proofs hide assumptions. Deser answered in 2009. The version through the scattering of quanta is the one I rely on.
- It uses scattering in endless space. With dark energy that holds only nearly. This is the seam of steps 6, 8 and 10. Now 7b has it too.
- That 7, 8 and 11 give just the premises of the theorem is our own reading.

## 3. (v) follows from (E)

(v) says: *one neutral vacuum, the same everywhere, in which nothing on one side of a cut has probability zero.*

**Theorem V.** Let nothing be settled in a finite room. Then:
1. **There is one such state.** All alternatives are alike, and the odds add up to one. *(Agda: `one-empty`)*
2. **Nothing possible has odds zero.** Whatever can be seen has at least one of the D alternatives, so its odds are at least 1/D. *(Agda: `nothing-impossible`)*
3. **It is neutral.** The room and the rest are settled together. Turn the inner phase of the room, and turn that of the rest back. Nothing has changed. The same goes for every other move.
4. **It is the same everywhere.** Places are alike, since nothing tells them apart. ∎

**Gemini's three tests**
- *Two vacua, φ = +v and φ = −v.* If a move turns one into the other and everything else with it, nobody can tell which one it is. Then they are the same (1a). If one can tell them apart, a definite one is something settled, and (E) says that there is no such thing.
- *A background charge.* If it is the same number for the whole and nobody can notice it, it is only a choice of zero. If one can notice it, it is settled, against (E). In the script the charge of the room is open, and zero on average.
- *A clock.* For each reading of the clock all alternatives are alike, so 1 and 2 hold as before.

**All 16 results that use (v) already rest on (E).** So nothing is lost, and (v) is no longer a condition.

## 4. Theorem G does not need (E)

**Theorem G′.** Let anything at all be settled about what is seen. Take the state in which all else is alike. Then no small change that leaves the settled part alone moves η × area + visible entropy at first order.

*Proof.* Let D′ be the number of alternatives that are left. Sort them by what is seen. Each *m* that is still open has all its L(*m*) edge alternatives, since nobody in the room can settle anything about the edge: it is just what they cannot ask about. So price = log D′ − [how well the state can be told from the even one]. The second part starts at second order. ∎

The script tries 48 random changes around 12 random settled facts. If something about the edge could be settled, the law would fail. There the proof uses what "edge" means.

**Why this matters.** Before, G spoke of a room with nothing in it. Ours is not like that: about 30 percent of its energy is matter. Now G speaks of rooms with things in them.

**One limit.** The settled facts must be about what can be seen *now*. When something has fallen over the edge, what was settled about it is shared with the edge. Then the full entropy is below the price, and the law is only an inequality.

## 5. What is left of (E), and why it stays

**(E) keeps its old wording:** *in empty space nothing is settled but the room and the viewpoint.*

I had proposed a weaker one, "empty space carries no mark". Gemini showed that it is too weak. It allows two different kinds of empty space, and some odds are zero in each. Then (v) fails, and so does *dark*. *(Withdrawn in turn 5.)*

The Higgs field is no problem for the old wording. Its value is not settled as a fact. It is by far the most likely one, because of how matter behaves. Other values have small odds, but not zero (Gemini, turn 4).

**It cannot be derived.** A world with a settled ether:
- Every small cell of three spins has settled that most of them point one way.
- All other alternatives are alike.
- My script tests twelve clauses in a world of two such cells, and Gemini tested the other three. All 15 hold.
- Yet every cell prefers one direction, with odds ¾ against ¼. So (E) fails, and theorem H with it.

This world is *finite*. So Gemini's question has an answer: also when the room is finite, (E) can fail.

**The reason is simple.** The laws say how things get settled. They do not say what has been settled. Law 2 even protects an ether: once settled, it is a good ground, and it stays.

**Does "nothing gets settled without need" help?** This idea is in Halvor's old book, chapter 13: a preferred direction is a commitment, and one should not make it without need. It would remove the ether. But it would remove stones as well, since the laws do not need them either. So it is too strong as a law.

**Is an ether at least unlikely?** Yes. It takes the same share of the room in every cell. In a room where nothing was settled at first, the odds for it are about e^(−0.7 × number of cells). But our own beginning was just as unlikely. So odds do not settle the matter.

## 6. The new rows

| Id | Laws | Rests on | Conditions |
|---|---|---|---|
| G | 0a 0b 0c 0e 1a 2a 2c | C H J2 | (w) |
| 5, 6, 7, 8, 9, 10, 13 | as before | as before | as before, without (v) |
| 7b | | 7 8 11 C J2 P | (L) (m) |

**9 conditions:** (E) 25, (L) 25, (w) 18, (x) 17, (m) 15, (k) 11, (p) 3, (u) 3, (a) 1. With 15 clauses that makes **24.**

## References
- S. Weinberg (1965), *Photons and gravitons in perturbation theory: derivation of Maxwell's and Einstein's equations*, Physical Review 138, B988
- S. Deser (1970), *Self-interaction and gauge invariance*. N. Boulanger, T. Damour, L. Gualtieri, M. Henneaux (2001), *Inconsistency of interacting, multi-graviton theories*. P. Benincasa, F. Cachazo (2007), *Consistency conditions on the S-matrix of massless particles*. T. Padmanabhan (2004), *From gravitons to gravity: myths and reality*. S. Deser (2009), *Gravity from self-interaction redux*. **These are from memory**
- T. Damour, G. Esposito-Farèse (1993). For the present state: D. Doneva, F. Ramazanoğlu and others, [arXiv:2211.01766](https://arxiv.org/abs/2211.01766). T. Anson, E. Babichev, S. Ramazanov, [arXiv:1905.10393](https://arxiv.org/abs/1905.10393): in the early universe such a field would grow, and then clash with measurements in the solar system

Weinberg's paper and the last two are known from search summaries, not from reading them in full.
