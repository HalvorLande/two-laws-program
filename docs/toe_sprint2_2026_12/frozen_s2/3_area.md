# Why a cut has a price in area, and why the net must answer: the proofs

**Frozen in turn 27.** **Sprint 2, version of turn 11. Opus 5.6.**
- Sections 1 to 4 were attacked by Gemini in turn 8. The algebra held. Two wordings are corrected: contact (section 1) and tilted snapshots (section 4).
- Section 5 (theorem F) was attacked by Gemini in turn 10. It held. Two ways out and a sharper condition for weak gravity are added.
- Sections 7 and 8 (theorem G and the short step 5) were attacked by Gemini in turn 12 and held. One point is added: "flat cut" must mean the edge of a viewpoint's patch.

**Picture.** A net of *places*. Some places *touch*: there is a *link* between them. *S(A)* is the entropy of a set *A* of places. A link is *cut* by *A* if one end is in *A* and the other is not.

## 1. Theorem D: the price of a cut is the sum over the links it cuts

**Premises**
- **Contact.** What does not touch shares nothing, whatever else is known. *Exactly:* if no place in *A* outside *B* touches a place in *B* outside *A*, then S(A) + S(B) = S(A ∪ B) + S(A ∩ B).
- **W.** The whole is settled. *Exactly:* S(whole) = 0, and S(A) = S(everything outside A). In quantum theory the second follows from the first.
- No three places all touch each other. (True for the square and the cubic net.)

Let *I(x, y)* = S(x) + S(y) − S(x and y) be what two places share.

**Theorem D.** For every set *A*: S(A) = sum over the links cut by *A* of ½ I(x, y).

**Proof.**

*What two places share does not depend on what else is known.* Let I(x, y | C) = S(xC) + S(yC) − S(xyC) − S(C). Claim: it is the same for every *C* that does not contain *x* or *y*. Add one place *z* to *C*. Always
> I(x, y | Cz) + I(x, z | C) = I(x, z | Cy) + I(x, y | C).

Among *x*, *y*, *z* some pair does not touch. If it is *x*, *z*, both terms with *z* are zero by contact, and the claim follows. The same goes for *y*, *z*. If it is *x*, *y*, both sides of the claim are zero.

*Adding one place.* By induction S(xA) = S(A) + S(x) − sum over *y* in *A* of I(x, y).

*Two parts.* By induction S(A) + S(B) − S(A ∪ B) = sum of I(x, y) over all *x* in *A* and *y* in *B*. Pairs that do not touch give zero.

*Settled whole.* Take *B* = everything outside *A*. Then S(A ∪ B) = 0 and S(B) = S(A). So 2 S(A) = the sum over the links that are cut. ∎

Checked line by line in `proofs/agda/Opus/S2_AreaLaw.agda` (`context-free`, `add-one`, `two-parts`, `area-law`, `only-links`). For six nets the script computes *all* functions that satisfy the premises. They have exactly one free number per link.

**Contact is a strong premise** (Gemini, turn 8). The old wording "except through what lies between" was too weak: a chain in which each place copies its neighbour satisfies it, and theorem D fails there. In a settled whole, exact contact means that nothing at all is shared at a distance. The lowest state of a spin chain, the GHZ state, the cluster state and the toric code all break it. So contact describes the bare links only. **That the world consists of such links plus matter that is independent of them is an assumption about its structure.** It does not follow from locality.

**What each premise does**

| Without | What is added |
|---|---|
| W | A price per place: a term that grows with volume |
| Contact | Nearly everything is allowed (31 free numbers instead of 7 for six places) |
| "No three all touch" | Extra terms for the points where four places all touch, never for volume |

**From this to C1**
- *N:* each link shares a finite amount.
- *Law 1:* links that cannot be told apart cost the same. Then the price is η × (number of links that are cut). That number is what we call area.
- *Visible entropy* is everything that does not obey contact: matter and radiation, whose parts can be far apart and still share something. If it is independent of the links, the two are added. That is C1.

## 2. No cap on all states

C1 is **not** a cap. It says price + visible entropy, and visible entropy may grow with volume. A cap by area for *all* states cannot be had together with quantum theory and independent places:

Let *m* independent places with at least two clear alternatives each lie behind a cut, and as many in front of it. By Q there is a state with entropy *m* × log 2 across the cut. It is a sum of states that have no entropy at all. With *m* large enough it breaks any cap that grows with area only. ∎

So a principle that forces a cap must break either Q or independence. In known physics it is independence that breaks: too much matter in one place makes a black hole. That is a consequence of gravity. It cannot be put in as a reason for it.

## 3. Theorem E: the smallest cut decides when everything in between is settled

**Picture, read from Law 0.** Viewpoints are places. Living measures between them are shared pairs on the links. Playing out a choice means that a place projects its ends of the links onto one state, its outcome. Two parties are still open: the side, and the outside.

**Theorem E.**
- (a) Whatever the outcomes are, side and outside share at most the sum of log *d* over the links of *any* cut between them, where *d* is the size of a link.
- (b) With matter at the places: at most this sum + log (number of states that the matter shares across the cut).
- (c) If the outcomes are drawn without preference and the links are large, equality holds, with the entropy of the matter in place of its number of states: S = smallest value of (price of the links + visible entropy) over all cuts, islands included.

**Proof of (a) and (b).** A cut divides the settled places into an inner and an outer group. The state that is left is a matrix M = M(inner) × M(outer). The index in the middle runs over the links that are cut, and over the states of the matter that is shared across it. So the rank is at most the product of their sizes, and entropy is at most the logarithm of the rank. ∎

(c) is a result by Hayden, Nezami, Qi, Thomas, Walter and Yang (2016). The script tests it on small nets.

**If nothing in between is settled, the rule is false.** Then the edge itself decides, also when there is a narrower place further out.

## 4. Step 5 of the chain needs less than C2

C2 has two parts: the *smallest* cut on a snapshot, and the *largest* of these values over all snapshots. Theorem E is about the first part. The second part is not needed for step 5, if C2 is replaced by:

> **C2-flat.** On every flat snapshot that contains the edge, tilted ones included, the full entropy of a side is at most η × area + visible entropy, for every cut that encloses the side. In empty space, equality holds for flat cuts.

The proof of step 5 becomes shorter (line numbers from `2_step5_proof.md` (frozen, Sprint 1)):
- **Lines 1, 4, 8, 9** as before.
- **Line 2** is now part of the premise, together with (f) for a flat snapshot.
- **Line 3.** Let *c′* be the flat cut *c* moved outward on the same flat snapshot. For the change +*ε*: full entropy ≤ G₀ + *ε* D(c′). For −*ε*: full entropy ≤ G₀ − *ε* D(c). Both add up to at least 2 G₀ − constant × *ε*². So D(c) ≤ D(c′) + *h*.
- **Line 5** (bent snapshots) is not needed.
- **Line 6.** Use line 3 for the opposite change too: D(c) = D(c′) when *h* → 0. No average, no Hahn-Banach. This holds on every tilted snapshot, so for all steps *r(s, 1)* with |*s*| < 1. By smooth response (w) it also holds along the light front, |*s*| = 1, and that is what line 8 needs (Gemini, turn 8).
- **Line 7.** The walk goes in a spacelike direction, so it runs away from the change. The lightlike case does not occur, and condition (t) is not needed.

C2-flat is **not** a consequence of C2, because C2 takes the largest value and this is a bound on each. In the chain the two agree at first order. **When gravity changes strongly with time, C2-flat is false** (Gemini, turn 8). So it can replace C2 in step 5, but not in steps 17 to 19.

## 5. Theorem F: cuts that tie must answer alike

Two cuts *e* and *o* cost the same in empty space. A small change of size *ε* moves the price of *e* by *ε* D(e), and that of *o* by *ε* D(o), at first order. Let *N* equal regions of this kind stand side by side, far apart.

**Premises**
- **Sharp.** The smallest cut decides, up to a blur that grows more slowly than *N*. *Exactly:* the full entropy is at most the price of each cut, and equals it in empty space, up to b(N) with b(N)/N → 0.
- **Far-apart effects add.** The effect of small changes in all *N* regions on the full entropy is the sum of the effects of each alone, up to b(N).
- **Q**, for a change in *one* region and its exact opposite: the two entropies add up to at least twice the unchanged one, less a constant × *ε*² (line 1 of step 5).

**Theorem F.** Then D(e) = D(o) for every small change.

**Proof.** Let S₀ be the full entropy in empty space, and s(±) that with one region changed. Suppose D(e) < D(o). (If it is the other way round, use the opposite change.)
- *Sharp:* with +*ε* everywhere, cut *e* gives at most N(G + *ε* D(e)) + b. With −*ε* everywhere, cut *o* gives at most N(G − *ε* D(o)) + b. And S₀ ≥ N G − b. All up to second order in *ε* for each region.
- *Effects add:* N (s(+) + s(−) − 2 S₀) ≤ the sum of these two, less 2 S₀, plus 2b.
- *Q:* the left side is at least −N × constant × *ε*².

Together: *ε* (D(o) − D(e)) ≤ constant × *ε*² + 6 b(N)/N. Let *N* grow, and then let *ε* go to zero. ∎

The bookkeeping is checked in `proofs/agda/Opus/S2_MustAnswer.agda` (`hides`, `no-gap`).

**In weak gravity the blur must grow more slowly than N^(3/4)** (Gemini, turn 10). With *ε* fixed, many regions together would collapse to a black hole. So *ε* has to shrink faster than N^(−1/4), and still be much larger than b(N)/N. A blur like √N leaves room for that.

**What it means for the net.** D is the change of price: η × (change of area) + change of visible entropy. So

> **η × [change of area at *o* − change of area at *e*] = − [change of visible entropy at *o* − change of visible entropy at *e*].**

If the net is fixed, the left side is zero. Then no change can touch *o* without touching *e* in the same way, and there is no movable matter in between. **So with matter in between, one of three things is true:**
1. the smallest cut does not decide sharply,
2. effects of far-apart changes do not add up, or
3. the net answers to the matter. This is the core of gravity.

**Two ways out** (Gemini, turn 10). The theorem says nothing if
- **no two cuts tie** in empty space, as on a fixed net where areas grow quickly outward, or
- **the visible empty space shares nothing across the cut.** Then a small change has no opposite.

In flat space with real matter neither is open.

**All three occur** (script, one matter bit in each region, an exact formula tested against real random outcomes):

| Net | Sharp? | Far-apart effects add? |
|---|---|---|
| Fixed, one common outcome for all regions | Yes. The missing amount grows like √N, with the factor that the normal distribution gives | **No.** One region alone feels the average of the two cuts. All together feel the cheaper one |
| Fixed, one outcome for each region | **No.** About 0.45 is missing for each region | Yes, exactly |
| Fixed, blocks of 10 to 3000 regions | The larger the blocks, the more so | The larger the blocks, the less so |
| Answers with exactly the amount above | Yes | Yes |
| Answers with half, or one and a half times the amount | Yes | **No** |

**A correction to the scaling argument of turn 8.** It said that for changes in *all* regions the two entropies must add up to at least twice the unchanged one, less N × constant × *ε*², as an exact theorem of quantum theory. That holds for one region. For all regions at once, the change and its opposite do not cancel: products of *ε* from different regions are left over, about N² of them. For N = 10000 and *ε* = N^(−1/3) the sum lies 891 below, while the bound would allow about 179. The bound needs that far-apart effects add.

## 6. A gap in the frozen proof of step 5

Line 4 of `2_step5_proof.md` (frozen, Sprint 1) puts *N* copies side by side and says that they "count independently by V3". What it uses is that their effects on the **full** entropy add. V3 does not say that. V3 excepts "differences that no finite viewpoint can see", and the full entropy is about just those. A fixed net with one common outcome shows that the step can fail. **So step 5 needs "far-apart effects add" as a premise of its own,** or a stronger V3. In known examples of gravity it holds, because the outside description is itself made of independent far-apart parts. Gemini checked in turn 10 that neither a sum nor a product of small changes closes the gap with V3 alone. **Section 8 closes it in another way.**

## 7. Theorem G: why the net answers

### The principle

Law 2 asks that whatever gives one alternative the edge over another must be found in what has already happened (*Localizability Requirement* in `foundations_reality.tex`). Without such a ground they tie, and ties stay open. Applied to odds:

> **O. Given what has been settled, nothing else is preferred.**

*Exactly:* the odds for what is open do not change under any reversible change that leaves everything settled as it is.

**What this says about empty space.** Suppose that nothing is settled on one side of a cut, except how much room there is: D alternatives. Then no reversible change of this room may matter. In quantum theory only one state is like that, the uniform one, 1/D.

> **O for empty space.** In the *full* description of a side, all D alternatives are alike.

**The reading "empty = nothing settled but the room" is an input about the world.** It does not follow from Law 2.

### The account of a cut

What is visible behind a cut *c* sorts the alternatives into groups. If one sees *m*, W(*m*) alternatives are left: the room of the links. The price of the cut is

> price = visible entropy + average of log W.

So area × η means log W, the room of the links. It is allowed to depend on the matter. Whether it does is what we want to know.

### The theorem

**Theorem G.** Assume O for empty space, and let *c* be a cut that gives a full account: what is visible behind it and the links across it together make up all D alternatives. Then:
1. **The net answers.** The visible odds in empty space are W(*m*)/D. So **log W(*m*) − log(odds of *m*) = log D for every *m***: what the matter costs, the links pay.
2. **No first-order change.** For every small change, η × δ(area) + δ(visible entropy) = 0.
3. **Unbeaten.** For every state, price = log D − [how well the state can be told from empty space behind *c*]. *(Relative entropy.)* The full entropy is never above the price.
4. **Second law.** Let the far cut enclose more matter than the near one. Then price(near) − price(far) = what can be told behind the far cut and not behind the near one. **This is never negative.**

**Proof.**
- *1:* count. *m* has W(*m*) of D equal alternatives.
- *3:* insert log W(*m*) = log D + log(odds of *m*) into the price. What is left is minus the relative entropy. The full entropy is at most the visible entropy plus the average entropy of the links, and W alternatives carry at most log W.
- *2:* the relative entropy has its minimum, zero, in empty space. So it starts at second order.
- *4:* 3 twice. Whoever sees less can tell less. ∎

**A version without the exact account.** One needs only that the full entropy is at most the price of the cut, and equal to it in empty space, up to a blur b(N) for *N* regions. A small change of the uniform state is (1 ± *εb*)/D, and its entropy is at least log D − *ε*². Changes in independent regions add up by themselves. So

> |D(c)| ≤ *ε* + b(N)/(N*ε*) → 0, if the blur grows more slowly than *N* (N^(3/4) in weak gravity).

*(Bookkeeping in Agda: `S2_NothingPreferred.agda`, `hides`, `never-falls`, `second-law`.)*

### Why this is not a restatement

- **"No cut may beat another" would be one.** At first order it says D(e) = D(o) in other words. As a rule for all states it is false: with a real lump of matter between the cuts, the far cut is strictly cheaper (point 4). That is needed for black holes.
- **O says nothing about cuts, areas or matter.** It speaks of odds only.
- **It can fail.** Take a fixed net with uneven odds for matter. Then some alternatives are preferred in the full description, and nothing that has happened gives a ground for it.

**The argument in one sentence:** *to someone who sees only a part, empty space looks uneven (V1: accelerated viewpoints find it warm), but in the whole nothing is preferred, so the unseen part, the links, must make up the difference.*

### The viewpoint must be on the books

If *nothing at all* is settled, visible things cannot be an exact part of the full description. In the uniform state ⟨*ab*⟩ = ⟨*ba*⟩ for all measurements. Then warmth and boosts would do nothing, against V1. In the script, raising and lowering a two-level piece of matter both give ⅓, but warm matter needs ⅔ and ⅓.

The way out is known from de Sitter space (Chandrasekaran, Longo, Penington and Witten): count the viewpoint's own clock as well. When the matter is raised, the clock pays, and the room of the links stays the same. **Once the clock is settled over a wide range, the right values come back,** with an error of about 1/(number of ticks). So O has to be read as: nothing is settled but the room *and the viewpoint*. Theorem G then holds for all changes that leave the clock alone, since the state is still uniform for each clock reading. Law 0 says that whatever appears, appears to a finite viewpoint. Here that is not decoration.

### When known gravity has such an empty state

O needs a state with more entropy than all others, and it must be the empty one. In known gravity, with one mass:

| Dark energy | Entropy of all horizons when mass is put in |
|---|---|
| Positive | Always falls, first by 2π × mass × radius. That is exactly the thermal cost. The largest possible mass leaves two thirds |
| Zero or negative | Grows without limit. **There is no such state** |

**So O, taken exactly, needs positive dark energy that never fades away.** The link between finite room and positive dark energy was proposed by Banks and Fischler and worked out by Bousso (2000). In worlds without it O fails, although gravity can hold there. **So O is sufficient, not necessary.** Theorem F covers the other worlds.

## 8. Step 5 with O

**Premises:** Q, V1, V2, V3, (w), (v), and
- **O** for empty space,
- **own edge:** the full entropy of a side is at most the price of its own edge, and equal to it in empty space, up to a blur as above.

1. Change *N* far-apart places by (1 ± *εb*). By O the full entropy falls by at most N*ε*².
2. By *own edge* it is at most the price: N G₀ ± N*ε* D(c), up to the blur.
3. Hence **D(c) = 0 for every flat cut.**
4. Lines 8 and 9 of the frozen proof follow as before.

**What falls away:** the best snapshot, bent snapshots, the average over steps, the walk to far away, the tilting (t), and "far-apart effects add" as a separate premise. Of C2 only *own edge* is used. **What is new:** O, which holds only in a world with finite room. A flat cut is then the edge of a patch much larger than the experiment.

## 9. Where it can break

- **The net is put in.** Why there are places, and which ones touch, is not explained. That the number of links is the area of a smooth space (V1) is not explained either.
- **That the links are the same in every state** ("the price η is the same in every state") is an input.
- **"In between is settled" was chosen because we know the answer.** Nets of this kind were invented to model gravity. The reading from Law 0 is ours, and it is a reading.
- **"Without preference" is needed for (c).** A lucky outcome can leave more shared than the entropy of the matter: 3.47 instead of 0.24 in the script, with probability 0.03. The bounds (a) and (b) hold always.
- **"Largest over all snapshots" is not explained.** The net is a picture of one moment.
- **"Empty = nothing settled but the room" is the point where physics comes in.** For de Sitter space it agrees with what is known. In flat or negatively curved worlds it is false.
- **Which cuts give a full account?** A small sphere in the middle of an empty patch has less area than the horizon, so it cannot count all D alternatives. Theorem G holds for cuts that do, for example those along the horizon. We have no rule that says which ones do.
- **Theorem G is silent about cuts that cost more than the full entropy already in empty space.** On a fixed net where areas grow quickly outward, O can hold and nothing answers. So flat ties are still an input, through (f).
- **Theorem G says how much the links pay, not how.** No mechanism is given.
- **Uneven visible odds come from V1.** If empty space looked even to everyone, a fixed net would do.
- **Theorem F is a choice between three, not a derivation of gravity.** "Sharp" and "far-apart effects add" are premises there.
- **The table in section 5 is one model:** one bit of matter in each region, one kind of link. The theorem does not depend on it.
- **"Far-apart effects add" is not the same as "far-apart regions share little".** In the fixed stiff net the regions share only about √N in total, less and less for each region. Still the effects do not add.
- **How sharp the rule is.** With links sideways, the amount missing in a tie stays at about ½ however many copies stand side by side (up to 4 tested). Without them it grows with the number of copies, and then line 4 of step 5 fails.
- **Steps 17 to 19** need C2 itself.

## References
- P. Hayden, S. Nezami, X.-L. Qi, N. Thomas, M. Walter, Z. Yang, [arXiv:1601.01694](https://arxiv.org/abs/1601.01694): random nets
- T. Grover, A. M. Turner, A. Vishwanath, [arXiv:1108.4038](https://arxiv.org/abs/1108.4038): local contributions to the entropy, in three dimensions
- I. H. Kim, T.-C. Lin, D. Ranard, B. Shi, [arXiv:2404.05867](https://arxiv.org/abs/2404.05867): what follows from a strict area law in two dimensions. It also suggests that matter with a one-way flow along its edges cannot obey one, if each place has finitely many states. In our picture such matter belongs to the visible entropy
- C. Akers, G. Penington, [arXiv:2008.03319](https://arxiv.org/abs/2008.03319): the rule of the smallest cut needs corrections when two cuts compete
- T. Jacobson, [arXiv:1505.04753](https://arxiv.org/abs/1505.04753): small balls of empty space have the most entropy at fixed volume, and Einstein's equation follows. **The closest forerunner of theorem G**
- V. Chandrasekaran, R. Longo, G. Penington, E. Witten, [arXiv:2206.10780](https://arxiv.org/abs/2206.10780): empty de Sitter space as the state of largest entropy, with the observer counted
- R. Bousso, [arXiv:hep-th/0010252](https://arxiv.org/abs/hep-th/0010252): positive dark energy limits all entropy that can be observed. T. Banks, [arXiv:1710.01211](https://arxiv.org/abs/1710.01211): matter as a lack of entropy in de Sitter space
- D. Jafferis, A. Lewkowycz, J. Maldacena, J. Suh, [arXiv:1512.06431](https://arxiv.org/abs/1512.06431), and D. Harlow, [arXiv:1607.03901](https://arxiv.org/abs/1607.03901): the full generator is area plus the visible generator
- A. Wall, [arXiv:1105.3445](https://arxiv.org/abs/1105.3445): the second law for horizons
- Theorem D goes the other way, from contact to the area law. Its proof is close to a known theorem on Markov fields (Hammersley and Clifford), so **it may be known**
