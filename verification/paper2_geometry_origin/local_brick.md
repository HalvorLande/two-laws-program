# A deterministic clock and a noisy gate are different assumptions

19 December 2026 · A11.1 · [LocalBrick.agda](../../proofs/agda/RecordGeometry/LocalBrick.agda) · [Exact checks](verify_local_brick.py) · [Corner estimate](corner_floor.md)

## 1. A clock with no messages

On an even ring every site holds a direction bit and a data symbol. Neighbors pointing at each other swap data. Everyone flips their own direction bit. The inverse flips first and then swaps. This works even for defective phase fields since the mutually requesting pairs always form a matching. Only radius one is needed. Alternating bits give the usual two brickwork phases. Clock rates agree by construction, and the aligned initial state is an assumption. There is no recurring coordination signal. The model presupposes synchronous update steps. It does not solve distributed synchronization under drift. The same disjoint layers can run independently along lines of a cube, with boundaries holding at a missing neighbor.

For a specified schedule each fixed-time data map is a permutation. All Shannon entropies of the **whole data law** are conserved. Individual sites can change. For initial phase B, conditional evolution is still a permutation and hence
$$
H(X_t)-H(X_0)=I(B;X_t)-I(B;X_0).
$$
For an independent fair phase the net gain lies in $[0,\log 2]$ nats at every time, and the whole trajectory conditioned on its start has entropy at most one bit. This bounds net gain, not the sum of positive increments. From $(2,0,1,1,1,1,1,1)$ the two phases give distinct words at ticks 1,2,3, coincide at 4 and split again at 5. After seeing the first transition the phase is known. Averaging a new phase at every step would silently replenish randomness. Even when a controller intervenes, an invertible environmental permutation conditional on this same binary B gives a per-step marginal gain at most the current remaining uncertainty $H(B\mid X_{\rm in})$. A controller can recreate that uncertainty by discarding correlations. The one-bit trajectory argument assumes uninterrupted evolution or prescribed intervening permutations independent of B.

**Full exchange coverage control.** Pure swaps also preserve the histogram. To remove the objection that redistribution was never offered, color the open cube's edges by axis and lower endpoint parity, six disjoint matchings in sequence. For each matching try all nine adjacent splitting transpositions in lexicographic order on every pair, then repeat the block twice more before advancing. A finite local counter suffices. Each ticket is visited three times per period. On sum two the two effective transpositions compose to a three-cycle, so every initially $(1,1)$ pair returns after three blocks. The all-ones mean-one word returns after every matching. Sampled at full periods it is stationary at zero entropy cost, with fixed non-Gibbs corner and no controller. Even a uniform time sample over the periodic orbit never sees a 3. It is stationary on adjoining the clock. No cold initialization cost or fault tolerance is inferred. Thus local implementation, complete visits and even a uniformly sampled phase do not give the fresh exchange bound. Independent random swaps alone also fix the all-ones word.

## 2. A size-independent positive result for a full sweep

Fix any prescribed order visiting each edge once. At edge $e$ use a fresh independent draw, selecting each of its nine splitting tickets with probability $\theta=p/9$, otherwise idle, $0<p\le1$. Tickets that do not apply hold. The order may be perfectly periodic. Disjoint gates with independent draws can run in parallel, so six matching layers suffice. No control during the sweep. The law before the sweep may come from arbitrary feedback. Write $P,Q$ for its input and output, $\Delta=H(Q)-H(P)$ in nats **per sweep**, and $\delta$ for the input corner TV from mean-one Gibbs on the open cube of [A10](corner_floor.md). Then
$$
\boxed{\displaystyle
\Delta\ \ge\
\frac{(\delta-273/L^3)_+^2}
{\left[\sqrt6+(\sqrt{112}+27\sqrt{24/L})\sqrt{11(9/p+80)}\right]^2}.}
$$
This is a different clock and constant from A10. Each edge gets one opportunity and p expected ticket attempts. A per-expected-attempt-per-edge charge divides this expression by p. There is no claim about controller cost, a sharp coefficient or the origin of fresh draws.

**Proof.** Use $d(U,V)=\|\sqrt U-\sqrt V\|_2$, $I_e(U)$ the sum of squared root differences over unordered unit transfers on e, and $J=\sum I_e$. Expose the draws in order. Write $U,V$ for the successive laws at e and $h_e$ for the entropy increment there.

1. The column pairing in A10 gives $h_e\ge\theta I_e(U)$. Each word has at most two moves with mass $\theta$ and diagonal at least $1-2\theta\ge2\theta$. More precisely $h_e\ge\theta B_e(U)/2$ for $B_e=\sum (a-b)^2/(a+b)$ on these pairs, omitting double zeros. Joint convexity of squared root distance gives $d(U,V)^2\le2\theta I_e(U)\le2h_e$, since the ticket mixture counts both orientations. Joint convexity follows by Cauchy–Schwarz on the square-root products. Also $\mathrm{TV}\le d$.
2. The update at e contracts $I_e$. Fix the other sites and the local sum. Along the splitting chain each new mass is an average of itself and its left and right neighbors with weights $1-2\theta,\theta,\theta$, clamping past each end. Apply joint convexity to adjacent outputs using the same three shifts. Each shifted list of links is a subset of the old links plus zero terms. Updates on disjoint edges also contract $I_e$, since each constituent permutation maps its links bijectively to themselves as a set.
3. A later touching edge f can increase $\sqrt{I_e}$ by at most $2d(U_f,V_f)\le2\sqrt{2h_f}$. Indeed the incidence map along splitting paths has norm at most 2 by $(a-b)^2\le2a^2+2b^2$ and degree at most two. Thus
$$
\sqrt{I_e(Q)}\le\sqrt{h_e/\theta}+2\sqrt2\sum_{f>e,\ f\sim e}\sqrt{h_f}.
$$
Here $f\sim e$ denotes distinct edges sharing a vertex. There are at most ten. Cauchy–Schwarz bounds the square by $(1/\theta+80)(h_e+\sum_{f>e,\ f\sim e}h_f)$. Each increment occurs at most eleven times, so $J(Q)\le11(9/p+80)\Delta$.
4. Only three updates affect the corner marginal, so its total drift is at most $\sqrt{6\Delta}$. Apply **only** the spatial inequality of A10 §§2–3 to Q, namely $\delta(Q)\le273/L^3+(\sqrt{112}+27\sqrt{24/L})\sqrt{J(Q)}$. This proves the stated result. Disjoint-layer commutation is used only for fresh independent gates. Marginal fire probabilities without independence do not justify the sequential law.

Hence a positive 3D floor is compatible with **deterministic timing**. The sufficient ingredient here is fresh conditional mixing with matched holds and redistribution coverage. Timing jitter itself is neither necessary nor, with the wrong gates, sufficient.

## 3. Audit of the B10 probes

- The Agda inverse and flux lemmas are finite algebra. Its clock theorem fixes a positive rational clock and ignores L. It permits a different denominator for each L if the premise changes. The Python clock is a single involution with a size parameter. It does not model simultaneous neighboring attempts or prove a synchronization price. A reversible enlarged device can induce a reset on its data by swapping with a prepared blank. Double stochasticity on the reduced system needs justification.
- The integer tail count is correct for uniform counting on binary words. Independent fair ties yield that law. Even exchangeability and fair individual marginals let a single fair hidden bit determine all 400 answers, missing the frequency band surely.
- On B10's nonuniform four-state example the soft current is $0.06$ per edge and the stationary forward/reverse log ratio average is $0.06\log(3\cdot4\cdot7\cdot7)$. This measures path asymmetry under ordinary reversal. Work requires extra physical assumptions. The exact stationary marginals agree. A simulated TV of 0.000910 is a sample statistic. Conditional entropy given the visible state is not conditioning on separate private memory.
- A stronger negative control uses a fresh fair private sign per step to choose the soft flux or its transpose. Averaging returns the reversible kernel **exactly**, so all visible finite paths have the same law as the reversible process. Given the sign, the next-step distributions differ and the conditional entropy is strictly smaller by strict concavity. This also explains why even path data need an observation model.

The Agda file checks pointwise reversibility and the two-seed support. The entropy inequalities are analytic. Python verifies exact finite controls including rational comparisons on 3,823 words. For clarity, $I\le B\le2I$ and triangular discrimination between successive laws is at most $2\theta B$ by convexity, which is four times the rational lower estimate $\theta B/2$. The sharper root-distance step uses $I$, not that rational proxy.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/LocalBrick.agda
if ($LASTEXITCODE) { throw 'A11 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_local_brick.py
if ($LASTEXITCODE) { throw 'A11 clock failed' }
~~~
