# Can a circulating controller erase the three-dimensional entropy floor?

19 December 2026 · Gap 3, A10.2 · [Exact controls](verify_corner_floor.py) · [Agda exchange gates](../../proofs/agda/RecordGeometry/CornerGate.agda)

**Answer for the specified experiment.** No. In an open cube of side $L\ge2$, total energy $N=L^3$, levels 0 through 3 and the original fresh exchange kernel, let $\delta$ be the corner marginal's total variation distance from the mean-one Gibbs law. For **every** physical law $P$ on this shell,
$$
\boxed{\displaystyle
\Phi(P)\ \ge\
\frac{(\delta-273/L^3)_+^2}
 {9(\sqrt{112}+27\sqrt{24/L})^2}.}
$$
In particular $\liminf\Phi\ge\delta_0^2/1008$ for separation at least $\delta_0>0$ and arbitrary $L\ge r\to\infty$. The constants are conservative. The finite bound becomes useful only when $273/L^3<\delta$. It needs neither stationarity nor a reversible controller. Stationarity is what makes the cost recur.

**What was already known.** The [lattice note, §§1–4](../paper2_curvature/lattice_equilibrium.md) already permits memory and feedback. Its lower orders apply to all such controllers. The reversible object there is the environmental exchange. The proof below is a separate quantitative 3D argument. It uses a signed empirical test to handle a fixed corner mean, even when the desired signal is entirely in higher moments. Section 4 gives an exact reversible feedback implementation and section 5 separates the dilute finite optimization from this limit.

## 1. The cost and its local tests

Before control, each of nine consecutive splitting transpositions per spatial edge has probability $w=(1+9|E|)^{-1}$ and one idle ticket has the same weight. Write $Q=PT$ and $\Phi=[H(Q)-H(P)]/(9w)$ in nats. For each spatial edge define $I_e$ as the sum of $(\sqrt{P(x)}-\sqrt{P(y)})^2$ over its unordered unit transfers, and $J=\sum_e I_e$.

Here is a direct column proof of $J\le9\Phi$. In each output column $y$, for every incoming unit move $x\to y$ pair its weight $w$ with a separate $w$ of the diagonal. There are at most $2|E|$ incoming moves and enough holding mass. The kernel is doubly stochastic, so the entropy gain is the sum of column Jensen gaps for $s\log s$. The gap paid by a pair with probabilities $a,b$ is at least
$$
w[a\log(2a/(a+b))+b\log(2b/(a+b))]
\ge\frac w2\frac{(a-b)^2}{a+b}\ge\frac w2(\sqrt a-\sqrt b)^2.
$$
The first inequality follows by twice differentiating in $(a-b)/(a+b)$ with equality at zero. Omit zero pairs. Both directions contribute. This proves the bound. More generally a **directed physical kernel** that remains doubly stochastic and gives one orientation of every pair at least $\alpha w$ with matching separate holds in its destination column satisfies $9\Phi\ge\alpha J/2$ in the same units. Removing these assumptions changes the problem. A deterministic cyclic permutation can carry current with zero entropy gain. A holding or coverage bound tending to zero also loses the uniform estimate.

Reversing the chain of splittings at an edge swaps its endpoint levels. The squared root-vector distance under this swap is at most $8I_e$. The longest chain has four points, and Cauchy–Schwarz loads its middle link by at most $3+1+1+3=8$. Total variation is at most the root-vector distance. The threshold gate below swaps disjoint adjacent splittings, so its squared root-vector distance is at most $2I_e$.

## 2. Corner versus a uniformly chosen site

For an event $g\subseteq\{0,1,2,3\}$ identify $g$ with its indicator. Write $f_v=E_P g(X_v)$ and $F_i=N^{-1}\#\{v:X_v=i\}$. Then $\sum_{uv\in E}(f_u-f_v)^2\le8J$ by the swap bound. For the ordinary positive graph Laplacian $D$ and corner $o$, Cauchy–Schwarz in the nonconstant eigenspaces gives
$$
|f_o-E_P(g\cdot F)|^2\le (D^+)_{oo}\,8J .
$$
On a path of length $L$ sites the cosine modes $\cos[\pi k(j+1/2)/L]$ for $0\le j,k<L$ have eigenvalues $4\sin^2(\pi k/(2L))$ and squared normalized entries at most $2/L$. These follow by direct substitution with the two open endpoints. On the product box use tensor products. At maximal frequency index $m>0$ each eigenvalue is at least $4m^2/L^2$. At most $(m+1)^3-m^3\le7m^2$ modes have that index. Hence $(D^+)_{oo}\le14(L-1)/L\le14$. This gives $\sqrt{112J}$ for the first error.

## 3. A signed test for the whole empirical law

Mean one holds **for each word**. Put $z$ equal to the positive root of $z^2+2z^3=1$, with $0.65<z<2/3$, and $\pi_i=z^i/\sum_{j=0}^3z^j$. For $a=0,1,2$ define
$$
v_a=\sum_{j>a} z^{j-a-1}(g_j-\pi g),\qquad
m_a=\sum_{j>a} z^{j-a-1}(j-1).
$$
Then $\sum_a v_a(F_{a+1}-zF_a)=g\cdot F-\pi g$ by telescoping, and the analogous sum with $m$ vanishes by the exact mean. Explicitly $m=(1/z,1+2z,2)$ lies in $[3/2,3]^3$. Moreover $|v_a|\le m_a$. Indeed the ratio is the difference between the two conditional averages of g above and below the cut, divided by the corresponding difference of conditional mean levels, which is at least one.

Put $B=1-F_3\ge2/3$, $D_0=\sum_{a<3}m_a F_a\ge1$, $C=(\sum_{a<3}v_a F_a)/D_0$. Define
$$
M_a=(v_a-Cm_a)/B,\qquad
D_a^{\rm pair}=F_a(1-F_0)-F_{a+1}(1-F_3).
$$
The coefficients eliminate an unknown population ratio since $\sum_{a<3}(v_a-Cm_a)F_a=0$. Thus **pointwise**
$$
g\cdot F-\pi g=-\sum_a M_a D_a^{\rm pair}.
$$
Here $|C|\le1$, $|M_a|\le9$. For two histograms, $|\Delta C|\le6\|\Delta F\|_1$ by subtracting the numerators after fixing one ratio. The denominator B gives $|\Delta M_a|\le(27+13.5)\|\Delta F\|_1\le41\|\Delta F\|_1$. The [script](verify_corner_floor.py) checks the cleared identity modulo the exact cubic for 1,904 histogram and event choices. The argument does not assume a typical histogram.

For two independent uniform sites $i,j$, let $h_a$ equal +1 at $(a,b)$ with $b>0$, −1 at $(a+1,b)$ with $b<3$, and zero otherwise. Its average given the word is exactly $D_a^{\rm pair}$, including coincident draws. For distinct sites the endpoint gate $G$ exchanges $(a,b)$ and $(a+1,b-1)$ for all $b>0$. It changes the sign of $h_a$, restores all intermediate sites and changes the histogram by at most $4/N$ in one-norm. [CornerGate.agda](../../proofs/agda/RecordGeometry/CornerGate.agda) checks the 48 local cases and conjugation by a reversible route. Applying total variation to $h_a M_a$ and subtracting its transformed version gives
$$
|E_P h_a M_a|\le9\,\mathrm{TV}(P,GP)+82/N.
$$
The factor 82 comes from half the change of the multiplier. Coincident sites cost at most $9/N$ after averaging.

For each ordered pair take the coordinate path changing x then y then z. Carry the first level to the last edge, apply the gate and undo the carry. By the triangle inequality and invariance under permutations, $\mathrm{TV}(P,GP)\le 2\sqrt8\sum_{e\in path}\sqrt{I_e}$. Every edge is used with probability at most $1/(2L^2)$, since its two other coordinates are uniform and the chance of straddling the specified cut is at most 1/2. The sum of squared loads is at most $3/(4L)$. Averaging gives at most $\sqrt{24J/L}$. Hence
$$
|E_P(g\cdot F)-\pi g|\le27\sqrt{24J/L}+273/N .
$$
Add the corner error, maximize over events and use $J\le9\Phi$. This proves the displayed floor. The only physical law used here was the pre-ticket marginal. Directed currents and memory in the later controller do not enter.

## 4. Which comparison with reversible feedback?

**Full observation.** Let Y be the untouched exterior configuration, and require the controller to preserve the interior total. On a fixed shell the feasible stationary laws are exactly those with $Q_Y=P_Y$. Necessity is immediate. For sufficiency redraw the interior from $P(\cdot\mid Y)$, keeping Y. Use identity on null fibers. This kernel satisfies detailed balance with respect to P and sends Q to P. Therefore the optimal cost with arbitrary Markov feedback equals the optimum with **P-reversible feedback** in this observation model, for each feasible finite problem. This gives comparison constant one. It does not say that the composed chain $TK$ is reversible, nor that an interior-only observer can always implement that redraw.

If “symmetric” means that K itself is doubly stochastic on the physical shell, it cannot lower entropy. Stationarity then requires zero physical entropy gain and the connected exchange graph forces uniform P. Such a benchmark is infeasible for a sustained fixed departure in the large-box limit. The measure in detailed balance matters.

**Local observation and one transfer.** For any positive target P invariant under every noninternal ticket, put
$$
K(y,x)=wP(x)/Q(y)
$$
on internal unit neighbors, using the remainder for holding. It fits because Q already contains these incoming terms. At each word the net correction cancels the environmental drift. Detailed balance holds with weights $P(y)Q(y)$, not necessarily P. When P is proportional on the shell to a function of the interior, all the required ratios are locally available. This implements the shell profiles of [the lattice note](../paper2_curvature/lattice_equilibrium.md) and [the path note](../paper2_curvature/boundary_equilibrium.md). Their upper examples cover small fixed departures, with mean one at the corner. The lower proofs there allow arbitrary feedback, including memory. Thus the orders $1/r$, $1/\log r$, and 1 apply to the ordinary open-box experiment under those hypotheses. The 1D and 2D reach bounds use the exterior arguments there when $L$ greatly exceeds r. The finite inequality above is specific to 3D.

**Explicit 3D comparison independent of an asymptotic construction.** Let $q_*=(7,3,5,1)/16$ and take q on the segment from $\pi$ to $q_*$ at the requested TV separation $0<\delta\le\mathrm{TV}(q_*,\pi)$. Both have mean one. For U uniform on the shell set $P(x)=U(x)q_{x_o}/U_o(x_o)$. Only the corner edges matter, all internal when $r\ge2$. With $L\ge2$ the adjacent count ratios $U_o(k+1)/U_o(k)$ are between $1/6$ and 3. Count single-unit moves to the corner from any other site, irrespective of graph distance, and their inverses. At least $(N-k)/3$ other sites are occupied, and on the reverse side at least $2(N-1)/3$ are not full. Both counts are at most $N-1$. Since $1/16\le q_i\le1/2$, adjacent P ratios in either direction are at most 48. The entropy identity
$$
9\Phi=\sum_{\text{nonidle tickets }g}D_{\rm KL}(gP\Vert P)-w^{-1}D_{\rm KL}(Q\Vert P)
$$
bounds the cost by $6\log(48)/9$ because each word has at most six active unit neighbors. Internal resampling given the interior total is also P-reversible here since the exterior and that total remain unchanged in distribution. Together with the lower bound, this gives a strictly positive uniform comparison for all sufficiently large L even under interior-only access. No sharp prefactor or total apparatus work is claimed.

## 5. The finite optimizer solves a different scaling problem

The old [rational enclosures](verify_stationary_intervals.py) and [Stream B optimizer](../probes_b/stationary_opt_markov_phi.py) use **two units total**, not one per site, and compare against the finite uniform shell. With mean $2/N$ the corner law is $(1-2/N+t,2/N-2t,t)$ with $0\le t\le1/N$. The uniform value is $t_0=2/[N(N+1)]$. Thus TV from uniform is $2|t-t_0|$. For $N\ge3$ the maximum is $2(N-1)/[N(N+1)]$. It first falls below 0.01 at **N=198**. There is no fixed-signal asymptotic optimum along that sequence. A rescaled dilute target is a separate question.

The proofs concern the entropy increment of the physical marginal per expected edge attempt. They require the specified exchange experiment and exact shell. Pricing routes, readout, memory reset, or changing the environment's rates requires additional billing assumptions. No selection of spatial dimension by the two laws follows from this inequality alone.

Replay from the repository root with Agda 2.8.0 and Python 3.10+.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/CornerGate.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_corner_floor.py
~~~
