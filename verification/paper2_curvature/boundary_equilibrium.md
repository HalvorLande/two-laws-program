# How far can a boundary controller keep a store out of equilibrium?

**A controller confined to a fixed number of cells cannot maintain two macroscopic regions of different energy density in this exchange model.** Even with unlimited memory and feedback, its effect on the energy of a prefix is bounded by the energy capacity of its support. Far from the apparatus, local observations approach the Gibbs law. At the apparatus itself, sustaining a fixed departure requires a positive rate of entropy removal.

There is a sharp qualification. When the controller can reach $k$ cells and $k$ grows, a physical entropy increase of order $1/k$ per unit of local time suffices for a stationary nonthermal endpoint. No controller of that reach can sustain a fixed departure at a smaller order. The construction holds the endpoint mean energy at exactly one and moves at most one energy unit at a time. It draws no energy from outside the store.

This answers the [concentration question from the active-observation experiment](active_observation.md). The result is about a **one-dimensional, uniformly clocked, bounded-energy exchange system**. Its proof depends on the order structure of a path.

| Question | Conclusion | Where to check |
|---|---|---|
| Can a fixed boundary apparatus sustain a large hot or cold region? | The energy of every prefix stays within $3(k-1)$ of a coupled free store. | [Order proof](../../proofs/agda/RecordGeometry/BoundaryOrder.agda) and [kernel checks](boundary_order.py) |
| Does small entropy increase force local Gibbs statistics? | Yes for fixed reach. More generally $k\Phi\to0$ suffices. | §§2–3 and [entropy audit](boundary_entropy.py) |
| Can continued intervention keep the distant interior nonthermal? | Every fixed window receding from a fixed controller becomes Gibbs, even with no imposed entropy budget. | §4 |
| Could a mixture of temperatures evade this argument? | A smooth profile can be cheap instantaneously, but it drifts on untouched sites. | §5 and [profile test](boundary_profile.py) |
| What changes when reach grows? | There is an exact stationary construction with $\Phi\le 2/[9(2k-1)]$. | §6 and [controller test](boundary_reach.py) |

## 1. The controller can move energy inside its region but cannot move the cumulative profile arbitrarily far

There are $n\ge2$ cells in a path, each with level $x_i\in\{0,1,2,3\}$, and $\sum_i x_i=n$. Before each environmental tick let the physical law be $P$. Independently of the past, choose one of $1+9(n-1)$ equally likely tickets. One is idle. For each edge there are nine attempts, each interchanging just the two splittings
$(a,b)\leftrightarrow(a+1,b-1)$ with $a<3$ and $b>0$. Write $T$ for this kernel,
$w=1/[1+9(n-1)]$ and $q=9w$ for the probability of addressing one specified edge.

After the tick a controller may do anything to the first $k$ cells, $1\le k\le n$, preserving their total. It can have memory, randomization and observations. We require the next tick to remain fresh. No outside store can lend or borrow energy, including across tick boundaries. Stationarity means the physical distribution just before each environmental tick is the same. The controller itself need not be Markovian. A uniformly sampled phase of a periodic regime is allowed. A measurement conditioned on a special phase may have different statistics.

### A coupling valid at every time

For cumulative energies $S_j(x)=\sum_{i\le j}x_i$, including $S_0=0$, a unit transfer across edge $j$ changes only $S_j$. Its allowed interval is

$$
 \max(S_{j-1},S_{j+1}-3)\le S_j\le\min(S_{j-1}+3,S_{j+1}).
$$

The same physical transition kernel can be sampled by proposing each pair $(j,+1)$ or $(j,-1)$ with probability $w$, holding otherwise and rejecting illegal moves. Each legal direction corresponds to exactly one ticket at the current word. **An original transposition can reverse two ordered inputs.** Treating the original ticket itself as an order-preserving map would invalidate the argument. If a controller is told the ticket after the move, one can sample the original label conditionally on the input and realized transition to reproduce the joint law.

For a common directed proposal, ordered profiles remain ordered. Distinct integer heights cannot cross in a one-sided unit move. At equal heights the allowable upper and lower bounds increase with the neighbors. A move up allowed below is allowed above at a tie, with the reverse implication for a move down. Adding a constant to the whole height profile commutes with each proposal.

Start $X$ and a free copy $Y$ at the same word and couple all directed proposals. Put $W=3(k-1)$. By order and translation the two comparisons $S(X)\le S(Y)+W$ and $S(Y)\le S(X)+W$ survive every proposal. Every control operation leaves heights from $k$ onward unchanged. All earlier heights lie in $[0,W]$. Thus, simultaneously for all $t,j$,

$$
 \boxed{|S_j(X_t)-S_j(Y_t)|\le W.}
$$

This deterministic step is proved for arbitrary legal histories in [BoundaryOrder.agda](../../proofs/agda/RecordGeometry/BoundaryOrder.agda), including the case $k=1$. The equality of kernels and probabilistic consequences are separate arguments. [The finite audit](boundary_order.py) compares both kernels on every word of length two through six. It also solves an 88-state controller that switches which side of the first pair it favors according to past and present readings. The exterior mean currents vanish exactly even though the adjacent mean levels need not agree.

### Stationary energy concentration now follows without an entropy premise

The free chain is symmetric, aperiodic and connected on the shell. The [connectivity argument](history_equilibrium.md) uses successive unit transfers. Start the controlled copy in its stationary regime. The free marginal converges to the uniform shell $U_n$. Taking a subsequential limit of the joint laws gives a coupling of $P$ and $U_n$ with the simultaneous bound above.

For an interval $B$ of $m$ sites the energy discrepancy is at most $D_B=2W$, improved to $W$ for a prefix or suffix and zero for the whole path. Write $E_B=\sum_{i\in B}X_i$. Exchangeability and the fixed sum give the free variance
$\operatorname{Var}_{U_n} E_B=\operatorname{Var}_{U_n}(X_1)m(n-m)/(n-1)\le 2m$, since $X_1^2\le3X_1$ and its mean is one. Consequently, if $\epsilon m>D_B$,

$$
 P(|E_B/m-1|>\epsilon)\le
 \frac{2m}{(\epsilon m-D_B)^2}.
$$

The sharper bound $2\exp[-2(\epsilon m-D_B)^2/(9m)]$ also holds. Condition on the free histogram and expose a sample without replacement. After draw $j$ the change in the conditional expected sum is the draw minus the previous remaining mean, multiplied by $(n-m)/(n-j)$. Its conditional range has length at most three. The exponential moment of each centered increment is at most $\exp(9t^2/8)$ by convexity on that range. Iterate and optimize in $t$. The whole-path case is deterministic. A union bound even rules out a fixed density shift **anywhere** on intervals of macroscopic length for $k=o(n)$.

The result controls energy density. It still permits a controller to change the relative frequencies of different levels at a fixed energy. Ruling out that possibility needs the exchange statistics.

## 2. Hidden exchanges charge a sum of local imbalances

Measure the physical increase in Shannon entropy in nats per expected incident ticket,

$$
 \Phi=\frac{H(PT)-H(P)}{q}.
$$

For an independent hidden ticket whose label remains inaccessible, this is a lower bound on the sustained entropy removal needed by a cyclic observer. The [entropy ledger](active_observation.md) explains the required assumptions about fresh inputs, discarded outputs and persistent memory. We price the physical law here. The total engineering cost can be higher. In particular an accessible copy of the ticket changes the thermodynamic accounting.

For any law $\mu$ of a contiguous string, define

$$
 I_i(\mu)=\sum_{\{x,y\}\text{ joined across }i}
          (\sqrt{\mu(x)}-\sqrt{\mu(y)})^2,
 \qquad J(\mu)=\sum_{i\text{ internal}}I_i(\mu).
$$

Each unordered, single-unit change counts once and all other levels agree. Summing out outside sites cannot increase an internal $I_i$, by the reverse triangle inequality for Euclidean norms.

**All edges can be charged at once.** Group the nine local tickets into two permutations per edge by the parity of the lower first level $a$. Within each group the transpositions have disjoint supports. Replacing each group by its simultaneous permutation with weight $w$ and transferring redundant holds to idle gives the same $T$. The resulting idle weight $[1+7(n-1)]w$ is enough to match each of the $2(n-1)$ permutations with its own idle weight $w$.

Apply entropy concavity to those fair pairs. For swapped probabilities $A,B$ their contribution to the increase is at least

$$
 2w\left[A\ln\frac{2A}{A+B}+B\ln\frac{2B}{A+B}\right]
 \ \ge\ w\frac{(A-B)^2}{A+B}
 \ \ge\ w(\sqrt A-\sqrt B)^2.
$$

The first inequality follows by differentiating the binary entropy, with zero pairs omitted. Summing gives

$$
 J(P)\le 9\Phi .
$$

This estimate pays for all exchanges from one entropy budget. Using one local bound separately on every edge would lose a factor of the observation length.

## 3. A fixed departure from Gibbs costs at least order one over the reach

Let $\pi_j=z_*^j/\sum_{a=0}^3 z_*^a$ have mean one, so $z_*\simeq0.6573$ and $\beta=-\ln z_*\simeq0.41962$. The positive root is unique because the mean increases strictly with log fugacity.

**Theorem.** For stationary laws on growing paths, if $k\Phi\to0$, the distribution of every specified window of fixed length $r$ converges in total variation to $\pi^{\otimes r}$. The window can move with $n$. Thus for any fixed positive separation from that Gibbs product the limiting inferior of $k\Phi$ is strictly positive.

### Why observing four sites in a large block suffices

Consider a block of length $m\to\infty$ with law $\mu$, energy density tending to one in probability, and $mJ(\mu)\to0$. Let $F=(F_0,F_1,F_2,F_3)$ be its random empirical frequencies. We show local Gibbs convergence without assuming independence.

1. Swapping the **whole** levels of two neighbors reverses the chain of splittings of their fixed pair sum. Its total variation cost is at most $2\sqrt{2I_i(\mu)}$. Indeed total variation is bounded by the Euclidean distance between square roots. For each directed reversal, Cauchy–Schwarz bounds the squared change of the root by the path length times the sum of squared changes along the path. A chain has at most four points. The greatest total load on one link is eight, coming from the two length-three paths and the two length-one paths through the middle link of a four-point chain.
2. Any two sites can be exchanged by crossing each intervening edge at most twice. To place $r$ named sites at $r$ prescribed distinct positions takes at most $r$ such exchanges. The triangle inequality and invariance of total variation under permutations bound the change by $4r\sqrt{2mJ(\mu)}$. For sampling with replacement add at most $r(r-1)/(2m)$ for coincidences. Thus the joint law at the named sites approaches $\mathbb E F^{\otimes r}$. No homogeneity is assumed.
3. For a splitting define $h(i,j)$ to be $+1$ at $(a,b)$, $-1$ at $(a+1,b-1)$ and zero elsewhere. The product $h(X_1,X_2)h(X_3,X_4)$ changes sign under the first splitting exchange. Its expectation tends to zero because that exchange changes the law by at most $\sqrt{2I_1(\mu)}$, using block-relative indices. Step 2 now gives
   $$
   \mathbb E(F_aF_b-F_{a+1}F_{b-1})^2\longrightarrow0
   $$
   for all nine exchanges. Taking just a two-site expectation would allow cancellation between different empirical populations.
4. Every limiting empirical vector $f$ therefore has mean one and satisfies the nine product equalities almost surely. Its lowest occupied level cannot be 1 or 2 since the equal-level pair could be split outward. The analogous argument applies to the highest occupied level. Mean one rules out the two extreme point masses. Thus 0 and 3 are occupied, and $f_0 f_3=f_1 f_2$ forces full support. Division gives a common consecutive ratio. Hence $f=\pi$. Compactness and step 2 give the claim.

To apply this to a window choose a containing block of length
$m=\min(n,\lfloor k/\sqrt{k\Phi+1/n}\rfloor)$ for sufficiently large $n$. It grows, $mJ\le9m\Phi\to0$, and either $k/m\to0$ on the uncapped cases or the total is exactly $n$ on the capped cases. Section 1 supplies concentration. This proves the theorem. The estimates are uniform over the position chosen before the observation. Selecting a rare location after looking at the whole sample is a different experiment.

## 4. Far from a fixed controller, Gibbs statistics return at any boundary expenditure

Let $P_b$ be the law of the suffix from cell $b$ through $n$, and $J_b=J(P_b)$. Internal edges keep their original indices. Marginalization gives
$J_{b-1}\ge I_{b-1}(P_{b-1})+J_b$.

For $b>k$, the suffix law after the ticket still equals $P_b$. Indeed the subsequent controller cannot change this suffix, and the law before the next ticket is stationary. No Markov assumption on the suffix is needed. The fair-pair argument of §2 charges all its internal edges. Only two crossing permutations at edge $b-1$ can supply a compensating entropy decrease. Let their respective output suffix laws be $Q_0,Q_1$. Cancelling the common factor $w$ gives

$$
 J_b\le\sum_{\ell=0}^1[H(P_b)-H(Q_\ell)]\le2\ln4 .
$$

The last inequality holds because only the first cell of this suffix changes. The law of the remaining suffix is common. For any two such laws $p,q$,

$$
 |H(p)-H(q)|\le4\|\sqrt p-\sqrt q\|_2 .
$$

Condition on the common remainder. For a four-point conditional distribution the derivative of $-u^2\ln u^2$ in the square-root coordinate $u$ is bounded in magnitude by two on $[0,1]$. Cauchy–Schwarz gives the factor four, then averaging the conditional bounds gives the displayed result.

The root distance decreases under projection. Before projection the two squared distances to the crossing permutations sum to $2I_{b-1}(P_{b-1})$. Thus

$$
 J_b\le 8\sqrt{I_{b-1}(P_{b-1})},\qquad
 J_b^2\le64(J_{b-1}-J_b),\qquad
 \boxed{J_{k+j}\le128/j}.
$$

The last inequality follows by induction from $J_{k+1}\le2\ln4$. For $j\ge2$, a violation would give
$J_{k+j-1}>128/j+256/j^2\ge128/(j-1)$.

For a fixed window starting $d$ sites beyond the controller, take a containing block of length $\lfloor\sqrt d\rfloor$ ending at the window's right edge. Its $mJ$ tends to zero as $d\to\infty$. With $k$ fixed, its density concentrates by §1. Section 3 gives the Gibbs product law, **even at the far endpoint and even when the distance grows arbitrarily slowly**. This conclusion involves the physical marginal. It need not hold conditionally on a retained observer record.

[The suffix audit](boundary_entropy.py) checks 17 stationary laws and 149 suffix-edge cases, including an adaptive controller with nonzero imbalance outside its direct reach. The proof gives decay with distance. Exact equilibrium at the first uncontrolled cell is unnecessary.

## 5. A slowly varying mixture passes the entropy test but fails stationarity

A useful adversarial control assigns the weights $\prod_i a_i^{x_i}$ to words on the exact shell, with $a_i=n-2+i$ for $i=1,\ldots,n$, and mixes the normalized law equally with its reflection. The cost estimate of §6 gives $\Phi\le2/[9(2n-1)]$. Yet the two components favor different endpoint temperatures. For $n=256$ their first 16 cells have mean densities about $0.65317$ and $1.32605$. Mixing these components leaves a variance of at least $0.11319$ in that block density.

The obstruction to stationarity can be observed **at one untouched interior cell**. In either orientation let its neighboring weights be $u,v$ with $v=u+2$, so its own weight is $u+1$. Put $F(t)=1+t+t^2+t^3$ and $G(t)=1+t+t^2$. Summing the incoming minus outgoing probability of level zero from its two incident edges gives, up to a positive normalization,

$$
 [z^{n-1}]\big[G(uz)F(vz)-G(vz)F(uz)\big]
            \prod_{\text{outside the triple}}F(a_jz).
$$

Indeed, emptying that cell into either neighbor contributes the difference of their weights, with the receiving neighbor restricted to levels zero through two. The bracket is
$z^3[v^3G(uz)-u^3G(vz)]$. All three surviving coefficients are strictly positive. The drift is positive for $n\ge4$ and survives the mixture. A controller confined to the other cells cannot cancel it. The [profile script](boundary_profile.py) also verifies a drift at the far endpoint, exact probability flows through eight cells and coefficient calculations through 256 cells.

This is why a small instantaneous entropy increase alone would give the wrong answer. The controller must actually restore the proposed distribution using only the operations it possesses.

## 6. Increasing the reach permits a stationary mixture at the matching cost

Here is a family that passes both tests. Allow $2\le k\le n$ and define

$$
 a_i=1+\frac{k-i}{k-1}\quad(i\le k),\qquad a_i=1\quad(i>k),
 \qquad
 P_\pm(x)=Z_\pm^{-1}\prod_i a_i^{\pm x_i},\qquad \sum_i x_i=n .
$$

The last controlled cell has weight one, exactly matching the first uncontrolled cell. Consequently the crossing ticket preserves each distribution. Only edges strictly inside the controller can cause drift.

The endpoint means satisfy $\mu_-<1<\mu_+$. To see this, pair words under an exchange of the first level with another level. The larger weight favors the larger of the two levels, strictly for some words. Compare the first mean with the mean over all positions. Choose
$\alpha=(1-\mu_-)/(\mu_+-\mu_-)$ and
$P=\alpha P_++(1-\alpha)P_-$.
The endpoint mean is **exactly one at each finite size**.

### A correction kernel that sees only the first $k$ cells

If $x,y$ are joined by one transfer then the ratio of larger to smaller probability is at most $k/(k-1)$, for either component and also their mixture. For every such pair with $P(x)>P(y)$ send the following probability mass after the ticket from $y$ to $x$:

$$
 w[P(x)-P(y)] .
$$

The corresponding transition probability is this mass divided by $(PT)(y)$. All other probability stays put. Incoming and outgoing differences cancel the environmental drift exactly. There are at most $2(k-1)$ changing neighbors, so required outflow at $y$ is at most $2wP(y)$ and $(PT)(y)\ge(1-2w)P(y)$. Hence the prescribed probabilities fit. Every required transfer is internal. Both probabilities in the ratio depend on the actual word only through its controlled prefix. A trigger of probability $2w/(1-2w)$ followed by an appropriate randomized choice on that prefix suffices. The controller does not need to see the ticket or select a hidden mixture label. The composed chain has the target as a stationary law, and retaining a positive chance of doing nothing retains irreducibility and aperiodicity.

### What the construction pays for

The following identity holds for any positive law and our uniform permutation tickets $g$:

$$
 9\Phi=\sum_g D_{\rm KL}(gP\Vert P)-w^{-1}D_{\rm KL}(PT\Vert P).
$$

Expand the logarithms and use preservation of entropy under each permutation. Each transposition contributes $(A-B)\ln(A/B)$ to the sum, with $A\ge B$. The ratio bound gives
$(A-B)/(A+B)\le1/(2k-1)$ and $\ln(A/B)\le1/(k-1)$. The sum of $A+B$ over changing pairs is at most $2(k-1)$ by degree. Thus

$$
 \boxed{\Phi\le\frac{2}{9(2k-1)}} ,
 \qquad
 \text{expected corrective transfers per local unit}
 \le \frac{2(k-1)}{9(2k-1)}<\frac19 .
$$

There is also a version with a single retained branch bit, initialized with probability $\alpha$ and maintained indefinitely. Conditional on the bit, restore that component instead of the mixture. This produces the desired stationary marginal when initialized with the stated branch probabilities. The same entropy upper bound holds conditional on the bit. A controller can then interrogate just one pair per trial, using the following exact sampling rule.

For each internal directed transfer precompute $d=P_\pm(x)/P_\pm(y)-1$ from the field ratio for that direction, independently of whether the move is allowed. The positive values sum to $C_+\le1$, the absolute negative values to $C_-\le1$. Give immediate acceptance of a hold weight $1-wC_-$. Give each direction weight $w|d|$. Normalize by $1+wC_+$. For a selected direction read the pair. Accept a positive direction as a move if feasible, or a negative direction as a hold if infeasible. Otherwise restart. The sum of accepted weights is $1+w\sum_{\rm feasible}d=(P_\pm T)(y)/P_\pm(y)$. This gives exactly the required correction. The expected number of pair reads per local unit is at most $2/[9(1-w)]$.

The latter version consumes fresh randomness, needs access to addresses up to distance $k$, and allows an unbounded number of retries within a tick. The former uses a whole-prefix decision. Neither calculation establishes a $1/k$ law for all sensing, transport, communication or reset costs.

### Why the distinction stays finite as the apparatus grows

Along any subsequence with $k\to\infty$ and $k/n\to\lambda\in[0,1]$, write $m(t)$ for the mean of the four-point law proportional to $t^j$. Choose a common multiplier $z_{\pm,n}$ making the sum of means of the independent laws with ratios $z_{\pm,n}a_i^{\pm1}$ equal to $n$. Conditioning these independent levels on their sum gives $P_\pm$ exactly. By monotonicity and Riemann sums the multipliers converge to the unique solutions of

$$
 (1-\lambda)m(z_\pm)+\lambda\int_0^1 m\big(z_\pm(2-u)^{\pm1}\big)\,du=1 .
$$

All four probabilities stay bounded below uniformly since $1\le a_i\le2$ and $z_*/2\le z_{\pm,n}\le 2z_*$. Conditioning on the exact sum changes any fixed endpoint marginal by $o(1)$. For completeness, Fourier inversion for the sum of these independent levels gives probability $(1+o(1))/\sqrt{2\pi V}$ at any integer a bounded distance from its mean, with total variance $V=\Theta(n)$. Indeed each centered log characteristic function is $-\sigma_i^2t^2/2+O(|t|^3)$ uniformly near zero. On $[-\pi,\pi]$ the masses at 0 and 1 give a modulus bound $\exp(-c t^2)$ by expanding the squared modulus. Rescale $t$ by $1/\sqrt V$ and use Gaussian domination. Removing finitely many variables changes $V$ and the target offset by bounded amounts, so the required probability ratio tends to one.

The two limiting endpoint ratios are $2z_+>z_*$ and $z_-/2<z_*$. The inequalities are strict even for $\lambda=1$ because the endpoint field is extremal on a set of zero continuum length. Both mixture weights stay positive. A positive mixture of two geometric laws with different ratios is strictly log-convex by Cauchy–Schwarz. Thus its probabilities satisfy

$$
 \mathcal R=\frac{p_0p_3}{p_1p_2}>1,\qquad
 \partial_{(1,-1,-1,1)/4}H=-\tfrac14\ln\mathcal R\ne0.
$$

By continuity on the compact interval of $\lambda$, separation from the mean-one Gibbs law is uniformly positive in the limit. Section 3 and this construction establish matching order $\Theta(1/k)$ for sustaining a fixed nonzero separation up to the size witnessed here. The optimal coefficient is undetermined.

| Store size $n$ | Reach $k$ | Exact endpoint mean | $\mathcal R$ (Gibbs gives 1) | Upper bound on $\Phi$ |
|---:|---:|---:|---:|---:|
| 64 | 16 | 1 | 1.84195 | 0.007169 |
| 128 | 32 | 1 | 1.85230 | 0.003528 |
| 256 | 64 | 1 | 1.85759 | 0.001750 |
| 256 | 256 | 1 | 1.18963 | 0.000435 |

[The reach experiment](boundary_reach.py) checks the exact balance equations and both control implementations on all 14 combinations $3\le n\le6$, $2\le k\le n$. The larger examples use coefficient recurrences for the normalized endpoint probabilities. The final column is the analytical ceiling, rounded upward.

## 7. What this establishes for the Two Laws

The [previous calculation](active_observation.md) needed a separate concentration hypothesis. Here it follows from the combination of the fixed charge, the ordered path clock and the limited region on which a controller can act. Equilibrium in the distant physical region even survives continued local feedback. At the controller, the ability to maintain a particular distinction has a reach-dependent entropy cost.

A thermodynamic reading of the [Two Laws](../../papers/foundations_reality.tex) still needs a physical account of which observations are binding, which interventions are admissible, and what it costs to coordinate them. Locality and total energy by themselves do not specify the uniform clock. This result neither derives the number of spatial dimensions nor supplies the vacuum entropy and area relation in the [conditional Einstein calculation](einstein.md).

**Lattice extension.** [The final square and cube checks](lattice_equilibrium.md) give the fixed-corner result on open boxes, distinguish reciprocal cut areas from the outer area and bound the exterior imbalance.

The mathematical context includes [Wilson's use of ordered couplings for lattice paths](https://arxiv.org/abs/math/0102193) and [one-block estimates from Dirichlet forms in interacting particle systems](https://arxiv.org/abs/1402.1698). The controller, rate bounds and proofs above are specified here. These references concern other chains.

[Reproduce all checks](README.md) · [Formal proof index](../../proofs/agda/RecordGeometry/README.md)
