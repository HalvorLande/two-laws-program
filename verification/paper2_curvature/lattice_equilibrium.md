# Finite control on a square or cubic lattice

**Freeze result for Paper 2.** In the open boxes below, a fixed corner controller cannot maintain a macroscopic temperature split. Energy density concentrates on growing blocks, and any fixed number of specified sites receding from the controller approach the same Gibbs product, even under continued feedback. The cost of sustaining a nonthermal **corner** has a different dependence on dimension.

| Dimension | Cut area $A_t$ | Minimum physical entropy increment $\Phi$ for a fixed corner signal | Upper bound on exterior imbalance $J(s)$, $s\ge 2r$ |
|---|---:|---:|---:|
| 1 | $1$ | $\Theta(1/r)$ | $O(1/(s-r))$ |
| 2 | $2t$ | $\Theta(1/\log r)$ | $O((1+\log(s/r))^{-6})$ |
| 3 | $3t^2$ | $\Theta(1)$ | $O(r/(1+\log(s/r)))$ |

Here $r$ measures controller reach and $s$ measures distance from the same corner. The middle column gives matching orders for a sufficiently small fixed positive separation in total variation from the mean-one Gibbs law. The last column gives **upper bounds only**. The exponent six is a convenient choice in the proof. There is no universal nonzero profile for $J$. A stationary feedback example below has $J(s)=0$ outside the controller.

### Model and scope

Keep the [path experiment](boundary_equilibrium.md) unchanged except for the graph. Take $[L]^d$ with open nearest-neighbor edges, $N=L^d$ sites, levels 0 through 3 and exact total $N$. Each tick draws idle or one of nine reversible consecutive splitting exchanges per edge with common weight $w=1/(1+9|E|)$. The controller then acts inside $B_r=[r]^d$, preserving its total. It may use memory or feedback. The physical law $P$ immediately before a fresh tick is stationary. No periodic wrap, holes, external energy input or postselection are used. The observation sites are chosen independently of the sampled word.

For the physical kernel $T$, define $\Phi=[H(PT)-H(P)]/(9w)$ in nats per expected attempt on a specified edge. This is the entropy that must be removed from the physical law. The [hidden-ticket ledger](active_observation.md) makes it a lower bound on sustained entropy disposal by a cyclic apparatus. Neither a heat conversion nor a matching estimate for total sensing, routing and reset cost is implied.

The path row is proved in [the previous note](boundary_equilibrium.md). The following argument replaces its one-dimensional ordering. It uses spatial averages of local exchange costs, related to [one-block estimates](https://arxiv.org/abs/1402.1698). All estimates used here are given below. Constants may depend on $d$.

## 1. Area alone gives an inconclusive bound in three dimensions

Let $S_s$ be the exterior of $B_s$ and $P_s$ its marginal, with $P_0=P$. For a law $\mu$ let $I_e(\mu)$ sum $(\sqrt{\mu(x)}-\sqrt{\mu(y)})^2$ over unordered unit exchanges at edge $e$, counting each pair once. Put $J(s)=\sum_{e\subset S_s}I_e(P_s)$. Marginalizing away other sites only reduces an internal cost by the reverse triangle inequality. In particular the costs in $S_a$ on edges lost by passing to $S_b$ sum to at most $J(a)-J(b)$ for $a<b$.

The [two permutations per edge argument](boundary_equilibrium.md) applies on any graph. It gives $J(0)\le9\Phi$. For $s\ge r$ the exterior law is unchanged by the tick because the controller cannot touch it. Pair every internal permutation with an idle of the same weight. Entropy concavity charges at least $wJ(s)$ while only the $2A_s$ crossing permutations can compensate, where $A_s=d s^{d-1}$ for $s<L$. Each changes one exterior level. Applying the conditional entropy estimate of the path proof and Cauchy–Schwarz gives

$$
 J(s)\le2A_s\ln4,\qquad J(s)^2\le64 A_s[J(s-1)-J(s)].
$$

Thus $1/J(s)-1/J(s-1)\ge1/[(64+2\ln4)A_s]$ whenever positive. This already gives $J(2r)=O(r^{d-2})$ for $d=2,3$. Summing reciprocal areas alone gives no further decay in 3D. To improve it, use the information that the crossings conserve.

## 2. A conditional entropy estimate controls an entire annulus

Use $h(p,q)=\|\sqrt p-\sqrt q\|_2$. Compare the exterior law with any strictly positive reference depending only on its total. Every internal gate preserves that reference. The sum of crossing changes in expected log reference is zero by stationarity. Hence the entropy argument above can use relative entropy to this reference. Given the other exterior sites, let $p_x$ be the conditional distribution at the exterior end $x$ of a crossing, and $q_x$ the corresponding reference conditional. Write $\delta_x^2=\mathbb E h^2(p_x,q_x)$.

For one crossing permutation let $b$ be the root distance between the original and changed exterior laws. Its contribution to compensation, divided by $w$, is at most
$C(1+|\log q_{\min}|)b(\delta_x+b)$. To see this, the other exterior sites keep their joint law. For a component with $a=\sqrt q$, the derivative of $u^2\log(u^2/q)-u^2$ is $4u\log(u/a)$, bounded by $4(1+|\log a|)|u-a|$ on $[0,1]$. Integrate and use Cauchy–Schwarz, including over the common remainder. This also handles zero physical probabilities.

Sum over $R\le s<2R\le L$. For $r\le a<R$, write $D=J(a)-J(2R)$. The sum of $b^2$ is at most $2D$, by projection from $P_a$. There are $O(R^d)$ crossings. If the mean of $\delta_x^2$ over them is bounded by $V$, then

$$
 R J(2R)\le C(1+|\log q_{\min}|)\,[D+\sqrt{D R^d V}]. \tag{1}
$$

### Transport estimates used in both dimensions

Swapping two entire adjacent levels changes a law by squared root distance at most $8I_e$, by reversing chains of at most four splittings. A path implements an endpoint swap, or an exchange of one unit between specified endpoints, by carrying one level along the path and returning the intermediates. Only the endpoints change. Use the triangle inequality, then Cauchy–Schwarz along the path.

For a uniformly random crossing face site and a random interior site on scale $R$, or two random interior sites, paths inside $B_{2R}\setminus B_a$ of length $O(R)$ can be chosen with each edge used with probability $O(R^{1-d})$, when $a\le R/4$. In this statement interior samples are uniform on a cube minus the hole or on a thick annulus. Route via an independent uniform hub in the upper corner with coordinates between $3R/4$ and $R$. From a face change its fixed normal coordinate first. At an interior endpoint retain a coordinate above $a$ until another is above $a$. The other $d-1$ coordinates of each segment are free random coordinates, giving the stated bound by counting. Remove loops. Constants tolerate any fixed ratios of radii with room for the hub. Thus the average squared distance for such moves is at most $C R^{2-d}D$. When only internal edges of $S_a$ matter one can use $J(a)$ in place of $D$.

For a single specified point on scale $R$, spread first to a random point in a thick rectangle avoiding $B_{R/4}$. Use successively doubled boxes about the point clipped to the rectangle, joining uniform points on consecutive boxes by coordinate paths. An edge at distance $t$ has expected usage $O((1+t)^{1-d})$ by summing the loads on scales at least order $t+1$. Complete the route via a hub. The mean **distance** is at most
$C\sqrt{J(\lfloor R/4\rfloor) g_d(R)}$,
where $g_2(R)=1+\log R$ and $g_3(R)=1$, by summing the squared loads. For points near the controller one can use the whole box on the required scale and $J(0)$.

### Identifying empirical populations

Let $F$ be the four empirical frequencies on a thick set of $M$ sites. Suppose the mean squared root cost of splitting a random ordered pair there is at most $b$. Then, writing $\pi(u)$ for the geometric population of mean $u$ including its endpoint limits,

$$
 \mathbb E h^2(F,\pi(\mathrm{mean}(F)))\le C(b+M^{-1/4}). \tag{2}
$$

Here are details because ordinary pair balance alone permits temperature mixtures. Sample two distinct positions and a further $\lfloor\sqrt M\rfloor$ distinct positions without replacement. Retain the latter sample as a label. The split on the pair leaves this label unchanged. Projection and convexity give conditional pair root cost at most $b$ on average. Given the label, the pair law differs from the square of the label histogram in expected total variation by $O(M^{-1/4})$, by sampling variance and the without-replacement correction. The same variance bound compares the histogram to $F$. Using $h^2\le2\,\mathrm{TV}$ shows that the expected squared defects
$(\sqrt{F_i F_j}-\sqrt{F_{i+1}F_{j-1}})^2$
are $O(b+M^{-1/4})$ for all nine splits.

For a nonnegative unit vector $v=\sqrt F$, small maximum defect implies closeness to a normalized geometric vector with error at most a constant times that defect in absolute value. Divide by $v_0$ and use ratio $v_1/v_0$ if $v_0\ge1/8$, or reverse at $v_3$. If neither endpoint is large, an interior square gives a defect bounded away from zero. Matching the mean preserves this Lipschitz estimate. Indeed the square root of the mean is $\|(\sqrt i\,v_i)_i\|_2$, and along normalized geometric vectors of ratio $t$ its derivative is positive and bounded away from zero up to mean two, including the limit at $t=0$. Reverse levels near mean three.

When all four target probabilities are bounded below one can instead use ordinary squared frequency defects with error $O(b+1/M)$. Multiply the signed pair indicator by its empirical average $F_i F_j-F_{i+1}F_{j-1}$. The indicator changes sign under the exchange and the average changes by $O(1/M)$. Comparing the two expectations by Cauchy–Schwarz on square roots gives $u\le C\sqrt{bu}+C/M$ for the expected squared defect $u$. The same division argument now applies directly to frequencies.

## 3. The exterior becomes Gibbs in both dimensions

**Square.** Put $m=\lfloor\log_2(R/r)\rfloor$ large, $a=\lfloor R/m^4\rfloor$, $\epsilon=m^{-8}$. The hole $B_a$ occupies fraction $O(\epsilon)$ of $B_s$. Use as exterior reference weights
$\exp V_s(N-E_{\rm ext})$, with
$V_s'(u)=-\log z(\mathrm{clip}(u/|B_s|,\epsilon,3-\epsilon))$,
where $z(v)$ is the geometric ratio of mean $v$. The conditional weights at $x$ are proportional to $\exp V_s(N-E_{\rm rest}-i)$ for its four levels $i$. Their log ratios differ by $O(1/(|B_s|\epsilon))$ from those of the clipped geometric law using the remaining density, since $d\log z/dv$ is the reciprocal level variance. Thus $|\log q_{\min}|=O(\log m)$.

Swap $x$ with a uniform site in $B_s\setminus B_a$. Projecting onto the exterior compares $p_x$ with the conditional expectation of that interior histogram given the remaining exterior sites, at mean squared cost $O(D)$ by the transport estimate. Apply (2) to the histogram. Its mean differs from $(N-E_{\rm rest})/|B_s|$ by $O(\epsilon+1/|B_s|)$ because the total is fixed. Geometric laws are stochastically ordered in the mean, so their total variation is at most the absolute mean difference by ordered coupling. Clipping therefore costs $O(\epsilon)$ in squared root distance. Convexity gives $V\le C(D+\epsilon)$.

Equation (1) yields $J(2R)\le C\log m\,[J(a)-J(2R)+m^{-8}]$. For $R=2^m r$, rearrangement contracts by at least $c/\log m$ over a backward step of $O(\log m)$ dyadic indices. Iterating to index $m/2$, using $J(2r)=O(1)$, gives
$O(\exp[-cm/(\log m)^2]+m^{-8}\log m)$.
Monotonicity gives the stated weaker sixth-power bound. This step removes the otherwise unresolved possibility of a temperature change spread across many logarithmic scales.

**Cube.** Use the constant reference $\pi(1)$ independently at every site. For $R\ge8r$, $J(R/4)\le Cr$ by §1. On a thick annulus of scale $R$ the empirical mean differs from that of a neighboring thick annulus in mean square by $O(r/R)$. Indeed swap a uniform point of each and multiply their level difference by the difference of the two empirical means. The same signed-test argument following (2) applies, with average squared swap cost $O(r/R)$. Telescope over dyadically larger annuli in root mean square. The errors sum to $O(\sqrt{r/R})$. When comparing to the exact global density one, the smaller scales $t$ enter with volume weights $O((t/L)^3)$, and the core of scale $O(r)$ has bounded levels. Their errors obey the same bound. Take dyadic annuli down from $L$ to avoid a thin remainder and compare overlapping, comparable scales by the same swap test.

Thus on $B_R\setminus B_{\lfloor R/2\rfloor}$ the empirical histogram has mean squared distance $O(r/R)$ to $\pi(1)$ by the ordinary frequency estimate after (2) and the mean bound. Squared root distance obeys the same estimate since the target has full support. Swap a crossing site with a random site of this annulus as above to get $V=O(r/R)$. Equation (1) with $a=\lfloor R/4\rfloor$ gives
$J(2R)^2\le Cr[J(a)-J(2R)]$.
Inverting on successive factor-eight scales gives $J(s)\le Cr/(1+\log(s/r))$.

**From imbalance to the density-one product law.** With $r$ fixed, a specified distant site at radius $R$ can now be exchanged with a random point of its annulus at vanishing cost by the single-point estimate. Continue outward by swapping random points in successive doubled annuli. The sum of the mean distances is bounded by a constant times
$\sum_{t=R,2R,\ldots}\sqrt{t^{2-d}J(\lfloor t/4\rfloor)}$,
which vanishes as $R\to\infty$ in both cases. For finitely many named sites advance the innermost ones first, so all sites still being tested remain in each exterior marginal used. Avoiding finitely many collisions costs $o(1)$.

Consequently every such tuple has the same limiting law as a sample in a common outer annulus. This also holds for a uniform tuple on the whole box, since the fraction in a fixed inner box vanishes. The whole-box empirical mean is exactly one. To identify its histogram, compare four random sites with four far sites including a neighboring pair. The product of two signed splitting indicators changes sign under the first exchange, whose cost vanishes there. Its expectation on the uniform tuple is the expected squared product defect up to $O(1/N)$. All defects therefore vanish, forcing the mean-one geometric vector by §2. This proves the product limit. Averaging the one- and two-site results gives concentration in mean square on any growing set of specified cells, including a growing corner block.

## 4. The sharp cost is set by reciprocal cut areas

Let $\mathcal R_r=\sum_{t=1}^{r-1}1/A_t$ for $r\ge2$. If $\Phi\,\mathcal R_r\to0$ the preceding product limit also holds **at** the controller. In 3D the whole-box single-point estimate costs $O(\sqrt\Phi)$, uniformly in size. In 2D, spread a corner site to scale $O(r)$ using $J(0)\le9\Phi$ at cost $O(\sqrt{\Phi(1+\log r)})$. For the outward steps use the smaller of $9\Phi$ and the summable square-case bound. Their sum tends to zero by dominated convergence. For sites at larger radius $R$, the single-point factor $\log R=\log r+\log(R/r)$ is controlled by these same two bounds separately. If the reach is comparable to $L$, use the whole box directly. This proves the lower order for any sustained fixed departure.

For the matching construction set
$$
 a_t=2-\mathcal R_r^{-1}\sum_{j<t} A_j^{-1}\quad(t\le r),
 \qquad a_t=1\quad(t>r).
$$
Use the two shell laws proportional to $\prod_v a_{\|v\|_\infty}^{\pm x_v}$ and mix to give the corner mean exactly one. Both bias directions are strict by swapping levels with a lower-weight or higher-weight site. Each component is unchanged on and beyond the crossing from $B_r$.

Restore the mixture after a ticket by sending mass $w[P(x)-P(y)]$ from each lower-mass word $y$ to its higher neighbor $x$. Divide by $(PT)(y)$ for the conditional probabilities. All ratios depend only on the controlled prefix of sites and each transfer is internal. The required outflow is at most $2w|E|P(y)$ since neighboring mass ratios are at most two. At least $(1-2w|E|)P(y)$ is available. The [path balance proof](boundary_equilibrium.md) therefore applies exactly.

Across a spatial edge with field difference $\Delta a$, the mass ratio minus one is at most $|\Delta a|$. Each transposition contributes at most $(P(x)+P(y))(\Delta a)^2/2$ to the permutation relative entropy. Degree at most two per spatial edge and the entropy identity in the path proof give
$$
 \Phi\le\frac19\sum_t A_t(a_t-a_{t+1})^2
       =\frac{1}{9\mathcal R_r}.
$$
As $r$ grows in 2D or 3D the field tends to one on a fraction tending to one of the sites, while the corner field is two. The [bounded-level conditioning argument](boundary_equilibrium.md) gives corner ratios $2z_*$ and $z_*/2$ in the two components, where $z_*$ is the ratio of the density-one Gibbs law. Their mean-matched mixture is strictly log-convex and stays separated from Gibbs. This proves the claimed matching order. In particular the scale is inverse logarithmic in the outer cut area in 2D and constant in 3D. The controller may read its entire support. This proves no comparable bound for the work of acquiring those readings.

## 5. Finite checks and status for Paper 2

[Controller experiment](lattice_controller.py) enumerates all 3,823 words of energy eight per geometry. After each hidden tick it packs the corner pair toward the first site with probability $3/4$ and toward the other with probability $1/4$. The maximum original-clock stationary residual was below $4.2\times10^{-15}$ in $\ell^1$. Here the two test cuts use **graph distance from the pair**, independent of the cube indexing in the proof.

| Shape | First exterior $J$ | Second exterior $J$ |
|---|---:|---:|
| Path of 8 | below $10^{-20}$ | below $10^{-20}$ |
| $2\times4$ | 0.0191553 | 0.0001914 |
| $2\times2\times2$ | 0.0226833 | 0.0022270 |

[Capacity experiment](lattice_capacity.py) independently checks both the mass transfers and their restriction to the observed region using rational probabilities on the same shells. Larger coefficient calculations at reach $L/2$ give $p_0p_3/(p_1p_2)=2.09172$ on the $22^2$ square and $2.20169$ on the $8^3$ cube. The mean is exactly one and Gibbs gives ratio one. The finite checks verify kernels and examples. The asymptotic statements are analytical, with no Agda certification of the lattice extension.

**Scope of the result.** The geometry and the independent exchange channel are premises. The calculation gives neither a gravitational area law nor a derivation of spatial dimension. The sharp worst-case decay exponent of $J$ is undetermined. These bounds concern physical marginal statistics on ordinary open boxes, without conditioning on the controller's private record.

[Verification index](README.md) · [One-dimensional comparison](boundary_equilibrium.md)
