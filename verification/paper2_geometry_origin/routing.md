# When does a ring acquire a second or third spatial direction?

**A sufficient routing obligation is to let the scheduler interchange a new handoff with one old ring step without changing the recipient.** Combine that with a price for each new reversible call and a reward for reducing the worst delivery time of a fresh message. Every best first addition then gives square lattice neighborhoods, and every best second addition gives cubic lattice neighborhoods, at scales growing with the population. The second addition must keep the first one, even if it was chosen in a tie.

There are three qualifications. The old sealed roster stays closed. The new obligation concerns a separate forwarding service. The number of dimensions at which growth stops depends on the price. And the result describes distance in handoffs, with possible twists at large scales. It gives no preferred coordinate frame, continuum or physical value for the speed of a handoff.

| Test | What it selects |
|---|---|
| Keep the previous one-time audit, vary its price | No cycle entirely among stations with three or more partners, for nondecreasing audit costs |
| Guarantee recovery through three or five station losses | Networks with linear growth remain optimal under two different storage contracts |
| Pay for fast delivery alone | A reversible order-sensitive route can achieve logarithmic latency |
| Require one local interchange, leave speed unpriced | Short chords can keep growth linear |
| Require interchange and compare gains in guaranteed delivery time per new call | The first two profitable additions have two- and three-dimensional growth, respectively, for large populations |

Sections 1–2 test the old service and the failure alternative. Sections 3–6 prove the routing result and give exact finite price intervals. [The formal proof](../../proofs/agda/RecordGeometry/Routing.agda) checks the interchange step. [The executable checks](verify_routing.py) test the network claims on finite instances. The asymptotic proofs are mathematical arguments.

## 1. Repricing the existing seal cannot grow a grid

The [pending-register experiment](pending.md) values eventual online reads and a single audit of each frozen roster. A link costs $a>0$. Write $c(d)>0$ for the price of sealing a roster of degree $d\ge2$, and $v>0$ for the allowance per new service. Keep its bundle, primeness and dominance rules. Assume $c$ is nondecreasing, as in the joint-delivery experiment. A frozen station cannot take another link.

**Obstruction.** In every reachable graph the subgraph induced by stations of degree at least three is a forest. This holds even before all stations have sealed.

* If $v<c(2)+a/2$, take any new edge on a cycle in the proposed graph. Drop it and any new seals at its ends. All online gains remain. Losing $t\le2$ audits saves at least $a+t c(2)\ge tv$. A nonempty remainder of a sufficient offer would still suffice. An empty remainder means that the original offer could not have paid for itself. No prime step creates a cycle.
* Otherwise every bridge between old components suffices by itself, opening at least two reads. A prime offer containing such a bridge consists of that bridge alone. These links form a forest.
* A bundle of internal links must earn its gain from seals. No participating seal can cost more than $v$, since deleting it would preserve sufficiency. Any station with at least two old partners could then seal on its own at no greater price. Hence each seal in this bundle starts with exactly one old partner. If $v\ge a+c(2)$, one incident link with that seal already suffices. Otherwise $e$ internal links require more than $e$ seals to cover their cost. Some link then joins two of the sealing stations. That link with those two seals suffices since $2v\ge a+2c(2)$. In either case primeness forces just that smaller offer, freezing at least one endpoint at degree two.

Thus all links between high-degree stations came from the forest of bridges. Even an interior square of a large rectangular grid is excluded. This strengthens the earlier price-band result for this grammar. It does not apply to the separate-turn price that can decrease with degree.

## 2. More simultaneous failures can leave one dimension optimal

### With mandatory two-round copies, a thicker ring wins

In the [two-round replay model](public_replay.md), $q$ stations may disappear after preparation. Each live receiver must still answer for every source. A station either already holds all $n-1$ other bits, or needs at least $q+1$ stations in each of its first two distance layers. Removing one of those layers would otherwise isolate a receiver or separate a source's copies from a distant reader. Total reserve is at least $n\min(n-1,2(q+1))$.

For $q=2w-1$ this is attained by joining each station to the $w$ nearest stations on each side of a ring. Disconnecting survivors requires two gaps of at least $w$ losses. Every lost bit has a live neighbor. Its radius-$r$ ball has $\min(n,2wr+1)$ sites. Three failures give $8n$ bits and five give $12n$ for large $n$. Periodic square and cubic grids respectively cost $12n$ and $24n$ under these same lists, with periods at least five. This is a comparison of complete repairs.

### With direct copies alone, a thin strip and a lattice can both grow optimally

Now give each station its own independent bit and require isolated answers for its direct partners. Retain exactly those copies at readiness. Surviving links can relay without a deadline. Award each ordered read once, when it becomes guaranteed through *every* set of at most $q$ losses leaving the receiver alive. Each new link costs two bits. Each new guaranteed read earns one unit. Use the earlier inclusion comparison at no greater cost. There is no separate seal action here.

For $n\ge q+3$ the minimum possible reserve for complete service is at least $(q+1)n$. Any receiver of degree at most $q$ can lose all neighbors, and would need $n-1$ other bits to answer alone. This lower bound even permits additional coded storage if all its bits are charged. A $(q+1)$-regular graph staying connected through $q$ losses attains the bound. Every lost source has a live neighbor.

**Dynamic attainment.** Every edge order of any such graph works. Just before adding $uv$, each endpoint has degree at most $q$. Isolate either by deleting its neighbors. It lacks the other endpoint's bit. Adding $uv$ guarantees both reads by direct copy. A different single link leaves at least one endpoint isolable without that copy, so cannot dominate. A bundle costs more. Each step is sufficient, prime and unbeaten. At completion no gain remains. We can start with a spanning ring whenever the target contains one.

* For every fixed $q\ge2$, take a cycle of $m\ge4$ columns of $q$ stations each, with all pairs linked within a column and corresponding stations linked between adjacent columns. This is $C_m\mathbin{\square}K_q$. One intact row connects every survivor. If every row was hit, each lost exactly one station. The resulting paths meet via intact links in a common column for each pair of rows. The degree is $q+1$ and a ball has at most $q(2r+1)$ sites.
* For $q=2d-1$ take the periodic $d$-dimensional grid of side $L\ge6$. Connectivity through $2d-1$ losses follows by induction starting with a cycle. At most one layer perpendicular to a coordinate loses more than $2d-3$ sites. All good layers remain connected and consecutive good layers share a live cross-link since $L^{d-1}>2d-1$ for $d\ge2$. If one layer is bad, at most one loss lies outside it, so every survivor there can step into one of the two neighboring layers.

For $d=2,3$ take $L$ an even multiple of $q$ and $m=L^d/q$. Both graphs have the same size and cost. Both contain a spanning ring by traversing successive layers along the same spanning path in alternating directions, closing across the periodic boundary. Relabel that ring as the inherited one. **Even a dynamic minimum through three or five losses allows both shapes.** This argument concerns stored answers. A message first chosen after preparation cannot be prefetched this way.

## 3. A single interchange test forces uniform routing on the ring

Take a completed connected ring on $n$ sites. Continue to honor all old audits. Allow a new forwarding service with access to the ring and separately charged new links. The audit roster never acquires another partner. If sealing forbids any further channel of any kind, the experiment ends at the ring.

A fresh message can be submitted at any site for any single named recipient. One call carries it one hop in one unit. No other traffic, queueing, route discovery time, spare path or spatial wire cost is included. Route tables can be computed from the installed finite graph. Fix either orientation of the old ring for the proof, with successor $s$.

**The new promise.** For a deterministic, possibly partial call $R$, whenever calling $R$ and then taking one old step works, taking that old step and then calling $R$ must also work and deliver to the same recipient. A local scheduler may serialize these two actions either way without recording the order. With public tests distinguishing recipients, the promise is exactly

$$
R(x,y)\ \Longrightarrow\ R(sx,sy).
$$

It requires success in the second order. An agreement only when both orders happen to work would allow an isolated shortcut. Equality of delivered payloads at indistinguishable sites would also be too weak.

**Classification.** One successful call $R(x,y)$ has $y=s^a x$ for some $a$. Move it forward around the old ring. At every site $u$ there is now a call $R(u,s^a u)$. Functionality excludes any other output. Conversely every fixed shift passes the test. Thus totality and the commutation of *all* new calls follow by testing each only against the old step. The finite shift is invertible. We additionally charge and install both directions together. [Routing.agda](../../proofs/agda/RecordGeometry/Routing.agda) checks the implication from distinguishing tests, the classification, converse and pairwise commutation.

The comparison is invariant under changing names, origin or orientation. It does impose a restriction on the operations themselves. Paper 0's covariance under relabeling alone allows a noncommuting call to transform along with its presentation. Here the client can actually swap two actions **in the same history**.

### Law 2 compares the reduction of today's worst delay

Let $D$ be the maximum, over ordered pairs, of the fewest calls needed for delivery. Each public integer deadline from $D$ upward is guaranteed for any such request. If a proposal lowers $D$ to $D'$, the gain is $D-D'$ ticks of guaranteed slack. Each tick has equal value. This valuation is an input. Counting only eventual answers would give zero gain.

Allow **every nonempty bundle** of distinct new shifts modulo inversion. For odd $n$, each pair of directions requires exactly $n$ new undirected links. Price one such installation at $\tau>0$ ticks of common delay saved, including any provision for its control. The same model works at even $n$ if a self-inverse shift is billed as one call. The ring itself is inherited.

1. A bundle of $b$ calls suffices if $D-D'\ge b\tau$. Check every proper subbundle at the old graph for primeness.
2. Among sufficient primes prefer larger $(D-D')/b$. Keep all ties. This efficiency comparison is an explicit choice of Law 2 order.
3. Retain every old call and the realized winning calls. Repeat while an offer qualifies, conditional on continued actualization.

This is optional improvement. A binding deadline would instead require complete discharge before an offer qualified. No future use, preferred dimension, prescribed stride, ball size or geometric fit enters the selection rule. Worst-case delivery is a global property of a finite public graph. This meets a history-based test of localizability given access to that graph. It supplies no bounded-radius distributed election algorithm.

## 4. Why optimizing one addition at a time produces genuine lattice neighborhoods

**Dynamic theorem.** For each fixed $k$ and sufficiently large $n$, at any reached stage with $k$ installed calls including the original one, the best single addition cuts diameter from $\Theta_k(n^{1/k})$ to $\Theta_k(n^{1/(k+1)})$. It beats every larger bundle in gain per call. If it clears the price, every eligible choice is such an addition. Otherwise growth stops. The constants are uniform over all earlier ties. At each reached stage the graph agrees locally with the nearest-neighbor lattice $\mathbb Z^k$ out to a fixed positive fraction of its diameter.

### Count how far $k$ calls can reach

Write the shifts as $a_1=1,a_2,\ldots,a_k$ in an arbitrary numbering around the ring. A signed count vector $x$ reaches the site $\pi(x)=\sum_i x_i a_i\bmod n$ relative to its start. Two vectors agree precisely up to the relation lattice $\Lambda=\ker\pi$. The graph is a quotient of $\mathbb Z^k$. With $B_k(r)=\{x:\|x\|_1\le r\}$, its diameter is the least $D$ with $\pi(B_k(D))$ all sites. This is the standard abelian degree–diameter formulation in [Dougherty and Faber, Proposition 2](https://arxiv.org/pdf/math/9412223). The extra question here is how to extend an already installed set of calls.

Choose $j$ nonzero coordinates, their signs and positive magnitudes with sum at most $r$. The number of count vectors is

$$
V_k(r)=|B_k(r)|=\sum_{j=0}^{\min(k,r)}2^j\binom{k}{j}\binom{r}{j}.
$$

Hence $n\le V_k(D)$ and $D=\Omega_k(n^{1/k})$. A hard deadline $H$ already excludes one call for $n>2H+1$, and two for $n>2H^2+2H+1$. Excluding fewer calls does not establish feasibility at the next count.

### Extend any inherited choice without redesigning the old routes

Suppose $k$ calls have diameter $D$. We exhibit one possible next call. This only bounds the best available offer. The selector need not use our construction.

For each unit vector $e_i$ find an old word $b_i$ of length at most $D$ reaching the site of $(D+1)e_i$. Then

$$
\lambda_i=(D+1)e_i-b_i\in\Lambda,\qquad
\|\lambda_i\|_1\le2D+1.
$$

These vectors span the real space. A vector orthogonal to all of them would satisfy $(D+1)\|z\|_\infty\le D\|z\|_\infty$ by taking its largest coordinate. No integral basis assumption is needed.

Choose an integer $M\ge2$. Round $w=\sum_{i=1}^k\lambda_i/M^i$ coordinatewise to $t\in\mathbb Z^k$. Offer the single shift $\pi(t)$. Its successive uses visit a fine mesh modulo the old relations. Here is the error bound.

* For any target word $y=\sum_i\alpha_i\lambda_i$, choose an integer $m$ one base-$M$ digit at a time, starting with the least significant digit. At step $i$, varying the next digit adds multiples of $1/M$ to $m/M^i$ modulo one. Pick the nearest value to $\alpha_i$ modulo one. Later digits change this quotient by integers.
* Center $m$ modulo $M^k$, giving $|m|\le\lfloor M^k/2\rfloor$. There are integers $z_i$ with $|\alpha_i-m/M^i-z_i|\le1/(2M)$.
* After $m$ signed uses of the new call, the **integer** residual $y-mt-\sum_i z_i\lambda_i$ is executable by old calls. Its length is at most $k(2D+1)/(2M)+|m|k/2$, including all accumulated rounding.

Thus the augmented diameter satisfies

$$
D'\le (1+k/2)\lfloor M^k/2\rfloor+\frac{k(2D+1)}{2M}.
$$

Taking $M$ of order $D^{1/(k+1)}$ gives $D'=O_k(D^{k/(k+1)})$. Starting with $D_1=\lfloor n/2\rfloor$, induction and the volume lower bound prove the claimed scaling. For large $n$ the improvement is strict, so the constructed call really is new. The best single gain is $D-o(D)$. Every bundle of two or more calls earns at most $(D-1)/2$ per call, even before checking primeness. This proves the dynamic claim without guessing how a tie will be settled.

### Rule out a thin strip disguised by extra calls

Let $s_*$ be the shortest nonzero relation length in $\Lambda$. For any nonzero relation $\lambda$, each site has a representative in $B=B_k(D)$ whose predecessor by $\lambda$ lies outside $B$. Just step backwards while possible. Therefore

$$
n\le |B\setminus(B+\lambda)|\le \|\lambda\|_1 V_{k-1}(D).
$$

For the second inequality translate by one coordinate unit at a time. Each move loses one endpoint of each nonempty parallel slice, exactly $V_{k-1}(D)$ points. Sum these losses. Hence $s_*\ge n/V_{k-1}(D)=\Omega_k(D)$ on the selected histories.

For $2r<s_*$ no two vectors in $B_k(r)$ collide. For $2r+1<s_*$ there are also no extra edges between their images. Every site thus has an **exact induced lattice neighborhood** up to that scale. Monotonicity beyond it and the volume bound give $\Theta_k(r^k)$ ball growth throughout $1\le r\le D$. Simply adding shifts $2,3$ to a ring would leave a ball of at most $6r+1$ sites. This is why the latency comparison matters.

The quotient can wrap with a twist. At prime $n$ a nontrivial Cartesian product of finite cycles is impossible. The theorem concerns the routing graph at growing scales. The group of recipient labels can remain cyclic throughout.

## 5. Exact prices and deadlines give different answers

At a reached graph $G$ write $P(G)$ for the greatest available reduction in diameter per additional call. The step can proceed exactly when $\tau\le P(G)$. For existence, a sufficient bundle has an inclusion-minimal sufficient part. For the winners below, an optimal singleton itself witnesses primeness.

**Which prices stop at dimension $d$?** For fixed $d\ge2$, prices satisfying

$$
\frac{n^{1/d}}{\tau}\longrightarrow0,\qquad
\frac{\tau}{n^{1/(d-1)}}\longrightarrow0
$$

select exactly $d$ calls on every maximal run for sufficiently large $n$. Indeed, each earlier best improvement is asymptotically its old diameter. On reaching $d$, even the whole remaining diameter is too small to pay for another call. This broad sufficient range has no tuned numerical constants. A fixed absolute price cannot single out three as populations grow without bound. The same proof passes every fixed dimension eventually.

### How tight must a binding deadline be to force a new dimension?

Switch to a hard obligation. Retain an efficient $k$-call history with $D=\Theta_k(n^{1/k})$. Require $H<D$ and minimize added calls, with **no** bonus for finishing sooner. Assume one addition can meet $H$. This is automatic for $H\ge C_k n^{1/(k+1)}$ with a sufficiently large constant by §4, and impossible below the volume bound. Every successful singleton is then a cheapest complete repair.

**Sharp scale.** Over those repairs the minimum shortest relation length obeys

$$
\min_{\text{cheapest repair}} s_*=\Theta_k\left(\frac{n}{H^k}\right).
$$

This controls how far *all* winners must look like the next lattice before distinct signed count vectors coincide. The order of the bound is uniform in the inherited history under the stated diameter bounds.

**Lower bound.** Apply the slice argument in §4 to the new $k+1$ calls at radius $H$. It gives $s_*\ge n/V_k(H)$.

**Matching upper bound.** Reuse the extension construction with $M=\lceil k(2D+1)/H\rceil$. The second term in the diameter estimate is at most $H/2$. Also $M^k=O_k(n/H^k)$. There are two cases.

* If $(1+k/2)\lfloor M^k/2\rfloor\le H/2$, the constructed call meets the deadline. After $M^k$ uses of that call, $M^k w$ is an integral sum of old relations. The remaining displacement $M^k(t-w)$ is integral with length at most $kM^k/2$. Undoing it by old calls gives a nonzero relation of length at most $(1+k/2)M^k$.
* Otherwise $H=O_k(M^k)$. Take any feasible singleton. Its shortest relation is at most $2H+1$, since $H+1$ repetitions of the original ring step reach some endpoint accessible in at most $H$ calls. This also gives the required upper bound.

For any relation of length $s$, the same slice argument applied just to the sites reached at radius $r$ bounds their number by $s V_k(r)$. Thus a short relation really does reduce growth beyond its own scale. The constructed thin winner also has diameter $\Omega_k(H)$, by applying the lower bound at its actual diameter.

| Inherited service | Guaranteed scale before a relation, up to constants | Feasible deadline scale forcing the next dimension across a fixed fraction of the diameter |
|---|---|---|
| Ring | $n/H$ | $H=\Theta(\sqrt n)$ for square neighborhoods |
| Efficient two-call network | $n/H^2$ | $H=\Theta(n^{1/3})$ for cubic neighborhoods |

For unbounded neighborhoods alone, $H=o(D)$ suffices and is necessary for a guarantee over all ties. For neighborhoods spanning a fixed fraction of the diameter, $H=O(n^{1/(k+1)})$ is necessary and sufficient under one-addition feasibility. If $H$ is much larger, the thin winner above can wrap at a vanishing fraction of its diameter. The [script](verify_routing.py) checks both the delivery bound and the explicit return relation, including 41 stricter deadlines on a 31,501-site two-call network.

### On 1,009 stations the intervals are sharp

The [enumeration](verify_routing.py) starts with a ring and considers every shift up to inversion at each reached history. For a larger bundle let $\rho_j(n)$ be the first $r$ with $V_j(r)\ge n$. Then every $b$-call gain per call is at most $(D-\rho_{k+b}(n))/b$. This bounds **all** bundles including any that would fail primeness.

| Installed calls | Distinct ordered histories in the fixed numbering | Current $D$ | Best single gives | Single gain | Upper bound per call for $b\ge2$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 504 | 22 | 482 | 247.5 |
| 2 | 2 | 22 | 10 | 12 | 8 |
| 3 | 10 | 10 | 7 | 3 | 2.5 |

The exact terminal intervals on this population are therefore

| Price $\tau$ per new reversible call | Result on every maximal run |
|---|---|
| $\tau>482$ | Original ring |
| $12<\tau\le482$ | Two calls, square lattice locally |
| $3<\tau\le12$ | Three calls, cubic lattice locally |
| $0<\tau\le3$ | A fourth call qualifies |

The first added shift is 320 or 350. Both give shortest relation length 44. The ten three-call histories have shortest lengths from 11 to 16. Hence all agree with the square grid on induced balls through radius 21 at the second stage and with the cubic grid through at least radius four at the third. Even at radius five every third-stage ball contains the full 231 sites, though boundary edges may wrap.

**Hard deadline comparison.** Return to the ring and minimize the number of added calls needed to meet $H$. At 1,009 stations $22\le H<504$ requires one addition and $10\le H<22$ requires two. The exhaustive comparison of all 126,253 unordered pairs of new calls finds 1,302 reaching the minimum diameter 10. The volume bound alone would allow nine. For $H=21$, the cheapest repairs include the shifts $(1,320,2)$ with diameter 17. The third call repeats two original steps. Its relation length is just three and its radius-$r$ ball is bounded by $(4r+1)(2r+1)$, quadratic. Even the first extra call $2$ alone already meets $H=503$, with linear growth. **The first deadline forcing an additional call need not force another dimension.**

### On 625 stations the history matters

All 14 best first additions cut 312 hops to 18. Four let the next call reach eight, while ten can reach only nine. For example shift 29 allows eight and shift 43 only nine. Every two-or-more-call offer at that stage saves at most 6.5 per call. Hence for $9<\tau\le10$ four histories continue to a third call and ten stop at two. The continuing histories then stop since their remaining diameter is only eight. No probability over ties is implied.

If both additions were planned together from the ring, 34 of 48,205 pairs achieve eight. The realized first commitment can exclude every such pair. A stagewise optimum and a globally redesigned installation answer different questions.

## 6. Without interchange, latency can reward a faster nonspatial network

Keep the same clock, ring and per-call cost. Allow a new reversible permutation whose result may depend on its order relative to the old step. For $n=5^h$ use

$$
f(x)=6x+2\pmod n.
$$

It is bijective. Modulo five the two directions of this call move by $\pm2$ and the old directions by $\pm1$. Thus everyone still has four distinct neighbors. The new call fails interchange since $f(x+1)-f(x)=6$.

Starting anywhere, apply $f$ a total of $m=\lceil\log_6 n\rceil$ times. After each application insert zero to five forward ring steps. The final offset relative to $f^m(x)$ can be any integer from zero to $6^m-1$ by its base-six digits. Every target is accessible in at most $6m$ calls. Even the optimal one-addition diameter in this wider class is at most logarithmic along these populations. That is incompatible with uniform fixed-dimensional polynomial growth through the diameter. At $n=625$ direct all-source search gives eight hops, versus 18 for the best commuting addition.

**What is minimal here?** The client checks just one old step against each new call. That test is necessary and sufficient for deterministic, nonempty calls to be shifts under these hypotheses. The counterexample defeats guaranteed lattice selection when the test is dropped. It does not exclude other, weaker ways of constraining routing. Neither irreversible registration nor covariance alone entails the client's right to swap schedules.

**Follow-up.** [Order replay](order_replay.md) charges for preserving the realized effect on a fresh input. A finite price can select commuting calls or an observable central return action. Enforcing a chosen execution order in time for live delivery remains a separate problem.
