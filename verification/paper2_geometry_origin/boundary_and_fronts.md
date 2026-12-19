# What does a completed comparison buy, and which geometry does a signal see?

18 December 2026 · [Partner budget](partner_budget.md) · [Return theorem](return_cost.md) · [Agda](../../proofs/agda/RecordGeometry/BoundaryTariff.agda) · [Finite controls](verify_boundary_and_fronts.py)

## 1. A sharp funding test for a reusable interface

Retain the fixed graph, fresh independent inputs, deterministic exact equality, paid timing channels, disjoint link charges and a common source radius $h$ from the [cut argument](partner_budget.md#3-one-exact-verdict-across-a-cut). For every balanced endpoint at distance $\delta$, require arbitrarily many successive independent checks on the installed interface. A standing right includes every prefix length. An owner can delay payment within its own account only to the extent its starting balance permits. A relay has no independent income.

Let $S_w$ be the **one** finite balance left after installation. Let $T(m)$ be the cumulative credit from $m$ completed boundary comparisons, in units of affordable bit hops, with $T(0)=0$. Use the same tariff on every route. It may depend on the public number of completed uses. If there are separate liable owners, the upper bound below applies to their total authorized expenditure on this service. No reassignment of money is needed for that necessary condition.

For the positive direction it suffices that $T$ is an upper envelope. With direct resource accounting, or an optional acceptance test that converts value to affordable work at a common finite rate, the cut argument gives

$$
m(\delta-h)_+ \le S_w+T(m), \qquad
\delta \le h+\liminf_{m\to\infty} T(m)/m .
$$

Thus **any finite lower limit of average credit** suffices. Even occasional very large marginal payments are harmless if the average returns to a bounded level infinitely often. One may take the subsequence separately after fixing each route. The bound is uniform because the tariff and $h$ are common. The [return theorem](return_cost.md) then gives integer growth. If standing use is available only along a restricted subsequence, the lower limit must be taken there.

A structural way to obtain a finite bound is to allow a customer to split off one identical singleton comparison without losing any public entitlement or paying to reinstall. If valuation respects this substitution and grants no bundle premium, then

$$
 T(n+1) \le T(1)+T(n),\qquad T(n)\le nT(1).
$$

The singleton tariff itself supplies the coefficient. No numerical ceiling needs to be chosen separately. A fixed finite set of context-independent prices can likewise be bounded by its maximum. A physical ability to divide work does **not** imply this valuation rule. In particular a history-dependent ranking can reward long service streaks.

### Countermodel with no relay income and no reinstallation

For the converse funding test suppose the published tariff is actually paid, is nondecreasing, and $T(m)/m\to\infty$. A single owner can fund any fixed cost $c$ per use by leaving

$$
 S_w=\max\big(0,\sup_{m\ge1}\{cm-T(m-1)\}\big)
$$

after installation. This is finite and even prepays use $m$ before its reward arrives. Thus a finite lower limit is the sharp dividing line for **excluding arbitrary constant per-route costs by this accounting test**, given unrestricted finite deposits. For an upper envelope alone, exceeding that line only removes the obstruction.

For example pay $2i+1$ for the next completed public comparison after $i$ successes in delivering verdicts, independent of the verdict's truth value. Then $T(m)=m^2$ and a single balance $c^2$ suffices. For $m\le c$ the deposit covers everything. For $m>c\ge1$, $(m-1)^2\ge c(m-1)$ and $c^2\ge c$. One can alternatively price a singleton by the destination's public distance if route invariance is dropped.

On the [paired tree](internal_realization.md) the reduced balanced word $(abAB)^r$ has length and displacement $4r$. Mark a route once. A fresh bit travels to the other end, which compares and records one verdict. One installed contract owns its transport, pays for all its own hops and earns only for the completed comparison. Independent requesters can alternate within a fixed source ball. Addresses, acknowledgments and bounded local processing can be included by increasing $c$ once per route. With multiple owners, each can operate its own copy on reserved time slots. A requirement that every relay maintain a separate permanently unfunded account and forbid the customer from paying for transport would change the service model.

Consider a menu with one pending request at a time. Only delivery of that verdict is sufficient. Proper transport fragments cannot settle it. Offer the fixed path as the only admissible implementation for this request, with failed or partial work earning nothing. The completed transaction is prime and unbeaten. The prepayment test applies to actual balances. This example uses the debt branch or a resource test allowing savings. An optional rule demanding that **each transaction** individually pass an efficiency test against its fresh increment, with no reserve, would reject some first uses. Law 2's sufficiency, primeness and comparison conditions by themselves prescribe neither the tariff nor the conversion of credit into traffic. They also do not ensure that any standing service opens.

[BoundaryTariff.agda](../../proofs/agda/RecordGeometry/BoundaryTariff.agda) proves the singleton induction, its composition with the existing charged-layer theorem, the inequality $cm\le c^2+m^2$ and failure of the split inequality for the square tariff. The prepayment refinement, lower-limit argument and operational interpretation above are mathematical arguments.

## 2. The quadratic form depends on what carries conductance

Use the [return projection](return_cost.md) onto $Q$ with $M$ sites per fibre, and project further to its real span $V$ of rank $d>0$. Denote the positive call permutations by $P_i$ and their displacements in $V$ by $v_i$.

### Constant conductance per named port

Charge each forward edge $(x,P_i x)$ with fixed conductance $c_i>0$, retaining parallel edges. The reverse move uses the same edge. In this convention the energy is the sum of $c_i(f(P_i x)-f(x))^2$ over $x,i$. An involution can therefore contribute two parallel copies. This choice agrees with a simple unit-contact law when forward edges enumerate distinct undirected contacts once and $c_i=1$.

The projection intertwines the Laplacians exactly. Pulling back a quotient function replaces each neighbour by $q\pm [e_i]$. Averaging over each fibre commutes with the Laplacian since the ports induce bijections. Equivalently, the energy splits orthogonally into the fibre average (with factor $M$) and the fibre-mean-zero part. This holds even for nonperiodic permutations of the sheets.

For a covector $\xi$, affine projected values are harmonic and their energy density **per site** is

$$
 \xi^T A\xi=\sum_i c_i(\xi^T v_i)^2,\qquad A=\sum_i c_i v_i v_i^T .
$$

For a finitely supported correction the linear cross term vanishes, since $\sum_x(f(P_i x)-f(x))=0$. The same argument works for any periodic cell with the affine increments unwrapped across its boundary. Hence a corrector cannot reduce the affine energy. The $v_i$ span $V$, so $A$ is positive definite and $g=A^{-1}$ is the corresponding metric on vectors. The small-wave-number symbol $2\sum_i c_i(1-\cos(\xi^T v_i))$ has quadratic term $\xi^TA\xi$. The projected walk choosing signs with probabilities $c_i/(2\sum_j c_j)$ has covariance $A/\sum_i c_i$ per tick. Fix the normalization before comparing clocks or conductances.

With $x'=Bx$ we obtain $A'=BAB^T$ and $g'=B^{-T}gB^{-1}$. Regrouping the same graph into cells of a finite-index sublattice preserves the physical form. Keep the position inside the cell as an offset in the affine function and divide by the number of sites. These offsets give the minimizing periodic correction to cell coordinates by the preceding cross-term argument. For example grouping consecutive pairs on the line gives cell increments 0 and 1. The offset $1/2$ on the second site restores increments $1/2,1/2$, or 1 and 1 in original units. **Changing the physical menu** to unit-time steps $2e_1,e_2$ instead of $e_1,e_2$ changes $I$ to $\operatorname{diag}(4,1)$ in the same space on each connected component. Adding $2e_1$ while retaining the old steps gives $\operatorname{diag}(5,1)$ and keeps connectivity. A free linear congruence between arbitrary positive forms would carry no invariance content.

### What the individual sheets can retain

Uniform balanced return $b_x\le B$ gives a gap on the fibre-mean-zero subspace for the port Laplacian $L$. For each pair in a fibre choose a path of length at most $B$. Sum the path Cauchy–Schwarz bounds in the variance identity
$\sum_{x\in F}|f(x)|^2=(2M)^{-1}\sum_{x,y\in F}|f(x)-f(y)|^2$
for zero-mean $f$ on each fibre $F$. Each edge occurs only for starts within $B$ hops, with at most $M$ destinations per start. Bounded degree and $\min c_i>0$ give $\|f\|_2^2\le C E(f)$ uniformly. For $M=1$ there is no transverse subspace.

Take $\Lambda\ge4\sum_i c_i$. On that subspace $I-L/\Lambda$ has norm at most $1-1/(C\Lambda)<1$ (increase $C$ if needed). Its $n$th power propagates at most $n$ hops. The geometric series for $L^{-1}$ therefore gives exponential **absolute** decay from a localized zero-mean source, measured from its support. This proves a screening mechanism for the uniform-return twist tested in B2. Four relative data points alone do not establish a rate.

One-base return alone permits two copies of $\mathbb Z^3$ with translation ports and a sheet swap only at the origin, identity elsewhere. A commutator of translation and swap reaches the other sheet at the origin. All balanced endpoints stay above the same projected coordinate. A sheet-odd plateau on a remote cube of side $n$ has energy of order $n^2$ and squared norm of order $n^3$, ruling out a uniform transverse gap. In fact for a point current at the origin on sheet zero, let $G$ solve the scalar lattice problem $L_0G=\delta_0$ with decay at infinity. If the total cross conductance is $a$, the average potential is $G/2$ and the half-difference is $G/[2(1+2aG(0))]$ by substitution into $(L_0+2a\,\mathbf1_0)u_-=\delta_0/2$. Their ratio is constant with distance. The average tensor survives while relative sheet screening fails.

### Counterexample for one unit per distinct contact

The earlier capacity test counted each undirected contact once. Coincident ports can then give a different answer. Take sites $(n,s)\in\mathbb Z\times\{0,1\}$ and three permutations

$$
 A(n,s)=(n+1,s),\quad B(n,s)=(n+1,s\oplus b_n),\quad C(n,s)=(n,1-s).
$$

Include their inverses and use both binary values of $b_n$. At a zero, $BA^{-1}$ is a loop in walk order. At a one, $BA^{-1}C$ is a loop. Their counts identify $A=B$ and kill $C$ in the quotient, leaving exactly $\mathbb Z$ since the horizontal coordinate is unbounded. A one next to a zero gives a short balanced flip. Alternating and period-four patterns have uniformly bounded return.

The simple horizontal conductance per lane across cut $n$ is $1+b_n$. Pin both lanes equally at each end of a finite interval. Lane symmetry and uniqueness give a scalar series circuit, so the effective coefficient per lane over $N$ steps is

$$
 K_N=N\Big/\sum_{n=0}^{N-1}(1+b_n)^{-1}.
$$

Alternation gives $4/3$, repeating $0001$ gives $8/7$, with the same named projections and same sheet count. Taking the product with a vertical translation gives different horizontal responses relative to the unchanged vertical one. Even uniform return need not ensure existence. Start with $0001$, then at stage $j=1,2,\ldots$ append $j$ times the current length in copies of $0101$ for odd stages or $0001$ for even stages. Repeat $0001$ to the left. A change of bit is always within four steps, so a bounded walk to a commutator and back flips the lane everywhere. The latest block occupies $j/(j+1)$ of the positive interval. At its endpoint the mean resistance differs by at most $1/[8(j+1)]$ from that block's mean, and the coefficient differs by at most $2/[9(j+1)]$ from its limit along that parity. The two limits $4/3$ and $8/7$ disagree. This refutes an unconditional homogenization claim for distinct contacts. The rank threshold in the [capacity argument](partner_budget.md) did not require a limiting coefficient.

## 3. Which deterministic fronts have to be polyhedral?

Distinguish available hops, allowed paths and actual influence. For actual influence use the cumulative set of sites where changing one input can change a reading by time $t$. A bound on available hops gives only an outer bound on this set.

**All paths available.** At a fixed base, the [return distance estimate](return_cost.md) already has a fixed additive error $b_x$, so the projected cumulative hop ball converges after division by time to the convex hull of the signed projected steps. Uniformity in the base requires additional control. At rank at least two this polytope cannot be an ellipsoid.

**Finite routing states.** Suppose legal paths are exactly walks of a finite strongly connected directed controller with an assigned displacement on each edge and one tick per edge. Suppose every permitted path can transmit an observable distinction, without cancellation or further global constraints. Then the limiting cumulative velocity set is the convex hull of zero and the finitely many simple-cycle mean displacements. Removing cycles leaves a bounded simple remainder, giving the outer inclusion up to $O(1/t)$. Conversely concatenate repetitions of the cycles in the required time proportions, rounding down after reserving bounded time for connections. This realizes every convex combination to bounded displacement error. Positive integer durations can be subdivided. Reversibility is unnecessary for this proof. Strong connectivity and the identification of path reachability with influence are substantive assumptions.

**Reversible finite local memory alone allows a round front.** On the ordinary rank-two translation graph, prescribe a fixed parent at every nonzero lattice site $x$. Decrease its largest absolute coordinate by one toward zero, breaking ties in favour of the first coordinate. The result is a spanning tree. Set

$$
 \tau(x)=\lfloor3\|x\|_2\rfloor,\qquad
 \ell(x)=\tau(x)-\tau(\operatorname{parent}(x)).
$$

Writing $m=\|x\|_\infty\ge1$, the radius drops by $(2m-1)/(\|x\|_2+\|\operatorname{parent}(x)\|_2)\ge1/(2\sqrt2)$. It drops by at most one, so $\ell\in\{1,2,3\}$. Subdivide the tree edge into $\ell$ unit edges, storing at most two buffer vertices at its child site. Parent directions and delays form a finite static label alphabet. They can be read locally and kept unchanged.

Put two bits $(a,b)$ on each original or buffer vertex of the subdivided tree. At each tick update simultaneously by

$$
 (a,b)\longmapsto (b\oplus H a,\ a),
$$

where $H$ takes the XOR of the neighbouring first bits. The inverse on $(u,v)$ is $(v,u\oplus Hv)$. Both directions are local with bounded valency. Unused buffer slots can be left fixed. An initial flip of the first bit cannot arrive before tree distance. At that distance exactly one shortest path contributes, with coefficient one, since the update's leading term at time $t$ is $H^t$. Later cancellations cannot remove an earlier arrival.

From the origin, delays telescope. At the designated original vertices the exact cumulative front is $\{x:\lfloor3\|x\|_2\rfloor\le t\}$. This rescaled set approaches the disk of radius $1/3$. For any other **fixed** source $z$ the arrival time differs by at most $\tau(z)$ by the tree triangle inequality. The construction extends to rank $d$ with any integer scale greater than $2\sqrt d$.

The price is an imposed inhomogeneous background encoding a radial tree. For example $(1,n)$ and $(-1,n)$ have lattice distance two and meet on their parent paths only at $(0,1)$ for $n\ge1$. Their signal delay diverges. No uniform moving-observer limit or Lorentz symmetry follows. This example resolves the broad finite-valency question while leaving the translation-invariant, unprogrammed dynamics question separate.

## 4. Checks and scope

From the repository root with Agda 2.8.0 and Python 3.10+ run

~~~powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/BoundaryTariff.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_boundary_and_fronts.py
~~~

The audit checks 3,876 split schedules, 4,800 excess-distance challenges, 1,376 prepaid comparisons, four sheet counts at 25 slopes each, cell regrouping, changing strides, two periodic simple-contact coefficients and five growing block endpoints. A separate one-dimensional plateau tests the transverse energy mechanism. The XOR simulation checks inversion at every tick and first arrivals at 1,305 original sites for the origin, plus the triangle bound from a second source. Its 2,184 internal buffers are local state. These finite checks supplement the arguments above. The analytic geometry and dynamics are outside the Agda proof.
