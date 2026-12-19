# Homogeneous local rules, strict influence and round readings

18 December 2026 · [Earlier front question](boundary_and_fronts.md) · [Integer checks](verify_homogeneous_fronts.py) · [Cyclic ball proof](../../proofs/agda/RecordGeometry/CyclicBall.agda)

**Results.** Even on the unrestricted full shift, translation invariance and finite range do not force the convex hull of strict influence to approach a polytope. Section 2 gives a finite-alphabet example with an exposed circular arc. Its validator is irreversible. Section 3 gives a separate **reversible** finite-alphabet construction on a blank background. A single-site seed produces sparse round shells of observable pulses inside a polyhedral speed bound. The shells encode a programmed measurement and have no claim to be a universal speed of communication.

## 1. Three different front tests

Let $S_t$ consist of displacements at which two initial configurations differing only at the origin can give different site states after $t$ steps. The background can vary with the test. Use a translation-invariant deterministic update of finite range on $\mathbb Z^d$, with unrestricted configurations.

* If the one-step transmission stencil is $V$, then $S_t\subseteq V+\cdots+V$ with $t$ summands. The outer bound divided by $t$ is contained in $\operatorname{conv} V$. It may be very loose. Two independent bits shifting in different directions give just two points at each positive time.
* In fact $S_{s+t}\subseteq S_s+S_t$. At the intermediate time change the finitely many differing cells one by one. One change affects the final output. Translation invariance lets us move that change to the origin. This argument concerns actual dependencies, including cancellations.
* Write $C_t=\operatorname{conv}(\bigcup_{0\le j\le t}S_j)$, taking $S_0=\{0\}$. Then $C_{s+t}\subseteq C_s+C_t$. For each direction $u$, $h_t(u)=\max_{x\in C_t}u\cdot x$ is subadditive. Division into blocks of length $m$ and a bounded remainder gives $\lim h_t(u)/t=\inf_{m\ge1}h_m(u)/m$. Stencil boundedness gives a common Lipschitz constant on the unit sphere, so finite nets give uniform convergence. Thus the scaled cumulative hulls converge to a compact convex body, possibly lower dimensional. The same reasoning applies to exact-time hulls when $S_t$ never empties, in particular for reversible rules. No step guarantees finitely many supporting faces.

The [finite controller proof](boundary_and_fronts.md#3-which-deterministic-fronts-have-to-be-polyhedral) assumes every allowed route can carry a distinction. A finite alphabet per site allows an unbounded number of sites to participate in checking a route. A third test, the response of a particular local detector on one prepared background, is addressed in §3.

## 2. A curved boundary of the strict influence hull

Here is an explicit rule on the square lattice with coordinates $(x,z)$. Use static tracks holding bits $a,b,q$ and four integers in $[-2,2]$ named $F,G,U,V$. At each site test the nearest-neighbour conditions
$$
 \Delta_x a=\Delta_x q=\Delta_z b=0,\qquad
 \Delta_z F+\Delta_x G=a-b,\qquad
 \Delta_z U+\Delta_x V=q-ab
$$
where the differences are forward differences. Call the conjunction $g$. Static data are arbitrary initial cell contents. We impose no global admissibility constraint.

There are four mask registers storing consecutive layers, initially arbitrary. At time $t\ge0$ insert
$$
 m_{t+4}(y)=g(y)\ \land\!
       \bigwedge_{\|v\|_\infty\le1}m_t(y+v)
$$
and discard the oldest layer. Use $m_t$ for the data update, so at time zero the four registers represent $m_0,\ldots,m_3$. A true $m_t$ requires all local tests within sup radius $\lfloor t/4\rfloor-1$ to pass. Dependence of $m_t$ on initial data has radius at most $\lfloor t/4\rfloor+1$. Slow validation keeps validation errors from carrying information at the exposed speeds.

Two more bits store $s_t,s_{t-1}$. Set
$$
 s_{t+1}(x,z)=m_t(x,z)\land s_{t-q(x,z)}(x-a(x,z),z-1)
$$
and retain $s_t$. Each successful row advances by $(a,1)$ in $1+q$ ticks. All shifts, tests and delays are bounded, and there is no built-in origin or absolute time.

### Upper support bound, including changes of the mask or static data

On any good $K$ by $K$ square, $a,q$ depend only on the row, and $b$ only on the column. Summing both difference equations leaves bounded boundary terms of order $K$. Thus, with bars denoting averages,
$$
 \bar a-\bar b=O(1/K),\qquad \bar q-\bar a\,\bar b=O(1/K).
$$
The product factors exactly because the row and column bits separate. Consequently $\bar q=\bar a^2+O(1/K)$. For $0\le p\le1$ take the normal $n_p=(2p,1-p^2)$. A block of $K$ consecutive data steps across such a square has normal displacement minus elapsed time
$$
 K(2p\bar a-p^2-\bar q)=-K(\bar a-p)^2+O(1)\le O(1).
$$
The horizontal variation of that path is at most $K-1$ between its $K$ arrival cells, so one square suffices.

To justify applying this bound to **arbitrary** initial pairs, trace a differing output backwards. A differing data bit has one run where it is one. As long as the selectors and gates agree, its chosen predecessor differs, and the same run continues to have ones with true masks. Stop at the initial layer or at a differing selector or mask. In the latter case, up to that time $u$ the displacement from the initial perturbation is at most $u/4+O(1)$ in sup norm. Its normal displacement is at most $2(u/4+O(1))$ since $\|n_p\|_1\le2$. Outputs on the static and mask tracks satisfy this bound directly. Storage of one old data bit changes endpoint times by at most one.

For a horizon $t$ use $K=\max(1,\lfloor\sqrt t\rfloor)$. Discard $O(K)$ initial ticks of the trace in forward time if necessary, so all later true masks certify a good square around each block of $K$ arrivals. The unfinished block has bounded cost per tick. Summation yields $h_t(n_p)\le t+O(\sqrt t)$, uniformly in the tested inputs. The masks need never have been initialized honestly.

### Matching witnesses for every rational slope

Take $p\in[0,1]$ rational. Write $A(z)=\lfloor pz\rfloor$, $B(x)=\lfloor px\rfloor$, $J(z)=\lfloor p^2 z\rfloor$. Choose $a=\Delta_z A$, $b=\Delta_x B$, $q=\Delta_z J$. For either triple $(h,H,\eta)=(z,A,1)$ or $(A,J,a)$, set $K(x,z)=\{p x h(z)\}$, the fractional part, treating $z$ in the first triple as the identity function. Use the flux pair
$$
 H(z)-p h(z)+\Delta_x K,\qquad \eta(z)\{px\}-\Delta_z K .
$$
Both components are integers since the fractional parts cancel modulo one. Their absolute values are at most two. The mixed differences cancel, leaving $\Delta_z H-\eta b$. This proves both constraints everywhere, including at negative coordinates.

Initialize all masks true. Flipping only $s_0(0,0)$ gives a distinction after $j$ rows at $(\sum_{z=1}^j a_z,j)$ in $j+\sum_{z=1}^j q_z$ ticks. There is only one predecessor. The scaled velocities tend to
$$
 v(p)=\left(\frac p{1+p^2},\frac1{1+p^2}\right).
$$
The old-bit register preserves the distinction during any extra tick, giving the same conclusion for exact-time hulls. Closure includes every real $p$ in the interval. Now $n_p\cdot v(p)=1$ and $v_x^2+(v_z-1/2)^2=1/4$. The upper bounds in neighbouring directions force a unique contact for each $0<p<1$ by differentiating $n_p\cdot v\le1$ at equality. Hence there is a circular arc of exposed points. Independent planar copies give the same obstruction in higher dimensions.

This refutes a general polytope theorem even after convexification. It uses the full worst-case definition, and the witnessing background may depend on the direction. The mask operation discards information. This proof does not settle the stricter question about worst-case convex hulls for **reversible** finite-alphabet rules.

## 3. A reversible classical rule with spherical detector arrivals

Fix $d\ge2$. The following construction is a finite local algorithm. It starts with a **single marked cell** on an otherwise blank lattice. Translations of the seed translate the whole experiment. There are no preassigned directions or delays at individual sites. A detector is the same Boolean function of the local state at every site. Equivalently one can XOR its value into a spare zero register by a pointwise change of coordinates and conjugate the update by this involution. Thus a detector pulse can be an actual cell bit.

Put $C=8d$. We obtain the following precise form of a round observable front.

* Every late pulse at $(x,t)$ has $\|x\|_2/t\to1/C$ uniformly.
* For any large real $T$, in a window of width $o(T)$ about $T$ the detected points divided by $T$ approach the entire radius-$1/C$ sphere in Hausdorff distance. There are no earlier detector readings at those points for sufficiently large scales. The rescaled cumulative detector sets approach the closed ball.
* The readings are sparse. This is neither simultaneous illumination of all directions at each exact tick nor a statement about a positive fraction of the microscopic energy. Other registers carry faster traffic. In particular it is **not** an isotropic strict information cone.

### Routing a binary sequence

A time stream injected at the origin can be read in the positive orthant at time $t-\sum_j w_j x_j$ with any fixed positive integer delays $w_j$. More precisely the local bit at time $t$ equals that source sample, with negative-time samples zero. Use one delay line of $w_j$ registers per axis. On a tick rotate each line by one, shifting the returning last register by $+e_j$ into the first position. XOR the current source pulse into the first line at the emitting cell. In increasing axis order XOR each updated first register into the next line's first register at the same site. The resulting recurrence is
$$
 z_j(x,t)=z_{j-1}(x,t)\oplus z_j(x-e_j,t-w_j)
$$
with $z_0$ the injected sequence at the origin and zero elsewhere. Each earlier stage is supported on the coordinate subspace generated so far. Inducting along axis $j$ shows that there is exactly one contributing copy at each point of the orthant. The last register value used for observation is the **first slot of the final line**. Undo the taps in reverse order, remove the injected bit and undo the shifts. This is a permutation even away from the intended experiment.

Use independent copies for each sign orthant and four scale colours, taking an OR of detector readings. Below $x_j\ge0$ denotes a coordinate in its selected orthant. In each bank one stream has unit delays along all axes and the others add $w=1,2,4$ ticks on one axis $j$. Thus the source times seen in the bank are
$$
 A=t-\sum_j x_j,\qquad A_{jw}=A-w x_j .
$$
The detector for a bank is the AND of all $1+3d$ output bits. We must prevent pulses intended for different sites from making a false coincidence.

### Scheduling and exact rejection of false coincidences

At scale $k$ put
$$
 R=2^k,\quad b=5(d+1)+3,\quad
 n=2^{\lfloor(k-5(d+1)-2)/b\rfloor},\quad
 M=(2n)^{d+1},\quad D=M^3,\quad Q=4M^5 .
$$
Start at a sufficiently large fixed $k_0$. Then $R\ge n^2 Q$ and $n\to\infty$. Use bank $k\bmod4$. For each $n\le i<2n$ and $u\in\{0,\ldots,n\}^d$ with $\max u_j=n$, define a target
$$
 r=Ri/n,\qquad x_j=Q\left\lfloor\frac{r u_j}{Q\|u\|_2}\right\rfloor .
$$
The tuple $(i,u_1,\ldots,u_d)$ is an identifier less than $M$ in radix $2n$. Read its binary digits as ternary digits to get $h$, and put $\tau=D h$. Then $0\le\tau<Q/4$, since $3^{\log_2 M}\le M^2$. Set $t=Cr+\tau$. In the base stream place a single pulse at $A$ and in each other stream one at its own $A_{jw}$. Do this for all targets. All these times have residue $\tau$ modulo $Q$, since $R/n$ is a multiple of $Q$. Arithmetic for the spatial floors needs only integer square root and division.

Each time lies between $(C-d-4)R$ and $(2C+1)R$. Within a bank distinct scales have radii differing by at least 16, so these time intervals are separated by a factor exceeding two. At a coincidence $A_{j4}\ge0$ implies $x_j\le A/4$. Hence $A_{j1}$ and $A_{j2}$ belong to $[A/2,A]$ and must have the same scale as $A$. Now
$$
 2A_{j1}=A+A_{j2}.
$$
Reducing modulo $Q$ gives the same equality of tags as ordinary integers because the tags are below $Q/4$. Binary digits used in base three forbid a nonconstant three-term progression. There is no carry in the sum of two tags after dividing by $D$, and twice a digit has value zero or two. Thus all three identifiers agree. Applying this to each axis pins every coordinate and the observation time to the single target named by $A$. Conversely every target fires. Each stream has spacing at least $D$ within a scale by distinct residues divisible by $D$.

The radial error is at most $\sqrt d\,Q$ and the timing offset is less than $Q/4$. The normalized directions $u/\|u\|$ form an $O_d(1/n)$ net by scaling a desired unit vector to maximum coordinate $n$ and rounding. Adjacent radii, including the dyadic join, are spaced by $R/n$. These bounds give the stated window, of order $O_d(T/n)$ at the relevant scale. Distinct radial levels cannot hit the same point for large $k$, since the quantization error is of lower order. For a fixed radius two distinct grid directions are separated by at least $c_d/n$ on the unit sphere, since the inverse map $v\mapsto v/\|v\|_\infty$ is Lipschitz there. This also dominates rounding. Coincident copies on a coordinate face agree in time. Hence late detections are first arrivals for the detector. Filling successive radii and discarding any fixed finite initial region after rescaling gives the cumulative ball.

### Finite-state implementation of the source

A schedule is useful only if the rule can produce it. The following details avoid assuming an outside clock or an infinite internal register at a site.

1. Give each stream a separate ordinary one-dimensional finite-alphabet work tape in the first coordinate, initialized by the seed. A head and its finite control can be updated by a radius-one rule using marked symbols, extending the rule arbitrarily on illegal patterns while preserving blank. After a pulse, scan the at most $M$ identifiers to select the least later time in this stream, moving to the next scale of its colour if needed. Inputs, temporaries and comparisons use $O_d(k)$ bits. Shift-and-add multiplication, binary long division and binary search for the floor use polynomially many head moves in $k$ per identifier. Thus the work costs $O_d(M\,\mathrm{poly}(k))$ ticks. This fits strictly inside every gap $D=M^3$ for large enough $k_0$. Scale changes have larger gaps. A fixed initial program and constant starting scale can be written by a finite control launched from one site.
2. A parallel track gives exact timing. Start with $b_j=c_j=0$ at tape positions $j\ge0$. At the marked start toggle $b_0$ each tick and set $c_0'=b_0$. At $j>0$ set $b_j'=b_j\oplus c_{j-1}$ and $c_j'=b_j\land c_{j-1}$. By induction $b_j(t)$ is bit $j$ of $\max(t-j,0)$. For example the incoming carry toggles it at $t=j+\ell 2^j$ for each integer $\ell\ge1$. To announce a target $v$, choose a width $B$ with $2^B>v$. Cell $j<B$ compares its bit to bit $j$ of $v-2j$ and ANDs the answer with the previous tick's comparison result from $j+1$, using true past the highest position. At the origin at time $t$ the compared bits are bit $j$ of $t-2j$ and $v-2j$. Starting at the low bit these equalities successively force $t\equiv v\bmod 2^{j+1}$. Disable output while writing the target and until at least $2B$ pipeline ticks have elapsed, then arm until the pulse. This overhead fits the gap. The comparison can be read from the current bits and the neighbour's preceding comparison by one update, using the same tick convention as the taps.
3. Make the entire tape update reversible with one transverse direction, available for $d\ge2$. On parallel rows let $A$ be the tape state encoded by bits and $B$ an auxiliary track. Apply $(A,B)\mapsto(B\oplus f(A),A)$ where $f$ is one tape update using only that row and any fixed seed markers. Shift the second track by $+e_2$. Invert by undoing the shift and XOR. Rows below the source stay blank in the experiment, so the source row always receives zeros and executes $f$ exactly. Only a stationary seed marker enables injection into the routing lines. The garbage above the row cannot become an emitter or return to the source. Keep markers fixed and undo the reversible stages in opposite order. All rules are translation invariant with finitely many local tracks and a bounded neighbourhood.

This construction uses unbounded **space** over time for history, a distinguished seed, and a detector tailored to the computation. The nonlinear gates and integer scheduling require neither wave superposition nor stochastic or quantum dynamics. For an exact polyhedral outer hull in the same example, adjoin independent registers shifting by each corner of a lattice cube enclosing the update stencil. Their extreme velocities are realized on arbitrary inputs, and the detector ignores them. This last addition changes no pulse and is only a control distinguishing the two definitions of front.

## 4. Cyclic balls and verification

For the separate nested-roster question, use signed walks on the allowed shifts $1,L,L^2,L^3$. Represent a lattice point by a walk of length at most $R$, identifying equal signed counts. Use the same walk representatives for the cyclic ball, identifying equal sums modulo $L^4$. In both presentations adjacency means equality after one permitted step. This automatically covers every ball vertex, since a point in a word ball has a walk representative by definition.

[CyclicBall.agda](../../proofs/agda/RecordGeometry/CyclicBall.agda) compares $u^++v^-$ with $u^-+v^+$ to avoid signed division. Packing with arbitrary high digits on both sides represents equality modulo $L^4$. Each compared digit is at most the sum of the two lengths. The lemma *peel* strips one equal low digit and cancels the factor $L$ by induction. *decode* iterates it. If $2R+1<L$, *vertices* reflects equality and *edges* reflects adjacency even with the one extra step. *project* gives both forward implications. The identity on walk representatives therefore induces the labelled graph isomorphism. *connected* spells every natural representative by unit steps, uniformly in the allowed axes. This covers all eight choices containing the unit shift. The module uses relations on representatives directly, with no quotient type or analytic Laplace solver. If $2R+1=L$, the endpoints $\pm R L^3$ become neighbours in menus containing the highest shift, an extra edge for $R\ge1$.

Run from the repository root with Agda 2.8.0 and Python 3.10+.

~~~powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/CyclicBall.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_homogeneous_fronts.py
~~~

The integer audit checks 33,684 periodic flux cells, the delay counter and pipelined comparisons over 2,047 ticks, 22 reversible routing steps, all potential same-scale coincidences for seven sample grids in two and three dimensions, 48 cyclic menus with induced edges, and nine equality-boundary controls. It uses smaller sample scale indices than would be needed for a tape head to complete its computation. It tests components and schedules, without simulating a compiled universal tape machine or certifying asymptotic results by enumeration. The Agda result concerns only the cyclic ball. Sections 1–3 are mathematical constructions.
