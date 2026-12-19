# Which one-bit systems can interact?

19 December 2026 · Stream A, Gap 1, A7 · [Agda](../../proofs/agda/RecordGeometry/OperationalSigns.agda) · [Exact controls](verify_operational_bits.py) · [Slabs](verify_slab_modes.py)

**Result.** Public agreement and a local price for a seal permit a discrete toy bit under the menu below. Even continuous pure-state transitivity and a generator for every observable permit the Cartesian body $B^3\times B^3$. A stronger test is to demand a continuous **interaction**. For two identical locally tomographic systems with full local rotations and product tests, this eliminates every Cartesian power of a ball with two or more factors, and every single ball except dimension three. The proof below covers this family. It leaves the choice of family, effect menu and composition law open.

## 1. Capacity, questions and records

Capacity means the largest number of preparations perfectly identified by **one** allowed measurement. Incompatibility means no allowed joint measurement with the stated marginals. A pair of different functions on a classical sample space can always be read together if all refinements are allowed. Distinct questions alone do not establish incompatibility.

| System | Pure preparations | Reversible examples | Questions and bipartite control |
|---|---|---|---|
| Classical bit | Two points | Swap | Deterministic surjections differ at most by a flip. Local CHSH at most 2. |
| Toy bit | Uniform on any two of four points | All 24 ontic permutations | Choose one of three balanced partitions. Incompatible in this menu. Local hidden answers obey CHSH at most 2. |
| Square | Four corners | Eight affine symmetries | Two sharp coordinate tests. Minimal product gives CHSH at most 2, maximal permits 4. |
| Complex qubit | Unit 2-sphere | Proper rotations | Orthogonal spin questions. Standard quantum composition gives CHSH up to $2\sqrt 2$. |
| Cartesian double ball | Pairs of unit vectors | Independent proper rotations | Contains a square retract. Minimal and maximal products again separate. |

All five have capacity two. For any centrally symmetric convex body centred at zero, an affine outcome effect attaining 1 somewhere has value at least 1/2 at zero by evaluating at the antipode. The outcome effects sum to 1, and each example admits a perfect binary test. On toy supports, certainty also requires disjoint supports, so at most two fit. Capacity bounds a single decoding measurement. It places no bound on private memory or the number of choices of question.

**Toy menu and selection.** Take two hidden bits and tests $X,Y,X\oplus Y$. On each round, one externally requested test per enabled site is fixed. A legal seal appends its signed answer to that site's log and replaces the support by the full matching cell. Both supported answers are admissible. A repeat gives certainty, and a different partition gives two possible answers. Before a seal, ontic permutations are reversible with tests transported. After a seal, future operations preserve old answers in the log. Distinct sites use independent preparations and logs. Their seals commute including branch weights. This is confluence of independent actions for fixed outcomes. It imposes no identification of alternative answers or conflicting tests at the same site.

Give each site one unit per round, charge one per seal, value filling that fresh required position, and order reports by inclusion at no higher price. Empty proposals fail, one firing is sufficient and prime, and a longer sequence has a sufficient first firing for this local obligation. Another site cannot supply that position. Equal-price supported answers tie. The reset stays in the six-state set, so induction permits arbitrary finite histories with fresh credits and passive storage. Uniform weights describe the toy experiment. Selection alone assigns no chances. The [exact check](verify_operational_bits.py) covers every local support and question pair at two sites, all 324 diamonds, and all relabelings. This is a countermodel to inference from **these** public and budget clauses. It assumes the menu, replenishment, private support and a local valuation. It does not implement the full foundations program, a fixed lifetime memory cap, or entangled preparations.

Each sharp toy partition has a different partition crossing both cells. A common deterministic refinement needs singletons. Random choice of a partition and postprocessing cannot help since saturation on the two certainty preparations forces every positive-weight component to read that very partition. Yet on the convex octahedron with **all** affine measurements, $p(a,b)=(1+ax+by)/4$ for signs $a,b$ is a joint test of X and Y by $|x|+|y|\le1$. The operational restriction matters even with the same six vertices. Randomized preparations also give a continuous convex hull without continuous reversible motion.

For the square, a joint ++ event must occur at ++ and be absent at the other three corners. The two opposite-corner mixtures give the same centre and disagree on that event. Agda checks this support contradiction. For qubit projectors a positive joint element dominated by two different rank-one projectors has support in their zero intersection. Four such elements cannot sum to identity. For CHSH, deterministic local signs give $a(c+d)+b(c-d)=\pm2$. The PR table assigns probability 1/2 to $a\oplus b=xy$ per satisfying output pair, yielding uniform marginals and score 4. Quantum unit spin observables on a unit vector give the bound $\|(B_0+B_1)\psi\|+\|(B_0-B_1)\psi\|\le2\sqrt2$ by the parallelogram identity (tensor identities implicit). The Bell state with X,Z and their normalized sum and difference attains it. The script checks the scaled value exactly. The same XZ witness uses only real amplitudes.

## 2. A connected counterexample and a route to roundness

A reversible affine map of a polytope permutes its vertices. A continuous path from identity fixes each vertex and hence the hull. The finite toy set has the same obstruction in its ordinary topology. A single nonidentity permutation is easy in either system.

Now take $K=B^3\times B^3$ as **one** state body with all affine effects. Its pure pairs are one orbit of $SO(3)^2$. Six observable coordinates modulo constants correspond equivariantly to six generators via $(u,v)\mapsto(u\times -,v\times -)$. Each flow conserves its own observable. These are all connected affine symmetries. Indeed the polar unit ball has norm $\|u\|+\|v\|$ and two connected extreme spheres in complementary subspaces. A path from identity preserves each sphere, hence acts orthogonally on each span. The primal body has boundary segments, so is no ellipsoid. The square embeds by $(s,t)\mapsto(se_1,te_1)$ and projects back by first coordinates. A joint readout would restrict to the impossible square joint test. Applying the embedding on each side to a PR state is positive on product effects by pullback, hence allowed by maximal composition. Minimal composition still gives only local correlations.

**Sufficient extra premise.** In a finite-dimensional compact convex state body with full affine effects, require every binary effect attaining both extremes 0 and 1 to have a unique pure preparation for certainty of 1. Every supporting functional rescales to such an effect. Every proper exposed face is then a singleton, so the entire boundary is pure. If reversible affine symmetries act transitively on pure states, centre at the centroid and use the inverse covariance of uniform volume as invariant inner product. The boundary has constant radius in this norm. Every ray meets it, hence the body is an ellipsoid. This proof uses both hypotheses. The premise excludes residual freedom after a certain answer. Charging only the answer gives no such exclusion. Even for a ball, transitivity need not supply **all** rotations as physical gates.

Gemini's [Agda module](../../proofs/agda/SelectionDepth/UncommittedCoherence.agda) proves equivalence of public test profiles. Its transformation lemma takes preservation as input. Reversible private permutations can violate that input, e.g. swap two hidden bits when only the first is read. The arithmetic implication to 0 or 3 is sound (the two witnesses reduce by computation). Using it physically presupposes the rotation group and matching dimensions. Equality of dimensions alone supplies no operational generator map. The Bool dichotomy concerns deterministic surjections. A third classical point already permits two noncomplementary surjections, though all four joint truth patterns require four points.

## 3. A two-party interaction test

This is a short derivation for a restricted family. For the established ball results see [Masanes, Müller, Pérez-García and Augusiak](https://arxiv.org/abs/1111.4060) and [Krumm and Müller](https://arxiv.org/abs/1804.05736). We only ask about the identity component, with full independent rotations available. We do not classify all composites.

**Assumptions.** Each local body is a Cartesian product of $r\ge1$ copies of the Euclidean unit ball in dimension $d\ge2$. Allow independent $SO(d)$ on each coordinate, all product preparations and all product tests of unit directions on individual coordinates. Take finite-dimensional affine, locally tomographic composition with a closed matrix group of reversible gates containing these local rotations. The state coordinates are $1,a_i,b_j,T_{ij}$, with $T_{ij}=a_i b_j^t$ on products. These products span the normalized affine space since local preparations span each local space. A product effect has probability

$$
(1+u^t a_i+v^t b_j+u^t T_{ij}v)/4.
$$

A generator acts linearly on homogeneous coordinates. Its derivative evaluated on products is separately affine in the **whole** Alice vector and the **whole** Bob vector. In particular there are no terms multiplying two different Bob coordinates. Derivatives are taken at a product input at time zero, along a two-sided one-parameter group.

**Two constraints.**

1. At unit $a_i$, $a_i^t\dot a_i=0$ by the marginal bound in both time directions. For fixed Bob and other Alice inputs write $\dot a_i=c+M a_i$. Testing opposite unit vectors gives $c=0$ and $M$ skew. Separate affinity excludes dependence of $M$ on other Alice coordinates. Thus $\dot a_i=(M_i^0+\sum_j M_{ij}(b_j))a_i$, with each $M_{ij}$ linear and skew-valued. The same holds for Bob.
2. At unit $b_k$, take $v=-b_k$. The product probability vanishes for every $u$ and its derivative must vanish. Hence $\dot T_{ik} b_k=\dot a_i$. Also, for any allowed state with unit Bob marginal, positivity for both signs of $u$ forces $T_{ik}b_k=a_i$. In fact $T_{ik}=a_i b_k^t$. To see this, conditioning with Alice directions $\pm u$ gives vectors $b_k\pm T_{ik}^t u$ of norms at most $1\pm u^t a_i$. Their sum has norm 2, forcing both along $b_k$ with those lengths, including the zero case.

**Cartesian obstruction ($r\ge2$).** Fix $j$ and choose a spectator $k\ne j$. Difference constraint 2 between two values of $b_j$, holding all else fixed. The difference $\Delta\dot T_{ik}$ is independent of $b_k$ by affinity, as is $\Delta\dot a_i$. At $b_k=w$ and $-w$ for one unit $w$, the same marginal difference equals both $\Delta\dot T_{ik}w$ and its negative. It vanishes. All $M_{ij}$ therefore vanish, and likewise Bob's couplings. Subtract the available local skew generators. The remaining generator has zero marginal action everywhere by spanning. Its flow fixes the marginals, so on pure products all $T_{ij}$ are fixed by constraint 2. These products span, so the remainder is zero. This eliminates the double-ball counterexample **if** interaction is required.

**Single ball ($r=1$).** Subtract local terms again. Write the remaining marginal actions as $M(b)a,N(a)b$.

* If one marginal action is zero, say Bob's, his marginal stays fixed throughout the flow by spanning. For unit $b$ the state remains a product by constraint 2. Thus $\dot T=M(b)a b^t$ on products with unit Bob. The right side is even in $b$, while the left is affine in $b$, hence constant on the unit sphere for fixed $a$. Its row space lies along every $b$, so it is zero for $d\ge2$. This kills both marginal actions and then the whole generator as above.
* Conjugate the generator by Alice's diagonal sign rotations $D=\mathrm{diag}(s_1,\dots,s_d)$ with product of signs 1. A coefficient of $M$ in skew position $i,j$ transforms by $s_i s_j$. A coefficient of $N$ multiplying $a_k$ transforms by $s_k$. If $M$ has a nonzero coefficient, average the conjugates weighted by its sign $s_i s_j$. This lies in the Lie algebra by linearity and retains that coefficient. Every differing character averages to zero, by pairing signs with their translate by a distinguishing double flip.
* Agreement on all double flips requires $k$ distinct from $i,j$ (flip both), and no fourth axis (flip it and $i$). Thus unless $d=3$, the average has zero Bob action, a contradiction. In dimension three the complementary signs do agree. Ordinary two-qubit evolution $\exp(-i\theta Z\otimes Z/2)$ on $|++\rangle$ is an existence witness. At $\theta=\pi/2$ the reduced state is maximally mixed by cancellation of the off-diagonal terms. Positivity follows for every angle from unitarity and positive effects.

[OperationalSigns.agda](../../proofs/agda/RecordGeometry/OperationalSigns.agda) checks the distinctness and coverage implication for arbitrary decidable axes, the abstract opposite-sign cancellation step and the square support contradiction. The convex, derivative and Lie-algebra arguments above are mathematical proofs outside Agda. The rational script independently checks character matches for dimensions 2 through 16. No claim that the two laws force tomography, a nonlocal generator, local rotations or Hilbert-space composition follows.

**Matched negative control.** In [the Stream B probe](../probes_b/gpt_bloch_and_entanglement_probe.py), the first bad plane starts from $a=e_1,b=e_2$ in our control. It sends $(a_1,T_{12})=(1,1)$ to $(c+s,c-s)$ with $c=\cos\theta,s=\sin\theta$. The second plane is idle. For $u=-e_1,v=-e_2$ the probability is $-s/2$, negative at the probe's 0.6 radians even for $d=3$. The rational rotation $(4/5,3/5)$ gives exactly $-3/10$. No intermediate tensor cone retaining these product tests can rescue this gate. Comparing it and eleven random generators against a deliberately valid unitary cannot by itself select dimension. The probe samples nine qubit angles, uses a half-angle in the exponential, and does not compute CHSH.

## 4. Slab cross-check

The Gaussian calculation assumes a site tensor factorization and canonical oscillator vacuum, independently of the bit composite in section 3. In transverse Fourier coordinates each real mode contributes a periodic chain with squared frequency
$\mu^2+\sum_i c_i h(q_i)$, $h(q)=4\sin^2(q/2)$. The transverse change of basis acts separately inside and outside a full slab. Restrict the inverse Fourier coefficients of $1/(2\omega)$ and $\omega/2$ to the slab. With $X=LL^t$, diagonalize the symmetric $L^t P L$. Counting both conjugate modes reproduces the six original slab values to rounding. In contrast, a partition into independent real normal modes of the **whole** Hamiltonian has zero vacuum entropy. This changes the subsystem and loses the spatial cut. A different GPT tensor rule would need its own state, restriction and entropy prescription.

For $g=\mathrm{diag}(1/c_x,1,1)$ the two faces have total proper areas $A_x=2N^2$ and $A_y=2N^2/\sqrt{c_x}$. Even a conductance-dependent common coefficient would require $\eta_x/\eta_y=S_x/(S_y\sqrt{c_x})=1$. At $\mu^2=0.25$, width $\lfloor N/2\rfloor$, [the independent calculation](verify_slab_modes.py) gives

| N | Ratio at 0.5 | At 1 | At 2 |
|---:|---:|---:|---:|
| 7 | 0.515345 | 1 | 1.830466 |
| 16 | 0.509586 | 1 | 1.864924 |
| 64 | 0.509578 | 1 | 1.865077 |

The directional trends persist at all six sizes tested. At 64 the successive transverse entropy ratios are 1.306013 and 1.377206. The finite data do not establish a limit of $\sqrt2$. A stronger control fixes $g=I$ and adds $\alpha h(q_x)^2$ to the squared frequency. This is a positive higher-derivative stiffness outside the original nearest-neighbour family. It preserves the quadratic symbol. At $N=24$, $\alpha=0,1/4,1$ give ratios 1, 2.327344, 6.212042. The short-distance operator matters even with the same metric. No dynamical feedback was implemented.

The 2D slope spread of 0.0468% is small but nonzero. The intercept uses the final two points, so there is no isolated corner coefficient. Three 3D sizes cannot test a three-parameter surface, edge and constant fit. These are floating-point observations on finite massive tori. A continuum prescription, cutoff matching and a separate response law would be needed for a gravity inference.

## 5. Next discriminant

For B7 test equality of fresh strings, with [partner billing](partner_budget.md) explicit. Separate the number of transmitted bits, bit hops, box supply, and local evaluations. A free PR resource can invalidate the deterministic transcript rectangle argument. Even one necessary signalling bit still has a route. A useful control family mixes PR with uniform noise. Report the interval that the proposed task excludes and whether any superquantum correlations survive. A perfect GHZ test excludes local deterministic tables under independent settings and no communication, but needs a physical reason why the task must be won.

Replay from the repository root with Agda 2.8.0, Python 3.10+ and NumPy.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/OperationalSigns.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_operational_bits.py
python -B -X utf8 verification/paper2_geometry_origin/verify_slab_modes.py
~~~
