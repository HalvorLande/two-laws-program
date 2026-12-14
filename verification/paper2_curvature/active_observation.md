# Can paying for repeated local measurements keep a region out of equilibrium?

**Yes, if the apparatus can act on what it reads and has somewhere to send entropy.** In the exchange model below, every positive rate of local feedback can maintain some physical departure from the Gibbs law. A specified departure costs a positive rate. A finite reversible controller with no entropy outlet eventually exhausts its capacity, even if it can measure at every tick. The distinction survives passage from a pair to a growing store at positive temperature.

Three different promises lead to different answers.

| What must remain possible? | Result |
|---|---|
| Predict the level class at one site **after** an unseen exchange | A one-bit observer can beat chance at any positive refresh rate. There is a measurable entropy response conditional on the record. The physical population can stay thermal throughout. |
| Sustain a physical departure detectable **without** reading the observer | A noisy sensor with an authorized energy transfer suffices. On a four-state shell the specified target costs one trigger per two ticks on average with independent triggers. Paying for a disturbance flag reduces this to one per three. |
| Recover the **original** committed bit from memory and the present word | A perfect sensor can maintain a distributed answer at a sharp rate of one read per four ticks, without a memory-only copy. Under a common chance of blind operation the extra guessing value of the word is summable. Whatever advantage survives indefinitely must eventually be available from memory alone. |

These are model results. The [Two Laws](../../papers/foundations_reality.tex) provide a way to ask which promise binds and which implementations compete. They do not assign the apparatus its powers, noise, entropy outlet or exchange clock.

## 1. Charge for access before asking whether a signal persists

Use the [exchange-history protocol](history_equilibrium.md) on the shell of $M$ words of total energy $E$ with levels $0,1,2,3$. Each fresh independent ticket is either idle or exchanges two consecutive splittings $(i,j)\leftrightarrow(i+1,j-1)$ on one edge. It leaves every other input unchanged. The attempted ticket and a report of its success convey different information. A read of the latter counts as a measurement.

Count every meter trigger, including failures, any state-dependent decision to remain silent, and any physical override. A charged tick may include several operations. We also report the component costs. The observer has $D$ possible persistent states including any retained logs. A free clock here only supplies a prearranged time index. A clock set by a past observation is memory. Fresh independent coins are allowed. No outside archive can answer a later query.

Write $U$ for the uniform shell law, $X_t$ for the physical word and $R_t$ for the whole retained record. We measure the average conditional deviation

$$
 A_t=\operatorname{TV}(P_{X_t,R_t},U\otimes P_{R_t}).
$$

This bounds every local test, including one chosen on the basis of the record. The public test does not feed answers back to the observer. We specify below when the controller can see a ticket. All rates are measured in attempted exchanges, with an explicit conversion to local time in §4.

### A bound for adaptive access

For fixed shell and clock, $D<M$ and the connected, full-support tickets above, there is a block of $h$ ticks and a $q_h<1$ such that **every** adaptive controller obeys

$$
 A_{t+h}\le q_h A_t+\sum_{j=t+1}^{t+h} r_j,
 \qquad
 \limsup_{N\to\infty}\frac1N\sum_{t=1}^N A_t
 \le \frac{h}{1-q_h}\limsup_{N\to\infty}\frac1N\sum_{j=1}^N r_j .
$$

Here $r_j$ is the probability of a charged tick. An uncharged tick can still process the attempted ticket. A choice to inspect must be made before the first physical signal, including timing information. Preparations and any interventions stay on the shell. The bound allows arbitrary changes on a charged tick.

**Proof.** Use half the $\ell^1$ norm for signed arrays. A blind block contracts every signed array with zero total in each incoming memory slice by $q_h$. To see this, decompose it into positive multiples of differences of two point masses with the same memory. The coefficients add to its norm. From each point the [blind mixing bound in §3](history_equilibrium.md) gives distance at most $\tfrac12\sqrt{(M-1)\rho_L^{\lfloor h/L\rfloor}}$ from the product law. The two outgoing memory marginals are identical since neither trajectory consults the physical levels. Their distance is thus at most twice this expression. Take $h$ large enough. This is a restricted form of [total variation contraction](https://arxiv.org/abs/1405.3629).

For each tick construct a comparison kernel that uses the actual blind rule until a trigger. At a trigger it executes only the usual ticket on the word, then draws the outgoing memory from the actual conditional distribution given the incoming memory, ticket and trigger. This is a proof device computed from the ensemble. It requires no real observer to know that distribution. On the actual input law the comparison has the correct outgoing memory marginal, and changes the joint law by at most $r_j$. It maps uniform independent words to uniform independent words. The difference from the actual update has zero mass per outgoing memory slice. Iterate the linear recursion on the centered law $P_{X,R}-U\otimes P_R$, contract the initial term and use nonexpansion on the remaining errors. Summing over all starting ticks proves the average bound. For a passive read the discrepancy on a trigger can even be bounded by $1-1/D$ by independently redrawing the actual output bit or symbol and using its collision probability.

A finite number of carefully timed reads can serve a finite number of deadlines. The bound concerns ordinary observation times. Its constants depend on the system and clock.

### A finite certificate on the common two-cell fixture

Use $(i,3-i)$, $0\le i\le3$, and the four equally likely **attempts** $I,(01),(12),(23)$ on $i$. The six other pair tickets would act as identities here. Their aggregate probability is included in the idle weight. The resulting mean retention of the outer sign $z=(+1,-1,-1,+1)$ is $\lambda=1/2$ per exchange.

For $D=2$, grant a blind observer the entire block for choosing its one output bit. For each pair of starting points follow the **same** ticket sequence to $(x,y)$. A binary test on the output consists of two subsets $S_0,S_1$ of the four levels. The greatest signed difference it can obtain from this transcript is

$$
 \max_{k=0,1}\big(\mathbf1_{S_k}(x)-\mathbf1_{S_k}(y)\big).
$$

Maximizing the expectation over the 256 tests and 12 starting pairs gives $q_3=31/32$ and $q_9=11539/16384$ for this more powerful block observer. Thus the average deviation is at most $31$ times the average charged rate. [The exact enumeration](refresh_tracking.py) uses the joint two-word walk. The factor 31 is an upper bound, with no claim of optimality.

## 2. One bit can predict a thermal site after the meter is switched off

The meter reports $z(i)$ with independent error $e=1/8$. After sensing, a disturbance applies $F=(01)(23)$ with probability $d=1/8$. This operation changes the sign and moves one energy unit between neighbors. An optional extra latch reports the disturbance and permits its exact reversal. It never reports the sensor error. Write

$$
 c=(1-2e)(1-2d)=9/16,\qquad c_{\rm restored}=1-2e=3/4 .
$$

Start with the uniform population. A one-bit pointer $R=\pm1$ remembers the last report. Score its prediction **after** the next compulsory exchange, before revealing that ticket or starting another read. Independent triggers have probability $r$. The joint family
$P(i,R=y)=(1+y a z_i)/8$ is closed under the protocol. Immediately after the sensing opportunity its correlation evolves as
$a'=(1-r)\lambda a+rc$. The stationary delayed correlation is therefore

$$
 C=\lambda a_*=\frac{cr}{1+r}.
$$

Prediction succeeds with probability $(1+C)/2$. No unconditional population bias appears. With the pointer fixed at $+1$ the local probabilities are

$$
 p_i(C)=\frac{1+Cz_i}{4},\quad
 \langle i\rangle=\frac32,\quad
 \frac{dH}{dC}=-\operatorname{atanh} C .
$$

The other pointer value reverses the contrast. Here $H$ is Shannon entropy in nats. An additional $k$ unseen ticks without refresh multiply $C$ by $2^{-k}$. The entropy test varies probabilities at fixed mean energy.

**Ticket access changes the cost.** Reveal the attempted ticket after scoring. Read with probability $2r$ only on the two end transpositions, for $0\le r\le1/2$. They take the old sign into opposite partitions, each orthogonal to the new sign. The other tickets preserve the sign. Then $a'=a/2+rc$ and $C=cr$. The same delayed target $C=3/16$ costs $1/3$ instead of $1/2$ with the ordinary noisy meter. This is an achieved improvement. Intermediate optimality over all possible codes is open.

For an ideal sensor, **perfect current tracking** after each update requires rate $1/2$ with one bit. A perfectly accurate previous bit encodes exactly the previous sign up to relabeling. On an end ticket each old sign leaves two equally likely opposite new signs, so either old bit requires a read. Reading on exactly those tickets suffices. The current score includes this read, unlike the delayed score. [Tracking checks and blackout](refresh_tracking.py) use exact rational probabilities.

The pointer requires one persistent bit, one report per refresh, and disposal or reversible handling of the previous bit at each overwrite. The ordinary sensor causes $rd$ expected transfers per tick even with no feedback. Its disturbance is a random permutation, so the uniform population survives. This bookkeeping differs from a communication model where a sensor already knows the state and pays only to transmit it, as in [Chakravorty and Mahajan](https://arxiv.org/abs/1505.04829).

## 3. A corrective action changes the population seen by a second laboratory

Remove access to environmental tickets. Allow one command at each trigger, identity or $F$. If the report says inner, apply $F$. If a disturbance flag is purchased, restore the original pair first. Clear the latches. A fresh **unseen** environmental exchange then occurs before sampling. The next laboratory reads only the population. Both meter variants can use two physical binary lanes $(b,1-b)$ of unit energy each. The ordinary controller leaves one lane idle. Including both lanes the common energy is five. Count occupied capacity separately.

Write $b_t=\mathbb E z(X_t)$ at the pre-read sampling boundary. The rule replaces the mean sign by $c$ on a trigger regardless of the input population. An erroneous report reverses the intended sign. An uncorrected disturbance reverses it again. With independent triggers,

$$
 b_{t+1}=\tfrac12[(1-r)b_t+rc],\qquad
 b_*=\frac{cr}{1+r}.
$$

The same number appeared as a **correlation** in §2. Here the physical distribution itself is $p_i(b_*)$ in stationarity. At $b_*=3/16$ it is $(19,13,13,19)/64$. The mean energy of each cell is unchanged. A sensor with no feedback leaves the uniform population invariant.

**Optimality within this actuator class.** Conditional on the controller's older information, the last unseen exchange bounds the prior sign mean in magnitude by $1/2$. A deterministic sign multiplier based on one report is constant, the report itself, or its negative. The report gives mean $1-2e=3/4$ before uncorrected disturbance, beating every constant choice. Randomization cannot improve this. An unobserved disturbance multiplies the optimum by $1-2d$. A known disturbance can be inverted. Thus the displayed recursion is also an upper bound for any policy with this clock, one report, and these allowed commands. A controller that observes the environmental ticket or can choose additional commands has a different problem.

| Price of physical target $3/16$ | Ordinary meter | Flag and recovery |
|---|---:|---:|
| Minimum independent trigger probability | $1/2$ | $1/3$ |
| Minimum periodic rate, averaged over phases | $5/12$ | $3/11$ |
| Minimum periodic rate, target at every phase | $1$ | $1/2$ |
| Occupied binary latches during a trigger | 1 | 2 |
| Writes and clears per tick, counted separately, independent triggers | $1/2$ each | $2/3$ each |
| Disturbances per tick | $1/16$ | $1/24$ |
| Recovery transfers per tick | $0$ | $1/24$ |
| Feedback transfers per tick | $55/256$ | $55/384$ |

For a fixed schedule the best sign means after a trigger are $c/2,c/4,\ldots$. A gap of $g$ ticks contributes $c(1-2^{-g})$ to the sum. Decreasing increments make equalizing gap lengths optimal. The indicated mean targets use repeating gaps $(2,2,2,3,3)$ or $(3,4,4)$. Any smaller rate gives a strictly smaller optimized mean by linear interpolation between adjacent reciprocal gap lengths. A self-contained phase counter in these implementations uses 12 or 11 states. For the stronger phase requirement bound the longest gap by $c\,2^{-g}\ge3/16$. Independent triggers give a stationary ensemble mean and admit arbitrarily long gaps when $r<1$.

**Which option is cheaper?** For the independent triggers price a trigger at $k$, each write or clear at $w$, each reserved latch per tick at $\ell$ and each actual apparatus transfer at $u$. The difference in cost, flagged minus ordinary, is

$$
 -k/6+w/3+\ell-13u/256 .
$$

Both incur $21/64$ environmental transfers per tick. This comparison requires restoration before an independent feedback checkpoint. Without that checkpoint, combining the two commands reduces the flagged recovery-plus-feedback transfers to $229/1536$. These units are service charges. A physical conversion to heat needs further assumptions about the device and memory cycle, as in [Sagawa and Ueda](https://arxiv.org/abs/0809.4098).

There is also a bound independent of the optimization. Just before the unseen exchange the physical contrast must be $2b_*$ in stationarity. Each transfer changes the sign by at most two. At least $|b_*|/2$ sign-changing transfers per tick are needed on average, even allowing targeted timing. [The feedback audit](refresh_feedback.py) checks 260 stationary kernels, the actuator bound, alternative schedules and withdrawal of the controller.

## 4. The physical effect survives in a growing store at positive temperature

Take a path of $n\ge3$ cells at total energy $n$, the same shell used in [the local Gibbs limit](history_equilibrium.md). Draw uniformly from the idle ticket and all nine tickets on every edge. Write

$$
 w_n=\frac{1}{1+9(n-1)},\qquad q_n=9w_n,\qquad r_n=s q_n,\qquad 0<s\le1.
$$

Here $q_n$ is the probability that a ticket addresses the first edge. One unit of local time is $1/q_n$ global ticks in expectation. The meter has $s$ expected triggers per such unit, scheduled independently of the ticket. An idle meter still occupies its reserved capacity. The rate per global tick tends to zero as the path grows. This explains why the fixed-system bound in §1 is not uniform in system size.

### Local feedback produces an exact stationary law

Use the same sign at cell one. On the first pair $(i,j)$ set $k=i\mathbin{\mathrm{xor}}1$ and send it to $(k,i+j-k)$ when allowed, leaving it alone otherwise. This is a single involution $F$ made from disjoint allowed exchanges. It pairs each movable outer state with an inner state. A blocked attempt supplies no extra signal. Use $F$ for disturbance and feedback exactly as in §3. No command touches any other pair.

Let $T$ denote the unobserved ticket kernel, $\mu_n=\mathbb E_U z(X_1)$ where the subscript 1 here denotes the **site**, and define

$$
 P_a(x)=U(x)\frac{1+a z(x_1)}{1+a\mu_n},\qquad
 a_n=\frac{c r_n}{2w_n+r_n(1-2w_n)}.
$$

**Stationarity theorem.** Immediately after the sensing opportunity the law is $P_{a_n}$. The sampled pre-read law is $P_{a_n}T$. These are the unique stationary laws at their respective phases.

**Proof.** For a given movable word exactly one environmental ticket changes the endpoint sign, namely the one exchanging it with $Fx$. For a blocked word none does. By symmetry of $T$, the weight of a movable word after the tick is proportional to $1+(1-2w_n)a z(x_1)$, while a blocked word retains its weight. Within each movable pair the total mass is unchanged and a trigger resets the contrast to $c$. The restored tilt is therefore $(1-r_n)(1-2w_n)a+r_n c$. Its fixed point is $a_n$. Blocked words remain correct. The nonzero probability of omitting the trigger retains the connected, aperiodic ticket walk, proving convergence at each finite $n$.

Let $\pi_i\propto\exp(-\beta i)$ have mean one, with $\beta\simeq0.419618$. First take stationarity, then let $n$ grow. The tick changes the tilt by at most $2w_n a_n$ in the numerator, so the sampled endpoint probabilities tend to

$$
 p_i=\frac{\pi_i(1+a z_i)}{1+a\sum_j\pi_j z_j},
 \qquad a=\frac{cs}{2/9+s}.
$$

In particular the entropy derivative along $v=z/4$ is

$$
 \left.\frac{d}{d\theta}H(p+\theta v)\right|_0
 =-\tfrac14\ln\frac{p_0p_3}{p_1p_2}
 =-\operatorname{atanh}a .
$$

Both mass and mean energy are fixed **along this test**. The controller conserves total energy on every run. In the growing store it may shift the endpoint mean by exchanging energy with the neighbor. The test detects a departure even after allowing for that shift. A target tilt $0<a_0<c$ in this family needs $s\ge(2/9)a_0/(c-a_0)$ when feasible. Optimality across all boundary controllers remains open.

**Turn the meter off.** After the mandatory exchange wait a further $h_n=\lfloor 1/q_n\rfloor=n-1$ blind ticks. At each step $\|Tz-z\|_\infty\le2w_n$. Telescoping gives $\|T^{1+h_n}z-z\|_\infty\le 2n w_n\to 2/9$. By symmetry the same bound applies to the density tilt. Both outer factors are asymptotically at least $1+7a/9$ and both inner factors at most $1-7a/9$. Thus the limiting inferior of the slope magnitude is at least $\operatorname{atanh}(7a/9)$. This wait is about one additional *expected* incident attempt. There is no conditioning on how many occurred.

| At $s=1/4$ | Ordinary | Paid restoration |
|---|---:|---:|
| Limiting tilt | $81/272$ | $27/68$ |
| Magnitude of pre-read entropy derivative | $0.30710$ | $0.42015$ |
| Lower bound after the extra wait | $0.23590$ | $0.31924$ |

With the apparatus removed indefinitely each fixed finite store returns to uniformity. The [large-store checks](refresh_local.py) apply the full ticket and instrument kernels for $n=3,4,5$ and verify the formula at three rates in both modes. The extension to all sizes is the pairwise argument above.

## 5. A closed finite controller eventually runs out of room

The preceding feedback experiments supply fresh sensor states and permit clearing the latches indefinitely. Is charging only for the width of the controller enough?

Take a controller with $D$ states, including all reusable ancillas. At each compulsory step an independent environmental ticket acts on the physical word. Its identity and all copies of it are inaccessible. Between steps allow **any** reversible joint operation on word and controller, or an independent mixture of permutations. There is no other output, fresh blank register or external reset. The controller may carry correlations across steps.

Let $p_t$ be the physical law just before the compulsory exchange and write $J_t$ for the joint entropy there. Then

$$
 J_{t+1}-J_t\ \ge\ H(p_tT)-H(p_t)\ \ge\ 0.
$$

The first step follows since the memory marginal is unchanged by the exchange and applying $T$ to the word cannot increase mutual information with memory. Reversible processing preserves entropy, and mixing permutations can only increase it. The second inequality follows from concavity. Equality in the physical term requires all ticket permutations of $p_t$ to agree. Idle and connectedness force $p_t=U$.

Two consequences follow immediately.

* Since $J_t\le\ln(MD)$ and the entropy increment is continuous and strictly positive away from $U$, the physical law converges to $U$ at the sampled phase at fixed size. In fact the joint deviation $A_t$ also tends to zero. Apply the same increment argument separately to each conditional word law given memory, weighted by the memory probabilities. The joint entropy gain during the exchange vanishes only on $U\otimes P_R$.
* If $p_t=p$ at every cycle boundary for $N$ full cycles, then
  $N[H(pT)-H(p)]\le\ln D-H(R_0\mid X_0)$.
  In a reversible implementation using independent fresh inputs and discarded outputs, their cumulative output entropy less the supplied input entropy must cover any excess over this allowance. This follows by preserving the joint entropy before discarding and using subadditivity after the operation. This is a lower bound on required entropy disposal, without a bath temperature or a joule conversion.

Write $h_\pm(a)$ for the entropy of a binary variable of mean sign $a$. At the pair target the pre-exchange contrast is $3/8$ and the post-exchange contrast is $3/16$. The increase is $h_\pm(3/16)-h_\pm(3/8)=0.0543782$ nats. **One clean bit allows at most 12 complete cycles** under these restrictions. There is no claim that 12 is attainable.

For the growing store let $m_n=P_{a_n}(Fx\ne x)$. Only the two weights within each movable pair change. The increase per tick is exactly

$$
 m_n\left[h_\pm((1-2w_n)a_n)-h_\pm(a_n)\right].
$$

Divide by $q_n$ and take the limit. The required entropy disposal per local time unit approaches

$$
 \frac29\,m a\operatorname{atanh}a,\qquad
 m=\frac{(\pi_0+\pi_2)(1-\pi_0)+(\pi_1+\pi_3)(1-\pi_3)}
 {1+a\sum_j\pi_j z_j}.
$$

The numerator counts movable pairs in the two-site Gibbs limit. Tilt contributions cancel between paired words. At $s=1/4$ the increase is $0.0138530$ nats per local unit for ordinary feedback and $0.0250713$ with paid restoration. Those runs achieve **different** tilts. At equal tilt the entropy bound is identical. [Numerical entropy checks](refresh_local.py) follow the exact stationary distribution tests.

The hidden ticket matters. If it is disclosed, a controller allowed to apply the inverse can reverse that exchange. The entropy argument for $T$ acting independently on the word with no correlated side information then fails. A source of fresh low-entropy memory, a correlated ticket log and a finite collection of reusable blank latches are physically different resources.

### A lower bound that does not assume the controller design

Let $P$ be *any* physical law just before a hidden environmental step on the path. Define $\Phi_n=[H(PT)-H(P)]/q_n$ in nats per local time. For any edge take the probabilities $A,B$ of two consecutive splittings of the same energy. If $A+B>0$, then

$$
 \boxed{\displaystyle \Phi_n\ge\frac{(A-B)^2}{9(A+B)}.}
$$

**Proof.** Pair the idle ticket with this exchange $g$, each of weight $w_n$. Concavity bounds the entropy increase below by $2w_n[H((P+gP)/2)-H(P)]$. The bracket is the mutual information between the fair choice of ticket and the resulting word in this two-ticket experiment. Reading only that edge can decrease the information. The edge contribution is $(A+B)[\ln2-h_\pm((A-B)/(A+B))]$. Since $\ln2-h_\pm(x)\ge x^2/2$ by differentiation, division by $q_n=9w_n$ proves the bound. The same proof works for any fixed block containing the edge and any two block configurations exchanged by the ticket, by retaining that block and grouping all other outcomes.

Thus a laboratory can certify an entropy cost from two neighboring cells without resolving all the hidden histories. For the driven law of §4 the first pair tends to $p\otimes\pi$. In particular $p_0\pi_1\ne p_1\pi_0$. More generally, for any positive product population on that pair, equality of all nine pairs of splitting probabilities forces the same consecutive probability ratio at both sites, by division. This recovers the [product criterion](../../proofs/agda/RecordGeometry/LocalEquilibrium.agda) with a cost for a witnessed violation.

### When the local energy density concentrates, the one-site conclusion is universal

Suppose that for every $\epsilon>0$ the endpoint blocks satisfy

$$
 \lim_{k\to\infty}\limsup_{n\to\infty}
 P_n\!\left(\left|k^{-1}\sum_{i=1}^k X_i-1\right|>\epsilon\right)=0 .
$$

If $\Phi_n\to0$, every fixed endpoint block converges to the product Gibbs law of mean one. Consequently a sustained fixed separation of the endpoint from that law under this concentration condition costs a strictly positive limiting inferior entropy increase per local time, **independently of the control protocol**.

To prove it, extract a subsequence along which each fixed block law converges, using finite alphabets and a diagonal selection. The block bound forces equal weights under each internal exchange. Connectivity makes the limiting $k$-block uniform conditional on its total. The concentration hypothesis puts those totals at $k+o(k)$ in probability. For clarity, among four-level histograms of a prescribed total, their uniform-shell weights are proportional to multinomial counts. There are at most $(k+1)^4$ histograms and each log count is $kH+O(\log k)$. The unique entropy maximum at mean one is $\pi$. Along any totals with mean tending to one, feasible histograms approaching $\pi$ exist by rounding the counts of levels 2 and 3 and solving for 0 and 1. Compactness and strict concavity suppress histograms a fixed distance away exponentially. A fixed subblock samples this histogram without replacement and therefore tends to the Gibbs product. The limiting block laws are consistent, so the conclusion holds on every subsequence. Applying the argument to a putative subsequence with vanishing cost gives the stated positive lower limit.

**Why the extra condition matters.** A fixed global total is weaker than concentration near one endpoint. In fact the single-site law $p$ of §4 is *exactly* a mixture of two Gibbs laws. Choose $\cosh\xi=1/(1-a)$. Add the two unnormalized weights
$\exp[-\beta i\pm\xi(i-3/2)]$ and normalize their sum. The ratio of the outer and inner multipliers is $\cosh(3\xi/2)/\cosh(\xi/2)=(1+a)/(1-a)$. Each normalized component has inverse temperature $\beta\mp\xi$ (one may be negative on these bounded levels). Their mixture weights are proportional to their respective normalization constants. If both neighbors share the same randomly drawn temperature and are conditionally independent, all nine exchanges are balanced. The [numerical control](refresh_local.py) checks this against the driven pair. This is an ambiguity in local observations. It does not construct a stationary controller for the finite fixed-energy path.

## 6. A passive pointer can still predict a growing thermal store

For comparison take the same path and local rates. Begin in $U$ and observe the first site with error $e$ using a nondisturbing meter or exact paid restoration. No feedback acts on the word. Ignore tickets. At each trigger overwrite the one-bit pointer and otherwise retain it. Its pre-read stationary age has law $r_n(1-r_n)^{k-1}$ for $k\ge1$. Impose the same additional $h_n$ ticks without access as in §4.

Let $f=z-\mu_n$, $V_n=\mathbb E_U f^2$, and $B_n=\operatorname{Cov}(R,z)/V_n$ at the delayed test. The exact expression is

$$
 B_n=\frac{1-2e}{V_n}\sum_{k\ge1}r_n(1-r_n)^{k-1}
                 \langle f,T^{k+h_n}f\rangle_U .
$$

At most two tickets on each edge can move a given word. Thus the holding probability exceeds $1/2$ and $T$ has spectrum in $[0,1]$. At most one incident ticket changes the endpoint sign. Hence
$\langle f,Tf\rangle_U/V_n\ge\theta_n=1-2w_n/V_n$.
Apply Jensen's inequality to each power of the eigenvalue with weights given by the squared components of $f$. For large $n$,

$$
 B_n\ge(1-2e)\theta_n^{h_n}
          \frac{r_n\theta_n}{1-(1-r_n)\theta_n},
 \qquad \liminf B_n\ge (1-2e)e^{-K}\frac{s}{s+K},
 \quad K=\frac{2}{9\operatorname{Var}_\pi z}.
$$

This is positive for every fixed $s>0$. It measures information that can remain in a pointer even with an exactly uniform physical shell.

### Why this predicts a fixed-energy entropy response

Let $p_i$ denote the physical site probabilities and $f_i=P(R=+1\mid i)$. Define $L$ as the largest absolute log ratio
$|\ln(u_j u_{j+2}/u_{j+1}^2)|$ for $j=0,1$ and either conditional population $u=P(i\mid R)$. Each ratio gives an entropy derivative in a direction with consecutive entries $(1,-2,1)$, conserving mass and mean energy. Define $L_0$ similarly for the unconditional population.

For either $v=f$ or $v=1-f$, $v_jv_{j+2}\ge e^{-(L+L_0)}v_{j+1}^2$. Weight the two deficits $v_{j+1}^2-v_jv_{j+2}$ by $1-f_j$ and $f_j$. Their sum is $(f_{j+1}-f_j)^2$. Reversal handles the other adjacent pair. Hence adjacent differences are at most $\sqrt{1-e^{-(L+L_0)}}$. Since $B_n$ is the difference between the outer and inner averages of $f_i$, whose indices are at most two steps apart,

$$
 L\ge-\ln(1-B_n^2/4)-L_0 .
$$

The unconditional Gibbs limit makes $L_0\to0$. At $s=1/4$, $e=1/8$ the limiting inferior bounds are $0.31645$ for $B_n$ and $0.02535$ for $L$. These slopes use a differently normalized direction from §4. [The checks](refresh_local.py) solve for the stationary pointer by exact elimination for three and four cells and test finite bounds through 512 cells. The conclusion concerns an observer-conditioned entropy. It provides no physical source of curvature.

## 7. A record of the past has its own threshold

Restore the observer's access to **attempted** tickets. Let $B$ be a fair bit encoded at commitment. The complete current word and memory are available at the final decoding deadline. Between deadlines there is no source of $B$ except that pair. Fresh independent tickets and coins are available. For the exact rate calculation the observer only senses, leaving the physical exchange unaltered.

A single initial read and permanent copy can answer $B$ at zero long-run refresh rate. This uses a protected bit. A different contract requires that the answer remain distributed, with no memory-only decoder at any cut.

### An exact distributed record requires just the change of its mask

[Refresh.agda](../../proofs/agda/RecordGeometry/Refresh.agda) proves that once two answers reach the same word and complete memory, no later common continuation can repair the collision. If both answers are possible at each word and the memory has exactly two states, exact recovery forces, in sign notation,

$$
 R=B\,m(X),\qquad m:X\to\{-1,+1\}.
$$

Indeed at each word the decoder must be a bijection of the two bits. All word-memory pairs are live. For a public ticket $g$ and next mask $n$ the required correction is exactly $m(x)n(gx)$. Any sufficient measurement transcript must determine that bit given the ticket and memory. Conversely multiplication by it suffices. These are the checked results `Full.Now.masked`, `live` and `Signal.necessary` / `sufficient`. A common future decoder can be pulled back to each cut.

Identify masks differing by an overall sign and exclude constant masks. For a full-coverage cut put

$$
 K_{mn}=\Pr_g\{[n\circ g]=[m]\}.
$$

**Minimum exact read rate.** With arbitrary ticket-dependent binary sensing and involutive tickets it is $1-\max_{m,n} K_{mn}$ after setup. If the correction varies with the word then both values are possible for either incoming memory state. A decision based on memory and ticket alone must read in each such case. Constant corrections are free. The matrix is symmetric since each ticket is an involution, so alternating a maximizing pair of masks attains this bound with a prearranged schedule. A restricted sensor must be able to compute the required correction. This charges one binary answer per trigger and does not equate every such sensor's construction cost.

On the four-state clock there are seven nonconstant partitions up to complement. [All 49 transitions](refresh_recovery.py) give $\max K=3/4$. The optimum is attained with a **single fixed sensor** after installation.

1. Begin with uniform $X_0$ and $B=z(X_0)$. After the first ticket, install $R_1=z(g^{-1}X_1)m(X_1)$ using a paid ticket-dependent binary read, with $m=(+,+,-,-)$. Both old answers can now reach every level.
2. Only the middle ticket $(12)$ changes this partition. Its correction is precisely $z(X_t)$ at the new level. Multiply the stored sign by that one measured sign. The rate is $1/4$ and the memory update is reversible given the signal.
3. Decode with $R_tm(X_t)$. Recovery is exact. Memory alone remains independent of $B$, since $P(X_t=i\mid B)=(1+B\,2^{-t}z_i)/4$ and $m$ is balanced and orthogonal to $z$. Meanwhile the joint deviation $A_t$ is only $2^{-t}/2$.

Thus a present system can be arbitrarily close to uniform even given the pointer, yet together they still answer the original question exactly. Fixing the mask at $z$ would instead require corrections on both end tickets and a suitable sensor. The cost of observing a feature can differ from the cost of preserving a right to its past value.

### Imperfect access can erase the extra value of the physical word

For general finite $D<M$, let

$$
 G_t=P_{\rm guess}(B\mid X_t,R_t)-1/2,\qquad
 H_t=P_{\rm guess}(B\mid R_t)-1/2 .
$$

Assume that **every** effective update kernel has a common blind component of weight $\delta>0$. That is, it can be decomposed as $\delta T_t+(1-\delta)K_t$, where $T_t$ is a blind ticket update as in §1 and $K_t$ is any other channel on word and memory independent of the old label given the input. This holds for at most one passive binary read with symmetric error $e>0$ up to $1/2$ per tick, with $\delta=2e$. Its answer can be generated by returning a fair coin with probability $2e$ and the correct answer otherwise. At most $k$ such independent reads per tick allow $\delta=(2e)^k$. Unrestricted feedback, an error-free side channel or arbitrarily many retries need separate analysis.

**Summable advantage theorem.** For a blind block with $q_h<1$,

$$
 G_t-G_{t+h}\ \ge\ \delta^h(1-q_h)(G_t-H_t),
 \qquad
 \sum_{t\ge0}(G_t-H_t)\le\frac{hG_0}{\delta^h(1-q_h)}.
$$

**Proof.** Take the signed array $P(B=+,x,r)-P(B=-,x,r)$. Its half $\ell^1$ norm is $G_t$. Summing over $x$ before taking the norm gives $H_t$. In each memory slice pair as much positive mass as possible with negative mass. The matched part has zero slice sums and total norm $G_t-H_t$. The leftover has norm $H_t$. A blind block contracts the first part by $q_h$ and cannot increase the second. In the product expansion of the $h$ kernels the wholly blind term has weight $\delta^h$. Every other term is still a stochastic map and is nonexpansive. Apply convexity and then telescope over the $h$ starting residues, using monotonicity of $G_t$.

Consequently $G_t-H_t\to0$. If the memory alone gives no advantage, even access to the full physical word eventually gives only chance. With $e=1/8$ the three-tick certificate gives a conservative bound of 3072 on the cumulative extra guessing advantage after installation. For the specific half-mask protocol and perfect setup, a wrong update has probability $e/4$ per tick. After $j$ maintenance ticks the actual optimal success is

$$
 P_{\rm guess}=\tfrac12[1+(1-e/2)^j].
$$

To verify optimality, set $Y=R_tm(X_t)$ and $t=j+1$. The uniform input makes $X_t$ independent of the ticket sequence. The decoder parity $BY$ depends only on tickets and errors, with mean $d=(1-e/2)^j$ since only the middle ticket requires correction. Also $\mathbb E[B\mid X_t=i]=2^{-t}z_i$. Therefore

$$
 \mathbb E[B\,\mathbf1_{\{Y=y\}}\mid X_t=i]
   =\tfrac12\left(2^{-t}z_i+y d\right).
$$

Its sign is $y$ since $d>2^{-t}$. Memory alone has no advantage because $\mathbb E[BR_t]=\mathbb E[BYm(X_t)]=0$. The exact sum of the extra advantage is $1/e=8$. After 64 ticks success is about $0.50804$. [The recovery audit](refresh_recovery.py) computes the Bayes optimum directly from the joint law.

## 8. What remains for the Two Laws and gravity?

Law 1 can require an answer to remain executable. The cheapest lawful implementation depends on whether a protected copy is acceptable, a current prediction is required, or the physical population itself must keep a bias. Law 2 has different costs to compare in each case. A fixed number of latches and an unlimited supply of resets give very different predictions from reversible reuse of a closed finite controller.

The results yield a conditional route to local equilibrium with a finite reversible observer and hidden exchange tickets. They also give explicit exceptions when continued entropy disposal and feedback are available. They do not imply that the entropy of a laboratory record is the matter entropy entering [the conditional gravitational balance](einstein.md), or supply a vacuum modular Hamiltonian or a fixed-volume area identity.

**Follow-up.** [Boundary control and local equilibrium](boundary_equilibrium.md) establishes the concentration condition for a fixed controller on the path. The proof also gives Gibbs statistics arbitrarily far from continued boundary feedback. When reach grows, an explicit stationary mixture maintains a fixed nonthermal endpoint at an entropy increase of order one over the reach.

[Reproduction commands](README.md) · [Earlier blind theorem](history_equilibrium.md) · [Formal proof index](../../proofs/agda/RecordGeometry/README.md)
