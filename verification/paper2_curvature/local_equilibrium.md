# Does keeping a local commitment make a nonthermal region more expensive?

**No general premium follows from independent exercise.** A reader can require the local register to return the very same value after a disturbance. A different reader may accept any value drawn from the same population as before. Under the same reversible, energy-conserving disturbance, these two promises can favor opposite populations.

In the first experiment below, the minimum expected number of corrective transfers for **exact values** falls from $3/8$ at equilibrium to $5/16$ in a biased population. Restoring **only the distribution** costs zero at equilibrium and $1/8$ in the biased case. Both populations have full support, the same energy in every pair and the same mean energy at each individual site. The unit of cost is a physical level transfer. No assumption about heat dissipation enters this comparison.

Three further results connect this test to the [earlier Gibbs calculation](exchange_equilibrium.md).

1. When all answers must remain possible, the best worst-case reserve depends on their support. Under fixed requirements, even minimizing the expected bill for exact restoration cannot strictly prefer an interior Gibbs distribution over all mean-preserving local perturbations.
2. Two maximal **350-bit** stores can agree on every previously issued answer, the cost of routing each new answer and the expected repair bill **for each message**, while keeping different entropy derivatives at the same local mean energy.
3. Mandatory statistically unbiased exchanges can force local Gibbs marginals in a nearly full store. A persistent deviation then needs a positive rate of interventions if contact rates stay bounded below. Whether this is an *additional* expense depends on which repairs were already promised.

The results concern finite classical registers. They distinguish the publicly recoverable record, the instantaneous physical levels, and the ensemble of permitted or realized answers. The distinction matters for [using an entropy derivative to obtain a gravitational equation](einstein.md).

## 1. An executable right specifies what must survive

Use four levels $0,1,2,3$. A region can be a pair storing $(i,3-i)$ at fixed total energy three. Each region then holds two independently writable bits. Any number of regions can coexist. An isolated holder can read its two bits, change them without touching another region, or reversibly exchange them with a local port that retains the displaced bits.

[LocalEquilibrium.agda](../../proofs/agda/RecordGeometry/LocalEquilibrium.agda) proves these operations in safe Cubical Agda. **Regions** proves exact nondestructive readout, local write and recovery, commutation between distinct regions and conservation of each pair's energy. **Reindex** verifies compatibility with changing indices. Independence of the rights means all joint answers are available. Any given history can use them with unequal frequencies.

In the same pair store consider counts of the four ordered words

$$
 (3,1,1,3),\qquad(2,2,2,2),\qquad(1,3,3,1).
$$

Each row has total eight and mean level $3/2$ on each side. All are invariant under physical exchange of the two members of a pair, repeated any number of times. Only the middle row is invariant under cycling through the four possible words. Having access to such a cycle does not require the population to be invariant under it. These distinctions are checked in **Examples**, **transitive-action** and **all-actions**.

For a positive four-level law the Gibbs condition means $p_i\propto r^i$, with $r=e^{-\beta}>0$. For independent identical draws, equal weights for all ordered pairs of the same energy imply $p_0p_2=p_1^2$ and $p_0p_3=p_1p_2$, hence a common ratio. **Products.common-ratio** formalizes the two equalities. Invariance on just the energy-three shell cannot establish this condition across shells. For example, weights $(1,2,3,6)$ give product six for every pair on that shell but have unequal successive ratios. The uniform four-word law used below is the **microcanonical** law on the pair. Its single-cell marginal also happens to be Gibbs at $\beta=0$.

### Why exact access alone has no universal thermal preference

The [standby argument](../paper2_geometry_origin/standby.md) distinguishes what could be asked from how often it is asked. Fix the feasible histories, workload, noise support, available side information, deadline and exact success condition. If every supported input must pass, any two full-support laws have the same feasible plans and worst-case budgets. **Reservation.same-budgets** proves this for arbitrary plan and cost types with this support-only requirement.

There is a stronger obstacle even if usage affects cost. Let $a$ index the possible committed inputs, which can include whole histories, and let $F$ be the common set of plans meeting the exact guarantee. A plan $f$ has fixed installation cost $s_f$ and conditional expected charge $c_f(a)$, including all repairs priced over the chosen horizon. Then

$$
 C(p)=\inf_{f\in F}\left[s_f+\sum_a p_a c_f(a)\right]
$$

is concave in the input law, because it is the infimum of affine functions. If $p$ is interior and $v$ preserves mass and mean energy, then for sufficiently small $t$,

$$
 C(p)\ \ge\ \tfrac12[C(p+tv)+C(p-tv)].
$$

At least one neighboring population costs no more. Thus a full-support Gibbs law cannot be a **strict** minimum on a nontrivial convex set of such populations. If an interior point is a global minimum, the charge must be constant on that set. Extend the segment from any other point through the minimum and apply concavity.

This argument permits the best plan to change with $p$. It requires a common feasible set and common conditional costs. It applies to varying one site's law with a fixed independent partner. It need not apply to varying every factor together through $p^{\otimes n}$, to changing a noise channel with the population, or to requiring the output **distribution itself** to equal a changing target. Nor can Law 2 freely replace a distribution already specified by a client.

## 2. An exact repair experiment reverses the preference

Select a pair, independently of its contents. A tick proposes a one-unit transfer in each direction with probability $1/4$ apiece and otherwise does nothing. A proposed transfer outside the allowed levels is blocked. Every accepted move has an equally likely reverse. No external energy enters the pair.

After the disturbance either site may be asked for its committed level while cut off from its partner. No ticket reporting the noise is available. The controller must meet the deadline before another tick and may restore by unit transfers within that pair. Charge one action for every unit transferred back. All comparisons use the same deadline. Neither waiting for a fluctuation nor changing a different pair pays the obligation.

**Reserve.** Store the original level modulo three in a protected trit. After a disturbance the possible originals lie within one of the observed level, so their residues differ. The trit suffices for the local read even before repair. An observed one can come from zero, one or two, all possible even at total energy two. Thus three protected states are necessary in this interface. With an arbitrary sequence of disjoint pairings the recovered levels specify the inverse transfer whenever necessary. The trits survive the correction. [local_repair.py](local_repair.py) checks all 12,288 concurrent four-site cases and the repeated-round invariant.

### The minimum charge counts either all crossings or their net imbalance

On a fixed pair-energy shell write the $m$ possible words in order of the first level and let $p_j$ be their probabilities. There is a line of $m-1$ possible exchanges. For an exact commitment every changed word needs one inverse transfer and that always suffices. With a distribution-only promise the controller may leave canceling flows alone. The corresponding minima are

$$
 A(p)=\frac14\sum_{j=0}^{m-2}(p_j+p_{j+1}),\qquad
 L(p)=\frac14\sum_{j=0}^{m-2}|p_j-p_{j+1}|.
$$

For the second lower bound, each cut to the left of an edge loses or gains $(p_j-p_{j+1})/4$. A corrective unit crosses only one cut. The bound is attained by reversing only the excess on each edge. At an observed word the required outgoing correction masses are no larger than the total incoming noise mass. Divide each by the probability of the observed word and leave the remainder in place. This specifies a local randomized rule. It requires knowledge of the law and randomization. Their resource costs are outside this transfer tariff.

| Population on the energy-three shell | Exact values $A$ | Distribution $L$ |
|---|---:|---:|
| $(2,2,2,2)/8$ | $3/8$ | $0$ |
| $(3,1,1,3)/8$ | $5/16$ | $1/8$ |
| $(1,3,3,1)/8$ | $7/16$ | $1/8$ |

The outer levels are disturbed less often because each has only one possible direction of motion. A distribution concentrated there saves **one sixth** of the exact repair traffic. The opposite bias costs extra. The worst-case repair remains one transfer for every full-support row. These are charges per scheduled tick, including blocked tickets. Sampling only successful transfers would make every exact repair cost one.

### The reversal survives a positive-temperature control

Use independent levels with Gibbs law $p=(32,16,8,4)/60$, so $\beta=\ln2$. Replace the law at one site by $q=(33,14,9,4)/60$. Both means are $11/15$. The partner remains Gibbs.

| Population | Exact values | Distribution |
|---|---:|---:|
| $p\otimes p$ | $49/225$ | 0 |
| $q\otimes p$ | $77/360$ | $7/360$ |
| $q\otimes q$ | $21/100$ | $11/600$ |

For $v=(1,-2,1,0)$, the derivative of $A((p+tv)\otimes p)$ is $-(1-p_3)/4<0$ for every interior $p$. Both mass and energy are unchanged. Conversely $L(p\otimes p)=0$ exactly when all adjacent equal-energy products agree, which for positive $p$ is equivalent to Gibbs.

The product comparison matches means, not the frequency of every total energy. The fixed-shell table above removes that freedom. The script also conditions the product controls on fixed energies for two, three, four and six cells and checks all individual means in each comparison.

### What Law 2 could select depends on when identity may be released

Suppose a public fraction $\lambda$ of rounds requires exact retention. Other rounds are expressly released from the identity obligation and must restore only the law. The mode is set before the disturbance, independently of the input. This is a mixture of duties. A right to read that is rarely exercised still counts as exact every round it is binding. A statistical round cannot silently discharge a permanent individual promise.

For the same gain, common reserve and scalar price $C_\lambda=\lambda A+(1-\lambda)L$, let $U$ be uniform on the shell. Summation by parts gives

$$
 4[A(U)-A(p)]
 =p_0+p_{m-1}-2/m
 =\sum_{j=0}^{m-2}\frac{m-2-2j}{m}(p_j-p_{j+1}).
$$

Consequently $A(U)-A(p)\le(m-2)L(p)/m$. The bound is sharp for equal elevated endpoints and equal lower interior probabilities. These alternatives preserve the mean. For $m\ge3$ the sharp crossover is

$$
 \lambda_*=\frac{m}{2(m-1)}.
$$

Below it uniform is the unique minimizer. At equality the outer-biased family ties it. Above it an outer-biased population strictly wins. On the four-word shell $\lambda_*=2/3$. Even among the finite positive eight-ticket laws of mean $3/2$, the two winning rows at the crossover are exactly $(2,2,2,2)$ and $(3,1,1,3)$.

**Sensitivity.** If the two outer edges have symmetric transition probability $a$ and the middle edge $b$, with $a,b>0$ and $a+b\le1$, then $A(U)-A(p)=b(p_0+p_3-1/2)$ while $L(p)\ge 2a(p_0+p_3-1/2)$. The same endpoint family realizes equality. The threshold becomes $2a/(2a+b)$, giving $1/2$, $2/3$ and $4/5$ for the three tested rate choices. Two thirds is not a universal constant.

**One-site version.** With an independent fixed Gibbs partner $p_i\propto r^i$, vary the other site at fixed mean by $h=(u,w-2u,u-2w,w)$. The exact saving relative to $p\otimes p$ is $(1-p_3)(u+rw)/4$. The distribution charge is $(1-p_3)\sum_{i=0}^2|rh_i-h_{i+1}|/4$. The first signed difference minus the last is $2(u+rw)$, hence this charge is at least twice the saving. Equality holds for small $u>0$ with $w=u(2r+1)/(r+2)$. The same $2/3$ crossover follows for the original equal-rate kernel even when only one site may change.

Law 2 would compare these prices only if the population designs are legitimate rivals satisfying the **same** binding service, and the ranking favors lower expected transfers. A fixed population specified by a user, or a ranking by reserved worst-case hardware alone, changes that conclusion.

## 3. Two maximal codes hide different local biases at the same repair price

The previous experiment varied the workload. Now **keep the logical workload fixed**, including uniform use of the answers. Change only the implementation of one new independent right. This addresses the exceptional first cell in [the previous experiment](exchange_equilibrium.md).

Use $n$ four-level cells with total energy $n$. The set of legal words is $S_n$, its size is $M$, and $K=2^{\lfloor\log_2 M\rfloor}$ is the largest number of joint binary answers it can hold. An installed code has $K/2$ answers. To add one independent question, preserve these answers on the zero branch and realize every one branch by a different fresh word. A complete extension is sufficient. A proper partial table fails to serve at least one old input. No competing service is assumed to attach value to a partial table.

All cells can be read independently, including during the one-step noise of §2 with the protected residues. A whole region can be replicated to support independently writable payloads in separate regions. Inside one fixed-energy word the levels are constrained. An independent right to set **arbitrary energies** separately at every cell would contradict exact global conservation. The independence of the binary questions is logical. Physical rerouting may touch other cells privately before publication.

### Construction with fixed local energy

Let $p_i$ be the full-shell first-cell probability and let $N_{ij}$ count the suffixes beginning after levels $i,j$, so $N_{ij}=[z^{n-i-j}]\,(1+z+z^2+z^3)^{n-2}$. For code A, round $Kp_2,Kp_3$ to the nearest integers $s_2,s_3$ and put

$$
 s_0=s_2+2s_3,\qquad s_1=K-2s_2-3s_3 .
$$

These give exactly $K$ words and mean one at the first cell. Take symmetric joint counts $a_{ij}=\lfloor K N_{ij}/M\rfloor$ for $i\ne j$, filling the diagonals to row totals $s_i$. Both marked cells now have the same probabilities $s_i/K$.

For each $i=0,2$, code B changes $b$ new answers beginning with $(1,i)$ to $(i,1)$, leaving the entire suffix of each answer intact. Reserve the lowest $b$ suffix ranks for the changes and give the existing opposite prefix its highest ranks so the new words are free. The changes to the first and second cell laws are exactly

$$
 q_1^B-q_1^A=\frac bK(1,-2,1,0),\qquad q_2^B-q_2^A=-(q_1^B-q_1^A).
$$

Both means remain exactly one. Each other cell is **identical on every message**. The two marked cells are not required to be physically interchangeable. Their identities and read ports were established before the choice.

The $2b$ changed answers belong entirely to the new half of the table. Their old partners start with $(0,0)$, so both implementations take the same minimum number $\|x-y\|_1/2\le n$ of unit transfers to reach the new word $y$ from the old word $x$. This construction preserves the complete prior table; it does not require withdrawing issued answers.

### Charging the installation, local reserve and repeated repairs

* **Routing and scratch.** Use the [enumerative decoder](exchange_capacity.py) with $(n+1)^2$ counters bounded by $4^n$, a fixed 16-entry prefix table with offsets, two working words and a common program with one choice bit. Each route greedily matches donor and recipient lists of at most $n$ entries. The two implementations use the same fixed-width budget. A final local selector can swap the first two output targets before the route is computed. This counts reserved memory and unit transfers. Circuit timing, controller power and a globally minimal implementation size have not been derived.
* **Independent access.** Reserve one protected trit per cell for the separate late-read service. A single noise round may run on disjoint pairs, after which exact inverse transfers restore the active word. The residue is redundant check information, deterministic from the level and unavailable for extra payload. Charging these trits as general writable capacity instead would change the definition of the store.
* **Maintenance.** Choose the disturbed unordered pair uniformly, then use the §2 channel. Every corresponding message in A and B has identical level counts. If $n_i$ cells have level $i$, the minimum expected number of corrective transfers for that word per selected pair is
  $$
  \frac{(n-n_0)(n-n_3)-n_1-n_2}{4\binom n2}.
  $$
  Count possible directed transfers from a nonempty donor to a nonfull receiver, excluding self-transfers. Each successful transfer must be undone. Thus the expected price agrees **message by message**, even under identical nonuniform use. Uniform random disjoint pairing gives the same conclusion by summing the single-pair expectations. A fixed asymmetric contact graph or separate caps on each port's mean traffic could distinguish the codes.

At 192 cells both codes support 350 binary questions. [local_codes.py](local_codes.py) gives the following first-cell probabilities under uniform logical use. The final column is the entropy derivative $\ln(q_1^2/(q_0q_2))$ along $(1,-2,1,0)$, where subscripts here denote levels.

| Implementation | Level 0 | Level 1 | Level 2 | Level 3 | Derivative |
|---|---:|---:|---:|---:|---:|
| A | 0.420760 | 0.277676 | 0.182368 | 0.119196 | 0.004818 |
| B | 0.436385 | 0.246426 | 0.197993 | 0.119196 | −0.352636 |

The local total variation distance between the codes is $1/32$. The comparison uses a common protected reserve and the same logical use. It proves a tie on the stated charges. It does not claim these are the only eligible codes among every possible hardware design.

**Persistence with increasing size.** In the [previous shell proof](exchange_equilibrium.md), $p_i$ tends to $\pi_i=r^i/Z$ with $2r^3+r^2=1$. The two-cell marginal tends to $\pi\otimes\pi$ by exchangeability and the fixed-block entropy bound. Also $K/M\le0.92$ for at least one of every two sufficiently large consecutive sizes. On these sizes diagonal rounding errors are bounded while all available margins grow exponentially. In particular the smaller off-diagonal block has limiting fraction $\pi_1\pi_2>0.050$ and at least $(1/0.92-1)\pi_1\pi_2>1/256$ spare relative to $K$ in the limit. One can therefore take $b/K\ge1/256$ for all sufficiently large such sizes. Code A approaches Gibbs. Code B keeps a nonzero entropy derivative at the same local mean.

The script exhausts all answers for $n=8,9,10$, checks exact block counts and selected route boundaries at $48,96,192$, and verifies that the reallocation fits at all 299 sizes passing the slack test from 48 through 384. The asymptotic claim comes from the argument above.

## 4. When maintaining a marked physical population really costs extra

A more restrictive physical model gives a positive answer for **exposed physical levels**. Let the environment exchange entire levels along the edges of a connected graph. Each undirected edge rings at a fixed symmetric rate $c_{ij}$, independently of the store. An accepted swap conserves the entire histogram. This is the [interchange process](https://arxiv.org/abs/0906.1238). No equilibrium probabilities enter its transition rule.

### How much mixing is needed to eliminate the marked cell?

Let $U$ be uniform on the shell and $Q$ uniform on any subset of fraction $\alpha=K/M\ge1/2$. For a one-cell event $A$ let $z_i=Q(X_i\in A)-\bar p(A)$, centered on the average marginal. Then

$$
 \sum_i z_i^2\le C=\frac{n}{4(n-1)}\left(\frac1\alpha-1\right).
$$

To prove this, let $I_i=1_{\{X_i\in A\}}$, $f=Q/U$. Since $\sum_i z_i=0$ and $U$ is exchangeable,

$$
 \|z\|^2=\mathbb E_U[(f-1)\sum_i z_i I_i],\qquad
 \operatorname{Var}_U(\sum_i z_i I_i)
 =(\operatorname{Var}_U I_1-\operatorname{Cov}_U(I_1,I_2))\,\|z\|^2.
$$

The covariance is at least $-\operatorname{Var}_U I_1/(n-1)$ by nonnegativity of the variance of the sum. Cauchy–Schwarz gives the result. It also holds for an arbitrary law with $1/\alpha-1$ replaced by $\chi^2(Q\Vert U)=\mathbb E_U(f-1)^2$.

For any random permutation protocol independent of $X$, let $P_{ij}$ be the probability that the final value at $i$ started at $j$. This is doubly stochastic. Its output marginal is $\sum_j P_{ij}Q_j$, even when initial cells are correlated. Define

$$
 R_i=\sum_j(P_{ij}-1/n)^2=\sum_j P_{ij}^2-1/n.
$$

Another Cauchy–Schwarz inequality bounds the distance of the visible output from the mean marginal by $\sqrt{C R_i}$. The [earlier entropy bound](exchange_equilibrium.md) gives $\operatorname{TV}(\bar p,\pi)=O(\sqrt{\log n/n})$ uniformly for these stores. Thus the worst-site error vanishes if $(1-\alpha)\max_i R_i\to0$. The physical meaning is that the code fills virtually the whole shell, or each site can receive its value from increasingly many original locations, or a combination of the two.

**Converse for arbitrary routed codebooks.** This condition is also necessary for convergence at every site uniformly over all $K$-word codes. The following construction even preserves the limiting local mean.

Choose a worst row $w=P_{i\cdot}$, put $v=(1,-2,1,0)$ and $L(a)=v_a/\pi_a$. Set $F(x)=\sum_j w_jL(x_j)$, $\theta=\min(\alpha,1-\alpha)/(2\|L\|_\infty)$. Fractionally retain each word with weight

$$
 h(x)=\alpha+\theta(F(x)-\mathbb E_U F).
$$

These weights lie in $[0,1]$ and sum to $K$. Under the resulting normalized law, the output probability of level $a$ at $i$ is the full-shell marginal plus $(\theta/\alpha)$ times the covariance under $U$ of $F$ with $\sum_j w_j1_{\{X_j=a\}}$. The same-position covariance tends to $v_a$ and each distinct-position covariance tends to zero by the two-cell limit above. The output is therefore

$$
 \pi+\frac{\theta}{\alpha}\left(\sum_j w_j^2\right)v+o(1).
$$

To obtain an actual code, hold fixed the retained mass and three output totals. If more than four weights are fractional, a nonzero linear dependence of their four constraint columns allows movement until another weight reaches zero or one. At most four remain. Round them preserving the integer total, changing each normalized output by at most $4/K$. If necessary exchange one word to include the required seed. The earlier routed construction reaches any such subset containing the seed under its stated feasibility assumptions.

When the convergence condition fails there is a subsequence with both spare capacity and concentrated origins bounded away from zero. The chosen output then keeps a nonzero fixed-energy variation at mean tending to one. No argument from accessible swaps alone ensures that the observation actually averages over their outcomes.

[local_contact.py](local_contact.py) compares full joint propagation with the marginal calculation. On a six-cell path, a sweep of disjoint even edges followed by disjoint odd edges rotates the six positions in a single cycle. If the observer averages uniformly over one, two, three or six successive phases, the exact worst possible distances from the same store's mean over all 256-word codes are respectively $335/1536$, $95/768$, $65/768$ and zero. The finite optimizer sums the largest 256 event scores for each of the 16 one-cell events. A known phase instead allows exact inverse replay.

### A persistent deviation requires a positive total rate of intervention

Assume the compulsory edge clocks have rates at least $c>0$. Let the controlled population be stationary and $\chi^2(Q\Vert U)\le D$. Suppose the controller makes interventions at mean total rate $\rho$, each changing at most $b$ sites. An intervention includes a veto that cancels a proposed swap. It is charged for the sites whose natural update it changes. Disabling the clocks without paying would violate the exposure assumption.

Let $\delta=\max_i\operatorname{TV}(Q_i,\bar p)$. Then

$$
 \boxed{\delta^3\le\frac{nD}{n-1}\frac{b\rho}{c}.}
$$

**Proof.** Choose a site and an event realizing $\delta$, reversing the event if necessary. Use the centered values $z$ for this event. The unrestricted marginal drift is $(Lz)_i=\sum_j c_{ij}(z_j-z_i)$ since each ring merely replaces one indicator by another. Stationarity gives $Lz+w=0$ with $\|w\|_1\le b\rho$ and $\sum_i w_i=0$. Across any superlevel cut of $z$, all passive contributions have the same sign and their total magnitude is at most $b\rho/2$. A cut separating the endpoints of a given edge therefore gives $|z_i-z_j|\le b\rho/(2c)$.

For $\delta>0$ follow a simple path from a maximizing site to one with nonpositive value. Before the first site below $\delta/2$, the path must contain at least $\delta c/(b\rho)$ sites at or above $\delta/2$. Otherwise it could not drop far enough. Thus $\sum_i z_i^2\ge \delta^3 c/(4b\rho)$. Combine this with the bound above, taking $C=nD/[4(n-1)]$. If $\rho=0$ the cut argument gives constant marginals directly. $\square$

For bounded $D$ the mean marginal approaches Gibbs as well. Indeed $D_{\rm KL}(Q\Vert U)\le\ln(1+D)$ by Jensen's inequality. The exact-shell penalty is $O(\log n)$, so the mean-marginal result follows as before. A persistent deviation from Gibbs at even one site thus needs a nonvanishing **total** rate of intervention under these assumptions. The bound says nothing comparable per cell. It can disappear if the contact across a bottleneck becomes rare. One can veto every contact of a marked site with a single weak edge at precisely its attempt rate. Unrestricted swaps elsewhere leave a law symmetric on the remaining sites unchanged.

**Why this does not settle the price of an exact right.** An observer who can retrieve the identities carried by a swap has a different variable from the exposed level. For connected positive-rate random swaps, any permutation is possible in any positive time, since each finite sequence of required edge rings has positive probability. The swaps preserve the histogram. From a final word alone, all issued messages of the same histogram are possible.

If a side record must guarantee exact reconstruction, its number of states is at least the largest such class of issued messages. An informed encoder can number messages within each class and reuse numbers across histograms. This attains the bound for a joint decoder. With at most $(n+1)^4$ histograms, a $K$-word code can require at least $\log_2 K-4\log_2(n+1)$ additional bits. A single isolated reader needs four possible local states if its original level could have been any of four given the same observation. On the six-cell full shell the script finds up to six original words under the unknown cyclic phase and 120 under arbitrary adjacent swaps.

Thus an untracked exchange can mix visible levels while exact rights force the installation of a separate record. Alternatively, correcting every disruptive swap already incurs a rate of interventions even in an unbiased population. The positive rate bound alone cannot be added on top of that bill. It does not prove that the *difference* in optimal cost between biased and unbiased exact records is positive.

## 5. Which variable could enter the gravitational argument?

The tested implications can now be separated.

| Physical promise | What the test establishes |
|---|---|
| Every local answer remains accessible | Equal support gives identical feasible standby budgets under a fixed worst-case interface |
| Every exact physical word is restored | A fixed-energy departure from Gibbs can lower the minimum recurring transfer cost |
| Only the population is restored | Symmetric exchanges charge net imbalance. On a connected shell zero charge selects the uniform law |
| An exposed, nearly saturated store undergoes sufficiently dispersed swaps | Every observed one-cell marginal approaches the Gibbs law of the mean energy |
| The observer can condition on the full exchange history | The averaging can disappear, and replay may preserve the old bias |

For a gravitational use of $\delta S=\beta\,\delta E$, the open issue is **which of these variables a boundary probe couples to**. Energy conservation, reversibility and availability of independent reads do not answer it. Even the positive result concerns classical one-cell marginals. It supplies neither a quantum vacuum, equilibrium of all subregions, nor the geometric area-balance postulate.

**Follow-up.** [Exchange history and local equilibrium](history_equilibrium.md) compares protected copies, tracked addresses and actual reversal under one exact read contract. It shows how a nonthermal signal can move entirely into correlations and proves a finite-memory mixing theorem under an explicit independent exchange protocol.

[Run the checks](README.md) · [Agda proof](../../proofs/agda/RecordGeometry/LocalEquilibrium.agda) · [Repair costs](local_repair.py) · [Matched maximal codes](local_codes.py) · [Exchange and replay](local_contact.py)
