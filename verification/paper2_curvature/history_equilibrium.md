# When does losing the exchange history make a local record thermal?

**Losing the transcript alone does not imply equilibrium.** A small register can retain the part of a long history that determines a local observation. Conversely, a probe can see thermal statistics while a second public record still permits exact recovery of the earlier state.

There is a positive result for a specified class of physical exchanges. Give $n$ cells levels $0,1,2,3$, fix total energy $E$, and allow reversible exchanges of a unit of energy between neighbors on a connected graph. There are

$$
 M=|S_{n,E}|,\qquad S_{n,E}=\{x\in\{0,1,2,3\}^n:\sum_i x_i=E\}
$$

possible configurations. In the random protocol of §2 an observer watches every instruction as it arrives, but has only $D$ reliably distinguishable states to carry information from one instruction to the next.

**Main result.** For $D<M$, the final physical configuration becomes indistinguishable from a uniform draw on the energy shell **even jointly with that observer's retained history**. This holds for every initial distribution, including a known starting word. With $D=M$ a known word can be tracked exactly forever. At $E=n$, any fixed number of cells then approaches the Gibbs product law in the limit of a large store and sufficient mixing time when $D<M$. This removes the [earlier assumption that the initial store is nearly saturated](local_equilibrium.md).

The observer in this theorem has one pass over the exchange instructions, no other memory and no intermediate observation of the changing physical word. The result allows any final measurement of the retained register and physical word together. Changing this access model changes the conclusion.

| Check | Result |
|---|---|
| [Exact replay in safe Cubical Agda](../../proofs/agda/RecordGeometry/HistoryAccess.agda) | Exponentially many transcripts can have one effect. A named address can cost far less than a late choice of any address. |
| [Finite-memory mixing](history_mixing.py) | Both required orbits verified on 38 nontrivial sectors through five cells. A finite error bound holds simultaneously for all permitted observers. |
| [Time scales and local entropy](history_rates.py) | Local steps behind a polynomial time bound and an explicit first-order energy response. |
| [Three ways to preserve one exact read](history_probe.py) | Same physical energy and same local answer, with the nonthermal response on the main carrier, in memory, or entirely in their correlation. |

## 1. Count the information needed for the promised observation

Let $W$ be a length-$t$ sequence of independent uniform instructions on an alphabet of size $g$. An observer with $D$ final states can guess all of $W$ with success probability at most $\min(1,D/g^t)$, even if allowed to process the entire transcript at the end. Each answer state can identify at most one transcript correctly under deterministic decoding. Randomization cannot improve the optimum. Full-history loss is therefore unavoidable at fixed width for $g>1$.

That bound leaves open which operations the observer can still execute. [HistoryAccess.agda](../../proofs/agda/RecordGeometry/HistoryAccess.agda) uses independently addressable two-bit registers, each encoded by a pair $(i,3-i)$ of fixed energy three. Site exchanges are reversible. The retained message depends only on the routing history.

* **Control.distinct**, **size** and **untouched** give $3^s$ distinct length-$2s$ histories of genuine adjacent swaps that restore *every* word. Each chosen swap is followed by its inverse. No endpoint observer needs to distinguish these histories.
* **Routing.update** and **one-read** show that a site named before the exchanges can be tracked online by retaining its current destination. If the permutation group is transitive this requires $n$ states. **Routing.Tests.Service.named** proves necessity even when the decoder is allowed to inspect the entire final configuration.
* **Routing.Tests.Service.late** proves that an original site named only after closing the register requires the message to distinguish the net permutation. For all site permutations the requirement is $n!$ states. Arbitrary final words remain possible after every permutation and can distinguish any two addresses.
* **Control.lost** gives two histories that deliver the same address for one site and conflicting answers for another.

At a clock rate of one uniform instruction per tick, the transcript costs $t\log_2 g$ bits for zero error up to integer rounding. A named destination costs only $\lceil\log_2 n\rceil$ bits. Adding more exchanges need never exhaust this second memory.

The [public-ledger calculation](../paper2_public_ledger_capacity/DERIVATION.md) estimates an effective second-Rényi dimension under a particular observer model. The $D$ in this note is a hard bound on the number of distinguishable **classical streaming states**, including any retained logs or scratch information crossing a tick boundary. Identifying $D$ with a dimension inferred from a purity estimate requires a separate decoding argument.

### Exactly which lost information counts?

Write $X_0$ for the input word and $X_t=g_W X_0$ for the output of an instruction-dependent bijection. Assume $W$ and the observer's random coins are independent of $X_0$. The memory $R_t$ is computed from those coins and instructions. In nats,

$$
 H(X_t\mid R_t)=H(X_0)+I(X_t;W\mid R_t).
$$

Indeed, conditional on $W,R_t$ the map on inputs is a known permutation. The term on the right counts forgotten information **about the present word**. A transcript can have arbitrarily large uncertainty $H(W\mid R_t)$ and give zero increase here. On a shell with uniform law $U$ the exact deficit is

$$
 D_{\rm KL}(P_{X_t,R_t}\Vert U\otimes P_{R_t})
 =\ln M-H(X_0)-I(X_t;W\mid R_t).
$$

The joint entropy of the reversible system including the instruction source has not been shown to increase. The increase under study is conditional on an observer's restricted information.

## 2. Local exchanges that move energy can erase the relevant information

An ordinary site swap preserves every level count. Starting at $(1,\dots,1)$ gives a permanent point mass at mean energy one, however long the hidden sequence of swaps. The following protocol can change the level counts.

Choose an orientation for each edge. A ticket selects an edge and a pair of levels $(a,b)$ with $0\le a<3$ and $1\le b\le3$. On that edge interchange just the two ordered pairs

$$
 (a,b)\ \longleftrightarrow\ (a+1,b-1).
$$

All other inputs pass through unchanged. Include an idle ticket. Draw tickets independently from a fixed distribution giving every ticket positive probability, with no dependence on the word or observer. The rate need not be uniform over edges or gates. Each action is its own inverse. The energy in the cells is conserved on every trial, including blocked moves. The instruction source and cost of generating randomness are external to this energy account.

Here the ticket specifies an attempted gate. A flag revealing whether the gate actually changed the levels would be an additional measurement of the word. The observer may update its $D$-state memory arbitrarily using the old memory, ticket, tick number and fresh independent coins. No forgotten information can be reread from a tape, controller or phase reference. The observer does not select the gates.

### Why comparing two possible initial worlds is decisive

For a fixed total energy and $M>1$, the gates act transitively on words **and on ordered pairs of distinct words** under the same transcript. This latter property is called double transitivity. It rules out a persistent relative label between two distinct possibilities.

**Proof.** On an edge we can permute the ordered splittings of any given pair sum, using adjacent transpositions. These include implementations of ordinary site swaps. Connectedness thus lets us bring any specified two sites together, act on them, and restore the intervening positions. Any two words of the same total are connected by taking surplus units to deficit sites.

Fix a reference $x$ made of as many threes as possible, at most one intermediate level, and zeros. Consider operations fixing this word in their net effect. For another word $y$ put $d_i=y_i-x_i$.

1. If a positive and negative defect have magnitudes other than the pair $(1,1)$, transfer a unit from the positive site to the negative. The initial and final local splittings of $y$ both differ from that of $x$, so a transposition of those splittings fixes $x$.
2. If all nonzero defects have magnitude one and there are at least two positives, one positive lies at a zero of $x$. Transfer another positive's unit to it, then use step 1 to remove a negative. This reduces the number of excess units. Continue until only one excess and one deficit remain.
3. A unit excess can be placed at any $i$ with $x_i<3$, a unit deficit at any distinct $j$ with $x_j>0$. Either can move while the other stays put, since the affected pair sum then differs from that in $x$. The graph of allowed pairs is a complete bipartite graph with at most one missing edge, since only one site can have an intermediate level. All its edges are connected by moves sharing an endpoint, including the one-row and one-column cases.

Thus the stabilizer of $x$ is transitive on all other words. Combined with single-word transitivity this proves the claim. The test in [history_mixing.py](history_mixing.py) independently traverses the ordered-pair graph on a path, using the actual local tickets. Independent tickets for the two copies would test the wrong property.

## 3. The memory threshold

Assume $M>1$. Let $\nu_m$ be the conditional law of the current word given the retained memory value $m$. Set

$$
 V_t=\mathbb E_m\|\nu_m-U\|_2^2.
$$

The norm here is an ordinary Euclidean norm on probability vectors. A value $V_t=0$ means that *even after reading the memory* the word is uniform. For any observation made from the final pair, its distinguishability from the same observation on an independent uniform word is bounded by

$$
 \operatorname{TV}(P_{X_t,R_t}, U\otimes P_{R_t})
 =\mathbb E_m\operatorname{TV}(\nu_m,U)
 \le \tfrac12\sqrt{M V_t}.
$$

This is an average over actual messages, and controls tests that choose where to look in response to memory. A decision made only on an event of vanishing probability need not have small conditional error.

### One fully randomized block

First suppose a block produces a uniform element $g$ of the generated permutation group. Condition on the incoming memory and write $v=\nu_m-U$. With the exact instructions the outgoing contrast would be $Z=gv$. Double transitivity gives

$$
 \mathbb E Z=0,\qquad
 \mathbb E ZZ^\top=\frac{\|v\|_2^2}{M-1}
 \left(I-\frac{\mathbf1\mathbf1^\top}{M}\right).
$$

To verify this, the diagonal entries of the moment matrix are equal, the off-diagonal entries are equal, every row sums to zero and its trace is $\|v\|^2$.

Grant the processor the entire block to produce any $D$-valued summary $B$. The means $\mathbb E[Z\mid B]$ span a space of dimension at most $D-1$ because their weighted sum is zero. Project onto that span before taking the conditional means. Jensen's inequality and the moment matrix give

$$
 \mathbb E\|\mathbb E[Z\mid B]\|^2
 \le\frac{D-1}{M-1}\|v\|^2.
$$

Averaging over incoming memory proves the same contraction of $V$. Forgetting the incoming memory at the end of the proof can only decrease the variance. The factor is sharp for a point initial law. Partition its uniform destination into $D$ nonempty classes and keep the class. The script also exhausts all 64 binary summaries of the six permutations of three words.

### A finite block of actual neighbor exchanges

No assumption of a uniform draw from the group is needed. Let $T_1$ be the single-word transition matrix and $T_2$ the ordered-pair transition matrix obtained by applying the **same** ticket to both words. Both are symmetric. The diagonal and the ordered off-diagonal are the only two orbits of $T_2$. Their restrictions mix to uniformity because they are connected and have self-loops. Equivalently, the quadratic form of $I-T_2$ is the average squared difference over ticket edges divided by two, so its kernel is constant on each orbit. The idle ticket excludes eigenvalue $-1$.

Let $\eta_1,\eta_2$ bound the Euclidean operator norms of each $L$-step matrix minus uniform averaging on its orbits. Then $\|\mathbb E Z\|\le\eta_1\|v\|$. Vectorizing the matrix $vv^\top$ shows that the second moment differs from its uniform-block value by at most $\eta_2\|v\|^2$ in Frobenius norm. Center the conditional means at $\mathbb E Z$ before projecting. The resulting projection has rank at most $D-1$ and Frobenius norm at most $\sqrt{D-1}$. Dropping a negative centered-moment term gives

$$
 V_{t+L}\le \rho_L V_t,\qquad
 \rho_L=\eta_1^2+\frac{D-1}{M-1}+\sqrt{D-1}\,\eta_2 .
$$

For every $D<M$ a finite $L$ makes $\rho_L<1$. Repeating blocks works even with different time-dependent algorithms at every tick. In particular the observer need never be reset. Both the joint total variation and the conditional entropy deficit vanish. For the latter use $D_{\rm KL}(\nu_m\Vert U)\le M\|\nu_m-U\|^2$.

**Sharpness of the memory threshold.** At $D=M$ a known initial word can be represented by its rank on the energy shell. The observer can update that rank at every ticket. The state is then known exactly given memory. This is a counterexample to a guarantee for *all* starts and observers. It does not imply that $M$ states are sufficient to undo all possible unknown inputs after an arbitrary history.

## 4. How long does the loss take?

On a three-cell path at total energy three, $M=10$. Take 19 equally likely tickets, one idle and nine per edge. The two orbit sizes are 10 and 90. [history_mixing.py](history_mixing.py) raises the integer transition matrices to powers over the common denominator $19^L$. It bounds the Euclidean operator error by the largest absolute row sum, valid by symmetry. All comparisons used for certification are rational, with $\sqrt7$ rounded up to 3.

| Ticks $L$ | Single-word error bound | Distinct-pair error bound | Bound on $\rho_L$ at $D=8$ |
|---:|---:|---:|---:|
| 128 | 0.106142 | 0.149592 | 1.238 |
| 256 | 0.007803 | 0.011122 | 0.812 |
| 512 | 0.000044 | 0.000062 | 0.778 |

A value above one is inconclusive. At 512 steps the unrounded rational bound gives $\rho_L<0.8$ for $D\le8$ and $<0.9$ for $D=9$. From $V_0\le 1-1/M$ the $D\le8$ joint total variation bound falls below 0.01 after **20,480 ticks** using the unrounded value. This is a sufficient upper bound, not an estimate of the earliest mixing time. Four bits permit tracking a known word, whereas three do not permit indefinite tracking. For the 192-cell store at total energy 192, $\log_2 M\simeq350.4624$, so 351 classical bits suffice for the same ideal tracking task. Updating a rank is allowed as a finite-state transition. Circuit costs are not estimated.

The [comparison argument in the appendix](#appendix-a-polynomial-bound-for-the-two-copy-clock) gives an inverse-polynomial two-copy gap on connected graphs when the smallest ticket probability is inverse polynomial. For $D\le(1-\epsilon)M$ with $\epsilon>0$ fixed, polynomially many ticks in $n$ suffice for fixed precision. The exponent in that proof is deliberately loose. At fixed $n$ the result works for every $D<M$, but it is not uniform as $D/M$ approaches one.

For example, start at a known word. A tracker maintains a guess in a predeclared set of $D$ allowed words at each time. At each step choose the next set to contain the $D$ most likely images conditional on having tracked correctly so far. This schedule can be precomputed from the model. Update the guess exactly when its image is in the set and arbitrarily otherwise. Conditional success on the unbroken track is at least $D/M$. After $t$ steps joint total variation from independence is at least $(D/M)^t-1/M$ by testing agreement with the guess. This works even for fresh uniform permutations. Thus $D=M-1$ can postpone erasure for order $M$ steps. This is a memory-state result, not a claim that the precomputed controller is cheap.

## 5. From a shell to a thermal region and an entropy derivative

Uniformity at fixed energy is microcanonical. It does not say that the whole store is a product or that a finite part is exactly Gibbs. Set $E=n$ and let $\pi_i=r^i/Z$ for the unique positive solution of $2r^3+r^2=1$, so that the mean level is one. In these level units $\beta=-\ln r\simeq0.419617625$. This parameter is determined by the energy density, with no temperature in the ticket probabilities.

Every shell word has product weight $r^n/Z^n$. Thus

$$
 D_{\rm KL}(U\Vert\pi^{\otimes n})=-\ln\Pr_{\pi^{\otimes n}}\{S_{n,n}\}=O(\log n).
$$

For completeness, round $n\pi_2,n\pi_3$ to integers $a_2,a_3$, set $a_1=n-2a_2-3a_3$ and $a_0=a_2+2a_3$. This gives a type $q$ within $O(1/n)$ of $\pi$ on the exact shell. Its probability is at least $(n+1)^{-4}\exp[-n D_{\rm KL}(q\Vert\pi)]$ by the [multinomial type bound](https://home.ttic.edu/~madhurt/courses/infotheory2021/l7.pdf). The divergence in the exponent is $O(n^{-2})$.

Exchangeability of $U$ and entropy subadditivity on disjoint blocks give $D_{\rm KL}(U_k\Vert\pi^{\otimes k})\le O(\log n)/\lfloor n/k\rfloor$ for the marginal on any $k$ distinct cells. Combining this with the history bound and [Pinsker's inequality](https://web.stanford.edu/class/ee377/lecture-notes.pdf) gives

$$
 \operatorname{TV}\big(P_{R_t,Y_t},P_{R_t}\otimes\pi^{\otimes k}\big)
 \le \tfrac12\sqrt{M V_t}
 +\sqrt{\frac{-\ln\Pr_{\pi^{\otimes n}}\{S_{n,n}\}}{2\lfloor n/k\rfloor}} .
$$

Here $Y_t$ consists of $k$ distinct sites chosen using the retained memory. Choice **after inspecting their values** is a different experiment. First mix at each $n$ to a vanishing first term and then let $n$ grow at fixed $k$, or use a joint scaling satisfying the displayed bound. The initial law can be concentrated on a single word. The argument applies also at any fixed interior energy density with the corresponding tilted law and attainable totals, adjusting the rounded counts to the required integer total.

### Test a nonzero energy perturbation

For a positive reference marginal $p$ on a fixed block and a normalized tangent $v$,

$$
 |dH_p(v)-\beta\,d\langle E_{\rm block}\rangle(v)|
 \le \|v\|_1\max_y\left|\ln\frac{p(y)}{\pi^{\otimes k}(y)}\right|.
$$

This follows by differentiating Shannon entropy in nats. The right side goes to zero for bounded tangents in the mixed local limit. This controls the unconditional marginal and, in probability over histories, conditional marginals. Small average total variation alone need not control a log derivative on every rare message.

To avoid verifying a zero response only on an already forgotten input, [history_rates.py](history_rates.py) changes the preparation between two energy sectors. Put probabilities $1-\theta,\theta$ on the equilibrated shells at $E=n,2n$. The one-site mean is $1+\theta$. Write $p_i=|S_{n-1,n-i}|/|S_{n,n}|$. Level reversal gives the second one-site law $p_{3-i}$. The right derivative at $\theta=0$ is $-\sum_i(p_{3-i}-p_i)\ln p_i$.

| Cells | Entropy derivative for unit change in mean energy |
|---:|---:|
| 3 | 0.456435 |
| 8 | 0.441314 |
| 32 | 0.424604 |
| 128 | 0.420840 |
| 512 | 0.419922 |
| Limit | 0.419618 |

This is a derivative of a local **mixture** at the first reference. The two ensembles are prepared separately. No ticket changes the total energy to another sector.

For variations of the preparation *within* one fixed shell, the history-only memory has a further useful property. Its distribution is independent of the input law. For an interior input $\nu$ and tangent $v$, the same linear conditional permutation channel acts on both. At fixed $n$ the contraction of §3 applies also to signed zero-sum $v$. All posterior entries stay above $\min_x\nu(x)>0$. Subtracting the constant $\ln(1/M)$ inside the derivative and applying Cauchy–Schwarz and the log Lipschitz bound gives

$$
 |dH(X_t,R_t)[v]|\le
 \frac{\rho_L^{\lfloor t/L\rfloor}}{\min_x\nu(x)}
 \|\nu-U\|_2\,\|v\|_2 .
$$

Any leftover ticks are nonexpansive by Jensen's inequality. This bound vanishes for fixed positive inputs at fixed $n$. It makes no assertion of uniformity as a microscopic probability tends to zero. The next experiment changes the access model and shows why including the physical memory can matter.

## 6. The same exact right can put the signal in three different places

[history_probe.py](history_probe.py) implements the requested comparison of carrier, memory and joint readout. On a square indexed by the two-bit labels $i=0,1,2,3$, load $X\mathbin{\mathrm{xor}} i$ at site $i$. Every word contains all four levels and has total energy six. At a designated site take the distribution of its original level $X$ to be

$$
 p_\theta=\tfrac18(3+\theta,1-\theta,1-\theta,3+\theta).
$$

All four sites have mean $3/2$ throughout the variation. At zero the derivative of the entropy of the designated level is $-\ln(3)/4$, despite zero energy change.

Each sweep uses two independent fair bits. For each axis either swap the two parallel edges or leave them unchanged. The net action after $t\ge1$ sweeps is XOR by a uniform two-bit address $S$. Exactly $4^{t-1}$ transcripts give each address. Thus the isolated final level $Y=X\mathbin{\mathrm{xor}} S$ is uniform, even for a point preparation. This group is transitive on positions but preserves their relative XOR. It does not have the double transitivity of §2 on the entire energy shell.

Give each site a protected four-state record $R$ carried by two levels $(R,3-R)$. The four-site total including these records is **18** in all three implementations. Before the read deadline the device may undo the net exchanges, keep a copy, or track the address. Then cut all communication. Every site must return its original level exactly. The probe can measure the active level, the protected record or both.

| Implementation | Local pair presented to probe | Mean inverse edge swaps on square | Level slope | Record slope | Joint slope |
|---|---|---:|---:|---:|---:|
| Undo before isolation | $(X,S)$ | 2 | 1 | 0 | 1 |
| Copy original | $(Y,X)$ | 0 | 0 | 1 | 1 |
| Track exchange address | $(Y,S)$ | 0 | 0 | 0 | 1 |

Slope entries are in units of $-\ln(3)/4$. Every joint pair is a bijective representation of $(X,S)$. Thus the full response survives. In the tracking implementation every strict subset of the four binary digits in $(Y,S)$ is uniform. The signal resides entirely in their joint parity. There is exact physical information that no test of either carrier alone can see.

An unrestricted undo on this square has minimum swap counts $0,2,2,4$ for the four addresses, as verified by breadth-first search. The undo implementation reuses its record as a schedule before the deadline. Without undo, every final local level is compatible with all four original values. Four side states suffice and are necessary at the isolated reader. Copying requires writing the initial level once. Tracking needs the two-bit running address updated by each sweep. The schedule must actually be delivered to each tracker. These are storage, update and transfer requirements. The model does not convert them into a single physical work or heat cost.

### Even one remaining bit can matter more than the recovery probability suggests

Release the exact-read obligation for this control only. Keep $Y$ and one bit of $S$. At $\theta=0$ the results are

| Bit retained | Optimal probability of identifying $X$ | Entropy slope factor |
|---|---:|---:|
| One coordinate of $S$ | $3/4$ | 0 |
| Parity of $S$ | $1/2$ | 1 |

A coordinate reveals a coordinate of $X$. Each such class contains one high-probability and one low-probability symbol. Parity instead reveals which probability class the symbol occupies but cannot separate its two members. The latter bit therefore preserves the whole entropy response while giving less accurate symbol recovery. The amount of discarded information alone does not predict the observable derivative.

### What happens when the protected implementation has more states?

If $Z$ lets a reader recover $X$ exactly, then $H(Z)=H(X)+\sum_x p_x H(Z\mid X=x)$. Equal conditional entropies preserve the derivative. Exact decoding by itself places no such equality on the conditional entropies.

The script adds the same trit hardware $(J,2-J)$ to each local implementation. Depending on $X=x$ use $g_x$ equally likely labels, chosen symmetrically about one. A six-way uniform ticket $T$ selects the label by its remainder modulo $g_x$. Each design has the same energy, the same 32 possible local records and identical exact readout. For $g=(2,2,2,2)$, $(3,1,1,3)$ and $(1,3,3,1)$, respectively, the entropy slope factors are **1, 0 and 2**. For the middle choice the installed local states are uniform at the reference.

This apparent cancellation depends on excluding the spent quotient $\lfloor T/g_X\rfloor$. Include it and the mapping recovers the full six-way ticket. All three factors return to one. A physical application must say which of these degrees of freedom its probe actually couples to. The [Paper 3 recovery analysis](../paper3_horizon_turnstile/record_recovery.md) likewise specifies accessible systems explicitly. The experiment here uses classical records and does not assert a quantum recovery theorem.

## 7. What the result means for a binding public commitment

**A recovery bound.** Let $B$ now denote a logical answer encoded at commitment, and allow the memory $R_0$ to contain some information about that answer. After installation the observer receives only independent tickets as in §2. Condition on each $B=b$ and apply §3 starting from the joint law of $X_0,R_0$ given $b$. The proof still works, since it began by conditioning on the incoming memory. For $D<M$ we obtain

$$
 \operatorname{TV}\big(P_{B,R_t,X_t},P_{B,R_t}\otimes U\big)
 \le \varepsilon_t=\tfrac12\sqrt{(M-1)\rho_L^{\lfloor t/L\rfloor}}.
$$

Any success test can change by at most this distance. In the product experiment the physical word contributes no information about $B$, and $R_t$ is a randomized processing of $R_0$ as far as $B$ is concerned. Hence

$$
 P_{\rm guess}(B\mid R_t,X_t)
 \le P_{\rm guess}(B\mid R_0)+\varepsilon_t .
$$

For a uniform answer among $K$ alternatives and $d_0$ possible initial memory states, the first term is at most $\min(1,d_0/K)$. With no initial copy and no other source of information, arbitrarily late exact recovery of even one unknown bit fails in this regime. If an exact public right does survive, the model must account for the information in a protected initial record, additional observation or intervention, a larger state budget, or a restriction on the permitted exchanges. The full observer including a protected copy need not equilibrate, even when the physical levels do.

This is where the [Two Laws](../../papers/foundations_reality.tex) enter. Law 1 requires supplying whatever a live interface still promises. Losing access to the past need not discharge that promise. Law 2 evaluates viable alternatives in the realized context. Neither law supplies the independent ticket source, connectivity, rate lower bounds, observer interface or absence of further measurements assumed here. A stationary distribution of gate choices, a growing audit history and the Gibbs law of physical levels are distinct claims.

**Implication for the gravitational program.** The calculation derives a first-order entropy response for a local classical readout under a specified channel. It leaves open the physical coupling to memory. It provides neither the spatial weight of the vacuum modular Hamiltonian nor the fixed-volume relation between matter entropy and surface area in [the conditional Einstein derivation](einstein.md). In particular a change of which tickets the observer knows is insufficient grounds for predicting a change of physical curvature.

**Follow-up.** [Active observation and equilibrium](active_observation.md) adds intermittent physical measurements, feedback, finite reversible memory and paid resets. It separates delayed prediction from physical bias and recovery of the original label, with a growing-store test at the same local clock rate.

## Appendix. A polynomial bound for the two-copy clock

The finite-$n$ contraction in §3 needs only double transitivity and an aperiodic clock. The remaining question is whether a useful block length requires waiting for an almost uniform draw from a huge permutation group. It suffices to mix the two-copy chain. Here is a coarse polynomial bound using [comparison of reversible Markov chains](https://statistics.stanford.edu/technical-reports/comparison-theorems-reversible-markov-chains) and an explicit path construction. We use $n\ge4$, a nontrivial shell, $m=\binom n2$, and smallest ticket probability $p_*>0$, including the idle ticket. All constants below are independent of the total energy.

### A. A comparison chain that resplits one pair

On a single word, choose an unordered pair of sites uniformly from all $m$ pairs and redistribute their energy uniformly among feasible splittings. The uniform measure is reversible. Give two words distance $\|x-y\|_1/2$. For words at distance one, using the same pair and same uniform quantile makes the words coincide with probability at least $1/m$, when the defect pair is selected. An update meeting just one defect has consecutive sums on the chosen pair. Uniform quantiles on the allowed first-level intervals $[\max(0,s-3),\min(3,s)]$ then differ by zero or one and leave total distance one. The script [history_rates.py](history_rates.py) checks every adjacent-sum coupling.

This contracts the Lipschitz seminorm of the averaging operator by at least the factor $1-1/m$, since shortest paths consist of unit transfers. Apply it to a nonconstant eigenfunction to get a spectral gap of at least $1/m$. On two independent copies choose one of the two words fairly and apply this update only to it. The product eigenbasis gives gap at least $1/(2m)$.

### B. Removing coincidences does not create an exponential bottleneck

Reject an update when it would make the words equal. Write $Q_*$ for this comparison chain on ordered distinct pairs and $Q$ for the preceding unrestricted product chain. The one-word graph has maximum degree $\Delta\le3m$ and minimum degree at least $n-1$. Every unequal pair of site levels permits a change. A nonconstant word has at least $n-1$ such pairs. A constant word on a nontrivial shell has an interior level and every pair permits a change.

Extend a test function $f$ on distinct pairs to $F$ on the full product by $F(x,x)=f(z,x)$, where $z$ is a fixed neighbor of $x$. The variance under the uniform product is at least $(1-1/M)$ times the variance on distinct pairs. For each edge out of $(x,x)$, route from $(z,x)$ to its other endpoint using only distinct pairs. Below $u$ is any neighbor of $x$.

* To reach $(u,x)$ with $u\ne z$, pick a third neighbor $w$ and use $(z,x),(z,w),(x,w),(u,w),(u,x)$. If $u=z$ there is nothing to do.
* To reach $(x,u)$ with $u\ne z$, go through $(z,u)$. To reach $(x,z)$ first use the four-step route to $(v,x)$ for another neighbor $v$, then go through $(v,z)$.

Every detour has length at most six. At every vertex both coordinates equal $x$ or a neighbor of $x$. A fixed directed edge therefore participates in detours for at most $\Delta+1$ choices of $x$, with at most $4\Delta$ directed comparison edges incident to each deleted vertex. Every nonconstant comparison transition has probability between $1/(8m)$ and $1/(2m)$. Bounding squared endpoint differences by path length times the sum of squared increments gives

$$
 \mathcal E_Q(F,F)\le (1-1/M)[1+96\Delta(\Delta+1)]\,\mathcal E_{Q_*}(f,f).
$$

Here $\mathcal E$ is one half the stationary mean squared change in the function per step. Divide by the variance bound. The gap of $Q_*$ is at least $1/[2m(1+96\Delta(\Delta+1))]$, of order at least $n^{-6}$. The script exhausts 60,096 four-site detours, including all choices of the neighbor used to extend a deleted vertex.

### C. Simulating separate updates with a common local instruction stream

A step of $Q_*$ changes one word $x$ to $x'$ on a pair $(i,j)$ while leaving the second word $y$ fixed. If $y$ has neither of the two affected local splittings, interchange just those splittings. If it has one of them, there must be a third position $k$ outside the pair with $y_k\ne x_k$, since $y$ differs from both endpoints. The triples of $x$ and $y$ have different total energies.

On three positions every nonidentity adjacent-splitting gate is a single transposition on a given three-site shell, because the remaining level is fixed by the sum. Each shell graph is connected, so these transpositions generate all its permutations. For total $s=1,\dots,8$, the set of active pair sums is the integer interval $[\max(1,s-3),\min(5,s)]$. These eight intervals are distinct. For two different nontrivial shells a gate therefore acts by a transposition on just one of them. Conjugate by words realizing permutations there to get every transposition on that shell alone. The projections onto both shells are surjective, so one can cancel the unwanted component of any action on the other shell as well. A singleton shell at total 0 or 9 needs no action. The finite local support checks are in [history_rates.py](history_rates.py).

There are only finitely many three-site cases. On a connected graph move the selected positions to a fixed path of length two by whole-site swaps, execute the local program, then undo the routing. A transposition of two positions at distance $s$ takes at most $2s-1$ edge swaps by going out and back. At most three such transpositions place the chosen positions. Each edge swap uses a bounded number of primitive gates. Thus the complete program has length $O(n)$. The routing plan can be fixed by the ordered indices of at most three positions, the copy being updated and a constant-size list of local levels, giving $O(n^3)$ distinct programs.

For a fixed directed physical transition, a program and its step index recover its starting ordered pair by inverting the prefix. A comparison step is identified by that starting pair and program endpoint. Thus at most $O(n^4)$ comparison transitions, counted with traversals, charge a given directed physical edge. All intermediate pairs stay distinct since a common permutation is bijective. The comparison transition weight is at most $1/(2m)$ and the physical edge has weight at least $p_*$. Another path Cauchy–Schwarz bound therefore gives

$$
 \mathcal E_{Q_*}(f,f)\le O(n^3/p_*)\,\mathcal E_{T_2,\rm off}(f,f).
$$

Combining B and C gives a gap at least $\Omega(p_* n^{-9})$. The single-word chain is a projection of the ordered-distinct-pair chain and inherits this bound by testing functions of the first coordinate. The idle mass bounds the spectrum below by $-1+2p_*$. These estimates also cover the diagonal copy. For the finitely many smaller systems use the direct orbit proof.

### D. Converting the bound to observer time

The preceding gaps give $\eta_1,\eta_2\le \exp[-c p_* n^{-9}L]$ for some absolute $c>0$. With $D\le(1-\epsilon)M$, choose $L=O(n^9 p_*^{-1}\ln(M/\epsilon))$ to make the two error terms together at most $\epsilon/2$. Then $\rho_L\le1-\epsilon/2$. To make joint total variation at most $\delta$ it suffices to take $O(\epsilon^{-1}\ln(M/\delta^2))$ blocks. Since $\ln M\le n\ln4$, the total is polynomial in $n$ for fixed $\epsilon,\delta$ and inverse-polynomial ticket rates. This is a worst-case bound in instruction ticks. It does not set a physical clock rate or establish equilibration within a gravitational observation window.

[Reproduction commands](README.md) · [Previous local-access experiment](local_equilibrium.md) · [Agda module](../../proofs/agda/RecordGeometry/HistoryAccess.agda)
