# How many different pasts can one history contain?

[Research question](README.md) · [Executable construction](verify_pasts.py) · [Restorable records and events](cuts.md)

Imagine six laboratories each sealing a different input bit. A later comparison needs precisely bits 1, 2 and 5. Does this mean that only those three laboratories could have sent it a signal?

The distinction matters even in flat spacetime with unlimited precision. We first generate a pattern of actual uses **without locations**. Then we ask whether any assignment of locations and times could realize that pattern as the entire causal order. The physical comparison uses the notion of causal representation discussed by [David Meyer, *Spherical Containment and the Minkowski Dimension of Partial Orders*](https://mathweb.ucsd.edu/~dmeyer/research/publications/spherical/spherical.pdf). The tests below are about induced order, not lengths or density.

## 1. An open selection rule with no spacetime in it

Assume $k$ separately committed, independently variable binary input ports. A port is a reusable promise to answer a query for any allowed input. A history actually contains the installed interfaces and their binding references. The different valuations of the bits are tests of those interfaces. No probability distribution over histories or valuations is required.

* A candidate connects any two existing ports to an exclusive-or gate. It can be retained if it opens one new binary question. A question asks whether an odd number of a given subset of bits are set. Fix the grammar of currently available services to the installed ports. An observer allowed arbitrary uncharged external computation could already answer all these questions.
* Equal truth functions count once for gain. Complements can be read by reversing the answer labels. Constants supply no new service. Each proposal records the actual input ports, which must still be used on replay. Rewriting the implementation into a different circuit is a different contract.
* A fresh service has gain one. Its burden is the number of distinct gates to run from the raw ports, counting each shared gate once. At an open step value every gain equally and prefer less burden. For specificity admit costs up to $k-1$ per fresh answer. The bound never removes a winner in the construction below. An extension of several gates with a sufficient first new gate fails primeness. We generate one extension per step. The same winners result if bundles are admitted with total installed increments and a sufficient first component, without cross-subsidy. We make no claim for a new primitive that releases many independent services at once.
* Each act preserves the history, passes a finite truth-table check, and makes a new service available to the next act. The check and ranking examine only existing programs and the proposed gate. A single-step tied cone is enough. We ask about **maximal runs**, conditional on continuing while offers qualify. [Paper 0](../../papers/foundations_reality.tex) does not force such continuation, the client grammar, equal valuation or this burden.

Permuting the raw ports carries the whole experiment along. Inverting an input convention can change the parity answer by a constant, which is already accounted for. The selection procedure never looks at a desired dimension or a cone. There is no imposed locality penalty for accessing a particular input.

## 2. A local cost rule forces every subset to occur as an actual dependency

Let $S$ be the essential source set of a parity question. Let $U$ be the raw ancestors of the gate actually installed. A cancelling use of another bit can make $U$ larger. For example $(x\oplus y)\oplus(y\oplus z)$ uses $y$ even though the answer needs only $x,z$. The following equality therefore needs proof.

**Proposition.** On every maximal run each nonempty subset $S$ has an installed representative with $U=S$. Its gate cost is exactly $|S|-1$.

**Proof.** If a replay uses $r$ raw inputs and $g$ binary gates including its output, the undirected graph on these inputs and gates is connected. Its $2g$ input links must number at least $r+g-1$. Thus $g\ge r-1\ge |S|-1$.

Initially all singletons are available at zero gate cost. Inductively suppose all installed questions meet the bound. Let $s$ be the smallest size of a missing question. For any missing set of size $s$, computing it from a subset of size $s-1$ and its remaining input costs exactly $s-1$. Both operands are already available. Every eligible offer has this cost because all new questions have equal gain and no cheaper offer exists. Equality forces $r=s=|S|$, hence $U=S$. Each step adds one question and the argument applies until all $2^k-1$ nonempty sets are present. The symbol $s$ is used to prove the behavior of the selector. The algorithm enumerates pairs and evaluates their immediate costs. It never needs to inspect an unrealized future. $\square$

This proves a statement about the many interfaces **within each** completed history. It does not count alternative histories as simultaneous events.

### An independent cost control

Charge the longest sequence of gate evaluations instead of their total number. A gate of depth $d$ has at most $2^d$ leaf slots when unfolded. Every missing parity on up to $2^d$ inputs becomes available at depth at most $d$ once all parities on up to $2^{d-1}$ inputs are present, by splitting the subset. Global preference for the lowest depth therefore exhausts this layer before a deeper one is chosen. For $2^d$ essential inputs every leaf must be essential. Unused or cancelling ancestors cannot fit.

With nine sources, mark any six. Each subset of those six of size 1 through 6 can be padded with at most three unmarked sources to a power of two. The resulting port has exactly that subset in its past **on the marked six**. An unmarked source gives the empty trace. This proves the same six-source obstruction for the depth policy. The extra sources do not encode coordinates.

## 3. Flat spacetime cannot realize all those subsets as complete causal pasts

Let $D$ count time and spatial dimensions together, with one time dimension. Given $k$ source events, write $P(q)$ for the subset in the weak Minkowski past of a point $q$, including $q$ itself when relevant. All $q$ in spacetime are available to the test, whether sampled or not. A set is *shattered* if every subset occurs as the intersection with some $P(q)$.

**Bound.** No set of $D+2$ source events is shattered.

**Proof.** Shattered events must be an antichain. If $p_i\le p_j$, every past containing $p_j$ contains $p_i$. For any nonempty trace on an antichain, an omitted source cannot be causally after $q$ either. Otherwise it would be above an included source. So included sources have nonnegative and omitted sources strictly negative values of

$$
 F_q(p)=(t_q-t_p)^2-\|\mathbf x_q-\mathbf x_p\|^2.
$$

Among $D+2$ points in $\mathbb R^D$ there are coefficients $\lambda_i$ not all zero with $\sum\lambda_i=0$ and $\sum\lambda_i p_i=0$. There must be both positive and negative coefficients. If shattered, choose $q_+$ seeing exactly the positive group and $q_-$ seeing exactly the negative group on these points. The difference $F_{q_+}-F_{q_-}$ is affine in $p$, since its quadratic terms cancel. Its sign is strictly positive on the positive group and strictly negative on the negative group. Its $\lambda$-weighted sum must then be positive. But every affine function has weighted sum zero. Contradiction. $\square$

This argument needs no generic position, sampling prior, simultaneous sources or restriction on velocities. It is an upper bound, with no claim of sharpness. In $3+1$ dimensions six sources suffice for the contradiction. Singleton traces can be supplied by the source events themselves and an empty trace always exists before all the sources. Hence even an exact embedding of just the generated events would furnish the impossible family. A finite obstruction requires neither a limit nor an assertion about unobserved intermediate events.

By the [Sauer–Shelah bound](https://www.cse.buffalo.edu/~hungngo/classes/2010/711/lectures/sauer.pdf), at most

$$
 M(k,D)=\sum_{j=0}^{D+1}\binom{k}{j}
$$

different pasts are possible on $k$ marked sources. One can see the recursion by deleting the last source. Count the distinct restrictions once, then add the restrictions that occurred both with and without that source. This latter family can shatter at most $D$ remaining elements, since the deleted one could be added back. Induction and Pascal's identity give the bound. At $k=30,D=4$ it is 174,437 out of $2^{30}$ subsets.

## 4. How much additional causal access must a flat realization allow?

Physical delivery only needs $U(q)\subseteq P(q)$. Any build order fits this weaker requirement by putting all the postings on a timelike line. If one wants spacelike raw sources, put them at distinct positions in a bounded region at the same time, and separate later posting times by more than the region's diameter. The issue is the number of additional causal predecessors.

In the work policy every $s$-element set occurs as actual raw ancestry. Suppose each such output has at most $r$ further raw sources in its Minkowski past. A given physical past can then cover at most $\binom{s+r}{s}$ required subsets. Therefore

$$
 \binom{k}{s}\le M(k,D)\binom{s+r}{s},
 \qquad r\ge k\,M(k,D)^{-1/s}-s .
$$

For the second inequality take the ratio of the binomials term by term, using $s+r\le k$ or the trivial bound otherwise. With $s=\lceil\sqrt{k\log M}\rceil$ for large $k$ and $e^{-x}\ge1-x$, the largest necessary excess is at least $k-2\sqrt{k\log M}-1$. At fixed $D$ some output has **$k-O(\sqrt{k\log k})$ additional source events in its causal past**. The input count for this result can be much smaller than $k$. The network has exponentially many installed questions, an essential cost of this example.

| Sources | Size of a used set | Lower bound on additional source events for at least one such output in 3+1 |
|---:|---:|---:|
| 30 | 12 | 4 |
| 100 | 33 | 33 |
| 1,000 | 151 | 685 |

Those numbers use the integer binomial inequality. They count possible causal precedence. No message, readable bit, entropy, energy or physical occlusion is inferred from an unused causal link.

The mismatch also concerns most ports in a suitable layer. Of the size-$s$ outputs the fraction with at least $u$ raw sources **outside** their physical past is at most

$$
 M\binom{k-u}{s}/\binom{k}{s} \le M\exp(-us/k).
$$

Each such physical past covers at most $\binom{k-u}{s}$ sets of required inputs. Thus with the above $s$ and $u=\lceil2k\log(M)/s\rceil$, all but a fraction at most $1/M$ have more than $k-u-s$ extra past sources, for sufficiently large $k$. This counts ports in a single saturated construction. It assumes no stochastic selection of histories.

## 5. What the check covers

[verify_pasts.py](verify_pasts.py) exhausts the three-source work schedules, runs 16 tie resolutions under each larger policy, computes actual dependencies separately from the truth masks and checks the past counts. It also tests the affine identity on an octahedral flat example and calculates the integer bounds. The all-schedule and all-placement results above are proofs, independent of the finite samples.

The step from digital dependency to physical access is a hypothesis under test. The negative result applies to **identifying them exactly**. It does not rule out a physical implementation of these programs, a weaker coarse representation, different eligibility rules, a curved spacetime or a dynamically generated propagation constraint.
