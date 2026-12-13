# When does preserving execution order pay for a spatial direction?

**Independence alone imposes no order bill.** A scheduler allowed to serialize two submissions in a fixed way can have zero extra order memory. A different public promise changes the answer. Let either order actually occur, erase the private schedule, and require a later holder to replay the realized operation on a fresh input. Charge the smallest record that makes this possible.

On the same 1,228-site ring, the same delivery client and all reversible calls, three ranges of that price select three different behaviors.

| Relative price of one extra bit | Every winning first addition | Worst delivery in hops |
|---:|---|---:|
| $1/50$ | Commuting | 25 |
| $1/100$ | Central commutator of order two | 18 |
| $1/400$ | Noncentral, with 12 possible residual operations | 13 |
| $1/2000$ | Noncentral, needing at least nine bits | At most 10 |

The central winner is especially informative. A rectangle of sides $i,j$ closes in the quotient but changes the retained binary state by $ij\bmod 2$. This is discrete holonomy for an observable two-sheeted system. A metric curvature tensor does not follow.

Sections 1–3 derive the charge. Sections 4–5 compare all offers and prove an infinite family of one-bit winners. Section 6 changes just the replay question. Section 7 drops archival replay entirely. With immediate execution and up to three extra correction hops all winners commute. At four hops noncentral routing wins. [Agda](../../proofs/agda/RecordGeometry/OrderReplay.agda) checks the order separation and the rectangle identity. [Python](verify_order_replay.py) verifies the finite cases. Group cardinalities and asymptotic selection are proved below.

## 1. Which public right costs anything?

Start with the [routing experiment](routing.md). The inherited successor $S$ is a cycle on $n$ sites. A new call $F$ is any permutation. Each installed operation includes its inverse. The old audits stay sealed. A fresh ordinary message has one sender, one desired recipient and a route whose sequence can be specified. Its latency is the number of calls. Separately test what a holder can demand after an independently scheduled batch.

| Public question or scheduling policy | Extra order information |
|---|---|
| The caller supplies the actual word, or a fixed local priority may choose one legal serialization from the counts | Zero, given that side information or authority |
| The exact string of $i$ identical A calls and $j$ identical B calls must be recoverable | $\lceil\log_2\binom{i+j}{i}\rceil$ bits, even if the calls commute |
| Reproduce the actual effect on an arbitrary later input, given counts | The number of distinct effects determines the price |
| Reach the same prescribed target in both orders, before any correction | A log cannot repair the delivery. This is the [previous interchange obligation](routing.md) |

A free serialization may still require waiting. No waiting budget, controller expense or bandwidth lower bound follows just from accepting both submissions. A controller insisting on a fixed order also cannot retroactively change a previously executed batch. Related work on [commutative replicated data types](https://people.eecs.berkeley.edu/~kubitron/courses/cs262a-F18/handouts/papers/Shapiro-CRDT.pdf) distinguishes order-independent convergence from ordered delivery. Our client allows different outputs.

**Contract used below.** Any finite interleaving of the submitted signed calls can be realized. The holder gets the counts of each symbol including each inverse separately, and a fixed-width receipt. After sealing, the holder can choose any site and evaluate the realized permutation on it. Public tests separate sites. No timestamps, ordered route, endpoint log, sender memory or timing signal survives outside the paid receipt. The chosen starting site need not have existed as an input to the original batch. This is a reusable transformation service. Section 6 weakens it to a single original input.

Only the extra record width is priced. Counts, the public implementation of each installed permutation, the decoder and its computation are treated as available. The tariff measures reserved capacity for one batch of arbitrary finite length. It is neither an average entropy nor a lower bound on energy. New calls inherit the same replay obligation. We score faster message delivery once and charge replay as an accompanying duty. We give no separate novelty reward for creating more orders to distinguish.

## 2. The exact receipt size counts possible effects of reordering

For fixed counts $h$, let $P_h$ be the set of permutations realized by legal words with those counts. A collision between two different permutations fails on some late input. Conversely an index in $P_h$ suffices. Thus the required bits are $\lceil\log_2|P_h|\rceil$. On two tickets, this already gives a sharp test. Counts alone suffice for every batch exactly when the calls commute.

**All-length theorem.** Write $G$ for the generated finite permutation group and $K=[G,G]$ for its derived subgroup, generated by commutators. The smallest uniform extra width is

$$
B(G)=\lceil\log_2 |K|\rceil .
$$

* **Upper bound.** After passing to $G/K$ the operations commute, so all words of a given count belong to one coset. Use the count-sorted product as reference and store the residual element of $K$. This works online. Reconstruct the old product from reference and residual, compose the next call, update counts, and take the residual against the new reference. The transition is a function of the paid state, counts and incoming call.
* **Lower bound.** Every element of $K$ is a product of commutators of words. Spell out each inverse using the signed alphabet. Each resulting word has equally many positive and negative uses of each generator. Since the group is finite, pad each word with adjacent inverse pairs until all have the same histogram. This single histogram realizes every element of $K$. Distinct elements disagree on some site.

The group fact used here is the [abelianization property of the commutator subgroup](https://math.berkeley.edu/~gbergman/245/3.4.pdf). Padding is why the full width need not be due on a short batch. The proof assumes unrestricted signed submissions. A bounded or partially ordered workload must use its actual $P_h$.

**Geometry from the bill.** The $K$-orbits are preserved as a partition by all of $G$. The old cycle acts transitively on them. If their common size is $m$, their number is $g=n/m$ and they are precisely the residue classes modulo $g$ around the old ring. Indeed the orbit of the block containing zero under $S$ has period $g$. All calls act on this quotient by commuting shifts. In particular, for one addition and full diameter $D$,

$$
m\le |K|\le 2^{B(G)},\qquad
\frac{n}{2^{B(G)}}\le g\le 2D^2+2D+1 .
$$

The last inequality counts signed uses of two calls in $D$ hops. Thus a small receipt leaves a large commuting quotient, even if the full operations fail to commute. Every nonzero commutator displacement is a multiple of $g$ old steps. A visible displacement of at most $\delta$ old hops therefore requires at least $\lceil\log_2(n/\delta)\rceil$ bits. A short shift in the old metric and a low information cost are very different conditions.

## 3. A central discrepancy measures signed area

Put $Z=FSF^{-1}S^{-1}$, composing rightmost first. Suppose $Z$ commutes with both calls. Since $Z$ commutes with the cycle, $Z=S^c$. The commutator equation and centrality then give the complete classification

$$
F(x)=(1+c)x+v\bmod n,\qquad c^2\equiv0\pmod n.
$$

Indeed $F(x+1)=F(x)+1+c$, and $F(x+c)=F(x)+c$ requires $c^2=0$. Conversely these equations suffice and $1-c$ inverts the multiplier. With $q=n/\gcd(n,c)$, the order of $Z$ is $q$ and $q^2$ divides $n$. Here $K=\langle Z\rangle$ because imposing $Z=1$ makes the generators commute.

* A nonzero central displacement has shortest old representative at least $\sqrt n$, since its square is a nonzero multiple of $n$. On a square-free ring every central discrepancy vanishes. A literal one-step central error cannot persist on arbitrarily large transitive rings.
* A phase of **order two** can nevertheless cost one bit. The shift is then a half-turn in the old ring and a four-call loop in the enlarged service. A bounded old displacement can also be noncentral. For $F(x)=5x+2$ on the rings below, $Z=S^4$ but $F$ does not commute with $S^4$.
* With $i$ forward $F$ calls and $j$ forward $S$ calls, a word equals the count-sorted word times $Z$ to the number of crossings. Adjacent swaps take that count from zero to $ij$ one unit at a time. The exact fixed-batch width is $\lceil\log_2\min(q,ij+1)\rceil$.

In particular,

$$
F^i S^j F^{-i} S^{-j}=Z^{ij}.
$$

The projected loop on the $K$-orbits closes. Its endpoints upstairs differ by the signed rectangle area modulo $q$. Reversing orientation inverts the residual. This is a finite internal label transported around a discrete connection. A phase invisible to all authorized observations, including later uses, should be identified before pricing. We assume distinguishable labels here. There is no derivation of a quantum phase, a Euclidean metric or gravitational curvature.

A small phase *alphabet* also limits speed. Fixed $q$ leaves $D=\Omega(\sqrt{n/q})$. If only the **single-swap repair length** is bounded, a larger effect is possible. For $n=L^4$, take $c=L^2$ and $v=L$. Modulo $L^2$, two base-$L$ digits reach any target in at most $2(L-1)$ calls. Correct the remaining phase $La+b$ by rectangles of sides $(L,a)$ and $(1,b)$ for $0\le a,b<L$. Thus $D=\Theta(L)$, using the same quotient lower bound. The residual now costs $\lceil 2\log_2 L\rceil$ bits. These area effects are related to [growth in the discrete Heisenberg group](https://www.ias.edu/sites/default/files/math/wam/growth-notices.pdf). Quartic growth need not mean four independent spatial axes.

## 4. The same Law 2 comparison selects three different regimes

Retain the [earlier open rule](routing.md). A proposal adds $a$ reversible calls and reduces worst delivery from $D$ to $D'$. Each call costs one unit, even a self-inverse one. Reserve one reusable receipt register. If the generated group grows from $G$ to $H$, charge for its increased width. The cost and efficiency are

$$
C=a+\lambda[B(H)-B(G)],\qquad E=(D-D')/C .
$$

Here $\lambda\ge0$ prices one reserved bit relative to one installed call. The difference is nonnegative by subgroup inclusion. Require $E\ge\tau>0$, reject offers with a sufficient proper part at the original history, and prefer greatest efficiency among remaining offers. Keep ties and all installed calls. This charges a public command, regardless of wiring length, number of coincident links or decoder complexity. A per-wire tariff can give a different result.

**General limit at fixed positive relative price.** On a large ring every optimal early addition commutes, without requiring interchange as an admission test. At any inherited commuting stage with a fixed number $k$ of calls and the earlier optimal scaling, the [extension theorem](routing.md) supplies a commuting singleton of efficiency $D-o(D)$. It uses no order bits. A noncommuting proposal costs at least $1+\lambda$ and earns at most $D-1$. Any bundle costs at least two. Both lose for sufficiently large $n$. If the best singleton fails the threshold, no step qualifies. Otherwise all winners commute and induction continues. This recovers the earlier growing lattice neighborhoods for every fixed number of reached stages.

The conclusion uses a **ratio** comparison and a price bounded away from zero relative to a whole installed call. If a call costs proportionally to population while one receipt costs a fixed amount, that ratio need not stay positive in the limit. Also, ranking by net gain after subtracting costs would make a fixed bit charge easier to absorb as the absolute speed advantage grows.

### An all-permutation comparison on 1,228 sites

Set $\tau=32$. In the two experiments below the ring diameter is $n/2$. All single permutations, including irregular and order-sensitive ones, are admissible. No family is preselected.

**Reduction.** Take $n=4p$ with $p=307$ or $241$ prime. The following argument covers every $F$ with $|K|<p$.

1. The orbit size $m$ divides $4p$ and is below $p$, so divides four. The quotient argument of §2 implies that $F$ translates the residue modulo $p$ by some $a$.
2. Conjugation by $S^4$ permutes the elements of $K$ with order dividing $p$. There are too few elements for a $p$-cycle, so $S^4$ commutes with $K$. Write $FS^4F^{-1}=kS^4$ with $k\in K$. Raising to power $p$ gives $k^p=1$, hence $k=1$.
3. In coordinates modulo four and modulo $p$, the orbits of $S^4$ are exactly the four rows. Thus $F(i,j)=(\sigma(i),j+a)$ for a permutation $\sigma$ of four symbols. Conversely for such a call the derived group acts only on those four symbols. Its order is found by closing the row commutator under conjugation and multiplication.

This proves completeness of a search through just $24p$ low-storage calls. For everything else, $B\ge\lceil\log_2 p\rceil$ and $D'\ge6$. A four-neighbor graph can reach at most $1+4(1+3+9+27+81)=485$ sites in five steps. The [script](verify_order_replay.py) searches all four source rows, using translation symmetry in the other coordinate, and independently checks the minimizing examples by ordinary breadth-first search from every site.

| Derived order | Bits | Type | Best $D'$ on 964 | Best $D'$ on 1,228 |
|---:|---:|---|---:|---:|
| 1 | 0 | Commuting | 22 | 25 |
| 2 | 1 | Central half-turn | 16 | 18 |
| 12 | 4 | Noncentral | 12 | 13 |
| At least $p$ | At least 8 or 9 respectively | Noncentral | Between 6 and 9 | Between 6 and 10 |

An order-two normal subgroup is central. Larger central orders are impossible here by $q^2\mid4p$. The last row uses $F(x)=5x+2$ as an upper witness. Its commutator generates shifts by four, a normal subgroup of order $p$, and the quotient commutes. No assumption about expansion is needed.

At 1,228 sites the first three best efficiencies are exactly

$$
589,\qquad \frac{596}{1+\lambda},\qquad
\frac{601}{1+4\lambda}.
$$

The last row is bounded by $608/(1+9\lambda)$. Every multi-call offer has efficiency at most $613/2$, so no issue of bundle primeness is hidden. Winners are sufficient singletons. Comparing the fractions gives **exact boundaries for commutation and centrality**.

| Relative price | All winners |
|---|---|
| $\lambda>7/589$ | Commuting |
| $5/1783<\lambda<7/589$ | Central with one residual bit |
| $0\le\lambda<5/1783$ | Noncentral |

At the two boundaries the neighboring classes tie. In particular, the high-storage upper bound is strictly below the central score at $5/1783$ and falls faster thereafter. For $7/2977<\lambda<5/1783$ every winner has derived order 12. For $\lambda<3/2993$ even the explicit nine-bit example beats that class, so every winner needs at least nine bits. We do not resolve all changes of winner *within* the noncentral regime.

These are terminal results at the specified threshold. A winner must at least match 589, so its remaining diameter is at most 25. No further offer can clear 32. At 964 sites the one-bit class also wins at $\lambda=1/100$, with efficiency $466/1.01$ against 460, $470/1.04$ and at most $476/1.08$.

## 5. One-bit holonomy can win on arbitrarily large populations

For even $R\ge4$ put $N=2R^2-2R+2$, $n=2N$ and

$$
S(x)=x+1,\qquad F(x)=(1+N)x+R^2\bmod 2N.
$$

The commutator is the central half-turn $S^N$. Only the parity of crossings is needed for replay. **The diameter is exactly $R$**, the best possible with at most one extra bit. This includes $R=16,18$ in the preceding table.

**Projection.** Modulo $N$ the moves are shifts by $1,t=R^2$. Since $V_2(R-1)=N-1$, every one-bit call needs at least $R$ hops by §2. To show coverage, two relations of the projected moves are

$$
u=(R,R-1),\qquad v=(2-R,R+1).
$$

Indeed evaluating the signed counts at $1,t$ gives $RN/2$ and $(R+2)N/2$. In coordinates $U=x+y,V=x-y$ the relations are $(L,1),(3,-L)$ with $L=2R-1$. Subtract multiples of the second to make $|LV-U|\le(L^2+3)/2$, then of the first to make $|U|\le R-1$ without changing $LV-U$. Now $|V|\le R+1/L$, hence $|V|\le R$. Thus $|x|+|y|=\max(|U|,|V|)\le R$.

**Both lifts.** For a word with both generators, swapping one adjacent unlike pair toggles the sheet, also with negative signs. For a pure word of length one through $R-2$, bracket one letter with the other call and its inverse to toggle the sheet at cost two. The empty word can use the four-call commutator. The remaining long pure words have mixed alternatives within budget.

| Projected counts | Equivalent counts |
|---|---|
| $(R-1,0)$ | Subtract $u$ to get $(-1,1-R)$ |
| $(0,R-1)$ | Subtract $v$ to get $(R-2,-2)$ |
| $(0,R)$ | Subtract $v$ to get $(R-2,-1)$ |
| $(R,0)$ | Subtract $u$ to get $(0,1-R)$, then use the second case with signs reversed |

Negatives follow by reversing signs. Every starting site therefore reaches both lifts within $R$ hops.

**All-rivals price.** Let $\lambda=R/(3N-4R)$, of order $1/\sqrt n$. For a competing singleton of width $b$ and diameter $d$, the one-bit call wins strictly when

$$
R-d < (b-1)\frac{\lambda(N-R)}{1+\lambda}=(b-1)R/3.
$$

For $b=0,2,3$ the quotient bound gives $d\ge2^{(1-b)/2}R-O(1)$, sufficient in each case for large $R$. For $b\ge4$ use $d\ge1$. At $b=1$ the diameter bound already proved is sharp, and every such winner has central derived group. Bundles have at most half the original diameter in gain per unit. This proves one-bit selection at the first addition for arbitrarily large sizes, conditional on clearing the threshold. The fixed-price limit in §4 and this result use different scaling of the relative price.

## 6. Changing the replay client can turn 612 bits into one

Suppose the encoder knows the original site $x$ and only its actual endpoint will ever be requested. The free summary now includes $x$. For fixed counts all possible endpoints lie in a single $K$-orbit, of common size $m$. The same padded words used in §2 can realize that entire orbit. The exact uniform price falls to $\lceil\log_2 m\rceil$ bits. This is a different service from applying the realized operation to an arbitrary *later* input.

At $R=18$, $N=614$, perturb the one-bit winner at just one projected position.

$$
\widetilde F(x)=F(x)+N\,\mathbf 1_{x\equiv0\pmod N}\pmod {2N}.
$$

It is still a permutation and retains the same projected shifts. Its diameter is still 18 by all-source search. Its commutator flips the sheet at every projected position except two adjacent ones, hence is noncentral. All derived actions preserve each projected position, and all fibers have size two. The endpoint price is exactly one bit.

For full replay, identify independent sheet flips with binary vectors of length 614. Conjugating the commutator by the installed calls rotates its flip pattern. All rotations occur using $S$. The derived subgroup is the span of these rotations, since the normal closure of the single commutator makes the quotient commute. Each pattern has even parity on the even positions and separately on the odd positions. Differences of consecutive rotations flip exactly two positions two apart, generating both even-parity spaces. The rank is $614-2=612$. Thus this almost identical installation requires **612 bits** for a late, unspecified input. The script also computes the rank by elimination.

Under endpoint pricing at $\lambda=1/90$, this perturbation really ties the central winner. Orbit sizes divide 1,228. Size one is flat. Size two requires diameter at least 18. Size four requires diameter at least 12 by the volume bound on 307 sites and at least two bits, so its efficiency is at most $602/(1+2/90)<596/(1+1/90)$. Larger sizes require at least nine bits. The one-bit tariff can no longer distinguish central from noncentral actions.

## 7. A live correction deadline alone can select commutation

Remove the replay service and its price entirely. Suppose the following different right is binding.

* The two dispatchers can execute their signed calls immediately in any interleaving. Every submitted operation must really run on the same packet. Neither may hold the packet until a canonical ordering becomes possible. No reset, clone or correction before closing the batch is allowed.
* At closure, the packet is at $y=W(x)$ for the realized word $W$. It must now reach $T_h(x)$, where $T_h$ is the public count-sorted reference product. Give the controller both the actual location and the correct destination for free. There is no requirement to remember how it got there.
* Allow an ordered correction using the installed calls, with a uniform grace of at most $r$ additional hops. The deadline concerns the correction after both dispatchers finish. The original route comparison still scores fresh single-message latency.

**Exact correction theorem.** With $d$ the shortest-path distance in the installed graph, the minimum worst-case extra delay is

$$
L=\max_{y}\max_{z\in Ky} d(y,z).
$$

Indeed $T_h W^{-1}$ lies in $K$. A shortest path to the supplied target suffices. For necessity take the common padded histogram from §2. Its possible $W$ include all of $K$ and its reference $T_h$ lies in $K$. Hence the corrections $T_h W^{-1}$ range over all of $K$. For any $y$ choose $x=W^{-1}(y)$. Every pair in the maximum is an actual possible demand. Even perfect knowledge of the order cannot remove this physical routing cost.

If the controller is instead given only $y,h$ and a side message, the same proof requires at least $m$ different messages in the worst case. An index of the target within its orbit suffices when the encoder knows the target and current site. This is separate from the cost in hops.

### The threshold is exactly four extra hops

Require $L\le r$ as a condition on **new** routing installations, and compare qualifying offers by the old efficiency per call with no order fee. This is an optional expansion of a ring that already passes the test. A failure of a proposed expansion does not create an outstanding debt in the old history.

For one new call the graph has at most four neighbors per site. An orbit of size $m$ must fit inside a ball of radius $r$, so $m\le2\cdot3^r-1$. On 1,228 sites, for $r\le4$ this is less than 307. Since $m$ divides $4\cdot307$, it is at most four. The commuting quotient therefore has at least 307 sites.

**Up to three extra hops.** For a noncommuting proposal, take a correction between distinct members of the same orbit. Its projection is closed. At length at most three, a word with zero net counts of both generators is empty or a cancelling pair. A useful correction thus supplies a nonzero relation of length at most three on the commuting quotient. By the [slice bound](routing.md) this implies

$$
307\le g\le 3(2D'+1).
$$

Consequently $D'\ge51$. A commuting proposal reaches 25 with zero repair delay and strictly wins. This excludes even noncentral perturbations, without billing any bits.

**Four extra hops.** A commutator loop can close with zero signed counts and still change the destination. The [all-source check](verify_order_replay.py) gives the following witnesses. The coordinates are residues modulo four and modulo 307. A tuple lists the images of the four rows.

| New call | Ordinary diameter | Exact worst correction |
|---|---:|---:|
| $(i,j)\mapsto(i,j+85)$ | 25 | 0 |
| $F$ of §5 at $R=18$ | 18 | 4 |
| $(i,j)\mapsto(\sigma(i),j+21)$, $\sigma=(0,2,3,1)$ in image notation | 13 | 4 |
| $x\mapsto5x+2$ on the full ring | 10 | 9 |

At four hops every winner has diameter 12 or 13 by the quotient volume bound and the third witness. No commuting or central call can beat 18. The noncentral witness remains admissible at every larger grace. Bundles again lose and the winners terminate at $\tau=32$. Thus **all winners commute at grace zero through three and all are noncentral from four onward**. The one-bit phase wins under the replay tariff of §4. It loses under this pure delay comparison because the four-row noncentral call can recover just as quickly.

The mechanism extends beyond these numbers. With grace at most three, a nontrivial orbit implies a short relation and $D'=\Omega(n)$, whereas the best commuting call reaches $O(\sqrt n)$. At grace four, the family in §5 strictly beats every commuting call for large even $R$. The loop realizing the half-turn costs four steps, independent of the number of crossings. This proves sharpness across unbounded populations. It does not require that every population have such a winner.

## 8. What remains a physical question

The extra resource buys faithful replay after an order becomes private. It does not itself prevent a message from taking a wrong route. The ordinary routing benchmark allows a specified sequence. The replay experiment independently allows any order and charges the resulting record. Erasing the record after a successful delivery, requiring an exact trace forever, and correcting an in-flight delivery are three different contracts.

A central winning call gives a commuting base with a measurable return action in a fiber. The rectangle law is the operational content of the curvature analogy. The commuting case gives the earlier local lattice in a hop metric. Neither case selects the physical number of space dimensions, a continuum, or gravitational dynamics. No requirement that independent commitments must support late replay has been derived from the two laws.

**Next test.** Relax the immediate-execution assumption. Let the dispatchers buffer or acknowledge a call for a bounded time, and charge that delay against the same delivery deadline. Compare the smallest worst-case cost of waiting with the four-hop repair cost. A protocol that can always serialize cheaply would remove the live reason to select commutation.

## Verification boundary

[OrderReplay.agda](../../proofs/agda/RecordGeometry/OrderReplay.agda) proves the collision test for arbitrary summaries and separating observations. For positive two-letter words it proves the counts-only equivalence, crossing normal form and rectangle identity. The signed padding, cardinality bounds, geometric constructions and all-rivals price arguments are analytic. [verify_order_replay.py](verify_order_replay.py) checks common-count saturation for all 24 second permutations on four sites, central word counts, the diameter family through $R=20$, both finite price comparisons, the perturbed operator, its rank and the four live correction distances.

~~~powershell
python verification/paper2_geometry_origin/verify_order_replay.py
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/OrderReplay.agda
~~~
