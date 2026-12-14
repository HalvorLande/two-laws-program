# Does an unbeaten continuation put public records in equilibrium?

**No.** A choice can be unbeatable when it is made and still leave a profitable exchange afterwards. Even one uniquely eligible choice at each step can sustain a current. Exact conservation, reversibility of the available moves, connectedness and a lasting record of every decision do not close this gap.

There is a positive result for **independent public commitments**. Suppose each successful extension must support one more binary question for every previously supported answer. Preserve every old answer exactly. If agents can route through private intermediate states, if a complete extension is worth its price whenever it fits, and if they keep going until no extension is possible, then **every** maximal code on the energy shell studied below has Gibbs statistics at a uniformly selected cell under uniform counting of answers. The error vanishes as the number of cells increases. There is no entropy reward in the comparison. A restriction to a single transfer before publication defeats this conclusion.

At 192 cells, starting with precisely the same stored word, one admissible sequence jams at **14** bits. Other elementary choices support at least **128** bits. Allowing private routes supports **350**. Uniform counting in an explicit 350-bit code gives total variation distance 0.00154 from Gibbs for a random cell but 0.21944 for the first cell. A particular history can keep using the original highly atypical answer throughout.

This is a result about storage, access and sampling. The [proposed gravitational application](einstein.md) needs a reason why the physical boundary is described by the resulting reference distribution.

## 1. Why a winner can leave an improving exchange available

[Paper 0](../../papers/foundations_reality.tex) evaluates every rival at the same history $H$. An admissible offer must discharge the obligation in force, or open a positive capability worth its upkeep. It must have no sufficient proper component. Among these candidates nothing may strictly outrank the chosen offer. Integration retains what happened. The principle gives no probability over tied winners or assurance that another event occurs.

There are four different questions.

| Question | Test |
|---|---|
| Was this act eligible? | No qualifying competitor at its predecessor strictly outranks it |
| Has a projected population stopped changing? | Its distribution $p$ satisfies $pP=p$ for a specified transition kernel |
| Is there detailed balance? | Every directed flux $p_iP_{ij}$ equals its reverse |
| Is the entropy stationary at fixed mean energy? | $dH_p(v)=0$ for every allowed redistribution $v$ with zero total mass and zero energy change |

Here $H(p)=-\sum_i p_i\ln p_i$ denotes Shannon entropy, distinct from a history $H$. A positive law on finitely many levels obeys the last condition for the **full** space of such variations exactly when $p_i\propto e^{-\beta E_i}$. This follows by taking the orthogonal complement of the two linear constraints, as derived in [§8 of the earlier investigation](einstein.md). A conserved exact total on a finite composite system gives a different condition from a prescribed mean energy on one subsystem.

### Two additional conditions make the inference valid

Let $s_x$ be the outcome of proposal $x$ and fix an independent test of improvement on outcomes. Suppose that, for every candidate $x$,

1. every improving exchange from $s_x$ to $z$ has a **candidate at the original history** producing $z$, including passage through the primeness test, and
2. among candidates, better outcomes in this test **strictly outrank** worse ones.

Then no eligible outcome admits an improving exchange. An improvement would give a candidate by the first premise and a defeating rival by the second. [Exchange.agda](../../proofs/agda/RecordGeometry/Exchange.agda) proves this implication in **Selection.Variation.equilibrium**. It supplies neither premise for free.

If the improvement test is increasing entropy, small moves of both signs span the fixed-energy tangent space, and the population is interior, this gives the stationary variation and therefore Gibbs. The choice of increasing entropy needs justification. A service charged by the number of bits required for lossless compression can prefer **lower** entropy.

### A unique winner circulates indefinitely

**Ring** in the same Agda file has one excitation on three registers. At each activation a prior obligation requires handing it on. Both orientations are allowed and invertible. The public protocol prices one receipt in the forward direction and requires a second countersignature in reverse. Passing with a spare copy is sufficient and fails primeness because passing alone suffices. This audit cost is a specified asymmetric commitment that travels with a relabeling.

**Ring.unique-step**, **current**, **period** and **trail** prove that every actualized step must go forward, that the holder returns after three steps, and that the full history never returns after those steps. **no-descent** excludes any transitive strict improvement on the three holders along every selected move. The examples **no-lift** and **misaligned** separate the two premises above. Returning to the original holder after passing would not have discharged the original duty. In a different comparison a candidate reaching a desired holder exists but loses on cost.

The excitation energy is exactly conserved. The audit log, clock and orientation protocol are external resources. This example is not a claim about a thermally isolated apparatus. Under an additional stochastic protocol giving forward moves probability $3/4$ and reverse moves $1/4$ at every site, all six arcs operate. The uniform population is stationary with signed current $1/6$ per edge per event. Even a stationary Gibbs law on degenerate levels need not imply detailed balance.

## 2. Without directional fees, the clock still matters

Put three energy units into two distinguishable four-level cells. State $i$ is $(i,3-i)$ for $0\le i\le 3$. A receipt requires a transfer of either one or two units. Every move has its inverse. The graph is connected, with degrees $(2,3,3,2)$. The register exposes each allowed reassignment as one atomic action. A two-unit transfer changes the register in one write. It contains no separately executable one-unit receipt. Bundles of two writes fail primeness. All elementary transfers meet the same duty at equal cost.

* If we also rank by the number of immediately available next transfers, the winning moves enter $\{1,2\}$ and alternate there. From a central state the unique highest-degree destination is the other central state.
* If all elementary offers tie and we sample the available neighbors uniformly, the stationary law **per accepted exchange** is $(2,3,3,2)/10$. This chain has detailed balance because both orientations of every link carry flux $1/10$. The one-cell population is non-Gibbs since $p_1^2\ne p_0p_2$.
* Give every oriented link the same attempt rate instead. At each state the next destination is still uniform over its neighbors. The mean dwell is inversely proportional to degree, and **equal-time sampling** gives $(1,1,1,1)/4$.

In general the unbiased neighbor walk on a finite connected undirected graph has stationary weights proportional to degree, as follows by equating the two edge fluxes. See [Aldous and Fill on reversible walks](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch3.S2.html). With mean dwell $\tau_i$ the long-run occupation weights are proportional to $d_i\tau_i$, since each visit contributes that much time on average. Setting $\tau_i$ proportional to $p_i/d_i$ realizes any positive target occupancy without changing the accepted sequence law. [exchange_selection.py](exchange_selection.py) checks both clocks, all 24 presentations, and 625 choices of dwell weights. Null clock ticks are not extra actualizations.

## 3. Even exact statistical invariance under every swap can miss Gibbs

Strengthen permission to perform an exchange to **preservation of probabilities** by each equal-energy swap. Consider independent identical positive records of law $p$. Comparing two ordered words gives an integer count difference $z$. At most $k$ copies can test precisely the relations

$$
 \sum_i z_i=0,\qquad \sum_i E_i z_i=0,\qquad \sum_i \max(z_i,0)\le k.
$$

The first two conditions assert equal length and total energy. Place the positive and negative entries on opposite words and pad both with the same labels to prove sufficiency. Invariance of the product probabilities is exactly $z\cdot\log p=0$ on these relations. Consequently exact exchanges force Gibbs for every positive product law **if and only if** the real span of the tested relations fills the fixed-energy tangent space. If the span is smaller, exponentiate and normalize a vector orthogonal to it but outside the span of the constant and energy vectors.

For levels $(0,1,a/b)$ in lowest terms with $a>b>0$, the primitive relation is $(a-b,-a,b)$. The first effective test takes $a$ copies. For $(0,1,\sqrt 2)$ the only integer relation is zero at every arity. Exact energy preservation fixes both nonzero occupation counts separately. Even complete availability of all such swaps leaves $p=(6,3,2)/11$ unconstrained and non-Gibbs.

**What extra continuity would suffice?** Suppose there exist a fixed energy tolerance $\delta>0$ and a finite constant $C$ such that any two equal-length words $x,y$ with energy mismatch below $\delta$ obey

$$
 |\ln P(x)-\ln P(y)|\le C
$$

uniformly in the number of copies. This is equivalent to a Gibbs product law on a finite spectrum. To see the nontrivial direction, normalize two distinct levels to $0,1$ using the lowest two distinct energies. For a further level $\alpha$, choose arbitrarily large $b$ and integers $a$ with $|b\alpha-a|<\delta$ in the rescaled units. Partition the fractional parts of $j\alpha$ into bins narrower than $\delta$ and subtract widely separated indices in a recurring bin. Comparing $a$ unit entries to $b$ high entries with zero padding gives

$$
 |a\ln(p_1/p_0)-b\ln(p_\alpha/p_0)|\le C.
$$

Divide by $b$ and take the limit. Equal-energy degeneracies have equal probabilities by repeating their comparison. Conversely any Gibbs product gives $C=|\beta|\delta$. A single fully degenerate spectrum gives uniform weights by the same repetition argument.

[exchange_resonance.py](exchange_resonance.py) checks 101 rational spectra and the irrational example. At 577 copies a pair of words has energy mismatch below $1/577$ but probability ratio greater than $2^{69}$. Remarkably, this law still satisfies $|P(x)-P(y)|\le |E(x)-E(y)|$ for all lengths. At length $n$ any nonzero difference $a+b\sqrt2$ has magnitude at least $1/[(1+\sqrt2)n]$ by the integer conjugate product. For $n\ge4$ the largest word probability $(6/11)^n$ is smaller, and the script checks shorter words exactly.

Bounded **relative** distortion is therefore substantive. It requires an interpretation for comparisons beyond exact resonance and does not fix a temperature sign. The stronger demand that no work be extractable by cyclic operations on any number of copies belongs to [complete passivity](https://arxiv.org/abs/1412.5485). A swap lowering the system's mean energy needs a work account. It is outside the exact equal-energy moves studied here.

## 4. Independent public questions can select Gibbs statistics by filling a finite store

There is a route that avoids putting entropy in the preference order. It asks how many independently answerable questions can be kept available. The distinction between **having the right to ask** and **which answer occurs** is essential.

### One additional right requires many assignments

Take $n$ labeled cells with levels $0,1,2,3$. Keep total energy exactly $n$. The feasible words form the finite set

$$
 S_n=\{x\in\{0,1,2,3\}^n:\sum_i x_i=n\},\qquad
 M_n=|S_n|=\left[z^n\right]\,(1+z+z^2+z^3)^n .
$$

One elementary operation transfers one unit from any nonempty cell to any distinct cell with room. Donors and receivers need no spatial coordinates. Controls, the decoder and the archive are outside this energy account.

At stage $k$, all $2^k$ joint answers to $k$ independent binary questions have distinct realizations, given by an injection $c:\{0,1\}^k\to S_n$. Add one question by extending $c$ to $c'$ with

$$
 c'(b,0)=c(b),\qquad c'(b,1)=y_b,\quad
 y_b\notin \operatorname{im}c,\qquad y_b\ne y_{b'}\text{ for }b\ne b'.
$$

The zero branch preserves each committed word literally. Prior decodings remain binding and new words can be decoded to their old prefix. Unissued words are uncommitted. Only one joint answer need be physically present at a time.

Here are the rules of this particular implementation of [Paper 0](../../papers/foundations_reality.tex).

* The open service gains one independently exercisable binary question. A partial table that omits even one existing answer opens no such right. No other service is being offered.
* A proposed implementation must be executable and meet the chosen cost threshold. In the positive test this threshold admits a complete routed extension whenever one fits. We examine restrictive prices below.
* A minimal full extension is prime because a proper subtable misses an old input. Bundling a second sufficient question fails primeness. Components here are public services judged at the original history. An internal transfer is not itself a new service.
* Compare complete proposals at equal gain by their burdens. The arithmetic results about **every maximal run** need no rule for breaking ties. They assume the process continues when eligible work remains and that qualifying finite choices have an unbeaten candidate.

These are additional commitments. In particular, if each extra individual word were already an independent gain, the table could fail primeness. Counting every new word as an answer is a different experiment, discussed below.

### Private routing gives an exact stopping point

Assume that an activation can use a finite sequence of transfers in a private working state before it publishes the result. Each elementary transfer is reversible. Any $x,y$ in the shell are connected by matching cell surpluses to deficits. This costs $\tfrac12\|x-y\|_1\le n$ transfers and never leaves the shell.

**Capacity theorem.** Every maximal run under these routing and sufficiency assumptions ends at

$$
 k_*=\lfloor\log_2 M_n\rfloor.
$$

Indeed, whenever $M_n-2^k\ge 2^k$, each old answer can be paired with a different unused word and the corresponding route executed on demand. The pairs define disjoint transpositions on the shell. If the inequality fails even an arbitrary code cannot add the required independent bit. The stopping point follows from the right to all combinations, finite capacity and continued service. The law does not select a particular code.

**An executable witness.** [exchange_capacity.py](exchange_capacity.py) stores suffix counts $C(j,s)=\sum_{a=0}^3 C(j-1,s-a)$ with $C(0,0)=1$ and impossible entries zero. Rank shell words in descending lexicographic order in a specified public order of the cells. Selecting an answer of index $r<2^k$ keeps $r$ for zero and uses $r+2^k$ for one. Toggling that bit is an involution on the first $2^{k+1}$ words and fixes the rest. Unranking by subtraction and matching surpluses to deficits recovers an actual path. This uses $O(n^2)$ counters of $O(n)$ bits each instead of an exponential list. The proof for arbitrary codes assumes admissible implementation of their pairings. This explicit economical implementation only requires the nested rank codes.

The program checks every word and bit through $n=8$. At $n=192$ it tests selected old answers at all 350 bit depths. The longest sampled route takes 143 transfers. The guaranteed bound is 192. The decoder respects relabeling when the public order is transported along with the cells. The physical choice of that order can single out particular cells.

### What the price and the history can change

A threshold that accepts only one elementary transfer is examined in §5. A different restriction charges $c>0$ per fresh table entry for one new question worth $v>0$. Then step $k\to k+1$ requires $c2^k\le v$. With routing allowed, the run from zero questions stops at

$$
 \min\{ k_*,\ \max(0,1+\lfloor\log_2(v/c)\rfloor)\}.
$$

At fixed $v/c$ this stays bounded as the number of cells grows. A reusable decoder and a literal table do not incur the same cost. The rank construction gives a resource bound, with no assumption that it meets every client's tariff.

The treatment of unissued words also matters. If an existing one-bit service already assigns **every** word a binding old answer, with just one word decoding to zero, no second independent bit can be supported without revising old decodings. The singleton branch cannot split. Preservation of earlier rights is doing real work in both directions.

## 5. A one-transfer limit lets locally unbeaten choices stop early

Require $y_b$ to be an immediate neighbor of $c(b)$. Within this model every complete one-hop assignment costs the same, and the one-bit service exhausts the gain being compared. A full extension exists exactly when all current words can be matched to distinct unused neighbors. By [Hall's matching criterion](https://math.mit.edu/~goemans/18453S17/matching-notes.pdf), every subset of rows must collectively have at least as many fresh neighbors as its size.

### Two histories that agree on the first choice

At $n=3$ there are ten words. Start with $210$, and first add $111$.

| Next assignments in old-row order | Consequence |
|---|---|
| $210\mapsto300,\ 111\mapsto120$ | The four old answers all have exits, but $210$ and $300$ now both have only $201$ free. Two bits are terminal. |
| $210\mapsto120,\ 111\mapsto012$ | In order $210,111,120,012$ add $201,021,030,003$. Three bits fit, the maximum. |

The script exhausts all matching histories after the common first step. Two terminate at two bits and 68 at three. These are counts of possible histories, with no asserted probability of selecting them.

### The gap grows from logarithmic to linear

Let $n=3m$ for a power of two $m\ge16$. Start with $x$ containing $m$ threes followed by $2m$ zeros. The **earliest possible terminal depth** over the one-transfer histories from this start is exactly

$$
 k_{\rm early}=2\log_2m+2.
$$

The same start admits at least $2m$ independent questions under the same one-transfer tariff.

**Construction of the early halt.** The $d=2m^2$ neighbors $v_{ij}$ of $x$ move one unit from donor $i$ to receiver $j$. Two distinct neighbors in a common row or column are adjacent to each other. Index this rectangle by binary row and column labels, replacing $v_{00}$ by the original $x$. Starting at that corner, activate one coordinate bit at a time. Every matched pair shares a row or column or touches $x$, so these are legal one-transfer doublings. After $\log_2 d$ questions, add $v_{00}$ as the partner of $x$. For every other $v_{ij}$ transfer a second unit from $i$ to $j$. Those additional partners are all fresh and distinct. Now all of $x$'s neighbors are occupied. The next question fails even though almost all shell words remain unused.

**Why no earlier halt is possible.** If a word contains $a$ ones and $b$ twos, its degree is

$$
 [m+(2a+b)/3]\,[2m+(a+2b)/3]-a-b\ \ge\ d .
$$

Count possible donors times possible receivers and exclude self-transfers. Two distinct closed neighborhoods intersect in at most $2n$ words. At distance one a shared third word must use the same donor or the same receiver relative to the first word. At distance two there are at most four ways to pair a first donor and receiver on a shortest path. Beyond two there is no common neighbor.

Take any installed set of size $s\le d$ and a nonempty subset of $t$ of its rows. For $t=1$ the closed neighborhood contains at least $d+1$ words. For $t=2$ their union contains at least $2(d+1)-2n$. For $t\ge3$ use any three rows to get at least $3(d+1)-6n$. These are at least $s+t$ in their respective cases because $d\ge6n$. Removing the $s$ installed words still leaves at least $t$ choices. Hall's criterion therefore guarantees a doubling through size $d$, and the construction shows that the next doubled size $2d$ can be terminal.

**A long run.** Regroup the same initial word as $m$ disjoint triples $300$. For each triple add $210$, then give $300,210$ the partners $201,120$. Apply each local extension to every existing global answer. The disjoint product gives $4^m$ answers using one transfer per row per new bit.

| Cells | Early terminal bits | Achievable product bits | Routed maximum bits |
|---:|---:|---:|---:|
| 48 | 10 | 32 | 84 |
| 96 | 12 | 64 | 173 |
| 192 | 14 | 128 | 350 |

Every word at the early halt differs from the initial word by at most two transfers. Its histogram therefore tends to $(2/3,0,0,1/3)$ in the order $0,1,2,3$, even though its mean energy is one. This remains true under **any** probability law on the installed answers. A maximal collection of independently exercisable commitments can thus be macroscopically nonthermal.

## 6. What saturation actually implies for the entropy variation

Let $\pi_i=r^i/Z$ with $Z=1+r+r^2+r^3$. The equation for mean energy one is $2r^3+r^2=1$. Its positive root gives inverse temperature $\beta=-\ln r$ and

$$
 \pi\simeq(0.421351,\ 0.276953,\ 0.182041,\ 0.119655).
$$

We introduce $\pi$ as a comparison distribution after solving the eligibility problem. The service and the decoder never use it.

### The entropy shortfall is an exact accounting identity

Every word on the shell has the same product weight $\pi^{\otimes n}(x)=r^n/Z^n=\exp[-nH(\pi)]$. For **any** law $Q$ on an installed code of $k$ bits let $h=H(Q)$ in nats. Then

$$
 \begin{aligned}
 B:=D_{\rm KL}(Q\Vert\pi^{\otimes n})
 &=nH(\pi)-h\\
 &=\underbrace{-\ln\pi^{\otimes n}(S_n)}_{\text{exact total energy}}
 +\underbrace{\ln M_n-k\ln 2}_{\text{unused capacity}}
 +\underbrace{k\ln2-h}_{\text{uneven use}} .
 \end{aligned}
$$

All three terms are nonnegative. The identity separates a constraint on energy, a constraint on what can be installed, and a constraint on what is actually used. Law 2 can act on the middle term through the specified service. It gives no general control of the last term.

For this shell the first term is $O(\log n)$. Round $n\pi_2,n\pi_3$ to nearby integers $a_2,a_3$ and set $a_1=n-2a_2-3a_3$ and $a_0=a_2+2a_3$. For all sufficiently large $n$ these are positive, have the exact prescribed mass and energy, and $q_i=a_i/n$ differs from $\pi_i$ by $O(1/n)$. The [multinomial type bound](https://home.ttic.edu/~madhurt/courses/infotheory2021/l7.pdf) gives shell probability at least $(n+1)^{-4}\exp[-nD(q\Vert\pi)]$. Indeed the type $q$ is a mode under its own draw probabilities, there are at most $(n+1)^4$ types, and changing the measure to $\pi$ multiplies its probability by $\exp[-nD(q\Vert\pi)]$. Taylor expansion gives $nD(q\Vert\pi)=O(1/n)$. This rounding proof uses the specified spectrum. Exact irrational energies can invalidate it, as in §3.

At the routed maximum the middle term is less than $\ln2$. Uniform counting over all possible answers makes the last term zero. More generally both losses may be sublinear in $n$. In these cases $B=o(n)$.

### The random cell approaches Gibbs, regardless of the selected code

Let $Q_j$ be the marginal at cell $j$ and $\bar p=n^{-1}\sum_j Q_j$. Expanding relative entropy gives

$$
 B=\sum_j D(Q_j\Vert\pi)+D(Q\Vert\textstyle\bigotimes_j Q_j)
 \ \ge\ n D(\bar p\Vert\pi).
$$

Thus the mean of the squared single-cell total variation distances is at most $B/(2n)$ by Pinsker's inequality. The fraction of cells at distance at least $\epsilon$ is at most $B/(2n\epsilon^2)$. Grouping the cells into any partition of fixed-size disjoint blocks gives the same argument for a typical block and the corresponding Gibbs product. This need not control one specifically chosen cell or correlations over the entire store.

There is also a deterministic counting statement. Write $\hat p_x$ for the histogram of a word. At most $(n+1)^4 e^{n(H(\pi)-a)}$ words can have $D(\hat p_x\Vert\pi)\ge a$, since each such type has entropy at most $H(\pi)-a$ at the same mean energy. Divide by the number of installed answers. At routed saturation the fraction with any fixed positive deviation vanishes exponentially, irrespective of the order or tie choices used in building the code. A history can still use one of those exceptional words every time.

**Returning to the earlier derivative.** Set $\epsilon_n=\sqrt{B/(2n)}$ and $\pi_{\min}=\min_i\pi_i$. When $\epsilon_n<\pi_{\min}$ and $\sum_i v_i=0$,

$$
 \left|dH_{\bar p}(v)-\beta\sum_i E_i v_i\right|
 =\left|\sum_i v_i\ln(\bar p_i/\pi_i)\right|
 \le -\ln(1-\epsilon_n/\pi_{\min})\,\|v\|_1.
$$

The bound uses $|\bar p_i-\pi_i|\le\epsilon_n$. Thus the desired entropy derivative on fixed-energy variations tends to zero for the mean marginal. This is a concrete conditional route to the first-order premise of [the earlier calculation](einstein.md). There is no assumption that every microscopic exchange is a term in a smooth variation of a realized history.

### The choice of observer remains visible

At $n=192$ the code can count the first $2^{350}$ words exactly without enumerating them. A prefix decomposes into complete suffix blocks, and the suffix counts give every first-cell and average-cell frequency. The reported decimal distances are calculated from exact integer counts and the numerical root defining $\pi$.

| Protocol at 192 cells | Total variation from $\pi$ |
|---|---:|
| Uniform over the whole energy shell, one cell | 0.001050 |
| Uniform over the 350-bit rank code, random cell | 0.001542 |
| Same code and answer law, first cell | 0.219439 |
| Uniform over the early terminal code, random cell | 0.44858 |

The full code has $B/n\simeq 0.020357$ nats. The first cell is exceptional because the installed table uses a distinguished ordering. Invariance under a transitive cell symmetry of the **actual population** would give every cell the mean marginal. Covariance of the proposal rule under relabeling does not guarantee this stronger symmetry after integration.

### The local discrepancy persists at arbitrarily large sizes

For the descending rank code, let $p_{n,i}$ be the first-cell probabilities under the **whole** shell and $q_{n,i}$ those under the first $2^{k_*}$ words. Let $\alpha_n=2^{k_*}/M_n$ be the fraction retained. The full shell is invariant under permuting sites, so the preceding bound gives $p_{n,i}\to\pi_i$ for every site. Fixing the first cell of an $(n+1)$-cell word to one leaves exactly the $n$-cell shell. Hence

$$
 \frac{M_{n+1}}{M_n}=\frac1{p_{n+1,1}}\longrightarrow\frac1{\pi_1}\simeq3.611 .
$$

For all sufficiently large $n$, at least one of $\alpha_n,\alpha_{n+1}$ is at most $0.92$. Otherwise $(M_{n+1}/M_n)(\alpha_{n+1}/\alpha_n)$ would lie strictly between 2 and 4, although it must be an integer power of two. The limiting inequalities are strict, as can also be checked by bracketing $r$ between 0.657 and 0.658.

For those sizes with $\alpha_n\le0.92$, the zero block comes last, so

$$
 q_{n,0}=\max\{0,(p_{n,0}+\alpha_n-1)/\alpha_n\}.
$$

The limiting lower bound on the first-cell total variation distance from $\pi$ along these sizes is at least $(1-\pi_0)(1/0.92-1)>0.05$. The difference can affect exactly the variation needed for gravity. If $q_{n,0}>0$, all higher blocks are retained. In the direction $v=(1,-2,1,0)$, which preserves mass and energy,

$$
 dH_{q_n}(v)=\ln\frac{p_{n,1}^2}{(p_{n,0}+\alpha_n-1)p_{n,2}} .
$$

Its limiting lower bound is $\ln[\pi_0/(\pi_0-0.08)]>0.21$, using $\pi_1^2=\pi_0\pi_2$. If $q_{n,0}=0$, the inward derivative is unbounded. For large $n$ the retained fraction exceeds the mass of levels 2 and 3 together, so there is always some level 1 mass for this perturbation.

The finite sweep finds 299 sizes with $\alpha_n\le0.92$ between 48 and 384. On every one, exact integers certify a first-cell zero-level discrepancy greater than 0.05 relative to the **full shell**. The proof above separately establishes the asymptotic result relative to Gibbs. Both the complete code and its uniform use were granted. The derivative here tests a hypothetical local variation, not a claim that a particular protected code permits every population change.

### A different client yields a deterministic census

Suppose instead that a single fresh *alternative* counts as a new public service, and every previously issued word remains available as a starting point for the next one-step transfer. Only the new endpoint has to be unissued. Then every maximal run covers the entire connected shell. Any proper nonempty collection has an edge to its complement along a path out. If such a step always clears the tariff and work continues, a fresh single endpoint is sufficient and prime. More are redundant.

Counting each first registration once, including the seed, now gives the uniform shell **exactly** for every completed history. If the seed is omitted the discrepancy in total variation is $1/M_n$. No stochastic tie-breaking is needed. This census takes exponentially many registrations and measures the frequency of first registrations. It says nothing about the dwell times or later uses of those records. The proof fails if old words remain recorded but cannot serve as starting points. It also fails for the independent-question contract of §5. Thus the precise public promise decides which version of equilibrium is available.

## 7. What remains to be derived for gravity

The strongest positive conclusion here is Gibbs behavior for a particular way of counting a nearly saturated set of accessible answers. There is no derivation of thermalization of a time-evolving isolated system. In particular, there is no derivation of a quantum vacuum, the modular weight $(\ell^2-r^2)/(2\ell)$ of the small-ball energy integral, or fixed-volume stationarity of geometry plus matter.

The distinction is consequential. At fixed mean energy, a letter chosen uniformly from a large realized store can have an almost stationary entropy derivative while a specified physical location sees a persistent bias. In a gravitational argument one must justify which operation the boundary observer actually performs, the scale at which sampling takes place, and the size of any error relative to the order-$\ell^4$ area signal.

**Follow-up.** [Do independent local commitments favor Gibbs?](local_equilibrium.md) compares two 350-bit codes with the same inherited answers, equal local mean energy and matching repair costs, then tests whether spontaneous exchanges remove the remaining bias. The answer depends on whether the promise protects a particular answer or the population of physical levels.

[Commands to reproduce all checks](README.md) · [Safe Cubical Agda proof](../../proofs/agda/RecordGeometry/Exchange.agda) · [Ring and clock tests](exchange_selection.py) · [Energy resonances](exchange_resonance.py) · [Matching, capacity and code](exchange_capacity.py)
