# Can independent parts stay consistent without ordinary space?

18 December 2026 · [Geometry investigation](README.md) · [Return theorem](return_cost.md) · [Executable model](verify_internal.py)

**Answer for a specified interpretation of internal realization.** Every contingent read, transfer, comparison, update and installation can be performed by finite local machinery, with bounded work per entry. New, independently variable sites can keep joining a single connected system. Their overlapping records can agree under every legal ordering of their actions. A disturbance can reach every other site. These properties still allow **exponential** growth in the number of sites within a given travel time. No fixed finite power of that time bounds the growth.

The positive result concerns a stronger demand. When independent trips have the same net instructions, how much travel can be required to reunite their endpoints? [Sublinear return cost](return_cost.md) forces an integer dimension of growth for reversible calls under the hypotheses there. It leaves open why that service would be owed.

## 1. Charging the original flat history

The [flat history](../../proofs/agda/Wall1/Independence.md) has a writer and two moving heads. Its price counts bounded head motion and simultaneous access to the exposed bits. [Paper 0](../../papers/foundations_reality.tex) distinguishes compatibility at a boundary, grounds for selection and causal access. The first two allow this tariff. The third motivates a new test.

Give the writer a fresh independent bit at each successive site of a line, one site per write. Start from the empty history. At every reset length $n=2^k-1$ with $k\ge1$, the audit cursor is at the tip. For the next $n$ writes, the complete legal announcements **at the advancing writer** must disclose

$$
 b_n,b_{n-1},\ldots,b_1.
$$

The next reset has length $2n+1$. This follows by iterating the existing cursor rule. Taking all the later free choices to be zero suffices for a lower bound.

**Transport theorem.** Through the first $2n$ writes the line implementation needs at least $n^2$ bits of aggregate link capacity, counting one bit over one link as one unit. Each link has a budget of binary slots independent of the particular source word. Allow coding, advance placement, interaction and arbitrary local memory. Charge every channel that can carry source information, including timing, delivery flags and any supposedly free proposal field. All initial data on the far side are independent of the source bits in question. A moving carrier also pays at each cut.

Split the line after site $j$ for $1\le j<2n$. The mark from $i$ has to appear at $2n+1-i$. Exactly $\min(j,2n-j)$ independent marks begin on the left and must be reportable on the right. Fix all other choices. Two assignments to these marks with the same transcript across the cut would give identical right-hand reports, a contradiction. Sum over the cuts.

$$
 1+2+\cdots+n+(n-1)+\cdots+1=n^2.
$$

The payload count for that sweep is tight. Forward each required bit along its interval, for $\sum_{i=1}^n (2n+1-2i)=n^2$ hops. This equality covers transported payload for the specified sweep. Discovery, control, answering earlier sweeps and meeting deadlines can cost more.

The same lower bound holds for **mean** work with adaptive, self-delimiting binary transcripts and uniformly random initial marks. Conditional on the other marks, the $2^m$ transcripts for an $m$-bit cut are distinct and prefix-free. The Kraft inequality and arithmetic-geometric mean give average length at least $m$. Sum expectations before taking a worst case. Summing unrelated per-cut worst cases would be unsafe.

With one unit of gain per write, even the cumulative ratio at these horizons is at most $2/n$. A fixed positive efficiency requirement fails eventually. This sharpens the [flat cost control](../../proofs/agda/Wall1/FlatStress.agda) by allowing advance preparation. The line, advancing output location and absence of unpriced channels are additional assumptions. The estimate need not hold if output may remain at the old site or if new links can be installed.

## 2. A growing system that pays for its communication

### Exactly what is supplied

Take one seed consisting of two adjacent finite registers, called lanes. A lane has four ordinary ports $a,a^{-1},b,b^{-1}$ and a fifth port to its twin. A local split can install a bounded number of new pairs and their connectors. This is a choice of constitutive rules. The founding judgments alone do not supply the seed, a port alphabet, an occurrence stream or a stock of fresh hardware. No infinite network is preinstalled. There is no rule for comparing arbitrary distant registers.

At the first firing in a pair install one daughter pair at each unused ordinary direction. At the seed there are four, elsewhere three since the inverse port already leads to the parent. Connect equal lanes across each such edge. The two ends of an ordinary link carry inverse labels. Installation takes place across the current twin connector, with a single local flag recording that it has occurred. Either lane can trigger it. Two simultaneous requests can be serialized locally in either order with the same result.

The labels used to describe the growing graph are reduced words followed by a lane bit. Traversing a letter cancels the last letter if it is its inverse, and appends it otherwise. Tuple names in the experiment are bookkeeping for the harness. A register operates on its five incident channels using no word, address, route table, global counter or global comparison.

### A finite implementation

Each undirected connector holds **two bits in total**, split between opposite first-in, first-out queues. A firing consumes one incoming bit from each connector and sends one result back along each. A twin connector begins with one zero for each end. A new parent–daughter connector begins with two zeros for the parent and none for the daughter. Newly created local ports can supply their initial zeros during the split.

A register with all required inputs can act. In particular, a daughter cannot act before receiving its first parent message. Each firing has a fresh mark $x$ in $\{0,1\}$. If the local running parity is $p$ and the five received bits are $m_i$, set

$$
 y=x\mathbin{\mathrm{XOR}}(m_1\mathbin{\mathrm{OR}}\cdots\mathbin{\mathrm{OR}}m_5),\qquad
 p'=p\mathbin{\mathrm{XOR}}x.
$$

Append the immutable seal $(p,x,y)$, send $y$ and keep $p'$. A proposed seal with the wrong prior parity or wrong result is rejected. Both choices of $x$ are available. The circuit inspects only its own state and incident queue heads.

An archive can be realized as a private chain whose new record is inserted at the attached end by subdividing one local edge. Old reads, if requested, walk that chain and pay per hop. No old lookup is needed to fire. Storage grows by one fixed-size record per firing. This version charges allocation and update, with passive retention between accesses. A stronger maintenance test appears below.

### Why the order works

**Local compatibility.** The two-slot invariant is preserved by every send and receive. When both ends can act, the queues hold one bit each. Either order reads the same old bits and leaves the two new bits in opposite queues. Nonadjacent firings with disjoint installations commute. If an existing partner is acting next to a first use, the shared installation occurs only once. Only already enabled actions are asserted to commute. Two alternative marks of the same firing exclude one another.

**No internal deadlock.** Assign each event a rank solely for the proof. A site at depth $d$ fires first at rank $d$, then at $d+1,\ldots$. Its required inputs at rank $t$ are exactly the neighboring outputs of rank $t-1$, with zero where the event does not yet exist. The two parent blanks cover the two ranks before the first child output is due. A twin needs one blank. FIFO order proves the formula inductively. At any finite stage, a missing event of least rank has all its inputs available. At a positive depth its parent has already created it. All finite ranks can therefore be completed, and every fair schedule completes each finite rank. Fairness is needed for this last universal claim. Neither law requires a particular tie to occur.

**Independent coexisting choices.** At any one rank all marks can vary independently. Holding the marks at each site fixed, the formula above gives the same records on every schedule that reaches those events. In particular, two sites can commit independently before either obtains the other's new result.

**Interaction.** Start with all marks zero. Change one mark at site $u$ and rank $t$. A site $v$ first sees a changed output at rank $t+d(u,v)$, where $d$ is shortest link length. Each next rank takes the union of the affected neighbors. Along a shortest route no required site is too young, since depth increases by at most one per hop. A backtrack prolongs a walk by two ranks. Bipartiteness excludes the other parity. This proves a two-way test of possible influence, including between different branches. Arbitrary background marks can mask a signal. The speed statement counts chains of dependencies and supplies no bound on wall time under an unfair schedule.

**The views have loops.** Every ordinary edge is part of a square with its twin. Removing any one edge from the completed graph leaves another route. Agreement is tested on overlapping causal records and message histories. A stronger promise of agreement after the loss of an entire region has yet to be imposed.

### What the laws test

Under the [Paper 0 eligibility scheme](../../papers/foundations_reality.tex) take the public use to be a permanent new local report and the commitment to honor the existing channels and records. Old registers retain their seals, the finite gate implements the promised update, shared messages are consistent, and renaming sites together with their ports preserves the rule. No outstanding repair is required in a reachable state.

Every valid fresh mark adds one independently variable report even conditional on all earlier seals. The new field cannot be predicted from them. It also changes which later seals are legal. With all later marks held fixed the local parities of the two alternatives stay different forever, whatever the incoming traffic. The immutable reports distinguish multiple flips even when their running parities cancel.

Use all finite sequences of proposed firings as rivals and assess executable prefixes at the same state. Credit a newly opened report at its particular event once. Price each local action by its implemented work. A single firing reads and sends five bits, evaluates a fixed Boolean circuit, updates one parity, installs one seal and, at most, eight new registers and twelve duplex connectors plus local attachments. Its cost is bounded by a common constant $K$ in elementary local operations. Gate prices can be padded equally across the two mark values. Require positive gain and $K\gamma\ge\kappa$. Compare by inclusion of new report sites at no greater cost with one strict improvement. Idle fails, any legal longer sequence contains a sufficient first firing, and a different site cannot supply this site's report. Exactly the enabled single firings are prime and unbeaten in this menu. Concurrent batches represent interleavings of these prime events. No central scheduler must compute the whole menu.

This is one explicit public valuation and cost model. It credits report instances and charges hardware growth. It does not assume an externally supplied winner or an oracle for routing. The model still presupposes elementary local rules, available material for continued expansion and the occurrence of marks. It is neither a derivation of those resources from Unit nor an implementation of a universal interpreter for its own laws.

## 3. What geometry and maintenance follow?

From one lane the radius-$r$ ball in the completed contact graph has $4\cdot3^{r-1}$ sites in the ordinary tree shell for $r\ge1$, plus the accessible second lane. Its total size is

$$
 |B(0)|=1,\qquad |B(r)|=(2\cdot3^r-1)+(2\cdot3^{r-1}-1),\quad r\ge1.
$$

The signal experiment realizes the first-arrival distance. The reachable population exceeds every fixed power of $r$. This excludes uniformly polynomial access growth. Exponential growth can also occur in curved finite-dimensional spaces. This calculation alone cannot exclude every possible spacetime interpretation.

There is a stronger obstruction to a regular large-scale limit. From every length-$m$ reduced word in the first lane pick one descendant of length $2m$. Different choices split before depth $m$, hence are more than $2m$ hops apart. The radius-$2m$ ball needs at least $4\cdot3^{m-1}$ radius-$m$ balls to cover it. Even after dividing all distances by $2m$, a unit ball contains exponentially many sites separated by more than one. Such balls cannot converge to a compact metric ball. This argument concerns large scales. It says nothing about the geometry of a separate small-scale limit.

**Extra charge for continuous upkeep.** Suppose every stored seal incurs one maintenance unit at each logical rank, including its birth. Count both lanes, from rank zero through $t$. Then the population firing at rank $t$ is $4\cdot3^t-2$. Summing once gives the number $S_t$ of seals, and summing twice gives cumulative maintenance $M_t$.

$$
 S_t=2\cdot3^{t+1}-2t-4,\qquad
 M_t=\tfrac32 S_t-(t+1)^2.
$$

The average refresh charge stays below $3/2$ per realized seal. On a two-lane line with $4t+2$ sites firing at rank $t$, the corresponding ratio grows as $t/3$. Thus a pooled maintenance tariff can favor rapid expansion. This comparison is a sensitivity test. It does not implement distributed collection of a global budget. Requiring each old register to refresh its own entire history for a fixed personal allowance per firing fails on both networks. An indefinitely growing private archive cannot satisfy that stronger demand.

## 4. What to try to force

A fixed efficiency floor alone still permits exact physical return from an arbitrary chosen walk. For a single packet, push the incoming direction onto a local stack at each arrival. At the destination follow the trail backwards, popping at each site until the origin marker is reached. Repeated visits work in last-in, first-out order. This costs linear extra work and storage, even with no address oracle. It assumes a separate routing service on the installed links. A demand for **sublinear** return work is a materially stronger test.

[Part II](return_cost.md) examines this demand and the distinct requirement to replay an operation on a later input. Neither is a consequence of queue coherence.

## Evidence

[InternalLine.agda](../../proofs/agda/RecordGeometry/InternalLine.agda) checks the forced sweep, cut capacity and sum of charges. [InternalRelay.agda](../../proofs/agda/RecordGeometry/InternalRelay.agda) checks the local queue diamond, startup, parity and signal rules. Network induction, tariffs and asymptotic claims above are analytic. [The executable control](verify_internal.py) checks all 4,096 mark assignments through rank one, six shuffled interleavings of 13,104 events against a synchronous specification, 39,312 pulse observations and eight reset lengths through 255. It also checks the maintenance comparison. Instructions are at the end of [Part II](return_cost.md).
