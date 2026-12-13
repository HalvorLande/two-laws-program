# When does keeping promises select a line?

[Research question](README.md) · [Why unused access can cost bits](standby.md) · [Exhaustive checks](verify_locality.py) · [Agda guide](../../proofs/agda/RecordGeometry/README.md)

Start with interchangeable stations. Any two can agree to relay records for one another. No station has a location. A new agreement also makes the signers responsible for keeping certain records available if communication stops.

**Result.** If any signer must be able to stand in for its partner, and the reward is which parties can reach one another while connected, every maximal eligible construction ends in a line. If each station needs just two designated substitutes where available, *every tree* can result. The two contracts cost exactly the same along every line. Only their consequences for a possible third connection distinguish them.

This is a conditional selection theorem. It gives a one-dimensional geometry of access. It also identifies assumptions under which that conclusion fails.

## 1. The parties can choose any partner

Let $n\ge 2$ independently addressable stations each commit a fresh bit per batch. All combinations are allowed. Start with no agreements. Each proposal adds a permanent reciprocal agreement between different stations. Agreements compose for eventual forwarding. The installed agreements form a simple graph $G$ whose labels can be permuted freely.

**What a client gains.** The public service is an exact online read from one named source by one named recipient, with no premium for speed. Any finite sequence of installed agreements can carry the read, one request at a time. A route is a witness available immediately on installation. Its actual future use is irrelevant. The gain profile consists of the newly reachable ordered pairs of different stations. Distinct recipients have separate rights even when the system admits a symmetry exchanging them.

**What the signers owe.** Before marking a batch ready, every station must be able to answer for its direct partners from its own records after isolation. A station with $d$ partners also appoints $\sigma(d)$ of them as substitutes. Each must be able to answer for the station and any of its direct partners after isolation. The substitute already knows its own bit. Delegation covers direct duties only. It does not recursively transfer every substitute duty. Require $0\le\sigma(d)\le d$ and $\sigma$ nondecreasing. Preserve old appointments and add enough new ones to meet the rule. Where identities can be chosen, all choices are available.

The first round exchanges the source bits. The second passes the required signed lists on to substitutes. A receiver waits for the relevant receipts for that batch. No common clock, metric, transmission delay or fixed spatial neighborhood is used. The protocol assumes reliable preparation and independent isolation **after** readiness. Each station can be challenged for any one of its obligations, or none. The backup test is a condition on implementation. Section 5 tests the alternative in which the public also values it as a service.

**What is charged.** At installation charge the increase in the minimum number of local payload bits needed for this promise, reusable at each new batch. The [late read bound](standby.md) proves that each distinct unknown bit costs one at each independently isolated receiver. This resource measures reserved payload capacity. Names, the register of agreements, forwarding, temporary workspace, and control traffic have no separate price in this experiment. Sender identities and batch tags are fixed independently of the payload. Under these rules copying the required bits attains the bound. We compare installations between completed batches.

**How Law 2 is instantiated.** At a history with existing promises met, an offer needs positive gain and at least as many new named services as additional reserved bits. One unit per service is a chosen sufficiency scale. Prefer a superset of the gain profile at no greater cost, with one comparison strict. A sufficient proper part defeats primeness. Any set of added agreements is decomposable into subsets with their required appointments, evaluated at the original history. There is no separate offer to change the service contract, add a free central reader or remove an old agreement.

These choices instantiate [Paper 0's open selection test](../../papers/foundations_reality.tex) and the [marginal profile comparison](../../proofs/agda/Wall1/Marginal.agda). They are not consequences of those definitions. The rule examines only finite present data and proposed interfaces. Computing reachability may require inspecting the current register. Localizability in Paper 0 does not require a distributed constant-time connectivity algorithm. Relabelling transports the eligible set, the agreements and the appointments together. The law picks no distinguished first edge. A maximal run continues whenever some proposal qualifies.

## 2. The decisive comparison is the cost of taking a third partner

Only a link joining different connected components opens a new online service. Call it a bridge. Joining components of sizes $a,b$ opens precisely $2ab$ ordered pairs, regardless of which signers are chosen. The profiles for different unordered pairs of components are disjoint, so those choices cannot dominate one another. For the same two components **cheaper wins**.

On a forest let $d_u$ be the number of direct partners of $u$. The exact charge is

$$
C_\sigma(G)=2|E(G)|+\sum_u f(d_u),\qquad
f(0)=0,\quad f(d)=\sigma(d)(d-1)\quad(d\ge1).
$$

The two endpoints of each agreement keep one another's bit. Each substitute of $u$ needs the other $d_u-1$ names in its list. None is already direct, since that would make a triangle. No other delegation can deliver the same extra name to that receiver, since two different length-two paths would make a cycle. Count each obligation once. This argument also shows why the particular appointments do not affect the cost on a forest.

A bridge between $u,v$ therefore costs

$$
2+\delta(d_u)+\delta(d_v),\qquad \delta(d)=f(d+1)-f(d).
$$

For a component that is a path, there are only three cases to consider before a join.

| Old position | Additional substitute bits on this side |
|---|---:|
| Isolated | $0$ |
| End of a nontrivial path | $\sigma(2)$ |
| Interior of a path | $2\sigma(3)-\sigma(2)$ |

Assume first that each new partner increases the required number of substitutes by **at most one**. Then

$$
\delta(d)=\sigma(d)+d\,(\sigma(d+1)-\sigma(d))\le 2d .
$$

Consequently **every** bridge is sufficient. Its cost is at most $2+2(a-1)+2(b-1)\le 2ab$. A bundle with online gain contains a sufficient cross-component link, so fails primeness. Any other bundle has zero online gain. Thus the prime sufficient offers are single bridges. Starting with isolated stations, the graph stays a forest and every maximal run ends in a tree.

**Path criterion.** Under this incremental appointment rule, for $n\ge4$, every maximal run ends in a path if and only if $\sigma(3)>\sigma(2)$.

**Proof.** Suppose the current components are paths. If $\sigma(3)>\sigma(2)$, choosing an interior station costs $2(\sigma(3)-\sigma(2))$ extra compared with choosing an end of the same component. It loses to the end with identical gain. Joining ends, counting a singleton as its own end, preserves the path condition. Induction proves the claim for every choice among eligible offers.

Conversely, if $\sigma(3)=\sigma(2)$, first build a path on three stations. Attaching a fourth at the middle has exactly the same cost and gain profile as attaching it at an end. This eligible choice creates a vertex of degree three. Further additions cannot undo it. Finiteness allows the run to be extended to a maximal one. $\square$

[Substitutes.agda](../../proofs/agda/RecordGeometry/Substitutes.agda) checks the cost gap and its sign for an arbitrary common charge on the other side. The counting, primeness and induction arguments here are analytic.

## 3. A cap on substitutes gives a sharp all-runs result

Use $\sigma(d)=\min(t,d)$, where $t$ is the number of substitutes required when available. This satisfies the incremental rule.

* For $t=0,1,2$, $f(d)=t(d-1)$ for every $d\ge1$. The price of a bridge depends only on which components are singletons. Every choice of signers ties for each pair of components. Any ordering of the edges of any labelled tree is eligible.
* For $t\ge3$, the path criterion forces a path. Conversely every ordering of any labelled path works. Each edge joins ends of its already assembled subpaths.

The same conclusion holds if **every** partner must be a substitute, with no numerical cap. For this case $\sigma(d)=d$ and a bridge costs $2(1+d_u+d_v)$. On a tree,

$$
C_{\rm all}=2(n-1)+\sum_u d_u(d_u-1)
           =4n-6+\sum_u(d_u-1)(d_u-2).
$$

A path costs $4n-6$ bits and a star costs $n(n-1)$. The selection proof is stronger than this comparison of finished trees. No step optimizes a final shape.

**Example.** Three stations are linked as A–B–C. D can sign with any of them, opening the same six online reads. Signing with A requires four extra bits. With all partners standing in, signing with B costs six. With two appointed substitutes it costs four. No audit has to occur. On the path assembled so far, and even on a completed path, the two policies have identical storage. Only the counterfactual burden of the alternative reveals the difference.

### Why check bundles?

Drop just the bound on new appointments. Suppose a station appoints nobody with one or two partners and exactly three substitutes from its third partner on. Build A–B–C with D and E still separate. Either B–D or B–E alone opens six reads but costs eight bits. Adding both opens fourteen reads at cost $4+3\cdot3=13$. Both proper parts fail. Any other way of connecting all three components must either include a sufficient single edge incident to an end or between D and E, or include the sufficient double addition. Thus this double addition is prime and unbeaten, creating a four-armed star even though $\sigma(3)>\sigma(2)$. The step-size assumption can be weakened to $\delta(d)\le 2d$, but cannot simply be discarded.

## 4. Which sense of locality has emerged?

Define the distance between two connected stations as the least number of successive handoffs for a fresh message. Reversal gives symmetry and concatenation gives the triangle inequality. A chain of links realizes each such route. Conversely, by induction on the number of forwarding steps, a new source bit cannot influence a station farther away in this graph. This converse requires that messages can only advance through the installed agreements, with no side channel, instantaneous transitive broadcast or preloaded answer to a fresh intervention.

On a selected path one can now number stations from either end. The distance becomes $|i-j|$. After at most $r$ handoffs a station can be reached by at most $2r+1$ sources including itself, with equality away from the ends. The diameter is $n-1$. This bound is uniform in $n$ and in the tie choices. No ordering was supplied at installation. A star instead puts all $n$ stations within a single step of the center. Even bounding degree by three would allow binary trees with exponentially growing balls.

The access graph therefore has genuine linear growth in **relay depth**. The physical duration of a handoff, the existence of spatially separated memories, the absence of other interactions and the identification of this graph with physical space are independent questions. A path implemented on a shared computer would give the same contractual distances. No three-dimensional continuum, universal signal speed or spacetime signature follows here.

## 5. What breaks the result?

### Give the backup service public value

Keep the all-partner rule and exactly the same bit charge. Write $R_h$ for the ordered pairs of distinct stations that can exchange a bit in at most $h$ successive forwards. $R_\infty$ denotes eventual reachability. With all partners as substitutes, the private capacity is $|R_2|$ even on graphs with cycles, since duplicate answers at a receiver need only one copy.

Now value the newly backed-up pairs as distinct public services alongside the new online pairs. Gain consists of the two tagged sets $\Delta R_\infty$ and $\Delta R_2$, and cost is still $|\Delta R_2|$. Every useful single link is sufficient. A rival preserving every new backup answer at no greater cost must give exactly the same backup gain. A prime rival joining components must be a single bridge, since a bridge suffices alone. Its backup gains go between those components, so it cannot match a positive internal gain or a bridge between a different pair of components. A rival within components adds no online service. Thus every useful single link is unbeaten.

**Every maximal run ends with diameter at most two.** Otherwise adding a direct agreement for a still missing backup pair would qualify. When all pairs are covered, nothing more can be gained. Every ordering of the edges of a complete balanced bipartite graph is legal. A missing cross-part pair cannot be joined by a two-link path in a bipartite graph. The completed example has $\lfloor n^2/4\rfloor$ links. This reverses the locality conclusion by changing only what counts as gain.

There are also prime bundles. On 0–1–2–3–4, first add 1–3. The only missing backup pair, in both directions, is now 0 and 4. Adding 0–2 or 2–4 alone opens nothing. Together they open this last pair at the same cost as 0–4. The terminal argument allows these bundles.

### Allow one answer to arrive late

Give each receiver a previously installed, restricted fallback channel for its backup list. Allow the joint provider one source-dependent reply bit after the request, with addressing and the channel itself unpriced. If only one read is owed, the advance charge vanishes everywhere. Every tree is possible. If up to two reads are owed, the [late reply theorem](standby.md) changes the reserve for a list of $k$ unknowns to $\max(0,k-1)$. For the all-partner rule this subtracts one bit per nonisolated station from $|R_2|$. On a bridge the discount depends only on which components were singletons. The same endpoint comparison therefore forces a path. This control prescribes an existing restricted service. A universal free bus for arbitrary online traffic would destroy the original gain test as well.

### Change the depth of the obligation

Suppose each station holds several **independently varying** fields. For each field there is a required number $h\ge1$ of rounds of list forwarding before isolation, possibly to completion. Value one eventual service per field and ordered pair. A station must be able to read any of the fields offline from the resulting lists. Total capacity is $\sum_h w_h|R_h|$, with $w_h$ the number of fields at depth $h$ and a finite positive total. Every bridge still suffices, since the new pairs in each field are a subset of the new online pairs.

For $n\ge4$, every maximal run ends in a path **if and only if $w_2>0$**. On a path the number of stations within any fixed number of steps is least at an end. In the sorted list of distances from a signer to its own component, every entry is therefore largest or tied for largest at an end. A newly covered cross-pair has old distances $i,j$ to the signers with $i+1+j\le h$. Choosing ends minimizes the number of these pairs for every $h$. Depth two makes the comparison strict against an interior choice. Conversely, without depth two one can keep adding singletons to the center of a star. All attachments to that star give the same first-round coverage and full cross-coverage by the third round. A star can win for arbitrarily large $n$.

Repeated deadlines for **the same snapshot** using one reusable reserve charge only the largest nested set. Promising readiness at both rounds two and three can therefore still permit a star. This argument concerns the delegation protocol. It does not identify two rounds with the coherence depth in Paper 1.

## 6. Checks and the next discriminating question

[The script](verify_locality.py) generates receipts by forwarding sets of source identities, then compares offers by profile inclusion and cost. It never ranks by distance, degree, or resemblance to a line. It merges histories only when their remaining decisions agree. In the capped forest calculation the identity of the appointed partners does not affect any subsequent price, by the unique-path count above.

| Six stations, labelled | Distinct terminal graphs |
|---|---:|
| Up to zero, one or two substitutes | 1,296 for each, all trees |
| Up to three, four or five substitutes | 360 for each, all paths |
| One independent field at every depth 1 through 5 | 360 paths |
| Same fields except depth 2 | 846 trees, including a star |
| Every partner substitutes and backups also earn gain, single-link offers | 9,211 graphs, all of diameter at most two |

The bridge formula is checked on all 2,932 labelled six-station forests. At five stations the program evaluates all bundles at reachable states for the one-round, two-round, complete and publicly valued backup tests. It separately enumerates all link sets and appointment choices at the abrupt appointment change above. Counts are possibilities, with no probability measure assigned.

**Follow-up.** [When is a backup a new public capability?](public_replay.md) tests the same read under different failures. It gives an exact replay criterion, a five-station halt and a six-bit repair that closes a line into a ring if all reads must survive one loss.
