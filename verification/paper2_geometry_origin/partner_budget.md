# Which promises make distant reconciliation affordable?

18 December 2026 · [Internal realization](internal_realization.md) · [Return theorem](return_cost.md) · [Agda](../../proofs/agda/RecordGeometry/PartnerBudget.agda) · [Finite tests](verify_partner_budget.py)

**Verdict on Priority 1.** Irreversible entries, repeated exchanges with many partners and strictly separate accounts still permit exponential access growth. An additional **standing right to exact comparison with a bounded marginal allowance** forces bounded displacement after a balanced trip. Even a single public yes/no verdict suffices. This identifies a sufficient bridge to integer growth and the billing assumption that does the work.

Part 6 transfers the threshold for an unshielded electrical model to the full class of return graphs without postulating a cubic lattice. The combined conditional conclusion is $d\ge3$. Selecting equality requires a separate argument about which lower-rank proposals are actually available as proper components.

## 1. What is being tested?

Use the connected graph of [reversible calls](return_cost.md). A balanced word $w$ uses each call as often as its inverse. Its length is $L$, its start is $o$, its endpoint is $y=ow$, and their shortest distance is $\delta$. The worst such displacement through length $R$ is $D_o(R)$. A call can be reversed in its action on sites. The public record of its use remains irreversible.

The comparison experiments use the following rules.

* Install the routes and any auxiliary state **before** the fresh choices. The graph of available links stays fixed for the experiment. Any usable shortcut belongs in this graph. A moving carrier pays per link. If a new link can be created remotely for free, the distance used in the bound is wrong.
* Partners within $h$ hops of $o$ jointly hold an arbitrary fresh $m$-bit vector $x$. These can be $m$ distinct partners or repeated independent choices at a smaller group. At $y$ a second party independently receives $z$ of the same width. Every pair is possible. Its public task is to decide $x=z$ exactly at $y$. Separate agreement receipts for all coordinates suffice for this task.
* Charge each source-dependent binary slot once on the traversed link, including a signal in the timing, choice of speaker, route, wait or silence. A deterministic protocol can adapt its next public step to the transcript. A fixed worst-case slot allocation per cut suffices. The mean-work version below also covers variable-length self-delimiting traffic. Local computation, storage and final acknowledgements can add costs.
* Each party pays from its own account. Adding the ceilings of the parties **liable for this specific service** gives a necessary bound on their total work even if no transfers are allowed. All service-induced traffic must be included. For the positive results there is no separate revenue stream for forwarding, no unrelated surplus and no new route endowment per reuse.

A lower bound on communication is useful even if the parties can wait, exchange acknowledgements, prearrange codes or use arbitrarily complex local machines.

## 2. Why irreversibility and separate accounts alone fail

In the [paired register](internal_realization.md), let $A=a^{-1}$ and $B=b^{-1}$. Follow the reduced word $(abAB)^r$. It is balanced and geodesic, of length $L=4r$. The two lanes over the ordinary tree have transverse contacts. A packet can deliver a fresh comparison in one lane and return a receipt in the other. No edge is traversed twice on that journey and no old commitment is undone. The obstruction is a branch cut with just two trunk channels. Exponential ball growth alone would not imply that obstruction.

Put partner $i$ at $A^i$ for $0\le i<m$ in the first lane. Each sends a fresh bit to $y$ and receives its own exact comparison in the second lane at the twin of its starting point. The two lanes constitute one local office. A return to the original register itself costs one additional transverse hop. The receiver can also record whether all comparisons passed. One serial round to the twin offices costs exactly

$$
 \sum_{i=0}^{m-1}(2(L+i)+1)=2mL+m^2
$$

payload hops. The routes can be marked at installation by local predecessor and successor ports. A token can poll the offices in order, the previous reply enabling the next request. Control messages and irreversible receipt storage cost at most a constant times the same work. One can extend the marked branch locally to include new offices. No deadline is promised.

**Counterexample with no pooled income.** Give every active forwarding office the existing right to make one new independent local commitment while handling a packet. Its seal records the prior local parity, a fresh bit, the packet and the exclusive-or of the latter two. The outgoing packet remains available to the next office. Each local act changes its own future acceptance condition and earns exactly one new report. Forwarding and writing use a fixed number of local operations charged to that office. No party borrows from any other. Old records have passive retention. The same construction works for control tokens. The two-lane journey can be repeated indefinitely, at growing distances and with growing panels. All words in the displayed family still have displacement $L$.

Under the [Paper 0 scheme](../../papers/foundations_reality.tex), take the optional offers to be finite sequences of local firings with a currently offered input, preserving the installed queue and token rules. The gate advances the token as part of sealing. Sending the same old packet without a new report earns zero. A report that omits a required handoff violates the gate contract. Empty proposals fail, a valid singleton is sufficient at its fixed local price, and every longer legal proposal has a sufficient first firing. Compare the new report positions by inclusion at no greater cost, with one strict improvement. Another office cannot supply this report and the two mark values tie. An interleaving can complete every requested round. The law does not force a fair interleaving or impose a hard global settlement deadline. The service offers a stepwise obligation at each enabled gate. Requiring a fully settled remote transaction before crediting any gate changes the menu.

This counterexample is sensitive to valuation. The relay earns new local information, even though that extra information is unnecessary for comparing the two end records. If only end records count, a second escape is to require a new privately funded trip for every meeting. The setup money then scales with uses. Calling an account private specifies who pays. It does not say how often credit can be earned.

## 3. One exact verdict across a cut

**Lemma.** The communication needed for the exact task is at least

$$
 m\max(0,\delta-h)
$$

bit hops, even for one final public verdict.

For any hop layer $j=h,\ldots,\delta-1$, cut at the ball of radius $j$ around $o$. All of $x$ is inside and $z$ is outside. Collapse the two sides to communicating parties for this lower bound. If $(x,x)$ and $(z,z)$ with $x\ne z$ produced the same transcript, $(x,z)$ would produce it too. At each next step the speaker has one of the original local inputs and the same prior transcript. The receiver with its own value $z$ would accept incorrectly. Thus all $2^m$ diagonal transcripts are distinct. Every cut needs at least $m$ binary slots. Each link crosses at most one of these layers.

Under variable-length protocols, take a uniformly random matching pair $(x,x)$. For each cut, its self-delimiting transcripts have mean length at least $m$ by the prefix-code inequality. Summing expectations gives the same worst-case total lower bound. This avoids adding cut maxima attained on different inputs. Feedback and private intermediate memory are allowed. With a permitted error probability the exact separation argument can fail.

**Negative control.** Agreement of the two parities also has a one-bit answer. Two bad entries can cancel. The partners on the ray accumulate parity on the way to the trunk, send one bit and relay one common verdict along the other lane. This uses $2(L+m-1)+1$ payload hops. It does not discharge exact equality.

## 4. Two sufficient budgets

### A standing obligation with one initial endowment

For each balanced endpoint suppose an installed office has any finite initial endowment $S_w$ for this contract. For **every** number $m$ of fresh checks its total traffic allowance across the liable accounts is at most $S_w+b m$. Here $h$ and $b$ are uniform across trips. Each check compares independent fresh inputs, with both sides staying in their respective regions. Computing the conjunction of individual receipts uses no additional cross-cut information.

Then

$$
 m(\delta-h)\le S_w+bm
 \quad\Longrightarrow\quad \delta\le h+b .
$$

With integer allowances it suffices to challenge $m=S_w+1$ times. A larger integer displacement violates the budget. Thus $D_o(R)\le h+b$ **at every radius**. No commutativity or group theorem enters this deduction. For example, two partners with independent input streams used alternately already give the required number of fresh bits. Imposing the same right for all pairs of sites regardless of net counts would instead bound the whole diameter, incompatible with infinite growth at bounded degree.

### One sufficiently large partner group per trip

Suppose only one panel is owed on each balanced trip. Require its total traffic to fit $aL+B_m$, with a uniform per-route coefficient $a$. Any startup, local panel costs or fees independent of $L$ may be included in $B_m$. Partners may occupy different sites within radius $h_m$, also independent of $L$. All charges are for the same installed service. There is no separate trip budget for each partner.

By [Step B of the return proof](return_cost.md), every balanced endpoint at distance $\delta$ has a balanced spelling of length at most $(1+C_o)\delta$. The constant depends on the finite reversible repertoire and base loops. The service must cover this spelling as well. Combining the bounds gives

$$
 \bigl(m-a(1+C_o)\bigr)\delta\le B_m+m h_m.
$$

Thus **one fixed panel** with $m>a(1+C_o)$ suffices. The resulting ceiling on displacement can be large but is independent of $R$. In the earlier paired graph the displayed geodesic family already has $L=\delta$, and fails any such budget for $m>a$ as $L$ grows. At equality of slopes the traffic bound alone gives no contradiction. Feasibility still requires an actual implementation.

A translation line supports a standing test with one partner at the origin and a second one link away. Balanced trips always end at the origin. Exchange a fresh bit and acknowledgement locally and pay a fixed amount per comparison. The same test works on every ordinary translation lattice. This avoids a condition that would prohibit all infinite graphs.

## 5. Where Law 2 enters

If an optional service is accepted only at $\kappa\le K\gamma$, and its entire new credit is bounded by $g_w+g m$, measured in the same account with traffic priced at least one unit per bit hop, its allowance has the standing form. The hypothesis that the new credit is so bounded does real work. Paper 0 leaves the valuation open. For inherited debt the settlement branch demands discharge and supplies no numerical price ceiling on its own. A separate finite resource constraint must then apply. A system can also decline to open the service, halt or choose a smaller menu.

The conditional result needs a protected right to **fresh exact comparison after a single installation**, coupled to limited marginal funding. Repeated involvement alone does not establish either. Pre-positioning an answer before a supposed fresh choice, pooling unrelated income, allowing newly installed shortcuts, or making an arbitrary deterministic summary count as agreement each changes the experiment.

## 6. Consequence for an unshielded reference field

The [return theorem](return_cost.md) now gives integer growth $|B(x,R)|=\Theta((1+R)^d)$ and a projection onto a rank-$d$ abelian translation graph with finite fibres. A physical lattice and a particular dynamics do not follow from volume growth alone. Still, **for the following specified field law** one can transfer the threshold without identifying any cubic lattice.

Use the infinite connected access graph with one unit conductance per undirected contact, bounded degree $\Delta$, no leakage term, and energy

$$
 E(f)=\sum_{\{p,q\}}(f(p)-f(q))^2.
$$

On increasing finite regions exhausting the graph, ground the exterior at zero, pin one site $x$ to one and minimize energy. Write $u_N$ for the resulting potential and $e_N=E(u_N)$. The grounded exterior is a boundary condition even though the interior is conservative. Use a second clamp to zero at $y$ for the interference comparison. This is the static Dirichlet model in [the observer experiment](../probes_b/distant_observer_autonomy.py). The estimates below use standard [electrical-network methods](https://www.yuval-peres-books.com/probability-on-trees-and-networks/).

**Ranks one and two.** Use a test potential constant on distance spheres, starting at one and dropping by $1/J$ over each dyadic annulus $[2^j,2^{j+1}]$ for $0\le j<J$, linearly in distance, then staying zero. There are $O(2^{2j})$ relevant edges per annulus and each squared drop is at most $1/(J2^j)^2$. Thus $e_N\to0$ by taking the test support inside a sufficiently large region, then $J\to\infty$. On any fixed path of length $s$ to $y$, Cauchy–Schwarz gives $|1-u_N(y)|^2\le s e_N$. Each fixed passive site therefore approaches one. A second clamp to zero costs at least $1/s$ in total energy, so the ratio to the one-clamp energy diverges. This takes the volume limit first. It says nothing uniform about a receiver receding with the boundary.

**Rank at least three.** Pick three signed generators independent in the real quotient. From any starting site route one unit outwards using their positive steps. From a projected triple $(i,j,k)$ at level $t=i+j+k$ use probabilities $(i+1,j+1,k+1)/(t+3)$. Induction gives mass $1/\binom{t+2}{2}$ at every projected triple. Indeed the incoming weights in the preceding layer sum to $t/(t+2)$. Lift each move by its actual call. Different orders can occupy different sheets. Splitting a projected current among such edges only decreases the sum of squares. Distinct projected positive edges cannot share an undirected edge. Consequently the total flow energy is at most

$$
 \sum_{t\ge0}\binom{t+2}{2}^{-1}=2 .
$$

Telescoping a finitely supported $f$ against this unit flow and applying Cauchy–Schwarz gives $|f(x)|^2\le2E(f)$ at **every** site. In particular $e_N\ge1/2$. For $M>N$, first variation at $u_M$ in the allowed direction $u_N-u_M$ gives $E(u_N-u_M)=e_N-e_M$. The uniform pointwise bound makes the potentials uniformly Cauchy. Their limit vanishes at infinity because every approximant has finite support. At $y\ne x$ inside the box, replacing $u_N(y)$ alone by zero costs at most $\Delta u_N(y)^2$ by the same first variation. The two-clamp energy ratio therefore approaches one for remote receivers as the boxes grow.

This proves an autonomy threshold of **three or higher** on the return graphs for this experiment. It supplies no absolute entropy price, no equality between Dirichlet energy and the original feedback model's entropy, and no general upper bound of three. A rank-four offer may have no independently admissible rank-three suboffer. A nested rank-by-rank offer grammar and a commitment to meet this specific autonomy test would make the first sufficient rank three. Establishing those premises remains separate.

**Deletion control.** Give all sites of $\mathbb Z^4$ standing membership. Start with the first coordinate move in each component, and offer the remaining three translation types as a bundle. Suppose the joint debt includes connecting the whole roster and meeting the stated autonomy test. The full graph succeeds. Every proper sub-bundle leaves at least one coordinate fixed, disconnecting the roster. Assuming these are the assessable components and full connectivity is due at settlement, the rank-four bundle is prime. Changing the roster to one reachable slice would change the debt. This is a counterexample to a general inference from primeness, outside a model that already guarantees rank-by-rank connected suboffers. The finite control tests all 16 masks on periodic boxes of sides 3, 4 and 5 for connectivity alone.

## 7. Replay and scope

~~~powershell
python verification/paper2_geometry_origin/verify_partner_budget.py
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/PartnerBudget.agda
~~~

[PartnerBudget.agda](../../proofs/agda/RecordGeometry/PartnerBudget.agda) proves transcript separation for adaptive binary protocols, capacity, the sum across disjoint layers, the standing bound and confinement for one sufficiently large panel using `ReturnCost.Test.Price.short`. Its `Layers` input specifies which cuts have separately charged transcripts. Assigning those cuts to a physical process, the application of Law 2, the variable-length argument and the field estimates are analytic.

[The standard-library audit](verify_partner_budget.py) minimizes worst-case bits by exhaustive deterministic partitions for widths one through three. It checks 87,380 input pairs through eight checks, 24,000 standing budgets, 95,040 panel inequalities, and three rounds per paired corridor at lengths 4, 16, 64 and 256. At length 64 with eight users the mandatory trunk traffic alone is 512 slots against an example allowance of 320. The separate return receipts take 1,088 payload hops in the explicit protocol. The parity control takes 143. Each transmitting register appends one seal and pays its own hop. Counts exclude endpoint arithmetic and protocol control, which are additional costs. A rational unit-flow check covers the first 20 layers with and without a noncommuting two-sheet lift. Finite checks do not prove the asymptotic statements.
