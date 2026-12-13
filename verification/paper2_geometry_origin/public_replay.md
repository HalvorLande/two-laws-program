# When is a backup a new public capability?

[Research overview](README.md) · [Earlier path theorem](locality.md) · [Replay proof](../../proofs/agda/RecordGeometry/PublicReplay.agda) · [Reproduce the comparisons](verify_public_replay.py)

Two clerks can both read the same entry. One asks the source and the other consults a copy. A client who receives the same answer after every permitted sequence of operations has acquired no new way to use the register. A client entitled to read after a specified interruption may have acquired a great deal.

**Law 1 constrains the answer once the public contract is fixed. It does not choose that contract.** This investigation tests that distinction with the same question, the same fresh inputs and the same stations throughout. It also gives a positive case in which a binding service guarantee selects a ring without a prior metric.

| Question | Finding |
|---|---|
| Can a new implementation count twice? | A client with the same executable requests and the same behavior under all permitted replays sees no new service. A new witness can still matter to a different client. |
| Does loss of the source expose the difference? | No, once direct partners have copied the entry. Losing a relay can. |
| Does rewarding every read guaranteed through one loss force locality? | No. A star and an arbitrarily long ring can both be terminal. Voluntary growth can even stop short of complete coverage. |
| What if the very same guarantee becomes binding on an existing line? | With the earlier backup duties and a preference for lower reserve, closing the two ends is the unique cheapest complete repair for $n\ge6$. It costs six additional bits at every size. |
| Does the public guarantee by itself explain the ring? | No. With no separate duty of local access, two parity bits on a complete network suffice. Even the weaker duty to retain direct partners' records changes the optimum to a ring. |

## 1. A capability is specified by what a client can require

[Paper 0, §4](../../papers/foundations_reality.tex) presupposes an equivalence preserving the relevant organization. Apply it separately to the **service**, the **installation** and the **whole continuing history**. Equal service can come with different costs and different possibilities for the next agreement. Identifying the histories would throw away the information Law 2 uses to compare them.

Fix a class of named public questions $Q$ including inputs, permitted interventions, timing and what constitutes an acceptable answer. At history $H$ write $E_H(q)$ for a uniform executable witness meeting the specification in every allowed case. A new capability at $q$ requires

$$
E_{H+x}(q)\quad\text{and}\quad \neg E_H(q).
$$

An old program that realizes the new request under all its conditions refutes novelty. A failed search for such a program does not establish novelty. The [marginal gain proof](../../proofs/agda/Wall1/Marginal.agda) makes this distinction explicit. [TwoRegimes](../../proofs/agda/Wall1/TwoRegimes.agda) also requires a separate decision about which questions have become binding. One missing service can be a possible gain or an outstanding debt, depending on the inherited promise.

### An exact test for replay equivalence

For a deterministic, total interface let a command $c$ in state $s$ produce a reply $o(s,c)$ and successor $T(s,c)$. Two states agree under every terminating adaptive client exactly when a relation $R$ containing them satisfies

$$
s\,R\,t\;\Longrightarrow\;
o(s,c)=o(t,c)\quad\text{and}\quad T(s,c)\,R\,T(t,c)
\quad\text{for every }c.
$$

One direction follows by induction on the client. Equal replies choose the same continuation. For the converse take $R$ to mean agreement under all tests returning a reply. Asking once and returning the result gives output agreement. Prefixing any suffix test by $c$ while ignoring its reply gives successor agreement. This is the familiar [bisimulation test for deterministic behavior](https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/Rutten.pdf#page=20).

[PublicReplay.agda](../../proofs/agda/RecordGeometry/PublicReplay.agda) checks both directions. In its control, even repeated writes, reads and replays cannot recover a hidden backup flag. Adding a command exposing the flag separates the states in one call. This extends the [old-client preservation argument](../../proofs/agda/Wall1/FreeObservation.agda). The flag is a logical control. The network experiment below gives a separation using an ordinary read, without inspecting an implementation flag.

Three qualifications matter.

* A difference in behavior can be a failure, an extra receipt or a different order of execution. It constitutes a **gain** only when some previously unachievable specification becomes executable. A faster realization of the same unbounded-time read need not add a public question.
* Exact refusal, timing, retained witnesses and audit rights belong in the experiment if publicly observable. A total machine with a refusal value cannot be inferred from an unexplained silence. Public certification of a physical failure needs separate evidence.
* The converse from indistinguishability to equality of **service** uses the convention that the declared interface exhausts the client's tests. Law 1 does not say that every hidden witness can be discarded. [Witness retention](../../proofs/agda/Wall1/Retain.md) and the [withdrawal control](../../proofs/agda/Wall1/BoundaryScope.agda) explain why an old permission and a later use have to be specified separately.

### Today's read and tomorrow's eligibility can have different equivalences

In the [online path model](locality.md), start from A–B–C and add D at A or C. Both lines have identical online reads and the same total backup price. Now let a fifth station E offer to join A. After D joined A, A is interior and that offer loses to joining an end. After D joined C, A is an end and the offer qualifies. A client with access to eligibility distinguishes the two histories without any failure.

In fact, on path forests, connectivity and the labelled degree of each station suffice for every future sequence of online queries, eligibility checks and legal joins. Eligibility depends only on whether the proposed stations belong to distinct components and are ends or singletons. Joining updates the partition and the two degrees. Conversely, connectivity is read directly from the service profile. With an available fresh singleton, a join test at each nonsingleton distinguishes an end from an interior station. This gives the exact summary for that enriched interface. Taking the eligibility oracle as a primitive to *derive* the very same selection rule would be circular.

## 2. A failed relay can make the same read genuinely new

Retain the preceding [all-partner model](locality.md). Every station commits one independent fresh bit. A reciprocal agreement enables forwarding. At readiness each station holds its own value, its partners' values and their partners' values. Denote the ordered pairs of different stations within two handoffs by $B$, and the connected ordered pairs by $O$. The [late access bound](standby.md) gives installed reserve $C=|B|$ in bits, excluding each station's own primary bit. No additional payload, coded spare, data-dependent routing record or free outside store is available in this experiment.

Apply the intervention immediately after readiness, before any extra public read or prefetch of the fresh values. Remove at most one station $f$ and its records. The receiver $r$ must survive. Every surviving station can forward its retained values along surviving agreements. All claims concern exact service on a sealed batch. Fresh batches reset the experiment. There is no common clock. Only certified finite cuts, or proofs about such cuts, are used. The request specifies the source $s$ and recipient $r$ independently of the value. Neither the failure nor the request supplies the answer.

**Exact criterion.** Let $K$ be the receiver's component after removal and $N[f]$ the failed station together with its direct partners. When $f$ was in the receiver's original component, the complete set of recoverable sources is

$$
K\ \cup\ N[f].
$$

Every member of $K$ can forward its own value. Some member of $K$ was adjacent to $f$ and has all of $N[f]$ in its two-round list. Conversely, a copy in $K$ of any outside value required an old route of at most two links leaving $K$. It must pass through $f$, so the outside source belongs to $N[f]$. Change an absent source bit alone. The entire surviving view in $K$ is identical while the required answer differs. No program on that view can answer exactly. A loss in a different component changes nothing.

**Source loss alone.** A simple old route from the source to the receiver has a first partner holding the source's copy. The rest of the route avoids the source. Every online pair remains serviceable under this intervention. Adding a second way to read under this guarantee creates no further capability.

**Relay loss.** Compare A–B–C–D with a star centered at B and leaves A, C, D. Lose B and ask A for D's bit. A is isolated in both cases. In the line A has A, B and C. In the star it also has D. The two possible D values give the impossibility witness in the line. The stored D bit is the positive witness in the star. This is an operational distinction even if no client can inspect the chosen route. Relabel the graph, the cut and both parties together and the test is unchanged.

## 3. One public guarantee gives three different outcomes under open selection

Write $F$ for the ordered reads guaranteed through **any** one loss other than that of the recipient, including no loss. Count each ordered read once when it becomes guaranteed. Do not award separate points per fault or per implementation. The client asks the same question in all cases. What has changed from the earlier online-only model is the required domain of success.

The cut criterion gives $B\subseteq F\subseteq O$. On a tree, $F=B$. For a source at least three links away, remove the receiver's neighbor on the unique route. The receiver's surviving component has no copy. On a cycle $F=O$ because removing any one vertex leaves a connected path and a live copy of the lost value. On a general graph $F$ can be directional.

Use exactly the earlier open comparison. A proposal needs positive $\Delta F$ with $|\Delta F|\ge\Delta C$. An independently sufficient proper subset defeats primeness. Prefer a superset of the new named guarantees at no greater cost, with at least one strict comparison. The offer grammar adds any nonempty set of links, installing the prescribed two-round copies. It cannot introduce other codes. All computations are on the present proposal. A failure need never actually occur.

1. **A star can win.** Every labelled tree can grow in any edge order. At a forest, a bridge adds precisely as many guaranteed reads as bits. A strict superset of its new reads from another bridge costs more. An internal proposal cannot match a cross-component gain. Any bundle containing a bridge has a sufficient part. A star already covers every pair and is terminal.
2. **A ring can win.** First grow a path. For $n\ge6$ closing its ends gives every guaranteed read. The minimum theorem below shows that no equally complete rival can cost less. This single link is prime. A ring has diameter $\lfloor n/2\rfloor$ and at most $2r+1$ stations within $r$ handoffs. A star has diameter two for arbitrarily large $n$.
3. **A read can remain missing.** Grow 0–1–2–3–4 and add 0–3. This gains five guarantees for four bits. The gains and costs of the six possible chords are $(2,2),(5,4),(6,6),(4,4),(5,4),(2,2)$ in lexicographic endpoint order. The other $(5,4)$ offer misses a different ordered read. All single chords suffice, so larger bundles fail primeness at this step. After choosing 0–3 only the read from 1 to 4 is missing, when 3 fails. Link 0–2 adds no reserve and does not help. Every other missing link adds at least two bits. Any bundle repairing the read therefore costs at least two for one gain. Open selection stops at 19 out of 20. If that last read is owed, the open threshold is the wrong test.

Thus even the stronger client, held fixed with a single specified price rule, fails to select a unique geometry. The remaining question is what happens when full service is a binding commitment.

## 4. With a binding one-loss guarantee, six extra bits close a line

Assume every ordered read must now survive any one loss. Compare complete repairs by additional installed capacity, retaining the earlier all-partner duties. A repair may add links but cannot drop commitments. Demand full discharge before offering optional services. This is the distinction between discharge and open gain in [TwoRegimes](../../proofs/agda/Wall1/TwoRegimes.agda). The activation of this stronger demand and the preference for cheaper complete repairs are **inputs**.

**Minimum theorem.** For $n\ge6$ the least installed reserve supporting the two-round local duties and the full one-loss guarantee is $4n$ bits. Exactly the cycles attain it.

**Proof.** First consider the installed lists alone. Fix a station $v$. If every other station is within two links, its reserve is $n-1>4$. Otherwise choose a station $w$ farther away.

* There must be at least two direct partners of $v$. Removing a sole partner isolates $v$ as a **receiver** without the bit of $w$.
* There must be at least two stations exactly two links from $v$. Removing the only such station separates $w$ from every surviving copy of the bit of $v$. Here $v$ is the **source**.

Every station therefore holds at least four others' bits. Equality forces exactly two direct partners everywhere. A finite connected graph with degree two at every vertex is a cycle. Conversely a cycle has four other stations within two links of each vertex and survives any one loss. $\square$

The bound uses the exact lists specified above. An unpriced extra cache or a different communication channel would invalidate the separation argument.

**Unique repair.** An inherited line already uses $4n-6$ bits. Its only spanning cycle retaining every old agreement joins the two ends. That link costs six additional bits, fills every missing guarantee, and has no sufficient proper part. Every other complete extension costs more. Thus a local comparison of complete offers suffices, with no search through future histories. This is a two-stage conditional result. A line emerges under the earlier online contract and a new binding demand can close it. Neither the timing nor the occurrence of the change of contract has been derived.

The size qualification is real. At five stations a star and a ring each require twenty bits. At six they require thirty and twenty-four.

### How the bound changes with multiple losses

In the same fixed-list model suppose all reads must survive up to $k$ simultaneous losses, $1\le k<n$. Each of the two layers above must now have at least $k+1$ stations whenever a farther station exists. Losing a whole layer otherwise gives the same contradiction. Thus

$$
C\ \ge\ n\min\{n-1,\,2(k+1)\}.
$$

For odd $k=2w-1$, a ring joined to the $w$ nearest stations on each side attains the bound, using all available neighbors if the ring is small. This uses the familiar [Harary graph construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC220921/). Two gaps of at least $w$ consecutive losses would be needed to disconnect the survivors. Every lost value still has a live neighbor, or in the complete case is already at every survivor. The two-round lists hold exactly $\min(n-1,4w)$ other values each. This proves attainment for odd $k$. No general equality claim is made for even $k$.

## 5. Keep the public question fixed and vary only the local promises

Is two-round copying doing all the work? Hold the one-loss guarantee fixed. Allow arbitrary fixed-width local codes for **extra** information, two rounds of preparation, and unrestricted forwarding on surviving links. Each station has its own fixed primary bit at no extra charge. Count all additional information available at readiness, including coded states. No payload can be hidden in logs, traffic metadata or the definition of the primary. Assume the identity of any failed station is supplied independently of the bits for the decoder. In this section compare complete installations from scratch.

### Just keeping direct partners' answers still selects a ring

Each endpoint must answer for every direct partner even after total isolation. This costs at least $2|E|$ bits. The additional public one-loss duty still applies to all ordered reads.

**For $n\ge4$ the unique minimum shape is a cycle at $2n$ bits.** With at least $n$ links this is immediate as a lower bound. At equality there can be no leaf. Loss of its sole partner would require the leaf to know all $n-1$ other values instead of one. A connected graph with $n$ links and no leaf has degree two everywhere. With fewer than $n$ links a connected graph is a tree and has at least two leaves. Each requires $n-2$ extra bits beyond its direct duty, giving at least $2(n-1)+2(n-2)>2n$. On a cycle the direct copies suffice, since the live stations remain connected and someone still holds the lost bit. This argument allows arbitrary coding of any spare capacity.

### Without a local read duty, every cheapest installation has bounded diameter

With no isolated read duty at all, the same public one-loss guarantee has a two-bit solution. Put a copy of the XOR of the entire fresh batch at each of two distinct stations in a complete graph. One round suffices. After one loss at least one copy survives. XOR it with all surviving primary values to recover the missing bit. Without a loss the primaries suffice. Fewer than two spare bits cannot work. Losing the sole holder of any extra information leaves the survivors unable to distinguish the two values of its primary.

There is a further constraint on **every** two-bit solution, even one using nonlinear codes. The two bits must sit at different stations $u,v$. On losing $u$, the spare at $v$ must depend on $u$'s bit. Thus $u$ and $v$ were at most two handoffs apart during preparation. On losing any other station, at least one spare must depend on its bit. Every source must therefore be within two handoffs of $u$ or $v$. The diameter is at most $2+2+2=6$ for arbitrarily many stations. This bound uses the preparation limit and the absence of hidden channels. It is a necessary condition, not a sufficiency test for every graph.

| Binding requirements for the same full one-loss read service, $n\ge6$ | Minimum extra bits beyond primaries | Shape of a minimum |
|---|---:|---|
| All partners and their direct lists retained, fixed two-round copies | $4n$ | Ring |
| Direct partners retained, extra codes allowed | $2n$ | Ring |
| No local read duty, two preparation rounds, extra codes allowed | $2$ | Diameter at most six, complete network suffices |

These alternatives need not be equivalent *installations*. At the public boundary that asks only for the exact value under at most one certified loss, they can implement the same total service. On a fresh batch each yields the same answers and can be reset for the next batch. Route, cost, local isolation tests and additional failures are outside that comparison. Independent local commitments can therefore determine geometry even when the public read behavior is fixed.

## 6. Reproduction and scope

Run from the repository root.

~~~powershell
python verification/paper2_geometry_origin/verify_public_replay.py
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/PublicReplay.agda
~~~

[The script](verify_public_replay.py) forwards actual source identities to closure after deleting a station, checks the cut formula separately, and runs the inherited selection procedure including bundles. It tests every relabelling of the four-station cut experiments. It also checks the coding example on all 512 inputs and nine possible losses at nine stations.

| Labelled stations | Graphs checked | Fully one-loss capable with the prescribed lists | Minimum-reserve solutions | Open terminals with bundles | Incomplete terminals |
|---:|---:|---:|---:|---:|---:|
| 5 | 1,024 | 368 | 368 at 20 bits | 302 | 120 |
| 6 | 32,768 | 13,144 | 60 at 24 bits | 3,396 | 180 |

All 913 fully capable six-station supergraphs of a fixed path were priced. Only closing its ends achieves the six-bit minimum. These are counts of possibilities, not probabilities. The graph results are mathematical proofs with finite checks. The Agda module establishes the replay criterion and its flag control.

**Follow-up.** [What can each party do alone after signing?](local_right.md) separates a valid reciprocal claim from a locally executable read. It proves that a weaker right to check relationships can select a ring at half the cost of retaining direct partners' bits.
