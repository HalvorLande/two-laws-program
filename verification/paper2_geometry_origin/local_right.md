# What can each party do alone after signing?

[Research overview](README.md) · [One-loss service](public_replay.md) · [Proof guide](../../proofs/agda/RecordGeometry/README.md) · [Finite checks](verify_local_right.py)

A and B each sign a promise to answer the other's request. A holds a receipt showing that B owes the answer. If the line goes down, what can A do with that receipt?

**Reciprocity alone does not guarantee an independently executable answer.** Even an enforceable right to ask can depend on the other party for its fulfillment. Yet a much weaker power than reading an individual value can select a local geometry. In the model below, the holder can set aside one agreement and still check a claim about those that remain. This selects a ring at half the storage required by individual reads.

## 1. An obligation can bind both parties without either holding the answer

Let A and B independently commit bits $a,b$. Give A the local view $(a,\text{handle for B})$ and B the view $(b,\text{handle for A})$. Each handle refers to a fixed, immutable entry in this batch. Both parties can check their authorization. A valid request while connected returns the issuer's bit. Every replay returns the same answer. The protocol can equally well exchange the roles of A and B.

Hold $a$ fixed and vary $b$. A sees exactly the same receipt in two histories requiring opposite replies. No function of A's view can deliver the bit. The same argument works at B. These are two possible initial commitments, with no change of value inside either history. [LocalRight.agda](../../proofs/agda/RecordGeometry/LocalRight.agda) verifies both online services, local authorization and the two impossibilities.

Even the initial state of a live reciprocal service can reside entirely in a common register. It can accept requests from its named parties at its public interface while giving neither a private offline executable operation about the entry. The handle example grants more than that. What fails is the implication from having a claim on another party to being able to discharge it oneself.

[Paper 0, §§4–5](../../papers/foundations_reality.tex) requires local discharge at the relevant interface and explicitly allows history to persist after access has been lost. A boundary containing both parties can settle a request. Requiring every proper part of that boundary to settle it independently is an additional requirement. [BoundaryScope](../../proofs/agda/Wall1/BoundaryScope.agda) likewise separates publication from the promise to keep honoring an operation.

### A small additional right that really does imply a read

Suppose A can decide exactly whether a proposed bare bit equals B's entry, using only A's view. A can test the claim “false”. Acceptance gives false, rejection gives true. Conversely a reader can check either claim. The Agda proof is constructive in both directions.

This needs a total, sound and complete verdict. A right to check an opening that only B can supply, a refusal to answer, or a one-sided test that sometimes returns “unknown” need not suffice. Similarly, a proof that two stored states must differ does not automatically provide a local decoding program. [PromiseMenu](../../proofs/agda/Wall1/PromiseMenu.agda) distinguishes these two conclusions.

## 2. A holder can check relationships without knowing either value

A station has $d$ partners with independently variable bits $x_1,\dots,x_d$. Hold fixed its own primary bit, old side information and the names and order of agreements. A local question is chosen **after** preparation, with no new payload supplied by the partners. A fresh choice of question need not be exercised. All distinguishable states required by possible questions must be available at readiness.

**General bound.** Suppose a nonconstant binary observable $t$ can be applied to any ordered pair of distinct partners. For $d\ge2$ at least $2^{d-1}$ states are required, or $d-1$ fixed-width bits.

**Proof.** A nonconstant table on two bits changes along some edge of its four input cases. Exchange the argument positions if needed so that $t(0,b)\ne t(1,b)$ for some $b$. Fix a partner $a$ to that value for the counting argument. For each $i\ne a$, ask for $t(x_i,x_a)$. Any two assignments differing away from $a$ are separated by one of these questions. There are $2^{d-1}$ such assignments. The test has not been given the value of the fixed partner. In fact only the comparisons with this one partner are needed. $\square$

**Sharp case.** Let the question be whether two entries agree. Equivalently return $x_i\oplus x_j$, with zero meaning agreement. Store $x_i\oplus x_a$ for every $i\ne a$. XOR of two such entries answers any comparison, taking the omitted anchor position to be zero. A different anchor merely recodes the receipt.

The answers determine the list up to simultaneous complement. Flipping every partner bit preserves all comparisons and changes every individual value. Thus **no individual partner's bit can be recovered in general**. This assumes a shared meaning of agreement. If individual value conventions change, their translations must travel with the tests. Under a common exchange of the two labels even the answers are unchanged.

[LocalRestriction.agda](../../proofs/agda/RecordGeometry/LocalRestriction.agda) proves the general bound's injectivity step, the exact complement ambiguity and a sufficient relative representation. The lower bound for an arbitrary observable alone does not guarantee that the bound is attainable or that it supports the network service below.

### Removing a name differs from substituting a known value

A relative receipt can be restricted to any surviving sublist. Pick a surviving anchor and XOR its old relative value into each other retained value. This uses no new data and does not reveal an absolute bit.

By contrast, suppose the holder can **locally simulate** replacing another partner's value $x_j$ by a known $b$, leaving $x_i$ unchanged, and can still compare $i$ with $j$. The answer is now $x_i\oplus b$, which recovers $x_i$. The simulation may operate on a hypothetical copy. No alteration of sealed history is required. The theorem assumes the local operation actually realizes this update. A globally legitimate change of inputs, or an update supplied by an issuer with a value-dependent message, does not imply such an operation on a compressed receipt. Compare [SealedSubstitution](../../proofs/agda/Wall1/SealedSubstitution.agda).

## 3. One omitted agreement already changes the price of a third partner

We can weaken the pair comparison requirement considerably. Give the holder a proposed list of its partners' entries. The holder checks a **relative** claim. Simultaneously reversing both labels throughout the proposed list makes the same claim. On an active set $S$ of at least two partners, write

$$
e_S(x,y)=\min\bigl(\#\{i\in S:x_i\ne y_i\},\ \#\{i\in S:x_i=y_i\}\bigr).
$$

Require acceptance at $e_S=0$ and rejection at $e_S=1$. Leave larger discrepancies unspecified. The checker must give a verdict on the claimant's proposed list, with no issuer-supplied evidence. At two partners this is exactly a test of agreement. With fewer than two there is no comparison to make.

Compare two versions of this same check.

* **Fixed list.** Only the full list is tested.
* **One omission.** The full list can be tested. The holder can also exclude a partner $j$ and conduct the same test on the remaining list. Only the name is provided. Even allowing a single predesignated $j$ at each station of degree at least three suffices for the geometry theorem.

An omission is a restriction of the **audit**, not a deletion of a network link or an additional physical failure. The two alternatives start from the same receipt. The tests may be destructive once chosen.

### Why the fixed list can be cheap

For even $d$, store the XOR of the whole list. Complementing all entries preserves it. Any one change reverses it. Two changes can cancel, which this contract permits.

Conversely, a one-bit receipt meeting the fixed-list test for $d\ge2$ must be parity up to exchanging its output labels. Neighboring words differing in one place must give different receipts. Starting at the all-zero word and changing one place at a time fixes the receipt everywhere. This remains true in the presence of other hidden inputs. Each word must have a set of possible receipts disjoint from that of each neighbor, forcing singleton sets when only two states exist. For odd $d\ge3$ one bit is impossible. The complement of a word has opposite parity and therefore shares a receipt with a one-bit change of that word, yet one claim must be accepted and the other rejected against the original proposed list.

### Why one omission costs more

Let $d\ge3$. Hold all entries except $i,j$ fixed. A third entry remains present when $j$ is set aside. Consider the four possible assignments to $i,j$.

* Words differing in one place must be separated by the full-list test.
* Words differing in both places must be separated by the same test **after omitting $j$**. They now differ in precisely one of at least two entries.

Their receipts must therefore occupy four distinct states. [The Agda proof](../../proofs/agda/RecordGeometry/LocalRestriction.agda) rules out a one-bit code on this slice. Fixing the other entries is essential to the argument. It does not expose their values to the holder.

If **any** one partner can be omitted, the zero word and all $d$ unit words must also be pairwise separated. At least $\lceil\log_2(d+1)\rceil$ bits are necessary. This is strictly weaker in some sizes than permitting arbitrary sublists.

**Seven-partner control.** Label the partners by the seven nonzero three-bit strings. Store the XOR of the labels whose entries are one. All seven labels XOR to zero, so the code is complement invariant. On omission of $j$, compare the stored code with the proposed surviving list's code. Accept a difference of zero or the label of $j$. A single change at any other position adds a different nonzero label and cannot pass. Without omission accept only zero difference. Three bits attain the lower bound. Arbitrary pair comparisons require six. This is the [binary syndrome construction](https://web.stanford.edu/class/ee179/lectures/notes18.pdf#page=14) used here to check a partial list.

The omission principle is a claim about continuing authority. It would be unjustified to assume it merely because an independent agreement has a name.

## 4. A weak local right can select a ring without an individual read

Use the [previous one-loss experiment](public_replay.md). Compare complete installations on $n\ge4$ labelled stations. Every station keeps its own independent primary bit. Charge the sum of all other fixed-width local payload reserves at readiness. Allow any code, up to two rounds of preparation along reciprocal agreements and no uncharged data-dependent control state. After a single station disappears every surviving receiver must be able to recover every primary bit by forwarding surviving records. The failed station's identity is available. Also require the local list test in §3, exercisable from the receiver's own reserve without consulting anyone.

The public recovery service and the local test are separate promises. In particular the recovery service alone does not require each partner to keep an independent copy. Its two-bit solution is discussed in [the preceding control](public_replay.md#5-keep-the-public-question-fixed-and-vary-only-the-local-promises).

**Theorem.** With one omission, the minimum reserve is $n$ bits and the only minimizing graph shape is a cycle. The same conclusion holds for the stronger right to check arbitrary pairs for agreement.

**Lower bound.** The network must be connected. A station with a single partner becomes isolated when that partner disappears. It must already distinguish all $2^{n-1}$ possible vectors of the other stations' values, so it needs at least $n-1$ extra bits. A station with two partners needs at least one bit. At three or more partners the four-state obstruction requires at least two bits. Thus every station needs at least one, with equality possible only at degree two. A finite connected graph with every degree two is a cycle.

**Attainment.** Each station on a cycle stores the XOR of its two partners' bits. This answers every required local comparison. After one loss the remaining stations form a connected path. A surviving neighbor of the lost station combines its stored XOR with the other neighbor's live primary to restore the missing bit. The path can distribute the result. Each station spent one bit, yet while isolated it cannot tell which of its partners had which value. Flipping both leaves its own entire view unchanged.

The [earlier direct-read result](public_replay.md#just-keeping-direct-partners-answers-still-selects-a-ring) costs $2n$ bits. Requiring the two-round lists costs $4n$ at $n\ge6$. The weaker right here still selects a ring, at $n$ bits.

### The fixed-list alternative admits networks of diameter two

For the fixed-list rule the minimum is also $n$, but the shape is not determined. In fact equality holds exactly on connected graphs with **all degrees even** that stay connected after removal of any one station.

For necessity, the leaf bound and the one-bit characterization in §3 force even degrees and parity at every station. If losing a station disconnects two surviving components, no surviving neighbor list in either component contains a primary from the other. At this price there is no room to hide further information in the parity receipts. Varying one such remote bit leaves the first component's view unchanged. For sufficiency, store one neighbor parity at each station. The surviving connected component gathers all live primaries. Any surviving neighbor can recover the lost value from its parity.

An explicit family is $K_{2,m}$ for even $m\ge4$. Two hubs both sign with each of $m$ outer stations. No other links exist. The diameter is two at every size. Both hubs have even degree and every outer station has degree two. Every one-loss read succeeds at the same total reserve as the ring.

This rival also survives a primeness objection if proposals are whole installations with subsets of links as parts. Remove a link from hub U to an outer station V. Even before the other hub fails, no route of at most two links remains from U to V. After that failure V is isolated. Its view cannot contain U's independent bit, regardless of the code or available capacity. Every proper subset misses some such link. This argument uses the two-round preparation limit.

### Retaining the first pair forever is different from testing any pair

Take $K_{2,4}$ with hubs U and V and outer stations A, B, C, D. Initially U signs with A and B, V with C and D. Then add the other four agreements. Require each station to retain just the comparison between its **first two** partners. Each spends one bit.

U can recover a lost A from B, and V can recover a lost C from D, with the reverse cases identical. Each outer station compares U and V, covering either hub's loss. All old comparison rights persist. But U cannot compare A with C in isolation. Varying C changes the answer while preserving U's view.

Relabelling the entire history carries the first pair along with it. Equivalence-invariance does not make another pair the first pair in this same history. To get a test at a new pair one needs the right to restrict, a suitable symmetry **of the current interface**, or some other reason that test is executable.

### Scope of the selection result

These are minima among complete installations with inherited binding demands and a specified price. If all such installations are candidates and cheaper complete repairs strictly win, the one-omission result selects a ring. A spanning cycle is prime under link deletion here. A connected proper subset is a path. Losing the neighbor of an endpoint isolates it from the far endpoint, whose bit could not reach it in two preparation rounds for $n\ge4$.

The argument does not force any particular sequence of optional single-link offers. With arbitrary pair comparison alone the basic comparison reserve is $\sum_{v:d_v>0}(d_v-1)=2|E|-n_+$, where $n_+$ counts nonisolated stations. On a forest the price increment of joining two components depends only on how many are singletons. It cannot favor an end over the middle of the same path. The one-loss demand matters.

## 5. Checks and the next question

[The finite checks](verify_local_right.py) cover all fourteen nonconstant Boolean pair tests through eight partners, the receipt obstructions through nine, every input, claim and allowed omission in the seven-partner example, and every graph through the two sizes below. They test recoverability from the joint views left in each surviving component. The counting and graph proofs above apply beyond the enumeration.

| Stations | Connected labelled graphs | Minimum graphs for fixed list | Minimum graphs after one omission |
|---:|---:|---:|---:|
| 5 | 728 | 23 | 12 cycles |
| 6 | 26,704 | 540 | 60 cycles |

The program also checks all loss cases for $K_{2,4}$, $K_{2,6}$ and $K_{2,8}$, the missing-link obstruction and the first-pair counterexample. [LocalRight.agda](../../proofs/agda/RecordGeometry/LocalRight.agda) and [LocalRestriction.agda](../../proofs/agda/RecordGeometry/LocalRestriction.agda) check the local logical claims. The graph minimization is analytic.

**Follow-up.** [What survives when one commitment is disputed?](release.md) separates independence of entries from cancellation by the holder. Retaining even one meaningful local check on an earlier part of the same list can recover the ring result without an explicit omission operation.
