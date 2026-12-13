# What survives when one commitment is disputed?

[Research overview](README.md) · [Local rights and the one-loss model](local_right.md) · [Agda proof](../../proofs/agda/RecordGeometry/Release.agda) · [Finite checks](verify_release.py)

A clerk could check A and B's entries yesterday. Today C signs as well. Tomorrow C's entry is disputed. Did C acquire a veto over the old check?

**If the old check remains a binding, independently executable right of this clerk on these same entries, the answer is no.** An extension that defeats the check fails an existing obligation. If the entries were merely established independently, that conclusion need not follow. Even a register that can release C and preserve every other entry can leave the clerk unable to certify A and B without help.

The distinction matters for the geometry problem. **One surviving local judgment about a proper part of the current list is enough** to obtain the earlier ring minimum under the stated audit and recovery duties. We no longer need to posit a command for omitting an arbitrary signer.

## 1. Validity, authority and evidence can come apart

Take two commitments with state $(a,b)$. Suppose the validity of B's undertaking depends only on $b$ and on a shared background that is held fixed. If an authorized change to A has the form $(a,b)\mapsto(a',b)$, B's validity is unchanged by substitution. Any earlier proof using just those unchanged premises still applies. The same reasoning works for all predicates of B's state.

There are three further questions.

* **Is the change authorized?** Two entries may be made in either order even if no one has the power to revoke either. Suspension can pause exercise. A dispute can temporarily exclude an entry from a decision. Release can end a future duty. None has to erase the history, and the three operations need not share a permission.
* **What did the old proof depend on?** If a dispute challenges the shared authority that validated both entries, it changes a common premise. Independence of the two choices of value never made their shared authority independent.
* **Who can use the proof now?** An issuer might be able to reissue the same verdict from the surviving archive. The holder might instead have a continuing right to use the existing receipt offline. Each is an executable promise with a different boundary.

[Paper 0 on commitment and coherent integration](../../papers/foundations_reality.tex#L388) allows past facts to persist even when access changes. Its discussion of [withdrawal](../../papers/foundations_reality.tex#L464) treats a change of duty as a new event. [IndependentFork](../../proofs/agda/Wall1/IndependentFork.agda) separates freely combinable choices from a joint reader. [SealedSubstitution](../../proofs/agda/Wall1/SealedSubstitution.agda#L33) transports a judgment when its old inputs agree. Recovering the judgment from less evidence is a distinct task, as in [HandoffSyntax](../../proofs/agda/Wall1/HandoffSyntax.agda).

### A precise test for what the holder can still establish

Write $x$ for the old entries, $p$ for the new signer's independent payload, $L(x,p)$ for all the information still available to the holder, and $T(x)$ for the old judgment. Fix public identities and other side information. A deterministic, issuer-independent implementation requires a function $D$ with

$$
D(L(x,p))=T(x)\quad\text{for every allowed }x,p.
$$

In particular

$$
L(x,p)=L(y,q)\ \Longrightarrow\ T(x)=T(y).
$$

A single collision with incompatible required answers refutes the implementation. Conversely the implication suffices given executable representatives of reachable receipts, for example by finite search in a disclosed finite system. An abstract existence claim alone does not give a holder access to the decoder.

If the new receipt is made by updating $R(x)$ with $p$, retrieving the old receipt requires **one common left inverse** valid across all payloads. A different inverse for each $p$ works only if the relevant extra information is supplied. Retrieving the entire old receipt can be stronger than preserving the particular old public tests. [Release.Extension](../../proofs/agda/RecordGeometry/Release.agda) checks these distinctions.

### Commuting commitments need not be locally cancellable

Store the old comparison $R(a,b)=a\oplus b$. After C joins, retain just $L(a,b,c)=a\oplus b\oplus c$. Entries stay immutable in the registry. All combinations are possible and additions commute. The carrier of the receipt cannot distinguish the following histories.

| A | B | C | Current receipt | Old comparison |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 |
| 0 | 1 | 1 | 0 | 1 |

The name C alone cannot recover the old result. Supplying C's actual bit allows cancellation by XOR. Alternatively A and B can reissue their comparison without C. The code is a counterexample to a logical implication from independence. It would be **inadmissible** if the old offline comparison had been promised permanently. This example concerns exact XOR, separate from the relative audit below.

There is a positive converse. For commuting updates, if a last addition can always be undone with a specified token, that token can remove the contribution of the same entry through any subsequent additions. Move its update to the end by repeated exchanges and apply the last-step rule. [Release.Fold.remove](../../proofs/agda/RecordGeometry/Release.agda) proves this for arbitrary finite suffixes. Commutation extends a supplied cancellation rule. It cannot supply the missing token or authorize its use.

## 2. A surviving old right can select a ring without any release operation

Use the same experiment as [the local-right study](local_right.md). Each station has an independent primary bit. It is entitled to check a proposed list of its partners' bits locally. The checker must accept the true list and its simultaneous complement, and reject one change from either. Larger discrepancies are unspecified. Lists of size less than two require no comparison. Each station can be asked after preparation. No hidden payload is free.

Also retain the independent recovery demand. After any one station disappears the survivors must be able to recover every primary by forwarding their retained records. Compare complete installations by the sum of their fixed-width local payload reserves beyond their own primaries. Use the same preparation limit of two forwarding rounds. This is a comparison of complete solutions to a binding demand, not a claim about which optional edges will be offered.

**Forward preservation theorem.** At every station with $d\ge3$ partners, suppose just one nonconstant local judgment on a proper subset of the same current inputs was independently established and is still executable. Fix all other side information. Two possible assignments on that subset must require distinguishable old replies. The current full-list check must also work. Then the station needs at least four receipt states.

**Proof.** Choose two assignments distinguished by the old question. Hold all remaining bits fixed except for one partner outside the old subset. Vary that bit independently in each assignment. The old question separates the two groups. Within each group the full-list test separates the two cases, since they differ in exactly one place. Hence four states are necessary. The holder need only be able to choose which question to ask. No repeated use of a receipt is required. $\square$

For an old relative audit it suffices to fix one proposed list as the old question. Its true version and a one-bit change give the two forced replies. A new issuer can be excluded from that old judgment even though its own release was never contemplated.

**Network consequence.** For $n\ge4$ the minimum is $n$ bits, uniquely on a ring, assuming no extra individual read is required at degree two. A leaf would need $n-1$ bits, since failure of its only partner isolates it. A degree-two station needs one bit. Every higher degree needs at least two by the theorem. Equality therefore requires a connected graph of degree two everywhere. A ring attains it by storing the XOR of the two partners' bits at each station. After one loss a surviving neighbor combines that XOR with the other neighbor's live bit. The surviving path distributes the answer.

This uses ordinary **forward preservation of a real old check**. It requires neither all possible sublists nor a counterfactual reordering of the issued agreements.

### Why independence can still miss the premise

Consider a batch protocol. Each promise enters the register independently. Online reads persist. Any subset could have been closed, but the actual batch closes just once. Only that closing act issues the local group checker. A smaller batch that *could* have closed never produced an earlier local right in this history. After a dispute the surviving parties can issue a fresh certificate from their unchanged records.

The [two-hub example](local_right.md#the-fixed-list-alternative-admits-networks-of-diameter-two) survives this protocol at one bit per station. Each of an even number of outer stations has both hubs as partners. The hubs each hold the parity of their whole list. All one-loss reads work. A hub cannot recover the comparison of its first two entries from parity. A different implementation can retain only that first comparison in the four-outer-station example, but then it fails today's full-list audit. It is the **coexistence** of the two enforceable duties that excludes both implementations.

An expired test, an old test of unrelated values in yesterday's batch, and an audit that was always conducted by the central registry do not establish the theorem's premise. A continuing test issued as a rule for each fresh batch does, if it applies to the same entries and remains at the same holder.

## 3. How much of the list must a continuing receipt preserve?

### One real order of signings suffices

Suppose partners arrive one at a time. At every length $2,\ldots,d$ the same holder receives a relative audit of that prefix, and every earlier check stays available on the same entries. Nothing in the contracts names an arbitrary subset.

**Theorem.** Equal final receipts imply equal partner vectors up to simultaneous complement. The minimum final reserve is $d-1$ bits.

**Proof.** For two possible vectors with the same receipt, orient the second so that their first bits agree. If they ever differ, take the first difference at position $k$. The claim formed from the oriented second prefix must be accepted there and rejected at the first vector, since exactly its last entry differs. This contradicts equality of the receipt. Thus there are at least $2^{d-1}$ states. Storing $x_i\oplus x_1$ for $i=2,\ldots,d$ suffices, with the checker accepting precisely true and complemented prefixes. $\square$

[Release.Prefix.Audit.only-complement](../../proofs/agda/RecordGeometry/Release.agda) checks the separation proof. Even the rejection of just a last-position flip suffices. This argument uses the actual sequence. Independent acts having a different possible order would not, by itself, give the holder any of those other receipts.

**When is there an executable restriction?** If the holder can run the old checks repeatedly, start a candidate list with zero. At step $k$ append a trial zero and run prefix check $k$. Keep the zero on acceptance and substitute one on rejection. The candidate was already correct up to the chosen orientation on the first $k-1$ entries. The question always lands in a mandatory case, so unspecified answers are never needed. After $d-1$ checks the holder can calculate any surviving comparison and implement a new relative audit on any sublist. This does not grant a legal power to release a signer. A single-use interface can also enforce the state bound without licensing this sequence of calls.

### Admitting one more partner can expose the absolute values

Now require the holder to prepare the next full-list check using **only its current receipt and a fresh raw bit** $b$. No earlier issuer may be consulted and no relative encoding of $b$ against an old value is supplied.

If $x$ and its complement shared a receipt, appending the same $b$ would produce identical states. But $(x,b)$ and $(\bar x,b)$ differ by one entry after complementing one list. One full-list claim would require opposite verdicts. This rules out the last ambiguity. Together with all prefix rights the current minimum becomes $d$ bits. Retaining the raw entries attains it.

If a holder may simulate adding zero on a copy, the relative decoder also becomes an absolute reader. Ask the new checker about the reconstructed list followed by zero. Acceptance means the original first bit was zero. This requires an executable simulation or a permitted real extension. The counting proof requires only the possibility of the same extension from both histories. Supplying $b\oplus x_1$ instead would let the holder extend a relative receipt, but computing that input already involves an old entry.

### The exact cost follows the number of active audits

More generally, let $S_1\subsetneq\cdots\subsetneq S_m$ be the distinct nested lists whose audits are still live, ending at today's list. Set $s=|S_1|\ge2$. The minimum fixed-width reserve for these tests alone is

$$
B_{\rm sealed}=m+(s\bmod 2),\qquad
B_{\rm extendible}=m+(s\bmod 2)+1 .
$$

Here “extendible” means ready for the one additional raw bit above. The prices minimize over checkers satisfying the stated guarantees, including the freedom to coordinate answers outside the specified cases. An inherited exact verdict or a visible proof object can cost more. These are capacities at the current boundary. Temporary storage during construction is a separate question.

**Lower bound.** Fix a first-list assignment $a$. In each later block $S_j\setminus S_{j-1}$ vary one bit. Any two resulting words are separated at the first block in which they differ. This gives $L=2^{m-1}$ distinct states. For the extendible case include the complement of every word as well. The same first-difference test separates distinct classes up to complement, and the pending raw update separates opposite orientations. Now $L=2^m$.

When two first-list words differ in one position up to complement, their two sets of $L$ states are disjoint by the first test. Thus at least $2L$ states are needed. If $s$ is odd, exactly $2L$ states cannot suffice. At that price the two sets must be complements in the available state space, alternating at every single-bit change. Now change $s-1$ bits. This returns the same set after an even number of changes, although the two first-list words differ in one place up to complement. The first check requires disjoint sets. This forces one more fixed-width bit.

**Upper bound.** Partition $S_1$ into two nonempty odd-sized blocks if $s$ is even, three if odd. Keep one parity per block and one further parity per later block. To verify a proposed prefix, accept its block parities or those of its complement. A single error reverses one block, whereas complementing the list reverses at least the first two. The two cases cannot coincide. A raw new bit can be appended as a singleton block. For a sealed receipt, normalize the first parity to zero by jointly complementing the inputs if necessary. That toggles a known set of odd-sized blocks and saves one bit while preserving every verdict.

| Rights retained at size $d$ | Sealed | Ready for another raw bit |
|---|---:|---:|
| All prefixes from length two | $d-1$ | $d$ |
| Only the present full list, $d$ even | 1 | 2 |
| Only the present full list, $d$ odd | 2 | 3 |

The last two rows also have a continuing implementation when expired audits need no longer work. At even size keep $x_1$ and the parity of the remaining odd-length block. At odd size append the fresh singleton as a third block. On the next arrival merge the last two blocks and the fresh bit by XOR. This uses the issuance order. The next section tests whether that freedom matters.

## 4. If the order really disappears, even expiring audits can be expensive

At size five the cheap checker above uses the blocks $\{1\},\{2,3,4\},\{5\}$. Against the all-zero claim it accepts changes at 2 and 3 but rejects changes at 1 and 2. Both cases have two errors. Both are outside its mandatory cases. Relabelling the history together with the original signing order preserves this behavior.

Consider a stronger interpretation of independent issuance. The final **total observable verdict** $V(x,z)$ on truth $x$ and claim $z$ depends on no distinguished party, history of arrivals or private tie-breaking data. Require

$$
V(\pi x,\pi z)=V(x,z)
$$

for every permutation, even on the cases left unspecified by the minimum audit. All lists and claims are possible. The holder advances by raw inputs alone.

**Theorem.** If growth from $d$ partners to $2d+1$ is supported under these conditions, the current holder must distinguish all $2^d$ assignments, even if no earlier audit survives. This is a sufficient growth horizon, with no claim of minimality.

**Proof.** At final size $2d+1$, identify words with their sets of ones. Fix a word $X$ with $d$ ones. Its entire row of answers to claims cannot coincide with that of any $Y$ except $X$ or its complement. Otherwise there are two positions equal in $Y$ and different in $X$. If no such pair existed, $X$ would be constant on the two value classes of $Y$, making it constant, identical or complementary. Swapping the positions fixes $Y$, so permutation invariance and row equality would identify $X$'s row with that of a one-element exchange of $X$. Renaming would then identify every pair of $d$-subsets related by one exchange. Such exchanges connect all $d$-subsets. But two disjoint $d$-subsets differ in $2d$ positions, a single error up to complement. The audit must distinguish them.

Now suppose two distinct current words $x,y$ share a receipt. Append the same $d+1$ raw bits to both, with exactly $d-|x|$ ones, where $|x|$ counts the ones in $x$. The first extended word lies in the middle layer. The other is different and cannot be its complement because they share a suffix. Equal initial states and identical updates force equal final rows, contradicting the first part. $\square$

The suffix witnesses a collision. No actor has to know the hidden word in order to pick it in actual history. This is also not an automatic consequence of Law 1. Retaining a legitimate order or distinguished role and transporting it along a renaming is weaker than forgetting that structure. If only correctness on the mandatory claims is public, the cheaper implementation remains a control.

## 5. Can the departing party itself rescue a cheap receipt?

Suppose the holder and the departing party can use **all** their stored data and communicate arbitrarily before the remaining list is certified. No other party takes part. Require the relative audit on the survivors for at least one designated departure at each station of degree at least three. This is a separate route to the same ring minimum, even without old prefix rights.

At a putative network price of $n$ bits, [the fixed-list argument](local_right.md#the-fixed-list-alternative-admits-networks-of-diameter-two) gives one spare bit at every station and even degrees. At a station of degree $d\ge4$ the bit is neighbor parity up to recoding. Fix the primary bits of the holder and departing partner. The survivor list $y$ has odd length $r=d-1\ge3$.

For each $i$ let $g_i$ flip every survivor except $i$. This preserves parity and so preserves the holder's entire view. Yet $y$ and $y\oplus g_i$ require different verdicts on the claim $y$, since the second differs in one place from its complement. The departing partner's one remaining spare bit would have to toggle at every such step. Applying each $g_i$ once returns to the start, since every coordinate flips $r-1$ times. The number of steps is odd. One bit cannot alternate around this closed walk. Interaction cannot help identical joint inputs.

Thus high degree is still excluded at the minimum, even if the departing party cooperates. A ring attains $n$ as before. This is a capacity result for bilateral release. A dispute in which the departing signer will not cooperate has even fewer resources.

**Sharp side-information check.** Given the holder's parity, a supplement fixed before seeing the claim needs at least four possible states for this one named departure. Suppose three colors sufficed to separate every edge $y\leftrightarrow y\oplus g_i$. Number them modulo three. Assign each directed step the integer $+1$ or $-1$ matching the color difference modulo three. Around any four-step commuting square the sum is even, between $-4$ and $4$, and divisible by three. It must be zero. Exchanging adjacent generators therefore preserves the sum. Walk through all generators twice and sort the steps into adjacent identical pairs, which cancel. Twice the sum on the original odd closed walk must be zero, impossible for an odd number of unit steps.

Four states suffice for the survivor audit. Give the first three surviving positions the two-bit labels 01, 10, 11 and any remaining positions pairs of identical nonzero labels. XOR the labels of the ones. Complement preserves the result because all labels sum to zero, and any one change alters it. This construction presupposes access to the surviving entries when the supplement is made. It prices a replacement receipt for a single departure, not a whole network of simultaneous release rights. A registry asked directly for a verdict *after* seeing the claim is a different service.

## 6. What the checks establish

[Release.agda](../../proofs/agda/RecordGeometry/Release.agda) checks the common inverse criterion, the commuting cancellation theorem, the parity counterexample and the prefix separation theorem. The capacity, symmetry, graph and bilateral arguments here are analytic. [verify_release.py](verify_release.py) checks all 63 nested schedules through seven partners, all their input and claim words, the sequential decoder through ten partners, the retirement update through nine, and the odd-walk controls through nine survivors. It separately tests possible identical answer rows under permutation symmetry by propagating equality constraints between truth-and-claim orbits through eleven final positions. The six-station graph check uses the proved local lower bound and checks the recovery construction on each of the 60 minimum labelled cycles.

**Next priority.** Identify the first event at which a group audit actually becomes a continuing right. Compare an individually issued acknowledgment that must survive the next signature with one final group seal after all independent entries. Hold the individual claims, final online service and public signing order fixed. Can an already authorized client of the unfinished register require a nonconstant local judgment on those same entries? Without such a client, independence alone still permits a single final seal.
