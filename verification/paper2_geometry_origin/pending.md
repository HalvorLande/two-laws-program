# What must a commitment enable before the group closes?

[Research overview](README.md) · [Continuing local rights](release.md) · [Agda proof](../../proofs/agda/RecordGeometry/Pending.agda) · [Information checks](verify_pending.py) · [Network checks](verify_open_rosters.py)

A clerk registers A's entry and lets A choose where the collective result will go. A can exercise this power immediately. It says nothing about the value A deposited. Another clerk can answer questions about that value now, but only while connected to A. Neither arrangement necessarily gives the clerk a way to check a partial list alone.

**An optional open step has to earn its place now. Its contribution can be an enforceable operation that reveals no entry.** A blank step justified solely by hoped-for future use fails the open test. A step discharging an existing obligation has a different justification. The stronger claim that every signature must leave the same holder with a continuing, independently exercisable judgment about the signed values fails.

There is a positive alternative. If even two already authorized answers can fall due together, their joint delivery can change the price of the final seal. In one regime this pressure selects a ring among completed connected histories, without postulating any earlier local audit. It does not guarantee completion.

## 1. What the two laws require at the moment of entry

[Paper 0, §5](../../papers/foundations_reality.tex#L376) permits comparison by a present structural opportunity. Whether anyone will eventually take it up is unavailable. The [open branch of the formal selection test](../../proofs/agda/Wall1/TwoRegimes.agda#L117) makes a more specific choice. Fix an external test language and let $E_H(q)$ mean that question $q$ can actually be served at history $H$, under its declared conditions. An open proposal $x$ must satisfy

$$
\exists q\quad E_{H+x}(q)\ \land\ \neg E_H(q).
$$

It must also clear the burden threshold, be admissible, have no sufficient proper component and be unbeaten. The host supplies the test language, scale and admissible decompositions. In this implementation the host also supplies **weakening**, the preservation of the old tests. Across a chain of such steps, the gains therefore persist and are distinct. This gives a real positive answer for that model. [Marginal](../../proofs/agda/Wall1/Marginal.agda) rules out replaying an old service as a new one. [OpenExtension](../../proofs/agda/Wall1/OpenExtension.agda) distinguishes installing a service from merely calling one already installed.

Three limits follow.

* A privately repaired index may settle a binding obligation without conferring a new public right. Restoring the promised service is sufficient if it fully settles the active demand. The two laws do not license inventing that demand to pay for an otherwise silent entry.
* Using an existing registration service need not be an independently selected extension of that service. An unfinished part may instead be integrated in a jointly indispensable package. If one part already suffices on its own, adding the rest to that same proposal fails primeness.
* The public beneficiary, lifetime, inputs and required access conditions matter. A right to query a live issuer is compatible with a completely uninformative receipt after separation. A button still labelled “check current list” can acquire new arguments as the list grows. It need not preserve a right to check the old list. [Coherent integration](../../papers/foundations_reality.tex#L470) also permits a later authorized withdrawal while preserving the historical fact of the original undertaking.

### A counting test for when a particular holder must gain something

Consider a proper prefix of a batch with $k$ independently integrated open steps in one fixed, cumulative language. Suppose at most $M$ initially missing tests could be gained there **without** furnishing a nonconstant local judgment about the current entries to the intended holder. Count each service once, including all other beneficiaries, metadata operations and remote services in this allowance. If $k>M$, some actual step must furnish the holder such a judgment. The gains of different steps are disjoint by weakening. More generally replace $k$ by the sum of the minimum numbers of gains required at those steps.

To apply the [surviving-right theorem](release.md#2-a-surviving-old-right-can-select-a-ring-without-any-release-operation), the judgment must persist to closure, concern a proper part of the same inputs and still be exercisable by that holder. This argument is a diagnostic on a history, not a license to inspect the future when selecting an offer. One online read per entry can already use up the whole bound with $M=k$.

## 2. A real operation can be available while all values stay hidden

Fix independently variable named binary deposits. A successful registration both binds a fresh bit and activates a control to select either of two recipients of the eventual joint answer. A choice takes effect immediately as a successful write to a routing record. Writing before registration is refused. Repeated writes can change the route. Other registrations preserve it. On a complete list the registry can compute the XOR and send it along the chosen routes. Closing is a call on the register when its inputs are present. No forecast that it will actually occur is used.

With the same names, order and routing choices, every assignment of the hidden bits has precisely the same public view until the closing call. All old commands depend only on that view. [Adaptive replay](public_replay.md) therefore cannot expose a nonconstant payload judgment at the holder. Changing one bit still changes the required collective answer at fixed values of all others.

[Pending.agda](../../proofs/agda/RecordGeometry/Pending.agda) checks the newly executable control, its persistence under independent registrations, the hidden-value collision and the routed two-entry calculation. The following price and decomposition tests are separate.

**Try the cheaper placeholder.** Give the binding write and route activation one unit of setup burden each. Offer every subset of these parts at vacant slots. Allow two units for each newly executable service. Price is per installed operation here, not a claim about an optimal memory encoding of XOR.

* If the scored operation merely sets a destination, activation alone suffices. The hidden entry is an unnecessary addition, and the combined proposal fails primeness.
* If the scored operation designates a **presently bound contribution**, an empty slot cannot deliver it. Two different fresh deposits would otherwise leave precisely the same state for every later completion but demand opposite collective results. No outside source may supply the missed bit later. A bare deposit confers no routing power. The pair of parts is sufficient and prime. Different slots give incomparable new controls. Every order of independent registrations qualifies.

Specifying a bound contribution is substantive. To avoid relying on an opaque option, give each issuer a permanent connected read of its fresh bit instead. That service is immediately usable and distinguishes its two values. A legal history with no prior requests and a cut before prefetch leaves the holder unable to recover the bit alone. If prefetch and retention were promised, their capacity would have to be charged. Both countermodels allow a first local group audit only at closure.

## 3. Two individually usable rights need not be jointly usable

Suppose a station has $d$ partners with independent fresh bits. At readiness it retains a fixed-width local receipt. Its full-list audit must accept the actual list and its simultaneous complement, and reject a one-bit change from either. Other verdicts are unspecified. This is the [same relative audit](local_right.md#3-one-omitted-agreement-already-changes-the-price-of-a-third-partner) as before.

Compare two contracts for the existing online rights. In one, distinct requests may take separate turns. In the other, one fixed pair of partners can be exercised together, with just **one source-dependent bit in total** arriving after the request. There is no other free information in routing, silence, time or addresses. For a lower bound even a joint provider knowing the whole list may choose that bit. For the upper bound below a single named partner's reply suffices. The local list audit itself receives no late assistance. This experiment is separate from recovery after the physical loss of a station.

| Partners at a seal | Separate reply slots | One fixed pair jointly due in one reply slot |
|---|---:|---:|
| Two | 1 bit | 1 bit |
| Odd, at least three | 2 bits | 2 bits |
| Even, at least four | 1 bit | 2 bits |

The separate-slot column follows from the earlier [parity argument](local_right.md#why-the-fixed-list-can-be-cheap) and the two-bit odd-list construction in [Release §3](release.md#3-how-much-of-the-list-must-a-continuing-receipt-preserve).

**Lower bound for joint delivery.** For each of the four settings of the requested pair, varying a third bit must give two different receipts. Otherwise the true list in one case is an undetectable one-bit change in the other. This gives at least eight incidences of a pair setting with a receipt. A fixed receipt can serve at most two pair settings with one more bit. At least four receipt states are necessary. [Pending.Joint.no-one-bit](../../proofs/agda/RecordGeometry/Pending.agda) checks the decisive three-input obstruction.

**Attainment.** Number the requested partners 1 and 2. Store

$$
x_1\oplus x_2,\qquad \bigoplus_{i=3}^{d}(x_i\oplus x_1).
$$

Compare these checks with the proposed list. A change to either named entry flips the first bit, and any other single change flips the second. A simultaneous complement changes neither. A late reply giving $x_1$ recovers the pair. At degree two the first bit alone suffices.

### The storage burden can arise without any earlier local judgment

Here is a control even stronger than the counting bound. For even $d\ge4$, let $p$ be the parity of the full list. Store $(p,x_1)$ if $p=0$, and $(p,x_2)$ otherwise. Parity supplies the full audit. One additional bit $x_1\oplus x_2$ from the joint provider supplies the missing member of the pair.

**No nonconstant function of any fixed proper subset is determined by this receipt.** Pick an omitted coordinate $i$. Flipping only $i$ must leave any such function unchanged. Starting from parity zero, that flip can link either stored second bit at parity zero to either stored second bit at parity one. Choose $x_1,x_2$ appropriately and adjust an outside bit to get the initial parity. The four receipt states are therefore linked by equalities that force any such function to be constant. The receipt does sometimes disclose one individual value. It does not guarantee the same named partial judgment in every case.

Conversely, require that **at every reachable receipt both values of each of the two named bits remain possible**. With one late bit at most two pair settings fit. They must be either $00,11$ or $01,10$. Thus their comparison is already determined locally. Given the finite codebook the holder can compute it without the late reply. No audit of a proper sublist was inserted as a separate client. The pointwise ambiguity condition, simultaneous deadline and access to the decoder are extra premises. Neither this computation nor possession of the receipt automatically grants authorization to publish the result.

## 4. Test the entire history, including rival offers

Could the two-hub counterexample actually grow one eligible act at a time? Starting from isolated stations, the [earlier online-only model](locality.md) cannot add an edge inside a connected component. It earns no new read. We therefore have to check the last links as carefully as the first.

### The offer grammar and prices

Start with $n$ unlocated, named stations. They can form any reciprocal links. A link makes eventual online delivery possible along paths. A station may separately **seal** its current partner list once it has at least two partners. This publishes one local relative audit on that roster, usable on fresh batches. No later link may touch a sealed station. Sealing is a commitment to a fixed service domain. It is optional, with no discharge debt in this experiment.

Offer any nonempty bundle of links and seals. Links in a bundle take effect before its seals. Test every proper subset from the original history, with the roster and cost it would actually have there. A seal on too small a list is inadmissible. The gains are newly reachable ordered online pairs and newly executable audits identified by station and exact roster. Clients can check a sealed list in isolation. Connected reads alone never supply that guarantee. Existing reads and audits persist.

A link costs $a>0$ once. Each additional reserve bit costs $b>0$. Allow $v>0$ units per new service. Require positive gain and $v|\Delta|\ge C$. A sufficient proper part defeats primeness. Prefer a superset of new services at no greater cost with at least one strict comparison. The two versions differ only in the reply obligation of a compliant seal in §3. The joint version designates one pair at each station when sealing. All choices have the same price. The baseline already permits sequential reads. We count the seal once under either specification. Valuing the deadline upgrade as a second independent service would change the economy.

### With separate turns a two-hub network can grow lawfully

Use $a=1,\ b=2,\ v=3$. Two hubs U and V have $m$ outer stations, $m\ge4$ even. No hubs or roles are specified to the selector. These names describe a possible run.

1. Link U to every outer station, then link V to one of them, A. Each link joins components, opens at least two reads, and is prime and unbeaten. An early seal of U was already eligible after the second link. It was never taken. A link bundled with that sufficient seal, or with a seal made possible by that already sufficient link, fails primeness.
2. Seal U and A separately. Both have even degree. They earn their own named audits for the price of one bit each.
3. For each remaining outer station B, offer the link V–B **together with** B's seal. The link alone opens no online read. B alone has only one partner and cannot seal. Together they unlock an audit at price $a+b=3$. Any rival covering that same named audit must include the same link and seal. Any further addition costs more.
4. Seal V. All lists are now frozen and no offer remains.

The result is $K_{2,m}$ of diameter two. All $2m+3$ steps have a real, continuing public gain. Most importantly, U's incident links were independent open steps with immediate, payload-sensitive online reads. No old local test of a proper part of U's roster was ever issued. The last $m-1$ links at V are *jointly* actualized with an outer station's seal. Counting them as independent standalone gains would be incorrect.

For comparison, grow any path, join its ends together with one endpoint's seal, then seal the other stations. Its last link has the same primeness witness. This ring and the two-hub network are both terminal under the same rules. They each reserve $n$ bits, though the two-hub network pays more link setup charges. Both can also answer every read through a single station loss by the earlier parity construction. That final check is a diagnostic. No future recovery bonus was awarded along the way.

### With joint delivery there is a price interval in which only rings can finish connected

**Conditional selection theorem.** Let $n\ge4$. In the joint version, if

$$
b+\frac{a}{2}\ \le v < 2b ,
$$

there is an eligible run completing a connected installation. Every such completed connected installation is a cycle. Here “completed” means that every station has sealed. Some maximal histories never reach this condition.

**Exclusion.** A seal with at least three partners costs $2b$ and earns one service. It fails alone. In any sufficient bundle, deleting this seal alone saves $2b$ while losing only $v$ in allowance. Other links and seals are unchanged, so the remaining part is still sufficient. Such a bundle fails primeness. Every actualized seal must therefore have degree two. Since its incident links are frozen, a connected completed graph must be a cycle.

**Existence.** Grow a path by bridges. Each opens at least two reads and $2v\ge a$. For the last link there are two cases.

* If $v\ge a+b$, include one endpoint's seal. The link and the seal are separately insufficient at that history. Any rival covering the new audit must include both.
* If $b+a/2\le v<a+b$, include both endpoint seals. Neither endpoint could seal alone. The shared link plus either seal fails separately, while the three commands cost $a+2b\le 2v$. Every rival covering both audits must include all three commands.

The remaining degree-two seals qualify singly. This argument uses only present profiles and prices. It does not assign a coordinate or optimize the eventual shape.

**Where the bounds matter.** If $2v\ge a$ but $v<\min(2b,b+a/2)$, no eligible run can create its first cycle. Any bundle containing a cross-component link has a sufficient bridge as a part. A cycle-creating offer must therefore use internal links and earn its gains from seals. High-degree seals are excluded as above. If $v<b$ no degree-two seal can cover even itself. Otherwise a degree-two seal needing no new incident link is already sufficient on its own. Each new link in a prime bundle can therefore help pay for itself through at most two new seals, at total surplus $2(v-b)<a$. The first cycle is unaffordable. At the other boundary, with $a=1,b=2,v=4$, both hub seals can afford two bits. The two-hub run returns under joint delivery. The joint obligation alone therefore does not force a line or ring.

### Lawful histories can still halt early

At $a=1,b=2,v=3$ grow a star on six stations. Its center can never afford a joint seal. Pair off four leaves with new links and seal each pair's members, leaving one unpaired leaf. That leaf has no new partner available. The history is connected, maximal and unfinished. Alternatively, build and freeze two disjoint triangles before linking them. Every station has sealed but the components have no way to meet.

[The search](verify_open_rosters.py) rechecks all proper parts and uses profile inclusion, not an endpoint or degree ranking. For five labelled stations it visits all reachable states, merging only histories with the same graph and frozen rosters. Initial pair designation is immaterial to subsequent prices and operations. For the larger witnesses all potentially dominating bundles are checked up to the candidate's total price, since every command costs at least one unit.

| Reply rule | $(a,b,v)$ | Reachable five-station states | Completed connected terminal graphs | Unfinished terminal states |
|---|---|---:|---:|---:|
| Separate turns | $(1,2,3)$ | 4,053 | 37 | 205 |
| Joint | $(1,2,3)$ | 3,313 | 12, all rings | 180 |
| Joint | $(2,2,2)$ | 1,011 | 0 | 125 |
| Joint | $(2,2,3)$ | 1,883 | 12, all rings | 160 |

These counts measure possibilities, not relative probabilities. At six, eight and ten stations the program checks explicit histories and every loss and input assignment on the completed examples.

## 5. Which pairs actually have to be usable together?

The two-party deadline in §3 is deliberately weak. For a general workload, draw a graph $H$ on the $d$ named entries at one receiver, with an edge for each pair that can fall due together. This is a graph of contractual requests, independent of the graph of stations. A single entry may always be requested. One further reply bit can be obtained from a joint provider that knows the batch and the request. Price the advance storage for these reads alone, before imposing the separate full-list audit.

| Receipt condition | Exact advance bits |
|---|---:|
| No restriction on individual disclosure | $d-\alpha(H)$, the minimum vertex cover size |
| Every entry has both possible values at every reachable receipt | $d-c(H)$ |

Here $\alpha(H)$ is the largest number of vertices with no requested pair among them, and $c(H)$ counts connected components including singletons.

**Proof.** Fix one receipt and let $F$ be its possible input words. The [late reply criterion](standby.md) requires at most two different projections of $F$ on each requested pair. Keep just the coordinates that vary within $F$. Adjacent varying coordinates must agree throughout the class or disagree throughout it, since both binary projections must be nonconstant. Choose one representative per component of the induced graph on varying coordinates. Their bits determine the rest. These representatives are independent in $H$, so $|F|\le2^{\alpha(H)}$. At least $2^{d-\alpha(H)}$ receipts are needed. Store every bit outside a maximum independent set. Each requested pair has at most one missing bit.

If all coordinates must vary at every receipt, the whole graph enters the argument and $|F|\le2^{c(H)}$. Store the comparison of each coordinate with a chosen representative in its component, omitting the representative's own comparison. The late reply supplies an orientation. Flipping the whole component gives the same receipt and changes the value of every member. Both bounds are attained. $\square$

For a star of requests the two prices are one bit and $d-1$ bits. For all possible pairs both prices are $d-1$. [The exact checks](verify_pending.py) enumerate every one of the 65,535 nonempty receipt classes for four inputs and every one of the 64 pair menus, including both bounds and their encoders. They also test placeholders, the two-bit audit construction and the absence of a fixed proper-subset judgment in the switched receipt.

## 6. Scope and next question

[The Agda module](../../proofs/agda/RecordGeometry/Pending.agda) proves the registration separation and the lower bound for the joint pair. The election of eligible bundles, the graph price interval and the general storage formulas are mathematical arguments with finite checks. No assumption of eventual completion, three-dimensional geometry or irreversible physical isolation has been derived.

**Next priority.** If two continuing claims are individually guaranteed, can exercising the first postpone the second without altering the original commitment? Fix the same public calls, deadline, and channel, then compare serial scheduling, a right to refuse deferral and a prior reservation for joint use. Distinguish independence of the *values* from independence of the *acts of exercise*. That is where an additional public obligation could arise without explicitly asking the holder for a partial-list audit.
