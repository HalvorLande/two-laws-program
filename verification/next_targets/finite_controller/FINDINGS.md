# Replay after the fixed audit result

29 December 2026 · Two Laws working note · Source snapshot cfa8b03420720d1719abdcfd8ffcf22944abcdbd

**The missing assumption is who tracks turns.** A deterministic rule with a growing counter can put every event before every lab repeatedly, even when the labs take turns arbitrarily rarely. If the reporter has to track turns itself and its state budget keeps returning to a finite bound, no fixed finite message width suffices. With one tally per queried interval, exactly the commuting pairs survive in that regime.

## The change to the replay argument

The [current discussion of delivery](https://github.com/HalvorLande/two-laws-program/blob/cfa8b03420720d1719abdcfd8ffcf22944abcdbd/proofs/agda/Wall1/LawZeroReplay.md) correctly rules out a fixed schedule of audited positions for every fair order. Its proposed alternatives overlook deterministic responses to past turns. There are two distinct questions. Can one design an interface that works for every turn order? Must every interface allowed by Law 0 support the desired service? The second quantifies over weak interfaces as well. The first allows the designer to add an indexed read.

**Suggested replacement after the fixed-schedule theorem**

> An audit indexed solely by global time can miss a laboratory forever. A deterministic alternative is to index an extra audit by that laboratory’s past turns. In the binary growing log, with a fixed finite report alphabet, access to earlier writes and no external turn history at the reporter, repeated delivery is possible precisely when its permitted state count tends to infinity. A single extra bit per active report then suffices. If the state count repeatedly returns to a fixed bound, exact universal replay with a per-batch tally is possible precisely for commuting calls. A fresh public random audit gives a separate almost-sure guarantee for each independently fixed order.

The new audit can be a sight. Requiring the mover to quote it changes the original two-quote acts. The deterministic positive construction uses known addresses, free indexed reads, arbitrary delay and perfect receiver recall. Receiver access to public turns alone does not give those turns to the reporter. A free query from the receiver carrying its turn count would erase the restriction.

## How this fits the three-bit sight

For the baseline, keep the two original compulsory quotations and add one indexed bit to Setting.sees. A lab can use its own prior visit count to run the extra cursor. With an ordinary growing local counter there is no need to scan the global schedule. The earlier [three-bit construction](../replay_followup/Sight.lean) includes its hidden-history check. The new theorem asks what happens when the mechanism that selects that address must itself retain turn information under a state budget. A finite sight code does not impose that budget. With a fluctuating budget the reset rule also consults the clock and updates at off-turns. Neither construction gives a new legal duty to attest the extra bit.

## What was established

| Change to the contract | Consequence | Evidence |
|---|---|---|
| Any fixed finite reporter alphabet, q(t) possible states before t | q(t) → ∞ suffices even for recurring delivery. Otherwise replay requires commutation with the tally and equality without it. | [Lean classification](Growth.lean) and [recurrence](Repeated.lean) |
| Allow the lab to choose from a countable list of globally bounded reporters after seeing the schedule | One fair order defeats all of them for noncommuting pairs. The hidden writes can differ by reporter. | [Lean diagonal argument](Menu.lean) |
| Give the rule direct access to the schedule | One state and one extra bit suffice. Each computable schedule has such a computable rule. | [Lean construction](Advice.lean) and [computability discussion](PROOF.md) |
| Restrict extra distinctions beyond the quotations to specified local visit counts | Infinitely many such opportunities suffice however sparse. Finitely many leave the commutation requirement. This model grants schedule access. | [Lean dichotomy](../quote_minimality/Minimal.lean) |
| Widen sight to any fixed recent window plus the global cursor | A fair order can hide a swap forever. A large recent window and one indexed read have different effects. | [Lean window proof](../axiom_audit/Windows.lean) and [axiom audit](../axiom_audit/AUDIT.md) |

The new proofs use a designated receiver. [PROOF.md](PROOF.md) gives the two-counter extension for both labs, the computable counterexample for each fixed computable bounded reporter, and the independence needed for random audits. These extensions are written arguments. The audit found no basis in the inspected clauses for charging the reporter's state against the finite sight code or against held types. There is no new Agda verification.

## Independent Paper 2 checks

**Price correction.** The [finite comparison at line 323](https://github.com/HalvorLande/two-laws-program/blob/cfa8b03420720d1719abdcfd8ffcf22944abcdbd/papers/paper_2_the_great_occlusion.tex#L323) combines a price range with a holder count that works at one price. At 1,228 sites, using the project's published gains, strict victory over the one-bit rival requires

    589/c > 596/(c + h/1228), equivalently h > 7 × 1228 × c / 589.

The other published bounds are lower at that threshold. Direct enumeration over all feasible holder counts gives the following.

| Charge c | Minimum holders h |
|---:|---:|
| 11 | 161 |
| 21 | 307 |
| 84 | 1,226 |
| 85 | Impossible |

Suggested wording for the numerical clause

> With all 1,228 stations holding replay rights, commuting wins for every positive integer charge through 84. At charge 21, 307 holders suffice. At charge 11, 161 suffice.

**Geometry correction.** For shortest relation length s, a radius-r grid chart has the right edges when 2r+1 < s. Preserving all travel times when routes can leave the chart requires 4r ≤ s. At 1,009 sites with shifts 1 and 320, the corresponding radii are 21 and 11. Sites 345 and 985 are 42 hops apart inside the larger chart and two hops apart in the network. This leaves the original induced-graph result intact. Even exact grid hops are Manhattan distances. The argument alone supplies no isotropic physical propagation law. See [THEORY.md](../geometry_bridge/THEORY.md) for the proof and [results.json](../geometry_bridge/results.json) for the finite census.

## Priority

First settle whether the intended reporter can inspect the turn history, receive a lab's own visit count, or retain a counter. These options already separate the cases. The next quantitative question is what a **deadline** costs once the reporter has to operate under a specified maximum wait between visits. The present results allow arbitrarily slow delivery. They provide no cost comparison for physical hardware and no derivation of the replay obligation from Law 0.

Run `sh verify_all.sh` in this directory. The script checks all four investigations and the replay algebra dependency, including three numerical comparisons. The proposed manuscript edits are confined to these notes.
