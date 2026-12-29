# Does Law 0 give everyone the right to replay?

22 December 2026 · [Agda module](LawZeroReplay.agda) · Follows [Strengthened Law 0](LawZeroStrong.md) · Bears on the lattice premise in [One scale for Law 2](../../../verification/paper2_geometry_origin/record_scale.md#4-the-flat-lattice)

**No. Law 0 gives every viewpoint room for the record, but not the news of what happened.** Paper 2 selects commuting, lattice-like routing if every station is owed the right to replay a completed batch of calls on a later input. The [strengthened Law 0](LawZeroStrong.md) looked like a possible source for that right. It holds in worlds where nobody has it.

## The right has three parts

| Part | Does Law 0 supply it? | Result |
| --- | --- | --- |
| **Room** for a correct code, usable on any later input without help | Yes | [`room`](LawZeroReplay.agda#L218): once anyone holds the sites, everyone else later holds a type with a code for every map of sites |
| **Delivery** of the events the code must describe | No | [`not-implied`](LawZeroReplay.agda#L919), [`not-excluded`](LawZeroReplay.agda#L923) |
| **Memory** of what was delivered | Law 0 is silent | Granted in full below. Without it, a laboratory [again and again](LawZeroReplay.agda#L512) sees nothing at all |

## One world, two orders of turns

Both cases use the [growing world](LawZeroStrong.agda#L693): the same lawful histories, the same held types, the same acts selected by Law 2. A laboratory sees the last entry and the audited entry when it is its turn. Only the order of turns differs. Law 0 asks no more of it than that [each hands over to the other again and again](LawZeroReplay.agda#L480).

| Order of turns | Law 0 | Who learns what |
| --- | --- | --- |
| Alternating | Holds | [Everyone can replay everything](LawZeroReplay.agda#L496) |
| Four turns in a row each | Holds | In every run of four (starting at $1 \bmod 4$), three consecutive calls ($4j+1, 4j+2, 4j+3$) are never seen or quoted by the other laboratory; the Agda proof exhibits [two of them](LawZeroReplay.agda#L706) |

In the second case the other laboratory [cannot replay those two calls](LawZeroReplay.agda#L761), whenever they differ and their order matters. This holds

- however long it waits, and for arbitrarily late batches,
- with perfect memory of all it saw, did and quoted, and of whose turn it ever was,
- even if it is told how often each call occurred.

If the calls are permutations, there are also batches of six calls that [neither laboratory can replay](LawZeroReplay.agda#L835). So Law 0 guarantees the right to no share of the viewpoints, however small.

## What is missing

Law 0 says that no event is ever finally beyond checking. It does not say by whom. The missing clause is

> Every event is eventually put before every viewpoint: it was that viewpoint's own act, or the viewpoint must later quote it.

- With this clause and memory, [the right follows](LawZeroReplay.agda#L227). Every viewpoint comes to hold a code for each batch that is correct on every history it cannot rule out.
- The clause [does not follow from Law 0](LawZeroReplay.agda#L928) and is [compatible with it](LawZeroReplay.agda#L490).
- The exact condition is that [every event becomes known to every viewpoint](LawZeroReplay.agda#L150). Without a public summary it is [sufficient](LawZeroReplay.agda#L160) and [necessary](LawZeroReplay.agda#L171) for replaying all batches of all calls.
- **No fixed audit schedule can supply this clause for every fair order of turns** (checked in Lean 4 on branch `liam/next-targets`, `verification/next_targets/turn_orders/TurnOrders.lean`): for any schedule fixed in advance that audits every event again and again, there is a fair order in which one laboratory never learns events 0 and 1 and cannot replay them if their order matters, even with the tally.
- **Deterministic turn-indexed reads versus bounded-state reporters and random audits** (checked in Lean 4 on branch `liam/next-targets`, `verification/next_targets/replay_followup/CAPACITY.md` and `verification/next_targets/finite_controller/FINDINGS.md`): an audit indexed solely by global time can miss a laboratory forever. A deterministic alternative is to keep the two compulsory quotations fixed and add an indexed read to `Setting.sees`, driven by that laboratory's own past turns (part of its inherited local history under `Alike`, not charged to the instantaneous sight alphabet): this achieves universal replay across all fair orders with an exact minimum of **3 bits (8 signals)** on the mover's turn (preserving `FiniteViewpoints.hidden`), or **2 bits (4 signals)** when turn gaps are bounded (bound unknown). If instead the mechanism choosing the read address has to track turns itself without external turn history, under a fixed finite report alphabet and state count $q(t)$, repeated delivery is possible precisely when $q(t) \to \infty$ (with one extra sight bit sufficing); if $q(t)$ repeatedly returns to a fixed bound, exact universal replay with a per-batch tally holds precisely for commuting calls. Separately, if every bit used for replay must also pass through a compulsory quotation (`Reaches-all`), `no_fixed_schedule` still rules out fixed audit schedules, leaving fresh public random audits (giving an almost-sure guarantee for each independently fixed fair order) or commuting calls.

In the formal version the time of the later quotation is fixed in advance, so that the viewpoint knows which event it is quoting.

## Commuting calls need none of this

If the public summary says how often each call occurred, commuting calls can be replayed by everyone in [every world that meets Law 0](LawZeroReplay.agda#L939). Conversely, if that holds for two calls, [they cannot fail to commute](LawZeroReplay.agda#L943). For finitely many sites this means that they commute.

This suggests a second route to the lattice. Suppose replay must be safe in every world that Law 0 allows. Then only commuting calls qualify, whatever a bit costs and however many stations share the right. That is still a demand on the calls and not a consequence of Law 0.

## Limits

- The premise in Paper 2 stays a premise. This result says what would have to be added to derive it.
- The missing clause makes replay possible for everyone. That it is also *owed*, so that its record counts as a cost, is a reading and not a theorem.
- Viewpoints stand for stations, and bits stand for calls. The model has two laboratories and not 1,228 stations.
- "Can replay" means that all histories compatible with what the viewpoint knows give the same effect. Any procedure that replays correctly needs this.
- The order of turns is set by hand. Neither Law 0 nor the Law 2 selector in this world chooses between the two orders. Another law might.

## Checks

```powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/Wall1/LawZeroReplay.agda
```

Checked with Agda 2.8.0, also with `--ignore-interfaces --warning=error --inversion-max-depth=150`. There are no postulates. Eight altered copies were rejected, among them: a run of four turns with one turn given away, the pair of calls moved by one event, one laboratory acting for ever, and a clause that lets a viewpoint take its turn without quoting the event.
