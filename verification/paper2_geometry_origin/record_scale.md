# One scale for Law 2: bits of record kept for a promised service

21 December 2026 · Reviewed and corrected 22 December 2026; updated 27 December 2026 · [Checks](verify_record_scale.py) · Tests [pending.md](pending.md), [order_replay.md](order_replay.md), [routing.md](routing.md) and [A49](../probes_a/a49.md)–[A51](../probes_a/a51.md)

## 1. The scale

**Promise.** A triple: a holder, a question, and the access the holder has when the question arrives. The question is fixed only up to a recoding of its answers.

**Cost K.** The least number of extra bits that must be kept so that every old promise and every new one can be honoured. Add up separate memories. A holder who can still reach a shared record when asked needs no copy. A holder who is cut off needs its own.

**Which questions count.** Only questions that can be stated without mentioning anything the step introduces.

**Gain G.** The number of answer bits newly guaranteed, summed over holders and over distinct questions that count. A question whose answer was already fixed contributes nothing.

**Enough.** An open offer is sufficient when G ≥ θK. Both sides are in bits, and θ = 1 throughout. A binding debt is sufficient when it is discharged.

**Better.** Among sufficient prime offers prefer the largest G/K. Ties stay open. The weaker order, more service at no greater cost, is reported as a control.

### Why the question must not mention the step

Any record of K bits answers K bits about itself. If such answers counted, every step would satisfy G ≥ K and the test for "enough" would exclude nothing. The [formal selector](../../proofs/agda/Wall1/TwoRegimes.agda#L125) also fixes its tests before any offer.

A step may still answer a question about old entries that nobody could answer before. The search service in Paper 0 earns credit in this way. A new service can also extend an old promise. Keeping that promise is then a cost and not a gain.

The rule is a premise. Nothing here derives it from the two laws.

**Why gain is counted question by question.** For a holder who is cut off, the least record is the logarithm of the number of distinct answer tables ([standby.md §2](standby.md)). If gain were measured the same way, gain would equal least cost for every such service and nothing would ever be selected.

**What this removes.** The separate prices a, b, v (ring), λ, τ (lattice) and the changing choice of order.

**What it leaves open.** Which promises are already in force, and what a saved hop is worth. We count one bit per hop, the length of the message.

## 2. Verdicts

| Result | On this scale | What it needs |
|---|---|---|
| Only rings finish connected | **Fails** at every link price | – |
| Commuting calls win, giving flat lattice neighborhoods | **Holds**, for every rival call at 1,228 sites | Every station, or a large enough share, is owed late replay. The G/K order. |
| R + αR² | **Outranked by GR** wherever both fit the history | Nothing recorded that depends on the scalar |

## 3. The ring

**No prime step closes a loop.** Take a proposed bundle with a new link on a loop of the resulting graph. Drop that link and any new seals at its ends.

* No online read is lost, because the ends of the link stay connected.
* The dropped seals earned nothing. Their audits cover the new link, so the question mentions the step.
* The cost does not rise.

The rest still suffices, and it is not empty because the bundle had a positive gain. So the bundle was not prime. The graph therefore stays a forest. A station with one partner cannot seal, so no connected installation is completed. This holds for every θ, every population and every link price, including zero. It assumes only that dropping a link never raises the cost. It does not matter whether an audit counts as one question or as one per proposed list.

An exhaustive search on five stations agrees at link prices 0 and 4, θ = 1 and 1/3, with both ways of counting an audit. **Control:** if audits of the step's own links are credited, loops return. At link price 0 the search completes the 12 rings. At link price 4 with one question per list it completes the network in which every pair is linked.

The search is a separate implementation from [verify_open_rosters.py](verify_open_rosters.py) and reproduces its four published five-station counts.

## 4. The flat lattice

The gain is faster delivery between existing stations. Late replay is an old promise: a holder can apply any completed batch to a later input. A new call extends it to batches that use the call, so its holders must keep $B(G)$ more bits. The new questions mention the call and earn nothing.

Let each call cost a station $c$ bits. Two ways to keep it:

* the next hop forward and backward, separately: $\lceil2\log_2(n-1)\rceil$ bits, 21 at 1,228 sites
* the shift alone, for a commuting call at a station that knows its place in the ring: $\lceil\log_2(n-1)\rceil$ bits, 11 at 1,228 sites

An order-sensitive call cannot be kept as one shift. Charging it the same $c$ can only favor it.

| Bits of service per bit kept, 1,228 sites, c = 21 | Commuting | One-bit | 12 effects | All others, upper bound |
|---|---:|---:|---:|---:|
| Every station can replay | **28.05** | 27.09 | 24.04 | 20.27 |
| One holder can replay | 28.05 | 28.38 | 28.62 | 28.94 |
| Nobody can replay | 28.05 | 28.38 | 28.62 | 28.95 |

* **The call price is not critical.** If every station can replay, commuting calls win for every $c$ up to 84 bits.
* **Who holds the promise decides the result.** The share of stations that must hold it is $7c/589$: 307 of 1,228 at 21 bits, 161 at 11 bits. The [published contract](order_replay.md) has a single holder, and there commuting calls lose. Equal rights are not enough, because they also hold when nobody can replay.
* **The required share shrinks with size.** On the one-bit family at the higher call price it falls from 0.52 at 124 sites to 0.096 at 14,164. It scales like $\log n/\sqrt n$, so a single holder never suffices on large members of that family.
* **It holds for large populations at every fixed stage.** Let every station replay, let $k$ calls be installed with worst delay $D$, and let the best commuting addition reach $D'$. By [routing.md §4](routing.md), $D=\Theta(n^{1/k})$ and $D'=\Theta(n^{1/(k+1)})$. A noncommuting addition costs at least $c+1$ bits and gains less than $D$. Commuting wins once $D-D'>cD'$. This holds for large $n$, since $D/D'$ grows as a power of $n$ and $c$ as its logarithm. Several calls at once cost at least $2c$ and also lose.
* **Counting each recipient separately** gives the same winner. The thresholds become 421 and 221 stations.
* **The order is critical.** Under "more service at no greater cost" the commuting and one-bit calls are incomparable and both stay eligible.
* **The counting rule is critical.** If the replay answers that a new call creates were credited, the scores would be 28.05 for commuting, 82.91 for one-bit and 122.28 for 12 effects.
* **The live-correction route is unaffected.** With at most three correction hops, [order_replay.md §7](order_replay.md) selects commuting calls without any receipt.

**The number of directions is not fixed.** A further direction pays while the hops it saves are worth its record.

| Directions at θ = 1 | 503 sites | 1,009 | 2,003 | 3,001 | 4,001 |
|---|---:|---:|---:|---:|---:|
| Separate hops, one-bit messages | 2 | 2 | 2 | 3 | 3 |
| Shift only, one-bit messages | 2 | 3 | 3 | 3 | 3 |
| Separate hops, two-bit messages | 2 | 3 | 3 | 3 | 3 |

All tied histories agree at these five sizes. Among commuting calls, a fourth direction starts to pay near $3\times10^5$ sites with separate hops and near $4\times10^4$ with the shift alone, and tied histories can disagree near these sizes (for example at $n = 300{,}007$). Letting order-sensitive calls compete at every step rather than restricting to commuting calls, an order-sensitive call ($x \mapsto ux$) can win the fourth step instead with separate hops at tested primes near $2.5\times10^5$, before commuting shifts win again at much larger $n$. Three is therefore a range of sizes and not a limit.

## 5. R + αR²

**What the extra record buys.** At error $2^{-16}$ the theory keeps 17, 26 or 29 extra bits, depending on how well $H$ is known. They fix $R$ and $\dot R$. These can be read in two ways.

* In a flat expanding universe $R=6(\dot H+2H^2)$. So $R$ and $\dot R$ restate the coming metric slices. In empty space GR supplies those from the present slice with no extra record.
* As values of the scalar that the theory adds, they are questions about the step itself and do not count.

Either way the service is the same and GR keeps less. GR wins even under the weaker order.

**What this does not show.** It is a preference for the smaller record, not a derivation of GR. It applies only where both theories fit the history. A recorded effect of the scalar would reverse it, since GR could no longer account for the history.

**Matter is not excluded.** In ordinary GR with $a=H=1$, radiation shares 0, 1/2 and 1 give $\dot H=-3/2,-7/4,-2$. The metric slice does not fix the share. A history that contains radiation already depends on it, so that record earns its place.

## 6. What this changes

* The scale replaces five free prices and three different orders with θ, one order, a counting rule, one bit per saved hop, and a declared list of promises in force.
* The lattice result needs one premise about promises: every station, or at least the share in Section 4, is owed late replay. [Law 0 does not supply it](../../proofs/agda/Wall1/LawZeroReplay.md). It gives every viewpoint room for the record, but not the news of what happened.
* The counting rule and the choice of G/K as the order are still choices. Nothing here derives them.

**Corrections of 22 December.** The first version credited R + αR² with answers about its own scalar, but gave order-sensitive calls no such credit. The counting rule now applies to both. That version also named the lattice premise "no privileged record holder", which is too weak, and used 21 bits per call as if it were the least record.

**Use in the papers.** Paper 2, "One cost scale for Law 2", adopts this scale and states the premises. The overview guide matches it.

## 7. Verification boundary

Exhaustive: the five-station searches, all permutations at 1,228 sites (24·307 low-storage calls directly, the rest by the bound in [order_replay.md §4](order_replay.md)), and all shifts at the five primes with rivals bounded by volume. Proved here: the no-loop step. Proved in the cited notes: the quotient bound. Estimates: the sizes at which a fourth direction appears. Nothing here is formalized in Agda.

~~~powershell
python verification/paper2_geometry_origin/verify_record_scale.py
~~~
