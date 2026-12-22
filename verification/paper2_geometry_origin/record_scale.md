# One scale for Law 2: bits of record kept for a promised service

21 December 2026 · Draft, not yet reviewed · [Checks](verify_record_scale.py) · Tests [pending.md](pending.md), [order_replay.md](order_replay.md), [routing.md](routing.md) and [A49](../probes_a/a49.md)–[A51](../probes_a/a51.md)

## 1. The scale

This section was written before any of the tests below were run.

**Promise.** A triple: a holder, a question, and the access the holder has when the question arrives. The question is fixed only up to a recoding of its answers.

**Cost K.** The least number of extra bits that must be kept so that every old promise and every new one can be honoured. Minimize over all implementations. Add up separate memories. A holder who can still reach a shared record when asked needs no copy. A holder who is cut off needs its own.

**Gain G.** The number of answer bits newly guaranteed, summed over holders and over distinct questions. A question whose answer was already fixed contributes nothing.

**Enough.** An open offer is sufficient when G ≥ θK. Both sides are in bits, so θ = 1 is the only value that adds no exchange rate. A binding debt is sufficient when it is discharged.

**Better.** Among sufficient prime offers prefer the largest G/K. Ties stay open. The weaker order, more service at no greater cost, is reported as a control.

**Why gain is counted question by question.** For a holder who is cut off, the least record is the logarithm of the number of distinct answer tables ([standby.md §2](standby.md)). If gain were measured the same way, gain would equal least cost for every such service and nothing would ever be selected.

**What this removes.** The separate prices a, b, v (ring), λ, τ (lattice) and the changing choice of order.

**What it leaves open.** Which promises are on offer. The scale prices a menu of promises. It does not supply one.

## 2. Verdicts

| Result | On this scale | What it still needs |
|---|---|---|
| Only rings finish connected | **Fails** on either way of counting an audit | Links that cost nothing to record, and an audit that counts as one question however long the list is |
| Commuting calls win, giving flat lattice neighborhoods | **Holds**, for every rival call at 1,228 sites | The replay promise held by about a quarter of the stations or more, and the G/K order |
| R + αR² is excluded | **Not decided**, and slightly favored if its own questions count | A separate premise that the empty-space metric slice is a complete record |

## 3. The ring

The published band is $b+a/2\le v<2b$. On the scale a reserve bit costs $b=1$ and one answer bit is worth $v=1/\theta$.

An audit can be counted in two ways. A sealed roster can be one question, as in [pending.md](pending.md). Or each proposed list can be its own question, which is the literal reading of §1. The ring fails on both.

**One question per roster: at θ = 1 no cycle forms, at any population.** Here $v=b$, so $v<b+a/2$ for every link cost $a>0$. [Routing §1](routing.md) shows that no prime step then closes a cycle. A station with one partner cannot seal, so no connected installation is completed.

**No other θ rescues the band.** Each end must record which partner it has, so $a=2\log_2(n-1)$, which exceeds 2 for every $n\ge4$. The band is then empty. At five stations θ = 1/3 does permit cycles, but 15 of the 27 completed graphs are two triangles sharing a station.

**One question per proposed list: cycles form, rings do not complete.** A roster of $d\ge3$ partners then answers $2^{d-1}$ questions, so long rosters are favored. At θ = 1 with a 4-bit link the only completed connected graph on five stations is the one with every pair linked.

**With free links the ring returns, on the first reading only.** At $a=0$, θ = 1 and one question per roster, the completed connected graphs on five stations are exactly the 12 rings. With one question per proposed list, other shapes also complete.

The search is a separate implementation from [verify_open_rosters.py](verify_open_rosters.py) and reproduces its four published five-station counts.

## 4. The flat lattice

A station keeps its next hop forward and backward for each call, $\lceil2\log_2(n-1)\rceil$ bits. That is 21 bits at 1,228 sites, the same for every permutation. A station promised late replay also keeps $B(G)$ bits.

| Bits of service per bit kept, 1,228 sites | Commuting | One-bit | 12 effects | All others, upper bound |
|---|---:|---:|---:|---:|
| Every station can replay | **28.05** | 27.09 | 24.04 | 20.27 |
| One holder can replay | 28.05 | 28.38 | 28.62 | 28.94 |

* **Who holds the promise decides the result.** Commuting calls win once 307 of the 1,228 stations hold it. The [published contract](order_replay.md) has a single holder, and there commuting calls lose.
* **The required fraction shrinks with size.** On the one-bit family it falls from 0.52 at 124 sites to 0.096 at 14,164. It scales like $\log n/\sqrt n$, so a single holder never suffices on large members of that family.
* **It holds for large populations at every fixed stage.** Let every station replay, let $k$ calls be installed with worst delay $D$, and let the best commuting addition reach $D'$. By [routing.md §4](routing.md), $D=\Theta(n^{1/k})$ and $D'=\Theta(n^{1/(k+1)})$. A noncommuting addition costs at least $c+1$ bits, $c=\lceil2\log_2(n-1)\rceil$, and gains less than $D$. Commuting wins once $D-D'>cD'$. This holds for large $n$, since $D/D'$ grows as a power of $n$ and $c$ as its logarithm. Several calls at once cost at least $2c$ and also lose.
* **The gain measure is not critical.** Counting a delay promise for each recipient separately gives the same winner. The threshold becomes 421 stations.
* **The order is critical.** Under "more service at no greater cost" the commuting and one-bit calls are incomparable and both stay eligible.
* **The live-correction route is unaffected.** With at most three correction hops, [order_replay.md §7](order_replay.md) selects commuting calls without any receipt.

**The number of directions depends on population.** At θ = 1, with every station able to replay, growth stops at two directions for the primes 503, 1,009 and 2,003, and at three for 3,001 and 4,001. All tied histories agree. The volume bound puts a fourth direction near $3\times10^5$ sites and a fifth near $6\times10^7$. Three is therefore a range of sizes and not a limit.

## 5. R + αR²

**The scale alone does not reject it.** At error $2^{-16}$ the theory keeps 17, 26 or 29 extra bits, depending on how well $H$ is known. In return it answers two further questions, the values of $R$ and $\dot R$, worth 16 bits each. So G/K is between 1.10 and 1.88.

**Fixing the question rejects it.** If the only promise is the next metric slice, vacuum GR needs no extra record and R + αR² does. That promise is an added premise.

**Outside empty space that premise proves too much.** Take ordinary GR with $a=H=1$ and vary the share of radiation. Shares 0, 1/2 and 1 give $\dot H=-3/2,-7/4,-2$. The metric slice fixes the energy density and not the pressure. The same rule would reject a universe containing both dust and radiation. For $F>0$, R + αR² is also equivalent to GR with one scalar field, so a general ban on extra initial data would ban scalar matter too.

**A defensible form.** "In empty space the metric slice is a complete record." This is narrow and independent of the scale. It should be stated as a premise.

## 6. What this changes

* The scale replaces five free prices and three different orders with θ, one order and a declared list of promises.
* The lattice result needs one new premise: no privileged record holder. Every station, or at least a fixed fraction, has the same rights.
* The choice of G/K as the order is still a choice. Nothing here derives it.

**Use in the papers.** Paper 2, "One cost scale for Law 2", adopts this scale, states the two premises and withdraws the ring claim. The overview guide matches it.

## 7. Verification boundary

Exhaustive: the five-station searches, all permutations at 1,228 sites (24·307 low-storage calls directly, the rest by the bound in [order_replay.md §4](order_replay.md)), and all shifts at the five primes with rivals bounded by volume. Proved in the cited notes: the no-cycle step and the quotient bound. Estimates: the sizes at which a fourth and fifth direction appear. Nothing here is formalized in Agda.

~~~powershell
python verification/paper2_geometry_origin/verify_record_scale.py
~~~
