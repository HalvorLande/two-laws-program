# Wall 1 · Independence and the cost of flat growth

[Seven-page supplement](../../../output/pdf/wall_1_independence.pdf) · [LaTeX](../../../papers/wall_1_independence.tex) · [Joint theorem](FlatIndependence.agda) · [Finite audit](../../../verification/wall1_independence.py)

## What is refuted

Consider the claim that **every** indefinitely continuing history with the founding judgments $\mathcal U_0,1,\star$ and both laws of [Paper 0](../../../papers/foundations_reality.tex) must eventually require a general small product, a general small sum, an informative circle or the fixed-jet payment. The following interpretation is a counterexample. It supplies the continuation space, public experiments, inherited contracts, decomposition, order and prices that the laws leave open. It does not derive those choices from the three acts. It does not decide entailment for a prescribed stronger native calculus, or prove independence in both logical directions.

The signature of operations, size of each small carrier, number of heads and local work per write are bounded. The immutable data and the number of usable public instances grow. If “bounded” includes **total** lossless memory, this example gives an obstruction instead. At depth $n$ exactly $2^n$ distinguishable future behaviours occur. Even with the depth supplied, a lossless fixed-width binary state needs at least $n$ bits.

## A lasting choice

A public seal asserts the current tip and a second old answer, then supplies one free bit. The empty boundary reads zero. The audit cursor descends one position each time and returns from the root to the new tip. Every old bit must be cited again after any chosen time, on the actual run, for every stream. The two possible new tips already impose disjoint requirements at the next step. Erasing the old claims from the public alphabet would erase this test of future language. The experiments below independently test the new capability.

**Even a lamp suffices.** Hide all three fields and show only the conjunction of the audit and the fresh bit. The [shared-window theorem](FlatIndependence.agda) chooses a later time for an old position **before** quantifying over all streams. At that time light is possible exactly when the old bit is one. Darkness is always possible. Thus even a run of darkness followed by one flash can distinguish two histories. This is a statement about possible outcomes. An actual stream can stay dark forever.

| File | What to check |
| --- | --- |
| [FlatHistory](FlatHistory.agda) | Root, seal constraints, integration, all finite logs and the paths of arbitrary streams. |
| [FlatRecurrence](FlatRecurrence.agda) | `Stream.binding` gives a later compulsory citation for each position and each lower time bound. |
| [FlatResidual](FlatResidual.agda) | Distinguishing futures survive arbitrary equally long further extensions. |
| [FlatCapacity](FlatCapacity.agda) | A fixed probe for each prefix forces injectivity. `probe-minimum`, `bit-limit` and `address-limit` bound exact summaries. |
| [FlatMachine](FlatMachine.agda) | Writer at $n$, cursor at $a$, standby at $n-a$. Away from zero the last two move by $-1,+2$. At zero the standby advances once and takes over. No head jumps. |

The cost model charges bounded cell operations at the heads with finite control. It assumes simultaneous access at the heads. It gives no uniform bound on arbitrary old queries, long-distance communication in a spatial realization, or the time Agda spends normalizing the specification.

## Why the two laws hold in this interpretation

**Constitutive Law.** The rooted order and the two distinguishable orientations determine the presentations. Simultaneously relabelling the data, probes and boundary and then decoding recovers the same tests and transitions. Closed queries have a total finite evaluation. A fresh append preserves all earlier values, Unit computation and comparison answers. Two exposed old readings suffice for the compatibility check. No deferred repair is used.

**Selective Law.** The inherited contract survey is inhabited and fulfilled. The open branch of the existing [two-regime selector](TwoRegimes.agda) therefore applies at every stage. Rivals include idle, malformed and arbitrarily long finite proposals. Dependency-respecting proper parts are strict prefixes. Idle adds nothing. Every admissible multiwrite has a sufficient first write. Exactly the two legal single seals are prime and eligible, with equal gains and costs, under either positive policy. Every actual mark extends the log permanently and changes admissibility. The laws license the choice conditionally. An arbitrary stream supplies the marks.

| File | What to check |
| --- | --- |
| [FlatPorts](FlatPorts.agda) | At a stored position $i$, a probe $u$ gets the answer $[u_i=b_i]$. Two probes can agree on **every** old answer and differ at the new port. No postprocessing of the old answers distinguishes them. |
| [FlatControl](FlatControl.agda) | Concrete contracts, implementations, closed comparison, typed answers and preservation. |
| [FlatSelection](FlatSelection.agda) | `Stage.characterize` and `Stage.winner` cover the whole offer grammar. The critical test uses the [marginal counting interface](Marginal.agda). |
| [FlatTransport](FlatTransport.agda) | Relabelling and a conditional extension to larger menus. A rival covering the fresh test must pay at least its price and at that price supply no strictly larger gain for `Enlarge.unbeatable` to apply. |
| [FlatStress](FlatStress.agda) | `no-batching` rules out all nonempty batch lengths in the low-efficiency control. |

The challenger can provide any finite pattern. Clients can compute on all previously exposed answers. They have no raw access to an unseen column of the challenge. The gain here counts extensional public services on that interface. A policy crediting only new generic declarations can saturate on a fixed schema. The model makes no identification with the native checker's declaration count.

## Price and gain at depth $n$

| Stabilization | Credited services | $\gamma$ | $\kappa$ | $\gamma/\kappa$ |
| --- | --- | ---: | ---: | ---: |
| One local update | Individual matches | $1$ | $1$ | $1$ |
| Replay after each write | Individual matches | $1$ | $n+1$ | $1/(n+1)$ |
| Replay after each write | Individual matches and unordered two-way conjunctions | $n+1$ | $n+1$ | $1$ |

There is one independent bit in **all** three rows. The last counts distinct useful functions. Taking the two inputs equal represents a singleton. For the middle row a batch of $k>0$ writes gains at most $k$ independent matches and costs $\sum_{j=1}^k(n+j)$. Once $n\ge d$, even $d\gamma\ge\kappa$ fails. This control charges each intermediate stabilization. A single shared scan would be a different policy. Paper 0 specifies no numerical threshold.

## What self-containment buys

- [FlatTypes](FlatTypes.agda) starts with only Unit and its point. The first write makes a two-answer sort available. Weakening keeps all earlier values. Four distinguishable Boolean functions and four ordered pairs cannot fit into any single small carrier at a positive stage. At the root degenerate Unit instances are possible. Paths in small carriers are unique and the identity jet admits direct transport. There is no compulsory moving loop or fixed-jet deficit.
- [FlatReplay](FlatReplay.agda) implements the eligibility test using a circuit on old and proposed answers plus list shape. The initial control and cursor mechanism belong to the transition system. After the first write two separate response wires suffice to replay every unary Boolean body. `one-impossible` excludes storing all such bodies as values of **one existing small type** even with an arbitrary decoder.
- [FlatIndependence](FlatIndependence.agda) combines the checks. `independence` takes any stream to one coherent `History`. `Step` certifies every transition. `read-new` and `fresh-service` concern the actual successor. `direct` supplies a simultaneous implementation. `deletion` rules out triggers that would require its failure.

A demand for one reusable code with application forces at least four values here. A discrete four-entry table already handles this finite test. To force general dependent products one still needs an independent reason why arbitrary changing families must be represented uniformly across contexts. This is the next activation question. [A stronger Law 0](LawZeroStrong.md) supplies such a reason for finite families, as tables. Uniformity across contexts remains open. The projection track remains frozen.

## Replay

Run from the repository root with Agda 2.8.0 and Python 3. The full repository run additionally uses the [Paper 1 prerequisites](../../../verification/paper1_two_regimes/README.md).

```powershell
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/Wall1/FlatIndependence.agda
python verification/wall1_independence.py
& .\verification\paper1_two_regimes\verify.ps1
```

The standalone Python check enumerates 8,191 prefixes through depth 12 and separates all 11,180,715 equal-length unordered pairs. A separate 100,000-step trace tests the head schedule. The unbounded assertions use the proofs above.
