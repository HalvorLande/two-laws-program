# The turn memory needed for exact replay

**A single deterministic reporter with some fixed finite output alphabet can support a noncommuting pair on every fair order exactly when its allowed number of states tends to infinity.** Here the reporter may inspect the log and clock for free. It must track turns itself. With growing capacity one extra bit per active report suffices. The result is conditional on this division of information.

## Contract

Two labs each move infinitely often. The public schedule is independent of the binary writes. On each turn the mover receives the tip and global audit quotations and a finite extra symbol, and knows its own write. Off-turn observations are blank. The receiver remembers the schedule and all its observations. Every interval must eventually have a unique action on every starting input among compatible histories. There is no delay bound. A query gives start, length and optionally its single B count. There are no rolling totals, feedback to the sender or query-specific transmissions.

Let q(t) ≥ 1 bound the number of possible reporter states before turn t on all runs. Time t and the writes are separate inputs. For the lower bound the reporter can even use the entire future **write** stream. It sees the current mover but can consult earlier turns only through its state. It can update on both labs’ turns. The constructive reporter reads only past writes. The symbol count excludes the two mandatory bits and own write.

| Public information for each interval | Exact condition for some fixed finite alphabet and reporter |
|---|---|
| B count | q(t) → ∞ or A and B commute |
| Length alone in addition to start | q(t) → ∞ or A = B |

At fixed finite capacity a billion symbols per turn still leave the same obstruction. A budget dipping to two states infinitely often also fails, even with arbitrarily high peaks. A budget eventually staying above each integer succeeds, however slowly it grows. This measures retained information about turns. It places no bound on computation, index width, the log, the observer's memory or the global clock.

**Repeated delivery has exactly the same memory threshold.** [Repeated.lean](Repeated.lean) proves Controller.recurring_iff. Even if we require every old bit to be identifiable from a single arbitrarily late visit, one extra bit suffices when q tends to infinity. The original two quotations remain available. Making this extra sight a compulsory quotation would be a change to the act contract.

## Checks and scope

* [Growth.lean](Growth.lean) proves Controller.classification for a designated lab. [Controller.lean](Controller.lean) and [Thin.lean](Thin.lean) prove the lower bound. [Menu.lean](Menu.lean) gives one fair order defeating a whole countable list of finite-state reporters. [Advice.lean](Advice.lean) verifies the one-state construction when the rule can depend arbitrarily on the order.
* [PROOF.md](PROOF.md) explains the proof, both-lab extension, computable orders, and why a stream of public random choices changes the question. Those extensions are written arguments. [FINDINGS.md](FINDINGS.md) relates the other three investigations.
* Lean 4.28, no Mathlib. The final build rejects warnings, errors and sorryAx. Development required fixes to elaboration, the direction of batch equality and induction hypotheses. No theorem was accepted on the basis of a failed build. [controls.py](controls.py) independently checks 131,072 finite cursor cases, public sampling and the price arithmetic. Those are exploratory exact checks. They cannot establish infinite-time behavior.

Run from this folder. Set LEAN to the executable and TARGETS to the directory containing turn_orders/TurnOrders.lean if needed. The scripts use the local Lean 4.28 toolchain and the sibling turn_orders directory, falling back to ~/two-laws-program/verification/next_targets if needed. Sibling replay_followup and replay_algebra supply earlier proofs.

```sh
sh check.sh
python3 controls.py | diff - results.json
sh verify_all.sh
```

This is a conditional theorem in the growing-log model. Law 0 does not specify this memory boundary. No claim of physical necessity or priority is made.
