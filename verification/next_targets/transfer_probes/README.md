# Transfer probes from proposal v1.4: results

**Answer.** Neither probe is well posed as written. Repaired, each gives one finding the theorems do not contain.
1. **Exceptions.** Networks learn the rigid rule from few examples and never work out the second half of a swap from the first. A learner that
   already knows exceptions are swaps could; from one half-shown swap alone, the data do not say so. A shown exception also damages the rule on inputs one bit away.
2. **Broken symmetry.** The width a network needs follows how many frames must be told apart, not the size of the group. Under a cost on weights, the extra
   frame bit is not forced: it appears gradually, once its use is worth its price.

Exploratory work on small networks and finite tables. It says nothing about the physics. Design and faults: [PLAN.md](PLAN.md).

## Probe 1: a rule against a rule with one swapped pair

24 fresh tasks per cell. m50 = random examples for half the networks to be right on every input. [95% intervals]

| K | Best possible, rule | Built-in symmetry | Network, rule | Network, rule + swap | Share of domain (rule + swap) |
|---:|---:|---:|---:|---:|---:|
| 5 | 3.8 | 4.4 | 12.5 [11.7, 13.1] | 29 | 0.91 [0.87, 0.93] |
| 7 | 5.2 | 5.8 | 24.8 [22.7, 26.1] | 107 | 0.84 [0.78, 0.90] |
| 9 | 5.6 | 6.0 | 37.8 [34.5, 41.9] | 358 | 0.70 [0.65, 0.81] |

| Test | Result | Verdict |
|---|---|---|
| 1a Rule | Network needs 7.3 times the optimum at K=10 [6.6, 7.8]. Growth K^1.77 [1.68, 1.90] against K^0.62 [0.51, 0.73] for the optimum | pass |
| 1b Completing a half-shown swap | 0 of 714 networks, and 0 of 96 after 20,000 steps. With up to 48 full swaps as evidence, 1% at most (chance is 0.8%) | pass |
| 1c Exact recovery | At least 0.70 of the domain was required at K=6 to 9. K=9 gave 0.699 | **fails, narrowly** |
| 1d Damage next to a shown exception | Error at one bit's distance: 49% at K=7, 24% at K=8, 5% at K=9. Zero at three bits. Without an exception: 0% | pass |
| 1e Strong grokking of the rule | 14 of 2,952 runs, and 1 of 96 long runs | pass (none to speak of) |

**Certain in advance:** missing an exception never shown, and any learner needing 29% of the domain for even odds. A learner that never completes swaps needs 71%.
**Informative:** 1a, 1b, 1d. Because the network is also wasteful on the rule, its gap at K=9 is 9.5 times, against 27 for the best learner.
"Grok one and not the other" was not seen: the rule arrives with little delay, and completion never arrives.

## Probe 2: a generator that breaks complement

Relabelled generator sets keep the same group, order and cycle types. This separates broken symmetry from class count and from group size.

| Test (K=3 unless stated) | Twice the classes | Broken symmetry, same classes | Larger group | Verdict |
|---|---:|---:|---:|---|
| 2a Smallest width at 99% (24 classes: about 2) | +2.1 [1.9, 2.3] | +0.6 [0.3, 0.8] | -0.7 [-0.9, -0.5] | pass |
| 2b Smallest number of bits (24 classes: 5) | +4.8 [4.1, 5.4] | +1.0 [0.2, 1.7] | -0.8 [-1.3, -0.2] | pass |
| 2c Hidden effective rank at width 16 | x1.12 [1.11, 1.13] | x1.02 [1.00, 1.03] | x0.98 | pass |
| 2d Accuracy at K=4, width 10 | -0.21 [-0.22, -0.20] | -0.12 [-0.14, -0.10] | not run | pass |

- The counting bound rises by exactly one bit. Trained networks needed about five bits more, so most of the "jump" is training difficulty.
- Broken symmetry does cost something of its own, but only with many classes. After dropping two faulty relabellings (post hoc): +0.07 width at 24 classes and
  +1.5 at 48 [1.1, 1.8]. A likely reason, untested: tables that respect complement have half as many independent entries.
- With the proposal's own generators, mean width went from 2.0 to 2.4 at K=3 and stayed at 1 at K=2.
- Breaking complement does not always add a bit. In 12 of 105 cases at K=3 another hidden symmetry survives. We drew two: both needed a width of 2 to 3, and the one also run with bits needed 5, as other 24-class sets do.
- **Dial (2e, pass).** We weighted the queries that need the extra bit by eps and priced the squared weights at lambda. Use of the bit rose
  smoothly (largest step 0.30 on a 0 to 1 scale) and started at eps proportional to lambda^1.03 [0.99, 1.08]. Exactness demands the bit at any eps above 0.

**Certain in advance:** the class counts, and the rise in output rank of a network that is always right. **Informative:** 2a to 2e.

## Limits

- One architecture and optimizer, fixed budgets. Smallest width means "found by this training", not "possible".
- Modular tasks were not tested. K=4 was too hard for a 99% width, so only accuracy is reported there.
- Dial intervals cover training seeds on one task. Proportionality to lambda is over one decade.
- The first probe 2 run crashed before giving results (Amendment 1). No independent reviewer saw the design.
- The coordinator repeated 1b and 1d with separate scikit-learn code: 0 of 72 completions, neighbour error 65%, 29%, 2% and 1% at K=6 to 9.
- `recheck.py` shares no code with the main runs: 0 of 20 completions, 23 of 63 neighbours damaged, and the same width pattern.

## Commands

`python3 p2_groups.py` (class counts), `python3 confirm.py p1` (8 min), `python3 confirm.py p2` (13 min), `python3 analyze.py`, `python3 recheck.py`.
Raw rows: `results_p1.json`, `results_p2.json`. Every number: `analysis.txt`. Development scripts: `dev/` (run with this folder on `PYTHONPATH`).
