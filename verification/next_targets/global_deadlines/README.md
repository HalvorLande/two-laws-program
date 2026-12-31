# Continuous replay under a global deadline

**At the fastest possible deadline every noncommuting reversible pair costs the full delivery bandwidth.** Give each lab a turn in every G consecutive times, even at startup. Ask to replay every interval with its own tally by D ticks after its last write. The reporter may read the existing log and remember as much as it likes. It cannot see future writes or customize reports for the query. The receiver has perfect recall. Let h = G−2.

| Service | Deadline D | Extra bits with two dedicated quotations | Total bits if quotation slots can be reused |
|---|---:|---:|---:|
| Deliver all writes | G−1 or later | h | G−1 |
| Replay a fixed noncommuting surjective pair | G−2 | h | G−1 |
| Replay two noncommuting involutions | G−1 or later | ceil(h/2) | No general claim here |
| Worst case over finite permutation pairs | G−1 or later | h | G−1 |

The entries are exact whole-bit minima. Smaller deadlines for raw delivery or noncommuting replay are impossible. Under arbitrary fairness alone no finite global deadline covers either. Commuting pairs replay from the tally immediately.

At G=4 the dedicated model needs two extra bits for a two-tick deadline. With three ticks one extra bit suffices for a noncommuting permutation pair exactly when A² commutes with B and B² commutes with A. This includes both pairs of involutions and pairs with a central commutator of order two. See the [full classification](../deadline_controller/FOUR.md). Irreversibility matters too. A pair whose actions collapse after three writes can attain floor(h/2) extras at the fastest deadline.

**Implication for pricing.** A stateless recent-window sender with an indexed log achieves the full-rate upper bound. Under this contract faster delivery forces bandwidth, without necessarily forcing any retained sender state. The station's own archive and the cost of accessing the log are separate questions. The distinction between a joint signal and dedicated quotations changes the numbers and must be stated.

[GLOBAL.md](GLOBAL.md) gives the contract and written proofs. [Probes.lean](Probes.lean) checks the core three-probe algebra and deadline arithmetic in Lean 4.28. Scheduling, information counting and constructions are written arguments. No Agda extension is claimed.

Run `sh check.sh` here. Set LEAN to the Lean executable if needed. [check.py](check.py) reproduces [results.json](results.json) with the Python standard library. The profiles by G list number of legal length-12 orders, worst raw wait, worst wait until either parity class is available for each interval, and worst wait until either letter of a two-letter query is available using the local alternating rule. Finite controls cover 15,442 sparse cursor comparisons, word actions through length nine, the central order-four construction and the three-probe cancellation on three-site permutations. Of 648 noncommuting input cases, 114 survive the first two probes and zero survive all three.

The first address check rejected my guess that global parity alone meets D=G−2. The last bit can be missing in the opposite parity to earlier holes. That failure led to the three-probe lower bound. The first Lean build needed fixes to unfolding and rewriting. Final reruns pass. The probe census is an additional exploratory check. No sampled results.
