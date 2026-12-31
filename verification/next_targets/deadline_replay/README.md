# What must one receipt remember about every interval?

**The cheapest noncommuting reversible pairs cost exactly one stored bit per two calls.** These are precisely the pairs A,B for which A² commutes with B and B² commutes with A. This includes noncentral examples. Each pair outside this class needs at least log₂(3)/3 ≈ 0.528 bits per call asymptotically if it does not commute. The statement concerns a sealed word of N calls, one record chosen before the question, and all contiguous interval questions. Each question supplies its own symbol histogram. Each answer must be valid on any new input. It holds for both the forward binary and the full four-symbol signed alphabet.

| Calls | Required number of possible records |
|---|---:|
| Commuting | 1 |
| Noncommuting, both squares commute with the other call | Exactly 2^floor(N/2) |
| All other reversible pairs | At least the larger of 2^floor(N/2) and 3^floor(N/3), with the latter doubled if N mod 3 = 2 |

For the middle row, keep the generator type at the even positions, ignoring signs. The histogram gives sign corrections and the generator counts on the other parity of positions. Exchanges at distance two preserve the effect. Conversely, independent two-letter blocks AB or BA give the matching lower bound. In the last row three ways of placing B among two A calls, or the converse, produce three distinct effects. See [PROOF.md](PROOF.md).

**The operational difference is measurable.** On the 1,228-site ring, exact search over the middle row gives best diameter 13, compared with 18 for the central one-bit family and 25 for commuting calls. The diameter-13 family includes F(x)=x+87 for even x and x+61 for odd x modulo 1,228. Its derived group has 614 elements, so under the existing arbitrary-length whole-batch right it costs ten bits. Under the all-interval right it ties the central family for every N. This is why a per-batch receipt cannot be used as a universal price for a different replay service.

* At fixed N=32 and relative price 1/100 per receipt bit, changing only the query right from the whole batch to any interval changes the winners from central noncommuting to commuting. This holds also with 258 holders at a call charge of 21.
* At charge 84 and all holders, the all-interval winners at N=3 are entirely noncentral, with diameter 13. At N≥5 all winners commute. This short-word comparison varies length and does not isolate the effect of allowing interval questions.
* If a deadline can carry 2^17 but at most 2^18 distinct transcripts for N=35, only the first two rows fit. This last implication is conditional on separate delivery assumptions. No one-time final record size alone gives a controller-state bound.

The first two points compare a new fixed-length contract under Paper 2's scoring convention. They leave the published pricing result under its own contract intact. See [ROUTING.md](ROUTING.md) for the reduction and strict inequalities.

## Reproduction

Run these commands in this directory using Python 3 and a shell with diff.

```sh
python3 check.py | diff - results.json
python3 routing.py | diff - routing.json
```

The algebra is a written proof. Both scripts use exact finite controls. The first checks all ordered S4 pairs, signed subwords through length 8 for two ring examples, binary interval clashes through length 8, selected central families and pricing. The second enumerates parity-dependent calls with symmetry reduction, cross-checks all winners from both parity origins, and checks representative diameters from every site. The initial sign error in an assertion is recorded in [AMENDMENT.md](AMENDMENT.md). No Monte Carlo estimation, Agda or Lean check of these results is claimed.
