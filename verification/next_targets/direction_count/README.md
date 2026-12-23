# How many directions does the cost scale select?

23 December 2026. [Plan](PLAN.md). Computed target for `verification/paper2_geometry_origin/record_scale.md`, Section 4.

**Answer.** Both published estimates hold among commuting calls: a fourth direction starts to pay near 3 × 10⁵ stations with separate hops
and near 4 × 10⁴ with the shift alone. Three is a window of about two decades in n, not a stable number. Two corrections: tied histories
do **not** agree near a crossover, and with separate-hop records the fourth step at prime n goes to an order-sensitive call, not a direction.

## The rule
A ring of n stations has shifts S, starting with {1}. Delay D is the diameter of the circulant graph. One more call costs c bits per station:
⌈2 log₂(n−1)⌉ for separate hops, ⌈log₂(n−1)⌉ for the shift alone. A saved hop is worth m bits. The call is sufficient if m(D−D′) ≥ θc. The largest G/K wins,
so among shifts the least new diameter wins, and every tie is followed. Only **τ = θc/m** matters. Exactly three are selected when D₃−D₄ < τ ≤ D₂−D₃.

## Window for exactly three (θ = 1, commuting calls)
Below 6,000 every n was tested. Above, zone ends are the first and last mixed sizes among those sampled.

| Record, message | Starts (50% point; mixed zone) | Ends (50% point; mixed zone) | Decades |
|---|---|---|---:|
| Separate hops, 1 bit | 2,680; 2,478–2,965 | 3.1–3.2 × 10⁵; 289,141–350,888 | 2.1 |
| Shift only, 1 bit | 680; 468–685 | 3.6–3.9 × 10⁴; 26,293–42,069 | 1.7 |
| Separate hops, 2 bits | 680; 468–685 | 3.6–3.9 × 10⁴; 26,293–42,069 | 1.7 |
| Shift only, 2 bits | 140; 132–265 | about 5,000; from 2,100, not closed at 6,000 | 1.5 |

- Fresh sizes, separate hops, three / ties split / four: 260–280k 14/0/0, 280–300k 6/6/0, 300–320k 1/11/1, 320–340k 0/6/3, 340–370k 0/2/10.
  Primes and composites show no clear difference.
- A fifth direction with shift only and 2 bits first pays between 1.0 and 1.6 × 10⁵ (sampled ties). The formula puts it near 2 × 10⁶ for the two middle rows and 4 × 10⁷ for the first.

**Formula.** D_k + ½ ≈ g_k (k! n/2ᵏ)^(1/k), with g₂ = 1, g₃ = 1.11, g₄ = 1.21 set on the pilot. It predicted 3.2 × 10⁵ and 4.2 × 10⁴ and passes the 25% test.
Roughly the window runs from 2τ² (plus a slower correction) to a little over τ³.

## Sensitivity
| Change | Window for three, 1-bit messages |
|---|---|
| θ = ½, separate hops | 680 to 3.6 × 10⁴ |
| θ = 2, separate hops | 1.25 × 10⁴ to 2.7 × 10⁶ (end from the formula) |
| θ = 4, separate hops | 6 × 10⁴ to 2.4 × 10⁷ (end from the formula) |
| Average delay, separate hops | about 6,900 to 10⁶ |
| Average delay, shift only | about 1,600 to 1.35 × 10⁵ |

Any price that is constant or logarithmic in n gives a window of 1 to 4 decades. A price of (log₂ n)³ just reaches 6. At θ = 1 the formula with ideal volumes selects 6 directions at 10¹² stations and 61
at 10¹⁸⁵. Three stays forever only if τ grows like a power of n strictly between 1/3 and 1/2 (routing.md, Section 5). One reading tried afterwards charges
each record bit for the hops it is held, K = cD′. By extrapolation it gives 14 to 16 decades, from about 10¹⁰–10¹². It passes the 6-decade line, but it is a changed rule that no premise supplies.

## Order-sensitive rivals
- **Prime n, start of the window:** the step to three is certified against every order-sensitive call at all tested primes, except separate hops with 2 bits at 23 primes from 727 to 937.
- **Prime n, shift-only 1 bit:** the fourth direction is certified too.
- **Prime n, separate hops:** calls x → ux win. With 1 bit they win at all 5 tested primes where a fourth step pays (257,053 to 832,339). With 2 bits they win at 17 of 24 primes in
  20,000–50,000: every one from 27,253 up, 6 of them before a fourth shift pays. By the formula shifts win again only near 2 × 10⁶.
- **Multiples of 4, step 2 → 3:** a one-bit order-sensitive call beats the best third shift at 51 of 60 sizes (95% interval 74–92%, separate hops, 1 bit). The published table uses primes only.
- Bundles of two shifts are excluded by volume at every tested size.

## Exact and bracketed
- **Exact:** every n from 5 to 6,000; 180 of 192 sizes from 10⁴ to 6 × 10⁵; 120 fresh sizes in the two upper zones. Every shift and every tied history was tried, so no volume bracket was needed.
- **Sampled ties:** 12 of the 192, and all 24 five-call sizes. Each followed history is exact, but unanimity is not.
- **Heuristic:** average delay above 3 × 10⁴. The search gives an upper bound on the best mean, within 2% of the volume minimum.
- **Existence only:** rivals at 3 → 4 use 100 or 400 random u. **Extrapolated:** everything marked formula.

## Checks and failures
- The published table is reproduced with all ties. A separate bitset search agrees in all 170 comparisons (n up to 2,003). `rivals.c` gives the published one-bit delay 18 at 1,228.
- `growth()` drops tied histories with a worse next diameter. At n = 300,007 that loses the one tied history (387, 67, 30) that reaches four. It would not print a wrong count there:
  given these delays, its guard against order-sensitive calls stops it with a failed assertion. Its five published sizes are unaffected. (Corrected: we first wrote that it would report three.)
- Failed runs: a 16-bit overflow hung the first pilot above n = 131,070, and another spoiled the first average-delay scan. Both were fixed and the scan rerun.

## Known mathematics (from memory, not checked)
- Two shifts can always come within about one hop of the volume minimum.
- The best degree-6 circulants reach n ≈ (32/27)D³ and the best known of degree 8 about D⁴/2. That would make jointly planned D₃ about 6% and D₄ about 11% smaller than the greedy ones here.

## What this says about space
Nothing directly. It is a property of a routing model on a ring under chosen prices. Three depends on the size and the price, so this route does not explain three spatial dimensions.

## Commands
```
for p in greedy mean rivals; do clang -O3 -mcpu=native -o $p $p.c; done
python3 check_small.py
for s in small large dense five mean rival23 rival34 rival34b; do python3 scan.py $s 3; done     # about 40 minutes
python3 analyze.py; python3 mean_table.py; python3 rival_table.py; python3 certify_primes.py; python3 readings.py
```
