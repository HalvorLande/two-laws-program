# Plan: how many directions does the cost scale select?

Written 23 December 2026, before the scans. Not edited afterwards.

## Rule being tested (restated from record_scale.md, routing.md and `growth()` in verify_record_scale.py)
- Ring of n stations. A call is a shift +-s. State = installed shifts, starting with {1}.
- Delay D = diameter of the circulant graph: most calls needed between any two stations.
- One further call costs c bits per station. Separate hops c = ceil(2 log2(n-1)). Shift only c = ceil(log2(n-1)).
- A saved hop is worth m bits (m = 1 or 2). G = m(D - D'). Sufficient when G >= theta c. Only tau = theta c / m matters.
- Among sufficient prime offers the largest G/K wins, so among shifts the one with the least new diameter. Every tied shift is followed.
- k directions are selected when no further shift is sufficient. "Ties agree" when every history reached through ties stops at the same k.
- Commuting-only count (the published table) is the primary metric. The full rule also admits order-sensitive calls, charged c plus
  ceil(log2 |derived group|) bits, because every station can replay.

## Already seen (exploratory pilot)
n = 503, 625, 1009, 2003, 3001, 4001, 40009, 100003, 200003, 300007, 500009. The published table is reproduced. Brute force agrees for 83 small n.
Pilot rivals: n = 1009, 1228, 3000, 40008, 40009.

## Predictions from the pilot
D_k + 1/2 = g_k (k! n / 2^k)^(1/k) with g_3 = 1.11, g_4 = 1.21 (g_2 = 1). This puts 3 -> 4 near 3.1e5 (separate hops, m = 1) and 4e4 (shift, m = 1).

## Scans
1. Every n from 5 to 6000, full tie tree, four calls.
2. n from 1e4 to 6e5 in 16 equal log bins, 6 random primes and 6 random composites per bin, seed 20261223. Up to 60 tied classes followed
   per level; if there are more, a random 60 (flagged).
3. Five calls: 24 random n, log-uniform in [5e4, 1e6], seed 20261224, 12 classes per level (flagged).
4. Average delay: 6 random n per bin, 12 log bins in [3e3, 2e6], seed 20261225. Exact below 3e4, heuristic (upper bound) above.
5. Rivals at 3 -> 4: 12 random primes log-uniform in [1.5e5, 1e6], seed 20261226, calls x -> u x, 100 random u. Worst delay from all sources.
   Rivals at 2 -> 3: 60 random multiples of 4 in [1500, 6000], one-bit calls, every offset.

## Metrics and thresholds
- Crossover k -> k+1: the size where the share of n on which every followed history passes k, plus half of the n with split ties, reaches 1/2 (log bins).
- An estimate **holds up** if the crossover is within a factor 1.5. The formula **passes** if its crossover is within 25%.
- Three is **stable** under a reading if its window spans more than 6 decades of n. Otherwise it is a range.
- Rivals: the published reading "a fourth direction appears" **fails under the full rule** at a size if an actual rival has G/K >= 1 and beats
  the best shift there. Reported as a share of tested n with a Wilson interval.
- Unit of replication: n. Exact means every shift tried at every history followed.

## Amendment, 23 December 2026, after scans 1, 2 and rival23, before scan 6
Scan 2 has only 10 and 22 sizes inside the two 3 -> 4 transition zones. Scan 6 adds 60 fresh random n (30 prime, 30 composite) in each of
[2.4e4, 4.8e4] and [2.6e5, 3.7e5], seed 20261228, all ties followed up to 300 classes. It refines the shares and does not replace scan 2.
Windows in `readings.py` are extrapolations of the size formula and are exploratory.

## Second amendment, 23 December 2026, after scans 5 and before scan 7
The volume and tree bounds leave the 3 -> 4 step open at primes for separate hops, m = 2, from about 1.9e4. Scan 7: 24 random primes
in [2e4, 5e4], seed 20261229, 400 random u, same metric as scan 5.
The first run of scan 4 is discarded: 16-bit distances wrapped above n = 65,535 and gave means below the volume minimum. It is rerun with the same seed.
