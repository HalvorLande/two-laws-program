# At what radius does the lattice get the travel times right?

**A ball with the right grid edges can give the wrong distances.** At n = 1,009, the selected shifts 1 and 320 give the square grid through radius 21 as an induced graph. They reproduce all ambient Manhattan distances only through radius 11. Two sites on the radius-21 boundary are 42 hops apart inside the chart but only two hops apart in the full network.

The missing distinction is route choice. For a shortest nonzero signed relation of length s, an r-ball reproduces the grid's sites iff 2r < s and its induced edges iff 2r + 1 < s. With traffic allowed outside, all distances agree iff **4r ≤ s**. Through 2r ≤ s the maximum saving from a shortcut is exactly max(0, 4r − s). The original induced result survives. Its growing lattice window also survives with the smaller radius.

| Population | Calls including ring | Histories | Diameter | Induced radius | Ambient metric radius |
|---|---:|---:|---:|---:|---:|
| 1,009 | 2 | 2 | 22 | 21 | 11 |
| 1,009 | 3 | 10 | 10 | 4–7 | 2–4 |
| 1,228 | 2 | 4 | 25 | 22–23 | 11–12 |

**Even perfect agreement gives a hop metric.** The four winners at 1,228 all contain a square with side 5 hops and diagonals 10. Paper 2’s four-station test excludes an isotropic Euclidean interpretation of these exact times in every dimension. That discrepancy arises in a commuting lattice with no local route wrapping. Before reading a range gap as evidence of curvature one must independently justify the physical propagation rule.

**Paper 2 correction.** At 1,228 sites the minimum number of replay holders for strict commuting victory against the one-bit rival is 307 at call price 21, 161 at price 11, and **1,226 at price 84**. The wording at line 323 inadvertently combines separate conditions. See [derivations, source scope and proposed wording](THEORY.md).

**Checks.** [check.py](check.py) recomputes every best singleton shift in the table by direct BFS, checks the shortcut formula by enumerating all differences, and separately tests every vertex pair in relevant balls for 571 smaller graphs. Fourteen of those graphs had unequal radii. All planned checks passed with no failed runs. These are finite censuses and written proofs, without sampling or Lean verification. They do not repeat the all-permutation search. Run from this directory with Python 3.

```sh
python3 check.py | diff - results.json
```
