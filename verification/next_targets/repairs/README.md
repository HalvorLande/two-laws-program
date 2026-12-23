# The fitted dimension 4.171 in Paper 2 comes from an optimizer that stopped early

**The published "exact saddle" is not converged.** `critical_point_audit.py` minimizes over 160 variables without supplying a gradient.
SciPy then stops at its default limit of 15,000 function evaluations, at all four sizes. The leftover gradient is 0.005 to 0.04, and
where the search happens to stop depends on the machine: 4.1715 in the committed file, 4.1793 on this Mac.

| Same four sizes, $N_4$ = 1,000 to 64,000 | Fitted dimension | Largest leftover gradient |
|---|---:|---:|
| Committed file | 4.1715 | not recorded |
| Published method, rerun here | 4.1793 | 4e-2 |
| Exact gradient, same start | 4.1468 | 1e-9 |
| Exact gradient, wider start | 4.1480 | 4e-11 |
| Exact gradient, 320 time slices | 4.1468 | 5e-10 |
| Exact gradient, $N_4$ = 16,000 to 1,024,000, 640 slices | 4.0878 | 1e-9 |

- **The conclusion survives.** At larger sizes the fit moves toward 4, as the scaling argument in Paper 2 says. The script itself notes that
  4 is built in through the prescribed $V^{1/3}$ term, so this was a consistency check and never evidence for four dimensions.
- **What should change.** Paper 2 (line 924) gives 4.171 and a width ratio of 0.636 to 0.665. Converged values are 4.147 and 0.635 to 0.662.
  `DERIVATION.md` line 358 repeats 4.171.
- **There are several local minima.** A narrower start converges to a different profile with higher loss. The two wider starts agree on the
  loss to about 2e-5 but not exactly on the width at 4,000. The values above are the lowest found, with no proof that they are global.

Nothing outside this folder was changed. Run `python3 saddle_check.py` (about 10 seconds).
