# Public-ledger capacity transition

This companion calculation derives and simulates the observer/gravity capacity
transition suggested by the Harlow-Usatyuk-Zhao (HUZ) real observer code.  It
does not modify the book chapters.

The calculation keeps three claims separate:

1. HUZ supplies an annealed second-Renyi purity formula.
2. A real random-code simulation checks the finite-dimensional code and the
   Appendix-B Wick contractions.
3. Calling this quantity a *public-ledger capacity* is a new bridge
   interpretation, not a theorem of HUZ.

The detailed argument and status ledger are in
[`DERIVATION.md`](DERIVATION.md).  The implementation is split between pure
analytic/numerical functions in [`ledger_capacity.py`](ledger_capacity.py) and
the reproducible runner in [`run_simulation.py`](run_simulation.py).

## Reproduce

From this directory, with Python and NumPy installed:

```powershell
python -m unittest discover -s tests -v
python run_simulation.py
```

The default run fixes `PCG64DXSM` seed `250102359`, uses five pointer bits and
five gravity-bottleneck bits, and writes all outputs under `results/`.  Override
the grid with, for example:

```powershell
python run_simulation.py --pointer-bits 6 --gravity-bits 8 --k-max 10 --analytic-k-max 18
```

## Outputs

- `results/analytic_curves.csv`: leading-HUZ and structured-Wick curves.
- `results/monte_carlo_summary.csv`: normalized-purity, ratio-of-moments, and
  pretty-good-measurement (PGM) summaries.
- `results/run_metadata.json`: parameters, runtime versions, and validation
  diagnostics.
- `results/capacity_transition.svg`: analytic capacity and marginal-efficiency
  transition.
- `results/monte_carlo_validation.svg`: Monte Carlo and decoder transition.

No timestamp is written, so identical software, arguments, and seed produce
byte-identical tabular outputs.
