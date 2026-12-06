#!/usr/bin/env python
# -*- coding: ascii -*-
"""Independent driver for Lemma B (simplicial continuum limit beyond mini-superspace
and reflection positivity of the transfer matrix).

Parts:
  lemma_b_transfer.py   exact 1+1 transfer matrix and reflection positivity, gauge
                        dressing, 2+1 sandwich computation
  lemma_b_cdt11.py      local-move 1+1 CDT Monte Carlo validated against the exact
                        solution; re-audit of the existing mini-superspace run
  lemma_b_cdt21.py      local-move 2+1 CDT Monte Carlo (C core)

Usage:
  python run_lemma_b.py                 merge the canonical receipts on disk
  python run_lemma_b.py --quick         run the three parts in quick mode, then merge
  python run_lemma_b.py --full          run the production tier (long), then merge

See lemma_driver_common.py for the contract and the merged-receipt format.
"""
import sys

from lemma_driver_common import main

if __name__ == "__main__":
    sys.exit(main("b", "simplicial continuum limit and reflection positivity",
                  ["lemma_b_transfer", "lemma_b_cdt11", "lemma_b_cdt21"]))
