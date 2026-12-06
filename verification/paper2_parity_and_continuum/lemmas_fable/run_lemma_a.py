#!/usr/bin/env python
# -*- coding: ascii -*-
"""Independent driver for Lemma A (truncation-free persistence of the gravitational
fixed point, matter back-reaction, and ghost-free Lorentzian unitarity).

Parts:
  lemma_a_fr.py                polynomial f(R) truncations of the functional RG flow
  lemma_a_quadratic_matter.py  dimension-scan erratum, Einstein-Hilbert + matter,
                               gauge contribution, one-loop and non-perturbative
                               R + R^2 + C^2
  lemma_a_spectral.py          Kallen-Lehmann / Stieltjes positivity and ghost audit

Usage:
  python run_lemma_a.py                 merge the canonical receipts on disk
  python run_lemma_a.py --quick         run the three parts in quick mode, then merge
  python run_lemma_a.py --full          run the production tier (long), then merge

See lemma_driver_common.py for the contract and the merged-receipt format.
"""
import sys

from lemma_driver_common import main

if __name__ == "__main__":
    sys.exit(main("a", "FRG persistence and Lorentzian unitarity",
                  ["lemma_a_fr", "lemma_a_quadratic_matter", "lemma_a_spectral"]))
