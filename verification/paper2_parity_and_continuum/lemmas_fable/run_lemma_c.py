#!/usr/bin/env python
# -*- coding: ascii -*-
"""Independent driver for Lemma C (unfoliated, dimension-agnostic emergence of a
manifold-like causal order).

Parts:
  lemma_c_exact.py       exact and combinatorial results: sampler-measure artefact,
                         bilayer loophole, capacity versus sprinklings, entropy
                         barrier, ground states
  lemma_c_mcmc.py        Markov-chain Monte Carlo over all labelled partial orders
                         for functional families F0..F6 (C core)
  lemma_c_lorentzian.py  Lorentzian phase interference with Benincasa-Dowker-type
                         actions

Usage:
  python run_lemma_c.py                 merge the canonical receipts on disk
  python run_lemma_c.py --quick         run the three parts in quick mode, then merge
  python run_lemma_c.py --full          run the production tier (long), then merge

See lemma_driver_common.py for the contract and the merged-receipt format.
"""
import sys

from lemma_driver_common import main

if __name__ == "__main__":
    sys.exit(main("c", "unfoliated pre-geometric emergence",
                  ["lemma_c_exact", "lemma_c_mcmc", "lemma_c_lorentzian"]))
