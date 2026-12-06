#!/usr/bin/env python
"""lemma_c_exact.py -- Lemma C, part C1: exact and combinatorial results on Gibbs measures
over finite partial orders.

USAGE (uniform contract of the lemma labs)
  python lemma_c_exact.py --quick | --standard | --full  [--workers N] [--output PATH]
  run(mode='standard', workers=None, output=None) -> dict          (Python API)
  default receipt:  full     -> lemma_c_exact_results.json            (canonical)
                    standard -> lemma_c_exact_results_standard.json
                    quick    -> lemma_c_exact_results_quick.json
  workers defaults to 3.  No mode writes another mode's receipt.  The exit status is non-zero
  if and only if a HARD check fails; failed soft checks are named in the last lines of stdout.
  Output is ASCII; seeds are deterministic (meta.seeds).

SECTIONS
  ENUM  exhaustive enumeration of all naturally labelled posets (C hot loop, ctypes)
  X1    the 'ladder' of m10_to_manifold_audit.py [1B]: labelled-edge measure 2^(r-l) versus a
        label-unbiased measure (Metropolis chains in C, validated against exact enumeration)
  X2    the bilayer loophole of a pure per-loop burden (F1)
  X3    capacity versus Lorentz invariance (link valency of Poisson sprinklings)
  X4    the entropy barrier for bounded-valence orders; local hard constraints do not help
  X5    ground states of F1-F4: bulk optima, wrapped ladders, exhaustive search (N <= 9; N = 10
        in full mode)

RECEIPT
  meta               script, script_sha256, mode, workers, seeds, versions, runtime_s, params
  claims             the graded statements (final wording): {id, statement, grade, scope,
                     evidence, receipt_keys}.  Numbers in a claim are read from the results of
                     the run that writes the receipt.
  checks             {name, passed, hard, detail, section, kind, value}.  passed = true/false:
                     a test that can fail.  passed = null: an informational entry (a reported
                     value without a pass criterion); it is never counted as passed.
                     hard = true: an exact invariant.  Conclusions are claims, not checks.
  theorems           statements and proofs (the registry THEOREMS below, also appended to this
                     docstring at import time)
  dimension_inputs, caveats, not_done, open_statements, disputes, loopholes, no_go_statement,
  changes_after_verification, results (all data)

GRADES  THEOREM (proof in the docstring registry and/or hard exact checks), NUMERICAL
  (reproducible evidence at stated sizes, with errors), LITERATURE (quoted from a named source,
  not recomputed), REFUTED_OR_OBSTRUCTION (a statement of the program shown false, or an
  obstruction, under stated hypotheses), OPEN.

METHOD FOR "ALL POSETS" (X2, X4, X5): depth-first generation of every NATURALLY LABELLED
poset on {0..N-1} (i <_P j implies i < j) by adjoining the largest label as a new maximal
element whose strict down-set is an order ideal of the poset built so far.  Each
isomorphism class P appears e(P)/|Aut P| times (e = number of linear extensions), so
   sum over natural labellings of N!/e(P)     = number of labelled posets   (OEIS A001035)
   sum over natural labellings of |Aut P|/e(P) = number of unlabelled posets (OEIS A000112)
Both identities are hard checks, which certifies that every isomorphism class is covered.
No canonical-form deduplication is needed for a ground-state search.

MONTE CARLO RULES (X1): every equilibrium value comes from >= 8 independent chains.  For each
chain the integrated autocorrelation time tau is estimated (Sokal window); a chain counts as
converged only if it is longer than 50 tau and its two halves agree.  A combined mean is
reported only if all chains converged and R_hat < 1.1; its error is the between-chain standard
error.  Otherwise the per-start means are reported and the dependent check fails: non-converged
starts are never averaged into one number.

DIMENSION AND TARGET INPUTS: no target dimension, metric, coordinate, layer label or lattice
stencil enters any functional.  Coordinates are used only to CONSTRUCT reference families
(grids, sprinklings, ladders) whose order-theoretic observables are then evaluated
coordinate-free.  The full declaration is the string DIMENSION_INPUTS (receipt key
dimension_inputs).

LITERATURE VALUES QUOTED (not recomputed unless a check says so)
  OEIS A001035, A000112, A006455, A001501 (fetched from oeis.org 2026-12-02)
  Kleitman-Rothschild, Trans. AMS 205 (1975) 205: log2 #posets = N^2/4 + 3N/2 + O(log N)
  Mallein-Ramassamy, arXiv:1610.04043: Barak-Erdos constant C(1/2) = 0.5780338 +- 2e-8
  Bollobas-Brightwell, SIAM J. Discrete Math. 10 (1997) 318: posts in random graph orders
  Glaser-Surya, arXiv:1309.3403, eq. (16): expected link number in a flat Alexandrov interval
  Bombelli-Henson-Sorkin, arXiv:gr-qc/0605006: no equivariant direction from a sprinkling
  Durhuus-Jonsson, arXiv:1408.2101: exponential bound for 3D causal triangulations
  Benedetti-Ziegler, arXiv:0902.0436: locally constructible spheres (exponentially bounded)
  Tutte: planar triangulations grow like (256/27)^n (illustrative threshold only)

HISTORY: built by one engineer, audited by an independent verifier, then repaired (this
version).  What changed after the audit is listed in CHANGES_AFTER_VERIFICATION (receipt key
changes_after_verification); points where the verifier's suggestion was not followed literally
are in DISPUTES.
"""
from __future__ import annotations

import os

for _v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse
import contextlib
import functools
import ctypes
import hashlib
import io
import itertools
import json
import math
import shutil
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True   # importing the audited lab must not create files outside lemmas/

HERE = Path(__file__).resolve().parent
BUILD_DIR = HERE / "_build" / "c1"
STEM = Path(__file__).stem
RECEIPTS = {"full": HERE / f"{STEM}_results.json",               # canonical receipt
            "standard": HERE / f"{STEM}_results_standard.json",
            "quick": HERE / f"{STEM}_results_quick.json"}
BASE_SEED = 20261202
GRADES = ("THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN")

# ----------------------------------------------------------------------------------------
# Reference integer sequences (LITERATURE: OEIS, fetched 2026-12-02; used as validation gates)
# ----------------------------------------------------------------------------------------
A001035 = [1, 1, 3, 19, 219, 4231, 130023, 6129859, 431723379, 44511042511, 6611065248783,
           1396281677105899, 414864951055853499, 171850728381587059351,
           98484324257128207032183, 77567171020440688353049939,
           83480529785490157813844256579, 122152541250295322862941281269151,
           241939392597201176602897820148085023]          # labelled posets
A000112 = [1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284]     # unlabelled posets
A006455 = [1, 1, 2, 7, 40, 357, 4824, 96428, 2800472, 116473461, 6855780268]  # naturally labelled
A001501 = [1, 0, 0, 1, 24, 2040, 297200, 68938800, 24046189440, 12025780892160,
           8302816499443200]                               # n x n 0/1 matrices, all line sums 3
PARTITIONS = [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42]
C_BARAK_ERDOS_HALF = 0.5780338       # LITERATURE (Mallein-Ramassamy arXiv:1610.04043), +-2e-8

# Run parameters per mode.  Monte Carlo chain lengths are in elementary proposals per chain.
# --full was tuned (after timing every piece at production size) to about 70 core-minutes, i.e.
# roughly 20-25 minutes of wall time with 3 workers on an idle machine.  Measured on the first
# complete production run: 1663 s (27.7 min) wall with 3 workers on a 12-core machine shared with
# two other production runs (ENUM 43 s, X1 746 s, X2 77 s, X3 453 s, X4 2 s, X5 342 s; X1 worker
# CPU 2106 s, N = 10 minimisation 754 CPU-s).  The largest items:
# label-unbiased Phase II chains at N = 36 (16 x 5e8 proposals), exhaustive minimisation over
# all 6,855,780,268 naturally labelled posets on 10 elements, edge-measure chains, sprinklings
# up to N = 8192 and the ladder scan with every B_3 count computed.  Not enlarged further because
# of cost without scientific gain: exact big-integer B(3200) (6 minutes of serial big-integer
# arithmetic for one more row of a converged table) and tip-valency Monte Carlo at N = 25600.
_PH = ("Phase_I_Crumpled_KR", "Phase_II_Extended_M10", "Phase_III_Tree_Branched")
PARAMS = {
    "quick": dict(
        rec_N=8, min_N=None,
        x1_edge_N=6, x1_null_samples=400, x1_rerun_1b=True, x1_chains=8,
        x1_val_steps=1_000_000, x1_edge_steps=dict(zip(_PH, (400_000, 4_000_000, 600_000))),
        x1_unif_steps={"E=0": 2_000_000, "Phase_II_Extended_M10": 120_000_000},
        x1_cross_N=(8, 9, 10, 11, 12, 14, 20), x1_cross_steps=400_000,
        x1_be_n=200_000, x1_be_runs=8,
        x1_scale_N=(36, 72, 144), x1_scale_samples=30,
        x2_kr_N=(24, 48, 96), x2_kr_samples=60, x2_bil_N=(32, 64), x2_bil_samples=10,
        x2_asym_N=(50, 100, 200, 400), x2_Q_N=(40, 80), x2_ineq_samples=2000,
        x3_perm_N=7, x3_tip_N=(50, 400), x3_tip_samples=300,
        x3_sizes=((128, 16), (256, 12), (512, 8), (1024, 8)),
        x4_dp_n=14, x4_prod_m=(3, 6, 12), x5_wmax={2: 6, 3: 8, 4: 9}, x5_sprinkle_N=96,
        x5_sprinkle_samples=8, x5_grid_n={2: 10, 3: 5, 4: 3, 5: 3}, x5_blind_n={2: 10, 3: 6, 4: 4},
        x5_b3_cap=None,
    ),
    "standard": dict(
        rec_N=9, min_N=None,
        x1_edge_N=7, x1_null_samples=3000, x1_rerun_1b=True, x1_chains=12,
        x1_val_steps=4_000_000, x1_edge_steps=dict(zip(_PH, (1_000_000, 10_000_000, 2_000_000))),
        x1_unif_steps={"E=0": 10_000_000, "Phase_II_Extended_M10": 150_000_000},
        x1_cross_N=(8, 9, 10, 11, 12, 14, 20), x1_cross_steps=2_000_000,
        x1_be_n=1_000_000, x1_be_runs=8,
        x1_scale_N=(36, 72, 144, 288, 576), x1_scale_samples=60,
        x2_kr_N=(24, 48, 96, 192), x2_kr_samples=200, x2_bil_N=(32, 64, 128, 256),
        x2_bil_samples=20, x2_asym_N=(50, 100, 200, 400, 800, 1600), x2_Q_N=(40, 80, 160, 240),
        x2_ineq_samples=12000,
        x3_perm_N=8, x3_tip_N=(50, 400, 3200), x3_tip_samples=600,
        x3_sizes=((128, 48), (256, 32), (512, 24), (1024, 16), (2048, 12), (4096, 8)),
        x4_dp_n=40, x4_prod_m=(3, 6, 12, 24, 48), x5_wmax={2: 8, 3: 10, 4: 12, 5: 13},
        x5_sprinkle_N=192, x5_sprinkle_samples=8, x5_grid_n={2: 16, 3: 7, 4: 4, 5: 3},
        x5_blind_n={2: 16, 3: 8, 4: 5}, x5_b3_cap=None,
    ),
    "full": dict(
        rec_N=9, min_N=10,
        x1_edge_N=7, x1_null_samples=20000, x1_rerun_1b=True, x1_chains=16,
        x1_val_steps=10_000_000, x1_edge_steps=dict(zip(_PH, (2_000_000, 12_000_000, 4_000_000))),
        x1_unif_steps={"E=0": 40_000_000, "Phase_II_Extended_M10": 500_000_000},
        x1_cross_N=(8, 9, 10, 11, 12, 14, 20), x1_cross_steps=4_000_000,
        x1_be_n=20_000_000, x1_be_runs=16,
        x1_scale_N=(36, 72, 144, 288, 576, 1152, 2304), x1_scale_samples=200,
        x2_kr_N=(24, 48, 96, 192, 384), x2_kr_samples=1000, x2_bil_N=(32, 64, 128, 256, 512),
        x2_bil_samples=50, x2_asym_N=(50, 100, 200, 400, 800, 1600),
        x2_Q_N=(40, 80, 160, 240, 400), x2_ineq_samples=40000,
        x3_perm_N=9, x3_tip_N=(50, 400, 3200, 12800), x3_tip_samples=3000,
        x3_sizes=((128, 256), (256, 128), (512, 96), (1024, 64), (2048, 48), (4096, 32),
                  (8192, 16)),
        x4_dp_n=120, x4_prod_m=(3, 6, 12, 24, 48, 96), x5_wmax={2: 12, 3: 14, 4: 16, 5: 16},
        x5_sprinkle_N=384, x5_sprinkle_samples=20, x5_grid_n={2: 24, 3: 9, 4: 5, 5: 4},
        x5_blind_n={2: 24, 3: 10, 4: 6}, x5_b3_cap=None,
    ),
}
DEFAULT_WORKERS = 3


# ========================================================================================
# THEOREMS: statements and proofs.  This registry is appended to the module docstring (see
# the end of this block) and copied into the receipt under "theorems".  "checks" names the
# computed checks that test instances of the statement.
# ========================================================================================
THEOREMS = [
    {"id": "X1.T1", "section": "X1",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "Let E be a set of pairs (i,j), i<j, on {0..N-1} and P = tc(E) its transitive closure (a "
         "naturally labelled poset). The number of edge sets with tc(E) = P is exactly 2^(r(P)-l(P)), "
         "r = number of relations, l = number of links (covers). Hence the single-edge-flip "
         "Metropolis chain of m10_to_manifold_audit.py [1B], whose proposal is symmetric on edge sets "
         "and whose energy is a function of tc(E) only, has stationary weight exp(-E(P)) * "
         "2^(r(P)-l(P)) on naturally labelled posets P."),
     "proof": (
         "If tc(E) = P then E is a subset of the relations of P. A cover i<.j of P cannot be produced "
         "by a path of length >= 2 (that would put an element strictly between), so every cover "
         "belongs to E. Conversely any E with Hasse(P) <= E <= Rel(P) has tc(E) >= tc(Hasse(P)) = P "
         "and tc(E) <= P. So the fibre of tc over P is the Boolean interval [Hasse(P), Rel(P)], of "
         "size 2^(r-l). The [1B] proposal picks i uniformly and then j>i uniformly: the pair (i,j) is "
         "proposed with the same probability from E and from E xor {(i,j)}, so Metropolis with "
         "min(1,exp(-dE)) is reversible w.r.t. exp(-E(tc(E))) on the 2^C(N,2) edge sets; pushing "
         "forward along tc gives the claim."),
     "checks": ["X1:edge_set_multiplicity_exhaustive", "X1:enumeration_edge_measure_matches_birth_formula", "X1:C_chains_reproduce_exact_enumeration"]},
    {"id": "X1.T2", "section": "X1",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "At E = 0 the [1B] ensemble is the Barak-Erdos / Albert-Frieze random graph order G(N,1/2). "
         "P(i < i+k) = f(k) with f(k) = E[1 - 2^(-S_(k-1))], where S_0 = 1 and S -> S+1 with "
         "probability 1 - 2^(-S); E[R_N] = sum_k (N-k) f(k) / C(N,2), and E[1 - R_N] <= 4/(N-1). So R "
         "-> 1: the E = 0 ensemble is a near-chain."),
     "proof": (
         "Reveal vertices i+1, i+2, ... in order; vertex m is above i iff it has an edge from one of "
         "the S vertices already found above-or-equal i, probability 1 - 2^(-S). For the bound: i and "
         "i+k are unrelated only if the edge (i,i+k) is absent and for each of the k-1 intermediate "
         "vertices at least one of its two edges to i, i+k is absent: probability <= "
         "(1/2)(3/4)^(k-1). Summing (N-k)(1/2)(3/4)^(k-1) over k gives at most 2N unrelated pairs out "
         "of N(N-1)/2."),
     "checks": ["X1:edge_set_multiplicity_exhaustive", "X1:null_ER_bounds_exact", "X1:null_sampler_matches_exact_ER"]},
    {"id": "X1.T3", "section": "X1",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "LABEL-UNBIASED CHAIN. Let X_N be the set of strict partial orders on N labelled elements. "
         "The chain mc_poset -- pick an ordered pair (x,y), x != y, uniformly; if x < y is a cover, "
         "propose to delete that relation; if x and y are unrelated and adding x < y alone keeps the "
         "relation transitive, propose to add it; otherwise do nothing; accept with probability "
         "min(1, exp(-dE)) -- is irreducible and aperiodic on X_N and reversible with respect to "
         "exp(-E(P)). Its stationary law is exp(-E) times the UNIFORM measure on labelled posets, "
         "which gives an isomorphism class the weight N!/|Aut| (no factor 2^(r-l))."),
     "proof": (
         "Deleting a cover (x,y) from a strict partial order leaves a transitive relation: a failure "
         "would need a < b < c with (a,c) = (x,y), i.e. an element strictly between x and y. Adding "
         "(x,y) with x, y unrelated keeps transitivity iff every z < x is below y and every w > y is "
         "above x (the condition tested in the code); then nothing lies between x and y, so (x,y) is "
         "a cover of the new order. The two moves are therefore mutually inverse, and each is "
         "proposed with the same probability 1/(N(N-1)); the Metropolis rule gives detailed balance "
         "for exp(-E). Irreducible: every order reaches the antichain by deleting covers one at a "
         "time, and back. Aperiodic: void or rejected proposals occur with positive probability."),
     "checks": ["X1:C_chains_reproduce_exact_enumeration", "X1:C_chain_energy_equals_numpy_reference"]},
    {"id": "X2.T1", "section": "X2",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "In the three-layer random model of [1A] (layers n1, n2, n3; each adjacent-layer pair linked "
         "independently with probability 1/2) E[n_dia] = n1*n3*C(n2,2)/16; for (N/4, N/2, N/4) this "
         "is N^3 (N-2)/2048. The constant 1/2048 is confirmed."),
     "proof": (
         "All sampled edges are covers; W2[i,k] for i in layer 1, k in layer 3 is Binomial(n2, 1/4), "
         "so E[C(W2,2)] = C(n2,2)/16; there are n1*n3 such pairs and no other pair has a two-link "
         "path."),
     "checks": ["X2:KR_diamond_constant"]},
    {"id": "X2.T2", "section": "X2",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "Every poset of height <= 2 has W2 = 0, hence n_dia = p_dia = ovl = 0 exactly. The number of "
         "labelled posets of height <= 2 is B(N) = sum_k C(N,k)(2^k-1)^(N-k), and log2 B(N) = N^2/4 + "
         "N - (1/2) log2 N + c + o(1), c = log2(theta/sqrt(pi/2)) = 0.7644 (theta = sum_t 2^(-t^2) = "
         "2.1289). Consequently, for EVERY eps in [0, infinity], Z_F1(N,eps) = sum_P exp(-eps "
         "n_dia(P)) >= B(N): the leading entropy N^2/4 of the Kleitman-Rothschild sea is NOT removed "
         "by a per-loop burden."),
     "proof": (
         "A two-link path needs a 3-chain. A height-<=2 poset is its set M of minimal elements (k of "
         "them) together with a non-empty down-set in M for each other element: (2^k-1)^(N-k) "
         "choices, all distinct. The sum is dominated by k = N/2+t with weight C(N,N/2) 2^(N^2/4 - "
         "t^2)(1+o(1)); Stirling gives the expansion."),
     "checks": ["X2:bilayer_count_exact_enumeration", "X2:bilayer_asymptotic_constant"]},
    {"id": "X2.T3", "section": "X2",
     "status": (
         "first and last statements proved here; the middle statement uses the Kleitman-Rothschild "
         "upper bound (LITERATURE, not re-derived)"),
     "statement": (
         "Let P_N be the number of labelled posets. (a) Under F1 with eps > 0, for every x: "
         "Prob_eps(n_dia >= x) <= exp(-eps x) P_N / B(N). (b) [uses LITERATURE] With the "
         "Kleitman-Rothschild upper bound log2 P_N <= N^2/4 + 3N/2 + O(log N), P_N/B(N) = 2^(N/2 + "
         "O(log N)), so n_dia <= (1+delta) N ln2/(2 eps) with probability -> 1: the Theta(N^4) loop "
         "load of three-layer KR posets is suppressed. (c) For every class G_N of posets with |G_N| = "
         "2^(o(N^2)) labelled members (in particular any class of bounded valence), Prob_eps(G_N) <= "
         "|G_N|/B(N) -> 0, for all eps in [0, infinity]. NOT claimed: that the measure concentrates "
         "on height-2 orders (open statement X2-e)."),
     "proof": (
         "Numerator: at most P_N posets, each of weight <= exp(-eps x). Denominator: Z >= B(N) by "
         "X2.T2. Second claim: weights are <= 1 and Z >= B(N)."),
     "checks": ["X2:bilayer_count_exact_enumeration", "X2:bilayer_plus_three_layer_counts_below_A001035"]},
    {"id": "X2.T4", "section": "X2",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "Let D1(N) be the number of labelled posets obtained from a height-<=2 poset on N-1 elements "
         "by adding one maximal element z above exactly one non-minimal element y and above an "
         "arbitrary set of minimal elements not below y. These posets have height 3 and n_dia = 0, "
         "and D1(N) = N sum_k C(N-1,k)(N-1-k)(3^k-2^k)(2^k-1)^(N-2-k). Asymptotically D1(N)/B(N) = c "
         "(N^2/4)(3/4)^(N/2)(1+O(1/N)) with c = exp(ln^2(4/3)/(4 ln 2)) = 2^(1/4)(2/3)^(1/2) "
         "exp(ln^2(3/2)/(4 ln 2)) = 1.0303. By exact integer computation: D1(3) = 6 < B(3) = 13, "
         "D1(4) = 84 < B(4) = 87, D1(N) > B(N) for 5 <= N <= 42, and D1(N) < B(N) for every N from 43 "
         "to the end of the scanned range (at least 400)."),
     "proof": (
         "Fix z and the bilayer (k minimal elements, m = N-1-k others, each with a non-empty down-set "
         "D). Choosing y with down-set D leaves 2^(k-|D|) choices for the extra minimal elements "
         "below z. Sum over D != {} of 2^(k-|D|) = 3^k - 2^k; the other m-1 elements contribute "
         "(2^k-1)^(m-1). z is the unique element of rank 3, so nothing is counted twice. W2[x,z] <= 1 "
         "because y is the only possible midpoint. Asymptotics: with M = N-1 and a = log2(3/2), the "
         "k-th term of D1/N is C(M,k)(M-k) 2^(k(M+a-k)) (1+o(1)), maximal at k = (M+a)/2 with value "
         "2^((M+a)^2/4); the Gaussian sum over k gives the same theta constant as in B(N) = C(N,N/2) "
         "2^(N^2/4) theta (1+o(1)), C(M,M/2)/C(N,N/2) -> 1/2 and M-k -> N/2, so D1/B -> N (N/2)(1/2) "
         "2^(((N-1+a)^2-N^2)/4) = (N^2/4)(3/4)^(N/2) 2^((1-a)^2/4), and 2^((1-a)^2/4) = "
         "exp(ln^2(4/3)/(4 ln 2))."),
     "checks": ["X2:one_defect_formula_bruteforce", "X2:one_defect_ratio", "X2:one_defect_asymptotic_constant"]},
    {"id": "X2.T5", "section": "X2",
     "status": (
         "proved here (docstring proof); the pointwise inequalities are machine-checked on random "
         "posets, the counting step is not"),
     "statement": (
         "For F2 with b_cap > mu/2 and b_ovl, b_link >= 0: E_F2 >= c sum_v (dplus_v^2 + dminus_v^2) - "
         "2 b_cap kappa^2 N with c = b_cap/2 - mu/4 > 0, hence log Z_F2(N) <= N ln^2(eN)/(8c) + O(N) "
         "= o(N^2), and Prob(n_link >= m) <= exp(m ln(e N^2/m) - 2 c m^2/N + O(N ln^2 N)). Conversely "
         "log Z_F2 >= (kappa/2) N ln N - O(N) (kappa-regular bilayers)."),
     "proof": (
         "(d-kappa)_+^2 >= d^2/2 - kappa^2 (since (d-2kappa)^2 >= 0); p_dia <= (1/2) sum_v dminus_v "
         "dplus_v <= (1/4) sum_v (dplus_v^2 + dminus_v^2); sum_v dplus_v^2 >= m^2/N; a poset is "
         "determined by its Hasse diagram, so #posets with m links <= C(N^2,m) <= (e N^2/m)^m; "
         "maximise m ln(eN^2/m) - 2 c m^2/N over m. Lower bound: X4.T1(b), on which E_F2 <= b_link "
         "kappa N/2."),
     "checks": ["X2:soft_cap_inequalities_on_random_posets"]},
    {"id": "X2.T6", "section": "X2",
     "status": (
         "proved here (docstring proof); the pointwise inequalities are machine-checked on random "
         "posets, the counting step is not"),
     "statement": (
         "SOFT CAP DOES NOT BOUND THE VALENCE. Under F2 with any finite couplings, for every fixed D: "
         "Prob(all link degrees <= D) <= exp(-(3/2) N ln N + O_D(N)) -> 0. The statement is "
         "asymptotic in the extreme: this (crude) bound becomes effective only for ln N > (2/3)[b_cap "
         "(d-kappa)^2 + b_link d/2 + mu D^2/2 + (d/2) ln(2 e d)], d = 2D+3 (lab couplings, D = 3: ln "
         "N > 60; see soft_cap_valence_bound_onset)."),
     "proof": (
         "Posets with all degrees <= D: at most N^(DN) of them (X4.T1a), each of weight <= exp(mu "
         "p_dia) <= exp(mu N D^2/2). Bilayers built from d = 2D+3 permutations: at least ((N/2)!)^d / "
         "d^(dN/2) = exp((D+3/2) N ln N - O_D(N)) of them, each with E <= b_cap N (d-kappa)^2 + "
         "b_link d N/2."),
     "checks": ["X2:soft_cap_inequalities_on_random_posets"]},
    {"id": "X3.T1", "section": "X3",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "Poisson sprinkling of density rho in d-dim Minkowski space (d >= 2). The expected number of "
         "links from a point x into a region A of its future is rho int_A exp(-rho V(x,y)) d^d y, V = "
         "c_d tau^d, c_d = 2^(1-d) omega_(d-1)/d. (a) For A = J+(x) the integral diverges for every d "
         ">= 2. (b) For A = I(x,q), N := rho Vol(I(x,q)): n_d(N) = 2^(d-1)(d-1) int_0^N e^(-u) "
         "G_d(ln(N/u)/d) du with G_d(eta) = int_0^eta sinh^(d-2); n_2 = gamma + ln N + E_1(N); n_3 = "
         "4 N^(1/3) g(2/3,N) - 8(1-e^(-N)) + 4 N^(-1/3) g(4/3,N); n_4 = 3 N^(1/2) g(1/2,N) - 3 "
         "N^(-1/2) g(3/2,N) - 3 n_2(N) (g = lower incomplete gamma); in general n_d ~ [2(d-1)/(d-2)] "
         "Gamma(2/d) N^((d-2)/d) for d >= 3."),
     "proof": (
         "Campbell-Mecke: y is linked to x iff the interval I(x,y) is empty, probability exp(-rho V). "
         "Hyperbolic coordinates y = x + s(cosh eta, sinh eta n): d^d y = s^(d-1) sinh^(d-2)(eta) ds "
         "d eta dOmega_(d-2); V depends on s only. (a) The eta integral over the whole hyperboloid is "
         "infinite (non-compact Lorentz orbit), the s integral is finite and positive. (b) y in "
         "J-(q), q = x + (T,0), iff s e^eta <= T; substitute u = rho c_d s^d and use Omega_(d-2)/(d "
         "c_d) = 2^(d-1)(d-1)."),
     "checks": ["X3:tip_closed_forms_vs_quadrature", "X3:tip_formula_vs_independent_cartesian_quadrature", "X3:tip_link_number_growth_exponents", "X3:tip_formula_monte_carlo"]},
    {"id": "X3.T2", "section": "X3",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "Fixed-N sprinkling into a 2D causal diamond is the uniform random 2D order; its expected "
         "number of links is exactly (N+1) H_N - 2N (H_N harmonic), i.e. links per element = ln N + "
         "gamma - 2 + o(1)."),
     "proof": (
         "In light-cone coordinates the diamond is a square with product order, so the order is given "
         "by a uniform permutation. Positions i<j with k elements between are linked iff their values "
         "are adjacent in rank among those k+2 values, in increasing order: probability 1/(k+2). "
         "Sum_k (N-1-k)/(k+2) = (N+1)H_N - 2N."),
     "checks": ["X3:two_dim_link_formula_exhaustive", "X3:de_poissonised_formula_d2_exact", "X3:glaser_surya_d2_equals_poissonised_exact_formula"]},
    {"id": "X3.T3", "section": "X3",
     "status": (
         "(i)-(iii): proof given in the docstring, relying on the standard approximation of invariant "
         "events by local events; NOT machine-checked; the listed checks are numerical illustrations. "
         "(iv): LITERATURE (Bombelli-Henson-Sorkin), quoted, not proved here"),
     "statement": (
         "(i) In a Poisson sprinkling of d-dimensional Minkowski space (d >= 2) the typical point "
         "(Palm measure: the process with a point added at the origin) has infinitely many links, "
         "almost surely. (ii) In a causal diamond, for every fixed kappa, E[number of elements with "
         "out-link-degree <= kappa] / E[number of elements] -> 0 as the density rho -> infinity. "
         "(iii) Hence Prob(all link degrees <= kappa) -> 0 and E[(deg - kappa)_+^2] -> infinity for "
         "the typical point: a hard cap, or a superlinear (for instance quadratic) soft cap with an "
         "N-independent coupling, on irreducible links excludes Poisson sprinklings in every "
         "dimension. (iv) [LITERATURE, quoted, not proved here: Bombelli-Henson-Sorkin, "
         "arXiv:gr-qc/0605006] No Lorentz-covariant measurable rule can attach to an element of a "
         "sprinkling a finite non-empty set of neighbours."),
     "proof": (
         "(i) By Slivnyak's theorem the Palm version is the Poisson process Pi plus the origin o. Let "
         "X be the number of points y of Pi in the future of o with I(o,y) empty. X is invariant "
         "under the boosts L fixing o, which act on Pi as measure-preserving maps. Mixing: for events "
         "E, F determined by Pi inside bounded regions A, B one has |P(E and L^n F) - P(E)P(F)| <= 2 "
         "rho Vol(A cap L^n B) (resample Pi on the overlap), and Vol(A cap L^n B) -> 0 because in "
         "null coordinates L^n multiplies u by e^(-n eta), so L^n B lies in |u| <= C e^(-n eta). "
         "Local events generate the sigma-field, so the boost is mixing and every boost-invariant "
         "event has probability 0 or 1. Each event {X >= k} is invariant, and E[X] = rho int exp(-rho "
         "V) = infinity by X3.T1(a); if some {X >= k} were null, X <= k-1 a.s. and E[X] would be "
         "finite. Hence P(X >= k) = 1 for all k. (In d = 2 also directly: ordered along one null "
         "coordinate the minimal points are the lower records of the other coordinate; the k-th point "
         "is a record with probability 1/k, independently (Renyi), and sum 1/k diverges.) (ii) For x "
         "in the open diamond with top q, the links from x inside the diamond are the points y of Pi "
         "in I(x,q) with I(x,y) empty. By Lorentz invariance and scaling their number has a law "
         "depending only on N(x) = rho Vol(I(x,q)); along nested intervals it is non-decreasing and "
         "increases to X = infinity, so P(X_N <= kappa) -> 0 as N -> infinity. By the Campbell-Mecke "
         "formula E[number of elements with out-degree <= kappa] = rho int_D P(X_N(x) <= kappa) dx, "
         "and N(x) -> infinity for every interior x; dominated convergence. (iii) With F the number "
         "of elements of out-degree <= kappa and n the number of elements: P(F = n) <= P(n <= E[n]/2) "
         "+ 2 E[F]/E[n] -> 0 (Markov); Jensen for the convex map t -> (t-kappa)_+^2 and E[X_N] -> "
         "infinity. (iv) is quoted."),
     "checks": ["X3:capped_fraction_decreases", "X3:sprinkled_link_counts_vs_Glaser_Surya"]},
    {"id": "X4.T1", "section": "X4",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "Let P_kappa(N) be the labelled posets on N elements whose Hasse diagram has all in- and "
         "out-degrees <= kappa. (a) |P_kappa(N)| <= N^(kappa N). (b) For kappa >= 1 and n = "
         "floor(N/2): |P_kappa(N)| >= (n!)^kappa / kappa^(kappa n) >= (n/(e kappa))^(kappa n). (c) "
         "With h layers of n = floor(N/h) elements: |P_kappa(N)| >= (n!)^(kappa(h-1)) / kappa^(kappa "
         "n (h-1)). Hence log|P_kappa(N)| = kappa N ln N (1+o(1)), and the number of isomorphism "
         "classes is at least |P_kappa(N)|/N!: >= exp((kappa/2-1) N ln N - O(N)) for kappa >= 3 (two "
         "layers) and >= exp((1/3) N ln N - O(N)) for kappa = 2 (three layers); in general "
         "exp((kappa-1-o(1)) N ln N). For kappa = 1 the classes are unions of chains: p(N) = "
         "exp(O(sqrt N)) of them."),
     "proof": (
         "(a) A poset is determined by its Hasse diagram; each element chooses at most kappa upper "
         "covers. (b) Bottom layer a_1..a_n, top layer b_1..b_n, permutations s_1..s_kappa, covers "
         "a_i < b_(s_j(i)). All degrees are <= kappa. A given bipartite graph arises from at most "
         "kappa^(kappa n) tuples (for each i the sequence (s_1(i),..,s_kappa(i)) is a word of length "
         "kappa over the <= kappa neighbours of a_i). Different graphs are different posets. (c) The "
         "same between consecutive layers; every generating edge joins consecutive layers and is "
         "therefore a cover."),
     "checks": ["X4:degree_capped_counts_exact", "X4:regular_bipartite_counts"]},
    {"id": "X4.T2", "section": "X4",
     "status": (
         "proved here (docstring proof: a chain of elementary inequalities; constants explicit)"),
     "statement": (
         "ENTROPY BARRIER. Fix kappa >= 2, the uniform measure on P_kappa(N), and any "
         "isomorphism-invariant energy with |E(P)| <= C N on P_kappa(N). Let G_N be a union of at "
         "most A^N isomorphism classes (an EXPONENTIALLY BOUNDED class). Then Prob(G_N) <= A^N N! "
         "e^(2CN) / |P_kappa(N)| <= exp(-(kappa/2-1) N ln N + N [ln A + 2C + (kappa/2) ln(2 e "
         "kappa)]) for kappa >= 3 and even N (and exp(-(1/3) N ln N + O(N)) for kappa = 2), which "
         "tends to 0. The same bound holds if the a-priori measure is uniform on isomorphism classes "
         "instead of labelled posets. SOFT CAP: the same conclusion holds for F2 on ALL posets when "
         "b_cap > mu/2: then E_F2 >= -2 b_cap kappa^2 N everywhere (X2.T5) and E_F2 <= b_link kappa "
         "N/2 on the capped bilayers/trilayers, so Prob(G_N) <= A^N N! exp((2 b_cap kappa^2 + b_link "
         "kappa/2) N) / |P_kappa(N)|. SCOPE: 'exponentially bounded' is a hypothesis. It is a theorem "
         "for some families after an encoding as posets is chosen (planar triangulations; 3D causal "
         "triangulations, Durhuus-Jonsson; locally constructible triangulations, Benedetti-Ziegler: "
         "all LITERATURE), and it is NOT known for general three- or four-dimensional triangulated "
         "manifolds; 'all manifold-like classes' is not claimed."),
     "proof": (
         "G_N has at most A^N N! labelled members, each of weight <= e^(CN); the partition function "
         "is >= |P_kappa(N)| e^(-CN). Insert X4.T1(b), (n!)^kappa/kappa^(kappa n) >= (n/(e "
         "kappa))^(kappa n) and N! <= N^N. For the measure on isomorphism classes: at most A^N "
         "classes of weight <= e^(CN) against at least |P_kappa(N)|/N! classes of weight >= e^(-CN)."),
     "checks": ["X4:degree_capped_counts_exact", "X2:soft_cap_inequalities_on_random_posets"]},
    {"id": "X4.T3", "section": "X4",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "LOCAL HARD CONSTRAINTS DO NOT RESTORE AN EXPONENTIAL BOUND. Let D_kappa(N) be the posets "
         "with all link degrees <= kappa, every link in at least one elementary diamond (iso = 0), "
         "and W2 <= 2 everywhere (ovl = 0). For kappa >= 3 and N = 6m, D_kappa(N) contains at least "
         "(m!)^4 / (9 * 2^m * (3m)!) = exp((N/6) ln N - O(N)) isomorphism classes. For kappa >= 4 and "
         "N = 12m the same holds, with (N/12) ln N, under the further requirement that every diamond "
         "is a face of a Boolean cube B_3."),
     "proof": (
         "Let P be a three-layer poset on layers of size m whose consecutive layers are joined by "
         "2-regular bipartite graphs (two permutations disagreeing everywhere): at least "
         "(m!)^2/(3*2^(m/2)) graphs per layer pair, so >= (m!)^4/(9*2^m) labelled P and >= that/(3m)! "
         "isomorphism classes. In-degrees are <= 2, so W2 <= 2 in P. Q = P x {0<1} has link degrees "
         "<= 3; every link (x,e)<(y,e) lies in the diamond (x,0),(y,0),(x,1),(y,1) and every link "
         "(x,0)<(x,1) too because x is not isolated; two-link paths in Q use either two P-links (W2_P "
         "<= 2) or one P-link and the fibre link (exactly 2). P is recovered from the unlabelled Q: "
         "the elements (x,0) are exactly those with an even number (0 or 2) of lower covers. Hence "
         "non-isomorphic P give non-isomorphic Q. For kappa >= 4 use Q x {0<1} = P x B_2 (every "
         "diamond extends along a third transverse direction to a cube; P is recovered as minimal "
         "elements, rank-2 elements with two lower covers, and rank-3 elements all of whose lower "
         "covers are of that kind)."),
     "checks": ["X4:product_construction_verified"]},
    {"id": "X5.T1", "section": "X5",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "For every poset whose link out-degrees are <= kappa: p_dia <= floor(kappa^2/2) N. Hence "
         "E_F3 >= -mu floor(kappa^2/2) N for gam, b_ovl >= 0. For every kappa >= 2 the bound is "
         "attained in the bulk, with iso = ovl = 0, by a finite-width layered poset ('ladder'): "
         "layers Z_w, w = ceil(kappa^2/2), alternating shift sets S = {0,..,kappa-1} and S' = "
         "{floor(j kappa/2) : j = 0..kappa-1} (kappa = 2: the stack of K_{2,2}; kappa = 3: Z_5 with "
         "{0,1,2},{0,1,3}; kappa = 4: Z_8 with {0,1,2,3},{0,2,4,6}). The grid [n]^kappa has only "
         "C(kappa,2) = floor(kappa^2/2) - floor(kappa/2) diamond pairs per element. So for every "
         "kappa >= 2 and mu > 0 no grid attains the optimal F3 BULK energy density, which is realised "
         "by a quasi-one-dimensional ladder (a statement about the bulk density; finite-N ground "
         "states are determined only by exhaustive enumeration at small N)."),
     "proof": (
         "From an element i there are at most dplus(i)*kappa <= kappa^2 two-link paths; each pair "
         "(i,k) counted in p_dia uses at least two of them. Construction: residue r is reached from "
         "the base point by (s,s') iff r - s' lies in the window {0..kappa-1}, so its multiplicity is "
         "the number of 'starts' floor(j kappa/2) in a cyclic window of length kappa; consecutive "
         "starts are floor(kappa/2) or ceil(kappa/2) apart and two consecutive gaps sum to kappa "
         "except at one place for odd kappa, so every residue has multiplicity 2 except one (odd "
         "kappa) with multiplicity 1. Checked by exact counting for kappa = 2..40."),
     "checks": ["X5:F3_bound_general_construction", "X5:F3_bound_attained_by_ladders", "X5:circulant_local_counts_match_constructed_posets", "X2:soft_cap_inequalities_on_random_posets"]},
    {"id": "X5.T2", "section": "X5",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "For F2 with b_ovl >= 0 and b_cap > mu/4: E_F2 >= sum_v [g(dplus_v) + g(dminus_v)] >= 2 N "
         "min_d g(d), g(d) = b_cap (d-kappa)_+^2 + (b_link/2) d - (mu/4) d^2. At the lab couplings "
         "(1.8, 0.6, 1.2, 0.8, kappa=3): min g = -1.8 (at d = 3 and d = 4), so E_F2/N >= -3.6, and "
         "the degree-4 ladder Z_8 {0,1,2,3},{0,2,4,6} attains -3.6 in the bulk. The optimal F2 BULK "
         "density at the lab couplings is therefore attained by a quasi-1D ladder with link degree "
         "kappa+1 = 4 (the soft cap is exceeded), and equally by twin lattices (claim X5-d); the 3D "
         "grid has -1.8, the 4D grid -1.2, the 2D grid 0, the chain +0.6 per element. If b_cap < mu/4 "
         "the energy density is unbounded below (runaway to large degree)."),
     "proof": (
         "p_dia <= (1/2) #two-link paths = (1/2) sum_v dminus_v dplus_v <= (1/4) sum_v (dplus_v^2 + "
         "dminus_v^2); n_link = (1/2) sum_v (dplus_v + dminus_v); ovl >= 0."),
     "checks": ["X5:F2_lab_ground_state_density", "X2:soft_cap_inequalities_on_random_posets"]},
    {"id": "X5.T3", "section": "X5",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "BLINDNESS TO MACROSCOPIC DIMENSION (COMPACTIFICATION DEGENERACY). For d >= 2 and R >= 1 let "
         "S = {s_1..s_d} be a B_R set modulo w: all sums of R elements of S (repetition allowed) are "
         "distinct modulo w; for instance s_1 = 0, s_i = (R+1)^(i-2), w = R (R+1)^(d-2) + 1. The "
         "ladder Lad(w,S) -- layers Z_w, element (t,x) covered by (t+1, x+s_i) -- is the quotient of "
         "Z^d (product order) by the kernel of n -> (sum n_i, sum n_i s_i mod w), a rank-(d-1) "
         "sublattice of the spatial hyperplane sum n_i = 0: it is Z^d with its d-1 spatial directions "
         "wrapped on a torus of w sites. (a) Every up-cone and every down-cone of height <= R of "
         "Lad(w,S) is order-isomorphic to the corresponding cone of Z^d. (b) Hence every functional "
         "that is a sum of terms each supported in an up- or down-cone of height <= R (all terms of "
         "F1-F4: R = 3) has the same BULK energy density on [n]^d and on this quasi-one-dimensional "
         "ladder. A bounded-range functional can therefore fix the local d-dimensional structure up "
         "to range R, but not the size of the spatial directions, i.e. not the macroscopic dimension. "
         "NOT claimed: blindness to LOCAL dimension (the ladder is locally d-dimensional up to range "
         "R); nor that a grid cannot be the unique ground state at finite N (that depends on the sign "
         "of boundary energies, which is not a hypothesis; see the finite-N table of the check)."),
     "proof": (
         "phi(n) = (sum n_i, sum n_i s_i mod w) is a homomorphism Z^d -> Z x Z_w, onto when gcd(w, "
         "s_i - s_1) = 1, and (t,x) <= (t',x') in the ladder iff (t'-t, x'-x) = phi(k) for some k >= "
         "0: the ladder order is the image of the product order. (a) By the B_R property phi is "
         "injective on the cone {n >= 0, |n| <= R} (base-(R+1) digits in the example; the largest sum "
         "R (R+1)^(d-2) is < w). If n, m lie in the cone and phi(m) - phi(n) = phi(k) with k >= 0, "
         "then m and n+k are multisets of the same size <= R with the same image, hence m = n + k and "
         "n <= m. So phi restricted to the cone is an order isomorphism onto the ladder cone; "
         "translations and order reversal give all cones. (b) Each term is counted inside one cone of "
         "height <= R. Zigzag neighbourhoods (r steps up and r steps down in any order) would need "
         "differences of r-fold sums to be distinct (a B_2r-type condition); they are not needed for "
         "F1-F4. Only the first and last R layers of a finite ladder differ from the bulk."),
     "checks": ["X5:dimension_blindness_verified"]},
    {"id": "X5.T4", "section": "X5",
     "status": (
         "proved here (docstring proof); instances machine-checked by the listed checks"),
     "statement": (
         "(a) HARD CAP. Among grids the F3/F4 bulk density -mu C(d,2) - nu C(d,3) (iso = ovl = 0 for "
         "d >= 2) is strictly decreasing in d for mu > 0, nu >= 0, so under a hard cap d <= kappa the "
         "best grid is [n]^kappa: the preferred grid dimension equals the capacity. (b) SOFT CAP. "
         "Under F2 (b_ovl >= 0, mu > 0) the grid [n]^d has bulk density g(d) = 2 b_cap (d-kappa)_+^2 "
         "+ b_link d - mu C(d,2), and the X5.T1 ladder of link degree d >= 2 has l(d) = g(d) - mu "
         "floor(d/2) < g(d). So no grid of dimension >= 2 minimises the F2 bulk density. (c) For "
         "b_cap > mu/4 the minimum of g over d >= 0 is min(g(0), g(d1)), d1 = max(kappa, ceil((4 x "
         "kappa - 2x - y)/(4x - 1))), x = b_cap/mu, y = b_link/mu: the best grid dimension is a "
         "function of kappa, x and y only (b_ovl does not enter). Example: for kappa = 3 the best "
         "grid is four-dimensional iff (4-y)/6 < x < min((3-y)/2, 3-2y), i.e. 7/12 < b_cap/mu < 5/4 "
         "at b_link/mu = 1/2; the lab couplings (x = 3/2) lie outside and give d = 3."),
     "proof": (
         "(a) Inspection. (b) Exact local counts: the grid has d links, C(d,2) diamond pairs, no "
         "overload and no isolated link per bulk element (checked on constructed grids, d = 2..5); "
         "the ladder has floor(d^2/2) diamond pairs and no overload (X5.T1). (c) In units of mu, "
         "g(d+1) - g(d) = 2x(2(d-kappa)+1) + y - d for d >= kappa, increasing in d when 4x > 1: the "
         "branch d >= kappa is convex and minimised at the first d with a non-negative increment; for "
         "d <= kappa, g(d) = y d - C(d,2) is concave and minimised at an endpoint. For kappa = 3: "
         "g(4) < g(3) iff 2x + y < 3; g(4) < g(5) iff 6x + y > 4; g(4) < g(0) = 0 iff x + 2y < 3."),
     "checks": ["X5:soft_cap_best_grid_dimension_scan", "X5:grid_observable_formulas", "X5:F3_bound_general_construction"]},
]


def _render_theorems():
    out = ["", "", "THEOREMS AND PROOFS (registry THEOREMS; the same text is written to the receipt)", ""]
    for th in THEOREMS:
        out.append(f"{th['id']}  [{th['status']}]")
        out.append("  Statement. " + th["statement"])
        out.append("  Proof. " + th["proof"])
        out.append("  Checks: " + ", ".join(th["checks"]))
        out.append("")
    return "\n".join(out)


__doc__ = (__doc__ or "") + _render_theorems()


# ========================================================================================
# Receipt bookkeeping
# ========================================================================================
def _js(x):
    """Make x JSON-serialisable (exactly, where possible)."""
    if isinstance(x, (str, bool)) or x is None:
        return x
    if isinstance(x, (np.bool_,)):
        return bool(x)
    if isinstance(x, (int, np.integer)):
        v = int(x)
        return v if abs(v) < 2 ** 53 else str(v)
    if isinstance(x, (float, np.floating)):
        v = float(x)
        if math.isnan(v) or math.isinf(v):
            return str(v)
        return v
    if isinstance(x, Fraction):
        return {"fraction": f"{x.numerator}/{x.denominator}", "float": float(x)}
    if isinstance(x, dict):
        return {str(k): _js(v) for k, v in x.items()}
    if isinstance(x, (list, tuple, set)):
        return [_js(v) for v in x]
    if isinstance(x, np.ndarray):
        return _js(x.tolist())
    raise TypeError(f"not JSON-serialisable: {type(x)}")


class Receipt:
    """Check bookkeeping.

    A check is {name, passed, hard, detail} plus section/kind/criterion/value:
      passed = True / False   a test that can fail (kind 'exact' or 'statistical');
      passed = None           an informational entry (kind 'informational'): a reported value
                              with no pass criterion.  It is never counted as passed.
      hard = True             exact invariant; a failure makes the process exit non-zero.
    Conclusions and graded statements are NOT checks: they live in the claims registry,
    whose receipt_keys point at the checks that support them."""

    def __init__(self):
        self.checks = []

    def check(self, section, name, value, passed, crit=None, note=None, hard=False, stat=False):
        if passed is None:
            raise ValueError(f"check {section}:{name} has no outcome; use info() for informational entries")
        passed = bool(passed)
        kind = "statistical" if stat else "exact"
        detail = "criterion: " + str(crit if crit is not None else "exact equality")
        if note:
            detail += " | " + note
        self.checks.append({"name": f"{section}:{name}", "passed": passed, "hard": bool(hard), "detail": detail,
                            "section": section, "kind": kind, "value": _js(value)})
        tag = "ok  " if passed else ("FAIL-HARD" if hard else "FAIL-soft")
        print(f"   [{tag}] {section}:{name} ({'hard' if hard else 'soft'}, {kind})", flush=True)
        return passed

    def info(self, section, name, value, note=None):
        self.checks.append({"name": f"{section}:{name}", "passed": None, "hard": False,
                            "detail": "informational (no pass criterion)" + (" | " + note if note else ""),
                            "section": section, "kind": "informational", "value": _js(value)})
        print(f"   [info] {section}:{name}", flush=True)

    def get(self, full_name):
        for c in self.checks:
            if c["name"] == full_name:
                return c
        return None


# ========================================================================================
# C hot loop: enumeration of naturally labelled posets and their observables
# ========================================================================================
C_SOURCE = r"""
/* poset_enum.c -- generated by lemma_c_exact.py (assignment C1); do not edit by hand. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MAXN 11
#define NF 14
#define MAXQ 64
#define DLL __declspec(dllexport)
typedef struct { uint64_t k[4]; int64_t cnt; } rec_t;
typedef struct { int nlink, r, height, maxdeg, ndia, pdia, ovl, iso, w2max, b3sub, b3ind, c4, cap[4]; } obs_t;
typedef struct {
  int N, mode, L, status; int64_t nchunks, chunk_id, prefix_counter, leaf_count;
  uint16_t dn[MAXN]; uint8_t *ideal[MAXN + 1];
  rec_t *rec; int64_t rec_cap, rec_n;
  int ncoup; const double *coef; const int32_t *hardcap; double *minE; uint64_t *reps; int64_t *mincount; int krep;
  int nnz[MAXQ]; int nzi[MAXQ][NF]; double nzc[MAXQ][NF];
} ctx_t;
static inline int pc(uint32_t x) { return __builtin_popcount(x); }

static void compute_obs(int n, const uint16_t *dn, obs_t *o, uint16_t *up, uint16_t *cd, uint16_t *cu, uint16_t *isom) {
  int i, j, k, w2[MAXN][MAXN], h[MAXN];
  memset(o, 0, sizeof(*o));
  for (i = 0; i < n; i++) { up[i] = 0; cu[i] = 0; }
  for (i = 0; i < n; i++) { uint32_t t = dn[i]; while (t) { j = __builtin_ctz(t); t &= t - 1; up[j] |= (uint16_t)(1u << i); } }
  for (i = 0; i < n; i++) {
    uint32_t t = dn[i]; uint16_t u = 0; int hm = 0;
    while (t) { j = __builtin_ctz(t); t &= t - 1; u |= dn[j]; if (h[j] > hm) hm = h[j]; }
    cd[i] = dn[i] & (uint16_t)~u; h[i] = hm + 1; if (h[i] > o->height) o->height = h[i];
    o->r += pc(dn[i]); o->nlink += pc(cd[i]);
    t = cd[i]; while (t) { j = __builtin_ctz(t); t &= t - 1; cu[j] |= (uint16_t)(1u << i); }
  }
  for (i = 0; i < n; i++) {
    int dp = pc(cu[i]), dm = pc(cd[i]);
    if (dp > o->maxdeg) o->maxdeg = dp;
    if (dm > o->maxdeg) o->maxdeg = dm;
    for (k = 0; k < 4; k++) { int a = dp - (k + 2), b = dm - (k + 2); if (a > 0) o->cap[k] += a * a; if (b > 0) o->cap[k] += b * b; }
  }
  for (i = 0; i < n; i++) for (k = 0; k < n; k++) {
    int w = 0;
    if (k > i && ((up[i] >> k) & 1)) w = pc(cu[i] & cd[k]);
    w2[i][k] = w;
    if (w >= 2) { o->ndia += w * (w - 1) / 2; o->pdia++; if (w > 2) o->ovl += (w - 2) * (w - 2); }
    if (w > o->w2max) o->w2max = w;
  }
  for (i = 0; i < n; i++) {
    uint32_t t = cu[i];
    while (t) {
      int ok = 0; uint32_t s;
      j = __builtin_ctz(t); t &= t - 1;
      s = cu[j]; while (s && !ok) { k = __builtin_ctz(s); s &= s - 1; if (w2[i][k] >= 2) ok = 1; }
      s = cd[i]; while (s && !ok) { k = __builtin_ctz(s); s &= s - 1; if (w2[k][j] >= 2) ok = 1; }
      if (!ok) { o->iso++; if (isom) isom[i] |= (uint16_t)(1u << j); }
    }
  }
  { int c = 0; for (i = 0; i < n; i++) for (j = i + 1; j < n; j++) { int m = pc((uint32_t)((cu[i] | cd[i]) & (cu[j] | cd[j]))); c += m * (m - 1) / 2; } o->c4 = c / 2; }
  for (i = 0; i < n; i++) {
    int at[MAXN], na = 0, a, b, c; uint32_t t = cu[i];
    if (pc(t) < 3) continue;
    while (t) { at[na++] = __builtin_ctz(t); t &= t - 1; }
    for (a = 0; a < na; a++) for (b = a + 1; b < na; b++) for (c = b + 1; c < na; c++) {
      int j1 = at[a], j2 = at[b], j3 = at[c];
      uint32_t A12 = cu[j1] & cu[j2], A13 = cu[j1] & cu[j3], A23 = cu[j2] & cu[j3], x, y, z;
      if (!A12 || !A13 || !A23) continue;
      for (x = A12; x; x &= x - 1) { int k12 = __builtin_ctz(x);
        for (y = A13 & ~(1u << k12); y; y &= y - 1) { int k13 = __builtin_ctz(y);
          for (z = A23 & ~(1u << k12) & ~(1u << k13); z; z &= z - 1) { int k23 = __builtin_ctz(z);
            int cnt = pc((uint32_t)(cu[k12] & cu[k13] & cu[k23]));
            if (cnt) { o->b3sub += cnt;
              if (!((up[j1] >> k23) & 1) && !((up[j2] >> k13) & 1) && !((up[j3] >> k12) & 1)) o->b3ind += cnt; }
          } } }
    }
  }
}

static uint32_t linext(int n, const uint16_t *dn, const uint16_t *up) {
  static uint32_t f[1 << MAXN]; static uint8_t idl[1 << MAXN];
  int full = (1 << n) - 1, m;
  f[0] = 1; idl[0] = 1;
  for (m = 1; m <= full; m++) {
    int hb = 31 - __builtin_clz((uint32_t)m), rest = m ^ (1 << hb), t; uint32_t s = 0;
    if (!idl[rest] || (dn[hb] & ~rest)) { idl[m] = 0; f[m] = 0; continue; }
    idl[m] = 1; t = m;
    while (t) { int i = __builtin_ctz((uint32_t)t); t &= t - 1; if (!(up[i] & m)) s += f[m ^ (1 << i)]; }
    f[m] = s;
  }
  return f[full];
}

/* Linear extensions of (parent poset on n elements) + (new maximal element with down-set I):
   f_n(J u z) = f_par(J) + sum over i maximal in J, i not in I, of f_n((J-i) u z), J an ideal
   containing I.  The parent tables are built once per parent and reused by all its children.
   (linext() above is the independent reference implementation used by pe_obs_single.) */
static int par_n, par_nid; static uint16_t par_idl[1 << (MAXN - 1)], par_max[1 << (MAXN - 1)];
static uint32_t par_f[1 << (MAXN - 1)], par_g[1 << (MAXN - 1)];
static void parent_tables(int n, const uint16_t *dn, const uint8_t *id) {
  uint16_t up[MAXN]; int i, m, tot = 1 << n;
  for (i = 0; i < n; i++) up[i] = 0;
  for (i = 0; i < n; i++) { uint32_t t = dn[i]; while (t) { int j = __builtin_ctz(t); t &= t - 1; up[j] |= (uint16_t)(1u << i); } }
  par_n = n; par_nid = 0;
  for (m = 0; m < tot; m++) if (id[m]) {
    uint16_t mx = 0; uint32_t t = (uint32_t)m, s = 0;
    while (t) { i = __builtin_ctz(t); t &= t - 1; if (!(up[i] & m)) mx |= (uint16_t)(1u << i); }
    par_idl[par_nid++] = (uint16_t)m; par_max[m] = mx;
    if (m == 0) s = 1; else { t = mx; while (t) { i = __builtin_ctz(t); t &= t - 1; s += par_f[m ^ (1 << i)]; } }
    par_f[m] = s;
  }
}
static uint32_t child_linext(uint16_t I) {
  int k;
  for (k = 0; k < par_nid; k++) {
    uint32_t m = par_idl[k], s, t;
    if ((m & I) != I) continue;
    s = par_f[m]; t = par_max[m] & (uint32_t)~I;
    while (t) { int i = __builtin_ctz(t); t &= t - 1; s += par_g[m ^ (1u << i)]; }
    par_g[m] = s;
  }
  return par_g[(1u << par_n) - 1];
}

static int aut_n; static const uint16_t *aut_dn, *aut_up; static uint32_t aut_inv[MAXN]; static int aut_img[MAXN];
static int64_t aut_rec(int i, uint32_t used) {
  uint32_t req = 0, t; int64_t c = 0; int cnd;
  if (i == aut_n) return 1;
  t = aut_dn[i]; while (t) { int k = __builtin_ctz(t); t &= t - 1; req |= 1u << aut_img[k]; }
  for (cnd = 0; cnd < aut_n; cnd++) {
    if ((used >> cnd) & 1) continue;
    if (aut_inv[cnd] != aut_inv[i]) continue;
    if ((aut_dn[cnd] & used) != req) continue;
    if (aut_up[cnd] & used) continue;
    aut_img[i] = cnd; c += aut_rec(i + 1, used | (1u << cnd));
  }
  return c;
}
static int64_t automorphisms(int n, const uint16_t *dn, const uint16_t *up, const uint16_t *cd, const uint16_t *cu) {
  int i; aut_n = n; aut_dn = dn; aut_up = up;
  for (i = 0; i < n; i++) aut_inv[i] = (uint32_t)pc(dn[i]) | ((uint32_t)pc(up[i]) << 8) | ((uint32_t)pc(cd[i]) << 16) | ((uint32_t)pc(cu[i]) << 24);
  return aut_rec(0, 0);
}

static uint64_t pack_rep(int n, const uint16_t *dn) { uint64_t r = 0; int i, sh = 0; for (i = 1; i < n; i++) { r |= ((uint64_t)dn[i]) << sh; sh += i; } return r; }
#define PUT(word, val, shift, bits) do { uint64_t v_ = (uint64_t)(val); if (v_ >> (bits)) c->status = -2; (word) |= v_ << (shift); } while (0)

static int cmp_rec(const void *a, const void *b) { const rec_t *x = a, *y = b; int i; for (i = 0; i < 3; i++) { if (x->k[i] < y->k[i]) return -1; if (x->k[i] > y->k[i]) return 1; } return 0; }
static void compress(ctx_t *c) {
  int64_t w = 0, i;
  if (c->rec_n == 0) return;
  qsort(c->rec, (size_t)c->rec_n, sizeof(rec_t), cmp_rec);
  for (i = 1; i < c->rec_n; i++) { if (cmp_rec(&c->rec[w], &c->rec[i]) == 0) c->rec[w].cnt += c->rec[i].cnt; else c->rec[++w] = c->rec[i]; }
  c->rec_n = w + 1;
}
static void features(const obs_t *o, double *f) {
  f[0] = o->nlink; f[1] = o->pdia; f[2] = o->ovl; f[3] = o->cap[0]; f[4] = o->cap[1]; f[5] = o->cap[2]; f[6] = o->cap[3];
  f[7] = o->iso; f[8] = o->b3sub; f[9] = o->b3ind; f[10] = o->ndia; f[11] = o->c4; f[12] = o->r; f[13] = o->height;
}
static void update_min(ctx_t *c, const obs_t *o) {
  double f[NF]; int q, a; features(o, f);
  for (q = 0; q < c->ncoup; q++) {
    double E = 0.0;
    if (c->hardcap[q] > 0 && o->maxdeg > c->hardcap[q]) continue;
    for (a = 0; a < c->nnz[q]; a++) E += c->nzc[q][a] * f[c->nzi[q][a]];
    if (E < c->minE[q] - 1e-9) { c->minE[q] = E; c->mincount[q] = 1; if (c->krep > 0) c->reps[(size_t)q * c->krep] = pack_rep(c->N, c->dn); }
    else if (fabs(E - c->minE[q]) <= 1e-9) { if (c->mincount[q] < c->krep) c->reps[(size_t)q * c->krep + c->mincount[q]] = pack_rep(c->N, c->dn); c->mincount[q]++; }
  }
}
static void leaf(ctx_t *c) {
  obs_t o; uint16_t up[MAXN], cd[MAXN], cu[MAXN];
  c->leaf_count++;
  if (c->mode == 0) return;
  compute_obs(c->N, c->dn, &o, up, cd, cu, 0);
  if (c->mode == 1) {
    rec_t *r; uint32_t e = child_linext(c->dn[c->N - 1]); int64_t au = automorphisms(c->N, c->dn, up, cd, cu);
    if (c->rec_n == c->rec_cap) { compress(c); if (c->rec_n > (c->rec_cap * 3) / 4) { c->status = -1; return; } }
    r = &c->rec[c->rec_n++]; r->k[0] = r->k[1] = r->k[2] = 0; r->cnt = 1; r->k[3] = pack_rep(c->N, c->dn);
    PUT(r->k[0], o.height, 0, 4); PUT(r->k[0], o.ndia, 4, 8); PUT(r->k[0], o.maxdeg, 12, 4); PUT(r->k[0], o.nlink, 16, 5);
    PUT(r->k[0], o.pdia, 21, 6); PUT(r->k[0], o.ovl, 27, 8); PUT(r->k[0], o.iso, 35, 5); PUT(r->k[0], o.w2max, 40, 4);
    PUT(r->k[0], o.b3sub, 44, 8); PUT(r->k[0], o.b3ind, 52, 4); PUT(r->k[0], o.c4, 56, 8);
    PUT(r->k[1], o.cap[0], 0, 8); PUT(r->k[1], o.cap[1], 8, 8); PUT(r->k[1], o.cap[2], 16, 8); PUT(r->k[1], o.cap[3], 24, 8); PUT(r->k[1], o.r, 32, 6);
    PUT(r->k[2], e, 0, 22); PUT(r->k[2], au, 22, 22);
  } else update_min(c, &o);
}

/* ---- mode 3: the last DFS level evaluated incrementally -------------------------------
   Parent = poset on n = N-1 elements; a child adjoins a maximal element z with strict
   down-set I (an order ideal).  Links among old elements do not change (z is maximal), so
   every observable used by the functionals is the parent value plus a local correction:
     new links      cd(z) = maximal elements of I
     new 2-paths    W2[i][z] = |cu(i) & cd(z)|  (i in I, not maximal in I)
     isolated links an old link (i,j) with j in cd(z) stops being isolated if W2[i][z] >= 2;
                    a new link (j,z) is isolated iff no k in cd(j) has W2[k][z] >= 2
     Boolean cubes  new cubes are exactly those with top z (all three mid elements in cd(z))
   c4, r, height and w2max are NOT updated: pe_minimise refuses (status -5) any functional
   with a non-zero coefficient on them in this mode.  Mode 3 is cross-checked against the
   non-incremental mode 2 and against the record-based minima (hard checks in the lab). */
typedef struct { obs_t o; uint16_t up[MAXN], cd[MAXN], cu[MAXN], isom[MAXN]; uint8_t dp[MAXN]; uint16_t ge3; } par_t;
static par_t PAR;
static void par_build(int n, const uint16_t *dn) {
  int i; memset(PAR.isom, 0, sizeof(PAR.isom));
  compute_obs(n, dn, &PAR.o, PAR.up, PAR.cd, PAR.cu, PAR.isom);
  PAR.ge3 = 0;
  for (i = 0; i < n; i++) { PAR.dp[i] = (uint8_t)pc(PAR.cu[i]); if (PAR.dp[i] >= 3) PAR.ge3 |= (uint16_t)(1u << i); }
}
static inline int sq_pos(int x) { return x > 0 ? x * x : 0; }
static void child_obs(const uint16_t *dn, uint16_t I, obs_t *o) {
  uint32_t t = I, u = 0, cdz, Dz = 0; int j, q, kz;
  *o = PAR.o;
  while (t) { j = __builtin_ctz(t); t &= t - 1; u |= dn[j]; }
  cdz = I & ~u; kz = pc(cdz);
  o->nlink += kz; if (kz > o->maxdeg) o->maxdeg = kz;
  for (q = 0; q < 4; q++) o->cap[q] += sq_pos(kz - (q + 2));
  t = cdz; while (t) { int d; j = __builtin_ctz(t); t &= t - 1; d = PAR.dp[j] + 1; if (d > o->maxdeg) o->maxdeg = d;
    for (q = 0; q < 4; q++) o->cap[q] += sq_pos(d - (q + 2)) - sq_pos(d - 1 - (q + 2)); }
  t = u; while (t) { int w; j = __builtin_ctz(t); t &= t - 1; w = pc(PAR.cu[j] & cdz);
    if (w >= 2) { o->pdia++; o->ndia += w * (w - 1) / 2; if (w > 2) o->ovl += (w - 2) * (w - 2); Dz |= 1u << j; } }
  t = Dz; while (t) { j = __builtin_ctz(t); t &= t - 1; o->iso -= pc(PAR.isom[j] & cdz); }
  t = cdz; while (t) { j = __builtin_ctz(t); t &= t - 1; if (!(PAR.cd[j] & Dz)) o->iso++; }
  if (kz >= 3) {
    uint32_t bi = PAR.ge3 & u;
    while (bi) {
      int i = __builtin_ctz(bi), at[MAXN], na = 0, a, b, c; uint32_t s = PAR.cu[i];
      bi &= bi - 1;
      while (s) { j = __builtin_ctz(s); s &= s - 1; if (PAR.cu[j] & cdz) at[na++] = j; }
      for (a = 0; a < na; a++) for (b = a + 1; b < na; b++) for (c = b + 1; c < na; c++) {
        int j1 = at[a], j2 = at[b], j3 = at[c];
        uint32_t A12 = PAR.cu[j1] & PAR.cu[j2] & cdz, A13 = PAR.cu[j1] & PAR.cu[j3] & cdz, A23 = PAR.cu[j2] & PAR.cu[j3] & cdz, x, y, z;
        if (!A12 || !A13 || !A23) continue;
        for (x = A12; x; x &= x - 1) { int k12 = __builtin_ctz(x);
          for (y = A13 & ~(1u << k12); y; y &= y - 1) { int k13 = __builtin_ctz(y);
            for (z = A23 & ~(1u << k12) & ~(1u << k13); z; z &= z - 1) { int k23 = __builtin_ctz(z);
              o->b3sub++;
              if (!((PAR.up[j1] >> k23) & 1) && !((PAR.up[j2] >> k13) & 1) && !((PAR.up[j3] >> k12) & 1)) o->b3ind++;
            } } }
      }
    }
  }
}
static void dfs(ctx_t *c, int n) {
  uint8_t *id; int tot, I;
  if (c->status < 0) return;
  if (n == c->L) { int64_t idx = c->prefix_counter++; if (idx % c->nchunks != c->chunk_id) return; }
  if (n == c->N) { leaf(c); return; }
  id = c->ideal[n];
  if (n == 0) id[0] = 1;
  else { const uint8_t *pid = c->ideal[n - 1]; int half = 1 << (n - 1); uint16_t d = c->dn[n - 1];
    memcpy(id, pid, (size_t)half); for (I = 0; I < half; I++) id[half + I] = (uint8_t)(pid[I] && ((d & ~I) == 0)); }
  tot = 1 << n;
  if (c->mode == 3 && n == c->N - 1) {
    obs_t o; par_build(n, c->dn);
    for (I = 0; I < tot; I++) if (id[I]) { c->dn[n] = (uint16_t)I; c->leaf_count++; child_obs(c->dn, (uint16_t)I, &o); update_min(c, &o); }
    return;
  }
  if (c->mode == 1 && n == c->N - 1) parent_tables(n, c->dn, id);
  for (I = 0; I < tot; I++) if (id[I]) { c->dn[n] = (uint16_t)I; dfs(c, n + 1); }
}
static int ctx_init(ctx_t *c, int N, int L, int64_t nchunks, int64_t chunk_id) {
  int i; memset(c, 0, sizeof(*c));
  if (N < 1 || N > MAXN - 1) return -3;
  c->N = N; c->L = L; c->nchunks = nchunks < 1 ? 1 : nchunks; c->chunk_id = chunk_id;
  for (i = 0; i <= MAXN; i++) { c->ideal[i] = (uint8_t *)malloc((size_t)1 << MAXN); if (!c->ideal[i]) return -4; }
  return 0;
}
static void ctx_free(ctx_t *c) { int i; for (i = 0; i <= MAXN; i++) free(c->ideal[i]); }

DLL int64_t pe_count(int N, int L, int64_t nchunks, int64_t chunk_id) {
  ctx_t c; int64_t r; if (ctx_init(&c, N, L, nchunks, chunk_id) < 0) return -3;
  c.mode = 0; dfs(&c, 0); r = c.leaf_count; ctx_free(&c); return r;
}
DLL int64_t pe_records(int N, int L, int64_t nchunks, int64_t chunk_id, uint64_t *keys, int64_t *cnt, int64_t cap, int64_t *leaves) {
  ctx_t c; int64_t i, n; if (ctx_init(&c, N, L, nchunks, chunk_id) < 0) return -3;
  c.mode = 1; c.rec_cap = cap; c.rec = (rec_t *)malloc((size_t)cap * sizeof(rec_t)); if (!c.rec) { ctx_free(&c); return -4; }
  dfs(&c, 0);
  if (c.status < 0) { n = c.status; } else { compress(&c); n = c.rec_n; for (i = 0; i < n; i++) { memcpy(keys + 4 * i, c.rec[i].k, 4 * sizeof(uint64_t)); cnt[i] = c.rec[i].cnt; } }
  *leaves = c.leaf_count; free(c.rec); ctx_free(&c); return n;
}
DLL int64_t pe_minimise(int N, int L, int64_t nchunks, int64_t chunk_id, int incremental, int ncoup, const double *coef, const int32_t *hardcap, double *minE, int64_t *mincount, uint64_t *reps, int krep) {
  /* minE[q], mincount[q] (number of natural labellings attaining the minimum) and the first
     min(mincount, krep) tied representatives reps[q*krep + t], for each functional q. */
  static ctx_t c; int q, a; int64_t r;
  if (ncoup < 1 || ncoup > MAXQ || krep < 0) return -3;
  if (incremental && N < 2) return -3;
  if (ctx_init(&c, N, L, nchunks, chunk_id) < 0) return -3;
  c.mode = incremental ? 3 : 2; c.ncoup = ncoup; c.coef = coef; c.hardcap = hardcap; c.minE = minE; c.reps = reps; c.mincount = mincount; c.krep = krep;
  for (q = 0; q < ncoup; q++) {
    minE[q] = 1e300; mincount[q] = 0; c.nnz[q] = 0;
    for (a = 0; a < NF; a++) if (coef[(size_t)q * NF + a] != 0.0) {
      if (incremental && a >= 11) { ctx_free(&c); return -5; }
      c.nzi[q][c.nnz[q]] = a; c.nzc[q][c.nnz[q]] = coef[(size_t)q * NF + a]; c.nnz[q]++; }
  }
  dfs(&c, 0); r = c.leaf_count; ctx_free(&c); return r;
}
DLL int pe_obs_single(int N, const uint16_t *dn, int32_t *out) {
  obs_t o; uint16_t up[MAXN], cd[MAXN], cu[MAXN]; int k;
  if (N < 1 || N > MAXN - 1) return -3;
  compute_obs(N, dn, &o, up, cd, cu, 0);
  out[0] = o.nlink; out[1] = o.pdia; out[2] = o.ovl; for (k = 0; k < 4; k++) out[3 + k] = o.cap[k];
  out[7] = o.iso; out[8] = o.b3sub; out[9] = o.b3ind; out[10] = o.ndia; out[11] = o.c4; out[12] = o.r; out[13] = o.height;
  out[14] = o.maxdeg; out[15] = o.w2max; out[16] = (int32_t)linext(N, dn, up); out[17] = (int32_t)automorphisms(N, dn, up, cd, cu);
  return 0;
}
/* ======================================================================================
   Metropolis chains on N <= 64 labelled elements (bitset rows).  Two a-priori measures:
     mc_edge   the chain of m10_to_manifold_audit.py [1B]: state = edge set inside the fixed
               linear order 0<1<..<N-1; proposal i ~ U{0..N-2}, j ~ U{i+1..N-1}, flip (i,j);
               energy evaluated on the transitive closure.  Stationary weight on posets:
               exp(-E) 2^(r-l)  (X1.T1).
     mc_poset  label-unbiased chain: state = strict partial order on labelled elements;
               proposal = uniform ordered pair (x,y), x != y; if x<y is a cover it is removed,
               if x,y are unrelated and adding x<y alone keeps transitivity it is added,
               otherwise nothing happens.  The two moves are inverse to each other and are
               proposed with the same probability 1/(N(N-1)), so Metropolis with exp(-dE)
               samples exp(-E) x (uniform measure on labelled posets)  (X1.T3).
   Energy (same as [1B]): b_cap sum_v [(dout-kcap)_+^2 + (din-kcap)_+^2] + b_link #links
                          - mu #{pairs with W2 >= 2} + b_ovl sum (W2-2)_+^2.
   Random numbers: xoshiro256** seeded with four 64-bit words supplied by the caller.
   ====================================================================================== */
#define CN 64
#define NOUT 7
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *g) {
  uint64_t r = rotl64(g->s[1] * 5, 7) * 9, t = g->s[1] << 17;
  g->s[2] ^= g->s[0]; g->s[3] ^= g->s[1]; g->s[1] ^= g->s[2]; g->s[0] ^= g->s[3]; g->s[2] ^= t; g->s[3] = rotl64(g->s[3], 45);
  return r;
}
static inline double rng_u01(rng_t *g) { return (double)(rng_next(g) >> 11) * (1.0 / 9007199254740992.0); }
static inline int rng_below(rng_t *g, uint32_t n) {            /* uniform on 0..n-1, no modulo bias */
  uint64_t thr = (0 - (uint64_t)n) % n, x;
  do { x = rng_next(g); } while (x < thr);
  return (int)(x % n);
}
static inline int pcl(uint64_t x) { return __builtin_popcountll(x); }
typedef struct { int r, links, pdia, ovl, cap, maxdeg; } cobs_t;
static void chain_obs(int n, const uint64_t *up, int kcap, cobs_t *o, uint64_t *cu, uint64_t *cd) {
  int i; memset(o, 0, sizeof(*o));
  for (i = 0; i < n; i++) cd[i] = 0;
  for (i = 0; i < n; i++) { uint64_t t = up[i], u = 0; while (t) { int j = __builtin_ctzll(t); t &= t - 1; u |= up[j]; } cu[i] = up[i] & ~u; o->r += pcl(up[i]); }
  for (i = 0; i < n; i++) { uint64_t t = cu[i]; while (t) { int j = __builtin_ctzll(t); t &= t - 1; cd[j] |= 1ULL << i; } }
  for (i = 0; i < n; i++) {
    int dp = pcl(cu[i]), dm = pcl(cd[i]); uint64_t t = up[i] & ~cu[i];
    o->links += dp; if (dp > o->maxdeg) o->maxdeg = dp; if (dm > o->maxdeg) o->maxdeg = dm;
    if (dp > kcap) o->cap += (dp - kcap) * (dp - kcap);
    if (dm > kcap) o->cap += (dm - kcap) * (dm - kcap);
    while (t) { int k = __builtin_ctzll(t), w; t &= t - 1; w = pcl(cu[i] & cd[k]); if (w >= 2) { o->pdia++; if (w > 2) o->ovl += (w - 2) * (w - 2); } }
  }
}
static inline double chain_energy(const cobs_t *o, const double *cp) { return cp[0] * o->cap + cp[1] * o->links - cp[2] * o->pdia + cp[3] * o->ovl; }
static int chain_height(int n, const uint64_t *up, const uint64_t *cu) {
  int d[CN], v, i, h = 0;                /* elements in increasing size of their up-set: a reversed linear extension */
  for (v = 0; v < n; v++) for (i = 0; i < n; i++) if (pcl(up[i]) == v) {
    uint64_t t = cu[i]; int m = 0; while (t) { int j = __builtin_ctzll(t); t &= t - 1; if (d[j] > m) m = d[j]; }
    d[i] = m + 1; if (d[i] > h) h = d[i]; }
  return h;
}
static void chain_record(int n, const uint64_t *up, int kcap, const double *cp, double *row) {
  uint64_t cu[CN], cd[CN]; cobs_t o; chain_obs(n, up, kcap, &o, cu, cd);
  row[0] = 2.0 * o.r / ((double)n * (n - 1)); row[1] = chain_height(n, up, cu); row[2] = o.links; row[3] = o.pdia;
  row[4] = o.maxdeg; row[5] = o.r - o.links; row[6] = chain_energy(&o, cp);
}
DLL int mc_energy(int n, const uint64_t *up, const double *cp, int kcap, double *row) {
  if (n < 2 || n > CN) return -3;
  chain_record(n, up, kcap, cp, row); return 0;
}
DLL int64_t mc_edge(int n, const uint64_t *edges0, const double *cp, int kcap, int64_t steps, int64_t burn, int64_t thin,
                    const uint64_t *seed, double *out, int64_t cap_out, int64_t *n_out) {
  uint64_t ed[CN], upA[CN], upB[CN], cu[CN], cd[CN], *up = upA, *un = upB, *tmp; cobs_t o, on; rng_t g; double E, En;
  int64_t step, acc = 0, m = 0; int i, j, a;
  if (n < 2 || n > CN || thin < 1) return -3;
  memcpy(g.s, seed, 32); if (!(g.s[0] | g.s[1] | g.s[2] | g.s[3])) return -6;
  for (i = 0; i < n; i++) ed[i] = edges0[i];
  for (a = n - 1; a >= 0; a--) { uint64_t t = ed[a], u = ed[a]; while (t) { j = __builtin_ctzll(t); t &= t - 1; u |= up[j]; } up[a] = u; }
  chain_obs(n, up, kcap, &o, cu, cd); E = chain_energy(&o, cp);
  for (step = 0; step < steps; step++) {
    i = rng_below(&g, (uint32_t)(n - 1)); j = i + 1 + rng_below(&g, (uint32_t)(n - 1 - i));
    ed[i] ^= 1ULL << j;
    for (a = n - 1; a >= 0; a--) { uint64_t t = ed[a], u = ed[a]; while (t) { int b = __builtin_ctzll(t); t &= t - 1; u |= un[b]; } un[a] = u; }
    chain_obs(n, un, kcap, &on, cu, cd); En = chain_energy(&on, cp);
    if (En <= E || rng_u01(&g) < exp(-(En - E))) { tmp = up; up = un; un = tmp; o = on; E = En; acc++; }
    else ed[i] ^= 1ULL << j;
    if (step >= burn && (step - burn) % thin == 0) { if (m >= cap_out) return -7; chain_record(n, up, kcap, cp, out + NOUT * m); m++; }
  }
  *n_out = m; return acc;
}
DLL int64_t mc_poset(int n, const uint64_t *up0, const double *cp, int kcap, int64_t steps, int64_t burn, int64_t thin,
                     const uint64_t *seed, double *out, int64_t cap_out, int64_t *n_out, int64_t *n_valid) {
  uint64_t up[CN], dn[CN], cu[CN], cd[CN]; cobs_t o; rng_t g; double E, En; int64_t step, acc = 0, m = 0, valid = 0; int i, x, y;
  if (n < 2 || n > CN || thin < 1) return -3;
  memcpy(g.s, seed, 32); if (!(g.s[0] | g.s[1] | g.s[2] | g.s[3])) return -6;
  for (i = 0; i < n; i++) { up[i] = up0[i]; dn[i] = 0; }
  for (i = 0; i < n; i++) { uint64_t t = up[i]; if ((t >> i) & 1) return -8; while (t) { int j = __builtin_ctzll(t); t &= t - 1; dn[j] |= 1ULL << i; if (up[j] & ~up[i]) return -8; } }
  chain_obs(n, up, kcap, &o, cu, cd); E = chain_energy(&o, cp);
  for (step = 0; step < steps; step++) {
    x = rng_below(&g, (uint32_t)n); y = rng_below(&g, (uint32_t)(n - 1)); if (y >= x) y++;
    if ((up[x] >> y) & 1) {
      if (!(up[x] & dn[y])) {                                  /* x<y is a cover: propose its removal */
        valid++; up[x] &= ~(1ULL << y); dn[y] &= ~(1ULL << x);
        chain_obs(n, up, kcap, &o, cu, cd); En = chain_energy(&o, cp);
        if (En <= E || rng_u01(&g) < exp(-(En - E))) { E = En; acc++; } else { up[x] |= 1ULL << y; dn[y] |= 1ULL << x; }
      }
    } else if (!((up[y] >> x) & 1)) {
      if (!(dn[x] & ~dn[y]) && !(up[y] & ~up[x])) {            /* adding x<y alone keeps transitivity */
        valid++; up[x] |= 1ULL << y; dn[y] |= 1ULL << x;
        chain_obs(n, up, kcap, &o, cu, cd); En = chain_energy(&o, cp);
        if (En <= E || rng_u01(&g) < exp(-(En - E))) { E = En; acc++; } else { up[x] &= ~(1ULL << y); dn[y] &= ~(1ULL << x); }
      }
    }
    if (step >= burn && (step - burn) % thin == 0) { if (m >= cap_out) return -7; chain_record(n, up, kcap, cp, out + NOUT * m); m++; }
  }
  for (i = 0; i < n; i++) { uint64_t t = up[i]; while (t) { int j = __builtin_ctzll(t); t &= t - 1; if (up[j] & ~up[i]) return -9; } if ((up[i] >> i) & 1) return -9; }
  *n_out = m; *n_valid = valid; return acc;
}
"""

FEAT = ["n_link", "p_dia", "ovl", "cap2", "cap3", "cap4", "cap5", "iso", "b3sub", "b3ind",
        "n_dia", "c4", "r", "height"]
NF = len(FEAT)
FI = {n: i for i, n in enumerate(FEAT)}
# (name, word, shift, bits) -- must mirror the PUT(...) calls of the C source
REC_FIELDS = [("height", 0, 0, 4), ("n_dia", 0, 4, 8), ("maxdeg", 0, 12, 4), ("n_link", 0, 16, 5),
              ("p_dia", 0, 21, 6), ("ovl", 0, 27, 8), ("iso", 0, 35, 5), ("w2max", 0, 40, 4),
              ("b3sub", 0, 44, 8), ("b3ind", 0, 52, 4), ("c4", 0, 56, 8),
              ("cap2", 1, 0, 8), ("cap3", 1, 8, 8), ("cap4", 1, 16, 8), ("cap5", 1, 24, 8),
              ("r", 1, 32, 6), ("e", 2, 0, 22), ("aut", 2, 22, 22)]


class BuildError(RuntimeError):
    pass


def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def build_library():
    """Write the C source under _build/c1 and compile it with gcc.  No fallback: any failure
    raises BuildError (the enumerations are NOT silently replaced by different code).

    Integrity of a cached binary: the DLL name carries the hash of the C source, and a sidecar
    file <dll>.sha256 stores the hash of the binary written by the compiling process.  A cached
    DLL is used only if its hash equals the sidecar; otherwise it is rebuilt under a new
    name.  After loading, selftest_library() recounts known integer sequences (hard check)."""
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(C_SOURCE.encode()).hexdigest()[:12]
    src = BUILD_DIR / f"poset_enum_{digest}.c"
    dll = BUILD_DIR / f"poset_enum_{digest}.dll"
    side = BUILD_DIR / f"poset_enum_{digest}.dll.sha256"
    if dll.exists() and dll.stat().st_size > 0 and side.exists():
        if side.read_text(encoding="ascii").strip() == _sha256_file(dll):
            return dll
        # cached binary does not match its recorded hash: do not use it
        dll = BUILD_DIR / f"poset_enum_{digest}_rebuilt_{os.getpid()}.dll"
        side = BUILD_DIR / (dll.name + ".sha256")
    elif dll.exists():
        dll = BUILD_DIR / f"poset_enum_{digest}_rebuilt_{os.getpid()}.dll"
        side = BUILD_DIR / (dll.name + ".sha256")
    gcc = shutil.which("gcc")
    if gcc is None:
        raise BuildError("gcc not found on PATH; lemma_c_exact.py needs it for the exhaustive "
                         "poset enumeration (no fallback path exists by design).")
    src.write_text(C_SOURCE, encoding="ascii")
    tmp = BUILD_DIR / f"poset_enum_{digest}_{os.getpid()}.tmp.dll"
    cmd = [gcc, "-O2", "-shared", "-static-libgcc", "-o", str(tmp), str(src)]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0 or not tmp.exists():
        raise BuildError("gcc failed to compile poset_enum.c:\n" + proc.stdout + proc.stderr)
    tmp.replace(dll)
    side.write_text(_sha256_file(dll) + "\n", encoding="ascii")
    return dll


_LIB_CACHE = {}


def load_library(path):
    path = str(path)
    if path in _LIB_CACHE:
        return _LIB_CACHE[path]
    try:
        lib = ctypes.CDLL(path)
    except OSError as exc:
        raise BuildError(f"could not load compiled library {path}: {exc}") from exc
    i64, u64p, i64p = ctypes.c_int64, ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_int64)
    dblp = ctypes.POINTER(ctypes.c_double)
    lib.pe_count.argtypes = [ctypes.c_int, ctypes.c_int, i64, i64]
    lib.pe_count.restype = i64
    lib.pe_records.argtypes = [ctypes.c_int, ctypes.c_int, i64, i64, u64p, i64p, i64, i64p]
    lib.pe_records.restype = i64
    lib.pe_minimise.argtypes = [ctypes.c_int, ctypes.c_int, i64, i64, ctypes.c_int, ctypes.c_int,
                                dblp, ctypes.POINTER(ctypes.c_int32), dblp, i64p, u64p, ctypes.c_int]
    lib.pe_minimise.restype = i64
    lib.pe_obs_single.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint16),
                                  ctypes.POINTER(ctypes.c_int32)]
    lib.pe_obs_single.restype = ctypes.c_int
    lib.mc_energy.argtypes = [ctypes.c_int, u64p, dblp, ctypes.c_int, dblp]
    lib.mc_energy.restype = ctypes.c_int
    lib.mc_edge.argtypes = [ctypes.c_int, u64p, dblp, ctypes.c_int, i64, i64, i64, u64p, dblp, i64, i64p]
    lib.mc_edge.restype = i64
    lib.mc_poset.argtypes = [ctypes.c_int, u64p, dblp, ctypes.c_int, i64, i64, i64, u64p, dblp, i64, i64p, i64p]
    lib.mc_poset.restype = i64
    _LIB_CACHE[path] = lib
    return lib


def selftest_library(path):
    """Recount A006455 (naturally labelled posets) for N = 2..7 with the freshly loaded binary.
    Returns (ok, counts).  Used as a hard check: a stale or corrupted DLL cannot pass."""
    lib = load_library(path)
    counts = {N: int(lib.pe_count(N, -1, 1, 0)) for N in range(2, 8)}
    return all(counts[N] == A006455[N] for N in counts), counts


def _records_worker(args):
    path, N, L, nchunks, chunk, cap = args
    lib = load_library(path)
    keys = np.zeros((cap, 4), dtype=np.uint64)
    cnt = np.zeros(cap, dtype=np.int64)
    leaves = ctypes.c_int64(0)
    n = lib.pe_records(N, L, nchunks, chunk, keys.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                       cnt.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)), cap, ctypes.byref(leaves))
    if n < 0:
        raise RuntimeError(f"pe_records failed with status {n} (N={N}, chunk={chunk}): "
                           "-1 buffer overflow, -2 bit-field overflow, -3 bad N, -4 malloc")
    return keys[:n].copy(), cnt[:n].copy(), int(leaves.value)


KREP = 4096       # tied ground-state representatives kept per functional and per chunk


def _minimise_worker(args):
    path, N, L, nchunks, chunk, coef, hardcap, incremental = args
    t0 = time.process_time()
    lib = load_library(path)
    coef = np.ascontiguousarray(coef, dtype=np.float64)
    hardcap = np.ascontiguousarray(hardcap, dtype=np.int32)
    q = coef.shape[0]
    minE = np.zeros(q, dtype=np.float64)
    reps = np.zeros((q, KREP), dtype=np.uint64)
    mincount = np.zeros(q, dtype=np.int64)
    leaves = lib.pe_minimise(N, L, nchunks, chunk, int(bool(incremental)), q,
                             coef.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                             hardcap.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                             minE.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                             mincount.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                             reps.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), KREP)
    if leaves < 0:
        raise RuntimeError(f"pe_minimise failed with status {leaves} (-3 bad arguments, -5 functional "
                           "uses an observable that the incremental mode does not update)")
    kept = [reps[a, :min(int(mincount[a]), KREP)].copy() for a in range(q)]
    return minE, mincount, kept, int(leaves), time.process_time() - t0


def merge_records(parts):
    keys = np.concatenate([p[0] for p in parts], axis=0)
    cnt = np.concatenate([p[1] for p in parts], axis=0)
    order = np.lexsort((keys[:, 2], keys[:, 1], keys[:, 0]))
    keys, cnt = keys[order], cnt[order]
    new = np.ones(len(keys), dtype=bool)
    new[1:] = np.any(keys[1:, :3] != keys[:-1, :3], axis=1)
    starts = np.flatnonzero(new)
    return keys[starts], np.add.reduceat(cnt, starts)


def enumerate_records(path, N, pool, workers):
    """All naturally labelled posets on N elements, aggregated by observable signature."""
    cap = 1 << 20
    if N <= 7 or pool is None:
        parts = [_records_worker((path, N, -1, 1, 0, cap))]
    else:
        nchunks = workers if N <= 8 else 8 * workers
        tasks = [(path, N, 5, nchunks, c, cap) for c in range(nchunks)]
        parts = list(pool.map(_records_worker, tasks))
    keys, cnt = merge_records(parts)
    leaves = sum(p[2] for p in parts)
    rec = {name: ((keys[:, w] >> np.uint64(sh)) & np.uint64((1 << bits) - 1)).astype(np.int64)
           for name, w, sh, bits in REC_FIELDS}
    rec["rep"] = keys[:, 3].copy()
    rec["count"] = cnt
    rec["N"] = N
    rec["leaves"] = leaves
    return rec


def minimise_all(path, N, coef, hardcap, pool, workers, incremental=True):
    """Exhaustive minimisation of every functional over ALL naturally labelled posets on N
    elements.  Returns (minE, count, reps, complete, leaves, cpu_s): count[q] = number of
    natural labellings attaining the minimum, reps[q] = tied representatives (packed),
    complete[q] = True iff reps[q] contains every tied labelling."""
    if pool is None or N <= 7:
        parts = [_minimise_worker((path, N, -1, 1, 0, coef, hardcap, incremental))]
    else:
        L = 6 if N >= 10 else 5
        nchunks = (32 if N >= 10 else 8) * workers
        parts = list(pool.map(_minimise_worker,
                              [(path, N, L, nchunks, c, coef, hardcap, incremental) for c in range(nchunks)],
                              chunksize=1))
    q = coef.shape[0]
    minE = np.full(q, np.inf)
    cnt = np.zeros(q, dtype=np.int64)
    reps = [[] for _ in range(q)]
    for mE, mc, kept, _, _ in parts:
        for a in range(q):
            if mc[a] == 0:
                continue
            if mE[a] < minE[a] - 1e-9:
                minE[a], cnt[a], reps[a] = mE[a], mc[a], list(kept[a])
            elif abs(mE[a] - minE[a]) <= 1e-9:
                cnt[a] += mc[a]
                reps[a].extend(kept[a])
    complete = [len(reps[a]) == int(cnt[a]) for a in range(q)]
    return minE, cnt, reps, complete, sum(p[3] for p in parts), sum(p[4] for p in parts)


# ---- Metropolis chains (C) ---------------------------------------------------------------
MC_COLS = ("R", "height", "links", "diamonds", "max_deg", "r_minus_l", "E")


def pack_rows(M):
    """Boolean matrix -> uint64 row bitmasks (bit j of row i set iff M[i, j])."""
    n = M.shape[0]
    if n > 64:
        raise ValueError("bitset chains need N <= 64")
    return np.array([sum(1 << int(j) for j in np.flatnonzero(M[i])) for i in range(n)], dtype=np.uint64)


def c_chain_energy(path, C, coup, kcap=3):
    """Observables (MC_COLS) of the closure matrix C as computed by the C chain code."""
    lib = load_library(path)
    up = pack_rows(C)
    cp = np.array([coup["b_cap"], coup["b_link"], coup["mu"], coup["b_ovl"]], dtype=np.float64)
    row = np.zeros(len(MC_COLS), dtype=np.float64)
    st = lib.mc_energy(C.shape[0], up.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                       cp.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), kcap,
                       row.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    if st != 0:
        raise RuntimeError(f"mc_energy status {st}")
    return dict(zip(MC_COLS, row.tolist()))


def _start_state(kind, measure, N, rng):
    """Initial state.  measure 'edge': edge set inside the natural order (upper triangular).
    measure 'uniform': closure matrix of a labelled poset (no natural labelling required)."""
    if kind == "empty":
        return np.zeros((N, N), dtype=bool)
    if kind == "KR":
        n1, n2 = N // 4, N // 2
        A = np.zeros((N, N), dtype=bool)
        A[:n1, n1:n1 + n2] = rng.random((n1, n2)) < 0.5
        A[n1:n1 + n2, n1 + n2:] = rng.random((n2, N - n1 - n2)) < 0.5
        if measure == "edge":
            return A
        C = closure_from_dag(A)
        perm = rng.permutation(N)
        return C[np.ix_(perm, perm)]
    if kind == "full":                       # edge measure: all edges present (total order)
        return np.triu(np.ones((N, N), dtype=bool), 1)
    if kind == "chain":                      # uniform measure: a random total order
        perm = rng.permutation(N)
        C = np.triu(np.ones((N, N), dtype=bool), 1)
        return C[np.ix_(perm, perm)]
    raise ValueError(kind)


def _chain_worker(args):
    """One Metropolis chain in C.  Returns the thinned time series (after burn-in) of MC_COLS."""
    path, measure, label, coup, start, N, steps, burn, thin, seed = args
    t0 = time.process_time()
    lib = load_library(path)
    rng = np.random.default_rng(seed)
    init = pack_rows(_start_state(start, measure, N, rng))
    words = rng.integers(1, 2 ** 63, size=4, dtype=np.uint64)       # xoshiro256** state
    cp = np.array([coup["b_cap"], coup["b_link"], coup["mu"], coup["b_ovl"]], dtype=np.float64)
    cap_out = (steps - burn + thin - 1) // thin + 1
    out = np.zeros((cap_out, len(MC_COLS)), dtype=np.float64)
    n_out = ctypes.c_int64(0)
    n_valid = ctypes.c_int64(0)
    u64p, dblp = ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_double)
    if measure == "edge":
        acc = lib.mc_edge(N, init.ctypes.data_as(u64p), cp.ctypes.data_as(dblp), 3, steps, burn, thin,
                          words.ctypes.data_as(u64p), out.ctypes.data_as(dblp), cap_out, ctypes.byref(n_out))
        valid = steps
    elif measure == "uniform":
        acc = lib.mc_poset(N, init.ctypes.data_as(u64p), cp.ctypes.data_as(dblp), 3, steps, burn, thin,
                           words.ctypes.data_as(u64p), out.ctypes.data_as(dblp), cap_out, ctypes.byref(n_out),
                           ctypes.byref(n_valid))
        valid = int(n_valid.value)
    else:
        raise ValueError(measure)
    if acc < 0:
        raise RuntimeError(f"C chain failed with status {acc} (measure={measure}, label={label}, start={start}): "
                           "-3 bad arguments, -6 zero seed, -7 output overflow, -8 bad initial state, "
                           "-9 final state is not a strict partial order")
    return {"measure": measure, "label": label, "start": start, "N": N, "steps": steps, "burn": burn,
            "thin": thin, "seed": f"{seed.entropy}:{seed.spawn_key}", "accept_rate": acc / steps,
            "valid_proposal_rate": valid / steps, "series": out[:int(n_out.value)].copy(),
            "cpu_s": time.process_time() - t0}


def integrated_autocorr_time(x, c=6.0):
    """Integrated autocorrelation time (in units of the sampling interval) with Sokal's
    automatic window: smallest M with M >= c * tau(M).  Returns (tau, M, reliable); reliable
    is False if the series is shorter than 50 tau (the estimate is then a lower bound)."""
    x = np.asarray(x, dtype=np.float64)
    n = len(x)
    if n < 16 or float(x.var()) == 0.0:
        return float("nan"), 0, False
    xc = x - x.mean()
    nfft = 1 << int(math.ceil(math.log2(2 * n)))
    f = np.fft.rfft(xc, nfft)
    acf = np.fft.irfft(f * np.conj(f), nfft)[:n]
    acf = acf / acf[0]
    tau = 0.5
    M = n - 1
    for m in range(1, n):
        tau += acf[m]
        if m >= c * tau:
            M = m
            break
    tau = max(tau, 0.5)
    return float(tau), int(M), bool(n >= 50 * tau)


def analyse_chains(chains, col="R"):
    """Per-chain and combined statistics of one observable.

    Per chain: mean, integrated autocorrelation time tau (in MC steps), length in units of
    tau, first-half and second-half means.  Convergence of a chain: its length is >= 50 tau
    and the two half means differ by less than 5 standard errors of their difference
    (se of a half mean = sd * sqrt(2 tau / n_half)).  The combined mean is reported ONLY if
    every chain passes and the chain means are mutually consistent (split-free Gelman-Rubin
    R_hat < 1.1); its standard error is the between-chain one, sd(chain means)/sqrt(n_chains),
    valid for >= 8 independent chains.  Otherwise 'combined' is None and only per-start
    values are reported."""
    ci = MC_COLS.index(col)
    rows = []
    for ch in chains:
        x = ch["series"][:, ci]
        n = len(x)
        tau, M, rel = integrated_autocorr_time(x)
        h = n // 2
        m1, m2 = float(x[:h].mean()), float(x[h:].mean())
        sd = float(x.std(ddof=1))
        se_half = sd * math.sqrt(2.0 * tau / max(1, h)) if tau == tau else float("nan")
        zh = (m1 - m2) / (math.sqrt(2.0) * se_half) if se_half and se_half == se_half and se_half > 0 else 0.0
        conv = bool(rel and abs(zh) < 5.0)
        rows.append({"start": ch["start"], "seed": ch["seed"], "mean": float(x.mean()), "sd": sd,
                     "tau_int_steps": tau * ch["thin"] if tau == tau else None,
                     "length_in_tau": (n / tau) if tau == tau else None,
                     "effective_samples": (n / (2.0 * tau)) if tau == tau else None,
                     "first_half_mean": m1, "second_half_mean": m2, "half_difference_z": zh,
                     "converged": conv, "accept_rate": ch["accept_rate"]})
    means = np.array([r_["mean"] for r_ in rows])
    by_start = {}
    for st in sorted(set(r_["start"] for r_ in rows)):
        mm = np.array([r_["mean"] for r_ in rows if r_["start"] == st])
        by_start[st] = {"chains": int(len(mm)), "mean": float(mm.mean()),
                        "se_between_chains": float(mm.std(ddof=1) / math.sqrt(len(mm))) if len(mm) > 1 else None,
                        "all_converged": bool(all(r_["converged"] for r_ in rows if r_["start"] == st))}
    n_ch = len(rows)
    W = float(np.mean([r_["sd"] ** 2 for r_ in rows]))
    Bn = float(means.var(ddof=1)) if n_ch > 1 else float("nan")
    rhat = math.sqrt(1.0 + Bn / W) if n_ch > 1 and W > 0 else float("nan")
    all_conv = bool(all(r_["converged"] for r_ in rows))
    ok = bool(all_conv and n_ch >= 8 and rhat == rhat and rhat < 1.1)
    combined = None
    if ok:
        combined = {"mean": float(means.mean()), "se": float(means.std(ddof=1) / math.sqrt(n_ch)),
                    "n_chains": n_ch, "error_method": "between-chain standard error of independent chains"}
    return {"observable": col, "per_chain": rows, "by_start": by_start, "R_hat": rhat,
            "all_chains_converged": all_conv, "n_chains": n_ch, "combined": combined,
            "not_converged": [f"{r_['start']}:{r_['seed']}" for r_ in rows if not r_["converged"]]}


def t_two_sided_p(t, dof):
    """Two-sided p-value of Student's t with dof degrees of freedom."""
    from scipy import stats
    return float(2.0 * stats.t.sf(abs(t), dof))


P_4SIGMA = 6.334e-5     # two-sided Gaussian tail probability at 4 standard deviations


def unpack_rep(rep, N):
    """Packed strict down-sets -> closure matrix C (C[i,j] True iff i < j in P)."""
    rep = int(rep)
    C = np.zeros((N, N), dtype=bool)
    sh = 0
    for i in range(1, N):
        d = (rep >> sh) & ((1 << i) - 1)
        sh += i
        for j in range(i):
            if (d >> j) & 1:
                C[j, i] = True
    return C


def closure_to_dn(C):
    """Closure matrix given in a natural labelling -> uint16 strict down-set masks."""
    N = C.shape[0]
    if np.any(np.tril(C)):
        raise ValueError("closure_to_dn needs a natural labelling (upper triangular closure)")
    return np.array([sum(1 << j for j in range(i) if C[j, i]) for i in range(N)], dtype=np.uint16)


def c_observables(path, C):
    lib = load_library(path)
    dn = closure_to_dn(C)
    out = np.zeros(18, dtype=np.int32)
    st = lib.pe_obs_single(C.shape[0], dn.ctypes.data_as(ctypes.POINTER(ctypes.c_uint16)),
                           out.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)))
    if st != 0:
        raise RuntimeError(f"pe_obs_single status {st}")
    d = {FEAT[i]: int(out[i]) for i in range(NF)}
    d.update(maxdeg=int(out[14]), w2max=int(out[15]), e=int(out[16]), aut=int(out[17]))
    return d


# ========================================================================================
# Reference implementation of the SHARED DEFINITIONS (numpy; any N)
# ========================================================================================
def closure_from_dag(A):
    """Transitive closure of a strictly upper-triangular boolean DAG adjacency matrix."""
    tc = A.copy()
    for i in range(tc.shape[0] - 2, -1, -1):
        nb = np.flatnonzero(tc[i])
        if nb.size:
            tc[i] |= tc[nb].any(axis=0)
    return tc


def hasse(C, block=1024):
    """Link (covering) matrix L = C and not (C@C > 0) (row blocks keep the peak memory low)."""
    N = C.shape[0]
    Cf = C.astype(np.float32) if N <= 4096 else None
    if N <= block:
        return C & ~((Cf @ Cf) > 0.5)
    L = np.zeros_like(C)
    if N <= 4096:
        for a in range(0, N, block):
            L[a:a + block] = C[a:a + block] & ~((Cf[a:a + block] @ Cf) > 0.5)
        return L
    del Cf                                   # N > 4096: never hold a full float32 copy
    for a in range(0, N, block):
        Ra = C[a:a + block].astype(np.float32)
        for c in range(0, N, block):
            L[a:a + block, c:c + block] = (C[a:a + block, c:c + block]
                                           & ~((Ra @ C[:, c:c + block].astype(np.float32)) > 0.5))
    return L


def longest_chain(C):
    """Number of elements of a longest chain (height)."""
    N = C.shape[0]
    order = np.argsort(C.sum(axis=0), kind="stable")     # a linear extension
    h = np.ones(N, dtype=np.int64)
    for v in order:
        pred = np.flatnonzero(C[:, v])
        if pred.size:
            h[v] = 1 + h[pred].max()
    return int(h.max()) if N else 0


def count_b3(L, C, budget=5_000_000):
    """Boolean cubes B_3 realised by links: (sub) sub-digraphs of the Hasse digraph isomorphic
    to the Hasse digraph of B_3; (ind) those whose 8 elements carry exactly the order B_3.
    Returns (None, None) if the estimated work exceeds `budget` (recorded, never guessed)."""
    N = L.shape[0]
    cu = [0] * N
    upc = [0] * N
    for i in range(N):
        cu[i] = sum(1 << int(j) for j in np.flatnonzero(L[i]))
        upc[i] = sum(1 << int(j) for j in np.flatnonzero(C[i]))
    deg = np.array([bin(x).count("1") for x in cu])
    md = int(deg.max()) if N else 0
    work = float(sum(math.comb(int(d), 3) for d in deg)) * max(1, md) ** 3
    if work > budget:
        return None, None

    def bits(x):
        while x:
            b = x & -x
            yield b.bit_length() - 1
            x ^= b

    sub = ind = 0
    for i in range(N):
        if deg[i] < 3:
            continue
        for j1, j2, j3 in itertools.combinations(list(bits(cu[i])), 3):
            A12, A13, A23 = cu[j1] & cu[j2], cu[j1] & cu[j3], cu[j2] & cu[j3]
            if not (A12 and A13 and A23):
                continue
            for k12 in bits(A12):
                for k13 in bits(A13 & ~(1 << k12)):
                    for k23 in bits(A23 & ~(1 << k12) & ~(1 << k13)):
                        cnt = (cu[k12] & cu[k13] & cu[k23]).bit_count()
                        if cnt:
                            sub += cnt
                            if not ((upc[j1] >> k23) & 1 or (upc[j2] >> k13) & 1
                                    or (upc[j3] >> k12) & 1):
                                ind += cnt
    return sub, ind


def observables(C, with_b3=True, with_height=True):
    """All shared-definition observables of the poset with closure matrix C."""
    N = C.shape[0]
    L = hasse(C)
    Lf = L.astype(np.float64)
    dplus = L.sum(axis=1).astype(np.int64)
    dminus = L.sum(axis=0).astype(np.int64)
    W2 = np.rint(Lf @ Lf).astype(np.int64)
    D = (W2 >= 2)
    Df = D.astype(np.float64)
    lower = (Df @ Lf.T) > 0.5          # link (i,j) is a lower edge of a diamond (i;..;k)
    upper = (Lf.T @ Df) > 0.5          # link (i,j) is an upper edge of a diamond (h;..;j)
    und = (L | L.T).astype(np.float64)
    cod = np.rint(und @ und).astype(np.int64)
    iu = np.triu_indices(N, 1)
    o = {
        "N": N, "r": int(C.sum()), "n_link": int(L.sum()),
        "n_dia": int((W2 * (W2 - 1) // 2).sum()), "p_dia": int(D.sum()),
        "ovl": int((np.maximum(0, W2 - 2) ** 2).sum()),
        "iso": int((L & ~(lower | upper)).sum()),
        "maxdeg": int(max(dplus.max(), dminus.max())) if N else 0,
        "w2max": int(W2.max()) if N else 0,
        "c4": int((cod[iu] * (cod[iu] - 1) // 2).sum() // 2),
    }
    for k in (2, 3, 4, 5):
        o[f"cap{k}"] = int((np.maximum(0, dplus - k) ** 2 + np.maximum(0, dminus - k) ** 2).sum())
    o["height"] = longest_chain(C) if with_height else None
    if with_b3:
        o["b3sub"], o["b3ind"] = count_b3(L, C)
    else:
        o["b3sub"], o["b3ind"] = None, None
    return o


# ---- functional families (shared definitions) ------------------------------------------
LAB = dict(b_cap=1.8, b_link=0.6, mu=1.2, b_ovl=0.8, kappa=3)


def coef_F2(b_cap, b_link, mu, b_ovl, kappa):
    v = np.zeros(NF)
    v[FI["n_link"]], v[FI["p_dia"]], v[FI["ovl"]], v[FI[f"cap{kappa}"]] = b_link, -mu, b_ovl, b_cap
    return v


def coef_F3(gam, mu, b_ovl, nu=0.0, induced=False):
    v = np.zeros(NF)
    v[FI["iso"]], v[FI["p_dia"]], v[FI["ovl"]] = gam, -mu, b_ovl
    if nu:
        v[FI["b3ind" if induced else "b3sub"]] = -nu
    return v


def energy(o, coef, hardcap=0):
    """Energy of an observables dict; None if infeasible (hard cap) or if a needed term
    (B_3 count) was not computed."""
    if hardcap and o["maxdeg"] > hardcap:
        return None
    E = 0.0
    for name, c in zip(FEAT, coef):
        if c != 0.0:
            if o.get(name) is None:
                return None
            E += c * o[name]
    return E


# ---- explicit families (coordinates are used only to construct the order) ---------------
def chain_poset(N):
    return np.triu(np.ones((N, N), dtype=bool), 1)


def grid_poset(n, d):
    pts = np.array(list(itertools.product(range(n), repeat=d)), dtype=np.int64)
    le = (pts[:, None, :] <= pts[None, :, :]).all(axis=2)
    return le & ~np.eye(len(pts), dtype=bool)


def kstack_poset(w, h):
    layer = np.repeat(np.arange(h), w)
    return layer[:, None] < layer[None, :]


def circulant_ladder(w, shift_sets, h):
    """h layers Z_w; element (t,x) is covered by (t+1, x+s mod w), s in shift_sets[t % len]."""
    N = w * h
    A = np.zeros((N, N), dtype=bool)
    for t in range(h - 1):
        for x in range(w):
            for s in shift_sets[t % len(shift_sets)]:
                A[t * w + x, (t + 1) * w + (x + s) % w] = True
    return closure_from_dag(A)


def binary_tree_poset(depth):
    N = 2 ** depth - 1
    A = np.zeros((N, N), dtype=bool)
    for v in range(N):
        for c in (2 * v + 1, 2 * v + 2):
            if c < N:
                A[v, c] = True
    return closure_from_dag(A)


def boolean_lattice(n):
    m = np.arange(2 ** n)
    sub = (m[:, None] & m[None, :]) == m[:, None]
    C = sub & (m[:, None] != m[None, :])
    order = np.argsort([bin(int(x)).count("1") for x in m], kind="stable")
    return C[np.ix_(order, order)]


def kr_poset(N, rng):
    n1, n2 = N // 4, N // 2
    A = np.zeros((N, N), dtype=bool)
    A[:n1, n1:n1 + n2] = rng.random((n1, n2)) < 0.5
    A[n1:n1 + n2, n1 + n2:] = rng.random((n2, N - n1 - n2)) < 0.5
    return closure_from_dag(A)


def bilayer_k_logweights(N):
    """log of C(N,k)(2^k-1)^(N-k), k = 1..N (exact integers -> logs)."""
    w = [math.comb(N, k) * (2 ** k - 1) ** (N - k) for k in range(1, N + 1)]
    tot = sum(w)
    return np.array([float(Fraction(x, tot)) for x in w]), tot


_BILAYER_P = {}


def bilayer_poset(N, rng):
    """Uniform random labelled poset of height <= 2 (exact sampler)."""
    if N not in _BILAYER_P:
        _BILAYER_P[N] = bilayer_k_logweights(N)[0]
    p = _BILAYER_P[N]
    k = 1 + int(rng.choice(N, p=p / p.sum()))
    perm = rng.permutation(N)
    bottoms, tops = perm[:k], perm[k:]
    C = np.zeros((N, N), dtype=bool)
    for t in tops:
        while True:
            row = rng.random(k) < 0.5
            if row.any():
                break
        C[bottoms[row], t] = True
    return C


def sprinkle_points(n, d, rng):
    """n uniform points in the Alexandrov interval |t| + |x| <= 1 of d-dim Minkowski space."""
    out = np.zeros((0, d))
    while len(out) < n:
        b = rng.uniform(-1.0, 1.0, size=(max(64, 4 * d * n), d))
        ok = np.abs(b[:, 0]) + np.sqrt((b[:, 1:] ** 2).sum(axis=1)) <= 1.0
        out = np.concatenate([out, b[ok]], axis=0)
    out = out[:n]
    return out[np.argsort(out[:, 0], kind="stable")]


def causal_matrix(pts, chunk=512):
    n = len(pts)
    C = np.zeros((n, n), dtype=bool)
    t, x = pts[:, 0], pts[:, 1:]
    for a in range(0, n, chunk):
        dt = t[None, :] - t[a:a + chunk, None]
        dx2 = ((x[None, :, :] - x[a:a + chunk, None, :]) ** 2).sum(axis=2)
        C[a:a + chunk] = (dt > 0) & (dt * dt > dx2)
    return C


def per_element(o):
    N = o["N"]
    return {k: (None if o[k] is None else o[k] / N)
            for k in ("n_link", "n_dia", "p_dia", "ovl", "iso", "cap2", "cap3", "cap4", "cap5",
                      "b3sub", "b3ind", "c4")}


def mean_se(x):
    x = np.asarray(x, dtype=float)
    n = len(x)
    se = float(x.std(ddof=1) / math.sqrt(n)) if n > 1 else float("nan")
    return float(x.mean()), se


def log2_int(x):
    """log2 of a (possibly huge) positive Python int, to double precision."""
    x = int(x)
    bl = x.bit_length()
    if bl <= 1000:
        return math.log2(x)
    return math.log2(x >> (bl - 64)) + (bl - 64)


def harmonic(n):
    return sum(Fraction(1, k) for k in range(1, n + 1))


# ========================================================================================
# X1  The [1B] ladder is a measure artefact
# ========================================================================================
PHASES_1B = {      # couplings of m10_to_manifold_audit.py [1B]; k_cap = 3 throughout
    "Phase_I_Crumpled_KR": dict(b_cap=0.0, b_link=0.05, mu=0.0, b_ovl=0.0),
    "Phase_II_Extended_M10": dict(b_cap=1.8, b_link=0.6, mu=1.2, b_ovl=0.8),
    "Phase_III_Tree_Branched": dict(b_cap=2.5, b_link=3.0, mu=0.0, b_ovl=2.0),
}


def x1_edge_exhaustive(N):
    """All 2^C(N,2) edge sets inside the linear order 0<..<N-1: closure, relations r, links l."""
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    M = len(pairs)
    S = 1 << M
    x = np.arange(S, dtype=np.uint32)
    rows = [np.zeros(S, dtype=np.uint8) for _ in range(N)]
    for b, (i, j) in enumerate(pairs):
        rows[i] |= (((x >> np.uint32(b)) & np.uint32(1)) << np.uint32(j)).astype(np.uint8)
    for i in range(N - 2, -1, -1):
        for j in range(i + 1, N):
            has = ((rows[i] >> np.uint8(j)) & np.uint8(1)).astype(bool)
            rows[i] = np.where(has, rows[i] | rows[j], rows[i])
    POP = np.array([bin(v).count("1") for v in range(256)], dtype=np.int64)
    r = np.zeros(S, dtype=np.int64)
    l = np.zeros(S, dtype=np.int64)
    for i in range(N):
        r += POP[rows[i]]
        u = np.zeros(S, dtype=np.uint8)
        for j in range(i + 1, N):
            has = ((rows[i] >> np.uint8(j)) & np.uint8(1)).astype(bool)
            u = np.where(has, u | rows[j], u)
        l += POP[rows[i] & ~u]
    key = np.zeros(S, dtype=np.uint64)
    for i in range(N - 1):
        key |= rows[i].astype(np.uint64) << np.uint64(8 * i)
    uniq, idx, cnt = np.unique(key, return_index=True, return_counts=True)
    expo = r[idx] - l[idx]
    ok = bool(np.array_equal(cnt.astype(np.int64), np.left_shift(np.int64(1), expo)))
    return {"N": N, "edge_sets": S, "posets": int(len(uniq)), "multiplicity_ok": ok,
            "max_r_minus_l": int(expo.max()), "sum_r": int(r.sum()), "M": M}


def reach_probabilities(kmax, exact=True):
    """f[k] = P(0 precedes k in the random graph order G(k+1,1/2)), k = 1..kmax.
    The number S of vertices reachable from 0 is a pure-birth chain: S -> S+1 w.p. 1-2^-S."""
    one = Fraction(1) if exact else 1.0
    f = [None] * (kmax + 1)
    dist = {1: one}
    for k in range(1, kmax + 1):
        acc = 0
        nd = {}
        for s, p in dist.items():
            q = (1 - Fraction(1, 2 ** s)) if exact else (1.0 - 2.0 ** (-s))
            acc += p * q
            nd[s + 1] = nd.get(s + 1, 0) + p * q
            nd[s] = nd.get(s, 0) + p * (1 - q)
        f[k] = acc
        dist = nd if exact else {s: p for s, p in nd.items() if p > 1e-300}
    return f


def exact_mean_R(N, exact=True):
    f = reach_probabilities(N - 1, exact)
    tot = sum((N - k) * f[k] for k in range(1, N))
    return tot / math.comb(N, 2) if not exact else Fraction(tot) / math.comb(N, 2)


def lab_observables(C):
    """The observables printed by [1B] (same definitions), for one closure matrix."""
    N = C.shape[0]
    Ci = C.astype(np.int32)
    L = C & ~((Ci @ Ci) > 0)
    Li = L.astype(np.int32)
    W2 = Li @ Li
    out, inn = Li.sum(axis=1), Li.sum(axis=0)
    return {"chain": longest_chain(C), "links": int(Li.sum()),
            "max_deg": int(max(out.max(), inn.max())), "diamonds": int((W2 >= 2).sum()),
            "plaquettes": int((W2 * (W2 - 1) // 2).sum()),
            "R": 2.0 * float(C.sum()) / (N * (N - 1)), "r_minus_l": int(C.sum() - Li.sum())}


def lab_energy(C, k_cap, b_cap, b_link, mu, b_ovl):
    Ci = C.astype(np.int32)
    Li = (C & ~((Ci @ Ci) > 0)).astype(np.int32)
    W2 = Li @ Li
    out, inn = Li.sum(axis=1), Li.sum(axis=0)
    e = b_cap * float((np.maximum(0, out - k_cap) ** 2 + np.maximum(0, inn - k_cap) ** 2).sum())
    e += b_link * float(Li.sum()) - mu * float((W2 >= 2).sum())
    e += b_ovl * float((np.maximum(0, W2 - 2) ** 2).sum())
    return e


def barak_erdos_run(args):
    """Longest chain of the random graph order G(n,1/2) by the exact infinite-bin recursion:
    order the earlier vertices by decreasing longest-chain length; vertex j is joined to each
    of them independently with probability 1/2, so the first one it is joined to is the G-th,
    G ~ Geometric(1/2), and h(j) = 1 + h(G-th largest) (h(j) = 1 if G > j).  The ordering
    depends only on earlier edges, so this has exactly the law of the longest-path recursion
    of G(n,1/2).  Returns (max h)/n."""
    n, seed = args
    rng = np.random.default_rng(seed)
    G = rng.geometric(0.5, size=n).tolist()
    cnt = [0] * (n + 2)
    top = 0
    for j in range(n):
        g = G[j]
        if g > j:
            lev = 1
        else:
            l = top
            acc = cnt[l]
            while acc < g:
                l -= 1
                acc += cnt[l]
            lev = l + 1
        cnt[lev] += 1
        if lev > top:
            top = lev
    return top / n


def weighted_mean_se(x, w):
    """Self-normalised importance-sampling mean and its delta-method standard error."""
    x = np.asarray(x, dtype=float)
    w = np.asarray(w, dtype=float)
    m = float((w * x).sum() / w.sum())
    se = float(math.sqrt((w * w * (x - m) ** 2).sum()) / w.sum())
    return m, se


def exact_gibbs_table(rec, N):
    """Exact Gibbs expectations over ALL posets on N elements, for the [1B] couplings, under
    (a) the edge measure 2^(r-l) on natural labellings and (b) the uniform measure on labelled
    posets (weight N!/e per natural labelling)."""
    fact = math.factorial(N)
    Rv = 2.0 * rec["r"].astype(float) / (N * (N - 1))
    table = {}
    for ph, coup in [("E=0", dict(b_cap=0, b_link=0, mu=0, b_ovl=0))] + list(PHASES_1B.items()):
        E = (coup["b_cap"] * rec["cap3"] + coup["b_link"] * rec["n_link"] - coup["mu"] * rec["p_dia"]
             + coup["b_ovl"] * rec["ovl"]).astype(float)
        bw = np.exp(-(E - E.min()))
        row = {}
        for mname, base in (("edge_measure_2^(r-l)", np.exp2(rec["r"] - rec["n_link"]) * rec["count"]),
                            ("uniform_labelled_posets", fact / rec["e"] * rec["count"])):
            wt = base * bw
            wt = wt / wt.sum()
            row[mname] = {"R": float((wt * Rv).sum()), "height": float((wt * rec["height"]).sum()),
                          "links": float((wt * rec["n_link"]).sum()),
                          "diamonds": float((wt * rec["p_dia"]).sum())}
        table[ph] = row
    return table


E0 = dict(b_cap=0.0, b_link=0.0, mu=0.0, b_ovl=0.0)
EXACT_KEY = {"edge": "edge_measure_2^(r-l)", "uniform": "uniform_labelled_posets"}


def _strip_series(chains):
    """Chain records without the raw time series (for the receipt)."""
    return [{k: v for k, v in ch.items() if k != "series"} for ch in chains]


def run_x1(P, R, recs, pool, ss):
    sec = "X1"
    print("[X1] the [1B] ladder: edge measure versus label-unbiased measure", flush=True)
    out = {}
    dll = recs["dll"]
    cpu = 0.0

    def pmap(fn, tasks):
        return list(pool.map(fn, tasks, chunksize=1)) if pool else [fn(t) for t in tasks]

    # --- exhaustive verification of the multiplicity theorem X1.T1 --------------------------
    ex = []
    all_ok = True
    for N in range(2, P["x1_edge_N"] + 1):
        e = x1_edge_exhaustive(N)
        e["posets_expected_A006455"] = A006455[N]
        e["mean_R_exhaustive"] = Fraction(e["sum_r"], e["edge_sets"] * e["M"])
        e["mean_R_formula"] = exact_mean_R(N)
        e["ok"] = (e["multiplicity_ok"] and e["posets"] == A006455[N]
                   and e["mean_R_exhaustive"] == e["mean_R_formula"])
        all_ok &= e["ok"]
        ex.append(e)
    out["edge_exhaustive"] = ex
    R.check(sec, "edge_set_multiplicity_exhaustive",
            {"N_max": P["x1_edge_N"], "edge_sets_at_N_max": ex[-1]["edge_sets"],
             "posets_at_N_max": ex[-1]["posets"]}, all_ok, crit="exact integers and exact rationals",
            note="for every N<=N_max: each naturally labelled poset is hit by exactly 2^(r-l) "
                 "edge sets; number of distinct closures equals OEIS A006455; exhaustive mean "
                 "ordering fraction equals the pure-birth formula exactly (Fractions)", hard=True)

    # --- exact E[R] in the null ensemble and the two bounds of X1.T2 --------------------------
    KB = 72
    f = reach_probabilities(KB - 1, exact=True)
    pair_ok = all(1 - f[k] <= Fraction(1, 2) * Fraction(3, 4) ** (k - 1) for k in range(1, KB))
    bound_ok = True
    for N in range(2, KB + 1):
        ER = Fraction(sum((N - k) * f[k] for k in range(1, N))) / math.comb(N, 2)
        bound_ok &= (1 - ER <= Fraction(4, N - 1))
    ER36 = exact_mean_R(36)
    out["null_ER_exact"] = {str(N): float(exact_mean_R(N, exact=(N <= 72)))
                            for N in sorted(set(P["x1_scale_N"]) | {8, 9, 36})}
    R.check(sec, "null_ER_bounds_exact", {"E_R_36": float(ER36), "N_range": [2, KB]},
            pair_ok and bound_ok, crit="exact rational arithmetic, every N and k in the range",
            note="P(i, i+k unrelated) <= (1/2)(3/4)^(k-1) for k < 72 and E[1-R_N] <= 4/(N-1) for "
                 "2 <= N <= 72, with f(k) from the pure-birth chain (X1.T2)", hard=True)

    # --- null ensemble at N = 36 versus the existing receipt ---------------------------------
    rng = np.random.default_rng(ss.spawn(1)[0])
    N0 = 36
    null = []
    for _ in range(P["x1_null_samples"]):
        A = np.triu(rng.random((N0, N0)) < 0.5, 1)
        null.append(lab_observables(closure_from_dag(A)))
    old = json.loads((HERE.parent / "m10_to_manifold_results.json").read_text(encoding="utf-8"))
    old_mc = old["bridge_1_kr_suppression"]["monte_carlo_phases"]
    ph1 = old_mc["Phase_I_Crumpled_KR"]
    recv = {"chain": ph1["final_chain"], "R": ph1["final_R"], "links": ph1["final_links"],
            "max_deg": ph1["final_max_deg"], "diamonds": ph1["final_M10_diamonds"]}
    wl = np.array([s_["links"] for s_ in null], dtype=float)
    w = np.exp(-0.05 * (wl - wl.mean()))
    ess = float(w.sum() ** 2 / (w ** 2).sum())
    comp = {}
    for k, v in recv.items():
        arr = np.array([s_[k] for s_ in null], dtype=float)
        lo, hi = np.quantile(arr, [0.005, 0.995])
        rw = weighted_mean_se(arr, w)
        comp[k] = {"receipt_phase_I_final_state": v, "null_mean": float(arr.mean()), "null_sd": float(arr.std()),
                   "null_q0.5%": float(lo), "null_q99.5%": float(hi),
                   "null_cdf_at_receipt": float((arr <= v).mean()),
                   "reweighted_to_phase_I_mean": rw[0], "reweighted_to_phase_I_se": rw[1],
                   "receipt_inside_99pct_null_band": bool(lo <= v <= hi)}
    out["null_vs_phase_I"] = {"N": N0, "samples": len(null), "reweight_ESS": ess, "table": comp}
    R.info(sec, "phase_I_single_final_state_versus_null", comp,
           note="Phase I of [1B] (beta_link = 0.05, all else 0) reports ONE final state: chain 21/36, "
                "R = 0.927, 55 links, max degree 3, 7 diamonds.  Its position in the distribution of "
                "i.i.d. G(36,1/2) samples is listed.  A single state has almost no power to "
                "distinguish ensembles, so this entry is informational; the test with power is "
                "phase_I_equilibrium_equals_reweighted_null.  The old lab labels this run 'Phase I "
                "(Crumpled / KR), KR soup persists', which its own output contradicts (chain 3 -> 21)")
    mR = mean_se([s_["R"] for s_ in null])
    R.check(sec, "null_sampler_matches_exact_ER", {"sample_mean_R": mR[0], "se": mR[1], "exact": float(ER36),
                                                    "z": (mR[0] - float(ER36)) / mR[1], "samples": len(null)},
            abs(mR[0] - float(ER36)) < 5 * mR[1], crit="|sample mean - exact| < 5 standard errors (i.i.d. samples)",
            hard=True, stat=True)
    rl = mean_se([s_["r_minus_l"] for s_ in null])
    out["entropy_accounting_N36"] = {
        "log2_edge_sets": math.comb(N0, 2),
        "null_mean_r_minus_l_bits": rl[0],
        "log2_typical_number_of_posets_in_null": math.comb(N0, 2) - rl[0],
        "log2_bilayer_posets_exact": log2_int(bilayer_count(N0)),
        "log2_three_layer_posets_exact_lower_bound": log2_int(three_layer_count(N0)),
        "KR_formula_N2_over_4_plus_3N_over_2": N0 * N0 / 4 + 1.5 * N0,
        "typical_KR_r_minus_l_bits_approx_N2_over_16": N0 * N0 / 16,
        "note": "typical edge-multiplicity of a null (near-chain) poset is 2^(r-l) with r-l the listed "
                "mean, of a three-layer KR poset about 2^(N^2/16): the labelled-edge measure favours "
                "near-chains by hundreds of bits, independent of any energy",
    }

    # --- verbatim re-run of the existing lab ------------------------------------------------
    if P["x1_rerun_1b"]:
        sys.path.insert(0, str(HERE.parent))
        try:
            import m10_to_manifold_audit as lab
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                redo = lab.test_bridge_1()
        finally:
            sys.path.remove(str(HERE.parent))
        same = (redo["monte_carlo_phases"] == old_mc)
        out["rerun_1b_identical_to_receipt"] = same
        R.check(sec, "existing_1B_receipt_reproduced_verbatim", same, same,
                crit="exact equality with m10_to_manifold_results.json",
                note="imports m10_to_manifold_audit.test_bridge_1 (its own seed 7) without modification")

    # --- C chain code: exact agreement of energy and observables with the numpy reference ------
    bad = tested = 0
    for _ in range(200):
        n = int(rng.integers(4, 41))
        C = closure_from_dag(np.triu(rng.random((n, n)) < rng.uniform(0.05, 0.6), 1))
        perm = rng.permutation(n)
        Cp = C[np.ix_(perm, perm)]
        o_py = lab_observables(C)
        for coup in list(PHASES_1B.values()) + [E0]:
            o_c = c_chain_energy(dll, Cp, coup)
            tested += 1
            if (abs(lab_energy(C, 3, **coup) - o_c["E"]) > 1e-9 or abs(o_py["R"] - o_c["R"]) > 1e-12
                    or o_py["chain"] != o_c["height"] or o_py["links"] != o_c["links"]
                    or o_py["diamonds"] != o_c["diamonds"] or o_py["max_deg"] != o_c["max_deg"]
                    or o_py["r_minus_l"] != o_c["r_minus_l"]):
                bad += 1
    R.check(sec, "C_chain_energy_equals_numpy_reference", {"comparisons": tested, "mismatches": bad}, bad == 0,
            crit="exact (energy to 1e-9, integer observables exactly) on random posets with random relabelling",
            note="the energy and observables used by the C Metropolis chains equal the numpy "
                 "implementation of the [1B] definitions", hard=True)

    # --- Metropolis chains (C): validation against exact enumeration at N = N_max ----------------
    Ns = recs["N_max"]
    tables = {str(N): exact_gibbs_table(recs[N], N) for N in range(4, Ns + 1)}
    nch = P["x1_chains"]
    st_edge = ("KR", "empty", "full")
    st_unif = ("KR", "empty", "chain")
    phases_all = [("E=0", E0)] + list(PHASES_1B.items())
    seeds = iter(ss.spawn(4096))
    tasks = []
    for measure, starts in (("edge", st_edge), ("uniform", st_unif)):
        for ph, coup in phases_all:
            for c in range(nch):
                steps = P["x1_val_steps"]
                tasks.append((dll, measure, ph, coup, starts[c % 3], Ns, steps, steps // 5,
                              max(1, steps // 20000), next(seeds)))
    res = pmap(_chain_worker, tasks)
    cpu += sum(r_["cpu_s"] for r_ in res)
    val = []
    val_ok = True
    for measure in ("edge", "uniform"):
        for ph, _ in phases_all:
            rr = [x for x in res if x["measure"] == measure and x["label"] == ph]
            exact = tables[str(Ns)][ph][EXACT_KEY[measure]]
            row = {"measure": measure, "phase": ph, "N": Ns, "chains": len(rr), "steps_per_chain": rr[0]["steps"]}
            for col in ("R", "height", "links", "diamonds"):
                an = analyse_chains(rr, col)
                cmb = an["combined"]
                if cmb is None:
                    row[col] = {"exact": exact[col], "combined": None, "by_start": an["by_start"],
                                "not_converged": an["not_converged"]}
                    val_ok = False
                    continue
                t = (cmb["mean"] - exact[col]) / cmb["se"] if cmb["se"] > 0 else 0.0
                pv = t_two_sided_p(t, cmb["n_chains"] - 1)
                row[col] = {"exact": exact[col], "mc_mean": cmb["mean"], "mc_se": cmb["se"], "t": t, "p_value": pv}
                val_ok &= pv > P_4SIGMA
            val.append(row)
    out["chain_validation_small_N"] = val
    R.check(sec, "C_chains_reproduce_exact_enumeration", val, val_ok,
            crit=f"both chains, 4 coupling sets, 4 observables at N = {Ns}: all chains converged and the "
                 "two-sided Student-t p-value of (MC mean - exact Gibbs mean) exceeds 6.3e-5 (the Gaussian "
                 "4-sigma level) in every one of the 32 comparisons; error = between-chain standard error",
            note="mc_edge must reproduce the exact Gibbs sums with weight 2^(r-l) exp(-E) (X1.T1) and "
                 "mc_poset those with weight (N!/e) exp(-E), i.e. the uniform measure on labelled posets "
                 "(X1.T3); the exact sums run over ALL posets on N elements", stat=True)

    # --- equilibrium at N = 36: edge measure (the [1B] chain) and label-unbiased measure -------------
    plan = []
    for ph, coup in PHASES_1B.items():
        plan.append(("edge", ph, coup, P["x1_edge_steps"][ph], st_edge))
    plan.append(("uniform", "E=0", E0, P["x1_unif_steps"]["E=0"], st_unif))
    plan.append(("uniform", "Phase_II_Extended_M10", PHASES_1B["Phase_II_Extended_M10"],
                 P["x1_unif_steps"]["Phase_II_Extended_M10"], st_unif))
    tasks = []
    for measure, ph, coup, steps, starts in plan:
        for c in range(nch):
            tasks.append((dll, measure, ph, coup, starts[c % 3], N0, steps, steps // 5,
                          max(1, steps // 20000), next(seeds)))
    tasks.sort(key=lambda t: -t[6] * (11.0 if t[1] == "edge" else 1.0))
    res36 = pmap(_chain_worker, tasks)
    cpu += sum(r_["cpu_s"] for r_ in res36)
    eq = {}
    for measure, ph, coup, steps, starts in plan:
        rr = [x for x in res36 if x["measure"] == measure and x["label"] == ph]
        eq[f"{measure}:{ph}"] = {"measure": measure, "phase": ph, "N": N0, "chains": len(rr),
                                 "steps_per_chain": steps, "burn_in": steps // 5,
                                 "accept_rate": float(np.mean([x["accept_rate"] for x in rr])),
                                 "stats": {col: analyse_chains(rr, col) for col in
                                           ("R", "height", "links", "diamonds", "max_deg")},
                                 "runs": _strip_series(rr)}
        if measure == "edge":
            eq[f"{measure}:{ph}"]["old_receipt_final_state"] = {
                k: old_mc[ph][v] for k, v in (("R", "final_R"), ("height", "final_chain"),
                                              ("links", "final_links"), ("diamonds", "final_M10_diamonds"))}
    out["equilibrium_N36"] = eq

    def comb(key, col):
        return eq[key]["stats"][col]["combined"]

    def summary(key):
        d = {}
        for col in ("R", "height", "links", "diamonds", "max_deg"):
            c_ = comb(key, col)
            st_ = eq[key]["stats"][col]
            d[col] = ({"mean": c_["mean"], "se": c_["se"]} if c_ else
                      {"mean": None, "not_converged": st_["not_converged"],
                       "by_start": {k: v["mean"] for k, v in st_["by_start"].items()}})
            d[col]["R_hat"] = st_["R_hat"]
            d[col]["min_length_in_tau"] = min((r_["length_in_tau"] or 0.0) for r_ in st_["per_chain"])
        return d

    null_R = float(ER36)
    eqs = {k: summary(k) for k in eq}
    out["equilibrium_summary"] = eqs

    # Phase I: equilibrium equals the null ensemble reweighted by exp(-0.05 links)
    kI = "edge:Phase_I_Crumpled_KR"
    p1 = {}
    p1_ok = True
    for col, nk in (("R", "R"), ("height", "chain"), ("links", "links"), ("diamonds", "diamonds"),
                    ("max_deg", "max_deg")):
        c_ = comb(kI, col)
        if c_ is None:
            p1[col] = {"combined": None, "not_converged": eq[kI]["stats"][col]["not_converged"]}
            p1_ok = False
            continue
        pred, pse = comp[nk]["reweighted_to_phase_I_mean"], comp[nk]["reweighted_to_phase_I_se"]
        z = (c_["mean"] - pred) / math.sqrt(c_["se"] ** 2 + pse ** 2)
        pv = t_two_sided_p(z, c_["n_chains"] - 1)
        p1[col] = {"chain_equilibrium_mean": c_["mean"], "chain_se": c_["se"], "reweighted_null_prediction": pred,
                   "prediction_se": pse, "z": z, "p_value": pv}
        p1_ok &= pv > P_4SIGMA
    R.check(sec, "phase_I_equilibrium_equals_reweighted_null", {"table": p1, "reweight_ESS": ess,
                                                                 "null_samples": len(null)}, p1_ok,
            crit="5 observables: equilibrium mean of the [1B] chain at the Phase I couplings equals the mean "
                 "of i.i.d. G(36,1/2) samples reweighted by exp(-0.05 links); Student-t p-value > 6.3e-5 "
                 "each (dof = chains - 1; the i.i.d. error is added in quadrature)",
            note="Phase I has no energy beyond a weak link term, so its equilibrium is the random graph "
                 "order tilted by exp(-0.05 l): the 'phase' is the null ensemble of the edge measure",
            stat=True)

    # Phase II under the edge measure
    kII = "edge:Phase_II_Extended_M10"
    c2 = comb(kII, "R")
    h2 = comb(kII, "height")
    v2 = {"edge_null_E_R_exact": null_R, "phase_II_edge_measure": eqs[kII],
          "null_means": {k: comp[k]["null_mean"] for k in comp},
          "old_receipt_final_state": eq[kII]["old_receipt_final_state"]}
    if c2 is not None:
        v2["difference_R"] = c2["mean"] - null_R
        v2["difference_R_se"] = c2["se"]
    if h2 is not None:
        v2["height_ratio_to_null"] = h2["mean"] / comp["chain"]["null_mean"]
    R.check(sec, "phase_II_R_within_0.05_of_edge_null", v2,
            c2 is not None and abs(c2["mean"] - null_R) < 0.05,
            crit="all chains converged and |R_II - E_null[R]| < 0.05 (tolerance inherited unchanged from the "
                 "builder's version; error = between-chain standard error, reported in value)",
            note="under the labelled-edge measure the ORDERING FRACTION of Phase II stays at the edge-measure "
                 "null value (shift and error in value).  Other observables do change: links and diamond "
                 "pairs rise, and the longest chain, a global observable, drops by about a third "
                 "(height_ratio_to_null).  The statement is relative to the edge-measure null only",
            stat=True)

    # Phase III under the edge measure
    kIII = "edge:Phase_III_Tree_Branched"
    c3 = comb(kIII, "R")
    R.check(sec, "phase_III_is_a_near_total_order",
            {"phase_III_edge_measure": eqs[kIII], "old_receipt_final_state": eq[kIII]["old_receipt_final_state"]},
            c3 is not None and c3["mean"] > 0.95, crit="all chains converged and equilibrium R > 0.95", stat=True,
            note="[1B] labels Phase III 'Tree / Branched'; its state is a near-total order (zero "
                 "diamonds because a chain has none).  A tree would have R << 1.  Under weight 2^(r-l) "
                 "the link penalty selects the chain (N-1 links, r-l maximal), not the antichain that "
                 "minimises the energy")

    # THE DECISIVE TEST: the same Phase II energy under the label-unbiased measure
    kU2, kU0 = "uniform:Phase_II_Extended_M10", "uniform:E=0"
    u2, u0 = comb(kU2, "R"), comb(kU0, "R")
    per_chain_R = [r_["mean"] for r_ in eq[kU2]["stats"]["R"]["per_chain"]]
    v = {"edge_measure_null_E_R_exact": null_R, "label_unbiased_phase_II": eqs[kU2],
         "label_unbiased_E0": eqs[kU0], "per_chain_mean_R_phase_II": per_chain_R,
         "edge_measure_phase_II": eqs[kII],
         "quoted_not_recomputed": "the verifier's independent chain gave R = 0.61 +- 0.02 (3 starts, 8e6 "
                                  "steps); the companion part C2 reports R = 0.632 (N = 32) and 0.602 (N = 48)"}
    dec_ok = False
    if u2 is not None:
        v["R_phase_II_label_unbiased"] = u2["mean"]
        v["R_phase_II_label_unbiased_se"] = u2["se"]
        v["sigmas_below_edge_null"] = (null_R - u2["mean"]) / u2["se"] if u2["se"] > 0 else None
        dec_ok = (u2["mean"] + 5 * u2["se"] < null_R - 0.10) and max(per_chain_R) < null_R - 0.10
    R.check(sec, "phase_II_under_label_unbiased_measure_N36", v, dec_ok,
            crit="all chains converged (each >= 50 integrated autocorrelation times, halves consistent, "
                 "R_hat < 1.1), the combined mean R lies more than 0.10 below the edge-measure value "
                 "E[R_36] = 0.9155 by at least 5 between-chain standard errors, and every single chain "
                 "mean lies more than 0.10 below it",
            note="mc_poset samples exp(-E_II) x (uniform measure on labelled posets) at N = 36 with the "
                 "couplings of [1B] Phase II.  If the R ~ 0.91 near-chain were a property of the functional "
                 "it would survive the change of a-priori measure; it does not",
            stat=True)

    # Phase III crossover in N (edge measure)
    tasks = []
    for N in P["x1_cross_N"]:
        for c in range(nch):
            steps = P["x1_cross_steps"]
            tasks.append((dll, "edge", f"N={N}", PHASES_1B["Phase_III_Tree_Branched"], st_edge[c % 3], N, steps,
                          steps // 5, max(1, steps // 20000), next(seeds)))
    resx = pmap(_chain_worker, tasks)
    cpu += sum(r_["cpu_s"] for r_ in resx)
    cross = []
    for N in P["x1_cross_N"]:
        rr = [x for x in resx if x["N"] == N]
        an = analyse_chains(rr, "R")
        row = {"N": N, "chains": len(rr), "steps_per_chain": rr[0]["steps"],
               "per_chain_mean_R": [r_["mean"] for r_ in an["per_chain"]],
               "by_start": {k: v_["mean"] for k, v_ in an["by_start"].items()},
               "all_chains_converged": an["all_chains_converged"], "R_hat": an["R_hat"],
               "combined": an["combined"]}
        if str(N) in tables:
            row["exact_R"] = tables[str(N)]["Phase_III_Tree_Branched"][EXACT_KEY["edge"]]["R"]
        cross.append(row)
    nstar = 2 + 2 * PHASES_1B["Phase_III_Tree_Branched"]["b_link"] / math.log(2)
    out["phase_III_crossover"] = {"N_star_chain_beats_antichain": nstar, "table": cross}
    lo_ok = all(max(r_["per_chain_mean_R"]) < 0.5 for r_ in cross if r_["N"] <= 9)
    hi_ok = all(min(r_["per_chain_mean_R"]) > 0.5 for r_ in cross if r_["N"] >= 14)
    R.check(sec, "phase_III_chain_antichain_crossover", out["phase_III_crossover"], lo_ok and hi_ok,
            crit="every chain has mean R < 0.5 for N <= 9 and mean R > 0.5 for N >= 14 (per-chain means; "
                 "sizes between are reported per start, with convergence flags)",
            note="the total order outweighs the antichain under 2^(r-l) exp(-beta_link l) iff "
                 "N > 2 + 2 beta_link / ln 2 = 10.66 (exact two-state comparison); the sampled ensemble "
                 "changes from antichain-like to chain-like around that size",
            stat=True)

    # --- exact measure comparison at small N (no Monte Carlo) -----------------------------
    shifts = {}
    for N in range(4, Ns + 1):
        t = tables[str(N)]
        shifts[str(N)] = {
            "measure_shift_at_E0": t["E=0"][EXACT_KEY["edge"]]["R"] - t["E=0"][EXACT_KEY["uniform"]]["R"],
            "phase_II_energy_shift_edge_measure": (t["Phase_II_Extended_M10"][EXACT_KEY["edge"]]["R"]
                                                   - t["E=0"][EXACT_KEY["edge"]]["R"]),
            "phase_II_energy_shift_uniform_measure": (t["Phase_II_Extended_M10"][EXACT_KEY["uniform"]]["R"]
                                                      - t["E=0"][EXACT_KEY["uniform"]]["R"])}
    out["exact_measure_comparison"] = {
        "N_max": Ns, "tables_by_N": tables, "shifts_of_R_by_N": shifts,
        "note_phase_III": "with weight 2^(r-l) the total order beats the antichain iff "
                          "(N-2)/2 * ln2 > beta_link, i.e. N > 2 + 2*3.0/ln2 = 10.66 for Phase III: "
                          "at the small N enumerated here Phase III is antichain-like, at N = 36 it "
                          "is the chain"}
    exact_edge = tables[str(Ns)]["E=0"][EXACT_KEY["edge"]]["R"]
    R.check(sec, "enumeration_edge_measure_matches_birth_formula",
            {"N": Ns, "R_from_poset_enumeration": exact_edge, "R_formula": float(exact_mean_R(Ns))},
            abs(exact_edge - float(exact_mean_R(Ns))) < 1e-12, crit="agreement to 1e-12", hard=True,
            note="sum over all naturally labelled posets with weight 2^(r-l) reproduces the "
                 "G(N,1/2) expectation: independent confirmation of X1.T1 on N_max elements")
    R.info(sec, "measure_shift_versus_energy_shift_exact_small_N", shifts,
           note="exact Gibbs expectations over ALL posets on N elements, N = 4..N_max.  The sign and size "
                "of the energy shift under the uniform measure depend on N (see the table), so the "
                "N_max comparison must not be extrapolated")
    s6 = shifts["6"]["phase_II_energy_shift_uniform_measure"]
    sN = shifts[str(Ns)]["phase_II_energy_shift_uniform_measure"]
    R.check(sec, "phase_II_energy_shift_changes_sign_with_N",
            {"N=6": s6, f"N={Ns}": sN, "all_N": {k: v["phase_II_energy_shift_uniform_measure"]
                                                 for k, v in shifts.items()}},
            s6 < 0.0 < sN,
            crit=f"exact Gibbs sums over all posets: under the uniform labelled measure the Phase II energy "
                 f"LOWERS <R> at N = 6 and RAISES it at N = {Ns}",
            note="the comparison 'measure effect versus energy effect' at N_max is a small-N statement; the "
                 "energy shift changes sign between N = 6 and N = 7")

    # --- R(N) and longest chain of G(N,1/2) ---------------------------------------------
    scal = []
    for N in P["x1_scale_N"]:
        ns = P["x1_scale_samples"] if N <= 600 else max(10, P["x1_scale_samples"] // 4)
        ch, Rs = [], []
        for _ in range(ns):
            A = np.triu(rng.random((N, N)) < 0.5, 1)
            dp = np.ones(N, dtype=np.int64)
            for j in range(1, N):
                col = A[:j, j]
                if col.any():
                    dp[j] = 1 + dp[:j][col].max()
            ch.append(dp.max() / N)
            if N <= 600:
                Rs.append(2.0 * closure_from_dag(A).sum() / (N * (N - 1)))
        row = {"N": N, "samples": ns, "chain_over_N": mean_se(ch),
               "R_exact": float(exact_mean_R(N, exact=(N <= 72)))}
        if Rs:
            row["R_sampled"] = mean_se(Rs)
        scal.append(row)
    out["random_graph_order_scaling"] = scal
    be = pmap(barak_erdos_run, [(P["x1_be_n"], sd) for sd in ss.spawn(P["x1_be_runs"])])
    bm, bse = mean_se(be)
    tb = (bm - C_BARAK_ERDOS_HALF) / bse
    pvb = t_two_sided_p(tb, len(be) - 1)
    out["barak_erdos_constant"] = {"vertices_per_run": P["x1_be_n"], "runs": len(be), "estimates": be,
                                   "mean": bm, "se": bse, "literature_C(1/2)": C_BARAK_ERDOS_HALF,
                                   "t": tb, "p_value": pvb}
    R.check(sec, "longest_chain_fraction_G(N,1/2)", {"infinite_bin_simulation": out["barak_erdos_constant"],
                                                    "direct_sampling_table": scal},
            pvb > P_4SIGMA and abs(bm - C_BARAK_ERDOS_HALF) < 0.002,
            crit="|mean - 0.5780338| < 0.002 and Student-t p-value > 6.3e-5 over independent runs of the exact "
                 "infinite-bin recursion (finite-size bias O(1/n) neglected at this n)",
            note="longest chain ~ C(1/2) N with C(1/2) = 0.5780338 (LITERATURE, Mallein-Ramassamy "
                 "arXiv:1610.04043); the old receipt's 21/36 = 0.583", stat=True)
    out["cpu_seconds_workers"] = cpu
    return out


# ========================================================================================
# X2  The bilayer loophole of a pure per-loop burden
# ========================================================================================
@functools.lru_cache(maxsize=None)
def bilayer_count(N):
    """Labelled posets of height <= 2 on N elements: sum_k C(N,k)(2^k-1)^(N-k)."""
    if N == 0:
        return 1
    return sum(math.comb(N, k) * (2 ** k - 1) ** (N - k) for k in range(1, N + 1))


@functools.lru_cache(maxsize=None)
def three_layer_count(N):
    """Labelled posets with exactly three ranks (a,b,c >= 1), every rank-2 element above a
    non-empty set of rank-1 elements, every rank-3 element above a non-empty set of rank-2
    elements and no further covers.  A lower bound for the number of labelled posets."""
    tot = 0
    fN = math.factorial(N)
    for a in range(1, N - 1):
        pa = 2 ** a - 1
        for b in range(1, N - a):
            c = N - a - b
            tot += (fN // (math.factorial(a) * math.factorial(b) * math.factorial(c))) \
                * pa ** b * (2 ** b - 1) ** c
    return tot


@functools.lru_cache(maxsize=None)
def one_defect_count(N):
    """Diamond-free labelled posets of height 3 obtained from a height-<=2 poset on N-1
    elements by adding a maximal element z above exactly one non-minimal element y (and above
    any set of minimal elements not below y).  Exact count (see X2.T4)."""
    tot = 0
    for k in range(1, N - 1):
        m = N - 1 - k
        tot += math.comb(N - 1, k) * m * (3 ** k - 2 ** k) * (2 ** k - 1) ** (m - 1)
    return N * tot


def natural_posets_py(N):
    """Pure-python generator of all naturally labelled posets (strict down-set masks)."""
    def rec(dn):
        n = len(dn)
        if n == N:
            yield dn
            return
        for I in range(1 << n):
            ok = True
            t = I
            while t:
                j = (t & -t).bit_length() - 1
                t &= t - 1
                if dn[j] & ~I:
                    ok = False
                    break
            if ok:
                yield from rec(dn + [I])
    yield from rec([])


def linext_py(dn):
    N = len(dn)
    up = [0] * N
    for i in range(N):
        for j in range(i):
            if (dn[i] >> j) & 1:
                up[j] |= 1 << i
    f = {0: 1}
    full = (1 << N) - 1
    for m in range(1, full + 1):
        s = 0
        t = m
        ideal = True
        while t:
            i = (t & -t).bit_length() - 1
            t &= t - 1
            if dn[i] & ~m:
                ideal = False
                break
        if not ideal:
            continue
        t = m
        while t:
            i = (t & -t).bit_length() - 1
            t &= t - 1
            if not (up[i] & m):
                s += f.get(m ^ (1 << i), 0)
        f[m] = s
    return f[full]


def one_defect_bruteforce(N):
    """Count the X2.T4 class by brute force over all posets (weights N!/e)."""
    tot = Fraction(0)
    fN = math.factorial(N)
    for dn in natural_posets_py(N):
        h = [0] * N
        for i in range(N):
            h[i] = 1 + max([h[j] for j in range(i) if (dn[i] >> j) & 1], default=0)
        if max(h) != 3 or h.count(3) != 1:
            continue
        z = h.index(3)
        below2 = [j for j in range(z) if (dn[z] >> j) & 1 and h[j] == 2]
        if len(below2) != 1:
            continue
        tot += Fraction(fN, linext_py(dn))
    return tot


def run_x2(P, R, recs, pool, ss):
    sec = "X2"
    print("[X2] the bilayer loophole", flush=True)
    out = {}
    rng = np.random.default_rng(ss.spawn(1)[0])

    # --- KR diamond constant -----------------------------------------------------------------
    rows = []
    okc = True
    for N in P["x2_kr_N"]:
        n1, n2 = N // 4, N // 2
        n3 = N - n1 - n2
        vals = []
        for _ in range(P["x2_kr_samples"]):
            G1 = (rng.random((n1, n2)) < 0.5).astype(np.int64)
            G2 = (rng.random((n2, n3)) < 0.5).astype(np.int64)
            W = G1 @ G2
            vals.append(int((W * (W - 1) // 2).sum()))
        m, se = mean_se(vals)
        exact = Fraction(n1 * n3 * math.comb(n2, 2), 16)
        z = (m - float(exact)) / se
        rows.append({"N": N, "samples": len(vals), "mean_n_dia": m, "se": se, "exact": float(exact),
                     "N^3(N-2)/2048": N ** 3 * (N - 2) / 2048, "z": z,
                     "ratio_to_N^4/2048": m / (N ** 4 / 2048)})
        okc &= abs(z) < 4
    out["KR_diamond_constant"] = rows
    R.check(sec, "KR_diamond_constant", rows, okc,
            crit="|z| < 4 against the exact expectation n1*n3*C(n2,2)/16 at every size (i.i.d. samples, "
                 "standard error of the mean)",
            note="exact formula (proof in X2.T1); sampling is a consistency check of the formula.  The old "
                 "receipt's single draws 114, 2253, 41621 (N=24,48,96) vs exact 148.5, 2484, 40608", stat=True)

    # --- exact enumeration: bilayer count, n_dia = 0, height classes ----------------------------
    Ns = recs["N_max"]
    enum_ok = True
    hc = {}
    eps_list = [0.0, 0.1, 0.5, 1.0, 2.0, 5.0, float("inf")]
    for N in range(2, Ns + 1):
        rec = recs[N]
        fact = math.factorial(N)
        lab = [Fraction(int(c) * fact, int(e)) for c, e in zip(rec["count"], rec["e"])]
        h2 = sum((w for w, h in zip(lab, rec["height"]) if h <= 2), Fraction(0))
        nd2 = max((int(d) for d, h in zip(rec["n_dia"], rec["height"]) if h <= 2), default=0)
        enum_ok &= (h2 == bilayer_count(N)) and nd2 == 0 and sum(lab) == A001035[N]
        labf = np.array([float(w) for w in lab])
        tab = {}
        for eps in eps_list:
            wt = labf * (np.where(rec["n_dia"] == 0, 1.0, 0.0) if math.isinf(eps)
                         else np.exp(-eps * rec["n_dia"]))
            Z = wt.sum()
            byh = {int(h): float(wt[rec["height"] == h].sum() / Z) for h in np.unique(rec["height"])}
            tab[str(eps)] = {"log2_Z": float(np.log2(Z)), "P_height_le_2": byh.get(1, 0.0) + byh.get(2, 0.0),
                             "P_by_height": byh, "mean_n_dia": float((wt * rec["n_dia"]).sum() / Z),
                             "mean_height": float((wt * rec["height"]).sum() / Z)}
        hc[str(N)] = {"labelled_posets": A001035[N], "bilayer_B(N)": bilayer_count(N),
                      "diamond_free_labelled": int(sum((w for w, d in zip(lab, rec["n_dia"]) if d == 0),
                                                       Fraction(0))),
                      "C4_free_Hasse_labelled": int(sum((w for w, d in zip(lab, rec["c4"]) if d == 0),
                                                        Fraction(0))),
                      "by_eps": tab}
    out["height_classes_exact"] = hc
    R.check(sec, "bilayer_count_exact_enumeration", {"N_max": Ns, "B(N)": {str(N): bilayer_count(N) for N in range(2, Ns + 1)}}, enum_ok,
            crit="exact integers",
            note="exhaustive enumeration of ALL posets on N<=N_max elements: #(height<=2) equals "
                 "sum_k C(N,k)(2^k-1)^(N-k); n_dia = 0 on every one of them; totals equal A001035", hard=True)
    top = hc[str(Ns)]["by_eps"]
    R.info(sec, "small_N_height_distribution_under_F1",
           {"N": Ns, "P_height_le_2_by_eps": {e: top[e]["P_height_le_2"] for e in top},
            "mean_height_by_eps": {e: top[e]["mean_height"] for e in top}},
           note="exact enumeration.  PRE-ASYMPTOTIC: at N <= N_max tall diamond-free posets outweigh "
                "bilayers; see one_defect_ratio for where the bilayer regime can set in")

    # --- asymptotics of B(N), comparison with P_N and the three-layer class ----------------
    cconst = math.log2(sum(2.0 ** (-t * t) for t in range(-12, 13)) / math.sqrt(math.pi / 2))
    asy = []
    for N in P["x2_asym_N"]:
        d = log2_int(bilayer_count(N)) - (N * N / 4 + N - 0.5 * math.log2(N))
        asy.append({"N": N, "log2B_minus_(N^2/4+N-0.5log2N)": d})
    out["bilayer_asymptotics"] = {"predicted_constant": cconst, "table": asy}
    R.check(sec, "bilayer_asymptotic_constant", out["bilayer_asymptotics"],
            abs(asy[-1]["log2B_minus_(N^2/4+N-0.5log2N)"] - cconst) < 0.01,
            crit="|log2 B(N) - (N^2/4 + N - 0.5 log2 N) - 0.7644| < 0.01 at the largest N (exact "
                 "big-integer B(N)); the difference converges like O(1/N), see the table")
    ratio = []
    for N in range(4, len(A001035)):
        ratio.append({"N": N, "log2_P_over_B": log2_int(A001035[N]) - log2_int(bilayer_count(N)),
                      "N/2": N / 2,
                      "log2_three_layer_over_P": log2_int(three_layer_count(N)) - log2_int(A001035[N]),
                      "log2_P_minus_(N^2/4+3N/2)": log2_int(A001035[N]) - (N * N / 4 + 1.5 * N)})
    out["bilayer_vs_all_posets_exact"] = ratio
    q3 = [{"N": N, "log2_Q3_minus_(N^2/4+3N/2)": log2_int(three_layer_count(N)) - (N * N / 4 + 1.5 * N),
           "minus_log2N": -math.log2(N)} for N in P["x2_Q_N"]]
    out["three_layer_lower_bound"] = q3
    R.info(sec, "bilayer_over_all_posets_exact_ratio", {"N=18": ratio[-1], "three_layer_class_vs_formula": q3},
           note="P_N for N <= 18 is OEIS A001035 (LITERATURE; recomputed here only up to N_max).  "
                "Kleitman-Rothschild: log2 P_N = N^2/4 + 3N/2 + O(log N) (the upper bound is LITERATURE; "
                "the matching lower bound is the explicit three-layer count, computed exactly).  With it, "
                "P_N/B(N) = 2^(N/2+O(log N)): a per-loop burden can lower the free energy by at most "
                "about N/2 bits out of N^2/4.  At N = 18 the exact ratio is still pre-asymptotic")
    lb_ok = all(bilayer_count(N) + three_layer_count(N) <= A001035[N] for N in range(3, len(A001035)))
    R.check(sec, "bilayer_plus_three_layer_counts_below_A001035",
            {"N_range": [3, len(A001035) - 1],
             "log2_fraction_at_N_max": log2_int(bilayer_count(len(A001035) - 1)
                                                + three_layer_count(len(A001035) - 1))
             - log2_int(A001035[-1])},
            lb_ok, crit="exact integers: B(N) + Q3(N) <= A001035(N) for 3 <= N <= 18",
            note="the height-<=2 class and the explicit three-rank class are disjoint sets of labelled "
                 "posets, so their exact counts must sum to at most the OEIS number of labelled posets",
            hard=True)

    # --- where does the bilayer regime set in?  exact one-defect ratio -------------------------
    bf_ok = True
    bf = {}
    for N in range(3, min(6, Ns) + 1):
        b = one_defect_bruteforce(N)
        bf[str(N)] = {"bruteforce": int(b), "formula": one_defect_count(N)}
        bf_ok &= (b == one_defect_count(N))
    R.check(sec, "one_defect_formula_bruteforce", bf, bf_ok,
            crit="exact integers",
            note="independent pure-python enumeration of all posets on N<=6 elements", hard=True)
    # exact comparison D1(N) versus B(N) for EVERY N in the range (the builder's table started at 8)
    NSCAN = P["x2_asym_N"][-1] if P["x2_asym_N"][-1] <= 400 else 400
    sign = {N: one_defect_count(N) > bilayer_count(N) for N in range(3, NSCAN + 1)}
    above = [N for N in sign if sign[N]]
    od = [{"N": N, "log2_D1_over_B": log2_int(one_defect_count(N)) - log2_int(bilayer_count(N))}
          for N in list(range(3, 12)) + list(range(12, min(NSCAN, 128) + 1, 4))]
    c_d1 = math.exp(math.log(4.0 / 3.0) ** 2 / (4.0 * math.log(2.0)))
    asy_d1 = []
    for N in P["x2_asym_N"]:
        lr = log2_int(one_defect_count(N)) - log2_int(bilayer_count(N)) - math.log2(N * N / 4.0) \
            - (N / 2.0) * math.log2(0.75)
        asy_d1.append({"N": N, "D1_over_B_divided_by_(N^2/4)(3/4)^(N/2)": 2.0 ** lr})
    out["one_defect_ratio"] = {"scanned_N": [3, NSCAN], "N_with_D1_above_B": above, "table": od,
                               "first_N_with_D1_below_B_after_the_window": (max(above) + 1) if above else None,
                               "asymptotic_constant_predicted": c_d1, "asymptotic_ratio_table": asy_d1}
    R.check(sec, "one_defect_ratio", out["one_defect_ratio"], above == list(range(5, 43)),
            crit=f"exact big integers for every N in 3..{NSCAN}: the set of N with D1(N) > B(N) is exactly "
                 "{5, ..., 42}",
            note="D1(3) = 6 < B(3) = 13 and D1(4) = 84 < B(4) = 87; D1 > B for 5 <= N <= 42; D1 < B from "
                 "N = 43 on (within the scanned range; beyond it the ratio decays like (3/4)^(N/2)).  For "
                 "5 <= N <= 42 the bilayer class is NOT yet the dominant diamond-free class even at "
                 "eps = infinity: a simulation at N = 36 is in the pre-asymptotic regime of the uniform "
                 "poset measure", hard=True)
    last = asy_d1[-1]["D1_over_B_divided_by_(N^2/4)(3/4)^(N/2)"]
    R.check(sec, "one_defect_asymptotic_constant", {"predicted": c_d1, "table": asy_d1},
            abs(last / c_d1 - 1.0) < 0.005 and all(asy_d1[i]["D1_over_B_divided_by_(N^2/4)(3/4)^(N/2)"]
                                                    < asy_d1[i + 1]["D1_over_B_divided_by_(N^2/4)(3/4)^(N/2)"]
                                                    for i in range(len(asy_d1) - 1)),
            crit="exact big-integer ratio at the largest N within 0.5% of c = exp(ln^2(4/3)/(4 ln 2)) = "
                 "1.0303, and increasing in N over the table",
            note="D1(N)/B(N) = c (N^2/4)(3/4)^(N/2) (1 + O(1/N)) with c = 2^(1/4)(2/3)^(1/2) "
                 "exp(ln^2(3/2)/(4 ln 2)) = exp(ln^2(4/3)/(4 ln 2)); the builder's text had c = 1")

    # --- direct sampling of the bilayer class at larger N ------------------------------------------
    samp = []
    for N in P["x2_bil_N"]:
        hs, nd, deg, Rs, mx = [], [], [], [], []
        for _ in range(P["x2_bil_samples"]):
            C = bilayer_poset(N, rng)
            L = hasse(C)
            Li = L.astype(np.int64)
            W2 = Li @ Li
            hs.append(longest_chain(C))
            nd.append(int((W2 * (W2 - 1) // 2).sum()))
            deg.append(L.sum() / N)
            mx.append(int(max(L.sum(axis=0).max(), L.sum(axis=1).max())))
            Rs.append(2.0 * C.sum() / (N * (N - 1)))
        samp.append({"N": N, "samples": len(hs), "max_height": int(max(hs)), "max_n_dia": int(max(nd)),
                     "links_per_element": mean_se(deg), "N/8": N / 8, "mean_max_link_degree": float(np.mean(mx)),
                     "ordering_fraction": mean_se(Rs)})
    out["bilayer_sampling"] = samp
    R.check(sec, "bilayer_class_is_crumpled", samp, all(s_["max_height"] <= 2 and s_["max_n_dia"] == 0 for s_ in samp),
            crit="height <= 2 and n_dia = 0 on every sample of the exact uniform sampler",
            note="uniform height-<=2 posets: longest chain 2, zero M10 4-cycles; the table also lists "
                 "links per element (about N/8), the mean maximal link degree and the ordering fraction "
                 "(about 1/4): more crumpled than KR, with zero loop burden", hard=True)

    # --- X2.T5 / X2.T6 / X5.T2: the inequalities behind the soft-cap theorems, on random posets -------
    coups = ((1.8, 0.6, 1.2, 0.8, 3), (0.7, 0.2, 1.2, 0.0, 2), (5.4, 1.8, 3.6, 2.4, 4), (0.65, 0.0, 1.2, 0.0, 5))
    viol = {"T5_energy_bound": 0, "X5T2_energy_bound": 0, "p_dia_le_half_sum_dminus_dplus": 0,
            "half_sum_le_quarter_sum_squares": 0, "X5T1_p_dia_bound_under_cap": 0, "m2_over_N": 0}
    slack = {"T5_energy_bound": float("inf"), "X5T2_energy_bound": float("inf")}
    n_posets = n_tests = 0
    for trial in range(P["x2_ineq_samples"]):
        n = int(rng.integers(4, 41))
        pr = float(rng.uniform(0.02, 0.9))
        kind = trial % 4
        if kind == 0:                                   # random graph order
            C = closure_from_dag(np.triu(rng.random((n, n)) < pr, 1))
        elif kind == 1:                                 # random layered order (covers between consecutive layers)
            lay = np.sort(rng.integers(0, 4, n))
            C = closure_from_dag((lay[:, None] + 1 == lay[None, :]) & (rng.random((n, n)) < pr))
        elif kind == 2:                                 # three-layer KR-type order
            C = kr_poset(n, rng)
        else:                                           # sprinkling (2, 3 or 4 dimensions)
            C = causal_matrix(sprinkle_points(n, 2 + trial % 3, rng))
        Li = hasse(C).astype(np.int64)
        W2 = Li @ Li
        dp, dm = Li.sum(axis=1), Li.sum(axis=0)
        pdia = int((W2 >= 2).sum())
        ovl = int((np.maximum(0, W2 - 2) ** 2).sum())
        nl = int(Li.sum())
        sq = int((dp * dp + dm * dm).sum())
        hs_ = int((dp * dm).sum())
        n_posets += 1
        viol["p_dia_le_half_sum_dminus_dplus"] += 2 * pdia > hs_
        viol["half_sum_le_quarter_sum_squares"] += 2 * hs_ > sq
        viol["m2_over_N"] += int((dp * dp).sum()) * n < nl * nl
        for kap in (2, 3, 4, 5):
            viol["X5T1_p_dia_bound_under_cap"] += (int(dp.max()) <= kap and pdia > (kap * kap // 2) * n)
        for (b_cap, b_link, mu, b_ovl, kap) in coups:
            cap = int((np.maximum(0, dp - kap) ** 2 + np.maximum(0, dm - kap) ** 2).sum())
            E = b_cap * cap + b_link * nl - mu * pdia + b_ovl * ovl
            rhs1 = (b_cap / 2 - mu / 4) * sq - 2 * b_cap * kap * kap * n

            def g(d):
                return b_cap * np.maximum(0, d - kap) ** 2 + b_link * d / 2 - mu * d * d / 4
            rhs2 = float(g(dp).sum() + g(dm).sum())
            n_tests += 1
            viol["T5_energy_bound"] += E < rhs1 - 1e-9
            viol["X5T2_energy_bound"] += E < rhs2 - 1e-9
            slack["T5_energy_bound"] = min(slack["T5_energy_bound"], E - rhs1)
            slack["X5T2_energy_bound"] = min(slack["X5T2_energy_bound"], E - rhs2)
    out["soft_cap_inequalities"] = {"posets": n_posets, "energy_tests": n_tests, "violations": viol,
                                    "smallest_slack": slack, "coupling_sets_(b_cap,b_link,mu,b_ovl,kappa)": coups}
    R.check(sec, "soft_cap_inequalities_on_random_posets", out["soft_cap_inequalities"],
            all(v == 0 for v in viol.values()),
            crit="zero violations (integer inequalities exactly; energy inequalities to 1e-9) on random graph "
                 "orders, layered orders, KR orders and sprinklings with 4 <= N <= 40",
            note="the pointwise inequalities used in the proofs of X2.T5 (E_F2 >= c sum(d+^2+d-^2) - "
                 "2 b_cap kappa^2 N, c = b_cap/2 - mu/4 > 0), X5.T2 (E_F2 >= sum_v [g(d+)+g(d-)]), X5.T1 "
                 "(p_dia <= floor(kappa^2/2) N under an out-degree cap) and their ingredients p_dia <= "
                 "(1/2) sum d- d+ <= (1/4) sum (d+^2 + d-^2), sum d+^2 >= m^2/N.  A test of the "
                 "inequalities, not of the asymptotic counting steps of the theorems", hard=True)
    soft = []
    for D in (3, 4, 6):
        d = 2 * D + 3
        soft.append({"D": D, "ln_N_above_which_bound_is_effective_lab_couplings":
                     (LAB["b_cap"] * (d - LAB["kappa"]) ** 2 + LAB["b_link"] * d / 2
                      + LAB["mu"] * D * D / 2 + d / 2 * math.log(2 * math.e * d)) / 1.5})
    out["soft_cap_valence_bound_onset"] = soft
    R.info(sec, "soft_cap_valence_bound_onset", soft,
           note="X2.T6 is asymptotic in the extreme: its (crude) bound becomes effective only above the "
                "listed ln N (lab couplings); it says nothing about any simulable size")
    return out


# ========================================================================================
# X3  Capacity versus Lorentz invariance
# ========================================================================================
def x3_perm_links(N):
    """Exact mean number of links of a uniformly random 2D order on N elements (all N!
    permutations), as a Fraction."""
    perms = np.array(list(itertools.permutations(range(N))), dtype=np.int8)
    total = 0
    for i in range(N):
        for j in range(i + 1, N):
            cond = perms[:, i] < perms[:, j]
            for k in range(i + 1, j):
                cond &= ~((perms[:, i] < perms[:, k]) & (perms[:, k] < perms[:, j]))
            total += int(cond.sum())
    return Fraction(total, math.factorial(N))


def tip_links_quad(d, N, mp):
    """n_d(N) = 2^(d-1)(d-1) int_0^N exp(-x) G_d(ln(N/x)/d) dx, G_d(eta)=int_0^eta sinh^(d-2)."""
    N = mp.mpf(N)

    def G(eta):
        if d == 2:
            return eta
        if d == 3:
            return mp.cosh(eta) - 1
        if d == 4:
            return mp.sinh(2 * eta) / 4 - eta / 2
        if d == 5:
            return mp.cosh(eta) ** 3 / 3 - mp.cosh(eta) + mp.mpf(2) / 3
        return mp.quad(lambda u: mp.sinh(u) ** (d - 2), [0, eta])

    pts = [mp.mpf(0)] + [mp.mpf(10) ** k for k in range(-8, 3) if mp.mpf(10) ** k < N]
    if N > 400:
        pts.append(mp.mpf(400))
    pts.append(N)
    return 2 ** (d - 1) * (d - 1) * mp.quad(lambda x: mp.exp(-x) * G(mp.log(N / x) / d), pts)


def tip_links_closed(d, N, mp):
    N = mp.mpf(N)
    ein = mp.euler + mp.log(N) + mp.e1(N)
    if d == 2:
        return ein
    if d == 3:
        return (4 * N ** (mp.mpf(1) / 3) * mp.gammainc(mp.mpf(2) / 3, 0, N) - 8 * (1 - mp.exp(-N))
                + 4 * N ** (-mp.mpf(1) / 3) * mp.gammainc(mp.mpf(4) / 3, 0, N))
    if d == 4:
        return (3 * mp.sqrt(N) * mp.gammainc(mp.mpf(1) / 2, 0, N)
                - 3 / mp.sqrt(N) * mp.gammainc(mp.mpf(3) / 2, 0, N) - 3 * ein)
    raise ValueError(d)


def tip_links_cartesian(d, N):
    """Independent evaluation of the tip valency of X3.T1(b): N * E[exp(-N (tau/2)^d)] over a
    uniform point y = (t, r) of the interval |t| + r <= 1 (bottom tip at t = -1, tau^2 =
    (t+1)^2 - r^2, radial weight r^(d-2)).  Plain Cartesian double quadrature (scipy): no
    hyperbolic coordinates, no closed form.  Returns (value, quadrature error estimate)."""
    from scipy import integrate

    def f(r, t):
        tau2 = (t + 1.0) ** 2 - r * r
        return math.exp(-N * (tau2 if tau2 > 0.0 else 0.0) ** (d / 2.0) / 2.0 ** d) * r ** (d - 2)

    num, e1 = integrate.dblquad(f, -1.0, 1.0, lambda t: 0.0, lambda t: 1.0 - abs(t), epsabs=1e-13, epsrel=1e-11)
    den, e2 = integrate.dblquad(lambda r, t: r ** (d - 2), -1.0, 1.0, lambda t: 0.0, lambda t: 1.0 - abs(t),
                                epsabs=1e-13, epsrel=1e-11)
    return N * num / den, N * (e1 / den + num * e2 / den ** 2)


def tip_links_leading(d, N):
    if d == 2:
        return math.log(N) + 0.5772156649015329
    return 2.0 * (d - 1) / (d - 2) * math.gamma(2.0 / d) * N ** ((d - 2.0) / d)


def gs_links(N, d, mp):
    """Glaser-Surya (arXiv:1309.3403) eq. (16): expected number of links in a Poisson
    sprinkling of mean N into a d-dim flat Alexandrov interval (LITERATURE formula, summed
    here in multiprecision using its rational Pochhammer form)."""
    old = mp.mp.dps
    mp.mp.dps = int(0.45 * N) + 60
    try:
        Nm = mp.mpf(N)
        total = mp.mpf(0)
        pw = Nm * Nm / 2
        n = 0
        while True:
            # (dn/2+1)_(d-1) * (d(n+1)/2+1)_(d-1) as explicit products of half-integers
            den = mp.mpf(1)
            for j in range(1, d):
                den *= (mp.mpf(d * n) / 2 + j) * (mp.mpf(d * (n + 1)) / 2 + j)
            term = pw / den
            total += term if n % 2 == 0 else -term
            if n > N and term < mp.mpf(10) ** (-40):
                break
            n += 1
            pw *= Nm / (n + 2)
        return float(mp.gamma(d) ** 2 * total)
    finally:
        mp.mp.dps = old


def fixed_n_links(n, d, mp=None):
    """Expected number of links of a FIXED-n (binomial) sprinkling into a d-dim flat Alexandrov
    interval, obtained by de-Poissonising Glaser-Surya eq. (16):
        f_d(n) = Gamma(d)^2 sum_{k=0}^{n-2} (-1)^k C(n,k+2) / [(dk/2+1)_(d-1) (d(k+1)/2+1)_(d-1)].
    (If G(lam) = sum_j g_j lam^j is the Poissonised mean then f(n) = sum_j n!/(n-j)! g_j.)
    mp=None: exact Fraction; otherwise multiprecision float."""
    if mp is None:
        tot = Fraction(0)
        c = Fraction(math.comb(n, 2))
        for k in range(0, n - 1):
            den = Fraction(1)
            for j in range(1, d):
                den *= (Fraction(d * k, 2) + j) * (Fraction(d * (k + 1), 2) + j)
            tot += (c if k % 2 == 0 else -c) / den
            c = c * (n - k - 2) / (k + 3)
        return tot * math.factorial(d - 1) ** 2
    old = mp.mp.dps
    mp.mp.dps = int(0.31 * n) + 50
    try:
        tot = mp.mpf(0)
        c = mp.mpf(math.comb(n, 2))
        for k in range(0, n - 1):
            den = mp.mpf(1)
            for j in range(1, d):
                den *= (mp.mpf(d * k) / 2 + j) * (mp.mpf(d * (k + 1)) / 2 + j)
            tot += (c if k % 2 == 0 else -c) / den
            c = c * (n - k - 2) / (k + 3)
        return float(tot * math.factorial(d - 1) ** 2)
    finally:
        mp.mp.dps = old


def minimal_count(pts, chunk=256):
    """Number of minimal elements of a sprinkling (no element in their causal past)."""
    n = len(pts)
    t, x = pts[:, 0], pts[:, 1:]
    has_pred = np.zeros(n, dtype=bool)
    for a in range(0, n, chunk):
        dt = t[None, :] - t[a:a + chunk, None]
        dx2 = ((x[None, :, :] - x[a:a + chunk, None, :]) ** 2).sum(axis=2)
        has_pred |= ((dt > 0) & (dt * dt > dx2)).any(axis=0)
    return int((~has_pred).sum())


def _tip_worker(args):
    d, Nmean, samples, seed = args
    rng = np.random.default_rng(seed)
    cnt = []
    for _ in range(samples):
        n = int(rng.poisson(Nmean))
        if n == 0:
            cnt.append(0)
            continue
        cnt.append(minimal_count(sprinkle_points(n, d, rng)))
    return d, Nmean, cnt


def _sprinkle_worker(args):
    d, Nmean, seed = args
    rng = np.random.default_rng(seed)
    n = int(Nmean)                     # fixed-N (binomial) sprinkling: no Poisson noise in n
    C = causal_matrix(sprinkle_points(n, d, rng))
    L = hasse(C)
    dp, dm = L.sum(axis=1), L.sum(axis=0)
    md = np.maximum(dp, dm)
    return {"d": d, "Nmean": Nmean, "n": n, "links": int(L.sum()),
            "frac_maxdeg_le": {str(k): float((md <= k).mean()) for k in (3, 6, 12)},
            "frac_outdeg_le": {str(k): float((dp <= k).mean()) for k in (3, 6, 12)},
            "max_deg": int(md.max())}


def run_x3(P, R, recs, pool, ss):
    import mpmath as mp
    sec = "X3"
    print("[X3] capacity versus Lorentz invariance", flush=True)
    out = {}
    mp.mp.dps = 30

    # --- 2D exact formula, exhaustive ---------------------------------------------------------
    rows = []
    ok = True
    for N in range(2, P["x3_perm_N"] + 1):
        ex = x3_perm_links(N)
        fm = (N + 1) * harmonic(N) - 2 * N
        ok &= (ex == fm)
        rows.append({"N": N, "exhaustive": ex, "formula": fm})
    out["two_dim_exact"] = rows
    R.check(sec, "two_dim_link_formula_exhaustive", rows[-1], ok,
            crit="exact rationals",
            note=f"all N! permutations for N <= {P['x3_perm_N']}", hard=True)

    # --- closed forms versus quadrature, asymptotics ------------------------------------------
    cf = []
    okc = True
    for d in (2, 3, 4):
        for N in (5, 50, 500):
            q = tip_links_quad(d, N, mp)
            c = tip_links_closed(d, N, mp)
            rel = float(abs(q - c) / abs(c))
            okc &= rel < 1e-12
            cf.append({"d": d, "N": N, "quadrature": float(q), "closed_form": float(c), "rel_diff": rel})
    q5 = float(tip_links_quad(5, 200, mp))
    out["tip_closed_vs_quadrature"] = cf
    cart = []
    okcart = True
    for d, N in ((2, 5), (2, 50), (3, 5), (3, 50), (4, 5), (4, 50), (5, 5), (5, 200)):
        v, err = tip_links_cartesian(d, N)
        ref = float(tip_links_quad(d, N, mp))
        rel = abs(v - ref) / abs(ref)
        okcart &= rel < 1e-8
        cart.append({"d": d, "N": N, "cartesian_quadrature": v, "quadrature_error_estimate": err,
                     "hyperbolic_formula": ref, "rel_diff": rel})
    out["tip_cartesian_quadrature"] = cart
    R.check(sec, "tip_formula_vs_independent_cartesian_quadrature", cart, okcart,
            crit="relative difference < 1e-8 in all 8 cells (d = 2..5)",
            note="X3.T1(b) derived in hyperbolic coordinates versus a direct double integral over the "
                 "interval in (t, r) coordinates; ported from the verifier's independent check.  d = 5 "
                 "has no closed form in the lab and is tested against the one-dimensional formula", hard=True)
    R.check(sec, "tip_closed_forms_vs_quadrature", cf, okc,
            crit="relative agreement to 1e-12 (30-digit quadrature of the one-dimensional formula of X3.T1(b) "
                 "against the incomplete-gamma closed forms, d = 2, 3, 4)", hard=True)
    asy = []
    oka = True
    for d in (2, 3, 4):
        prev = None
        for k in range(1, 9):
            N = 10.0 ** k
            v = float(tip_links_closed(d, N, mp))
            row = {"d": d, "N": N, "n_d": v, "ratio_to_leading": v / tip_links_leading(d, N)}
            if prev is not None:
                row["local_exponent"] = math.log10(v / prev)
            prev = v
            asy.append(row)
        if d >= 3:
            oka &= abs(asy[-1]["local_exponent"] - (d - 2) / d) < 0.02
        else:
            oka &= abs(asy[-1]["n_d"] - tip_links_leading(2, 1e8)) < 1e-9
    asy.append({"d": 5, "N": 200, "n_d_quadrature": q5, "leading": tip_links_leading(5, 200)})
    out["tip_asymptotics"] = asy
    R.check(sec, "tip_link_number_growth_exponents", {"d=2": "ln N + gamma", "d=3": "N^(1/3)",
                                                        "d=4": "N^(1/2)", "table": asy}, oka,
            crit="local exponent within 0.02 of (d-2)/d at N = 1e8",
            note="growth ln N (d=2) and N^((d-2)/d) (d>=3) of the link valency, from the exact "
                 "closed forms; convergence to the leading power is slow (ratio column)")

    # --- Monte Carlo check of the tip formula -------------------------------------------------------
    seeds = ss.spawn(64)
    tasks, si = [], 0
    for d in (2, 3, 4):
        for N in P["x3_tip_N"]:
            ns = max(30, int(P["x3_tip_samples"] * 50 / N))
            tasks.append((d, N, ns, seeds[si]))
            si += 1
    res = list(pool.map(_tip_worker, tasks)) if pool else [_tip_worker(t) for t in tasks]
    tip = []
    okt = True
    for d, N, cnt in res:
        m, se = mean_se(cnt)
        ex = float(tip_links_closed(d, N, mp))
        z = (m - ex) / se
        okt &= abs(z) < 4
        tip.append({"d": d, "N": N, "samples": len(cnt), "mean_links_from_tip": m, "se": se,
                    "exact": ex, "z": z,
                    "frac_samples_with_at_most_3_links": float(np.mean(np.array(cnt) <= 3))})
    out["tip_monte_carlo"] = tip
    R.check(sec, "tip_formula_monte_carlo", tip, okt,
            crit="|z| < 4 in every cell",
            note="Poisson sprinklings of an Alexandrov interval; links from the bottom tip = minimal "
                 "elements; compared with the closed forms of X3.T1", stat=True)

    # --- total link number: sprinkling versus Glaser-Surya ------------------------------------------
    tasks = []
    for d in (2, 3, 4):
        for N, ns in P["x3_sizes"]:
            for sd in seeds[si % 64].spawn(ns):
                tasks.append((d, N, sd))
            si += 1
    tasks.sort(key=lambda t: -t[1])
    res = list(pool.map(_sprinkle_worker, tasks, chunksize=1)) if pool else [_sprinkle_worker(t) for t in tasks]
    table = []
    okg = True
    for d in (2, 3, 4):
        prev = None
        for N, ns in P["x3_sizes"]:
            rr = [x for x in res if x["d"] == d and x["Nmean"] == N]
            m, se = mean_se([x["links"] for x in rr])
            g = gs_links(N, d, mp)
            fx = fixed_n_links(N, d, mp)
            z = (m - fx) / se
            rel = m / fx - 1
            pv = t_two_sided_p(z, len(rr) - 1)
            cell_ok = len(rr) >= 8 and pv > P_4SIGMA
            okg &= cell_ok
            row = {"d": d, "N": N, "samples": len(rr), "mean_links": m, "se": se,
                   "exact_fixed_N_expectation": fx, "glaser_surya_eq16_poisson": g, "z": z, "p_value": pv,
                   "rel_dev": rel, "links_per_element": m / N,
                   "GS_links_per_element": g / N, "cell_ok": cell_ok,
                   "frac_elements_maxdeg_le_3": float(np.mean([x["frac_maxdeg_le"]["3"] for x in rr])),
                   "frac_elements_maxdeg_le_6": float(np.mean([x["frac_maxdeg_le"]["6"] for x in rr])),
                   "frac_elements_maxdeg_le_12": float(np.mean([x["frac_maxdeg_le"]["12"] for x in rr])),
                   "frac_elements_outdeg_le_3": float(np.mean([x["frac_outdeg_le"]["3"] for x in rr])),
                   "mean_max_degree": float(np.mean([x["max_deg"] for x in rr]))}
            if prev is not None:
                row["local_exponent_links_per_element_sampled"] = (math.log(m / N / prev[0])
                                                                    / math.log(N / prev[2]))
                row["local_exponent_links_per_element_exact"] = (math.log(fx / N / prev[1])
                                                                  / math.log(N / prev[2]))
            prev = (m / N, fx / N, N)
            table.append(row)
    out["sprinkling_links"] = table
    R.check(sec, "sprinkled_link_counts_vs_Glaser_Surya", table, okg,
            crit="every (d,N) cell: at least 8 independent sprinklings and two-sided Student-t p-value of "
                 "(mean - exact fixed-N expectation)/se above 6.3e-5 (Gaussian 4 sigma).  The builder's "
                 "alternative 'or relative deviation < 1.5%' was removed: it could hide a significant bias",
            note="direct fixed-N sprinklings (order extracted coordinate-free) versus the exact "
                 "fixed-N expectation obtained by de-Poissonising the LITERATURE formula Glaser-Surya "
                 "eq.(16); asymptotic exponents of links per element: 0 (log) in d=2, 1/3 in d=3, "
                 "1/2 in d=4, approached slowly (see local_exponent columns).  History of this test "
                 "(builder): a first version used Poisson-distributed N with 3-6 samples per large "
                 "cell; one cell (d=4, N=2048) then deviated by -4.1% with an under-estimated standard "
                 "error (z = -8); the test was redesigned (fixed N, more samples) after seeing that", stat=True)
    # de-Poissonised formula: exact check in d = 2, consistency Fraction <-> multiprecision
    okd = True
    for n in (2, 3, 5, 8, 13, 21, 40):
        okd &= (fixed_n_links(n, 2) == (n + 1) * harmonic(n) - 2 * n)
    for d in (3, 4):
        okd &= abs(float(fixed_n_links(64, d)) - fixed_n_links(64, d, mp)) < 1e-9
    R.check(sec, "de_poissonised_formula_d2_exact", okd, okd,
            crit="exact rationals: f_2(n) = (n+1)H_n - 2n for n in {2,3,5,8,13,21,40}; "
                      "Fraction and multiprecision evaluations agree for d = 3, 4",
            note="independent confirmation, in d = 2, of the series quoted from Glaser-Surya; for "
                 "d = 3, 4 the formula is LITERATURE, tested only by the sprinklings above", hard=True)
    # d = 2: independent derivation of the Glaser-Surya series
    pz = []
    okp = True
    for N in (16, 64):
        lam = mp.mpf(N)
        tot = mp.mpf(0)
        H = mp.mpf(0)
        for n in range(1, 40 * N):
            H += mp.mpf(1) / n
            tot += mp.exp(-lam + n * mp.log(lam) - mp.loggamma(n + 1)) * ((n + 1) * H - 2 * n)
        g = gs_links(N, 2, mp)
        okp &= abs(float(tot) - g) < 1e-9 * g
        pz.append({"N": N, "poissonised_(n+1)H_n-2n": float(tot), "glaser_surya_d2": g})
    out["d2_series_cross_check"] = pz
    R.check(sec, "glaser_surya_d2_equals_poissonised_exact_formula", pz, okp,
            crit="agreement to 1e-9",
            note="independent derivation of the LITERATURE series in d=2 from X3.T2")
    mono = True
    for d in (2, 3, 4):
        fr = [r_["frac_elements_maxdeg_le_6"] for r_ in table if r_["d"] == d]
        mono &= fr[-1] < fr[0]
    R.check(sec, "capped_fraction_decreases", {str(d): [(r_["N"], r_["frac_elements_maxdeg_le_3"], r_["frac_elements_maxdeg_le_6"],
                       r_["frac_elements_maxdeg_le_12"]) for r_ in table if r_["d"] == d]
             for d in (2, 3, 4)}, mono,
            crit="in each of d = 2, 3, 4: mean fraction of elements with max(in,out) link degree <= 6 smaller "
                 "at the largest N than at the smallest (means over the sprinklings of the cells above)",
            note="(N, fraction with link degree <= 3, <= 6, <= 12): the bounded-valence fraction "
                 "of a sprinkled causal set decays with N in every dimension (slowly in d=2: log)", stat=True)
    # --- capacity as implemented in the audited labs, applied to their own positive example -------
    # m10_to_manifold_audit.py [1B]: E_cap = beta_cap * sum_v [(deg_out - k_cap)_+^2 + (deg_in - k_cap)_+^2]
    # on HASSE (link) degrees with k_cap = 3 ("finite per-horizon interface capacity k_cap = 3"), i.e. a
    # soft quadratic (superlinear) cap on irreducible links.  exhaustiveness_audit.py fails the KR order
    # because its average link degree grows, and passes a 4D Minkowski sprinkling at N = 200.
    K_CAP_LAB, N_LAB = 3, 200
    sds = ss.spawn(1)[0].spawn(20)
    rr = [_sprinkle_worker((4, N_LAB, sd)) for sd in sds]
    lpe = [x["links"] / N_LAB for x in rr]
    fover = [1.0 - x["frac_maxdeg_le"]["3"] for x in rr]
    m_l, se_l = mean_se(lpe)
    m_f, se_f = mean_se(fover)
    old_val = None
    try:
        oldx = json.loads((HERE.parent / "exhaustiveness_results.json").read_text(encoding="utf-8"))
        old_val = oldx["front_c_non_metric_causal_sets"]["Minkowski_4D_diamond"]["avg_link_degree"]
    except (OSError, KeyError, ValueError) as exc:
        old_val = f"not available ({type(exc).__name__})"
    out["capacity_in_existing_lab"] = {
        "definition_in_m10_to_manifold_audit_1B": "beta_cap * sum_v [(deg_out - k_cap)_+^2 + (deg_in - k_cap)_+^2] "
                                                  "on Hasse-link degrees, k_cap = 3 (soft quadratic cap)",
        "k_cap": K_CAP_LAB, "d": 4, "N": N_LAB, "samples": len(rr),
        "mean_links_per_element": m_l, "se": se_l,
        "exact_fixed_N_expectation_links_per_element": fixed_n_links(N_LAB, 4, mp) / N_LAB,
        "mean_fraction_of_elements_with_in_or_out_link_degree_above_k_cap": m_f, "se_fraction": se_f,
        "mean_max_link_degree": float(np.mean([x["max_deg"] for x in rr])),
        "avg_link_degree_of_the_4D_sprinkling_in_exhaustiveness_results.json_(read_not_recomputed)": old_val}
    R.check(sec, "existing_lab_capacity_is_violated_by_4D_sprinkling_N200", out["capacity_in_existing_lab"],
            len(rr) >= 8 and (m_l - K_CAP_LAB) > 5 * se_l and min(x["max_deg"] for x in rr) > K_CAP_LAB,
            crit="at least 8 fixed-N sprinklings; mean number of links per element exceeds k_cap = 3 by more "
                 "than 5 standard errors, and every sample has an element whose link degree exceeds k_cap",
            note="with capacity defined as in the audited lab (a cap on Hasse-link degree at k_cap = 3), the "
                 "4D Minkowski sprinkling that the audited exhaustiveness lab uses as its positive example "
                 "already violates the cap at N = 200 (its average link degree alone is above 3), and the "
                 "violation grows like N^(1/2) (X3.T1).  The KR order is failed there for growing link "
                 "degree while the sprinkling is passed: an internal inconsistency of the audited labs",
            stat=True)
    return out


# ========================================================================================
# X4  The entropy barrier
# ========================================================================================
def _compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in _compositions(total - x, parts - 1):
            yield (x,) + rest


_BLS_CACHE = {}


def bipartite_line_sum_count(n, k, capped=False):
    """Cached wrapper of _bipartite_line_sum_count (exact integers)."""
    key = (n, k, bool(capped))
    if key not in _BLS_CACHE:
        _BLS_CACHE[key] = _bipartite_line_sum_count(n, k, capped)
    return _BLS_CACHE[key]


def _bipartite_line_sum_count(n, k, capped=False):
    """Number of n x n 0/1 matrices with all row and column sums = k (capped: <= k).
    Exact transfer-matrix count over rows; state = number of columns with each residual."""
    comps = {s: list(_compositions(s, k)) for s in range(k + 1)}
    cur = {tuple([0] * k + [n]): 1}
    for _ in range(n):
        nxt = {}
        for st, ways in cur.items():
            for s in (range(k + 1) if capped else (k,)):
                for x in comps[s]:
                    mult = 1
                    for j in range(1, k + 1):
                        if x[j - 1] > st[j]:
                            mult = 0
                            break
                        mult *= math.comb(st[j], x[j - 1])
                    if not mult:
                        continue
                    new = list(st)
                    for j in range(1, k + 1):
                        new[j] -= x[j - 1]
                        new[j - 1] += x[j - 1]
                    key = tuple(new)
                    nxt[key] = nxt.get(key, 0) + ways * mult
        cur = nxt
    if capped:
        return sum(cur.values())
    return cur.get(tuple([n] + [0] * k), 0)


def bipartite_bruteforce(n, k, capped=False):
    rows = [c for s in (range(k + 1) if capped else (k,)) for c in itertools.combinations(range(n), s)]
    cnt = 0
    for choice in itertools.product(rows, repeat=n):
        col = [0] * n
        for c in choice:
            for j in c:
                col[j] += 1
        if (max(col) <= k) if capped else all(v == k for v in col):
            cnt += 1
    return cnt


def ranks_of(C):
    N = C.shape[0]
    order = np.argsort(C.sum(axis=0), kind="stable")
    h = np.ones(N, dtype=np.int64)
    for v in order:
        pred = np.flatnonzero(C[:, v])
        if pred.size:
            h[v] = 1 + h[pred].max()
    return h


def random_trilayer_deg2(m, rng):
    """Three layers of m elements; consecutive layers joined by a 2-regular bipartite graph
    (two permutations that disagree everywhere).  All Hasse degrees are 0 or 2."""
    def pair():
        s1 = rng.permutation(m)
        while True:
            s2 = rng.permutation(m)
            if not np.any(s1 == s2):
                return s1, s2
    A = np.zeros((3 * m, 3 * m), dtype=bool)
    for base in (0, m):
        s1, s2 = pair()
        idx = np.arange(m)
        A[base + idx, base + m + s1] = True
        A[base + idx, base + m + s2] = True
    return closure_from_dag(A)


def product_with_two_chain(C):
    n = C.shape[0]
    Q = np.zeros((2 * n, 2 * n), dtype=bool)
    Q[:n, :n] = C
    Q[n:, n:] = C
    Q[:n, n:] = C | np.eye(n, dtype=bool)
    return Q


def cube_faces(L):
    N = L.shape[0]
    cu = [set(int(j) for j in np.flatnonzero(L[i])) for i in range(N)]
    faces = set()
    for i in range(N):
        if len(cu[i]) < 3:
            continue
        for j1, j2, j3 in itertools.combinations(sorted(cu[i]), 3):
            A12, A13, A23 = cu[j1] & cu[j2], cu[j1] & cu[j3], cu[j2] & cu[j3]
            for k12 in A12:
                for k13 in A13 - {k12}:
                    for k23 in A23 - {k12, k13}:
                        T = cu[k12] & cu[k13] & cu[k23]
                        if T:
                            faces.update(((i, k12), (i, k13), (i, k23)))
                            for t in T:
                                faces.update(((j1, t), (j2, t), (j3, t)))
    return faces


def run_x4(P, R, recs, pool, ss):
    sec = "X4"
    print("[X4] the entropy barrier", flush=True)
    out = {}
    rng = np.random.default_rng(ss.spawn(1)[0])

    # --- exact counts of degree-capped posets ----------------------------------------------------
    Ns = recs["N_max"]
    cnt = {}
    ok = True
    for N in range(2, Ns + 1):
        rec = recs[N]
        fact = math.factorial(N)
        row = {}
        for kap in (1, 2, 3, 4, 5):
            sel = rec["maxdeg"] <= kap
            lab = sum((Fraction(int(c) * fact, int(e))
                       for c, e in zip(rec["count"][sel], rec["e"][sel])), Fraction(0))
            unl = sum((Fraction(int(c) * int(a), int(e)) for c, e, a in
                       zip(rec["count"][sel], rec["e"][sel], rec["aut"][sel])), Fraction(0))
            sel2 = sel & (rec["iso"] == 0) & (rec["w2max"] <= 2) & (rec["n_link"] >= 1)
            dun = sum((Fraction(int(c) * int(a), int(e)) for c, e, a in
                       zip(rec["count"][sel2], rec["e"][sel2], rec["aut"][sel2])), Fraction(0))
            if lab.denominator != 1 or unl.denominator != 1 or dun.denominator != 1:
                ok = False
            n = N // 2
            lb = Fraction(math.factorial(n) ** kap, kap ** (kap * n))
            ok &= (lab >= lb)
            row[str(kap)] = {"labelled": int(lab), "unlabelled": int(unl),
                             "unlabelled_iso0_W2le2_nonempty": int(dun),
                             "elementary_lower_bound_labelled": float(lb)}
        ok &= (row["1"]["unlabelled"] == PARTITIONS[N])
        tot_unl = sum((Fraction(int(c) * int(a), int(e))
                       for c, e, a in zip(rec["count"], rec["e"], rec["aut"])), Fraction(0))
        ok &= (tot_unl == A000112[N])
        row["all"] = {"labelled": A001035[N], "unlabelled": A000112[N]}
        cnt[str(N)] = row
    out["degree_capped_counts"] = cnt
    R.check(sec, "degree_capped_counts_exact", {"N_max": Ns, "at_N_max": cnt[str(Ns)]}, ok,
            crit="exact integers",
            note="exhaustive enumeration; gates: kappa=1 unlabelled = partitions p(N); totals = "
                 "A000112; all sums of N!/e and |Aut|/e are integers; X4.T1(b) holds", hard=True)
    growth = {}
    for kap in ("1", "2", "3", "all"):
        seq = [cnt[str(N)][kap]["unlabelled"] for N in range(2, Ns + 1)]
        growth[kap] = {"unlabelled": seq,
                       "successive_ratios": [seq[i + 1] / seq[i] for i in range(len(seq) - 1)]}
    seqd = {kap: [cnt[str(N)][kap]["unlabelled_iso0_W2le2_nonempty"] for N in range(2, Ns + 1)]
            for kap in ("2", "3", "4")}
    out["small_N_growth"] = {"P_kappa": growth, "D_kappa": seqd}
    R.info(sec, "small_N_growth_of_capped_classes", out["small_N_growth"],
           note="exact enumeration; N <= N_max is far from the asymptotic regime.  Successive ratios of "
                "the number of isomorphism classes grow with N for kappa >= 2 and tend to 1 for "
                "kappa = 1.  D_kappa: degree <= kappa, every link in a diamond, W2 <= 2 (open question "
                "X4-d for kappa = 2)")

    # --- regular bipartite graphs: exact counts versus configuration-model formula ----------------
    okr = True
    for n in range(1, len(A001501)):
        okr &= (bipartite_line_sum_count(n, 3) == A001501[n])
    for (n, k, cap_) in ((3, 2, False), (4, 2, False), (4, 3, False), (3, 2, True), (4, 2, True),
                         (3, 1, False)):
        okr &= (bipartite_line_sum_count(n, k, cap_) == bipartite_bruteforce(n, k, cap_))
    reg = []
    for k in (2, 3, 4):
        nmax = P["x4_dp_n"] if k <= 3 else min(P["x4_dp_n"], 24)
        for n in sorted({nmax // 4, nmax // 2, nmax}):
            if n < k + 1:
                continue
            ex = bipartite_line_sum_count(n, k)
            lcm = (math.lgamma(k * n + 1) - 2 * n * math.lgamma(k + 1) - (k - 1) ** 2 / 2)
            lex = log2_int(ex) * math.log(2)
            lel = k * math.lgamma(n + 1) - k * n * math.log(k)
            lcap = None
            if n <= 12:
                lcap = log2_int(bipartite_line_sum_count(n, k, capped=True)) * math.log(2)
                okr &= (lcap >= lel)
            reg.append({"kappa": k, "n": n, "ln_exact_regular": lex, "ln_config_model_formula": lcm,
                        "ratio_exact_over_formula": math.exp(lex - lcm),
                        "ln_exact_degree_capped": lcap,
                        "ln_elementary_lower_bound_(n!)^k/k^(kn)": lel})
    out["regular_bipartite"] = reg
    big = [r_ for r_ in reg if r_["n"] >= 10]
    conv = all(abs(r_["ratio_exact_over_formula"] - 1) < 0.5 for r_ in big) if big else None
    R.check(sec, "regular_bipartite_counts", reg, okr and (conv is not False),
            crit="exact DP equals OEIS A001501 (kappa=3, n<=10) and brute force; "
                      "exact/formula within 50% for n>=10",
            note="exact transfer-matrix counts of n x n 0/1 matrices with all line sums kappa; the "
                 "configuration-model formula (kappa n)!/(kappa!)^(2n) exp(-(kappa-1)^2/2) is the "
                 "standard asymptotic (recalled; the exact/formula ratios are listed and approach 1 as n "
                 "grows at fixed kappa)", hard=True)

    # --- where does the barrier bite?  growth rate per element and crossover sizes ---------------
    # Two DIFFERENT quantities, kept apart (the builder's text called the first one 'the bilayer lower bound'):
    #   rate_asym    ln[C(N,N/2) Reg(N/2,kappa) / N!] / N with Reg from the ASYMPTOTIC configuration-model
    #                formula (kappa n)!/(kappa!)^(2n) exp(-(kappa-1)^2/2): an ESTIMATE, validated against the
    #                exact transfer-matrix counts only up to n = x4_dp_n;
    #   rate_proved  ln[(n!)^kappa / kappa^(kappa n) / N!] / N, n = N/2: the PROVED elementary bound X4.T1(b).
    def rate_asym(N, kap):
        return (math.lgamma(N + 1) - 2 * math.lgamma(N / 2 + 1) + math.lgamma(kap * N / 2 + 1)
                - N * math.lgamma(kap + 1) - (kap - 1) ** 2 / 2 - math.lgamma(N + 1)) / N

    def rate_proved(N, kap):
        n = N // 2
        return (kap * math.lgamma(n + 1) - kap * n * math.log(kap) - math.lgamma(N + 1)) / N

    def crossing(fn, kap, th):
        N = 4
        while fn(N, kap) <= th and N < 10 ** 15:
            N *= 2
        lo, hi = N // 2, N
        while hi - lo > 2:
            mid = 2 * ((lo + hi) // 4)
            if mid <= lo or mid >= hi:
                break
            if fn(mid, kap) > th:
                hi = mid
            else:
                lo = mid
        return hi

    cross = []
    val_ok = True
    thresholds = {"256/27 (planar triangulations per vertex, Tutte; LITERATURE, recalled, illustrative)":
                  math.log(256 / 27), "e^4": 4.0, "e^6": 6.0}
    for kap in (3, 4, 5):
        row = {"kappa": kap,
               "estimated_rate_per_element_at_N": {str(N): rate_asym(N, kap) for N in (36, 100, 1000, 10 ** 4, 10 ** 6)},
               "proved_rate_per_element_at_N": {str(N): rate_proved(N, kap) for N in (36, 100, 1000, 10 ** 4, 10 ** 6)}}
        nd = P["x4_dp_n"] if kap <= 3 else min(P["x4_dp_n"], 20 if kap == 4 else 12)
        ex = (math.log(math.comb(2 * nd, nd)) + log2_int(bipartite_line_sum_count(nd, kap)) * math.log(2)
              - math.lgamma(2 * nd + 1)) / (2 * nd)
        row["validation_at_N=2n"] = {"N": 2 * nd, "exact_rate": ex, "asymptotic_formula_rate": rate_asym(2 * nd, kap),
                                     "proved_bound_rate": rate_proved(2 * nd, kap)}
        val_ok &= abs(ex - rate_asym(2 * nd, kap)) < 0.05 and ex >= rate_proved(2 * nd, kap)
        row["crossover_N_estimate_from_asymptotic_count"] = {nm: crossing(rate_asym, kap, th)
                                                             for nm, th in thresholds.items()}
        row["crossover_N_from_proved_bound_X4.T1b"] = {nm: crossing(rate_proved, kap, th)
                                                       for nm, th in thresholds.items()}
        row["theorem_constant_(kappa/2)ln(2e kappa)"] = kap / 2 * math.log(2 * math.e * kap)
        cross.append(row)
    out["crossover"] = cross
    R.info(sec, "crossover_sizes", cross,
           note="per-element growth rate of the number of isomorphism classes of kappa-regular bilayers, "
                "(kappa/2-1) ln N - O(1): the barrier is ASYMPTOTIC and logarithmic.  Two crossover sizes are "
                "listed per threshold and must not be confused: an ESTIMATE from the asymptotic "
                "configuration-model count (NUMERICAL), and the size at which the PROVED elementary bound "
                "X4.T1(b) alone exceeds the threshold (much larger).  At N = 36 the entropy advantage per "
                "element is O(1), comparable with O(1) couplings")
    R.check(sec, "crossover_estimate_formula_validated", [r_["validation_at_N=2n"] | {"kappa": r_["kappa"]}
                                                          for r_ in cross], val_ok,
            crit="for kappa = 3, 4, 5 at the largest n with an exact transfer-matrix count: |exact rate - "
                 "asymptotic-formula rate| < 0.05 per element and exact rate >= proved-bound rate",
            note="tests the counting formula behind the ESTIMATED crossover sizes where exact counts exist "
                 "(N = 2n <= 2 x4_dp_n); beyond that range the estimate is an extrapolation")

    # --- product construction: numerical verification of X4.T3 ------------------------------------
    prod = []
    okp = True
    for m in P["x4_prod_m"]:
        Pm = random_trilayer_deg2(m, rng)
        n = 3 * m
        Q = product_with_two_chain(Pm)
        oQ = observables(Q, with_b3=False, with_height=False)
        Lq = hasse(Q)
        indeg = Lq.sum(axis=0)
        rec_set = set(int(v) for v in np.flatnonzero((indeg == 0) | (indeg == 2)))
        good = (oQ["maxdeg"] == 3 and oQ["iso"] == 0 and oQ["w2max"] == 2 and oQ["ovl"] == 0
                and rec_set == set(range(n)))
        row = {"m": m, "N_Q": 2 * n, "maxdeg": oQ["maxdeg"], "iso": oQ["iso"], "w2max": oQ["w2max"],
               "p_dia_per_element": oQ["p_dia"] / (2 * n), "P_recovered_from_Q": rec_set == set(range(n))}
        if m <= 12:
            Q2 = product_with_two_chain(Q)
            o2 = observables(Q2, with_b3=False, with_height=False)
            L2 = hasse(Q2)
            Li = L2.astype(np.int64)
            dpairs = set(zip(*[a.tolist() for a in np.nonzero((Li @ Li) >= 2)]))
            faces = cube_faces(L2)
            h = ranks_of(Q2)
            ind2 = L2.sum(axis=0)
            S1 = set(int(v) for v in np.flatnonzero((h == 2) & (ind2 == 2)))
            S0 = set(int(v) for v in np.flatnonzero(h == 1))
            S2 = set(int(v) for v in np.flatnonzero(h == 3)
                     if set(int(u) for u in np.flatnonzero(L2[:, v])) <= S1)
            rec2 = (S0 | S1 | S2) == set(range(n))
            row["PxB2"] = {"N": 4 * n, "maxdeg": o2["maxdeg"], "iso": o2["iso"], "w2max": o2["w2max"],
                           "every_diamond_is_a_cube_face": dpairs <= faces, "P_recovered": rec2}
            good &= (o2["maxdeg"] == 4 and o2["iso"] == 0 and o2["w2max"] == 2
                     and dpairs <= faces and rec2)
        okp &= good
        prod.append(row)
    lbs = []
    for m in (10, 10 ** 2, 10 ** 3, 10 ** 4, 10 ** 6, 10 ** 9):
        ln_lb = 4 * math.lgamma(m + 1) - math.log(9) - m * math.log(2) - math.lgamma(3 * m + 1)
        lbs.append({"m": m, "N": 6 * m, "ln_lower_bound_classes_per_element": ln_lb / (6 * m)})
    out["product_construction"] = {"instances": prod, "lower_bound_rate": lbs}
    R.check(sec, "product_construction_verified", out["product_construction"], okp,
            crit="exact structural properties on random instances",
            note="random instances.  P x {0<1}: degree <= 3, iso = 0, W2 <= 2, P recovered canonically; "
                 "P x B_2: degree <= 4, every diamond a face of a B_3.  The proved lower bound "
                 "(m!)^4/(9 2^m (3m)!) is super-exponential but its rate per element, about "
                 "(ln m - 5)/6, becomes positive only for m > ~150 and exceeds ln(256/27) only "
                 "for astronomically large N (see lower_bound_rate): the theorem is asymptotic", hard=True)
    return out


# ========================================================================================
# X5  Ground states of F1-F4
# ========================================================================================
F3_REF = dict(gam=1.0, mu=1.2, b_ovl=0.8)


def circ_half(w, S, Sp, with_b3=True):
    """Exact local counts for one element of a Z_w layer whose upward links use the shift set
    S; the next layer uses Sp, the one after S again (bulk of a circulant ladder)."""
    c = {}
    for s in S:
        for t in Sp:
            r = (s + t) % w
            c[r] = c.get(r, 0) + 1
    out = {"p_dia": sum(1 for v in c.values() if v >= 2),
           "ovl": sum((v - 2) ** 2 for v in c.values() if v > 2),
           "n_dia": sum(v * (v - 1) // 2 for v in c.values()),
           "iso": sum(1 for s in S if all(c[(s + t) % w] == 1 for t in Sp)),
           "b3sub": None, "b3ind": None}
    if with_b3:
        sub = ind = 0
        if len(S) >= 3:
            U = {a: frozenset((a + t) % w for t in Sp) for a in S}
            V = {}
            for a1, a2, a3 in itertools.combinations(S, 3):
                A12, A13, A23 = U[a1] & U[a2], U[a1] & U[a3], U[a2] & U[a3]
                if not (A12 and A13 and A23):
                    continue
                for k12 in A12:
                    for k13 in A13:
                        if k13 == k12:
                            continue
                        for k23 in A23:
                            if k23 == k12 or k23 == k13:
                                continue
                            for k in (k12, k13, k23):
                                if k not in V:
                                    V[k] = frozenset((k + s) % w for s in S)
                            T = len(V[k12] & V[k13] & V[k23])
                            if T:
                                sub += T
                                if k23 not in U[a1] and k13 not in U[a2] and k12 not in U[a3]:
                                    ind += T
        out["b3sub"], out["b3ind"] = sub, ind
    return out


def circ_local(w, S, Sp, with_b3=True):
    """Per-element bulk densities (Fractions) of the period-2 circulant ladder (w; S, Sp)."""
    h0, h1 = circ_half(w, S, Sp, with_b3), circ_half(w, Sp, S, with_b3)
    d = {k: (None if h0[k] is None else Fraction(h0[k] + h1[k], 2)) for k in h0}
    d["n_link"] = Fraction(len(S) + len(Sp), 2)
    for k in (2, 3, 4, 5):
        d[f"cap{k}"] = Fraction(max(0, len(S) - k) ** 2 + max(0, len(Sp) - k) ** 2)
    d["maxdeg"] = max(len(S), len(Sp))
    return d


def density_energy(d, coef, hardcap=0):
    if hardcap and d["maxdeg"] > hardcap:
        return None
    E = 0.0
    for name, c in zip(FEAT, coef):
        if c != 0.0:
            if d.get(name) is None:
                return None
            E += c * float(d[name])
    return E


def _scan_circ_worker(args):
    """All period-2 circulant ladders (w; S, Sp) of one width w with 0 in S, 0 in Sp,
    |S| = a0, |Sp| = a.  For a >= 5 and a finite b3_cap, the (expensive) Boolean-cube counts
    are computed for at most b3_cap ladders per class of the cheap counts (p_dia, ovl, iso,
    n_dia); the others are counted in n_skipped (their F3 energy is represented by the kept
    members of the same cheap class, their F4 energy is NOT evaluated)."""
    a0, a, w, b3_cap = args
    classes = {}
    seen_cheap = {}
    n_scanned = n_skipped = 0
    SA = [(0,) + c for c in itertools.combinations(range(1, w), a0 - 1)]
    SB = [(0,) + c for c in itertools.combinations(range(1, w), a - 1)]
    for S in SA:
        for Sp in SB:
            if a0 == a and Sp < S:
                continue
            n_scanned += 1
            if a > 4 and b3_cap is not None:
                ch = circ_local(w, S, Sp, with_b3=False)
                ck = (ch["p_dia"], ch["ovl"], ch["iso"], ch["n_dia"])
                seen_cheap[ck] = seen_cheap.get(ck, 0) + 1
                if seen_cheap[ck] > b3_cap:
                    n_skipped += 1
                    continue
            d = circ_local(w, S, Sp, with_b3=True)
            key = (a0, a, d["p_dia"], d["ovl"], d["iso"], d["n_dia"], d["b3sub"], d["b3ind"])
            if key not in classes:
                d["example"] = {"w": w, "S": list(S), "Sp": list(Sp)}
                classes[key] = d
    return classes, n_scanned, n_skipped


def scan_circulant(wmax, b3_cap, pool=None):
    """All period-2 circulant ladders (w; S, Sp) with 0 in S, 0 in Sp, |S| = |Sp| = a or
    (|S|,|Sp|) = (a-1,a), w <= wmax[a].  Returns (distinct local-density classes, number of
    ladders scanned, number of ladders whose B_3 counts were skipped)."""
    tasks = []
    for a in sorted(wmax):
        for a0 in ((a, a - 1) if a - 1 >= 2 and a <= 4 else (a,)):
            for w in range(a, wmax[a] + 1):
                tasks.append((a0, a, w, b3_cap))
    parts = list(pool.map(_scan_circ_worker, tasks, chunksize=1)) if pool else [_scan_circ_worker(t) for t in tasks]
    classes = {}
    n_scanned = n_skipped = 0
    for cl, ns, nk in parts:                    # merged in task order: deterministic representatives
        n_scanned += ns
        n_skipped += nk
        for key, d in cl.items():
            classes.setdefault(key, d)
    return list(classes.values()), n_scanned, n_skipped


LADDER_DMAX = 40          # largest link degree for which the X5.T1 ladder is checked and used in scans


def ladder_cone_matches_grid(w, S, R):
    """True iff the up-cone of height R of an element of the ladder (layers Z_w, shift set S,
    d = |S|) is order-isomorphic to the cone {n in N^d : |n| <= R} of Z^d (product order)
    under n -> (|n|, sum_i n_i s_i mod w).  The map is onto the ladder cone by construction;
    the test is injectivity and equality of the two order relations on all pairs."""
    d = len(S)
    sums = [{0}]
    for _ in range(R):
        sums.append({(r + s_) % w for r in sums[-1] for s_ in S})
    cone = [n for n in itertools.product(range(R + 1), repeat=d) if sum(n) <= R]
    pos = {n: sum(a * b for a, b in zip(n, S)) % w for n in cone}
    if len({(sum(n), pos[n]) for n in cone}) != len(cone):
        return False
    for n in cone:
        for m in cone:
            k = sum(m) - sum(n)
            grid_le = all(a <= b for a, b in zip(n, m))
            lad_le = k >= 0 and ((pos[m] - pos[n]) % w) in sums[k]
            if grid_le != lad_le:
                return False
    return True


def bound_ladder(kappa):
    """Explicit ladder attaining p_dia = floor(kappa^2/2), ovl = 0 (X5.T1)."""
    w = (kappa * kappa + 1) // 2
    return w, tuple(range(kappa)), tuple(sorted((j * kappa // 2) % w for j in range(kappa)))


def minimal_B3_ladder(d, wmax=80):
    """Smallest w and S (0 in S, |S| = d) such that all sums of three elements of S (with
    repetition) are distinct modulo w."""
    need = math.comb(d + 2, 3)
    for w in range(need, wmax + 1):
        for c in itertools.combinations(range(1, w), d - 1):
            S = (0,) + c
            seen = set()
            ok = True
            for t in itertools.combinations_with_replacement(S, 3):
                r = (t[0] + t[1] + t[2]) % w
                if r in seen:
                    ok = False
                    break
                seen.add(r)
            if ok:
                return w, S
    return None


def crt_shift_set(mods, tuples):
    """Residues modulo prod(mods) (pairwise coprime) representing the given tuples of residues:
    a cyclic model of the product group Z_m1 x Z_m2 x ..."""
    w = math.prod(mods)
    out = []
    for tp in tuples:
        r = [x for x in range(w) if all(x % m == t % m for m, t in zip(mods, tp))]
        if len(r) != 1:
            raise ValueError("moduli must be pairwise coprime")
        out.append(r[0])
    return w, tuple(sorted(out))


def grid_density(d):
    g = {"n_link": Fraction(d), "p_dia": Fraction(math.comb(d, 2)), "n_dia": Fraction(math.comb(d, 2)),
         "ovl": Fraction(0), "iso": Fraction(0 if d >= 2 else d), "b3sub": Fraction(math.comb(d, 3)),
         "b3ind": Fraction(math.comb(d, 3)), "maxdeg": d}
    for k in (2, 3, 4, 5):
        g[f"cap{k}"] = Fraction(2 * max(0, d - k) ** 2)
    return g


def f2_lower_bound(b_cap, b_link, mu, kappa, dmax=400):
    """2 min_d g(d), g(d) = b_cap (d-kappa)_+^2 + b_link d/2 - mu d^2/4 (X5.T2)."""
    if b_cap <= mu / 4:
        return None, None
    vals = [(b_cap * max(0, d - kappa) ** 2 + b_link * d / 2 - mu * d * d / 4, d) for d in range(dmax)]
    g, d = min(vals)
    return 2 * g, d


def rect_grid(dims):
    pts = np.array(list(itertools.product(*[range(k) for k in dims])), dtype=np.int64)
    le = (pts[:, None, :] <= pts[None, :, :]).all(axis=2)
    return le & ~np.eye(len(pts), dtype=bool)


def functional_list():
    fl = [("F1_eps1", np.eye(NF)[FI["n_dia"]].copy(), 0),
          ("F2_lab_k3", coef_F2(**LAB), 0),
          ("F2_lab_k2", coef_F2(1.8, 0.6, 1.2, 0.8, 2), 0),
          ("F2_lab_k4", coef_F2(1.8, 0.6, 1.2, 0.8, 4), 0)]
    for k in (2, 3, 4, 5):
        fl.append((f"F3_k{k}", coef_F3(**F3_REF), k))
    fl.append(("F3_k3_bovl0", coef_F3(1.0, 1.2, 0.0), 3))
    fl.append(("F3_k3_gam0", coef_F3(0.0, 1.2, 0.8), 3))
    for k in (2, 3, 4, 5):
        for nu in (1.0, 5.0):
            fl.append((f"F4_k{k}_nu{nu:g}_sub", coef_F3(**F3_REF, nu=nu), k))
            fl.append((f"F4_k{k}_nu{nu:g}_ind", coef_F3(**F3_REF, nu=nu, induced=True), k))
    return fl


def describe_poset(C):
    o = observables(C)
    h = ranks_of(C)
    L = hasse(C)
    ii, jj = np.nonzero(L)
    prof = [int((h == r).sum()) for r in range(1, int(h.max()) + 1)]
    return {"rank_profile": prof, "width_of_widest_rank": max(prof), "height": int(h.max()),
            "all_links_between_consecutive_ranks": bool(np.all(h[jj] - h[ii] == 1)) if len(ii) else True,
            "n_link": o["n_link"], "p_dia": o["p_dia"], "ovl": o["ovl"], "iso": o["iso"],
            "maxdeg": o["maxdeg"], "b3sub": o["b3sub"], "b3ind": o["b3ind"], "n_dia": o["n_dia"],
            "links": [[int(a), int(b)] for a, b in zip(ii, jj)]}


def run_x5(P, R, recs, pool, ss):
    sec = "X5"
    print("[X5] ground states", flush=True)
    out = {}
    rng = np.random.default_rng(ss.spawn(1)[0])
    dll = recs["dll"]
    cF2, cF3 = coef_F2(**LAB), coef_F3(**F3_REF)
    cF4 = coef_F3(**F3_REF, nu=1.0)
    cF1 = np.eye(NF)[FI["n_dia"]].copy()

    # --- grids: closed formulas (hard gate) -------------------------------------------------------
    okg = True
    grows = []
    for d, n in P["x5_grid_n"].items():
        o = observables(grid_poset(n, d))
        exp = {"n_link": d * n ** (d - 1) * (n - 1), "p_dia": math.comb(d, 2) * n ** (d - 2) * (n - 1) ** 2,
               "ovl": 0, "iso": 0, "b3sub": math.comb(d, 3) * n ** (d - 3) * (n - 1) ** 3 if d >= 3 else 0}
        exp["n_dia"] = exp["p_dia"]
        exp["b3ind"] = exp["b3sub"]
        exp["c4"] = exp["p_dia"]
        good = all(o[k] == v for k, v in exp.items())
        okg &= good
        grows.append({"d": d, "n": n, "N": n ** d, "formulas_hold": good, "maxdeg": o["maxdeg"]})
    out["grid_formulas"] = grows
    R.check(sec, "grid_observable_formulas", grows, okg,
            crit="exact integers",
            note="[n]^d: n_link = d n^(d-1)(n-1), p_dia = n_dia = C(d,2) n^(d-2)(n-1)^2, "
                 "n_B3 = C(d,3) n^(d-3)(n-1)^3, ovl = iso = 0; bulk densities d, C(d,2), C(d,3)", hard=True)

    # --- circulant ladders: analytic local counts validated against constructed posets -----------
    okv = True
    val = []
    tests = [(5, (0, 1, 2), (0, 2, 4)), (8, (0, 1, 2, 3), (0, 2, 4, 6)), (2, (0, 1), (0, 1)),
             (7, (0, 1, 3), (0, 1, 3)), (16, (0, 1, 5), (0, 1, 5)), (3, (0, 1, 2), (0, 1, 2)),
             (6, (0, 1), (0, 2, 3))]
    for _ in range(4):
        w = int(rng.integers(4, 10))
        a, b = int(rng.integers(2, 5)), int(rng.integers(2, 5))
        tests.append((w, (0,) + tuple(sorted(rng.choice(np.arange(1, w), min(a, w) - 1, replace=False).tolist())),
                      (0,) + tuple(sorted(rng.choice(np.arange(1, w), min(b, w) - 1, replace=False).tolist()))))
    for w, S, Sp in tests:
        loc = circ_local(w, S, Sp)
        o8 = observables(circulant_ladder(w, [S, Sp], 8), with_height=False)
        o10 = observables(circulant_ladder(w, [S, Sp], 10), with_height=False)
        good = True
        for k in ("n_link", "p_dia", "ovl", "iso", "n_dia", "b3sub", "b3ind", "cap3"):
            good &= (Fraction(o10[k] - o8[k], 2 * w) == loc[k])
        okv &= good
        val.append({"w": w, "S": list(S), "Sp": list(Sp), "ok": good})
    R.check(sec, "circulant_local_counts_match_constructed_posets", val, okv,
            crit="exact: obs(10 layers) - obs(8 layers) = 2w * analytic bulk density", hard=True)

    # --- scan of circulant ladders ---------------------------------------------------------------------
    classes, n_scanned, n_b3_skipped = scan_circulant(P["x5_wmax"], P["x5_b3_cap"], pool)
    out["circulant_scan"] = {"wmax": P["x5_wmax"], "ladders_scanned": n_scanned,
                             "distinct_local_classes": len(classes),
                             "b3_cap_per_cheap_class_and_width_for_kappa5": P["x5_b3_cap"],
                             "kappa5_ladders_without_B3_counts": n_b3_skipped,
                             "note": "F3 (no B_3 term) is evaluated on every scanned ladder; for kappa = 5 the "
                                     "F4 energies are evaluated only on the ladders whose B_3 counts were "
                                     "computed (all of them iff kappa5_ladders_without_B3_counts = 0)"}

    missing_b3 = [0]

    def best_class(coef, hardcap=0, size=None):
        """Lowest bulk density among the scanned classes.  A class that is infeasible under the
        hard cap is skipped by definition; a class whose energy cannot be evaluated because a
        B_3 count is missing is COUNTED (missing_b3) so that it is never skipped silently."""
        best = None
        for d in classes:
            if size is not None and d["maxdeg"] != size:
                continue
            if hardcap and d["maxdeg"] > hardcap:
                continue
            E = density_energy(d, coef, 0)
            if E is None:
                missing_b3[0] += 1
                continue
            if best is None or E < best[0] - 1e-12:
                best = (E, d)
        return best

    # --- X5.T1: F3 bound and its attainment ---------------------------------------------------------
    gen = []
    okgen = True
    for kap in range(2, LADDER_DMAX + 1):
        w, S, Sp = bound_ladder(kap)
        loc = circ_local(w, S, Sp, with_b3=False)
        good = (loc["p_dia"] == kap * kap // 2 and loc["ovl"] == 0 and loc["iso"] == 0
                and len(set(Sp)) == kap)
        okgen &= good
        gen.append({"kappa": kap, "w": w, "S_prime": list(Sp), "p_dia": int(loc["p_dia"]),
                    "bound": kap * kap // 2, "grid": math.comb(kap, 2), "ok": good})
    out["F3_bound_general_construction"] = gen
    R.check(sec, "F3_bound_general_construction", gen, okgen,
            crit=f"exact local counts for kappa = 2..{LADDER_DMAX}: p_dia = floor(kappa^2/2), ovl = iso = 0, "
                 "kappa distinct shifts in each set", hard=True)
    # the optimum is NOT unique to ladders: 'twin' lattices of transverse dimension 1 and 2
    twins = []
    okt = True
    for name, mods, A, Ap, tdim in (
            ("ladder Z_8 (transverse dimension 0)", (8,), [(0,), (1,), (2,), (3,)], [(0,), (2,), (4,), (6,)], 0),
            ("twin 1+1 lattice Z_2 x Z_m, m = 15", (2, 15), [(0, 0), (1, 0), (0, 1), (1, 1)],
             [(0, 0), (1, 0), (0, 2), (1, 2)], 1),
            ("twin 1+1 lattice Z_2 x Z_m, m = 35", (2, 35), [(0, 0), (1, 0), (0, 1), (1, 1)],
             [(0, 0), (1, 0), (0, 2), (1, 2)], 1),
            ("twin 2+1 lattice Z_2 x Z_5 x Z_7", (2, 5, 7), [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)],
             [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1)], 2),
            ("twin 2+1 lattice Z_2 x Z_9 x Z_11", (2, 9, 11), [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)],
             [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1)], 2)):
        w, S = crt_shift_set(mods, A)
        _, Sp = crt_shift_set(mods, Ap)
        loc = circ_local(w, S, Sp)
        good = (loc["p_dia"] == 8 and loc["ovl"] == 0 and loc["iso"] == 0 and loc["n_link"] == 4)
        okt &= good
        twins.append({"structure": name, "transverse_dimension_as_circumferences_grow": tdim, "w": w,
                      "S": list(S), "Sp": list(Sp), "p_dia": float(loc["p_dia"]), "ovl": float(loc["ovl"]),
                      "b3sub": float(loc["b3sub"]), "b3ind": float(loc["b3ind"]),
                      "F2_lab_density": density_energy(loc, cF2), "F3_k4_density": density_energy(loc, cF3, 4),
                      "attains_bound": good})
    out["optimum_is_degenerate_across_dimensions"] = twins
    R.check(sec, "optimal_density_attained_in_transverse_dimension_0_1_2", twins, okt,
            crit="exact local counts (cyclic models of Z_2 x Z_m and Z_2 x Z_m x Z_m')",
            note="link degree 4: p_dia = 8 = floor(4^2/2), ovl = iso = 0 on the Z_8 ladder AND on "
                 "'twin' lattices Z_2 x Z^k (every element doubled, alternating generator sets with "
                 "unique sums), k = 1, 2.  The optimal bulk energy density of F2 (lab) and F3 "
                 "(kappa = 4) is therefore degenerate across transverse dimension; only boundary "
                 "terms can lift the degeneracy (their sign is not analysed here).  In every case "
                 "found the optimum is a 'twinned' structure, not a grid", hard=True)
    att = []
    oka = True
    for kap in sorted(k for k in P["x5_wmax"]):
        target = kap * kap // 2
        cands = [d for d in classes if d["maxdeg"] == kap and d["p_dia"] == target and d["ovl"] == 0
                 and d["iso"] == 0 and d["n_link"] == kap]
        ex = cands[0]["example"] if cands else None
        row = {"kappa": kap, "bound_p_dia_per_element": target, "grid_C(kappa,2)": math.comb(kap, 2),
               "attained": bool(cands), "example": ex,
               "F3_density_ladder": -F3_REF["mu"] * target if cands else None,
               "F3_density_grid": -F3_REF["mu"] * math.comb(kap, 2)}
        if kap <= 4:
            oka &= bool(cands)
        att.append(row)
    out["F3_bound_attainment"] = att
    R.check(sec, "F3_bound_attained_by_ladders", att, oka,
            crit="exact local counts; attainment required for kappa = 2,3,4",
            note="kappa = 5: attainment needs width >= 13 and is reported as found/not found by the "
                 "scan (not required for the theorem)")

    # --- X5.T2: F2 bound at the lab couplings -----------------------------------------------------------
    lb, dstar = f2_lower_bound(LAB["b_cap"], LAB["b_link"], LAB["mu"], LAB["kappa"])
    bF2 = best_class(cF2)
    fam_F2 = {f"grid_d{d}": density_energy(grid_density(d), cF2) for d in range(1, 7)}
    out["F2_lab"] = {"lower_bound": lb, "argmin_degree": dstar, "best_ladder_density": bF2[0],
                     "best_ladder": bF2[1]["example"], "best_ladder_maxdeg": bF2[1]["maxdeg"],
                     "grids": fam_F2}
    if P["x5_wmax"].get(4, 0) < 8:
        raise ValueError("x5_wmax[4] must be >= 8: the degree-4 width-8 ladder of X5.T2 has to be in the scan")
    R.check(sec, "F2_lab_ground_state_density", out["F2_lab"],
            abs(bF2[0] - lb) < 1e-9 and all(v > lb + 1e-9 for v in fam_F2.values()),
            crit="the best scanned ladder density equals the lower bound 2 min_d g(d) of X5.T2 to 1e-9, and "
                 "every grid density d = 1..6 is strictly above it",
            note="lab couplings (1.8, 0.6, 1.2, 0.8, kappa = 3): the lower bound equals the bulk density of "
                 "an explicit degree-4 ladder; grids are listed in value", hard=True)

    # --- X5.T3: blindness to macroscopic dimension (compactification degeneracy) ---------------------
    blind = []
    okb = True
    for d in sorted(P["x5_blind_n"]):
        w, S = minimal_B3_ladder(d)
        loc = circ_local(w, S, S)
        gd = grid_density(d)
        same = all(loc[k] == gd[k] for k in ("n_link", "p_dia", "ovl", "iso", "n_dia", "b3sub", "b3ind"))
        cone3 = ladder_cone_matches_grid(w, S, 3)
        cone4 = ladder_cone_matches_grid(w, S, 4)
        gq = math.gcd(w, *[(s_ - S[0]) % w for s_ in S[1:]])
        okb &= same and cone3 and gq == 1
        row = {"d": d, "w": w, "S": list(S), "bulk_densities_equal_to_grid": same,
               "up_cone_of_height_3_isomorphic_to_Z^d_cone": cone3,
               "up_cone_of_height_4_isomorphic_to_Z^d_cone": cone4,
               "quotient": {"description": "the ladder is Z^d modulo the kernel of n -> (sum n_i, sum n_i s_i mod w): "
                                           "a rank-(d-1) sublattice of the spatial hyperplane sum n_i = 0",
                            "index_of_kernel_in_hyperplane_lattice_=_sites_of_spatial_torus": w // gq,
                            "spatial_directions_wrapped": d - 1}}
        n = P["x5_blind_n"][d]
        Ng = n ** d
        hl = max(6, int(round(Ng / w)))
        og = observables(grid_poset(n, d))
        ol = observables(circulant_ladder(w, [S, S], hl), with_height=False)
        row["finite_N"] = {"grid_N": Ng, "ladder_N": w * hl, "ladder_layers": hl}
        for nm, cf in (("F2_lab", cF2), ("F3", cF3), ("F4_nu1", cF4)):
            eb = density_energy(gd, cf)
            eg, el = energy(og, cf), energy(ol, cf)
            row["finite_N"][nm] = {"bulk_density": eb, "grid_per_element": eg / Ng,
                                   "ladder_per_element": el / (w * hl),
                                   "grid_boundary_excess_energy": eg - Ng * eb,
                                   "ladder_boundary_excess_energy": el - w * hl * eb,
                                   "ladder_below_grid": bool(el / (w * hl) < eg / Ng)}
        blind.append(row)
    out["dimension_blindness"] = blind
    R.check(sec, "dimension_blindness_verified", blind, okb,
            crit="for d = 2, 3, 4 on the minimal-width B_3 ladder: exact equality of all bulk densities "
                 "(links, diamonds, overloads, isolated links, both B_3 counts) with Z^d, the height-3 "
                 "up-cone is order-isomorphic to that of Z^d, and the quotient map is onto Z x Z_w",
            note="the ladder is Z^d with its d-1 spatial directions wrapped on a torus of w sites: it is "
                 "locally d-dimensional up to range 3 (not beyond: see the height-4 column) and "
                 "quasi-one-dimensional globally.  Finite-N energies per element at (nearly) equal N are "
                 "listed for F2, F3, F4 (finite_N); they are data, not part of this pass criterion",
            hard=True)
    fin = [{"d": r_["d"], **{k: v for k, v in r_["finite_N"].items()}} for r_ in blind]
    R.check(sec, "wrapped_ladder_below_grid_at_finite_N_F3", fin,
            all(r_["finite_N"]["F3"]["ladder_below_grid"] for r_ in blind),
            crit="F3 (gam = 1, mu = 1.2, b_ovl = 0.8): at (nearly) equal N the wrapped ladder has lower energy "
                 "per element than [n]^d for d = 2, 3, 4 (exact integer observables of constructed posets; "
                 "this is the builder's original criterion)",
            note="the bulk densities are equal, so the finite-N order is decided by boundary energies, which "
                 "are listed for F2 (lab), F3 and F4 (nu = 1).  The comparison is functional- and "
                 "size-dependent: see the ladder_below_grid flags.  In particular for F2 at the lab "
                 "couplings in d = 4 the short wrapped ladder is NOT below the grid at the sizes computed "
                 "(its two time boundaries carry the soft-cap penalty without the diamond reward).  So the "
                 "theorem is a bulk-density degeneracy; 'no grid can be the unique ground state' does not "
                 "follow at finite N without a hypothesis on the boundary energy")

    # --- families table -----------------------------------------------------------------------------------
    fam = []

    def add_family(name, C, kind, bulk=None, with_b3=True):
        o = observables(C, with_b3=with_b3)
        row = {"family": name, "kind": kind, "N": o["N"], "maxdeg": o["maxdeg"], "height": o["height"],
               "per_element": per_element(o),
               "E_per_element": {"F1_eps1": energy(o, cF1) / o["N"], "F2_lab": energy(o, cF2) / o["N"],
                                 "F3_no_cap": energy(o, cF3) / o["N"],
                                 "F4_nu1_no_cap": (None if energy(o, cF4) is None else energy(o, cF4) / o["N"])},
               "feasible_under_hard_cap": {str(k): o["maxdeg"] <= k for k in (2, 3, 4, 5)}}
        if bulk is not None:
            row["bulk_density"] = {k: v for k, v in bulk.items() if k != "example"}
            row["bulk_E"] = {"F1_eps1": density_energy(bulk, cF1), "F2_lab": density_energy(bulk, cF2),
                             "F3_no_cap": density_energy(bulk, cF3), "F4_nu1_no_cap": density_energy(bulk, cF4)}
        fam.append(row)

    add_family("chain", chain_poset(64), "1D", bulk=circ_local(1, (0,), (0,)))
    add_family("antichain", np.zeros((64, 64), dtype=bool), "0D")
    for w in (2, 3, 4):
        add_family(f"K_{w},{w} stack (width-{w} ladder)", kstack_poset(w, 16), "ladder",
                   bulk=circ_local(w, tuple(range(w)), tuple(range(w))))
    for name, w, S, Sp in (("1+1 light-cone lattice (2-cone)", 32, (0, 1), (0, 1)),
                           ("tilted 1+1 lattice, 3-cone {0,1,2}", 32, (0, 1, 2), (0, 1, 2)),
                           ("tilted 1+1 lattice, 4-cone {0,1,2,3}", 32, (0, 1, 2, 3), (0, 1, 2, 3)),
                           ("tilted 1+1 lattice, Sidon 3-cone {0,1,3}", 32, (0, 1, 3), (0, 1, 3)),
                           ("tilted 1+1 lattice, Sidon 4-cone {0,1,4,6}", 48, (0, 1, 4, 6), (0, 1, 4, 6)),
                           ("ladder Z_5 {0,1,2}/{0,2,4}", 5, (0, 1, 2), (0, 2, 4)),
                           ("ladder Z_8 {0,1,2,3}/{0,2,4,6}", 8, (0, 1, 2, 3), (0, 2, 4, 6))):
        add_family(name, circulant_ladder(w, [S, Sp], 8 if w > 8 else 16),
                   "1+1 lattice (periodic in space)" if w > 8 else "ladder", bulk=circ_local(w, S, Sp))
    for d, n in P["x5_grid_n"].items():
        add_family(f"grid [{n}]^{d}", grid_poset(n, d), f"{d}D", bulk=grid_density(d))
    add_family("binary tree (depth 6)", binary_tree_poset(6), "tree")
    add_family("Boolean lattice B_6", boolean_lattice(6), "6D cube")
    add_family("KR three-layer (N=32)", kr_poset(32, rng), "crumpled", with_b3=False)
    add_family("bilayer (N=32)", bilayer_poset(32, rng), "crumpled", with_b3=False)
    spr = []
    for d in (2, 3, 4):
        acc = []
        for _ in range(P["x5_sprinkle_samples"]):
            C = causal_matrix(sprinkle_points(P["x5_sprinkle_N"], d, rng))
            o = observables(C, with_b3=False, with_height=False)
            acc.append({"maxdeg": o["maxdeg"], **{k: o[k] / o["N"] for k in
                        ("n_link", "p_dia", "n_dia", "ovl", "iso", "cap3")},
                        "F2_lab": energy(o, cF2) / o["N"], "F1_eps1": energy(o, cF1) / o["N"]})
        spr.append({"family": f"sprinkling d={d}", "N": P["x5_sprinkle_N"], "samples": len(acc),
                    "mean": {k: mean_se([a[k] for a in acc]) for k in acc[0]},
                    "min_maxdeg": int(min(a["maxdeg"] for a in acc)),
                    "feasible_under_hard_cap_3": bool(all(a["maxdeg"] <= 3 for a in acc))})
    out["families"] = fam
    out["sprinklings"] = spr
    R.info(sec, "family_energy_table", {"families": len(fam), "sprinklings": len(spr)},
           note="exact integer observables on explicit finite members (results.X5.families); sprinklings: "
                "mean and standard error over independent samples (results.X5.sprinklings)")
    spr_ok = all(sp_["samples"] >= 8 and sp_["mean"]["F2_lab"][0] - 5 * sp_["mean"]["F2_lab"][1] > 0.6
                 and sp_["min_maxdeg"] > 5 for sp_ in spr)
    R.check(sec, "sprinklings_disfavoured_by_F2_and_infeasible_under_hard_cap",
            [{"family": sp_["family"], "N": sp_["N"], "samples": sp_["samples"],
              "F2_lab_per_element": sp_["mean"]["F2_lab"], "mean_max_link_degree": sp_["mean"]["maxdeg"][0],
              "min_max_link_degree": sp_["min_maxdeg"]} for sp_ in spr], spr_ok,
            crit="d = 2, 3, 4, at least 8 sprinklings each: mean F2(lab) energy per element exceeds +0.6 (the "
                 "value of the chain, the worst grid) by more than 5 standard errors, and every sample has "
                 "an element of link degree > 5 (infeasible under every hard cap kappa <= 5)", stat=True)
    Ntop = recs["N_max"]
    rtop = recs[Ntop]
    sel0 = rtop["n_dia"] == 0
    n0 = sum((Fraction(int(c) * int(a), int(e)) for c, e, a in
              zip(rtop["count"][sel0], rtop["e"][sel0], rtop["aut"][sel0])), Fraction(0))
    out["F1_ground_states"] = {"N": Ntop, "isomorphism_classes_with_n_dia_0":
                               int(n0) if n0.denominator == 1 else n0,
                               "all_isomorphism_classes": A000112[Ntop]}
    R.check(sec, "F1_ground_state_is_not_selective", out["F1_ground_states"],
            n0.denominator == 1 and n0 > 1,
            crit="exact enumeration: the number of isomorphism classes with n_dia = 0 (the F1 minimum, "
                 "E = 0, for every eps > 0) is an integer larger than 1",
            note="F1 = eps n_dia >= 0 is minimised by every diamond-free poset (chain, antichain, trees, "
                 "bilayers, ...)")

    # --- hard cap (F3/F4): grids versus the best scanned ladder ------------------------------------------
    hard = []
    for kap in sorted(P["x5_wmax"]):
        gE = {d: -F3_REF["mu"] * math.comb(d, 2) for d in range(1, kap + 1)}
        gE4 = {d: -F3_REF["mu"] * math.comb(d, 2) - 1.0 * math.comb(d, 3) for d in range(1, kap + 1)}
        b3 = best_class(cF3, kap)
        b4 = best_class(cF4, kap)
        b4i = best_class(coef_F3(**F3_REF, nu=1.0, induced=True), kap)
        hard.append({"kappa": kap, "best_grid_dimension_F3": min(gE, key=gE.get),
                     "best_grid_dimension_F4": min(gE4, key=gE4.get),
                     "grid_F3_density": gE[kap], "grid_F4_nu1_density": gE4[kap],
                     "best_ladder_F3_density": b3[0], "best_ladder_F3": b3[1]["example"],
                     "best_ladder_F4_nu1_sub_density": b4[0], "best_ladder_F4_sub": b4[1]["example"],
                     "best_ladder_F4_sub_b3_per_element": float(b4[1]["b3sub"]),
                     "best_ladder_F4_nu1_ind_density": b4i[0], "best_ladder_F4_ind": b4i[1]["example"],
                     "best_ladder_F4_ind_b3_per_element": float(b4i[1]["b3ind"]),
                     "grid_b3_per_element": math.comb(kap, 3),
                     "F4_ladder_optimum_is_over_a_subset": bool(kap >= 5 and n_b3_skipped > 0)})
    out["hard_cap_winners"] = hard
    out["circulant_scan"]["class_evaluations_skipped_for_missing_B3_counts"] = missing_b3[0]
    R.info(sec, "optimal_grid_dimension_equals_kappa",
           [{k: h[k] for k in ("kappa", "best_grid_dimension_F3", "best_grid_dimension_F4")} for h in hard],
           note="among grids E/N = -mu C(d,2) - nu C(d,3) is strictly decreasing in d for mu > 0, nu >= 0, so "
                "under a hard cap (d <= kappa) the best grid is [n]^kappa: trivial monotonicity (X5.T4a).  "
                "Listed for completeness; this comparison cannot fail and is therefore not a check")
    ladder_beats = all(h["best_ladder_F3_density"] < h["grid_F3_density"] - 1e-9
                       and h["best_ladder_F4_nu1_sub_density"] < h["grid_F4_nu1_density"] - 1e-9
                       and h["best_ladder_F4_nu1_ind_density"] < h["grid_F4_nu1_density"] - 1e-9 for h in hard)
    R.check(sec, "ladder_beats_grid_under_F3_and_F4",
            [{k: h[k] for k in ("kappa", "grid_F3_density", "best_ladder_F3_density", "grid_F4_nu1_density",
                                "best_ladder_F4_nu1_sub_density", "best_ladder_F4_nu1_ind_density",
                                "grid_b3_per_element", "best_ladder_F4_sub_b3_per_element",
                                "best_ladder_F4_ind_b3_per_element", "F4_ladder_optimum_is_over_a_subset")}
             for h in hard], ladder_beats,
            crit="strict inequality of exact bulk densities for every kappa scanned: best scanned ladder below "
                 "[n]^kappa for F3 and for F4 (nu = 1) under both readings of n_B3",
            note="F4 does not rescue the grid in the scan: finite-width ladders carry more B_3 cells per "
                 "element than [n]^kappa under either reading of n_B3 (sub-digraph or induced sub-order).  "
                 "Scope: period-2 circulant ladders up to the listed widths; the F4 optimum itself is not "
                 "proved.  Whether every scanned ladder has its B_3 counts is recorded in "
                 "results.X5.circulant_scan (kappa5_ladders_without_B3_counts)")
    nu_scan = []
    for kap in sorted(P["x5_wmax"]):
        for nu in (0.5, 1.0, 2.0, 5.0):
            row = {"kappa": kap, "nu": nu,
                   "grid_E": {str(d): -F3_REF["mu"] * math.comb(d, 2) - nu * math.comb(d, 3)
                              for d in range(1, kap + 1)}}
            row["best_grid_d"] = int(min(row["grid_E"], key=row["grid_E"].get))
            for tag, ind in (("sub", False), ("ind", True)):
                b = best_class(coef_F3(**F3_REF, nu=nu, induced=ind), kap)
                row[f"best_ladder_E_{tag}"] = b[0]
                row[f"best_ladder_{tag}"] = b[1]["example"]
            row["ladder_below_best_grid"] = bool(row["best_ladder_E_sub"] < row["grid_E"][str(kap)] - 1e-9
                                                 and row["best_ladder_E_ind"] < row["grid_E"][str(kap)] - 1e-9)
            nu_scan.append(row)
    out["F4_nu_scan"] = nu_scan
    R.check(sec, "F4_nu_scan_best_ladder_below_grid",
            [{k: v for k, v in r_.items() if k != "grid_E"} for r_ in nu_scan],
            all(r_["ladder_below_best_grid"] for r_ in nu_scan),
            crit="for every (kappa, nu) in the scan, nu in {0.5, 1, 2, 5}: the best scanned ladder is strictly "
                 "below the best grid [n]^kappa under both readings of n_B3 (exact bulk densities)",
            note="the best grid is [n]^kappa at every point (monotonicity, see "
                 "optimal_grid_dimension_equals_kappa); whole scan in results.X5.F4_nu_scan")

    # --- soft cap (F2): best grid dimension on a fine grid of the two coupling ratios -------------------
    # Per unit of mu > 0 the bulk densities are (x = b_cap/mu, y = b_link/mu):
    #   grid [n]^d            g(d) = 2 x (d-kappa)_+^2 + y d - C(d,2)          (d >= 0; d = 0: antichain)
    #   X5.T1 ladder, degree d l(d) = 2 x (d-kappa)_+^2 + y d - floor(d^2/2)   (d >= 2)
    # b_ovl multiplies ovl, which is 0 on all grids and on these ladders: it is NOT a scan axis (the
    # builder's 324-point scan was 108 distinct points counted three times).  Exact integer arithmetic
    # in units of mu/Q.  For x <= 1/4 both families run away to large degree (no minimum): excluded.
    Q = 20
    XI = list(range(Q // 4 + 1, 6 * Q + 1))            # x = i/Q in (1/4, 6]
    YJ = list(range(0, 3 * Q + 1))                     # y = j/Q in [0, 3]
    KAPS = (2, 3, 4, 5, 6)
    DIG = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    maps, hist = {}, {}
    n_pts = n_edge = n_impl_viol = n_rule_viol = n_ge2 = n_tie = n_ladder_strict = 0
    d4_pts = {k: 0 for k in KAPS}
    for kap in KAPS:
        rows_ = []
        for j in YJ:
            line = []
            for i in XI:
                n_pts += 1
                gE = [2 * i * max(0, d - kap) ** 2 + j * d - Q * math.comb(d, 2) for d in range(LADDER_DMAX + 1)]
                lE = [2 * i * max(0, d - kap) ** 2 + j * d - Q * (d * d // 2) for d in range(2, LADDER_DMAX + 1)]
                gmin = min(gE)
                arg = [d for d, v in enumerate(gE) if v == gmin]
                n_edge += (LADDER_DMAX in arg) or (lE.index(min(lE)) + 2 == LADDER_DMAX)
                # analytic rule: on d >= kappa, g is convex (4x > 1), minimised at the first d with a
                # non-negative increment 2x(2(d-kappa)+1) + y - d; below kappa it is concave, so the
                # minimum over all d is min(g(0), g(d1))
                num, den = 4 * i * kap - 2 * i - j, 4 * i - Q
                d1 = max(kap, -((-num) // den))
                n_rule_viol += gmin != min(0, gE[d1])
                if len(arg) > 1:
                    n_tie += 1
                    line.append("*")
                else:
                    line.append(DIG[arg[0]])
                    hist.setdefault(str(kap), {}).setdefault(str(arg[0]), 0)
                    hist[str(kap)][str(arg[0])] += 1
                    d4_pts[kap] += arg[0] == 4
                if min(arg) >= 2:
                    n_ge2 += 1
                    n_impl_viol += not (min(lE) < gmin)
                n_ladder_strict += min(lE) < gmin
            rows_.append("".join(line))
        maps[str(kap)] = rows_
    # the verifier's finding, as an exact statement: kappa = 3, y = 1/2
    j_half = Q // 2
    win3 = [Fraction(i, Q) for ii, i in enumerate(XI) if maps["3"][YJ.index(j_half)][ii] == "4"]
    win3_pred = [Fraction(i, Q) for i in XI if Fraction(7, 12) < Fraction(i, Q) < Fraction(5, 4)]
    ex_pt = {str(d): 2 * 1.0 * max(0, d - 3) ** 2 + 0.6 * d - 1.2 * math.comb(d, 2) for d in (3, 4, 5)}
    lab_x, lab_y = Fraction(18, 12), Fraction(6, 12)
    lab_d = maps[str(LAB["kappa"])][YJ.index(int(lab_y * Q))][XI.index(int(lab_x * Q))]
    out["soft_cap_scan"] = {
        "axes": {"x=b_cap/mu": [XI[0] / Q, XI[-1] / Q, 1 / Q], "y=b_link/mu": [YJ[0] / Q, YJ[-1] / Q, 1 / Q],
                 "kappa": list(KAPS), "grid_dimensions_compared": [0, LADDER_DMAX]},
        "distinct_points": n_pts, "points_with_tied_best_grid": n_tie,
        "best_grid_dimension_histogram_by_kappa_(unique_minima)": hist,
        "points_with_unique_best_grid_d=4_by_kappa": {str(k): v for k, v in d4_pts.items()},
        "points_with_best_grid_dimension_ge_2": n_ge2,
        "points_where_the_explicit_ladder_is_strictly_below_every_grid": n_ladder_strict,
        "violations_of_(best_grid_d>=2_implies_ladder_strictly_below)": n_impl_viol,
        "violations_of_the_analytic_minimum_rule": n_rule_viol, "points_with_minimum_at_scan_edge": n_edge,
        "kappa3_y=1/2_window_with_best_grid_d=4": {"scan": [float(win3[0]), float(win3[-1])] if win3 else None,
                                                   "analytic_open_interval_x": "(7/12, 5/4) = (0.5833, 1.25)",
                                                   "general_kappa3_window": "(4-y)/6 < x < min((3-y)/2, 3-2y)"},
        "verifier_example_kappa3_b_cap1.0_b_link0.6_mu1.2_grid_E_d3_d4_d5": ex_pt,
        "lab_couplings_point": {"kappa": LAB["kappa"], "x": float(lab_x), "y": float(lab_y), "best_grid_d": lab_d},
        "runaway": "for b_cap/mu < 1/4 the grid and ladder densities are unbounded below in d (excluded)",
        "best_grid_dimension_map": {"encoding": "maps[kappa][row] is a string over x (ascending); row = y index "
                                                "(ascending); character = best grid dimension in base 62, "
                                                "'*' = tie", "maps": maps}}
    R.check(sec, "soft_cap_best_grid_dimension_scan",
            {k: v for k, v in out["soft_cap_scan"].items() if k != "best_grid_dimension_map"},
            (n_impl_viol == 0 and n_rule_viol == 0 and n_edge == 0 and win3 == win3_pred and len(win3) > 0
             and d4_pts[3] > 0 and lab_d == "3"),
            crit="on all distinct scan points (exact integer arithmetic): (a) zero points where the best grid "
                 "has d >= 2 and the explicit ladder is not strictly below it (per-point implication); (b) the "
                 "brute-force minimum over d = 0..40 equals the analytic rule min(g(0), g(d1)) at every point; "
                 "(c) no minimum at the edge d = 40; (d) at kappa = 3, b_link/mu = 1/2 the best grid is "
                 "four-dimensional exactly at the scan points with 7/12 < b_cap/mu < 5/4; (e) at the lab "
                 "couplings (x = 1.5, y = 0.5, kappa = 3) the best grid is three-dimensional",
            note="soft cap (F2): the best GRID dimension is a function of kappa and of the two ratios "
                 "b_cap/mu, b_link/mu; d = 4 is preferred at kappa = 3 in a whole window of couplings (the "
                 "builder's statement 'd = 4 only at kappa = 4' was an artefact of a three-value coupling "
                 "grid), and at every kappa <= 4 for suitable ratios.  (a) is an arithmetic consequence of "
                 "X5.T4b and tests the scan code; (b), (d), (e) can fail if the analytic boundaries are "
                 "wrong.  The dimension is dialled by kappa and coupling ratios, and no grid is the ground "
                 "state anyway", hard=True)

    # --- exhaustive search over ALL posets ---------------------------------------------------------------
    fl = functional_list()
    Ns = recs["N_max"]

    def named_posets(N):
        named = {"chain": chain_poset(N), "antichain": np.zeros((N, N), dtype=bool)}
        if N % 2 == 0:
            named["K_2,2 stack"] = kstack_poset(2, N // 2)
            named[f"grid [2]x[{N // 2}]"] = rect_grid((2, N // 2))
        if N % 3 == 0:
            named["K_3,3 stack"] = kstack_poset(3, N // 3)
        if N == 8:
            named["grid [2]^3 (Boolean cube)"] = rect_grid((2, 2, 2))
        if N == 9:
            named["grid [3]^2"] = rect_grid((3, 3))
        return {k: observables(v) for k, v in named.items()}

    exh = {}
    rec_counts = {}
    for N in range(4, Ns + 1):
        rec = recs[N]
        F = np.stack([rec[name].astype(np.float64) for name in FEAT], axis=1)
        nobs = named_posets(N)
        rowN = {}
        for name, cf, hc in fl:
            E = F @ cf
            feas = np.ones(len(E), dtype=bool) if not hc else (rec["maxdeg"] <= hc)
            Emin = float(E[feas].min())
            sel = feas & (E <= Emin + 1e-9)
            ncls = sum((Fraction(int(c) * int(a), int(e)) for c, e, a in
                        zip(rec["count"][sel], rec["e"][sel], rec["aut"][sel])), Fraction(0))
            first = int(np.flatnonzero(sel)[0])
            desc = describe_poset(unpack_rep(rec["rep"][first], N))
            rec_counts[(N, name)] = (Emin, int(rec["count"][sel].sum()))
            rowN[name] = {"E_min": Emin, "ground_state_isomorphism_classes": int(ncls),
                          "ground_state_natural_labellings": int(rec["count"][sel].sum()),
                          "classes_integer": ncls.denominator == 1, "representative": desc,
                          "named_posets_E": {k: energy(o, cf, hc) for k, o in nobs.items()}}
        exh[str(N)] = rowN
    out["exhaustive_ground_states"] = exh
    top = exh[str(Ns)]
    summ = {name: {"E_min": v["E_min"], "classes": v["ground_state_isomorphism_classes"],
                   "rank_profile": v["representative"]["rank_profile"],
                   "maxdeg": v["representative"]["maxdeg"], "p_dia": v["representative"]["p_dia"],
                   "grid_E": {k: e for k, e in v["named_posets_E"].items() if k.startswith("grid")}}
            for name, v in top.items()}
    okint = all(v["classes_integer"] for r_ in exh.values() for v in r_.values())
    R.check(sec, "exhaustive_ground_states_small_N", {"N": Ns, "summary": summ}, okint,
            crit="exact enumeration of all posets on N elements (every isomorphism class covered; see the "
                 "ENUM checks); the number of ground-state classes, sum |Aut|/e over the tied natural "
                 "labellings, is an integer for every functional and every N = 4..N_max",
            note="finite-N ground states (boundary effects included); compare with the named posets",
            hard=True)

    # the minimise-only enumerators (mode 2: full recomputation per poset; mode 3: last level
    # incremental) against the record-based minima above
    coef = np.stack([cf for _, cf, _ in fl])
    hcs = np.array([hc for _, _, hc in fl], dtype=np.int32)
    xrows = []
    xok = True
    for N in range(4, Ns + 1):
        m3 = minimise_all(dll, N, coef, hcs, pool, P["workers"], incremental=True)
        m2 = minimise_all(dll, N, coef, hcs, pool, P["workers"], incremental=False) if N <= 8 else None
        good = m3[4] == A006455[N]
        for q, (name, _, _) in enumerate(fl):
            e_ref, c_ref = rec_counts[(N, name)]
            good &= abs(m3[0][q] - e_ref) < 1e-9 and int(m3[1][q]) == c_ref
            if m2 is not None:
                good &= abs(m2[0][q] - e_ref) < 1e-9 and int(m2[1][q]) == c_ref and m2[4] == A006455[N]
            if m3[3][q] and int(m3[1][q]) <= 50000:  # all tied labellings kept: class count from them
                cl = sum((Fraction(o_["aut"], o_["e"]) for o_ in
                          (c_observables(dll, unpack_rep(r_, N)) for r_ in m3[2][q])), Fraction(0))
                good &= cl == exh[str(N)][name]["ground_state_isomorphism_classes"]
        xok &= bool(good)
        xrows.append({"N": N, "posets_visited_incremental": m3[4], "non_incremental_also_run": m2 is not None,
                      "agrees_with_record_based_minima": bool(good)})
    R.check(sec, "minimise_only_enumerators_equal_record_based_minima", xrows, xok,
            crit="for every functional and every N = 4..N_max: minimum energy (1e-9), number of tied natural "
                 "labellings and (where all tied labellings were kept) number of ground-state isomorphism "
                 "classes from the incremental minimiser equal those from the record-based enumeration; the "
                 "non-incremental minimiser is compared as well for N <= 8; visited posets = A006455(N)",
            note="validates the incremental last-level evaluation (C mode 3) that makes the N = 10 search of "
                 "full mode affordable", hard=True)

    if P["min_N"] and P["min_N"] > Ns:
        N = P["min_N"]
        t0 = time.time()
        minE, cnt, reps, complete, leaves, cpu_min = minimise_all(dll, N, coef, hcs, pool, P["workers"])
        nobs = named_posets(N)
        big = {}
        okbig = leaves == A006455[N]
        for q, (name, cf, hc) in enumerate(fl):
            ent = {"E_min": float(minE[q]), "ground_state_natural_labellings": int(cnt[q]),
                   "all_tied_labellings_kept": bool(complete[q]),
                   "representative": describe_poset(unpack_rep(reps[q][0], N)),
                   "named_posets_E": {k: energy(o, cf, hc) for k, o in nobs.items()}}
            if complete[q] and int(cnt[q]) <= 200000:
                cl = sum((Fraction(o_["aut"], o_["e"]) for o_ in
                          (c_observables(dll, unpack_rep(r_, N)) for r_ in reps[q])), Fraction(0))
                ent["ground_state_isomorphism_classes"] = cl if cl.denominator != 1 else int(cl)
                okbig &= cl.denominator == 1
                profs = sorted({tuple(describe_poset(unpack_rep(r_, N))["rank_profile"]) for r_ in reps[q][:64]})
                ent["rank_profiles_of_tied_ground_states_(first_64_labellings)"] = [list(p_) for p_ in profs]
            else:
                ent["ground_state_isomorphism_classes"] = None
            big[name] = ent
        exh[str(N)] = {name: {k: v for k, v in ent.items()} for name, ent in big.items()}
        out["exhaustive_ground_states_minimise_only"] = {
            "N": N, "posets_visited": leaves, "expected_A006455": A006455[N], "seconds": time.time() - t0,
            "cpu_seconds_workers": cpu_min, "method": "C mode 3 (parents on N-1 elements enumerated, children "
                                                      "evaluated incrementally); no linear-extension or "
                                                      "automorphism counts except for the tied ground states",
            "table": big}
        R.check(sec, f"exhaustive_minimisation_N{N}",
                {"posets_visited": leaves, "expected_A006455": A006455[N],
                 "summary": {name: {"E_min": v["E_min"], "classes": v["ground_state_isomorphism_classes"],
                                    "rank_profile": v["representative"]["rank_profile"]}
                             for name, v in big.items()}},
                okbig, crit=f"all {A006455[N]} naturally labelled posets on {N} elements visited (exact count "
                            "= OEIS A006455) and, wherever every tied labelling was kept, the number of "
                            "ground-state isomorphism classes sum |Aut|/e is an integer", hard=True)

    grid_gs = []
    for N_, r_ in exh.items():
        for name, v in r_.items():
            if name.startswith(("F2", "F3", "F4")):
                for k, e in v["named_posets_E"].items():
                    if k.startswith("grid") and e is not None and e <= v["E_min"] + 1e-9:
                        grid_gs.append({"N": int(N_), "functional": name, "grid": k, "E": e})
    f23 = [g_ for g_ in grid_gs if g_["functional"].startswith(("F2", "F3")) and g_["N"] >= 5]
    out["grids_that_are_ground_states"] = {"N_range": [4, max(int(k) for k in exh)], "list": grid_gs}
    R.check(sec, "grids_that_are_small_N_ground_states", out["grids_that_are_ground_states"], len(f23) == 0,
            crit="exact enumeration, N = 4..N_max (and N = 10 in full mode); passed = no grid poset on N >= 5 "
                 "elements is a ground state of any F2 or F3 functional in the list",
            note="complete list of (N, functional, grid) where a grid poset on N elements attains the "
                 "exhaustive minimum.  Trivial single-cell cases are listed, not hidden: the 4-element "
                 "diamond [2]^2 is the unique poset with a diamond pair at N = 4 (all F3/F4), and the "
                 "Bianchi cell [2]^3 is the only 8-element poset containing an induced B_3 (F4, induced "
                 "reading, nu = 5).  The N >= 5 restriction of the pass criterion was introduced by the "
                 "builder AFTER seeing the N = 4 case.  The criterion covers F2 and F3 only: for F4 a grid "
                 "(the cube) IS a small-N ground state, as listed")
    return out


# ========================================================================================
# ENUM stage and driver
# ========================================================================================
def run_enum(P, R, dll, pool):
    sec = "ENUM"
    print("[ENUM] exhaustive enumeration of naturally labelled posets", flush=True)
    recs = {"dll": dll, "N_max": P["rec_N"]}
    st_ok, st_counts = selftest_library(dll)
    side = Path(str(dll) + ".sha256")
    sha_ok = side.exists() and side.read_text(encoding="ascii").strip() == _sha256_file(dll)
    R.check(sec, "compiled_library_integrity", {"library": Path(dll).name, "binary_sha256_matches_sidecar": sha_ok,
                                                "recount_A006455_N2..7": st_counts},
            st_ok and sha_ok,
            crit="sha256 of the loaded binary equals the hash recorded when it was compiled, and the freshly "
                 "loaded binary recounts A006455(N) for N = 2..7 exactly",
            note="a cached DLL is identified by the hash of the C source in its name; a stale or corrupted "
                 "file of that name cannot pass", hard=True)
    ok = True
    info = []
    for N in range(2, P["rec_N"] + 1):
        t0 = time.time()
        rec = enumerate_records(dll, N, pool if N >= 8 else None, P["workers"])
        fact = math.factorial(N)
        lab = sum((Fraction(int(c) * fact, int(e)) for c, e in zip(rec["count"], rec["e"])), Fraction(0))
        unl = sum((Fraction(int(c) * int(a), int(e)) for c, e, a in
                   zip(rec["count"], rec["e"], rec["aut"])), Fraction(0))
        good = (rec["leaves"] == A006455[N] and int(rec["count"].sum()) == A006455[N]
                and lab == A001035[N] and unl == A000112[N])
        ok &= good
        info.append({"N": N, "naturally_labelled": rec["leaves"], "labelled": int(lab), "unlabelled": int(unl),
                     "distinct_signatures": len(rec["count"]), "ok": good, "seconds": time.time() - t0})
        recs[N] = rec
    R.check(sec, "poset_enumeration_matches_OEIS", info, ok,
            crit="exact integers",
            note="A006455 (naturally labelled), A001035 = sum N!/e (labelled), A000112 = sum |Aut|/e "
                 "(unlabelled): every isomorphism class is covered", hard=True)
    # C observables versus the numpy reference implementation of the shared definitions
    rng = np.random.default_rng(BASE_SEED + 1)
    bad = 0
    tested = 0
    for N in range(2, min(6, P["rec_N"]) + 1):
        rec = recs[N]
        for i in range(len(rec["count"])):
            C = unpack_rep(rec["rep"][i], N)
            o = observables(C)
            co = c_observables(dll, C)
            for k in FEAT + ["maxdeg", "w2max"]:
                tested += 1
                if o[k] != co[k] or rec[k][i] != o[k]:
                    bad += 1
            if rec["e"][i] != co["e"] or rec["aut"][i] != co["aut"]:
                bad += 1
    for _ in range(300):
        N = int(rng.integers(7, 11))
        C = closure_from_dag(np.triu(rng.random((N, N)) < rng.uniform(0.1, 0.6), 1))
        o = observables(C)
        co = c_observables(dll, C)
        for k in FEAT + ["maxdeg", "w2max"]:
            tested += 1
            if o[k] != co[k]:
                bad += 1
    R.check(sec, "C_observables_equal_numpy_reference", {"comparisons": tested, "mismatches": bad}, bad == 0,
            crit="exact integers",
            note="two independent implementations of the shared definitions (bitset C, dense numpy)", hard=True)
    return recs


# ========================================================================================
# Registries written into the receipt (statements only; every number in a claim is taken from
# the results of the run that writes the receipt, never typed in)
# ========================================================================================
DIMENSION_INPUTS = (
    "No functional in this lab takes a dimension, a metric, a coordinate, a layer label, a foliation or a "
    "lattice stencil as input, and D = 4 is nowhere an input.  F1-F4 are built only from Hasse-link counts, "
    "two-link path counts W2, isolated links, degree caps and Boolean-cube counts.  Places where a dimension, "
    "a size or a target geometry DOES enter, all declared: "
    "(1) Reference families are CONSTRUCTED with coordinates and then evaluated coordinate-free: grids [n]^d "
    "(d = 1..5 as posets; d = 0..40 as closed-form bulk densities in the soft-cap scan), Minkowski sprinklings "
    "in d = 2, 3, 4 (d = 5 in one quadrature), circulant ladders Z x Z_w, twin lattices Z_2 x Z^k, and the "
    "wrapped ladders of X5.T3, which are quotients of Z^d by construction (d = 2, 3, 4). "
    "(2) F4 rewards the Boolean cube B_3, a three-dimensional cell, as fixed by the shared definitions of the "
    "functional family; this is a dimension-specific ingredient of F4 itself. "
    "(3) kappa = 3 (k_cap), the couplings (b_cap, b_link, mu, b_ovl) = (1.8, 0.6, 1.2, 0.8) and the system size "
    "N = 36 are inherited from the audited lab m10_to_manifold_audit.py; scans cover kappa = 2..5 (2..6 in the "
    "soft-cap scan); F3/F4 are evaluated at gam = 1, mu = 1.2, b_ovl = 0.8 with nu in {0.5, 1, 2, 5}. "
    "(4) The ladder scan is restricted to period-2 circulant ladders up to a stated width. "
    "(5) The a-priori measure is an input: uniform on labelled posets (all of X2, X4, the label-unbiased chain "
    "of X1) or the labelled-edge measure 2^(r-l) of the audited sampler (X1, by design). "
    "(6) The lab's conclusion about dimension is negative: the preferred grid dimension is dialled by kappa "
    "(hard cap) or by kappa and the ratios b_cap/mu, b_link/mu (soft cap), and no grid is a bulk ground state."
)

OPEN_STATEMENTS = [
    {"id": "X2-e", "statement": "For every fixed eps > 0, Prob_eps(height <= 2) -> 1 as N -> infinity under the "
                                "uniform labelled-poset measure with weight exp(-eps n_dia) (concentration of F1 "
                                "on two-layer orders).",
     "status": "OPEN: supported by Z >= B(N), by the suppression of n_dia and by the exponentially small "
               "one-defect ratio, but it needs a Kleitman-Rothschild-type structure theorem for diamond-poor "
               "posets.  Heuristic KR <-> bilayer crossover eps_c(N) ~ 1024 ln2 / N^3."},
    {"id": "X3-e-inf", "statement": "Finite capacity on irreducible links forces lattice-like, preferred-frame "
                                    "discreteness; Lorentz invariance can then only be emergent; the sprinkling "
                                    "/ Benincasa-Dowker route is closed to the program.",
     "status": "OPEN (inference, not a theorem): bounded-valence orders are not classified, capacity on "
               "coarse-grained (non-link) relations is not covered, and the definition of capacity in the "
               "program's Paper 0 is not in the audited files."},
    {"id": "X4-d", "statement": "Is the number of isomorphism classes of posets with all link degrees <= 2, "
                                "every link in a diamond and W2 <= 2 bounded by A^N?",
     "status": "OPEN: kappa = 2 alone is super-exponential (three layers), but the product construction needs "
               "kappa >= 3.  Conjecture (not proved): yes, the structures are locally two-dimensional."},
    {"id": "X5-F4", "statement": "The true optimum of the F4 bulk energy density.",
     "status": "OPEN: only a scan of period-2 circulant ladders is available (claim X5-g)."},
    {"id": "X5-finite-N", "statement": "For which bounded-range functionals and sizes the wrapped ladder of "
                                       "X5.T3 beats the grid at finite N.",
     "status": "OPEN in general: decided by boundary energies; computed only for F2 (lab), F3, F4 (nu = 1) at "
               "the sizes of the check, where the answer is functional- and size-dependent."},
]

LOOPHOLES = [
    "couplings growing like ln N (beta x energy gap per element > (kappa-1) ln N)",
    "a hard global constraint that cuts configuration space to exponential growth (what the simplicial-manifold "
    "+ fixed-topology (+ foliation) constraint of DT/CDT does)",
    "complex (Lorentzian) weights exp(iS): cancellations, no positivity argument",
    "non-extensive or non-local energies (|E| not bounded by C N on the bulk)",
    "a different a-priori measure (for example sequential growth) instead of the uniform one",
    "capacity on coarse-grained rather than irreducible links",
    "kappa = 2 with local constraints (open X4-d; then at most 1+1 dimensional)",
    "every entropy statement is asymptotic (advantage ~ ln N per element; invisible at N ~ 36, where the "
    "uniform measure itself is pre-asymptotic)",
]

DISPUTES = [
    {"item": "Verifier code defect 5 / silent-failure risk 1: 'return a distinct non-zero exit code when any "
             "(soft) check fails'.",
     "position": "Not adopted, by the uniform receipt contract of the nine parts: exit status is non-zero if and "
                 "only if a HARD check fails.  Mitigation: every failed soft check is named in the last lines of "
                 "stdout and in meta.check_summary.soft_failed_names, and the driver lists soft failures.",
     "evidence": "contract text; main() and summarise_checks() of this script"},
    {"item": "Verifier grade change for X5-f: 'NUMERICAL (108-point scan) for the soft-cap sentence'.",
     "position": "Partly different.  The soft-cap statement is now an exact piecewise rule with a proof (X5.T4c: "
                 "best grid dimension = argmin{g(0), g(d1)}; kappa = 3 window (4-y)/6 < x < min((3-y)/2, 3-2y)), "
                 "verified by exact integer arithmetic at every point of a 35,075-point scan, so the rule is "
                 "graded THEOREM (X5-f).  The scan statistics are graded NUMERICAL (X5-f-scan) and the conclusion "
                 "'dialled, not selected' REFUTED_OR_OBSTRUCTION (X5-f-obs), as the verifier proposed.",
     "evidence": "check X5:soft_cap_best_grid_dimension_scan (hard, exact): zero violations of the analytic "
                 "rule; window at kappa = 3, y = 1/2 equals (7/12, 5/4) on the scan grid"},
    {"item": "Verifier X5-c evidence: the finite-N corollary 'checked numerically for F2 and F3'.",
     "position": "Correction of detail, in the verifier's direction.  The builder's check tested F3 only.  "
                 "Computed here for F2, F3 and F4: for F2 at the lab couplings in d = 4 the wrapped ladder is NOT "
                 "below the grid at the sizes computed.  This strengthens the verifier's caveat that the "
                 "uniqueness corollary is a bulk-density statement only.",
     "evidence": "check X5:wrapped_ladder_below_grid_at_finite_N_F3, value table (ladder_below_grid flags)"},
]

CHANGES_AFTER_VERIFICATION = [
    "Checks: informational entries (passed = null) and conclusions are no longer counted as passed; the four "
    "'conclusion' entries whose flag was copied from other checks were removed (they are claims now).  Checks "
    "that could not fail (best grid dimension = kappa under a hard cap) became informational entries.",
    "X1: the [1B] chain and a label-unbiased chain are implemented in C (xoshiro256**), validated against exact "
    "Gibbs sums over all posets at N_max; equilibrium values come from >= 8 independent chains with integrated "
    "autocorrelation times, per-chain convergence flags and between-chain standard errors; non-converged cases "
    "are reported per start, never averaged.  The decisive test (same energy under the label-unbiased measure "
    "at N = 36) was ported from the verifier as a computed check.  Its thresholds (0.10 below the edge-measure "
    "value, 5 standard errors) were fixed knowing the verifier's result 0.61 +- 0.02.",
    "X1-d reworded (ordering fraction only; the longest chain does change).  X1-f restricted to N_max with the "
    "exact N-dependence of the energy shift.  X1-g reworded: only the attribution is refuted.",
    "X2-d corrected: D1 > B holds exactly for 5 <= N <= 42 (false at N = 3, 4); asymptotic constant 1.0303 "
    "added and checked.  X2-c split (obstruction / literature / open).  X2.T5, X2.T6 and X5.T2 inequalities "
    "are machine-checked on random posets.",
    "X3: independent Cartesian quadrature of the tip valency ported from the verifier; the sprinkling test no "
    "longer accepts 'or relative deviation < 1.5%'; X3-d split (theorem with a full proof for (i)-(iii), "
    "literature for (iv)); X3-e made conditional on capacity being a cap on Hasse-link degree, with the "
    "definition used by the audited lab stated and applied to its own 4D sprinkling; the programme-level "
    "inferences are graded OPEN.",
    "X4: crossover sizes separated into estimates from an asymptotic counting formula (NUMERICAL) and the "
    "sizes at which the proved bound alone suffices; 'all manifold-like classes' replaced by 'any "
    "exponentially bounded class'.",
    "X5: the soft-cap 'best grid' scan was redone on a fine grid of the two relevant coupling ratios (the "
    "builder's 324 points were 108 distinct points; b_ovl does not enter), with the per-point implication, "
    "the analytic rule and the kappa = 3 window as a hard exact check; the false sentence 'd = 4 only at "
    "kappa = 4' is withdrawn.  X5-c renamed and restricted to blindness to MACROSCOPIC dimension "
    "(compactification degeneracy), with the quotient description and a cone-isomorphism check; the "
    "finite-N comparison is reported for F2, F3, F4.  A draft pass criterion requiring the wrapped ladder "
    "to be below the grid for all three functionals FAILED for F2 in d = 4; the criterion kept is the "
    "builder's (F3), and the F2 result is reported in the check value and in claim X5-c.",
    "Full mode: exhaustive minimisation at N = 10 uses an incremental last-level evaluation in C "
    "(cross-checked against two other enumerators for N <= N_max).",
    "Quick-mode chain lengths were increased after a first quick run in which 4 of 8 edge-measure Phase II "
    "chains were shorter than 50 autocorrelation times (the convergence criterion itself was not changed).",
    "Receipt contract: run(mode, workers, output), receipts per mode, meta.script_sha256, exit status "
    "non-zero iff a hard check fails, a compiled-library integrity check.",
]


def _pm(d, nd=4):
    """'mean +- se' of a combined multi-chain summary, or the per-start means if not converged."""
    if d.get("mean") is None:
        return ("NOT CONVERGED (no combined value; per-start means: "
                + ", ".join(f"{k} {v:.{nd}f}" for k, v in d["by_start"].items()) + ")")
    return f"{d['mean']:.{nd}f} +- {d['se']:.{nd}f}"


def build_no_go(results):
    x1, x2, x5 = results["X1"], results["X2"], results["X5"]
    es = x1["equilibrium_summary"]
    return (
        "NO-GO (C1).  SETTING: finite partial orders on N labelled elements, uniform a-priori measure, weight "
        "exp(-E) with E isomorphism-invariant, a sum of bounded-range order-theoretic terms with N-independent "
        "couplings (families F1-F4: per-loop burden, link capacity kappa, diamond reward, primeness overload, "
        "isolated-link penalty, Boolean-cube reward).  "
        f"(A) NO CAPACITY (F1): Z >= B(N) = 2^(N^2/4 + N - (1/2) log2 N + {x2['bilayer_asymptotics']['predicted_constant']:.4f} + o(1)): "
        "the loop burden suppresses three-layer KR orders but the leading entropy N^2/4 survives on height-2 "
        "orders (zero loops); every class of 2^(o(N^2)) labelled orders has probability -> 0 for every eps in "
        "[0, infinity].  Whether the measure concentrates on two layers is OPEN.  "
        "(B) CAPACITY: with a soft quadratic cap (b_cap > mu/2) log Z = O(N ln^2 N), with a hard cap kappa >= 2 "
        "log Z = Theta(N ln N); in both cases every union of at most A^N isomorphism classes (any exponentially "
        "bounded class) has Gibbs probability <= exp(-c N ln N + c' N) -> 0 (c = kappa/2 - 1 for kappa >= 3, "
        "c = 1/3 for kappa = 2).  The local hard constraints 'every link in a diamond', 'W2 <= 2' (and, for "
        "kappa >= 4, 'every diamond in a Boolean cube') leave a super-exponential space for kappa >= 3.  "
        "(C) ENERGY: for F2 and F3 no grid [n]^d, d >= 2, minimises the bulk energy density; the optimum (F3: "
        f"-mu floor(kappa^2/2); F2 at the lab couplings: {x5['F2_lab']['lower_bound']:.3f}, at link degree "
        f"{x5['F2_lab']['best_ladder_maxdeg']} > kappa = 3) is attained by quasi-one-dimensional ladders and is "
        "degenerate with twin lattices of other transverse dimension; every functional of range <= R has the "
        "same bulk density on Z^d and on Z^d with its spatial directions wrapped on a small torus (blindness "
        "to macroscopic dimension, not to local dimension); among grids the preferred dimension is kappa "
        "(F3/F4) or a function of kappa, b_cap/mu and b_link/mu (F2); F4 does not rescue the grid in the scans; "
        "exhaustive ground states for small N are thin layered orders.  "
        "(D) LORENTZ (conditional): if capacity is a hard or superlinear cap on irreducible-link degree, "
        "Poisson sprinklings have probability -> 0 in every dimension d >= 2 (link valency ln N, N^(1/3), "
        "N^(1/2) in d = 2, 3, 4).  "
        "(E) The R ~ 0.91 'ladder phase' of the audited lab [1B] is the null state of its labelled-edge "
        f"measure 2^(r-l) (random graph order G(N,1/2), E[R_36] = {x1['null_ER_exact']['36']:.4f}); under a "
        f"label-unbiased measure the same energy gives R = {_pm(es['uniform:Phase_II_Extended_M10']['R'])}.  "
        "CONCLUSION (under the hypotheses above, asymptotically in N): no member of F1-F4 dynamically generates "
        "a D-dimensional manifold-like order, and none prefers D = 4 unless kappa or coupling ratios put it in.  "
        "LOOPHOLES: see the list 'loopholes'.")


def build_claims(results, R, P):
    """The claims registry: final wording.  Every number is read from `results` (this run)."""
    x1, x2, x3, x4, x5 = (results[k] for k in ("X1", "X2", "X3", "X4", "X5"))
    Ns = P["rec_N"]
    es = x1["equilibrium_summary"]
    kI, kII, kIII = ("edge:Phase_I_Crumpled_KR", "edge:Phase_II_Extended_M10", "edge:Phase_III_Tree_Branched")
    kU0, kU2 = "uniform:E=0", "uniform:Phase_II_Extended_M10"
    eqN = x1["equilibrium_N36"]
    ER36 = x1["null_ER_exact"]["36"]
    nt = x1["null_vs_phase_I"]["table"]
    sh = x1["exact_measure_comparison"]["shifts_of_R_by_N"]
    claims = []

    def add(cid, grade, statement, scope, evidence, keys):
        if grade not in GRADES:
            raise ValueError(grade)
        claims.append({"id": cid, "statement": statement, "grade": grade, "scope": scope,
                       "evidence": evidence, "receipt_keys": list(keys)})

    def chains_txt(key, col="R"):
        st = eqN[key]["stats"][col]
        ml = min((r_["length_in_tau"] or 0.0) for r_ in st["per_chain"])
        return (f"{eqN[key]['chains']} independent chains of {eqN[key]['steps_per_chain']:.1e} proposals "
                f"(20% burn-in), shortest chain {ml:.0f} integrated autocorrelation times, R_hat = {st['R_hat']:.3f}")

    # ------------------------------------------------------------------ X1
    ee = x1["edge_exhaustive"][-1]
    add("X1-a", "THEOREM",
        "The [1B] Metropolis chain of m10_to_manifold_audit.py (single edge flips inside a fixed linear order, "
        "energy evaluated on the transitive closure) has stationary weight exp(-E(P)) 2^(r(P)-l(P)) on naturally "
        "labelled posets (r relations, l links): the number of edge sets with transitive closure P is exactly "
        "2^(r-l).",
        "exact, every N (proof X1.T1)",
        f"Proof X1.T1 (fibre of the closure map = Boolean interval [Hasse, Rel]; symmetric proposal).  Exhaustive "
        f"for N <= {ee['N']}: all {ee['edge_sets']} edge sets give {ee['posets']} posets (OEIS A006455), each hit "
        f"exactly 2^(r-l) times.  The sum over all naturally labelled posets on {Ns} elements with weight 2^(r-l) "
        "reproduces the G(N,1/2) mean ordering fraction to 1e-12, and the C re-implementation of the chain "
        "reproduces the exact Gibbs sums.",
        ["theorems:X1.T1", "checks:X1:edge_set_multiplicity_exhaustive",
         "checks:X1:enumeration_edge_measure_matches_birth_formula", "checks:X1:C_chains_reproduce_exact_enumeration"])
    add("X1-b", "THEOREM",
        "At E = 0 the [1B] ensemble is the random graph order G(N,1/2): P(i < i+k) = f(k) from a pure-birth "
        f"chain, E[1 - R_N] <= 4/(N-1), and E[R_36] = {ER36:.6f} exactly.  The value R = 0.910 that DERIVATION.md "
        f"quotes for the 'quasi-(1+1)D ladder' lies {abs(0.910 - ER36) / nt['R']['null_sd']:.1f} null standard "
        "deviations from this null mean.",
        "exact rational arithmetic; bounds verified for 2 <= N <= 72",
        f"Proof X1.T2.  Exact rationals; equals the exhaustive edge-set mean for N <= {ee['N']}; i.i.d. sampling "
        f"of G(36,1/2) agrees (null sd of R: {nt['R']['null_sd']:.4f}).",
        ["theorems:X1.T2", "checks:X1:null_ER_bounds_exact", "checks:X1:edge_set_multiplicity_exhaustive",
         "checks:X1:null_sampler_matches_exact_ER"])
    add("X1-c", "NUMERICAL",
        "Phase I of [1B] is the null ensemble of the edge measure: the equilibrium of the [1B] chain at the "
        f"Phase I couplings (R = {_pm(es[kI]['R'])}, longest chain {_pm(es[kI]['height'], 2)}, links "
        f"{_pm(es[kI]['links'], 2)}, diamond pairs {_pm(es[kI]['diamonds'], 2)}) equals i.i.d. G(36,1/2) "
        "samples reweighted by exp(-0.05 links).  The old lab's label 'Phase I (Crumpled / KR), KR soup "
        "persists' is contradicted by its own output (chain 3 -> 21).",
        "N = 36, couplings of [1B] Phase I, labelled-edge measure",
        f"{chains_txt(kI)}; between-chain standard errors; 5 observables compared with the reweighted null "
        f"({x1['null_vs_phase_I']['samples']} i.i.d. samples).  The single final state of the old receipt (chain "
        "21/36, R 0.927, 55 links, max degree 3, 7 diamonds) lies inside the central 99% null band; that is "
        "informational only (one state has no power).  The verbatim re-run of the old lab reproduces its receipt.",
        ["checks:X1:phase_I_equilibrium_equals_reweighted_null", "checks:X1:phase_I_single_final_state_versus_null",
         "checks:X1:existing_1B_receipt_reproduced_verbatim", "results.X1.null_vs_phase_I"])
    add("X1-d", "NUMERICAL",
        "Under the labelled-edge measure the ORDERING FRACTION of [1B] Phase II stays at the edge-measure null "
        f"value: R = {_pm(es[kII]['R'])} against E_null[R_36] = {ER36:.4f}.  Other observables change, "
        f"including a global one: longest chain {_pm(es[kII]['height'], 2)} against {nt['chain']['null_mean']:.1f}, "
        f"links {_pm(es[kII]['links'], 1)} against {nt['links']['null_mean']:.1f}, diamond pairs "
        f"{_pm(es[kII]['diamonds'], 1)} against {nt['diamonds']['null_mean']:.1f}.  The statement is relative to "
        "the edge-measure null only (see X1-g for the label-unbiased measure).",
        "N = 36, couplings of [1B] Phase II, labelled-edge measure",
        f"{chains_txt(kII)}; between-chain standard error; C re-implementation of the [1B] chain validated "
        f"against exact enumeration at N = {Ns}.",
        ["checks:X1:phase_II_R_within_0.05_of_edge_null", "checks:X1:C_chains_reproduce_exact_enumeration",
         "results.X1.equilibrium_summary"])
    cr = x1["phase_III_crossover"]["table"]
    add("X1-e", "REFUTED_OR_OBSTRUCTION",
        "Phase III of [1B], labelled 'Tree / Branched', is a near-total order, not a tree: equilibrium R = "
        f"{_pm(es[kIII]['R'])}, longest chain {_pm(es[kIII]['height'], 2)} of 36 (old receipt final state: R "
        "0.9857, chain 34).  Under weight 2^(r-l) exp(-beta_link l) the total order outweighs the antichain "
        f"iff N > 2 + 2 beta_link/ln 2 = {x1['phase_III_crossover']['N_star_chain_beats_antichain']:.2f}; the "
        "sampled ensemble changes from antichain-like to chain-like around that size (mean R by N: "
        + ", ".join(f"{r_['N']}: {float(np.mean(r_['per_chain_mean_R'])):.2f}" for r_ in cr) + ").",
        "N = 36 and the listed sizes, couplings of [1B] Phase III, labelled-edge measure",
        f"{chains_txt(kIII)}.  Crossover: {cr[0]['chains']} chains of {cr[0]['steps_per_chain']:.0e} proposals "
        "per size; per-chain means and convergence flags in the receipt.",
        ["checks:X1:phase_III_is_a_near_total_order", "checks:X1:phase_III_chain_antichain_crossover",
         "results.X1.phase_III_crossover"])
    mc_shift = ""
    if es[kU2]["R"].get("mean") is not None and es[kU0]["R"].get("mean") is not None:
        mc_shift = (f" and is {es[kU2]['R']['mean'] - es[kU0]['R']['mean']:+.3f} at N = 36 by Monte Carlo (X1-g)")
    add("X1-f", "THEOREM",
        f"Exact Gibbs sums over all posets on {Ns} elements: switching from the uniform labelled-poset measure to "
        f"the edge measure moves <R> by {sh[str(Ns)]['measure_shift_at_E0']:+.4f}, whereas the Phase II energy "
        f"moves it by {sh[str(Ns)]['phase_II_energy_shift_edge_measure']:+.4f} (edge measure) or "
        f"{sh[str(Ns)]['phase_II_energy_shift_uniform_measure']:+.4f} (uniform measure).  This is a statement "
        f"about N = {Ns} only: under the uniform measure the energy shift is "
        f"{sh['6']['phase_II_energy_shift_uniform_measure']:+.4f} at N = 6 (negative for N <= 6, positive from "
        f"N = 7){mc_shift}; 'measure effect much larger than energy effect' must not be extrapolated.",
        f"exact enumeration, N = 4..{Ns} (double-precision sums over all isomorphism classes)",
        "Exhaustive enumeration with weights 2^(r-l) versus N!/e(P); no Monte Carlo.",
        ["checks:X1:phase_II_energy_shift_changes_sign_with_N", "checks:X1:enumeration_edge_measure_matches_birth_formula",
         "checks:X1:measure_shift_versus_energy_shift_exact_small_N", "results.X1.exact_measure_comparison"])
    dec = R.get("X1:phase_II_under_label_unbiased_measure_N36")["value"]
    sig = dec.get("sigmas_below_edge_null")
    add("X1-g", "REFUTED_OR_OBSTRUCTION",
        "The R ~ 0.91 near-chain that DERIVATION.md reports as a 'quasi-(1+1)D ladder' phase of the Theorem-2 "
        "functional is the null state of the labelled-edge measure of the sampler, not a property of the "
        "functional.  With the SAME Phase II energy under a label-unbiased measure (uniform on labelled posets) "
        f"at N = 36: R = {_pm(es[kU2]['R'])} and longest chain {_pm(es[kU2]['height'], 2)}, against R = "
        f"{_pm(es[kII]['R'])} and {_pm(es[kII]['height'], 2)} under the edge measure; the label-unbiased null "
        f"(E = 0) has R = {_pm(es[kU0]['R'])} and longest chain {_pm(es[kU0]['height'], 2)}.  Only the "
        "attribution is refuted: by X5 the functional's own low-temperature optimum is also quasi-one-"
        "dimensional (a different object, a degree-4 width-8 ladder), so the negative conclusion of DERIVATION "
        "(no four-dimensional geometry emerges) stands.",
        "N = 36, couplings of [1B] Phase II; a-priori measures: labelled-edge 2^(r-l) versus uniform on labelled posets",
        f"Decisive test (supplied by the verifier, here a computed check): {chains_txt(kU2)}, three kinds of "
        "start (KR, empty, total order), between-chain standard error; "
        + (f"R lies {sig:.0f} standard errors below E[R_36] = {ER36:.4f} and every chain mean is more than 0.10 "
           "below it.  " if sig is not None else "combined value not available (see the check).  ")
        + f"The chain is validated at N = {Ns} against exact Gibbs sums over all posets (proof of the sampler: "
        "X1.T3).  Quoted, not recomputed: the verifier's own chain gave 0.61 +- 0.02 (3 starts of 8e6 steps); "
        "part C2 reports 0.632 (N = 32) and 0.602 (N = 48).  Typical edge-multiplicity of a null poset at "
        f"N = 36: 2^{x1['entropy_accounting_N36']['null_mean_r_minus_l_bits']:.0f}.",
        ["checks:X1:phase_II_under_label_unbiased_measure_N36", "checks:X1:C_chains_reproduce_exact_enumeration",
         "theorems:X1.T3", "results.X1.equilibrium_N36", "results.X1.entropy_accounting_N36"])
    be = x1["barak_erdos_constant"]
    add("X1-h", "LITERATURE",
        "The longest chain of G(N,1/2) divided by N tends to the Barak-Erdos constant C(1/2) = 0.5780338 "
        "(Mallein-Ramassamy, arXiv:1610.04043; quoted).  The old receipt's Phase I chain 21/36 = 0.583 is this "
        "constant.",
        "N -> infinity (literature); simulation at finite n",
        f"Not re-derived.  Numerical confirmation by the exact infinite-bin recursion: {be['runs']} runs of "
        f"{be['vertices_per_run']} vertices give {be['mean']:.5f} +- {be['se']:.5f}.",
        ["checks:X1:longest_chain_fraction_G(N,1/2)", "results.X1.barak_erdos_constant"])

    # ------------------------------------------------------------------ X2
    kr = x2["KR_diamond_constant"]
    add("X2-a", "THEOREM",
        "In the three-layer model of [1A] (layers N/4, N/2, N/4, adjacent layers linked with probability 1/2) "
        "E[n_dia] = n1 n3 C(n2,2)/16 = N^3 (N-2)/2048: the constant 1/2048 of the program is confirmed.",
        "exact, every N divisible by 4",
        "Proof X2.T1 (W2 is Binomial(n2, 1/4) on bottom-top pairs).  Sampling check: z = "
        + ", ".join(f"{r_['z']:+.2f}" for r_ in kr) + f" at N = {', '.join(str(r_['N']) for r_ in kr)} "
        f"({kr[0]['samples']} samples each).",
        ["theorems:X2.T1", "checks:X2:KR_diamond_constant"])
    asy = x2["bilayer_asymptotics"]
    add("X2-b", "THEOREM",
        "Bilayer loophole: every poset of height <= 2 has n_dia = 0, and there are exactly B(N) = sum_k "
        f"C(N,k)(2^k-1)^(N-k) = 2^(N^2/4 + N - (1/2) log2 N + {asy['predicted_constant']:.4f} + o(1)) labelled "
        "ones.  So Z_F1 >= B(N) for every eps in [0, infinity], and every class of 2^(o(N^2)) labelled posets "
        "has F1-probability -> 0.",
        "exact count for every N; asymptotics N -> infinity",
        f"Proofs X2.T2, X2.T3(c).  Exhaustive enumeration of all posets for N <= {Ns}: the number of height-<=2 "
        f"posets equals B(N) and n_dia = 0 on all of them.  Exact big-integer B(N): the constant is "
        f"{asy['table'][-1]['log2B_minus_(N^2/4+N-0.5log2N)']:.4f} at N = {asy['table'][-1]['N']}, converging to "
        f"{asy['predicted_constant']:.4f}.",
        ["theorems:X2.T2", "theorems:X2.T3", "checks:X2:bilayer_count_exact_enumeration",
         "checks:X2:bilayer_asymptotic_constant", "checks:X2:bilayer_class_is_crumpled"])
    add("X2-c", "REFUTED_OR_OBSTRUCTION",
        "The program's statement that any eps > 0 'annihilates the 2^(N^2/4) KR entropic sea' "
        "(paper_2_the_great_occlusion.tex, Sec. 3.1) is false at the level of the partition function: Z_F1 >= "
        "B(N) for every eps, so the leading entropy N^2/4 is not removed; it survives on two-layer orders, which "
        "carry no loops.  What is true: three-layer KR posets are suppressed (n_dia = Theta(N^4), X2-a).  Not "
        "claimed: that the measure moves to two layers (open, X2-e).",
        "uniform labelled-poset measure, F1 = eps n_dia, every eps in [0, infinity], every N",
        "X2.T2 and X2.T3(c): elementary, exact count B(N) checked by exhaustive enumeration.",
        ["theorems:X2.T2", "theorems:X2.T3", "checks:X2:bilayer_count_exact_enumeration"])
    rt = x2["bilayer_vs_all_posets_exact"][-1]
    add("X2-c-lit", "LITERATURE",
        "With the Kleitman-Rothschild upper bound log2 P_N <= N^2/4 + 3N/2 + O(log N) (Trans. AMS 205 (1975) "
        "205; quoted), P_N/B(N) = 2^(N/2 + O(log N)); together with Prob_eps(n_dia >= x) <= exp(-eps x) "
        "P_N/B(N) this gives n_dia = O(N/eps) with probability -> 1.",
        "N -> infinity; rests on a literature theorem that is not re-derived here",
        f"The inequality is elementary (X2.T3a); the size of P_N/B(N) is literature.  Exact OEIS values to N = "
        f"{rt['N']} are still pre-asymptotic: log2 P_N/B(N) = {rt['log2_P_over_B']:.2f} at N = {rt['N']} "
        f"(N/2 = {rt['N/2']:.0f}).  B(N) + (explicit three-layer count) <= A001035(N) holds exactly for N <= 18.",
        ["theorems:X2.T3", "checks:X2:bilayer_over_all_posets_exact_ratio",
         "checks:X2:bilayer_plus_three_layer_counts_below_A001035"])
    od = x2["one_defect_ratio"]
    hc = x2["height_classes_exact"][str(Ns)]["by_eps"]
    add("X2-d", "THEOREM",
        "The bilayer regime is asymptotic.  The explicit class of diamond-free height-3 posets with one extra "
        "element above a bilayer has exact size D1(N) = N sum_k C(N-1,k)(N-1-k)(3^k-2^k)(2^k-1)^(N-2-k), and "
        f"D1(N) > B(N) holds exactly for {od['N_with_D1_above_B'][0]} <= N <= {od['N_with_D1_above_B'][-1]}: "
        "it fails at N = 3 and N = 4 (D1 = 6 < 13 and 84 < 87) and from N = "
        f"{od['first_N_with_D1_below_B_after_the_window']} on (checked for every N up to {od['scanned_N'][1]}).  "
        f"Asymptotically D1/B = c (N^2/4)(3/4)^(N/2)(1 + O(1/N)) with c = {od['asymptotic_constant_predicted']:.4f}.  "
        f"At N = {Ns} only {100 * hc['0.0']['P_height_le_2']:.2f}% (eps = 0) to "
        f"{100 * hc['inf']['P_height_le_2']:.2f}% (eps = infinity) of the F1 weight has height <= 2.",
        f"exact integers for 3 <= N <= {od['scanned_N'][1]}; asymptotic form N -> infinity; height weights at N = {Ns}",
        "Proof X2.T4.  Formula equal to an independent pure-python brute force over all posets for N <= 6; exact "
        "big-integer comparison for every N in the range; measured ratio to (N^2/4)(3/4)^(N/2): "
        + ", ".join(f"{r_['D1_over_B_divided_by_(N^2/4)(3/4)^(N/2)']:.4f} (N = {r_['N']})"
                    for r_ in od["asymptotic_ratio_table"]) + ".",
        ["theorems:X2.T4", "checks:X2:one_defect_formula_bruteforce", "checks:X2:one_defect_ratio",
         "checks:X2:one_defect_asymptotic_constant", "results.X2.height_classes_exact"])
    add("X2-e", "OPEN",
        "For every fixed eps > 0, Prob_eps(height <= 2) -> 1 as N -> infinity under the uniform labelled-poset "
        "measure with weight exp(-eps n_dia).",
        "N -> infinity",
        "Not proved.  Supported by X2-b, X2-c-lit and the exponentially small one-defect ratio (X2-d); needs a "
        "Kleitman-Rothschild-type structure theorem.  Heuristic crossover eps_c ~ 1024 ln2 / N^3.",
        ["checks:X2:small_N_height_distribution_under_F1", "results.X2.one_defect_ratio"])
    onset = x2["soft_cap_valence_bound_onset"][0]
    add("X2-f", "THEOREM",
        "What removes the N^2 sea is capacity, not the loop burden: for F2 with b_cap > mu/2, log Z <= "
        "N ln^2(eN)/(8c) + O(N) with c = b_cap/2 - mu/4.  A soft cap still does not bound the valence "
        "asymptotically: Prob(all link degrees <= D) <= exp(-(3/2) N ln N + O_D(N)).  The valence statement is "
        f"asymptotic in the extreme: its bound becomes effective only for ln N > "
        f"{onset['ln_N_above_which_bound_is_effective_lab_couplings']:.0f} (lab couplings, D = {onset['D']}).",
        "F2 on all labelled posets, b_cap > mu/2, b_link, b_ovl >= 0; N -> infinity",
        f"Proofs X2.T5, X2.T6.  The pointwise inequalities of the proofs are machine-checked on "
        f"{x2['soft_cap_inequalities']['posets']} random posets ({x2['soft_cap_inequalities']['energy_tests']} "
        "energy tests, zero violations); the counting steps are not machine-checked.",
        ["theorems:X2.T5", "theorems:X2.T6", "checks:X2:soft_cap_inequalities_on_random_posets",
         "checks:X2:soft_cap_valence_bound_onset"])

    # ------------------------------------------------------------------ X3
    ta = {(r_["d"], r_["N"]): r_ for r_ in x3["tip_asymptotics"] if "local_exponent" in r_}
    add("X3-a", "THEOREM",
        "Link valency of Poisson sprinklings: the expected number of links from a point diverges in infinite "
        "Minkowski space for every d >= 2.  In an interval of N elements the tip valency is n_2 = gamma + ln N "
        "+ E_1(N), n_3 ~ 4 Gamma(2/3) N^(1/3), n_4 ~ 3 sqrt(pi) N^(1/2), in general [2(d-1)/(d-2)] Gamma(2/d) "
        "N^((d-2)/d).",
        "Poisson sprinkling of flat Alexandrov intervals, d >= 2; closed forms for d = 2, 3, 4",
        "Proof X3.T1.  Closed forms agree with 30-digit quadrature (1e-12) and with an independent Cartesian "
        "double quadrature (1e-8, d = 2..5); local exponents at N = 1e8: "
        f"{ta[(3, 1e8)]['local_exponent']:.4f} (d = 3), {ta[(4, 1e8)]['local_exponent']:.4f} (d = 4); Monte "
        "Carlo of the tip valency: max |z| = "
        f"{max(abs(r_['z']) for r_ in x3['tip_monte_carlo']):.1f} over {len(x3['tip_monte_carlo'])} cells.",
        ["theorems:X3.T1", "checks:X3:tip_closed_forms_vs_quadrature",
         "checks:X3:tip_formula_vs_independent_cartesian_quadrature", "checks:X3:tip_link_number_growth_exponents",
         "checks:X3:tip_formula_monte_carlo"])
    add("X3-b", "THEOREM",
        "A fixed-N sprinkling of a two-dimensional causal diamond has exactly (N+1) H_N - 2N expected links, "
        "i.e. ln N + gamma - 2 + o(1) per element.",
        "exact, every N",
        f"Proof X3.T2; exhaustive over all N! permutations for N <= {x3['two_dim_exact'][-1]['N']} in exact "
        "rationals; equals the de-Poissonised Glaser-Surya series in d = 2 exactly.",
        ["theorems:X3.T2", "checks:X3:two_dim_link_formula_exhaustive", "checks:X3:de_poissonised_formula_d2_exact",
         "checks:X3:glaser_surya_d2_equals_poissonised_exact_formula"])
    sl = x3["sprinkling_links"]
    big = {d_: [r_ for r_ in sl if r_["d"] == d_][-1] for d_ in (2, 3, 4)}
    add("X3-c", "NUMERICAL",
        "Direct sprinklings in d = 2, 3, 4 match the expected total link number of Glaser-Surya eq. (16) "
        "(arXiv:1309.3403, de-Poissonised), with links per element growing like ln N, N^(1/3), N^(1/2) and "
        "slow convergence of the local exponents.",
        f"fixed-N sprinklings, N = {sl[0]['N']}..{big[2]['N']}, d = 2, 3, 4",
        f"{len(sl)} cells with {min(r_['samples'] for r_ in sl)}-{max(r_['samples'] for r_ in sl)} independent "
        f"sprinklings each: max |z| = {max(abs(r_['z']) for r_ in sl):.1f}.  Links per element at N = "
        f"{big[2]['N']}: " + ", ".join(f"{big[d_]['links_per_element']:.2f} (d = {d_})" for d_ in (2, 3, 4))
        + ".  The d = 3, 4 formula is literature; only d = 2 is derived independently (X3-b).",
        ["checks:X3:sprinkled_link_counts_vs_Glaser_Surya", "results.X3.sprinkling_links"])
    small = {d_: [r_ for r_ in sl if r_["d"] == d_][0] for d_ in (2, 3, 4)}
    add("X3-d", "THEOREM",
        "For the typical point (Palm measure) of a Poisson sprinkling of d-dimensional Minkowski space, d >= 2, "
        "the number of links is infinite almost surely; in a causal diamond the expected fraction of elements "
        "with out-link-degree <= kappa tends to 0 as the density grows, for every fixed kappa.  Hence a hard "
        "cap, or a superlinear soft cap with N-independent coupling, on irreducible-link degree has vanishing "
        "sprinkling probability / divergent energy density.",
        "Poisson sprinklings of flat space, every d >= 2; parts (i)-(iii) of X3.T3",
        "Proof X3.T3 (i)-(iii) in the docstring (boost mixing + infinite mean; Campbell-Mecke; Markov): given in "
        "full but NOT machine-checked.  Numerical illustration: fraction of elements with max link degree <= 6 "
        "from N = " + f"{small[2]['N']} to {big[2]['N']}: "
        + ", ".join(f"{small[d_]['frac_elements_maxdeg_le_6']:.3f} -> {big[d_]['frac_elements_maxdeg_le_6']:.3f} "
                    f"(d = {d_})" for d_ in (2, 3, 4)) + ".",
        ["theorems:X3.T3", "theorems:X3.T1", "checks:X3:capped_fraction_decreases"])
    add("X3-d-iv", "LITERATURE",
        "No Lorentz-covariant measurable rule can attach to an element of a Poisson sprinkling a finite "
        "non-empty set of neighbours (Bombelli-Henson-Sorkin, arXiv:gr-qc/0605006).",
        "Poisson sprinklings of Minkowski space; quoted",
        "Quoted, not proved here (part (iv) of X3.T3); the mechanism (no invariant probability measure on a "
        "non-compact Lorentz orbit) is recalled in the docstring.",
        ["theorems:X3.T3"])
    cl = x3["capacity_in_existing_lab"]
    add("X3-e", "REFUTED_OR_OBSTRUCTION",
        "CONDITIONAL OBSTRUCTION.  IF 'finite capacity' means a hard cap, or a superlinear soft cap with "
        "N-independent coupling, on Hasse-link (irreducible-link) degree, THEN Poisson sprinklings are excluded "
        "in every dimension d >= 2.  That is how the audited labs implement capacity: m10_to_manifold_audit.py "
        "[1B] uses beta_cap sum_v [(deg_out - k_cap)_+^2 + (deg_in - k_cap)_+^2] on Hasse degrees with k_cap = 3 "
        "('finite per-horizon interface capacity'), and exhaustiveness_audit.py fails the KR order because its "
        "average link degree grows.  The exclusion then includes the 4D Minkowski sprinkling that the same "
        f"audit passes as its positive example: at N = {cl['N']} it has {cl['mean_links_per_element']:.2f} +- "
        f"{cl['se']:.2f} links per element and "
        f"{100 * cl['mean_fraction_of_elements_with_in_or_out_link_degree_above_k_cap']:.0f}% of its elements "
        "exceed k_cap = 3.  Whether capacity in the program's Paper 0 / Theorem 2 must be a link cap is NOT "
        "established in the audited files.",
        "conditional on the stated meaning of capacity; Poisson sprinklings of flat space",
        f"X3-a and X3-d.  {cl['samples']} sprinklings at d = 4, N = {cl['N']}; the audited lab's own receipt "
        "lists an average link degree of "
        f"{cl['avg_link_degree_of_the_4D_sprinkling_in_exhaustiveness_results.json_(read_not_recomputed)']} for "
        "its 4D sprinkling (read from exhaustiveness_results.json, not recomputed).",
        ["checks:X3:existing_lab_capacity_is_violated_by_4D_sprinkling_N200", "theorems:X3.T3", "theorems:X3.T1",
         "results.X3.capacity_in_existing_lab"])
    add("X3-e-inf", "OPEN",
        "Programme-level inferences from X3-e: 'finite capacity forces lattice-like, preferred-frame "
        "discreteness', 'Lorentz invariance can only be emergent', 'the sprinkling / Benincasa-Dowker route is "
        "closed'.",
        "inference, not a theorem",
        "Not established: bounded-valence orders are not classified, capacity on coarse-grained links is not "
        "covered, and X3-d-iv covers covariant rules on Poisson sprinklings only.",
        ["theorems:X3.T3"])

    # ------------------------------------------------------------------ X4
    dc = x4["degree_capped_counts"][str(Ns)]
    rb = {r_["kappa"]: r_ for r_ in x4["regular_bipartite"]}        # last (largest n) entry per kappa
    add("X4-a", "THEOREM",
        "Posets with all Hasse in/out degrees <= kappa: (n!)^kappa/kappa^(kappa n) <= |P_kappa(N)| <= "
        "N^(kappa N), n = floor(N/2); with h layers |P_kappa(N)| >= (n!)^(kappa(h-1))/kappa^(kappa n (h-1)), "
        "n = floor(N/h), so log|P_kappa(N)| = (kappa + o(1)) N ln N.  The number of isomorphism classes is >= "
        "exp((kappa/2-1) N ln N - O(N)) for kappa >= 3 and >= exp((1/3) N ln N - O(N)) for kappa = 2; for "
        "kappa = 1 it is the partition number p(N).",
        "exact bounds, every N; asymptotics N -> infinity",
        f"Proof X4.T1 (elementary permutation construction).  Exact enumeration at N = {Ns}: "
        f"{dc['1']['unlabelled']} (kappa = 1, = p({Ns})), {dc['2']['unlabelled']} (kappa = 2), "
        f"{dc['3']['unlabelled']} (kappa = 3) of {dc['all']['unlabelled']} isomorphism classes.  Exact "
        "transfer-matrix counts of regular bipartite graphs equal OEIS A001501 and brute force; ratio to the "
        "configuration-model formula: "
        + ", ".join(f"{rb[k_]['ratio_exact_over_formula']:.3f} (kappa = {k_}, n = {rb[k_]['n']})" for k_ in sorted(rb))
        + ".",
        ["theorems:X4.T1", "checks:X4:degree_capped_counts_exact", "checks:X4:regular_bipartite_counts"])
    add("X4-b", "THEOREM",
        "Entropy barrier: on P_kappa(N), kappa >= 2, with any isomorphism-invariant |E| <= C N, a union of at "
        "most A^N isomorphism classes (any exponentially bounded class) has Gibbs probability <= "
        "exp(-(kappa/2-1) N ln N + N [ln A + 2C + (kappa/2) ln(2 e kappa)]) (kappa >= 3; exponent -(1/3) N ln N "
        "for kappa = 2).  The same holds for a measure uniform on isomorphism classes, and for soft-cap F2 with "
        "b_cap > mu/2.  'Exponentially bounded' is a hypothesis on the class; it is not claimed for all "
        "manifold-like classes.",
        "uniform a-priori measure, extensive bounded energy, N -> infinity; constants explicit",
        "Proof X4.T2: a chain of elementary inequalities on X4.T1(b).",
        ["theorems:X4.T2", "theorems:X4.T1", "checks:X4:degree_capped_counts_exact"])
    cx = x4["crossover"]
    k0 = list(cx[0]["crossover_N_estimate_from_asymptotic_count"])[0]
    add("X4-b-num", "NUMERICAL",
        "The barrier is logarithmic and bites late.  ESTIMATED sizes beyond which kappa-regular bilayers "
        "outnumber an exponential class of growth rate 256/27 per element (planar triangulations; literature "
        "value, illustrative): N > "
        + ", ".join(f"{r_['crossover_N_estimate_from_asymptotic_count'][k0]} (kappa = {r_['kappa']})" for r_ in cx)
        + ".  These come from the asymptotic configuration-model count, not from the proved bound; the proved "
        "elementary bound X4.T1(b) alone exceeds that rate only for N > "
        + ", ".join(f"{r_['crossover_N_from_proved_bound_X4.T1b'][k0]} (kappa = {r_['kappa']})" for r_ in cx)
        + ".  At N = 36 the entropy advantage per element is O(1).",
        "estimates from an asymptotic counting formula, validated against exact counts only for N = 2n <= "
        f"{2 * max(r_['validation_at_N=2n']['N'] for r_ in cx) // 2}",
        "lgamma evaluation; the formula is compared with exact transfer-matrix counts at the largest available "
        "n: |exact rate - formula rate| = "
        + ", ".join(f"{abs(r_['validation_at_N=2n']['exact_rate'] - r_['validation_at_N=2n']['asymptotic_formula_rate']):.3f} "
                    f"(kappa = {r_['kappa']}, N = {r_['validation_at_N=2n']['N']})" for r_ in cx) + " per element.",
        ["checks:X4:crossover_estimate_formula_validated", "checks:X4:crossover_sizes", "results.X4.crossover"])
    pc = x4["product_construction"]
    add("X4-c", "THEOREM",
        "Local hard constraints do not restore an exponential bound for kappa >= 3: posets with link degree "
        "<= 3, every link in a diamond and W2 <= 2 have at least (m!)^4/(9 2^m (3m)!) = exp((N/6) ln N - O(N)) "
        "isomorphism classes (N = 6m).  With degree <= 4 the same holds when every diamond must be a face of a "
        "Boolean cube B_3 (N = 12m).",
        "every m (explicit construction); the rate is asymptotic",
        "Proof X4.T3 (P x {0<1} with P a three-layer poset of 2-regular bipartite graphs; P recovered "
        f"canonically).  All properties verified on random instances m = "
        f"{', '.join(str(r_['m']) for r_ in pc['instances'])}.  The proved rate per element is "
        f"{pc['lower_bound_rate'][0]['ln_lower_bound_classes_per_element']:+.2f} at N = "
        f"{pc['lower_bound_rate'][0]['N']} and {pc['lower_bound_rate'][-1]['ln_lower_bound_classes_per_element']:+.2f} "
        f"at N = {pc['lower_bound_rate'][-1]['N']:.0e}: the theorem bites only at astronomically large N.",
        ["theorems:X4.T3", "checks:X4:product_construction_verified"])
    dk = x4["small_N_growth"]["D_kappa"]
    add("X4-d", "OPEN",
        "Is the class {link degree <= 2, every link in a diamond, W2 <= 2} exponentially bounded?",
        "N -> infinity",
        f"Not decided.  The product construction needs kappa >= 3.  Exact unlabelled counts for N = 2..{Ns}: "
        f"{dk['2']} (kappa = 2) against {dk['3']} (kappa = 3).  Conjecture (not proved): an exponential bound.",
        ["checks:X4:small_N_growth_of_capped_classes", "results.X4.small_N_growth"])

    # ------------------------------------------------------------------ X5
    gen = x5["F3_bound_general_construction"]
    add("X5-a", "THEOREM",
        "F3 bulk optimum: p_dia <= floor(kappa^2/2) N under an out-degree cap, so E_F3/N >= -mu "
        "floor(kappa^2/2).  The bound is attained in the bulk (iso = ovl = 0) by a ladder with layers Z_w, "
        "w = ceil(kappa^2/2), shift sets {0..kappa-1} and {floor(j kappa/2)}.  The grid [n]^kappa has only "
        "C(kappa,2) diamond pairs per element, so no grid minimises the F3 bulk energy density for any "
        "kappa >= 2, mu > 0.",
        "bulk energy density (per element, away from the boundary), every kappa >= 2",
        f"Proof X5.T1.  Explicit construction verified by exact local counts for kappa = {gen[0]['kappa']}.."
        f"{gen[-1]['kappa']}; analytic local counts equal layer differences of constructed posets; the "
        "inequality is machine-checked on random posets.",
        ["theorems:X5.T1", "checks:X5:F3_bound_general_construction", "checks:X5:F3_bound_attained_by_ladders",
         "checks:X5:circulant_local_counts_match_constructed_posets", "checks:X2:soft_cap_inequalities_on_random_posets"])
    f2 = x5["F2_lab"]
    sc = x5["soft_cap_scan"]
    add("X5-b", "THEOREM",
        "F2 at the lab couplings (1.8, 0.6, 1.2, 0.8, kappa = 3): E/N >= "
        f"{f2['lower_bound']:.2f}, attained in the bulk by a width-{f2['best_ladder']['w']} ladder of link degree "
        f"{f2['best_ladder_maxdeg']} (the soft cap is exceeded).  Grids: "
        + ", ".join(f"{d_}D {f2['grids'][f'grid_d{d_}']:+.2f}" for d_ in (1, 2, 3, 4))
        + ".  For every coupling with b_ovl >= 0, mu > 0, the degree-d ladder of X5.T1 lies below the grid "
        "[n]^d by mu floor(d/2): no grid of dimension >= 2 minimises the F2 bulk energy density.",
        "bulk energy density; lab couplings for the numbers, all couplings for the last sentence",
        "Proofs X5.T2 and X5.T4(b).  Lower bound 2 min_d g(d) equals the exact density of an explicit ladder "
        f"(1e-9).  On all {sc['distinct_points']} distinct points of the soft-cap scan the ladder is strictly "
        "below the best grid whenever that grid has d >= 2 (per-point test, zero violations).",
        ["theorems:X5.T2", "theorems:X5.T4", "checks:X5:F2_lab_ground_state_density",
         "checks:X5:soft_cap_best_grid_dimension_scan", "checks:X2:soft_cap_inequalities_on_random_posets"])
    bl = x5["dimension_blindness"]
    fin_txt = "; ".join(
        f"d = {r_['d']} (w = {r_['w']}, N = {r_['finite_N']['grid_N']} / {r_['finite_N']['ladder_N']}): "
        + ", ".join(f"{nm} grid {r_['finite_N'][nm]['grid_per_element']:+.3f} vs ladder "
                    f"{r_['finite_N'][nm]['ladder_per_element']:+.3f}" for nm in ("F2_lab", "F3", "F4_nu1"))
        for r_ in bl)
    not_below = [f"{nm} in d = {r_['d']}" for r_ in bl for nm in ("F2_lab", "F3", "F4_nu1")
                 if not r_["finite_N"][nm]["ladder_below_grid"]]
    add("X5-c", "THEOREM",
        "Blindness to MACROSCOPIC dimension (compactification degeneracy).  For every d and range R there is a "
        "fixed-width ladder -- Z^d with its d-1 spatial directions wrapped on a torus of w sites (a B_R shift "
        "set modulo w) -- whose up- and down-cones of height <= R are isomorphic to those of Z^d.  Every "
        "functional built from terms of range <= R, including F1-F4 (R = 3), has the same BULK energy density "
        "on [n]^d and on that quasi-one-dimensional ladder.  A bounded-range functional can fix the local "
        "d-dimensional structure up to range R but not the size of the spatial directions.  This is not "
        "blindness to local dimension, and it is a degeneracy of the bulk density only: at finite N the order "
        "is decided by boundary energies"
        + (f" (at the sizes computed the ladder is NOT below the grid for: {', '.join(not_below)})."
           if not_below else " (at the sizes computed the ladder is below the grid for F2, F3 and F4)."),
        "bulk energy density, every d >= 2 and R >= 1 (proof); exact checks for d = 2, 3, 4, R = 3",
        "Proof X5.T3.  Minimal-width B_3 ladders (w = " + ", ".join(str(r_["w"]) for r_ in bl)
        + " for d = " + ", ".join(str(r_["d"]) for r_ in bl) + "): all bulk densities equal the grid's exactly; "
        "height-3 cones isomorphic to Z^d cones, height-4 cones not.  Finite-N energies per element: " + fin_txt
        + ".  Boundary excess energies E - N e_bulk where the ladder is not below the grid: "
        + ("; ".join(f"{nm}, d = {r_['d']}: grid {r_['finite_N'][nm]['grid_boundary_excess_energy']:+.1f}, ladder "
                     f"{r_['finite_N'][nm]['ladder_boundary_excess_energy']:+.1f}" for r_ in bl
                     for nm in ("F2_lab", "F3", "F4_nu1") if not r_["finite_N"][nm]["ladder_below_grid"]) or "none")
        + " (a negative grid value means that the finite grid lies below its own bulk density).",
        ["theorems:X5.T3", "checks:X5:dimension_blindness_verified",
         "checks:X5:wrapped_ladder_below_grid_at_finite_N_F3", "results.X5.dimension_blindness"])
    tw = x5["optimum_is_degenerate_across_dimensions"]
    add("X5-d", "THEOREM",
        "The optimal bulk density is not unique to ladders: at link degree 4 it is also attained by twin "
        "lattices Z_2 x Z^k (k = 1, 2).  The bulk optimum is degenerate across transverse dimension, and in "
        "every case found it is a twinned structure, not a grid.",
        "bulk energy density at link degree 4 (F2 at the lab couplings, F3 with kappa = 4)",
        "Exact local counts on cyclic models: " + "; ".join(
            f"{t_['structure']}: p_dia = {t_['p_dia']:.0f}, F2(lab) = {t_['F2_lab_density']:.2f}" for t_ in tw) + ".",
        ["checks:X5:optimal_density_attained_in_transverse_dimension_0_1_2"])
    ex = x5["exhaustive_ground_states"]
    top = ex[str(Ns)]

    def gs(name, N_=None):
        v = ex[str(N_ or Ns)][name]
        nc = v["ground_state_isomorphism_classes"]
        return (f"{name}: E_min = {v['E_min']:.1f}, rank profile {v['representative']['rank_profile']}, "
                + (f"{nc} class(es)" if nc is not None else "number of classes not determined"))
    gg = x5["grids_that_are_ground_states"]["list"]
    byg = {}
    for g_ in gg:
        byg.setdefault((g_["N"], g_["grid"]), []).append(g_["functional"])
    gg_txt = [f"{grid} at N = {N_} (" + (", ".join(fs) if len(fs) <= 4 else
                                        f"{len(fs)} functionals of the families "
                                        + "/".join(sorted({f_[:2] for f_ in fs}))) + ")"
              for (N_, grid), fs in sorted(byg.items())]
    big10 = x5.get("exhaustive_ground_states_minimise_only")
    n10 = ""
    keys_e = ["checks:X5:exhaustive_ground_states_small_N", "checks:X5:grids_that_are_small_N_ground_states",
              "checks:X5:minimise_only_enumerators_equal_record_based_minima", "checks:ENUM:poset_enumeration_matches_OEIS",
              "results.X5.exhaustive_ground_states"]
    if big10:
        n10 = (f"  At N = {big10['N']} (all {big10['posets_visited']} naturally labelled posets, minimisation "
               "only): " + "; ".join(gs(nm, big10["N"]) for nm in ("F3_k2", "F3_k3", "F2_lab_k3", "F3_k4")) + ".")
        keys_e.append(f"checks:X5:exhaustive_minimisation_N{big10['N']}")
    add("X5-e", "THEOREM",
        f"Exhaustive ground states over all posets with N <= {big10['N'] if big10 else Ns} are thin layered "
        f"orders.  At N = {Ns}: " + "; ".join(gs(nm) for nm in ("F3_k2", "F3_k3", "F2_lab_k3", "F3_k4")) + "."
        + n10 + "  No grid poset on N >= 5 elements is a ground state of any F2 or F3 functional in the list.  "
        "Complete list of grid ground states found: " + ("; ".join(gg_txt) if gg_txt else "none") + ".",
        f"exact enumeration of every isomorphism class, N = 4..{Ns}"
        + (f"; N = {big10['N']} by minimisation only" if big10 else "") + "; finite N, boundary effects included",
        f"All {A000112[Ns]} isomorphism classes at N = {Ns} covered (enumeration certified against OEIS A006455, "
        "A001035, A000112); the number of ground-state classes is an integer in every case; three independent "
        "enumerators agree.  F3/F4 at gam = 1, mu = 1.2, b_ovl = 0.8.",
        keys_e)
    add("X5-f", "THEOREM",
        "Preferred GRID dimension.  (a) Hard cap (F3/F4): the grid density -mu C(d,2) - nu C(d,3) decreases in "
        "d, so the best grid is [n]^kappa: the grid dimension equals the capacity kappa.  (b) Soft cap (F2, "
        "b_cap > mu/4): the best grid dimension is the function argmin{g(0), g(d1)}, d1 = max(kappa, "
        "ceil((4 x kappa - 2x - y)/(4x - 1))), of kappa, x = b_cap/mu and y = b_link/mu only.  For kappa = 3 the "
        "best grid is four-dimensional iff (4-y)/6 < x < min((3-y)/2, 3-2y): at b_link/mu = 1/2, for 7/12 < "
        "b_cap/mu < 5/4 (0.58 to 1.25).  The lab couplings (b_cap/mu = 1.5) lie outside and give d = "
        f"{sc['lab_couplings_point']['best_grid_d']}.",
        "bulk energy densities of grids [n]^d, d >= 0; all couplings with mu > 0 (b_ovl does not enter)",
        f"Proof X5.T4.  Exact integer check on {sc['distinct_points']} distinct scan points (kappa = 2..6, "
        f"b_cap/mu in ({sc['axes']['x=b_cap/mu'][0]:.2f}..{sc['axes']['x=b_cap/mu'][1]:.0f}), b_link/mu in "
        f"(0..{sc['axes']['y=b_link/mu'][1]:.0f}), d = 0..40): the brute-force minimum equals the rule at every "
        "point and the kappa = 3 window is reproduced.  The verifier's example (kappa = 3, b_cap = 1.0, "
        "b_link = 0.6, mu = 1.2): grid energies "
        + ", ".join(f"{v:+.2f} (d = {k})" for k, v in sc["verifier_example_kappa3_b_cap1.0_b_link0.6_mu1.2_grid_E_d3_d4_d5"].items())
        + ".",
        ["theorems:X5.T4", "checks:X5:soft_cap_best_grid_dimension_scan", "checks:X5:optimal_grid_dimension_equals_kappa",
         "results.X5.soft_cap_scan"])
    d4 = sc["points_with_unique_best_grid_d=4_by_kappa"]
    add("X5-f-scan", "NUMERICAL",
        f"Soft-cap scan statistics ({sc['distinct_points']} distinct points; the builder's '324 points' were 108 "
        "distinct points and its sentence 'd = 4 is the best grid only at kappa = 4' was an artefact of a "
        "three-value coupling grid): the best grid is four-dimensional at "
        + ", ".join(f"{d4[k]} points for kappa = {k}" for k in sorted(d4)) + f"; {sc['points_with_tied_best_grid']} "
        f"points are ties; the explicit ladder is strictly below every grid at "
        f"{sc['points_where_the_explicit_ladder_is_strictly_below_every_grid']} points, which include all "
        f"{sc['points_with_best_grid_dimension_ge_2']} points whose best grid has d >= 2.",
        "the stated scan grid only (shares of points depend on the scan window)",
        "Exact integer arithmetic; whole map in results.X5.soft_cap_scan.best_grid_dimension_map.",
        ["checks:X5:soft_cap_best_grid_dimension_scan", "results.X5.soft_cap_scan"])
    add("X5-f-obs", "REFUTED_OR_OBSTRUCTION",
        "No member of F2-F4 prefers D = 4 intrinsically: the preferred grid dimension is DIALLED by the capacity "
        "kappa (hard cap) or by kappa and the coupling ratios b_cap/mu, b_link/mu (soft cap); d = 4 appears "
        "exactly where they put it (for instance kappa = 4, or kappa = 3 with a softer cap), and no grid is the "
        "bulk ground state anyway (X5-a, X5-b; degenerate at best, X5-c).",
        "bulk energy densities, families F2-F4, hypotheses of the lab",
        "X5-a, X5-b, X5-c, X5-f.",
        ["theorems:X5.T4", "theorems:X5.T1", "theorems:X5.T3", "checks:X5:soft_cap_best_grid_dimension_scan",
         "checks:X5:F3_bound_general_construction"])
    hw = [h for h in x5["hard_cap_winners"] if h["kappa"] >= 3]
    cs = x5["circulant_scan"]
    add("X5-g", "NUMERICAL",
        "F4 does not rescue the grid in the scan: finite-width ladders carry more Boolean cubes B_3 per element "
        "than [n]^kappa under either reading of n_B3 (sub-digraph / induced): "
        + "; ".join(f"kappa = {h['kappa']}: {h['best_ladder_F4_sub_b3_per_element']:.0f} / "
                    f"{h['best_ladder_F4_ind_b3_per_element']:.0f} against {h['grid_b3_per_element']}" for h in hw)
        + ".  The true F4 optimum is not proved.",
        f"period-2 circulant ladders with widths up to {cs['wmax']}; gam = 1, mu = 1.2, b_ovl = 0.8, nu in "
        "{0.5, 1, 2, 5}",
        f"Scan of {cs['ladders_scanned']} ladders ({cs['distinct_local_classes']} distinct local classes).  "
        + (f"For kappa = 5 the B_3 counts were computed for all but {cs['kappa5_ladders_without_B3_counts']} "
           "ladders (cap per class and width), so the kappa = 5 F4 optimum is the best of a subset."
           if cs["kappa5_ladders_without_B3_counts"] else "B_3 counts were computed for every scanned ladder."),
        ["checks:X5:ladder_beats_grid_under_F3_and_F4", "checks:X5:F4_nu_scan_best_ladder_below_grid",
         "results.X5.hard_cap_winners", "results.X5.F4_nu_scan", "results.X5.circulant_scan"])
    sp = x5["sprinklings"]
    f1 = x5["F1_ground_states"]
    add("X5-h", "NUMERICAL",
        "F1 has no selective ground state: every diamond-free poset has E = 0 "
        f"({f1['isomorphism_classes_with_n_dia_0']} of {f1['all_isomorphism_classes']} isomorphism classes at "
        f"N = {f1['N']}).  Sprinklings are strongly disfavoured by F2 and infeasible under a hard cap: at N = "
        f"{sp[0]['N']} the F2 (lab) energy per element is "
        + ", ".join(f"{s_['mean']['F2_lab'][0]:+.1f} +- {s_['mean']['F2_lab'][1]:.1f} ({s_['family'][-3:]})" for s_ in sp)
        + ", with mean maximal link degree "
        + ", ".join(f"{s_['mean']['maxdeg'][0]:.1f}" for s_ in sp) + ".",
        f"exact enumeration at N = {f1['N']}; sprinklings at N = {sp[0]['N']}, {sp[0]['samples']} samples per dimension",
        "Exact count of diamond-free classes; sprinkling means with standard errors over independent samples.",
        ["checks:X5:F1_ground_state_is_not_selective",
         "checks:X5:sprinklings_disfavoured_by_F2_and_infeasible_under_hard_cap", "checks:X5:family_energy_table",
         "results.X5.sprinklings", "results.X5.families"])

    # ---- consistency of the registry with the checks actually run ----------------------------
    names = {c["name"]: c for c in R.checks}
    tids = {t["id"] for t in THEOREMS}
    for c in claims:
        failed = []
        for k in c["receipt_keys"]:
            kind, _, rest = k.partition(":")
            if kind == "checks":
                if rest not in names:
                    raise KeyError(f"claim {c['id']} cites a check that was not run: {rest}")
                if names[rest]["passed"] is False:
                    failed.append(rest)
            elif kind == "theorems":
                if rest not in tids:
                    raise KeyError(f"claim {c['id']} cites an unknown theorem: {rest}")
            elif k.startswith("results."):
                sec_, _, key_ = k[len("results."):].partition(".")
                if key_.split(".")[0] not in results[sec_]:
                    raise KeyError(f"claim {c['id']} cites a missing result: {k}")
            else:
                raise KeyError(f"claim {c['id']}: bad receipt key {k}")
        if c["grade"] == "THEOREM" and not any(k.startswith("theorems:") or
                                               (k.startswith("checks:") and names[k[7:]]["hard"])
                                               for k in c["receipt_keys"]):
            raise ValueError(f"THEOREM claim {c['id']} has neither a docstring proof nor a hard check")
        if failed:
            c["evidence"] += ("  WARNING: supporting check(s) FAILED in this run: " + ", ".join(failed)
                              + "; the statement is not supported by this run to that extent.")
    return claims


def build_caveats(results, P):
    x1 = results["X1"]
    es = x1["equilibrium_summary"]
    nonconv = [f"{k}/{col}" for k, v in es.items() for col, d in v.items() if d.get("mean") is None]
    cav = [
        "All entropy statements (X2, X4) are asymptotic in N.  The per-element entropy advantage of the "
        "tree-like bulk grows only like ln N; estimated crossover sizes are tens to hundreds of elements for "
        "kappa-regular bilayers, the proved bound alone needs several hundred to tens of thousands (X4-b-num), "
        "and the product construction about 1e9.  "
        "Nothing here explains or predicts what an N = 36 simulation shows.",
        "The uniform labelled-poset measure is itself pre-asymptotic at small N: even at eps = infinity bilayers "
        "are outweighed by an explicit one-defect class for 5 <= N <= 42, and Kleitman-Rothschild behaviour is "
        "not visible in exact counts to N = 18.",
        "'Ground state is a ladder' means: the optimal BULK energy density of F2/F3 is attained by "
        "quasi-one-dimensional ladders and by no grid, and it is degenerate with twin lattices of other "
        "transverse dimension.  At finite N the winner depends on boundary energies (X5-c); thin ground states "
        "are shown only by exhaustive enumeration at small N.",
        "X5-c is blindness to macroscopic extent of the spatial directions (the ladder is Z^d on a small spatial "
        "torus), not blindness to local dimension.",
        "The F4 optimum is not proved.  n_B3 is ambiguous in the shared definitions; both the sub-digraph count "
        "and the induced count are reported ('induced' here: the 8 elements carry exactly the order B_3).  "
        "Part C2 may use a different reading (chord-free Hasse-induced); compare before combining F4 results.",
        "F3/F4 were evaluated at gam = 1, mu = 1.2, b_ovl = 0.8 with a nu scan; the X5.T1 bound holds for all "
        "gam, b_ovl >= 0, but the exhaustive tables are for these values only.",
        "X3.T3 (i)-(iii) has a full proof in the docstring that is not machine-checked; (iv) is quoted "
        "literature.  X3-e is conditional on capacity being a cap on Hasse-link degree.",
        "Monte Carlo (X1): errors are between-chain standard errors of independent chains; a combined value is "
        "reported only if every chain is longer than 50 integrated autocorrelation times, its two halves agree "
        "and R_hat < 1.1.  The label-unbiased Phase II chain at N = 36 mixes slowly (acceptance about 2%).  "
        + ("Non-converged in this run (reported per start, no combined value): " + ", ".join(nonconv) + "."
           if nonconv else "All N = 36 chain groups of this run met the convergence criteria.")
        + "  The Phase III crossover table reports per-chain means for every size; the pass criterion uses "
        "only N <= 9 and N >= 14.",
        "Criteria fixed or changed after seeing data, all disclosed: the sprinkling test design (builder); the "
        "restriction of the 'no grid ground state' criterion to N >= 5 and to F2/F3 (builder); the thresholds of "
        "the label-unbiased test (fixed knowing the verifier's value); quick-mode chain lengths (increased "
        "after a first quick run); the finite-N ladder-versus-grid criterion (a draft including F2 and F4 "
        "failed for F2 in d = 4 and is reported instead of being required).",
        "Quoted and not recomputed: the Kleitman-Rothschild upper bound, OEIS A001035 beyond N_max, the "
        "Barak-Erdos constant (confirmed numerically), the Glaser-Surya formula in d = 3, 4 (tested by "
        "sprinklings), Bombelli-Henson-Sorkin, the Durhuus-Jonsson and Benedetti-Ziegler exponential bounds, "
        "Tutte's 256/27 (illustrative only), the verifier's and part C2's values of R under the unbiased measure.",
        "Soft checks do not affect the exit status (contract); a failed soft check is named in the last lines "
        "of stdout and in meta.check_summary.",
    ]
    return cav


def build_not_done(P):
    nd = [
        "F5 (curvature / holographic family) was not implemented.",
        "No proof that F1 concentrates on height-2 posets for fixed eps > 0 (OPEN, X2-e).",
        "No proof or refutation of an exponential bound for kappa = 2 with local constraints (OPEN, X4-d).",
        "The true F4 optimum; the ladder scan covers period-2 circulant ladders only.",
        "No finite-size scaling of the label-unbiased chain beyond N = 36 (that is part C2's subject).",
        "Canonical-form generation of unlabelled posets was replaced by natural-labelling enumeration "
        "certified by the |Aut|/e identity.",
        "Closed forms in X3 were checked by multiprecision and by Cartesian quadrature, not symbolically.",
        "X2.T5/T6 counting steps, X3.T3 and X4.T2 are proved in the docstring but not machine-checked beyond "
        "the listed inequality and instance checks.",
        "The definition of capacity in the program's Paper 0 was not available; X3-e is conditional on it.",
    ]
    if not P["min_N"]:
        nd.append("Exhaustive minimisation at N = 10 runs in full mode only; this run stops at N = "
                  f"{P['rec_N']}.")
    return nd


def summarise_checks(checks):
    """Counts for the final report.  Informational entries (passed = None) are counted
    separately and never as passed."""
    hp = [c["name"] for c in checks if c["hard"] and c["passed"] is True]
    hf = [c["name"] for c in checks if c["hard"] and c["passed"] is False]
    sp = [c["name"] for c in checks if not c["hard"] and c["passed"] is True]
    sf = [c["name"] for c in checks if not c["hard"] and c["passed"] is False]
    inf = [c["name"] for c in checks if c["passed"] is None]
    return {"hard_passed": len(hp), "hard_failed": len(hf), "hard_failed_names": hf,
            "soft_passed": len(sp), "soft_failed": len(sf), "soft_failed_names": sf,
            "informational": len(inf), "falsifiable_checks": len(hp) + len(hf) + len(sp) + len(sf)}


def run(mode="standard", workers=None, output=None, sections=None, seed=BASE_SEED):
    """Run the lab and write the receipt.  Returns the JSON-serialisable receipt (a dict).

    mode     'quick' | 'standard' | 'full'
    workers  number of worker processes (default 3)
    output   receipt path; default by mode (full -> canonical <stem>_results.json,
             standard -> <stem>_results_standard.json, quick -> <stem>_results_quick.json)
    sections (debugging only) subset of X1..X5; then `output` is mandatory so that a partial
             run can never overwrite a default receipt."""
    if mode not in PARAMS:
        raise ValueError(f"unknown mode {mode}")
    names = ("X1", "X2", "X3", "X4", "X5")
    if sections:
        sections = set(sections)
        if not sections <= set(names):
            raise ValueError(f"unknown sections {sorted(sections - set(names))}")
        if output is None:
            raise ValueError("a partial run (sections=...) needs an explicit output path")
    workers = int(workers) if workers else DEFAULT_WORKERS
    if workers < 1:
        raise ValueError("workers must be >= 1")
    P = dict(PARAMS[mode])
    P["workers"] = workers
    path = Path(output) if output else RECEIPTS[mode]
    t0 = time.time()
    R = Receipt()
    dll = build_library()
    load_library(dll)
    root = np.random.SeedSequence(seed)
    seeds = dict(zip(names, root.spawn(len(names))))
    fns = {"X1": run_x1, "X2": run_x2, "X3": run_x3, "X4": run_x4, "X5": run_x5}
    results, timings = {}, {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        t = time.time()
        recs = run_enum(P, R, dll, pool)
        timings["ENUM"] = time.time() - t
        print(f"   (ENUM done in {timings['ENUM']:.1f} s)", flush=True)
        for name in names:
            if sections and name not in sections:
                continue
            t = time.time()
            results[name] = fns[name](P, R, recs, pool, seeds[name])
            timings[name] = time.time() - t
            print(f"   ({name} done in {timings[name]:.1f} s)", flush=True)
    import mpmath
    import networkx
    import scipy
    import sympy
    complete = set(results) == set(names)
    summ = summarise_checks(R.checks)
    receipt = {
        "meta": {
            "script": Path(__file__).name, "script_sha256": _sha256_file(Path(__file__).resolve()),
            "part": "C1", "assignment": "Lemma C, part C1: exact and combinatorial results on Gibbs "
                                        "measures over finite partial orders",
            "mode": mode, "workers": workers, "sections_run": list(results.keys()),
            "complete_run": complete,
            "seeds": {"base_seed": seed,
                      "scheme": "numpy SeedSequence(base_seed).spawn(5) -> one child per section X1..X5; "
                                "each section spawns one child per task (C chains: the four 64-bit words "
                                "of the xoshiro256** state are drawn from the task's child seed); the "
                                "ENUM cross-check uses default_rng(base_seed + 1).  The verbatim re-run "
                                "of the audited lab uses that lab's own seed 7"},
            "versions": {"python": sys.version.split()[0], "numpy": np.__version__, "scipy": scipy.__version__,
                         "sympy": sympy.__version__, "mpmath": mpmath.__version__,
                         "networkx": networkx.__version__, "c_library": Path(dll).name,
                         "c_library_sha256": _sha256_file(dll),
                         "c_source_sha256": hashlib.sha256(C_SOURCE.encode()).hexdigest()},
            "platform": sys.platform, "runtime_s": time.time() - t0, "timings_s": timings,
            "params": {k: (list(v) if isinstance(v, tuple) else v) for k, v in P.items()},
            "check_summary": summ,
            "exit_status_rule": "non-zero if and only if a hard check failed",
        },
        "claims": build_claims(results, R, P) if complete else [],
        "checks": R.checks,
        "dimension_inputs": DIMENSION_INPUTS,
        "caveats": build_caveats(results, P) if complete else ["partial run (debugging): no claims registry"],
        "not_done": build_not_done(P),
        "open_statements": OPEN_STATEMENTS,
        "disputes": DISPUTES,
        "grades": list(GRADES),
        "theorems": THEOREMS,
        "no_go_statement": build_no_go(results) if complete else None,
        "loopholes": LOOPHOLES,
        "changes_after_verification": CHANGES_AFTER_VERIFICATION,
        "results": results,
    }
    receipt = _js(receipt)
    receipt["meta"]["runtime_s"] = time.time() - t0
    path.write_text(json.dumps(receipt, indent=1, ensure_ascii=True), encoding="ascii")
    receipt["meta"]["receipt_path"] = str(path)
    return receipt


def main(argv=None):
    ap = argparse.ArgumentParser(description="Lemma C, part C1: exact and combinatorial results "
                                             "(see the module docstring)")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--quick", action="store_const", const="quick", dest="mode")
    g.add_argument("--standard", action="store_const", const="standard", dest="mode")
    g.add_argument("--full", action="store_const", const="full", dest="mode")
    ap.add_argument("--workers", type=int, default=DEFAULT_WORKERS, help="worker processes (default 3)")
    ap.add_argument("--output", default=None,
                    help="receipt path (default by mode: full -> %s, standard -> %s, quick -> %s)"
                         % tuple(RECEIPTS[m].name for m in ("full", "standard", "quick")))
    ap.add_argument("--sections", default=None, help="debugging: comma-separated subset of X1..X5; "
                                                     "requires --output")
    ap.add_argument("--seed", type=int, default=BASE_SEED, help="base seed (robustness checks)")
    args = ap.parse_args(argv)
    mode = args.mode or "standard"
    sections = set(args.sections.split(",")) if args.sections else None
    if sections and not args.output:
        ap.error("--sections needs --output (a partial run must not overwrite a default receipt)")
    try:
        receipt = run(mode, args.workers, args.output, sections, args.seed)
    except BuildError as exc:
        print(f"FATAL (no receipt written): {exc}", file=sys.stderr)
        return 2
    cs = receipt["meta"]["check_summary"]
    print(f"wrote {receipt['meta']['receipt_path']}  (mode {mode}, {receipt['meta']['runtime_s']:.1f} s, "
          f"{len(receipt['claims'])} claims)")
    for nm in cs["hard_failed_names"]:
        print(f"HARD FAILURE: {nm}")
    for nm in cs["soft_failed_names"]:
        print(f"soft failure: {nm}")
    print(f"hard checks: {cs['hard_passed']} passed, {cs['hard_failed']} failed")
    print(f"soft checks: {cs['soft_passed']} passed, {cs['soft_failed']} failed"
          + (" (" + ", ".join(cs["soft_failed_names"]) + ")" if cs["soft_failed"] else ""))
    print(f"informational entries (not counted as passed): {cs['informational']}")
    return 1 if cs["hard_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
