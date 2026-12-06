#!/usr/bin/env python
"""
lemma_a_spectral.py  --  Lemma A(2): Lorentzian continuation, Kallen-Lehmann
positivity and Ostrogradsky / Lee-Wick ghosts at the gravitational fixed point.

Part A3 of the "three open lemmas" audit.  Every statement is graded exactly one of

    THEOREM                 proved in this docstring and/or verified here by exact
                            (symbolic or rational) arithmetic or exhaustive enumeration
    NUMERICAL               reproducible numerics inside a stated model/truncation,
                            with the error estimate stated
    LITERATURE              quoted from a named source, NOT recomputed (how it was read
                            is stated)
    REFUTED_OR_OBSTRUCTION  a statement of the program or of the brief shown false, or
                            a genuine obstruction for a named object
    OPEN                    exact statement that remains unproven

SCOPE WARNING (read first).  All of N1(b) concerns ONE object: the naive RG-improved
BACKGROUND propagator D(p^2) := G_k|_(k^2=p^2)/p^2 of the single-metric Einstein-Hilbert
truncation (Litim regulator, harmonic gauge, D = 4), i.e. the beta functions of
critical_point_audit.frg_eh_betas.  Its branch points lie exactly on the locus Q = 0
where eta_N diverges, i.e. where the truncation is outside its domain of validity, so
their existence and type (not only their location) are truncation-artefact candidates.
The conclusion to draw is about that object, not about the theory.

CONVENTION (Euclidean; identical to Benedetti-Machado-Saueressig arXiv:0901.2984
eq. (4) and Codello-Percacci hep-th/0607128 eq. (1)):

    S = int d^4x sqrt(g) [ (1/(2 lam)) C^2 - (omega/(3 lam)) R^2
                           + (2 Lambda - R)/(16 pi G) ]            (+ theta/lam E)

    g_{mu nu} = delta_{mu nu} + h_{mu nu},
    S_2 = int d^4p/(2pi)^4  h(-p) . K(p) . h(p)   ( = (1/2) h (2K) h ),
    saturated propagator D = (2K)^{-1} on the P2 + P0s subspace.

==========================================================================
T1  (THEOREM; Stelle 1977/78 decomposition, re-derived and verified here)
==========================================================================
With theta = delta - p p / p^2, omega = p p / p^2 and the Barnes-Rivers
projectors P2, P1, P0s, P0w on symmetric rank-2 tensors in D = 4,

    int sqrt(g) C^2   |_(h^2)  =  h [ (1/2) p^4 P2 ] h
    int sqrt(g) R^2   |_(h^2)  =  h [   3   p^4 P0s ] h
    int sqrt(g) R     |_(h^2)  =  h [ -(1/4) p^2 (P2 - 2 P0s) ] h

hence (Lambda = 0, flat background)

    2K = P2  * p^2/(32 pi G) * (1 + p^2/m2^2)  -  P0s * p^2/(16 pi G) * (1 + p^2/m0^2),
    m2^2 = lam/(16 pi G),          m0^2 = lam/(32 pi G omega),

    D = 32 pi G [1/p^2 - 1/(p^2+m2^2)] P2  -  16 pi G [1/p^2 - 1/(p^2+m0^2)] P0s.

The residue of the massive spin-2 pole is exactly minus the residue of the
graviton pole for every value of the couplings.  So for real couplings either
(G>0, lam>0) the massive spin-2 state is a ghost, or (G>0, lam<0) it is a
tachyon (Euclidean pole at p^2 = -m2^2 > 0), or (G<0) the graviton itself has
negative residue.  No real choice gives two healthy non-tachyonic spin-2 poles.
In BMS variables u1 = -1/(16 pi G), u2 (R^2 coeff.), u3 (C^2 coeff.):
m2^2 = -u1/(2 u3),  m0^2 = u1/(6 u2).  (On Einstein backgrounds BMS determine
u3 = 1/(2 lam) + theta/lam only, i.e. the C^2 coefficient modulo the Euler term.)
Proof: the three quadratic forms are polynomial identities in (p, h), verified
below over QQ[p1..p4, h11..h44]; the rest is partial fractions.  QED.

==========================================================================
T2  (THEOREM; alternating residues)
==========================================================================
Let G(z) = 1/prod_{i=1}^n (z + a_i), a_1 < a_2 < ... < a_n real, n >= 2.  Then
    Res_{z=-a_i} G = 1/prod_{j != i} (a_j - a_i),
whose sign is (-1)^(i-1) because exactly i-1 of the factors are negative (the
ordering a_1 < ... < a_n is essential for this labelling).
Moreover sum_i Res_i = lim_{z->inf} z G(z) = 0.  More generally, for any real
polynomial P of degree n >= 2 with simple roots, sum_i 1/P'(z_i) = 0, and
non-real roots come in conjugate pairs with conjugate residues.  Hence 1/P is
never the Stieltjes transform of a positive measure: a local truncation whose
inverse propagator is a polynomial of degree >= 2 in p^2 has (a) a negative-
residue real pole, or (b) complex-conjugate (Lee-Wick) pole pairs, or (c)
higher-order poles.
Proof: partial fractions; P'(z) changes sign between consecutive simple real
roots; 1/P = O(z^-n) with n >= 2 kills the 1/z coefficient.  QED.

==========================================================================
T3  (THEOREM; Kallen-Lehmann / Stieltjes necessary conditions)
==========================================================================
Let G(z) = int_[0,inf) dmu(s)/(z+s) with mu >= 0 a (non-zero) positive measure
(a massless delta at s = 0 allowed), finite for z > 0.  Then for z > 0
 (a) (-1)^n G^(n)(z) = n! int dmu/(z+s)^(n+1) >= 0     (completely monotone);
 (b) d/dz [z G(z)] = int s dmu/(z+s)^2 >= 0, and z G(z) -> mu([0,inf)) in (0,inf];
 (c) Widder's hierarchy: W_k[G](z) := (-1)^(k-1) d^(2k-1)/dz^(2k-1) [z^k G(z)]
        = (2k-1)! int s^k dmu/(z+s)^(2k) >= 0  for all k >= 1  (k = 1 is (b));
 (d) G is analytic in C \\ (-inf,0] and Im G(z) * Im z <= 0 there (no complex
     poles, no complex branch points, no zeros off the cut);
 (e) G(z) -> 0 as z -> inf (dominated convergence: 1/(z+s) <= 1/(1+s) for z >= 1).
Proof: differentiate under the integral; monotone convergence for the limit;
Im 1/(z+s) = -Im z/|z+s|^2.  QED.
Note that (a) alone is strictly weaker than Stieltjes: 1/z - 1/(z+1) is
completely monotone ( = int_0^inf e^(-zt)(1-e^(-t)) dt ) but has a ghost pole.
The brief's wording "Stieltjes (completely monotone)" is therefore wrong.
Consequences:
 (i)  If z G(z) -> 0 as z -> inf (G decays faster than 1/p^2), then mu = 0:
      no positive spectral measure exists; with a signed rho, int rho = 0
      (superconvergence) forces rho to change sign.
 (ii) EXACT power law G = c z^(-1+eta/2), c > 0:  0 <= eta < 2 is necessary and
      sufficient, with rho(s) = (c/pi) sin(pi eta/2) s^(-1+eta/2) (eta = 0:
      delta(s)).  Proof: for 0 < b = 1 - eta/2 < 1 the Beta integral gives
      int_0^inf s^(-b)/(z+s) ds = z^(-b) B(1-b, b) = pi z^(-b)/sin(pi b);
      eta < 0 violates (b), eta >= 2 violates (e).  QED.
      ASYMPTOTIC scaling G ~ c z^(-1+eta/2) (z -> inf) of a Stieltjes function:
      0 <= eta < 2 is NECESSARY ((b) and (e)) but NOT sufficient; counterexample
      2/(z+1) - 1/(z+2) ~ 1/z (eta = 0) has a negative-residue pole at z = -2.
 (iii) At a non-Gaussian fixed point in D = 4, beta_g = (2 + eta_N) g = 0
      forces eta_N = -2 exactly (in D dimensions: eta_N = 2 - D).  eta_N :=
      d ln G_k / d ln k is the anomalous dimension of the BACKGROUND Newton
      coupling.  Under the naive identification k^2 = p^2,
      G(p^2) = G_k|_(k=p)/p^2 -> g*/p^4, which violates (b),(i),(ii).  This is
      an OBSTRUCTION for that object only: the fluctuation-graviton two-point
      function is governed by a different anomalous dimension
      eta_h = -d ln Z_h / d ln k (not fixed by scaling), the identification
      k = p is an ansatz, and the graviton propagator is gauge dependent, so
      positivity of rho_h is neither guaranteed nor by itself the physical
      unitarity statement (that concerns the S-matrix).

==========================================================================
T4  (THEOREM within the truncation; structure of the lab's D = 4 EH flow)
==========================================================================
For beta_g, beta_lam, eta_N of critical_point_audit.frg_eh_betas(., ., 4) and
w = 1 - 2 lam:
 (a) eta_N = g Ne/Q,  beta_g = Pg/Q,  beta_lam = Pl/Q  with the polynomials
     Q = 12 pi w^2 - g (6 - 5 w),  Ne = 20 w - 36 - 28 w^2,  Pg = g (2 Q + g Ne),
     Pl = -lam (2 Q - g Ne) + (g/(8 pi)) (100 g/3 + (240 pi + 280 g/3) w - 16 Q).
     The apparent pole at lam = 1/2 cancels: Q = 0 is the only singular locus.
 (b) Ne < 0 for every real w (discriminant 20^2 - 4*28*36 = -3632 < 0).  Hence
     eta_N < 0 at every point of the region {g > 0, Q > 0}.
 (c) A real solution of the flow is a C^1 curve inside {Q != 0}; it is connected,
     so the sign of Q is constant along it.  g = 0 is invariant (Pg has the
     factor g) and solutions are unique where Q != 0, so the sign of g is
     constant too.  Therefore every real trajectory that starts in {g > 0, Q > 0}
     (all trajectories emanating from the perturbative infrared, g -> 0+) has
     eta_N < 0 on its whole interval of existence, and d/dz [z D(z)] =
     eta_N G_k/(2 k^2) < 0 there for D = G_k|_(k=p)/p^2: T3(b) fails at every
     Euclidean momentum.  QED ((a) is verified symbolically below).
 (d) In the variables u = 1/g, r = lam/g (regular through a pole of g):
     du/dx = -(2 u Qt + Nt)/Qt,
     dr/dx = -4 r + [5 (72 pi u um + 10 u + 28 um)/(6 Qt) - 4]/(2 pi),
     um = u - 2 r, Qt = 12 pi um^2 - u - 10 r, Nt = 20 u um - 36 u^2 - 28 um^2.
     At a zero of u with r = r_c: g = C/(x_c - x)(1 + o(1)) with
     C = -(3 pi/7) (1 - 5/(24 pi r_c)).  (Verified symbolically below.)

==========================================================================
N1-N3, L1  (methods; all results are NUMERICAL / LITERATURE unless marked)
==========================================================================
N1 (a) G_k = G0/(1 + w G0 k^2), k^2 = p^2: exact partial fractions, Planck-mass pole with residue -G0.
   (b) Einstein-Hilbert flow of critical_point_audit.frg_eh_betas (D = 4), trajectories defined by infrared
       data and integrated IR -> UV.  Object: D(p^2) := G_k|_(k^2=p^2)/p^2 (ASSUMPTION: k = p).
       * Euclidean axis: sign of eta_N (T4); derivative signs from a Taylor-series solution of the flow in
         mpmath.  The "first complete-monotonicity-violating derivative order" is determined by a DENSE scan:
         every point of a uniform grid in x = ln k (step and range in the receipt) is tested up to a stated
         maximal order, the neighbourhood of the minimum is re-scanned on a finer grid, the result is
         re-evaluated at doubled working precision and with an independent algorithm (Taylor series of the
         non-desingularised beta functions + Stirling-number formula for z^n d^n/dz^n).  The reported order
         is an UPPER BOUND on the first violating order (a finer grid can only lower it); the lower bound is 2.
       * Complex momenta: the flow is an analytic ODE in t = ln k with the single singular locus Q = 0, so
         D is continued EXACTLY by integrating the same ODE along paths in the complex t plane
         (p^2 = -s - i0  <=>  t = (1/2) ln s - i pi/2).  Branch points are located by a Newton flow onto
         Q = 0; the principal-sheet test uses eight approach distances along the straight path from the
         Euclidean axis (square-root scaling ratio -> 2, |Q| decreasing); monodromy loops with a
         non-enclosing control loop; independently, a Mercer-Roberts analysis of real Taylor coefficients.
         The location is re-computed with other integration tolerances and other infrared starting scales
         (error estimate of the quoted digits).  Complex critical exponents theta imply (linearised flow,
         asymptotic derivation, not a theorem) a log-periodic tower of branch points with spacing
         Delta t = -2 pi i/conj(theta) and an arc-continued density that changes sign every pi/Im(theta)
         in ln k.  Complex exponents are themselves truncation dependent (real in arXiv:0901.2984 eq. (13)).
       * Negative real axis: pole of the continuation along the negative axis from the infrared, by two
         ODE formulations (blow-up fit; regular (u, r) system of T4(d) from three rotation radii) and the
         closed formula of T4(d).  This sheet is not canonical.
       * Schlessinger point method (multi-point Pade) on Euclidean data, working precision scaled with the
         number of points, sensitivity to the input data measured with a second, independently integrated
         data set, calibrated on a function with known singularities, compared with the ODE continuation.
         Comparison with the negative-axis pole, rule fixed before the comparison and without reference to
         the ODE pole: an SPM pole is CONVERGED if it is real, negative, significant and stable (1e-3) over
         the three largest sizes and under the second data set; every converged SPM pole must coincide with
         the ODE pole (else the check fails); no converged pole = no independent confirmation on that trajectory.
N2 Truncations of form factors: z exp(z) (entire, zero free), the logarithmic example of Platania-Wetterich
   arXiv:2009.06637, its Lee-Wick variant, and the tanh form factor of Draper-Knorr-Ripken-Saueressig
   arXiv:2007.00733.  Hurwitz's theorem (LITERATURE, classical, cited not proved here): if f_n -> f locally
   uniformly on a domain and f is analytic and not identically zero, the zeros of f in the domain are exactly
   the limits of zeros of f_n.  So inside the domain of locally uniform convergence a truncation pole
   survives iff its location converges; this can be tested order by order but is not decided by finitely
   many orders, and it presupposes that the truncated functions converge at all.  Platania and Wetterich
   formulate a CONJECTURE (residue negative at every order: genuine; residue decreasing to zero with the order:
   likely a fake ghost) and remark in their footnote 1 that for entire non-local form factors the fake poles
   move to infinity; nothing here refutes that paper.  What is shown is that residue decay is not a UNIVERSAL
   diagnostic (counterexample z exp(z): poles run away, residues grow).  Ratio m2^2/k^2 at the
   Benedetti-Machado-Saueressig (arXiv:0901.2984) and Codello-Percacci (hep-th/0607128) fixed points from
   T1 and the published numbers (LITERATURE inputs).
N3 One-loop running 1/lam(p^2) = 1/lam0 + (b/2) ln(p^2/mu^2), b = 133/(160 pi^2): the pole condition
   1 + x (1 + eps ln x) = 0 is solved exactly on all sheets with the Lambert W function.
L1 What has been computed for the fluctuation graviton (quoted, verified against the papers, not recomputed).

CONTRACT.  run(mode='standard', workers=None, output=None) -> dict;  CLI --quick | --standard | --full,
--workers N (default 3), --output PATH.  Default receipts: full -> lemma_a_spectral_results.json,
standard -> lemma_a_spectral_results_standard.json, quick -> lemma_a_spectral_results_quick.json.
Exit status is non-zero if and only if a hard check fails.  Checks with passed = null are informational
and are never counted as passed.  Receipt keys: meta (script, script_sha256, mode, workers, seeds, versions,
runtime_s, config, check_summary), claims (final wording; every number in a claim text is formatted from the run
that produced the receipt), checks ({name, passed, hard, detail} plus grade, kind, value, tolerance),
dimension_inputs, caveats, not_done, open_statements, disputes, headline_numbers, data, sources.  Checks of kind
'transcription' compare typed-in literature constants with each other (guards of the transcription, not evidence
for computed claims).  REGISTRY.claims_backed_by_checks (hard) verifies that every receipt key of every claim
names a check of the run and that THEOREM claims rest only on passed hard exact checks.
"""
from __future__ import annotations

import argparse
import cmath
import hashlib
import itertools
import json
import math
import platform
import random
import sys
import time
import traceback
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy
import sympy as sp
from scipy.integrate import DOP853, solve_ivp
from scipy.optimize import brentq as sp_brentq

HERE = Path(__file__).resolve().parent
LAB_DIR = HERE.parent  # C:/DEV/book/parity_selection (read-only labs live here)
STEM = "lemma_a_spectral"

GRADES = ("THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN")
KINDS = ("exact", "numerical", "transcription", "informational")
DEFAULT_WORKERS = 3

SEEDS = {"T1": 20261201, "T2": 20261202, "T3": 20261203, "N1": 20261204,
         "N2": 20261205, "N3": 20261206}

_TRAJ5 = ("separatrix", "typeIa_Lambda0G0=-0.01", "typeIa_Lambda0G0=-0.1",
          "typeIa_Lambda0G0=-1.0", "typeIa_Lambda0G0=-5.0")
_TRAJ_FULL = ("separatrix", "typeIa_Lambda0G0=-0.001", "typeIa_Lambda0G0=-0.01", "typeIa_Lambda0G0=-0.03",
              "typeIa_Lambda0G0=-0.1", "typeIa_Lambda0G0=-0.3", "typeIa_Lambda0G0=-1.0",
              "typeIa_Lambda0G0=-3.0", "typeIa_Lambda0G0=-5.0", "typeIa_Lambda0G0=-10.0")

# n1_grid_n     number of high-precision samples on x = ln k in [-3.5, 5.5] (uniform; the CM coarse scan uses all)
# n1_cm_order   maximal derivative order of the complete-monotonicity test
# n1_cm_fine    step of the fine re-scan around the minimum; n1_cm_halfwidth its half width
# n1_spm_dps    SPM working precisions are max(n1_spm_dps[0], n1_spm_dps[1] * N) digits and twice that
# n1_spm_extra  ((N, (trajectory labels)), ...): additional SPM size for the named trajectories only
# FULL-MODE BUDGET (tuned for about 20-25 min wall with 3 workers, i.e. about 60-70 core-minutes; timings measured by
# the repair engineer on the 12-core lab machine): per trajectory about 145 s SPM (sizes up to 96) + 125 s dense
# complete-monotonicity scan (601 coarse points to order 80, fine step 0.001) + 20 s everything else; SPM size 128
# costs about 370 s and is run for the separatrix (headline) and for Lambda0 G0 = -5 (the trajectory on which SPM
# confirms the negative-axis pole) only; T2 about 60 s, N2 about 90 s, the other sections about 15 s together.
MODES = {
    "quick": dict(t1_rational_points=3, t2_trials=200, t2_nmax=8, t2_sym_nmax=5,
                  t3_kmax=5,
                  n1_dps=30, n1_order=20, n1_tol_exp=-22, n1_grid_n=91, n1_eta_points=2000,
                  n1_spm_sizes=(16, 24, 32, 48), n1_spm_dps=(40, 2), n1_spm_trajectories=("separatrix",),
                  n1_spm_extra=(),
                  n1_cm_order=40, n1_cm_fine="0.02", n1_cm_halfwidth="0.2",
                  n1_rho_points=61, n1_trajectories=("separatrix",),
                  n1_newton_seeds=11, n1_ir_variants=(-8.0,),
                  n2_nmax=12, n2_dps=40, n2_extra_orders=(),
                  n3_eps_grid=(-0.2, -0.05, 0.0421, 0.1, 0.5, 1.0, 4.0),
                  n3_dps=30),
    "standard": dict(t1_rational_points=25, t2_trials=4000, t2_nmax=12, t2_sym_nmax=6,
                     t3_kmax=8,
                     n1_dps=50, n1_order=30, n1_tol_exp=-36, n1_grid_n=361, n1_eta_points=8000,
                     n1_spm_sizes=(16, 24, 32, 48, 64, 96), n1_spm_dps=(60, 2),
                     n1_spm_trajectories=("separatrix", "typeIa_Lambda0G0=-5.0"), n1_spm_extra=(),
                     n1_cm_order=60, n1_cm_fine="0.005", n1_cm_halfwidth="0.15",
                     n1_rho_points=461, n1_trajectories=_TRAJ5,
                     n1_newton_seeds=29, n1_ir_variants=(-8.0, -6.0),
                     n2_nmax=12, n2_dps=60, n2_extra_orders=(16, 24, 32, 48, 64),
                     n3_eps_grid=(-0.5, -0.2, -0.1, -0.05, -0.01, 0.01, 0.0421, 0.1,
                                  0.2, 0.5, 1.0, 2.0, 3.0, 3.59, 3.6, 4.0, 6.0),
                     n3_dps=40),
    "full": dict(t1_rational_points=200, t2_trials=100000, t2_nmax=16, t2_sym_nmax=6,
                 t3_kmax=12,
                 n1_dps=80, n1_order=40, n1_tol_exp=-60, n1_grid_n=601, n1_eta_points=20001,
                 n1_spm_sizes=(16, 24, 32, 48, 64, 96), n1_spm_dps=(60, 2),
                 n1_spm_trajectories=_TRAJ_FULL,
                 n1_spm_extra=((128, ("separatrix", "typeIa_Lambda0G0=-5.0")),),
                 n1_cm_order=80, n1_cm_fine="0.001", n1_cm_halfwidth="0.15",
                 n1_rho_points=961, n1_trajectories=_TRAJ_FULL,
                 n1_newton_seeds=113, n1_ir_variants=(-9.0, -8.0, -6.0),
                 n2_nmax=12, n2_dps=120, n2_extra_orders=(16, 24, 32, 48, 64, 96, 128, 192, 256),
                 n3_eps_grid=tuple([-0.5, -0.2, -0.1, -0.05, -0.01] +
                                   sorted([0.0421, 3.59, 3.6] + [round(0.01 * 1.25 ** i, 6) for i in range(30)])),
                 n3_dps=60),
}


# ---------------------------------------------------------------------------
# receipt helpers
# ---------------------------------------------------------------------------
def jsonable(x):
    """Convert numpy / mpmath / sympy / complex / Fraction objects to JSON types."""
    if x is None or isinstance(x, (bool, str)):
        return x
    if isinstance(x, (int,)):
        return int(x)
    if isinstance(x, float):
        return x if math.isfinite(x) else str(x)
    if isinstance(x, complex):
        return {"re": jsonable(x.real), "im": jsonable(x.imag)}
    if isinstance(x, Fraction):
        return str(x)
    if isinstance(x, (np.bool_,)):
        return bool(x)
    if isinstance(x, np.integer):
        return int(x)
    if isinstance(x, np.floating):
        return jsonable(float(x))
    if isinstance(x, np.complexfloating):
        return jsonable(complex(x))
    if isinstance(x, np.ndarray):
        return [jsonable(v) for v in x.tolist()]
    if isinstance(x, mp.mpf):
        return jsonable(float(x))
    if isinstance(x, mp.mpc):
        return jsonable(complex(x))
    if isinstance(x, dict):
        return {str(k): jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple, set)):
        return [jsonable(v) for v in x]
    if isinstance(x, sp.Basic):
        return str(x)
    return str(x)


def make_check(name, value, tol, passed, grade, hard, note, kind=None):
    """One check record.  passed: True / False / None (None = informational, never counted as passed).
    kind: 'exact' (symbolic / rational / exhaustive), 'numerical', 'transcription' (arithmetic on typed-in
    literature constants only: guards the transcription, is NOT evidence for a computed claim),
    'informational' (passed = None).  hard: a failure makes the exit status non-zero."""
    assert grade in GRADES, grade
    if passed is not None:
        passed = bool(passed)
    if kind is None:
        kind = "informational" if passed is None else ("exact" if grade == "THEOREM" else "numerical")
    if passed is None:
        kind = "informational"
        hard = False
    assert kind in KINDS, kind
    tol_j = jsonable(tol)
    detail = ("gate: " + (tol_j if isinstance(tol_j, str) else json.dumps(tol_j)) + ". " if tol is not None else "") + note
    return {"name": name, "passed": passed, "hard": bool(hard), "detail": detail, "grade": grade, "kind": kind,
            "value": jsonable(value), "tolerance": tol_j}


class Rec:
    """Collects check records {name, passed, hard, detail, grade, kind, value, tolerance}."""

    def __init__(self, section: str):
        self.section = section
        self.checks: list[dict] = []
        self.data: dict = {}

    def add(self, name, value, tol=None, passed=None, grade="NUMERICAL", hard=False, note="", kind=None):
        self.checks.append(make_check(f"{self.section}.{name}", value, tol, passed, grade, hard, note, kind))
        return passed

    def out(self) -> dict:
        return {"section": self.section, "checks": self.checks, "data": jsonable(self.data)}


# ===========================================================================
# T1 : Stelle decomposition, Barnes-Rivers projectors (sympy-exact)
# ===========================================================================
def sec_T1(mode: str) -> dict:
    cfg = MODES[mode]
    rec = Rec("T1")
    from sympy.polys.rings import ring
    from sympy import QQ

    idx = range(4)
    pairs = [(a, b) for a in idx for b in idx if a <= b]
    hnames = [f"h{a+1}{b+1}" for (a, b) in pairs]
    R, *gens = ring(["eps", "f0", "f1", "f2", "p1", "p2", "p3", "p4"] + hnames, QQ)
    eps, f0, f1, f2 = gens[0:4]
    p = gens[4:8]
    hsym = gens[8:18]
    H = [[None] * 4 for _ in idx]
    for (a, b), hv in zip(pairs, hsym):
        H[a][b] = hv
        H[b][a] = hv
    half, third = QQ(1, 2), QQ(1, 3)
    s = sum((x * x for x in p), R.zero)  # p^2
    dl = lambda a, b: 1 if a == b else 0

    # ---- (1) elementary projectors: s*theta, s*omega -------------------------
    TH = [[(s if a == b else R.zero) - p[a] * p[b] for b in idx] for a in idx]
    OM = [[p[a] * p[b] for b in idx] for a in idx]
    mm4 = lambda A, B: [[sum((A[i][k] * B[k][j] for k in idx), R.zero) for j in idx] for i in idx]
    ok_el = (mm4(TH, TH) == [[s * TH[i][j] for j in idx] for i in idx]
             and mm4(OM, OM) == [[s * OM[i][j] for j in idx] for i in idx]
             and all(x == 0 for row in mm4(TH, OM) for x in row)
             and all(TH[i][j] + OM[i][j] == (s if i == j else 0) for i in idx for j in idx)
             and sum((TH[i][i] for i in idx), R.zero) == 3 * s
             and sum((OM[i][i] for i in idx), R.zero) == s)
    rec.add("theta_omega_algebra", "theta^2=theta, omega^2=omega, theta.omega=0, theta+omega=1, tr=(3,1)",
            tol="exact (polynomial identity in p1..p4 over QQ)", passed=ok_el, grade="THEOREM", hard=True)

    # ---- (2) Barnes-Rivers projectors as 10x10 matrices times s^2 -------------
    def opmat(fun):
        return [[fun(m, n, r, q) * (1 if r == q else 2) for (r, q) in pairs] for (m, n) in pairs]

    P2 = opmat(lambda m, n, r, q: (TH[m][r] * TH[n][q] + TH[m][q] * TH[n][r]) * half
               - TH[m][n] * TH[r][q] * third)
    P1 = opmat(lambda m, n, r, q: (TH[m][r] * OM[n][q] + TH[m][q] * OM[n][r]
                                   + TH[n][r] * OM[m][q] + TH[n][q] * OM[m][r]) * half)
    P0s = opmat(lambda m, n, r, q: TH[m][n] * TH[r][q] * third)
    P0w = opmat(lambda m, n, r, q: OM[m][n] * OM[r][q])
    Tsw = opmat(lambda m, n, r, q: TH[m][n] * OM[r][q])  # unnormalised transfer operators
    Tws = opmat(lambda m, n, r, q: OM[m][n] * TH[r][q])
    n10 = range(10)
    mm = lambda A, B: [[sum((A[i][k] * B[k][j] for k in n10), R.zero) for j in n10] for i in n10]
    scal = lambda c, A: [[c * a for a in row] for row in A]
    iszero = lambda A: all(x == 0 for row in A for x in row)
    s2 = s * s
    projs = {"P2": P2, "P1": P1, "P0s": P0s, "P0w": P0w}
    ok_alg = True
    for (na, A), (nb, B) in itertools.product(projs.items(), repeat=2):
        AB = mm(A, B)
        ok_alg &= (AB == scal(s2, A)) if na == nb else iszero(AB)
    tot = [[P2[i][j] + P1[i][j] + P0s[i][j] + P0w[i][j] for j in n10] for i in n10]
    ok_complete = all(tot[i][j] == (s2 if i == j else 0) for i in n10 for j in n10)
    traces = [sum((A[i][i] for i in n10), R.zero) for A in (P2, P1, P0s, P0w)]
    ok_tr = traces == [5 * s2, 3 * s2, s2, s2]
    ok_transfer = (mm(Tsw, Tws) == scal(3 * s2, P0s) and mm(Tws, Tsw) == scal(3 * s2, P0w)
                   and mm(P0s, Tsw) == scal(s2, Tsw) and mm(Tsw, P0w) == scal(s2, Tsw)
                   and iszero(mm(P2, Tsw)) and iszero(mm(P1, Tsw)) and iszero(mm(Tsw, P0s)))
    rec.add("barnes_rivers_idempotent_orthogonal", "P_i P_j = delta_ij P_i for i,j in {2,1,0s,0w}",
            tol="exact (16 products of 10x10 matrices over QQ[p1..p4])", passed=ok_alg,
            grade="THEOREM", hard=True)
    rec.add("barnes_rivers_completeness", "P2+P1+P0s+P0w = identity on symmetric rank-2 tensors",
            tol="exact", passed=ok_complete, grade="THEOREM", hard=True)
    rec.add("barnes_rivers_traces", [5, 3, 1, 1], tol="exact (spin multiplicities 5+3+1+1=10)",
            passed=ok_tr, grade="THEOREM", hard=True)
    rec.add("barnes_rivers_transfer_operators", "T_sw T_ws = 3 P0s, T_ws T_sw = 3 P0w, P0s T_sw = T_sw = T_sw P0w",
            tol="exact", passed=ok_transfer, grade="THEOREM", hard=True)

    # exact rational spot checks at random momenta (independent arithmetic path)
    rng = random.Random(SEEDS["T1"])
    ok_rat = True
    for _ in range(cfg["t1_rational_points"]):
        pv = [Fraction(rng.randint(-9, 9), rng.randint(1, 7)) for _ in idx]
        if all(v == 0 for v in pv):
            continue
        sv = sum(v * v for v in pv)
        th = [[(sv if a == b else 0) - pv[a] * pv[b] for b in idx] for a in idx]
        m2 = [[(Fraction(1, 2) * (th[m][r] * th[n][q] + th[m][q] * th[n][r])
                - Fraction(1, 3) * th[m][n] * th[r][q]) * (1 if r == q else 2)
               for (r, q) in pairs] for (m, n) in pairs]
        sq = [[sum(m2[i][k] * m2[k][j] for k in n10) for j in n10] for i in n10]
        ok_rat &= all(sq[i][j] == sv * sv * m2[i][j] for i in n10 for j in n10)
        ok_rat &= sum(m2[i][i] for i in n10) == 5 * sv * sv
    rec.add("barnes_rivers_rational_spot_check", cfg["t1_rational_points"],
            tol="exact Fraction arithmetic at random rational momenta", passed=ok_rat,
            grade="THEOREM", hard=True)

    # ---- (3) linearised curvature in momentum space (d_m d_n -> -p_m p_n) ------
    def riem1(m, n, r, q):
        return -half * (p[n] * p[r] * H[m][q] + p[m] * p[q] * H[n][r]
                        - p[m] * p[r] * H[n][q] - p[n] * p[q] * H[m][r])

    RIEM = {(m, n, r, q): riem1(m, n, r, q) for m in idx for n in idx for r in idx for q in idx}
    RIC = [[sum((RIEM[(r, m, r, n)] for r in idx), R.zero) for n in idx] for m in idx]
    RS = sum((RIC[m][m] for m in idx), R.zero)
    trh = sum((H[m][m] for m in idx), R.zero)
    pHp = sum((p[m] * p[n] * H[m][n] for m in idx for n in idx), R.zero)
    ok_Rs = (RS == s * trh - pHp)
    WEYL = {}
    for (m, n, r, q), val in RIEM.items():
        WEYL[(m, n, r, q)] = (val
                              - half * (dl(m, r) * RIC[n][q] - dl(m, q) * RIC[n][r]
                                        - dl(n, r) * RIC[m][q] + dl(n, q) * RIC[m][r])
                              + QQ(1, 6) * RS * (dl(m, r) * dl(n, q) - dl(m, q) * dl(n, r)))
    ok_weyl_tracefree = all(sum((WEYL[(r, m, r, n)] for r in idx), R.zero) == 0 for m in idx for n in idx)
    riem_sq = sum((v * v for v in RIEM.values()), R.zero)
    ric_sq = sum((RIC[m][n] * RIC[m][n] for m in idx for n in idx), R.zero)
    weyl_sq = sum((v * v for v in WEYL.values()), R.zero)
    ok_gb = (riem_sq - 4 * ric_sq + RS * RS == 0)
    ok_weyl_id = (weyl_sq == riem_sq - 2 * ric_sq + third * RS * RS)

    mult = [1 if a == b else 2 for (a, b) in pairs]

    def quad(M):  # h_{mn} O_{mn,rs} h_{rs}
        return sum((mult[a] * hsym[a] * sum((M[a][b] * hsym[b] for b in n10), R.zero) for a in n10), R.zero)

    qP2, qP0s = quad(P2), quad(P0s)
    ok_C2 = (weyl_sq == half * qP2)
    ok_R2 = (RS * RS == 3 * qP0s)
    # Einstein-Hilbert: int sqrt(g) R |_2 = -(1/2) h G1[h];  form E(p) := -(1/2) h.G1(p).h
    hRic = sum((H[m][n] * RIC[m][n] for m in idx for n in idx), R.zero)
    EHform = -half * (hRic - half * trh * RS)
    ok_EH = (s * EHform == -QQ(1, 4) * (qP2 - 2 * qP0s))
    rec.add("linearised_R_scalar", "R1 = p^2 tr(h) - p.h.p", tol="exact", passed=ok_Rs, grade="THEOREM", hard=True)
    rec.add("linearised_weyl_tracefree", "C1^r_{m r n} == 0 for all m, n", tol="exact", passed=ok_weyl_tracefree,
            grade="THEOREM", hard=True)
    rec.add("gauss_bonnet_quadratic_form_vanishes", "Riem1^2 - 4 Ric1^2 + R1^2 == 0", tol="exact",
            passed=ok_gb, grade="THEOREM", hard=True)
    rec.add("weyl_squared_4D_identity", "C1^2 == Riem1^2 - 2 Ric1^2 + R1^2/3", tol="exact",
            passed=ok_weyl_id, grade="THEOREM", hard=True)
    rec.add("C2_quadratic_form", "int sqrt(g) C^2 |_2 = h [(1/2) p^4 P2] h", tol="exact", passed=ok_C2,
            grade="THEOREM", hard=True)
    rec.add("R2_quadratic_form", "int sqrt(g) R^2 |_2 = h [3 p^4 P0s] h", tol="exact", passed=ok_R2,
            grade="THEOREM", hard=True)
    rec.add("EH_quadratic_form", "int sqrt(g) R |_2 = h [-(1/4) p^2 (P2 - 2 P0s)] h", tol="exact",
            passed=ok_EH, grade="THEOREM", hard=True,
            note="uses int sqrt(g) R |_2 = -(1/2) int h G1[h]; that statement itself is verified by brute force below")

    # ---- (4) brute force: full non-linear curvature of g = delta + eps*e*f(k.x) --
    # Uses only the definitions of Christoffel symbols, Riemann, Ricci, sqrt(det g),
    # with all quantities truncated at O(eps^2).  Here p plays the role of k and h of e.
    def trunc(expr, order=2):
        return R.from_dict({mon: c for mon, c in expr.terms() if mon[0] <= order})

    def Dd(expr):  # d/du acting on polynomials in f0, f1 (f = f(u), u = k.x)
        assert expr.diff(f2) == 0, "third derivative of f requested"
        return f1 * expr.diff(f0) + f2 * expr.diff(f1)

    gmet = [[(R.one if a == b else R.zero) + eps * f0 * H[a][b] for b in idx] for a in idx]
    hh = [[sum((H[a][c] * H[c][b] for c in idx), R.zero) for b in idx] for a in idx]
    ginv = [[(R.one if a == b else R.zero) - eps * f0 * H[a][b] + eps * eps * f0 * f0 * hh[a][b]
             for b in idx] for a in idx]
    ok_inv = all(trunc(sum((gmet[a][c] * ginv[c][b] for c in idx), R.zero)) == (1 if a == b else 0)
                 for a in idx for b in idx)
    dg = [[[p[c] * Dd(gmet[a][b]) for b in idx] for a in idx] for c in idx]  # dg[c][a][b] = d_c g_ab
    Gam = [[[trunc(half * sum((ginv[r][q] * (dg[m][q][n] + dg[n][q][m] - dg[q][m][n]) for q in idx), R.zero))
             for n in idx] for m in idx] for r in idx]  # Gam[r][m][n] = Gamma^r_{mn}
    dGam = [[[[p[c] * Dd(Gam[r][m][n]) for n in idx] for m in idx] for r in idx] for c in idx]

    def riem_up(r, q, m, n):  # R^r_{q m n}
        val = dGam[m][r][n][q] - dGam[n][r][m][q]
        val += sum((Gam[r][m][l] * Gam[l][n][q] - Gam[r][n][l] * Gam[l][m][q] for l in idx), R.zero)
        return trunc(val)

    ric_bf = [[sum((riem_up(r, q, r, n) for r in idx), R.zero) for n in idx] for q in idx]
    Rs_bf = trunc(sum((ginv[q][n] * ric_bf[q][n] for q in idx for n in idx), R.zero))
    det = R.zero
    for perm in itertools.permutations(idx):
        sign = 1
        for i in idx:
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    sign = -sign
        term = R.one * sign
        for i in idx:
            term = trunc(term * gmet[i][perm[i]])
        det += term
    xdet = det - 1
    sqrtg = trunc(1 + half * xdet - QQ(1, 8) * xdet * xdet)
    ok_sqrt = trunc(sqrtg * sqrtg - det) == 0
    L = trunc(sqrtg * Rs_bf)

    def eps_coeff(expr, k):
        return R.from_dict({(0,) + mon[1:]: c for mon, c in expr.terms() if mon[0] == k})

    # O(eps): Riemann with all indices down equals linear formula with (-p p) -> (k k f'')
    ok_lin_riem = True
    for m in idx:
        for n in idx:
            for r in idx:
                for q in idx:
                    lhs = eps_coeff(trunc(riem_up(m, n, r, q), 1), 1)
                    ok_lin_riem &= (lhs == -RIEM[(m, n, r, q)] * f2)
    L1c = eps_coeff(L, 1)
    ok_lin_R = (L1c == -RS * f2)
    L2c = eps_coeff(L, 2)
    A_co = R.from_dict({mon: c for mon, c in L2c.terms() if (mon[1], mon[2], mon[3]) == (1, 0, 1)})
    B_co = R.from_dict({mon: c for mon, c in L2c.terms() if (mon[1], mon[2], mon[3]) == (0, 2, 0)})
    ok_struct = (L2c == A_co + B_co)
    A_co = A_co.diff(f0).diff(f2)
    B_co = B_co.diff(f1).diff(f1) * half
    # int (A f f'' + B f'^2) du = (B - A) int f'^2 du ;  claim: B - A = e.E(k).e with E = -(1/2) G1
    ok_bf = (B_co - A_co == EHform)
    rec.add("bruteforce_metric_inverse_and_sqrtdet", {"g.g^-1 == 1 to O(eps^2)": bool(ok_inv),
                                                      "sqrt(det g)^2 == det g to O(eps^2)": bool(ok_sqrt)},
            tol="exact to O(eps^2)",
            passed=ok_inv and ok_sqrt, grade="THEOREM", hard=True)
    rec.add("bruteforce_linearised_riemann_matches_formula",
            {"all 256 Riemann components at O(eps)": bool(ok_lin_riem), "[sqrt(g) R] at O(eps)": bool(ok_lin_R)},
            tol="exact; all 256 components, generic polarisation e and wave vector k",
            passed=ok_lin_riem and ok_lin_R, grade="THEOREM", hard=True)
    rec.add("bruteforce_EH_second_variation", "[sqrt(g) R]_(eps^2) = A f f'' + B f'^2 with B - A = -(1/2) e.G1(k).e",
            tol="exact; full non-linear plane-wave metric, 10 polarisation and 4 momentum symbols",
            passed=ok_struct and ok_bf, grade="THEOREM", hard=True,
            note="independent of the linearised-curvature formulas: only the definitions of Gamma, Riemann, sqrt(det g) are used")

    # ---- (5) propagator, masses, residues -------------------------------------
    z, lam, om, G = sp.symbols("z lam omega G", nonzero=True)
    a2 = z**2 / (4 * lam) + z / (64 * sp.pi * G)        # coefficient of P2 in K
    a0 = -om * z**2 / lam - z / (32 * sp.pi * G)        # coefficient of P0s in K
    m2sq = lam / (16 * sp.pi * G)
    m0sq = lam / (32 * sp.pi * G * om)
    D2 = 1 / (2 * a2)
    D0 = 1 / (2 * a0)
    ok_pf2 = sp.simplify(D2 - 32 * sp.pi * G * (1 / z - 1 / (z + m2sq))) == 0
    ok_pf0 = sp.simplify(D0 + 16 * sp.pi * G * (1 / z - 1 / (z + m0sq))) == 0
    res2_0 = sp.simplify(sp.limit(z * D2, z, 0))
    res2_m = sp.simplify((sp.cancel((z + m2sq) * D2)).subs(z, -m2sq))
    res0_0 = sp.simplify(sp.limit(z * D0, z, 0))
    res0_m = sp.simplify((sp.cancel((z + m0sq) * D0)).subs(z, -m0sq))
    ok_res = (sp.simplify(res2_0 - 32 * sp.pi * G) == 0 and sp.simplify(res2_m + 32 * sp.pi * G) == 0
              and sp.simplify(res0_0 + 16 * sp.pi * G) == 0 and sp.simplify(res0_m - 16 * sp.pi * G) == 0)
    rec.add("stelle_partial_fractions_spin2", "1/(2 a2) = 32 pi G [1/z - 1/(z + m2^2)], m2^2 = lam/(16 pi G)",
            tol="exact (sympy)", passed=ok_pf2, grade="THEOREM", hard=True,
            note="agrees with the formula m2^2 = lam/(16 pi G) quoted in arXiv:0901.2984 below its eq. (15)")
    rec.add("stelle_partial_fractions_spin0", "1/(2 a0) = -16 pi G [1/z - 1/(z + m0^2)], m0^2 = lam/(32 pi G omega)",
            tol="exact (sympy)", passed=ok_pf0, grade="THEOREM", hard=True)
    rec.add("residues", {"spin2_massless": str(res2_0), "spin2_massive": str(res2_m),
                         "spin0_massless": str(res0_0), "spin0_massive": str(res0_m)},
            tol="exact", passed=ok_res, grade="THEOREM", hard=True,
            note="Res(massive spin-2) = -Res(graviton) identically in (G, lam, omega)")
    # Signs are COMPUTED from the derived expressions res2_0, res2_m, m2sq (not typed in): substitute
    # G = sG * Gp, lam = sl * lp with Gp, lp > 0 symbolic, so each sign is decided for all magnitudes at once.
    Gp, lp = sp.symbols("Gp lp", positive=True)
    sign_table = []
    all_bad = True
    signs_decided = True
    for sG, sl in itertools.product((1, -1), repeat=2):
        sub_s = {G: sG * Gp, lam: sl * lp}
        sg_exprs = [sp.sign(sp.simplify(e_.subs(sub_s))) for e_ in (m2sq, res2_0, res2_m)]
        signs_decided &= all(sv in (1, -1) for sv in sg_exprs)
        m2_sign, grav_res_sign, massive_res_sign = (int(sv) if sv in (1, -1) else 0 for sv in sg_exprs)
        verdict = []
        if grav_res_sign < 0:
            verdict.append("graviton pole has negative residue")
        if m2_sign < 0:
            verdict.append("massive spin-2 pole is tachyonic (Euclidean p^2 = -m2^2 > 0)")
        elif massive_res_sign < 0:
            verdict.append("massive spin-2 pole is a ghost (negative residue, real mass)")
        all_bad &= len(verdict) > 0
        sign_table.append({"sign_G": sG, "sign_lam": sl, "sign_m2sq": m2_sign,
                           "residue_sign_graviton": grav_res_sign,
                           "residue_sign_massive_spin2": massive_res_sign, "verdict": verdict})
    n_healthy_rows = sum(1 for row in sign_table if not row["verdict"])
    rec.add("spin2_no_healthy_sign_choice", sign_table,
            tol="exhaustive over the four sign choices of (G, lam); every sign is computed by sympy from the derived "
                "m2^2 and residues with positive symbolic magnitudes and must be decided (+1 or -1); zero rows "
                "without a pathology",
            passed=all_bad and signs_decided and n_healthy_rows == 0, grade="THEOREM", hard=True,
            note="fails if the derived residues or mass formula had other signs (e.g. a wrong sign of the C^2 "
                 "quadratic form would produce a healthy row)")
    # BMS variables
    u1, u2, u3 = sp.symbols("u1 u2 u3", nonzero=True)
    sub = {G: -1 / (16 * sp.pi * u1), lam: 1 / (2 * u3)}
    ok_bms2 = sp.simplify(m2sq.subs(sub) + u1 / (2 * u3)) == 0
    om_of = sp.solve(sp.Eq(u2, -om / (3 * lam)), om)[0]
    ok_bms0 = sp.simplify(m0sq.subs(om, om_of).subs(sub) - u1 / (6 * u2)) == 0
    rec.add("masses_in_BMS_variables", "m2^2 = -u1/(2 u3), m0^2 = u1/(6 u2)", tol="exact (sympy)",
            passed=ok_bms2 and ok_bms0, grade="THEOREM", hard=True)

    # ---- (6) validation gates: GR limit and Stelle potential -------------------
    # static sources T_44 = M delta^3(x): p4 = 0.  T.P2.T' and T.P0s.T' in units of M M'.
    i44 = pairs.index((3, 3))

    def eval_p4zero(expr):
        return expr.as_expr().subs({sp.Symbol("p4"): 0})

    s_e = eval_p4zero(s)
    tP2 = sp.simplify(eval_p4zero(P2[i44][i44]) / s_e**2)
    tP0s = sp.simplify(eval_p4zero(P0s[i44][i44]) / s_e**2)
    ok_T = (tP2 == sp.Rational(2, 3) and tP0s == sp.Rational(1, 3))
    # V(p) = -(1/4) M M' [ tP2 * D2 + tP0s * D0 ]  (S_int = -(1/2) int h T, two cross terms)
    c_massless = sp.simplify(sp.Rational(-1, 4) * (tP2 * 32 * sp.pi * G - tP0s * 16 * sp.pi * G))
    c_m2 = sp.simplify(sp.Rational(-1, 4) * (-tP2 * 32 * sp.pi * G))
    c_m0 = sp.simplify(sp.Rational(-1, 4) * (tP0s * 16 * sp.pi * G))
    # 3D Fourier transform of 1/(p^2+m^2) is exp(-m r)/(4 pi r):
    coeffs = [sp.simplify(c / (4 * sp.pi) / (-G)) for c in (c_massless, c_m2, c_m0)]
    ok_stelle = coeffs == [1, sp.Rational(-4, 3), sp.Rational(1, 3)]
    mp.mp.dps = 25
    mY, rY = mp.mpf("0.7"), mp.mpf("1.3")
    yuk = mp.quadosc(lambda q: q * mp.sin(q * rY) / (q * q + mY * mY), [0, mp.inf], omega=rY) / (2 * mp.pi**2 * rY)
    yuk_err = abs(yuk - mp.exp(-mY * rY) / (4 * mp.pi * rY))
    rec.add("newton_limit_and_stelle_potential",
            {"T.P2.T'": str(tP2), "T.P0s.T'": str(tP0s),
             "V(r) = -(G M M'/r) * [c0 + c2 exp(-m2 r) + c0s exp(-m0 r)]": [str(c) for c in coeffs]},
            tol="exact rational coefficients (2/3, 1/3) and (1, -4/3, 1/3)", passed=ok_T and ok_stelle,
            grade="THEOREM", hard=True,
            note="Reproduces Newton's law with the correct sign and normalisation and the coefficients "
                 "(1, -4/3, +1/3) of the Stelle potential [K.S. Stelle, Gen. Rel. Grav. 9 (1978) 353; "
                 "benchmark recalled from memory, not fetched].  Gate for the normalisation of K.")
    rec.add("yukawa_fourier_transform_numeric", float(yuk_err), tol=1e-12, passed=yuk_err < 1e-12,
            grade="NUMERICAL", hard=True, kind="numerical",
            note="numerical confirmation (25-digit oscillatory quadrature) of the standard identity "
                 "int d^3p/(2 pi)^3 e^{ipx}/(p^2+m^2) = exp(-m r)/(4 pi r) used to pass from momentum to position space")
    rec.data["statement"] = ("2K = P2 p^2/(32 pi G) (1 + p^2/m2^2) - P0s p^2/(16 pi G) (1 + p^2/m0^2); "
                             "m2^2 = lam/(16 pi G) = -u1/(2 u3); m0^2 = lam/(32 pi G omega) = u1/(6 u2); "
                             "flat background, Lambda = 0; P1 and P0w sectors are pure gauge (not constrained by the invariant action). "
                             "u3 is the C^2 coefficient only modulo the Euler term on Einstein backgrounds "
                             "(arXiv:0901.2984 eq. (6): u3 = 1/(2 lam) + theta/lam).")
    rec.data["caveats"] = ["Flat-space expansion requires Lambda = 0; with Lambda != 0 flat space is not a solution.",
                           "Tree-level statement about the action taken at face value as a classical action; "
                           "it says nothing by itself about the fully dressed propagator."]
    return rec.out()


# ===========================================================================
# T2 : alternating residues
# ===========================================================================
def sec_T2(mode: str) -> dict:
    cfg = MODES[mode]
    rec = Rec("T2")
    z = sp.Symbol("z")
    sym_ok, sum_ok, sign_ok, lag_ok = True, True, True, True
    for n in range(2, 7):
        a = sp.symbols(f"a1:{n+1}")
        res = [1 / sp.Mul(*[(a[j] - a[i]) for j in range(n) if j != i]) for i in range(n)]
        Gz = 1 / sp.Mul(*[(z + ai) for ai in a])
        pf = sum(r / (z + ai) for r, ai in zip(res, a))
        if n <= cfg["t2_sym_nmax"]:   # brute-force rational-function identity (slow for n = 6)
            sym_ok &= sp.cancel(sp.together(pf - Gz)) == 0
        # Lagrange form of the same identity: N(z) = sum_i Res_i prod_{j != i}(z + a_j) has degree < n in z
        # and N(-a_i) = 1 at n distinct points, hence N == 1.
        terms = [sp.Mul(*[(z + a[j]) for j in range(n) if j != i]) for i in range(n)]
        for i in range(n):
            # at z = -a_i every term l != i contains the factor (a_i - a_i) = 0
            vals = [res[l] * terms[l].subs(z, -a[i]) for l in range(n)]
            lag_ok &= all(v == 0 for l, v in enumerate(vals) if l != i) and sp.simplify(vals[i] - 1) == 0
            lag_ok &= sp.Poly(terms[i], z).degree() == n - 1
        sum_ok &= sp.cancel(sp.together(sum(res))) == 0
        # ordered parametrisation a_i = a_1 + d_1 + ... + d_(i-1), d_k > 0
        d = sp.symbols(f"d1:{n}", positive=True)
        a_ord = [a[0] + sum(d[:i]) for i in range(n)]
        for i in range(n):
            r_i = 1 / sp.Mul(*[(a_ord[j] - a_ord[i]) for j in range(n) if j != i])
            manifestly_pos = 1 / sp.Mul(*[sum(d[min(i, j):max(i, j)]) for j in range(n) if j != i])
            sign_ok &= sp.cancel(sp.together((-1) ** i * r_i - manifestly_pos)) == 0
    rec.add("partial_fractions_symbolic_bruteforce", {"n_range": [2, cfg["t2_sym_nmax"]]},
            tol="exact (sympy cancel of the full rational function)", passed=sym_ok, grade="THEOREM", hard=True)
    rec.add("partial_fractions_symbolic_lagrange_n2_to_6", "N(z) := sum_i Res_i prod_{j != i}(z + a_j) == 1",
            tol="exact: N(-a_i) = 1 for all i and deg_z N < n", passed=lag_ok, grade="THEOREM", hard=True)
    rec.add("residue_sum_vanishes_symbolic_n2_to_6", "sum_i 1/prod_{j != i}(a_j - a_i) == 0", tol="exact",
            passed=sum_ok, grade="THEOREM", hard=True)
    rec.add("residue_sign_alternation_symbolic_n2_to_6", "(-1)^(i-1) Res_i = 1/prod(positive gaps) > 0",
            tol="exact", passed=sign_ok, grade="THEOREM", hard=True)

    # edge cases of the general statement (ported from the verifier's independent check): negative leading
    # coefficient, complex pairs, repeated root.  Exact sympy residues.
    edge = {"z(z+1)(z+3)": z * (z + 1) * (z + 3), "-z(z+1)": -z * (z + 1), "z(z^2+2z+5)": z * (z**2 + 2 * z + 5),
            "(z^2+1)(z^2+4)": (z**2 + 1) * (z**2 + 4), "z(z+1)^2": z * (z + 1) ** 2}
    edge_rows, ok_edge = {}, True
    for nm, Pz in edge.items():
        rts = sp.roots(sp.Poly(Pz, z))
        resd = {str(r_): sp.simplify(sp.residue(1 / Pz, z, r_)) for r_ in rts}
        tot = sp.simplify(sum(resd.values()))
        simple_real = [resd[str(r_)] for r_, m_ in rts.items() if m_ == 1 and sp.im(r_) == 0]
        has_neg_real = any(v < 0 for v in simple_real)
        has_complex = any(sp.im(r_) != 0 for r_ in rts)
        has_multiple = any(m_ > 1 for m_ in rts.values())
        ok_edge &= (tot == 0) and (has_neg_real or has_complex or has_multiple)
        if has_complex:      # conjugate roots carry conjugate residues
            ok_edge &= all(sp.simplify(resd[str(sp.conjugate(r_))] - sp.conjugate(resd[str(r_)])) == 0
                           for r_ in rts if sp.im(r_) != 0)
        edge_rows[nm] = {"residues": {k_: str(v_) for k_, v_ in resd.items()}, "sum": str(tot),
                         "negative_residue_real_pole": bool(has_neg_real), "complex_pair": bool(has_complex),
                         "multiple_pole": bool(has_multiple)}
    aa_, bb_, cc_ = sp.symbols("a b c")
    P3 = (z - aa_) * (z - bb_) * (z - cc_)
    ok_edge &= sp.simplify(sum(1 / sp.diff(P3, z).subs(z, r_) for r_ in (aa_, bb_, cc_))) == 0
    rec.add("general_real_polynomial_edge_cases", edge_rows,
            tol="exact: residues sum to 0, conjugate roots have conjugate residues, and each case shows a "
                "negative-residue real pole, a complex pair or a multiple pole; symbolic sum 1/P'(root) = 0 for degree 3",
            passed=ok_edge, grade="THEOREM", hard=True)

    rng = random.Random(SEEDS["T2"])
    bad = 0
    trials = cfg["t2_trials"]
    for _ in range(trials):
        n = rng.randint(2, cfg["t2_nmax"])
        masses = set()
        while len(masses) < n:
            masses.add(Fraction(rng.randint(0, 10**6), rng.randint(1, 10**3)))
        a_sorted = sorted(masses)
        res = []
        for i in range(n):
            prod = Fraction(1)
            for j in range(n):
                if j != i:
                    prod *= (a_sorted[j] - a_sorted[i])
            res.append(1 / prod)
        if sum(res) != 0:
            bad += 1
        if any((r > 0) != (i % 2 == 0) for i, r in enumerate(res)):
            bad += 1
        zt = Fraction(rng.randint(1, 1000), rng.randint(1, 50))
        lhs = sum(r / (zt + ai) for r, ai in zip(res, a_sorted))
        rhs = Fraction(1)
        for ai in a_sorted:
            rhs /= (zt + ai)
        if lhs != rhs:
            bad += 1
    rec.add("random_masses_exact_rational", {"trials": trials, "n_max": cfg["t2_nmax"], "violations": bad},
            tol="exact Fraction arithmetic (massless pole a=0 allowed)", passed=bad == 0,
            grade="THEOREM", hard=True)

    # general real polynomial inverse propagators: sum of residues = 0, conjugate pairing
    mp.mp.dps = 50
    prng = random.Random(SEEDS["T2"] + 1)
    worst_sum, worst_pair = mp.mpf(0), mp.mpf(0)
    n_poly, n_all_real, n_with_complex, n_healthy, n_skipped_degenerate = 0, 0, 0, 0, 0
    n_poly_drawn = max(100, min(trials // 12, 3000))
    for _ in range(n_poly_drawn):
        n = prng.randint(2, min(cfg["t2_nmax"], 10))
        if prng.random() < 0.5:   # all-real-root inverse propagators (roots at p^2 = -a_i <= 0)
            coeffs = [mp.mpf(1)]
            for _r in range(n):
                a_i = mp.mpf(prng.randint(0, 10**4)) / 997
                coeffs = [c1 + a_i * c0 for c1, c0 in zip(coeffs + [mp.mpf(0)], [mp.mpf(0)] + coeffs)]
        else:                     # generic real coefficients
            coeffs = [mp.mpf(1)] + [mp.mpf(prng.randint(-10**4, 10**4)) / 1009 for _r in range(n)]
        rts = mp.polyroots(coeffs, maxsteps=500, extraprec=200)
        sep = min(abs(r1 - r2) for i1, r1 in enumerate(rts) for r2 in rts[i1 + 1:])
        if sep < mp.mpf(10) ** (-6):
            n_skipped_degenerate += 1     # nearly multiple root: case (c) of T2, residues not defined; counted
            continue
        n_poly += 1
        dcoef = [c * (n - i) for i, c in enumerate(coeffs[:-1])]
        resid = [1 / mp.polyval(dcoef, r) for r in rts]
        scale = sum(abs(q) for q in resid)
        worst_sum = max(worst_sum, abs(sum(resid)) / scale)
        is_real = [abs(mp.im(r)) < mp.mpf(10) ** (-30) * (1 + abs(r)) for r in rts]
        if all(is_real):
            n_all_real += 1
            if all(mp.re(q) > 0 for q in resid):
                n_healthy += 1
        else:
            n_with_complex += 1
            for r0, q0, isr in zip(rts, resid, is_real):
                if not isr:
                    k = min(range(n), key=lambda i: abs(rts[i] - mp.conj(r0)))
                    worst_pair = max(worst_pair, abs(resid[k] - mp.conj(q0)) / abs(q0))
    rec.add("real_polynomial_inverse_propagators",
            {"polynomials_drawn": n_poly_drawn, "polynomials_tested": n_poly,
             "skipped_nearly_degenerate_roots": n_skipped_degenerate,
             "all_real_roots": n_all_real, "with_complex_pairs": n_with_complex,
             "max_rel_residue_sum": float(worst_sum), "max_conjugate_pair_mismatch": float(worst_pair),
             "count_all_real_roots_and_all_positive_residues": n_healthy},
            tol="residue sum and conjugate pairing < 1e-25 (mpmath, 50 digits); zero healthy cases; at least 90% of "
                "the drawn polynomials tested (the rest have two roots closer than 1e-6 and are counted as skipped)",
            passed=(worst_sum < mp.mpf(10) ** (-25) and worst_pair < mp.mpf(10) ** (-25) and n_healthy == 0
                    and n_poly >= 0.9 * n_poly_drawn),
            grade="NUMERICAL", hard=True,
            note="degree >= 2 in p^2: never all-real roots with all-positive residues")
    rec.data["statement"] = ("G = 1/prod_{i<=n}(z + a_i), real a_1 < a_2 < ... < a_n, n >= 2: Res_i has sign "
                             "(-1)^(i-1) (i counted in increasing order of a_i), sum Res = 0.  Any real polynomial "
                             "inverse propagator of degree >= 2 in p^2 has a negative-residue real pole, a "
                             "complex-conjugate pair, or a multiple pole.")
    return rec.out()


# ===========================================================================
# T3 : Kallen-Lehmann / Stieltjes necessary conditions
# ===========================================================================
def widder_sym(expr, x, k):
    """W_k[f](x) = (-1)^(k-1) d^(2k-1)/dx^(2k-1) [x^k f(x)]."""
    return (-1) ** (k - 1) * sp.diff(x**k * expr, x, 2 * k - 1)


def lab_frg():
    """Import the existing lab (read-only) and return its frg_eh_betas."""
    if str(LAB_DIR) not in sys.path:
        sys.path.insert(0, str(LAB_DIR))
    import critical_point_audit as cpa  # noqa: E402  (existing lab, not edited)
    return cpa.frg_eh_betas


def eh_betas(g, lam, pi=math.pi):
    """D = 4 Einstein-Hilbert (Litim, harmonic gauge) beta functions, algebraically identical to
    critical_point_audit.frg_eh_betas(g, lam, 4) but generic in the number type (float, complex,
    mpmath) and without the lab's numerical guards.  Returns (beta_g, beta_lam, eta_N)."""
    w = 1 - 2 * lam
    B1 = (20 / w - 36 / (w * w) - 28) / (12 * pi)
    B2 = -(5 / w - 6 / (w * w)) / (12 * pi)
    eta = g * B1 / (1 - g * B2)
    bg = (2 + eta) * g
    bl = -(2 - eta) * lam + g / (8 * pi) * (20 / w - 16 - 10 * eta / (3 * w))
    return bg, bl, eta


def eh_polys(g, lam, pi=math.pi):
    """Desingularised vector field: beta_g = Pg/Q, beta_lam = Pl/Q with polynomials Q, Pg, Pl.
    The only singular locus of the flow is Q(g, lam) = 12 pi w^2 - g (6 - 5 w) = 0, w = 1 - 2 lam
    (the apparent pole at w = 0 cancels)."""
    w = 1 - 2 * lam
    Q = 12 * pi * w * w - g * (6 - 5 * w)
    Ne = 20 * w - 36 - 28 * w * w
    Pg = g * (2 * Q + g * Ne)
    Pl = -lam * (2 * Q - g * Ne) + g / (8 * pi) * (100 * g / 3 + (240 * pi + 280 * g / 3) * w - 16 * Q)
    return Q, Pg, Pl


def eh_ur_rhs(u, r, pi=math.pi):
    """The same flow in the variables u = 1/g, r = lam/g (T4(d)); regular at u = 0, i.e. through a simple pole
    of g, and without the removable singularity at lam = 1/2.  Returns (du/dx, dr/dx).  Identity with the
    original beta functions is verified symbolically in section T3."""
    um = u - 2 * r
    Qt = 12 * pi * um * um - u - 10 * r
    Nt = 20 * u * um - 36 * u * u - 28 * um * um
    du = -(2 * u * Qt + Nt) / Qt
    dr = -4 * r + (5 * (72 * pi * u * um + 10 * u + 28 * um) / (6 * Qt) - 4) / (2 * pi)
    return du, dr


def fixed_point_data(pi=None):
    """Non-Gaussian fixed point of the D = 4 EH flow in the current mpmath precision.
    Returns (g*, lam*, theta, v): theta = -eigenvalue of the stability matrix with Im(theta) > 0
    and v the corresponding complex eigenvector."""
    pi = mp.pi if pi is None else pi
    fp = mp.findroot(lambda gv, lv: eh_betas(gv, lv, pi=pi)[:2], (mp.mpf("0.7"), mp.mpf("0.19")))
    gstar, lstar = fp[0], fp[1]
    gs_, ls_ = sp.symbols("g lam")
    bg_s, bl_s, _eta = eh_betas(gs_, ls_, pi=sp.pi)
    Jm = sp.Matrix([[sp.diff(bg_s, gs_), sp.diff(bg_s, ls_)], [sp.diff(bl_s, gs_), sp.diff(bl_s, ls_)]])
    Jf = sp.lambdify((gs_, ls_), Jm, modules="mpmath")
    Jn = mp.matrix(Jf(gstar, lstar))
    E, ER = mp.eig(Jn)
    k = 0 if mp.im(-E[0]) > 0 else 1
    theta = -E[k]
    v = [ER[0, k], ER[1, k]]
    return gstar, lstar, theta, v


def sec_T3(mode: str) -> dict:
    cfg = MODES[mode]
    rec = Rec("T3")
    x, s_, a = sp.symbols("x s a", positive=True)
    kern = 1 / (x + s_)
    ok_cm = all(sp.simplify((-1) ** n * sp.diff(kern, x, n) - sp.factorial(n) / (x + s_) ** (n + 1)) == 0
                for n in range(0, 2 * cfg["t3_kmax"]))
    ok_mono = sp.simplify(sp.diff(x * kern, x) - s_ / (x + s_) ** 2) == 0
    ok_wid = all(sp.simplify(widder_sym(kern, x, k) - sp.factorial(2 * k - 1) * s_**k / (x + s_) ** (2 * k)) == 0
                 for k in range(1, cfg["t3_kmax"] + 1))
    rec.add("kernel_complete_monotonicity", f"(-1)^n d^n/dx^n 1/(x+s) = n!/(x+s)^(n+1), n < {2*cfg['t3_kmax']}",
            tol="exact (sympy)", passed=ok_cm, grade="THEOREM", hard=True)
    rec.add("kernel_xG_monotone", "d/dx [x/(x+s)] = s/(x+s)^2 >= 0", tol="exact", passed=ok_mono,
            grade="THEOREM", hard=True)
    rec.add("kernel_widder_hierarchy", f"W_k[1/(x+s)] = (2k-1)! s^k/(x+s)^(2k) >= 0, k <= {cfg['t3_kmax']}",
            tol="exact", passed=ok_wid, grade="THEOREM", hard=True,
            note="necessity proven here by positivity of the kernel; sufficiency (Widder 1938) is LITERATURE, recalled, not used")

    # CM is strictly weaker than Stieltjes: the ghost dipole 1/x - 1/(x+1)
    ghost = 1 / x - 1 / (x + 1)
    cm_all = all(sp.simplify((-1) ** n * sp.diff(ghost, x, n)
                             - sp.factorial(n) * (x ** (-n - 1) - (x + 1) ** (-n - 1))) == 0 for n in range(0, 9))
    w1 = sp.simplify(widder_sym(ghost, x, 1))
    rec.add("CM_does_not_imply_Stieltjes",
            {"function": "1/x - 1/(x+1)", "(-1)^n f^(n) = n!(x^-(n+1) - (x+1)^-(n+1)) > 0": bool(cm_all),
             "W_1 = d/dx[x f]": str(w1)},
            tol="exact", passed=bool(cm_all) and sp.simplify(w1 + 1 / (x + 1) ** 2) == 0,
            grade="THEOREM", hard=True,
            note="completely monotone on the Euclidean axis at all orders, yet W_1 = -1/(x+1)^2 < 0: "
                 "Euclidean alternating-derivative tests cannot detect this ghost; the x G(x) test does")

    # (ii) power laws G = x^(-b), b = 1 - eta/2
    mp.mp.dps = 30
    rows = []
    ok_pow = True
    for eta in (-2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 0.96, 1.03, 1.5, 1.9, 2.0, 2.5):
        b = sp.nsimplify(1 - sp.Rational(str(eta)) / 2)
        f = x ** (-b)
        ws = [sp.simplify(widder_sym(f, x, k) * x ** (b + k - 1)) for k in range(1, 5)]  # pure numbers
        signs = [int(sp.sign(wv)) for wv in ws]
        rho_pref = float(mp.sin(mp.pi * eta / 2) / mp.pi)
        cm_ok = all(sp.simplify((-1) ** n * sp.diff(f, x, n) * x ** (b + n)) >= 0 for n in range(0, 6))
        necessary_expected = (0 <= eta <= 2)
        widder_all_nonneg = all(sg >= 0 for sg in signs)
        consistent = (widder_all_nonneg and cm_ok) == necessary_expected
        ok_pow &= consistent
        rows.append({"eta": eta, "exponent_b": str(b), "widder_signs_k1_4": signs,
                     "completely_monotone_n<6": bool(cm_ok), "rho_prefactor_sin(pi*eta/2)/pi": rho_pref,
                     "necessary_conditions_pass": bool(widder_all_nonneg and cm_ok),
                     "positive_spectral_density": (0 <= eta < 2)})
    rec.add("power_law_window", rows, tol="exact signs (sympy rational exponents)", passed=ok_pow,
            grade="THEOREM", hard=True,
            note="G = (p^2)^(-1+eta/2) passes the necessary conditions iff 0 <= eta <= 2; eta = 2 is a constant "
                 "(pure contact term, rho = 0), excluded as soon as G -> 0 at large p^2 is required, so the window "
                 "for a non-trivial positive spectral density is 0 <= eta < 2")
    # dispersion integral for 0 < eta < 2: int_0^inf s^(-b)/(x+s) ds = pi x^(-b)/sin(pi b)  (Beta integral)
    # (1) exact: sympy evaluates the integral in closed form for rational b and for symbolic b
    ok_beta, beta_rows = True, []
    for b_q in (sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(3, 4), sp.Rational(1, 5)):
        val_s = sp.integrate(s_ ** (-b_q) / (x + s_), (s_, 0, sp.oo))
        diff_s = sp.simplify(val_s - sp.pi * x ** (-b_q) / sp.sin(sp.pi * b_q))
        ok_beta &= (diff_s == 0)
        beta_rows.append({"b": str(b_q), "eta": str(2 - 2 * b_q), "integral": str(val_s)})
    b_sym = sp.Symbol("b", positive=True)
    val_sym = sp.integrate(s_ ** (-b_sym) / (x + s_), (s_, 0, sp.oo), conds="none")
    ok_beta &= sp.simplify(val_sym - sp.pi * x ** (-b_sym) / sp.sin(sp.pi * b_sym)) == 0
    rec.add("power_law_dispersion_integral_exact", {"rational_cases": beta_rows, "symbolic_b_(0<b<1)": str(val_sym)},
            tol="exact (sympy closed form equals pi x^(-b)/sin(pi b))", passed=ok_beta, grade="THEOREM", hard=True,
            note="rho(s) = sin(pi*eta/2)/pi * s^(-1+eta/2) reproduces G = x^(-1+eta/2) for 0 < eta < 2 (b = 1 - eta/2); "
                 "equals eq. (29) of arXiv:2102.02217 up to their factor 2 and lambda = sqrt(s) conventions")
    # (2) numerical confirmation by quadrature (independent of sympy's integrator)
    errs = []
    for eta in (0.3, 0.96, 1.03, 1.7):
        b = 1 - mp.mpf(eta) / 2
        for xv in (mp.mpf("0.37"), mp.mpf("5.1")):
            # substitution s = x e^y makes both tails exponentially decaying
            val = xv ** (-b) * mp.quad(lambda y: mp.exp((1 - b) * y) / (1 + mp.exp(y)), [-mp.inf, 0, mp.inf])
            errs.append(float(abs(val * mp.sin(mp.pi * b) / mp.pi - xv ** (-b)) / xv ** (-b)))
    rec.add("power_law_dispersion_integral", max(errs), tol=1e-15, passed=max(errs) < 1e-15,
            grade="NUMERICAL", hard=True, kind="numerical",
            note="numerical confirmation (30-digit quadrature at 8 points) of the identity proved in the docstring, T3(ii)")

    # (ii) asymptotic scaling is necessary, NOT sufficient: 2/(z+1) - 1/(z+2) ~ 1/z (eta = 0)
    g_ce = 2 / (x + 1) - 1 / (x + 2)
    zs_ = sp.Symbol("z")
    lim_ce = sp.limit(x * g_ce, x, sp.oo)
    res_ce = sp.residue(2 / (zs_ + 1) - 1 / (zs_ + 2), zs_, -2)
    w1_ce = sp.factor(sp.together(sp.diff(x * g_ce, x)))
    ok_ce = (lim_ce == 1 and res_ce == -1
             and sp.simplify(w1_ce - 2 * (2 * x + 3) / ((x + 1) ** 2 * (x + 2) ** 2)) == 0)
    rec.add("uv_scaling_window_is_necessary_not_sufficient",
            {"G": "2/(z+1) - 1/(z+2)", "lim z G": str(lim_ce), "UV exponent eta": 0, "residue at z = -2": str(res_ce),
             "d/dz[z G]": str(w1_ce)},
            tol="exact (sympy): z G -> 1 (eta = 0, inside the window), residue -1 at z = -2, and d/dz[z G] > 0 on z > 0",
            passed=ok_ce, grade="THEOREM", hard=True,
            note="a UV exponent inside 0 <= eta < 2 does not imply a positive spectral measure; even the first Widder "
                 "condition holds on the whole Euclidean axis here.  The 'iff' of T3(ii) is for EXACT power laws only.")

    # interpolating family G_eta(z) = (1 + z/a)^(eta/2) / z  (eta = eta of the UV scaling)
    fam = []
    ok_fam = True
    aa = mp.mpf("0.47")
    for eta in (-1.5, -1.0, -0.4, 0.4, 0.96, 1.6):
        al = mp.mpf(eta) / 2
        # continuum rho_c(s) = sin(pi al) (s/a - 1)^al / (pi s) on s > a; substitution s = a (1 + e^y)
        pref = mp.sin(mp.pi * al) / mp.pi
        recon_err = 0.0
        for zv in (mp.mpf("0.2"), mp.mpf("3.0")):
            integ = pref * mp.quad(lambda y: mp.exp((al + 1) * y) / ((1 + mp.exp(y)) * (zv + aa * (1 + mp.exp(y)))),
                                   [-mp.inf, 0, mp.inf])
            exact = (1 + zv / aa) ** al / zv
            recon_err = max(recon_err, float(abs(1 / zv + integ - exact) / abs(exact)))
        weight = None
        if eta < 0:
            weight = float(1 + pref * mp.quad(lambda y: mp.exp((al + 1) * y) / (1 + mp.exp(y)), [-mp.inf, 0, mp.inf]))
        cont_sign = int(mp.sign(mp.sin(mp.pi * al)))
        ok_here = recon_err < 1e-12 and (cont_sign > 0) == (eta > 0) and (weight is None or abs(weight) < 1e-10)
        ok_fam &= ok_here
        fam.append({"eta": eta, "continuum_sign": cont_sign, "dispersion_reconstruction_rel_err": recon_err,
                    "total_spectral_weight_(eta<0)": weight,
                    "d/dz[z G] sign = sign(eta)": int(mp.sign(eta))})
    rec.add("interpolating_family_(1+z/a)^(eta/2)/z", fam, tol="reconstruction 1e-12; total weight 1e-10 (30-digit quadrature)",
            passed=ok_fam, grade="NUMERICAL", hard=True, kind="numerical",
            note="numerical confirmation (quadrature) of: rho = delta(s) + theta(s-a) sin(pi eta/2) (s/a-1)^(eta/2)/(pi s): "
                 "positive for 0<eta<2, negative continuum with total weight 0 (superconvergence) for -2<eta<0, ghost "
                 "pole at eta=-2.  For eta = eta_h this is 1/(Z_h(k=p) p^2) with the analytic Z_h(k) of "
                 "arXiv:2111.13232 eq. (14).")

    # (iii) / T4: the lab's Einstein-Hilbert flow
    frg = lab_frg()
    nrng = np.random.default_rng(SEEDS["T3"])
    worst, n_cmp, n_skip = 0.0, 0, 0
    n_draw = 2000
    for _ in range(n_draw):
        gv, lv = float(nrng.uniform(-2, 3)), float(nrng.uniform(-3, 0.45))
        lab = frg(gv, lv, 4)
        if abs(lab[0]) > 1e5:
            n_skip += 1          # close to the singular locus Q = 0 (or the lab's sentinel): counted, not compared
            continue
        mine = eh_betas(gv, lv)
        n_cmp += 1
        worst = max(worst, abs(lab[0] - mine[0]) / (1 + abs(lab[0])), abs(lab[1] - mine[1]) / (1 + abs(lab[1])))
    rec.add("replica_of_lab_beta_functions", {"max_rel_dev": worst, "points_compared": n_cmp, "points_skipped": n_skip},
            tol="max deviation < 1e-11 and at least 95% of the 2000 random points compared",
            passed=worst < 1e-11 and n_cmp >= 0.95 * n_draw, grade="NUMERICAL", hard=True,
            note="eh_betas() vs critical_point_audit.frg_eh_betas(.,.,4); points with |beta_g| > 1e5 (next to Q = 0) "
                 "are skipped and counted.  The lab function returns the sentinel (1e6, 1e6) for lam >= 0.499; the "
                 "replica has no such guard.")
    gs_, ls_ = sp.symbols("g lam")
    bg_s, bl_s, eta_s = eh_betas(gs_, ls_, pi=sp.pi)
    Q_s, Pg_s, Pl_s = eh_polys(gs_, ls_, pi=sp.pi)
    w_s = 1 - 2 * ls_
    Ne_s = 20 * w_s - 36 - 28 * w_s * w_s
    ok_desing = sp.simplify(bg_s - Pg_s / Q_s) == 0 and sp.simplify(bl_s - Pl_s / Q_s) == 0
    rec.add("desingularised_flow_identity", "beta_g = Pg/Q, beta_lam = Pl/Q, Q = 12 pi w^2 - g(6 - 5w), w = 1 - 2 lam",
            tol="exact (sympy)", passed=ok_desing, grade="THEOREM", hard=True,
            note="T4(a): the only singular locus of the EH-Litim flow is Q = 0; the pole at lam = 1/2 cancels")
    W_ = sp.Symbol("W", real=True)
    disc = sp.discriminant(28 * W_**2 - 20 * W_ + 36, W_)
    ok_eta_sign = (sp.simplify(eta_s - gs_ * Ne_s / Q_s) == 0
                   and sp.expand(Ne_s + (28 * w_s**2 - 20 * w_s + 36)) == 0 and disc == -3632 and disc < 0)
    rec.add("eta_N_negative_exact_within_truncation",
            {"eta_N": "g Ne/Q", "Ne": "-(28 w^2 - 20 w + 36)", "discriminant_of_28w^2-20w+36": int(disc)},
            tol="exact (sympy): eta_N == g Ne/Q identically; discriminant < 0 so Ne < 0 for every real w",
            passed=ok_eta_sign, grade="THEOREM", hard=True,
            note="T4(b),(c): eta_N < 0 wherever g > 0 and Q > 0; the signs of g and Q are constant along every real "
                 "solution (proof in the module docstring), so eta_N < 0 on every complete trajectory that starts in the "
                 "perturbative infrared.  Exact within this truncation; says nothing about other truncations.")
    ok_bg = sp.simplify(bg_s - (2 + eta_s) * gs_) == 0
    rec.add("beta_g_equals_(2+eta_N)g", "beta_g == (2 + eta_N) g identically", tol="exact (sympy)", passed=ok_bg,
            grade="THEOREM", hard=True,
            note="T3(iii): at any fixed point with g* != 0 this forces eta_N = -2 (the D = 4 value; 2 - D in general)")
    # T4(d): regular (u, r) = (1/g, lam/g) form of the flow, used for the negative-axis pole in N1(b)
    u_s, r_s = sp.symbols("u r")
    du_s, dr_s = eh_ur_rhs(u_s, r_s, pi=sp.pi)
    sub_ur = {gs_: 1 / u_s, ls_: r_s / u_s}
    ok_ur = (sp.simplify(du_s - (-bg_s / gs_**2).subs(sub_ur)) == 0
             and sp.simplify(dr_s - (bl_s / gs_ - ls_ * bg_s / gs_**2).subs(sub_ur)) == 0)
    C_s = sp.simplify(-1 / du_s.subs(u_s, 0))
    ok_C = sp.simplify(C_s + (3 * sp.pi / 7) * (1 - 5 / (24 * sp.pi * r_s))) == 0
    rec.add("ur_system_identity_and_pole_coefficient",
            {"du/dx": str(sp.factor(du_s)), "C(r_c) = -1/(du/dx at u=0)": str(C_s)},
            tol="exact (sympy): (u, r) system == transformed flow; C = -(3 pi/7)(1 - 5/(24 pi r_c))",
            passed=ok_ur and ok_C, grade="THEOREM", hard=True,
            note="T4(d): the (u, r) vector field has no denominator u - 2 r (the lam = 1/2 pole is cancelled) and is "
                 "regular at u = 0, i.e. through a simple pole of g")
    mp.mp.dps = 40
    fp = mp.findroot(lambda gv, lv: eh_betas(gv, lv, pi=mp.pi)[:2], (mp.mpf("0.7"), mp.mpf("0.19")))
    gstar, lstar = fp[0], fp[1]
    eta_star = eh_betas(gstar, lstar, pi=mp.pi)[2]
    theta_c, _vec = fixed_point_data(mp.pi)[2:4]
    theta_re, theta_im = float(mp.re(theta_c)), abs(float(mp.im(theta_c)))
    ok_fp = (abs(float(gstar) - 0.7073) < 2e-4 and abs(float(lstar) - 0.1932) < 2e-4
             and abs(theta_re - 1.475) < 1e-3 and abs(theta_im - 3.043) < 1e-3)
    rec.add("lab_fixed_point_reproduced", {"g*": float(gstar), "lam*": float(lstar),
                                           "theta": [theta_re, theta_im]},
            tol="matches critical_point_results.json (0.707, 0.193, 1.475 +- 3.043 i)", passed=ok_fp,
            grade="NUMERICAL", hard=True)
    rec.add("eta_N_at_fixed_point", float(eta_star), tol=1e-30, passed=abs(eta_star + 2) < mp.mpf(10) ** (-30),
            grade="NUMERICAL", hard=True, kind="numerical",
            note="numerical confirmation (40-digit root find) of the exact identity beta_g = (2 + eta_N) g: eta_N = -2 "
                 "at the fixed point")
    w1n = sp.simplify(widder_sym(1 / x**2, x, 1))
    rec.add("naive_fixed_point_propagator_violates_positivity",
            {"G(p^2)": "g*/p^4 (k^2 = p^2, eta_N = -2)", "W_1[1/x^2]": str(w1n), "lim x G(x)": 0},
            tol="exact", passed=sp.simplify(w1n + 1 / x**2) == 0, grade="REFUTED_OR_OBSTRUCTION", hard=True, kind="exact",
            note="Obstruction for the naive RG-improved BACKGROUND propagator only. eta_N is the anomalous dimension of the "
                 "background Newton coupling; the fluctuation graviton has an independent eta_h. LITERATURE (arXiv:2102.02217, "
                 "read: Sec. III A, eqs. (24)-(34)): same conclusion, 'eta_gbar = -2' with vanishing total spectral weight.")
    rec.data["fixed_point"] = {"g_star": float(gstar), "lam_star": float(lstar), "theta_re": theta_re,
                               "theta_im": theta_im}
    rec.data["statement"] = ("Stieltjes G => CM, d/dz[zG] >= 0, Widder W_k >= 0, analytic in cut plane, G -> 0. "
                             "An EXACT power law c (p^2)^(-1+eta/2), c > 0, is positive iff 0 <= eta < 2; for a UV "
                             "scaling exponent 0 <= eta < 2 is necessary, not sufficient. "
                             "eta_N = -2 with k = p gives 1/p^4: not a positive spectral function.")
    return rec.out()


# ===========================================================================
# N1 : RG-improved propagators
# ===========================================================================
def flow_taylor(g0, l0, order, pi):
    """Taylor coefficients (in t = ln k) of the solution of the EH flow through (g0, l0), computed
    from the desingularised polynomial form Q g' = Pg, Q lam' = Pl by exact series recurrences.
    Works for float, complex and mpmath numbers.  Returns (g_coeffs, lam_coeffs), length order+1."""
    g, l = [g0], [l0]
    w = [1 - 2 * l0]
    w2, gw, Q, Ne, gNe, A, B, Pg, lB, C, gC, Pl = ([] for _ in range(12))
    c100_3 = (pi * 0 + 100) / 3
    c280_3 = (pi * 0 + 280) / 3

    def conv(a, b, j):
        tot = a[0] * b[j]
        for i in range(1, j + 1):
            tot += a[i] * b[j - i]
        return tot

    for j in range(order):
        w2.append(conv(w, w, j))
        gw.append(conv(g, w, j))
        Q.append(12 * pi * w2[j] - 6 * g[j] + 5 * gw[j])
        Ne.append(20 * w[j] - 28 * w2[j] - (36 if j == 0 else 0))
        gNe.append(conv(g, Ne, j))
        A.append(2 * Q[j] + gNe[j])
        B.append(2 * Q[j] - gNe[j])
        Pg.append(conv(g, A, j))
        lB.append(conv(l, B, j))
        C.append(c100_3 * g[j] + 240 * pi * w[j] + c280_3 * gw[j] - 16 * Q[j])
        gC.append(conv(g, C, j))
        Pl.append(-lB[j] + gC[j] / (8 * pi))
        acc_g, acc_l = Pg[j], Pl[j]
        for i in range(1, j + 1):
            acc_g -= Q[i] * (j - i + 1) * g[j - i + 1]
            acc_l -= Q[i] * (j - i + 1) * l[j - i + 1]
        g.append(acc_g / ((j + 1) * Q[0]))
        l.append(acc_l / ((j + 1) * Q[0]))
        w.append(-2 * l[j + 1])
    return g, l


def horner(coeffs, h):
    acc = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        acc = acc * h + c
    return acc


def taylor_integrate_mp(g0, l0, t0, t1, order, tol, samples=(), hmax=None):
    """Arbitrary-precision Taylor-series integration of the EH flow from t0 to t1 (either direction).
    `samples`: list of t values between t0 and t1, ordered along the direction of integration, at which
    (g, lam) are returned.  Step size from the last two Taylor coefficients of each component:
    |c_n| h^n <= tol * max(|c_0|, 1e-12)  (relative truncation error per step)."""
    hmax = mp.mpf("0.5") if hmax is None else hmax
    t, g, l = mp.mpf(t0), g0, l0
    sgn = 1 if t1 > t0 else -1
    out, pending, nsteps = {}, list(samples), 0
    floor = mp.mpf(10) ** (-12)
    while sgn * (t1 - t) > 0:
        gc, lc = flow_taylor(g, l, order, mp.pi)
        h = hmax
        for cs in (gc, lc):
            scale = max(abs(cs[0]), floor)
            for n in (order - 1, order):
                cn = abs(cs[n])
                if cn > 0:
                    h = min(h, (tol * scale / cn) ** (mp.mpf(1) / n))
        h = min(h, sgn * (t1 - t))
        while pending and sgn * (pending[0] - t) <= h:
            ts = pending.pop(0)
            out[ts] = (horner(gc, ts - t), horner(lc, ts - t))
        g, l = horner(gc, sgn * h), horner(lc, sgn * h)
        t += sgn * h
        nsteps += 1
        if nsteps > 200000:
            raise RuntimeError("taylor_integrate_mp: too many steps")
    if pending:
        raise RuntimeError("taylor_integrate_mp: samples outside the integration range")
    return g, l, out, nsteps


def series_compose_log(c_t, order):
    """Given Taylor coefficients c_t[j] of F(t) around t0, return the coefficients d[n] of
    F(t0 + (1/2) ln(1 + x)) in powers of x  (x = (z - z0)/z0, z = k^2)."""
    one = c_t[0] * 0 + 1
    zero = c_t[0] * 0
    tau = [zero] + [one * (-1) ** (m + 1) / (2 * m) for m in range(1, order + 1)]
    d = [zero] * (order + 1)
    power = [one] + [zero] * order          # tau^0
    for j in range(order + 1):
        for n in range(j, order + 1):
            d[n] = d[n] + c_t[j] * power[n]
        newp = [zero] * (order + 1)          # power * tau, truncated
        for a_ in range(j, order + 1):
            pa = power[a_]
            for b_ in range(1, order + 1 - a_):
                newp[a_ + b_] = newp[a_ + b_] + pa * tau[b_]
        power = newp
    return d


def series_mul(a, b, order):
    out = [a[0] * 0] * (order + 1)
    for i, ai in enumerate(a[:order + 1]):
        for j, bj in enumerate(b[:order + 1 - i]):
            out[i + j] = out[i + j] + ai * bj
    return out


def spm_coeffs(xs, fs):
    """Schlessinger point method (Vidberg-Serene form): continued-fraction coefficients a_p."""
    n = len(xs)
    gp = list(fs)
    a = [gp[0]]
    for p in range(1, n):
        gn = [None] * n
        for i in range(p, n):
            gn[i] = (gp[p - 1] - gp[i]) / ((xs[i] - xs[p - 1]) * gp[i])
        a.append(gn[p])
        gp = gn
    return a


def spm_eval(a, xs, x):
    """Evaluate the SPM continued fraction at x (real or complex)."""
    A0, A1, B0, B1 = 0 * a[0], a[0], 0 * a[0] + 1, 0 * a[0] + 1
    for n in range(1, len(a)):
        A0, A1 = A1, A1 + (x - xs[n - 1]) * a[n] * A0
        B0, B1 = B1, B1 + (x - xs[n - 1]) * a[n] * B0
    return A1 / B1


def spm_polys(a, xs):
    """Numerator/denominator polynomials (lowest degree first) of the SPM interpolant."""
    A0, A1 = [mp.mpf(0)], [a[0]]
    B0, B1 = [mp.mpf(1)], [mp.mpf(1)]

    def step(P1, P0, an, xn):
        # P1 + (x - xn) * an * P0
        res = list(P1) + [mp.mpf(0)] * max(0, len(P0) + 1 - len(P1))
        for i, c in enumerate(P0):
            res[i] -= xn * an * c
            res[i + 1] += an * c
        return res

    for n in range(1, len(a)):
        A0, A1 = A1, step(A1, A0, a[n], xs[n - 1])
        B0, B1 = B1, step(B1, B0, a[n], xs[n - 1])
    return A1, B1


def trim(poly, rel=None):
    """Drop numerically vanishing leading coefficients (lowest-degree-first list)."""
    rel = mp.mpf(10) ** (-(mp.mp.dps - 8)) if rel is None else rel
    big = max(abs(c) for c in poly)
    p = list(poly)
    while len(p) > 1 and abs(p[-1]) <= rel * big:
        p.pop()
    return p


def spm_poles(xs, fs):
    """Poles and residues of the SPM rational interpolant of the data (xs, fs)."""
    a = spm_coeffs(xs, fs)
    A, B = spm_polys(a, xs)
    A, B = trim(A), trim(B)
    if len(B) < 2:
        return [], [], a
    roots = mp.polyroots(list(reversed(B)), maxsteps=2000, extraprec=2 * mp.mp.prec)
    dB = [i * c for i, c in enumerate(B)][1:]
    resid = [mp.polyval(list(reversed(A)), r) / mp.polyval(list(reversed(dB)), r) for r in roots]
    return roots, resid, a


def mercer_roberts_sqrt(a, n):
    """Mercer-Roberts estimate of the nearest complex-conjugate pair of square-root branch points from real
    Taylor coefficients a[0..n+1]:  B_n^2 = (a_{n+1} a_{n-1} - a_n^2)/(a_n a_{n-2} - a_{n-1}^2) -> 1/R^2,
    cos(theta) = [a_{n-1} B_n/a_n + a_{n+1}/(a_n B_n)]/2, with the leading 1/n correction for a square-root
    singularity (a_n ~ n^(-3/2)): R = (1 - 3/(2n))/B_n.  (Formula recalled; self-tested in N1 on an exact
    square-root function with the same geometry.)  Returns (R, cos theta)."""
    B = mp.sqrt((a[n + 1] * a[n - 1] - a[n] ** 2) / (a[n] * a[n - 2] - a[n - 1] ** 2))
    cos_t = (a[n - 1] * B / a[n] + a[n + 1] / (a[n] * B)) / 2
    return (1 - mp.mpf(3) / (2 * n)) / B, cos_t


def sqrt_quadratic_taylor(s, order):
    """Taylor coefficients at 0 of sqrt((x - s)(x - conj s)) (exact recurrence y^2 = q)."""
    q = [abs(s) ** 2, -2 * mp.re(s), mp.mpf(1)]
    y = [mp.sqrt(q[0])]
    for n in range(1, order + 1):
        acc = (q[n] if n < 3 else mp.mpf(0)) - sum(y[i] * y[n - i] for i in range(1, n))
        y.append(acc / (2 * y[0]))
    return y


def eh_rhs_real_lab(frg):
    def rhs(_t, y):
        return list(frg(float(y[0]), float(y[1]), 4))
    return rhs


def eh_rhs_complex(direction):
    def rhs(_sig, y):
        bg, bl, _ = eh_betas(y[0], y[1])
        return [direction * bg, direction * bl]
    return rhs


class IvpResult:
    """Minimal result object of ivp_budget (same attribute names as scipy's solve_ivp result)."""

    def __init__(self, status, t, y, nsteps):
        self.status = status
        self.t = np.array([t])
        self.y = np.asarray(y).reshape(-1, 1)
        self.nsteps = nsteps


def ivp_budget(fun, t0, y0, t1, rtol, atol, max_steps, max_step=np.inf, ymax=1e12):
    """Complex DOP853 with a hard cap on the number of steps (scipy.solve_ivp has none).
    status 0: reached t1;  status -1: step failure, overflow beyond ymax, or step budget exhausted.
    Callers must treat status != 0 as 'no result' (it is counted and reported, never used silently)."""
    solver = DOP853(fun, t0, np.asarray(y0, dtype=complex), t1, rtol=rtol, atol=atol, max_step=max_step)
    n = 0
    while solver.status == "running" and n < max_steps:
        solver.step()
        n += 1
        if not np.all(np.isfinite(solver.y)) or np.max(np.abs(solver.y)) > ymax:
            return IvpResult(-1, solver.t, solver.y, n)
    return IvpResult(0 if solver.status == "finished" else -1, solver.t, solver.y, n)


def eh_newton_flow(y0, smax=36.0, max_steps=600, rtol=1e-11):
    """Follow d/ds (g, lam, t) = -(Q/Qdot) (Pg, Pl, Q): along it Q(s) = Q(0) exp(-s), so the path
    ends on the singular locus Q = 0, i.e. at a branch point t_b of the flow in the complex t plane.
    A flow that does not arrive within the step budget is discarded by the caller (status -1)."""
    def f(_s, y):
        Q, Pg, Pl = eh_polys(y[0], y[1])
        w = 1 - 2 * y[1]
        qd = -(6 - 5 * w) * Pg + (24 * math.pi * w + 5 * y[0]) * (-2) * Pl
        c = -Q / qd
        return [c * Pg, c * Pl, c * Q]
    return ivp_budget(f, 0.0, y0, smax, rtol, 1e-15, max_steps, max_step=0.5, ymax=1e6)


X_IR, X_UV = -7.0, 8.6      # RG "time" x = ln(k sqrt(G0)) range of every trajectory
X_S_LO, X_S_HI = -3.5, 5.5  # range of the high-precision sample grid (Euclidean axis)
# approach distances (fractions of |Im t_b|) of the principal-sheet test; each is 1/4 of the previous one, so a
# square-root branch point gives |g - g_b| ratios -> 2 and a regular point (branch point on another sheet) -> 1.
# DISCLOSURE: the first repair draft used the first six distances; in standard mode that left one end point
# (Lambda0 G0 = -0.01, zhat = -0.0194 - 0.0033 i, another end point 0.017 away in t) 'undetermined' with ratios
# 1.56, 1.79, 1.90 still converging.  Two further distances were then added; the thresholds were not changed.
PS_FRACS = tuple(0.04 / 4 ** i for i in range(8))


def cm_widder_at(g0, l0, ncm):
    """(-1)^n z0^n D^(n)(z0)/n! (times z0^2 > 0) for n <= ncm, and the Widder functionals W_1..W_4, for
    D(z) = g(t)/z^2 at the point of the trajectory through (g0, l0); exact series algebra
    (Taylor series of the desingularised flow composed with t = t0 + (1/2) ln(1 + x))."""
    gc, _lc = flow_taylor(g0, l0, ncm, mp.pi)
    e4 = [mp.mpf(-4) ** j / mp.factorial(j) for j in range(ncm + 1)]
    dz = series_compose_log(series_mul(gc, e4, ncm), ncm)      # coefficients in x = (z - z0)/z0
    cm = [(-1) ** n * dz[n] for n in range(ncm + 1)]
    wid = []
    for kk in range(1, 5):
        if 2 * kk - 1 > ncm:
            break
        binom = [mp.binomial(kk, i) for i in range(kk + 1)] + [mp.mpf(0)] * (ncm - kk)
        wid.append((-1) ** (kk - 1) * series_mul(binom, dz, ncm)[2 * kk - 1])
    return cm, wid


def flow_taylor_direct(g0, l0, order):
    """Taylor coefficients of g(t), lam(t) from the ORIGINAL (non-desingularised) beta functions with generic
    power-series arithmetic (series products and division recurrences).  Independent of flow_taylor();
    ported from the verifier's check script.  mpmath numbers only."""
    pi = mp.pi
    g, l = [g0], [l0]
    w, iw, iw2, B1, B2, num, den, eta = ([] for _ in range(8))

    def conv(a, b, n):
        return mp.fsum(a[i] * b[n - i] for i in range(n + 1))

    for n in range(order):
        w.append((1 if n == 0 else 0) - 2 * l[n])
        if n == 0:
            iw.append(1 / w[0])
        else:
            iw.append(-mp.fsum(w[k] * iw[n - k] for k in range(1, n + 1)) / w[0])
        iw2.append(conv(iw, iw, n))
        B1.append((5 * iw[n] - 9 * iw2[n] - (7 if n == 0 else 0)) / (3 * pi))
        B2.append(-(5 * iw[n] - 6 * iw2[n]) / (12 * pi))
        num.append(conv(g, B1, n))
        den.append((1 if n == 0 else 0) - conv(g, B2, n))
        if n == 0:
            eta.append(num[0] / den[0])
        else:
            eta.append((num[n] - mp.fsum(den[k] * eta[n - k] for k in range(1, n + 1))) / den[0])
        eg = conv(eta, g, n)
        giw = conv(g, iw, n)
        egiw = mp.fsum(mp.fsum(eta[j] * g[i - j] for j in range(i + 1)) * iw[n - i] for i in range(n + 1))
        bg_n = 2 * g[n] + eg
        bl_n = conv(eta, l, n) - 2 * l[n] + (5 * giw - 4 * g[n] - mp.mpf(5) / 6 * egiw) / (2 * pi)
        g.append(bg_n / (n + 1))
        l.append(bl_n / (n + 1))
    return g, l


def stirling_first_kind(nmax):
    """Signed Stirling numbers of the first kind s(n, m), exact integers, 0 <= m <= n <= nmax."""
    S = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    S[0][0] = 1
    for n in range(1, nmax + 1):
        for m in range(1, n + 1):
            S[n][m] = S[n - 1][m - 1] - (n - 1) * S[n - 1][m]
    return S


def cm_stirling_at(g0, l0, ncm):
    """c_n = (-1)^n z^n D^(n)(z) * exp(4x), n <= ncm, from the operator identity
    z^n d^n/dz^n = prod_{j<n} (z d/dz - j), z d/dz = (1/2) d/dt:  z^n D^(n) = sum_m s(n, m) 2^-m m! F_m with
    F = g(t) exp(-4 t) and the Taylor series of flow_taylor_direct().  Independent of cm_widder_at()
    (other series, other composition formula); c_n = n! * cm_widder_at[n]."""
    gc, _lc = flow_taylor_direct(g0, l0, ncm)
    e4 = [mp.mpf(-4) ** j / mp.factorial(j) for j in range(ncm + 1)]
    F = [mp.fsum(gc[i] * e4[m - i] for i in range(m + 1)) for m in range(ncm + 1)]
    S = stirling_first_kind(ncm)
    return [(-1) ** n * mp.fsum(S[n][m] * mp.factorial(m) * F[m] / mp.mpf(2) ** m for m in range(n + 1))
            for n in range(ncm + 1)]


def first_negative(seq):
    return next((n for n, c_ in enumerate(seq) if c_ < 0), None)


def n1_trajectory(label, lam0G0, cfg, fpdata):
    """Full analysis of one RG trajectory, defined by infrared data at x = X_IR:
    g = zhat (so G0 = 1: Planck units of this trajectory) and lam = Lambda0*G0/zhat.
    Integration runs IR -> UV, the well-conditioned direction (the fixed point is UV attractive).
    Returns (data dict, list of check tuples)."""
    frg = lab_frg()
    gstar, lstar, theta, v = fpdata
    gs, ls = float(gstar), float(lstar)
    th = complex(theta)
    vd = np.array([complex(v[0]), complex(v[1])])
    vd = vd / np.linalg.norm(vd)
    out = {"label": label, "Lambda0_G0_input": lam0G0}
    checks = []
    headline = (label == "separatrix")     # the trajectory whose numbers are quoted in the claims

    def chk(name, value, tol, passed, grade="NUMERICAL", hard=False, note="", kind=None):
        checks.append((f"{label}.{name}", value, tol, passed, grade, hard, note, kind))

    def real_solution(x_ir, rtol=1e-13):
        z_ = math.exp(2 * x_ir)
        return solve_ivp(eh_rhs_real_lab(frg), [x_ir, X_UV], [z_, lam0G0 / z_], method="DOP853", rtol=rtol,
                         atol=1e-20, dense_output=True)

    z_ir = math.exp(2 * X_IR)
    y_ir = [z_ir, lam0G0 / z_ir]
    sol = real_solution(X_IR)
    y_uv = sol.y[:, -1]
    reached = (sol.status == 0 and abs(y_uv[0] - gs) < 2e-3 and abs(y_uv[1] - ls) < 2e-3)
    eta_ir = eh_betas(y_ir[0], y_ir[1])[2]
    chk("trajectory_connects_IR_to_fixed_point",
        {"x_IR": X_IR, "x_UV": X_UV, "g_UV_minus_gstar": float(y_uv[0] - gs), "lam_UV_minus_lamstar": float(y_uv[1] - ls),
         "eta_N_at_x_IR": float(eta_ir), "solver_status": int(sol.status)},
        "|g - g*|, |lam - lam*| < 2e-3 at x_UV", reached, hard=True,
        note="integrated with critical_point_audit.frg_eh_betas (scipy DOP853, rtol 1e-13); G0 := G_k at x_IR, where "
             "|eta_N| < 1e-5, defines the Planck units")
    if not reached:
        return out, checks

    # --- eta_N along the trajectory: eta_N = d ln G_k / d ln k (exact sign: T4) ---------------------
    n_eta = cfg["n1_eta_points"]
    xs_eta = np.linspace(X_IR, X_UV, n_eta)
    yy = sol.sol(xs_eta)
    etas = np.array([eh_betas(a, b)[2] for a, b in zip(yy[0], yy[1])])
    Qs = np.array([eh_polys(a, b)[0] for a, b in zip(yy[0], yy[1])])
    frac_neg = float(np.mean(etas < 0))
    out["eta"] = {"eta_min": float(etas.min()), "eta_max": float(etas.max()), "scales": n_eta,
                  "min_g": float(yy[0].min()), "min_Q": float(Qs.min())}
    chk("eta_N_negative_along_whole_trajectory",
        dict(out["eta"], **{"fraction_of_RG_time_with_eta<0": frac_neg}),
        f"eta_N < 0, g > 0 and Q > 0 at all {n_eta} sampled scales",
        frac_neg == 1.0 and bool(np.all(yy[0] > 0)) and bool(np.all(Qs > 0)), grade="REFUTED_OR_OBSTRUCTION", hard=True,
        note="d/dz[z D(z)] = eta_N G_k/(2 k^2) < 0: the T3(b) necessary condition fails at EVERY Euclidean momentum "
             "for D(p^2) = G_k|_(k=p)/p^2 (no continuation needed).  The sign is exact within the truncation (T4): this "
             "check samples the hypotheses g > 0, Q > 0 of that theorem along the numerical trajectory.")

    # --- arbitrary precision Taylor integration; cross-check of the lab-driven DOP853 run --------
    order, tol = cfg["n1_order"], mp.mpf(10) ** cfg["n1_tol_exp"]
    n_s = cfg["n1_grid_n"]
    xs_s = [mp.mpf(X_S_LO) + (mp.mpf(X_S_HI) - mp.mpf(X_S_LO)) * i / (n_s - 1) for i in range(n_s)]
    grid_step = float(xs_s[1] - xs_s[0])
    t_w0 = time.time()
    _g, _l, samp, nsteps = taylor_integrate_mp(mp.mpf(y_ir[0]), mp.mpf(y_ir[1]), mp.mpf(X_IR), xs_s[-1],
                                               order, tol, samples=xs_s)
    dev = 0.0
    for xq in xs_s:
        yd = sol.sol(float(xq))
        dev = max(dev, abs(float(samp[xq][0]) - yd[0]) / abs(yd[0]),
                  abs(float(samp[xq][1]) - yd[1]) / (abs(yd[1]) + 1e-3))
    out["mp_taylor"] = {"order": order, "tol": float(tol), "dps": mp.mp.dps, "steps": nsteps, "samples": n_s,
                        "sample_grid": [X_S_LO, X_S_HI, grid_step], "seconds": time.time() - t_w0}
    chk("mp_taylor_vs_dop853_lab_flow", dev, 1e-9, dev < 1e-9, hard=True,
        note=f"max relative deviation of (g, lam) at {n_s} scales between the mpmath Taylor-series integrator (replica "
             "betas, desingularised recurrences) and scipy DOP853 driven by the lab's frg_eh_betas")

    # --- continuation to complex momenta by integrating the flow in complex RG time ----------------
    def vertical(xv, phimax=math.pi / 2, rtol=1e-11, atol=1e-14, s_=None, max_steps=3000):
        y_r = (sol if s_ is None else s_).sol(xv).astype(complex)
        return ivp_budget(eh_rhs_complex(-1j), 0.0, y_r, phimax, rtol, atol, max_steps=max_steps)

    def vertical_img(xv):
        """Im g(x - i pi/2); raises if the path integration fails (never returns a silent NaN)."""
        rv_ = vertical(xv)
        if rv_.status != 0:
            raise RuntimeError(f"vertical continuation failed at x = {xv}")
        return rv_.y[0, -1].imag

    xs_rho = np.linspace(-3.0, 8.5, cfg["n1_rho_points"])
    rho = np.full(len(xs_rho), np.nan)
    for i, xv in enumerate(xs_rho):
        r = vertical(xv)
        if r.status == 0:
            rho[i] = r.y[0, -1].imag / (math.pi * math.exp(4 * xv))
    n_rho_failed = int(np.sum(np.isnan(rho)))
    out["rho_arc_failed_points"] = n_rho_failed

    # branch points: Newton flow from seeds on and below the Euclidean axis
    found, n_flows, n_discarded, n_seed_failed = [], 0, 0, 0
    for xv in np.linspace(-2.0, 5.0, cfg["n1_newton_seeds"]):
        for dphi in (0.0, 0.05, 0.3, 0.6, 1.0, 1.4):
            if dphi == 0.0:
                yr = sol.sol(xv)
                y_seed = [yr[0], yr[1], complex(xv, 0.0)]
            else:
                rv = vertical(xv, phimax=dphi)
                if rv.status != 0:
                    n_seed_failed += 1          # counted and reported (the seed would lie behind a singularity)
                    continue
                y_seed = [rv.y[0, -1], rv.y[1, -1], complex(xv, -dphi)]
            rn = eh_newton_flow(y_seed)
            n_flows += 1
            yb = rn.y[:, -1]
            if rn.status == 0 and np.all(np.isfinite(yb)) and abs(eh_polys(yb[0], yb[1])[0]) < 1e-9:
                found.append((complex(yb[2]), complex(yb[0]), complex(yb[1])))
            else:
                n_discarded += 1
    clusters = []
    for tb, gb, lb in found:
        for c in clusters:
            if abs(c["t_b"] - tb) < 1e-5:
                c["hits"] += 1
                break
        else:
            clusters.append({"t_b": tb, "g_b": gb, "lam_b": lb, "hits": 1})
    clusters.sort(key=lambda c: abs(c["t_b"].imag))

    def principal_sheet_test(tb, gb):
        """Approach t_b along the straight vertical path from the Euclidean axis (the arc |p^2| = const) at the
        eight distances PS_FRACS.  Verdict fixed BEFORE looking at any result, from the local behaviour of an
        analytic ODE: at a square-root branch point |g - g_b| ~ d^(1/2) (ratio per factor 4 -> 2) and |Q| -> 0;
        if t_b is a branch point of another sheet only, the path ends at a regular point (ratio -> 1)."""
        dists, qabs, ok_status = [], [], True
        for frac in PS_FRACS:
            rv_ = vertical(tb.real, phimax=abs(tb.imag) * (1 - frac), rtol=1e-13, atol=1e-18, max_steps=8000)
            if rv_.status != 0:
                ok_status = False
                dists.append(float("nan"))
                qabs.append(float("nan"))
                continue
            dists.append(float(abs(rv_.y[0, -1] - gb)))
            qabs.append(float(abs(eh_polys(rv_.y[0, -1], rv_.y[1, -1])[0])))
        ratios = [dists[i] / dists[i + 1] if dists[i + 1] > 0 else float("nan") for i in range(len(dists) - 1)]
        finite = ok_status and all(math.isfinite(q_) for q_ in dists + qabs + ratios)
        q_decreasing = bool(finite and all(qabs[i] > qabs[i + 1] for i in range(2, len(qabs) - 1)))
        sqrt_scaling = bool(finite and abs(ratios[-1] - 2) < 0.1 and abs(ratios[-2] - 2) < 0.2)
        regular = bool(finite and abs(ratios[-1] - 1) < 0.1 and abs(ratios[-2] - 1) < 0.2)
        verdict = "principal" if (sqrt_scaling and q_decreasing) else ("other_sheet" if regular else "undetermined")
        return {"approach_fractions_of_|Im t_b|": list(PS_FRACS), "|g - g_b|": dists, "|Q|": qabs,
                "ratios_per_factor_4 (2 = square root, 1 = regular point)": ratios,
                "all_paths_integrated": bool(ok_status), "|Q|_decreasing_over_last_six": q_decreasing,
                "verdict": verdict, "on_principal_sheet": verdict == "principal"}

    bps = []
    for c in clusters:
        tb = c["t_b"]
        zb = cmath.exp(2 * tb)
        vis = None
        if -math.pi / 2 - 1e-9 < tb.imag < 0 and X_IR < tb.real < X_UV:
            vis = principal_sheet_test(tb, c["g_b"])
        bps.append({"t_b": tb, "zhat_b": zb, "abs_zhat_b": abs(zb),
                    "arg_zhat_b_over_pi": cmath.phase(zb) / math.pi, "Im_t_b_over_pi": tb.imag / math.pi,
                    "g_b": c["g_b"], "lam_b": c["lam_b"], "newton_hits": c["hits"], "principal_sheet_test": vis})
    out["branch_points"] = bps
    tested = [b for b in bps if b["principal_sheet_test"]]
    principal = [b for b in tested if b["principal_sheet_test"]["on_principal_sheet"]]
    undetermined = [b for b in tested if b["principal_sheet_test"]["verdict"] == "undetermined"]
    rhp = [b for b in principal if b["zhat_b"].real > 0]
    smallest = min(principal, key=lambda b: b["abs_zhat_b"]) if principal else None
    brief = lambda b: {"zhat_b": b["zhat_b"], "abs": b["abs_zhat_b"], "arg_deg": 180 * b["arg_zhat_b_over_pi"],
                       "t_b": b["t_b"], "newton_hits": b["newton_hits"],
                       "last_two_ratios": b["principal_sheet_test"]["ratios_per_factor_4 (2 = square root, 1 = regular point)"][-2:]}
    out["principal_sheet_branch_points"] = [brief(b) for b in principal]
    out["first_principal_branch_point_(nearest_in_angle_to_Euclidean_axis)"] = brief(principal[0]) if principal else None
    out["smallest_modulus_principal_branch_point"] = brief(smallest) if smallest else None
    chk("complex_branch_points_on_principal_sheet",
        {"count_found_total": len(bps), "count_tested_(-pi/2 < Im t_b < 0)": len(tested),
         "count_on_principal_sheet": len(principal), "count_undetermined": len(undetermined),
         "newton_flows_started": n_flows, "newton_flows_discarded_(no convergence within step budget)": n_discarded,
         "seeds_skipped_(vertical path to the seed failed)": n_seed_failed,
         "principal_sheet_list": out["principal_sheet_branch_points"],
         "nearest_in_angle": out["first_principal_branch_point_(nearest_in_angle_to_Euclidean_axis)"],
         "smallest_modulus": out["smallest_modulus_principal_branch_point"],
         "count_in_right_half_plane": len(rhp)},
        "Q = 0 reached to 1e-9 by Newton flow; eight-distance approach along the straight path from the Euclidean axis: "
        "last two |g - g_b| ratios within 0.1 and 0.2 of 2 and |Q| decreasing over the last six distances; at least "
        "one such branch point",
        len(principal) >= 1, grade="REFUTED_OR_OBSTRUCTION", hard=True,
        note="square-root branch points of D(p^2) at complex p^2 (plus complex conjugates): T3(d) fails, so this object "
             "has no Kallen-Lehmann representation, not even with a signed rho.  They lie on Q = 0, where eta_N = g Ne/Q "
             "diverges, i.e. where the truncation is outside its domain of validity: existence and type are "
             "truncation-artefact candidates.  Searches that did not converge are discarded and counted, so the list "
             "is not guaranteed complete.")
    chk("branch_point_classification_complete",
        {"undetermined": [{"t_b": b["t_b"], "zhat_b": b["zhat_b"],
                           "ratios": b["principal_sheet_test"]["ratios_per_factor_4 (2 = square root, 1 = regular point)"]}
                          for b in undetermined]},
        "every end point of the Newton flow with -pi/2 < Im t_b < 0 is classified 'principal' or 'other_sheet'",
        len(undetermined) == 0,
        note="an 'undetermined' end point is neither counted as a principal-sheet branch point nor excluded")

    if principal:
        tb = principal[0]["t_b"]
        # ---- error estimate of the quoted location: other tolerances, other infrared starting scales ----
        def relocate(s_, rtol_path, rtol_newton):
            if s_.status != 0:                 # the real trajectory of this variant did not reach x_UV
                return None
            rv_ = vertical(tb.real, phimax=0.7 * abs(tb.imag), rtol=rtol_path, atol=1e-18, s_=s_, max_steps=8000)
            if rv_.status != 0:
                return None
            rn_ = eh_newton_flow([rv_.y[0, -1], rv_.y[1, -1], complex(tb.real, 0.7 * tb.imag)], rtol=rtol_newton)
            yb_ = rn_.y[:, -1]
            if rn_.status != 0 or not np.all(np.isfinite(yb_)) or abs(eh_polys(yb_[0], yb_[1])[0]) > 1e-9:
                return None
            return complex(yb_[2])
        variants = {"path rtol 1e-13, Newton rtol 1e-12 (same trajectory)": relocate(sol, 1e-13, 1e-12),
                    "everything at rtol 1e-9 (trajectory, path, Newton)": relocate(real_solution(X_IR, rtol=1e-9), 1e-9, 1e-9)}
        for x_alt in cfg["n1_ir_variants"]:
            variants[f"infrared data imposed at x = {x_alt} instead of {X_IR}"] = relocate(real_solution(x_alt), 1e-11, 1e-11)
        stab = {}
        for nm, tv in variants.items():
            stab[nm] = None if tv is None else {"t_b": tv, "|delta t_b|": abs(tv - tb),
                                                "rel_shift_of_zhat_b": abs(cmath.exp(2 * (tv - tb)) - 1)}
        num_keys = [k_ for k_ in stab if "rtol" in k_]
        ir_keys = [k_ for k_ in stab if "infrared" in k_]
        all_found = all(sv is not None for sv in stab.values())
        num_err = max((stab[k_]["rel_shift_of_zhat_b"] for k_ in num_keys if stab[k_]), default=float("nan"))
        ir_err = max((stab[k_]["rel_shift_of_zhat_b"] for k_ in ir_keys if stab[k_]), default=float("nan"))
        out["branch_point_stability"] = {"variants": stab, "numerical_rel_error_of_zhat_b": num_err,
                                         "definition_rel_ambiguity_of_zhat_b_(IR start)": ir_err}
        chk("branch_point_location_stability", out["branch_point_stability"],
            "first principal-sheet branch point re-located in every variant; relative shift of zhat_b < 1e-6 under "
            "tolerance changes and < 1e-4 under moving the infrared starting scale",
            all_found and num_err < 1e-6 and ir_err < 1e-4, hard=True,
            note="honest error of the quoted location: 'numerical' = integration tolerances; 'definition' = the "
                 "trajectory (and its Planck unit G0 := G_k at the starting scale) is specified by infrared data at a "
                 "finite scale, so moving that scale changes the object slightly")

        # ---- monodromy around the first principal-sheet branch point, with a non-enclosing control loop ----
        others = [abs(b["t_b"] - tb) for b in bps if b["t_b"] != tb] + [2 * abs(tb.imag)]   # incl. mirror image
        rad = min(0.05, 0.2 * min(others))            # every other end point is at least 5 radii away

        def loop(centre):
            start = centre + rad
            r1 = vertical(start.real, phimax=abs(start.imag), rtol=1e-12, atol=1e-16, max_steps=8000)
            if r1.status != 0:
                return None

            def circ(ang, y):
                bg, bl, _ = eh_betas(y[0], y[1])
                dt = 1j * rad * cmath.exp(1j * ang)
                return [dt * bg, dt * bl]
            r2 = solve_ivp(circ, [0, 4 * math.pi], r1.y[:, -1], method="DOP853", rtol=1e-12, atol=1e-16,
                           t_eval=[2 * math.pi, 4 * math.pi])
            if r2.status != 0 or r2.y.shape[1] != 2:
                return None
            return float(abs(r2.y[0, 0] - r1.y[0, -1])), float(abs(r2.y[0, 1] - r1.y[0, -1]))
        enc, ctrl = loop(tb), loop(tb + 2.5 * rad)
        chk("monodromy_first_branch_point",
            {"radius_in_t": rad, "enclosing_loop_|g(2 pi) - g(0)|, |g(4 pi) - g(0)|": enc,
             "control_loop_(centre t_b + 2.5 radii, not enclosing)_|g(2 pi) - g(0)|, |g(4 pi) - g(0)|": ctrl},
            "loop of radius min(0.05, 0.2 * distance to the nearest other end point or mirror image) around t_b: one "
            "turn changes g by > 1e-3, two turns return to 1e-6; control loop of the same radius not enclosing t_b: "
            "one turn returns to 1e-6; all path integrations must succeed",
            (enc is not None and ctrl is not None and enc[0] > 1e-3 and enc[1] < 1e-6 and ctrl[0] < 1e-6), hard=True,
            note="direct numerical demonstration of two-sheeted (square-root) multivaluedness around t_b; the control "
                 "loop shows that the change after one turn is not integration drift")

        # independent location of the same branch point from REAL Taylor coefficients (Mercer-Roberts)
        nmr = cfg["n1_cm_order"]
        xq = min(xs_s, key=lambda q: abs(float(q) - tb.real))
        gc_mr, _lc = flow_taylor(samp[xq][0], samp[xq][1], nmr + 1, mp.pi)
        R_mr, cos_mr = mercer_roberts_sqrt(gc_mr, nmr)
        tb_mr = complex(float(xq) + float(R_mr * cos_mr), -float(R_mr * mp.sqrt(1 - cos_mr ** 2)))
        s_rel = mp.mpc(tb.real - float(xq), tb.imag)
        R_st, cos_st = mercer_roberts_sqrt(sqrt_quadratic_taylor(s_rel, nmr + 1), nmr)
        selftest_err = float(abs(mp.mpc(R_st * cos_st, -R_st * mp.sqrt(1 - cos_st ** 2)) - s_rel) / abs(s_rel))
        mr_err = abs(tb_mr - tb) / abs(tb - float(xq))
        chk("branch_point_from_real_taylor_coefficients",
            {"expansion_point_x": float(xq), "order": nmr, "t_b_mercer_roberts": tb_mr, "t_b_newton_flow": tb,
             "relative_difference": float(mr_err), "estimator_selftest_rel_err_on_exact_sqrt_function": selftest_err},
            "relative difference < 1e-2 (estimator self-test error reported alongside)", mr_err < 1e-2,
            note="uses only the high-precision Taylor coefficients of g(x) at a Euclidean point (radius of convergence "
                 "and angle of the nearest singularity pair); completely independent of the complex-path integrations. "
                 "Mercer-Roberts formula recalled, self-tested here on an exact square-root function.")

    # log-periodic sequence of branch points generated by the complex critical exponents
    # Selection rule (stated here, applied mechanically): start from the first principal-sheet branch point and
    # append, repeatedly, the end point of the Newton flow nearest to (last member + predicted spacing) if it lies
    # within 10% of |predicted spacing| of that target.  DISCLOSURE: the builder selected members by
    # |g_b - g_b(first)| < 0.1 and omitted the check when fewer than two were found; that rule found one member
    # only for Lambda0 G0 = -1 and -5 (their first member is not yet in the asymptotic regime).  The selection was
    # changed to the present one after seeing this; the 1% gate on the last spacing is unchanged.
    pred = -2j * math.pi / np.conj(th)
    seq = [principal[0]] if principal else []
    while seq:
        target = seq[-1]["t_b"] + pred
        rest_ = [b for b in bps if all(b is not m_ for m_ in seq)]
        cand = min(rest_, key=lambda b: abs(b["t_b"] - target)) if rest_ else None
        if cand is None or abs(cand["t_b"] - target) > 0.1 * abs(pred):
            break
        seq.append(cand)
    spac = [seq[i + 1]["t_b"] - seq[i]["t_b"] for i in range(len(seq) - 1)]
    spac_err = [float(abs(s_ - pred) / abs(pred)) for s_ in spac]
    err_last = spac_err[-1] if spac_err else None
    chk("log_periodic_branch_point_spacing",
        {"members_of_the_sequence_found": len(seq), "members_t_b": [b["t_b"] for b in seq],
         "members_zhat_b": [b["zhat_b"] for b in seq], "members_g_b": [b["g_b"] for b in seq],
         "spacings_in_t": spac, "rel_err_of_each_spacing": spac_err,
         "prediction_-2 pi i/conj(theta)": complex(pred),
         "predicted_geometric_ratio_in_p2": cmath.exp(2 * pred), "rel_err_of_last_spacing": err_last},
        "a chain of at least two members (first principal-sheet branch point, then nearest Newton-flow end point "
        "within 10% of the predicted position, repeated) and the LAST spacing within 1% of -2 pi i / conj(theta)",
        err_last is not None and err_last < 1e-2, hard=headline,
        note="the complex critical exponents produce a log-periodic sequence of branch points that winds through the "
             "sheets towards |p^2| -> infinity; the spacing is an asymptotic prediction of the linearised flow "
             "(not a theorem), tested here on the members found by the Newton flow.  Members beyond the negative "
             "axis (Im t_b < -pi/2) are on further sheets and are not principal-sheet branch points.")
    out["branch_point_sequence_spacings"] = spac

    # spiral in rho_arc at large s: compare with the analytically continued linearised flow
    x1 = 8.0
    yr = sol.sol(x1)
    M = 2 * np.array([[vd[0].real, -vd[0].imag], [vd[1].real, -vd[1].imag]])
    are, aim = np.linalg.solve(M, np.array([yr[0] - gs, yr[1] - ls]))
    amp = complex(are, aim)
    lin_err, spiral_error = [], None
    x_last_bp = max([b["t_b"].real for b in principal], default=0.0)
    zeros, gaps = [], []
    try:
        for xv in (5.0, 6.0, 7.0, 8.0):
            tau = (xv - x1) - 1j * math.pi / 2
            pred_g = amp * cmath.exp(-th * tau) * vd[0] + np.conj(amp) * cmath.exp(-np.conj(th) * tau) * np.conj(vd[0])
            rv = vertical(xv)
            if rv.status != 0:
                raise RuntimeError(f"vertical continuation failed at x = {xv}")
            lin_err.append({"x": xv, "numeric_g_minus_gstar": complex(rv.y[0, -1] - gs), "linearised": complex(pred_g),
                            "rel_err": float(abs(rv.y[0, -1] - gs - pred_g) / abs(pred_g))})
        big = (xs_rho > x_last_bp + 0.6) & np.isfinite(rho)
        sgn, xz = np.sign(rho[big]), xs_rho[big]
        for i in range(len(sgn) - 1):
            if sgn[i] * sgn[i + 1] < 0:      # refine the sign change of Im g(x - i pi/2) by bisection
                zeros.append(float(sp_brentq(vertical_img, xz[i], xz[i + 1], xtol=1e-9)))
        gaps = [float(q) for q in np.diff(zeros)]
    except (RuntimeError, ValueError) as exc:        # recorded in the check below, which then fails
        spiral_error = repr(exc)
    half_period = math.pi / abs(th.imag)
    ok_spiral = (spiral_error is None and len(zeros) >= 3 and abs(gaps[-1] - half_period) < 0.02 * half_period
                 and lin_err[-1]["rel_err"] < 0.05)
    chk("spiral_log_periodic_sign_oscillation_of_rho",
        {"zero_crossings_x": zeros, "gaps": gaps, "predicted_gap_pi/Im(theta)": half_period,
         "amplification_factor_exp(pi*Im(theta)/2)": math.exp(math.pi * abs(th.imag) / 2),
         "linearised_flow_check": lin_err, "error": spiral_error},
        "at least three sign changes beyond the last principal-sheet branch point (x <= 8.5), last gap within 2% of "
        "pi/Im(theta); analytically continued linearised flow within 5% of the numerical continuation at x = 8",
        ok_spiral, grade="NUMERICAL", hard=headline,
        note="for s -> infinity rho_arc(s) ~ s^(-2-Re(theta)/2) cos((Im(theta)/2) ln s + const): the arc-continued "
             "density of D = g/p^4 changes sign every pi/Im(theta) in ln k (asymptotic statement from the linearised "
             "flow).  The argument works for THIS object because its fixed-point term g*/p^4 has no discontinuity on "
             "the negative axis, so the oscillating subleading term decides the sign; for an improved quantity whose "
             "leading term has a non-integer power or a logarithm the leading discontinuity has a definite sign and "
             "dominates.  Complex critical exponents are themselves truncation dependent (real once C^2 is included: "
             "arXiv:0901.2984 eq. (13)).")
    finite = np.isfinite(rho)
    step = max(1, len(xs_rho) // 60)
    out["rho_arc"] = {"x": [float(q) for q in xs_rho[::step]], "shat": [float(math.exp(2 * q)) for q in xs_rho[::step]],
                      "rho": [float(q) if math.isfinite(q) else None for q in rho[::step]]}
    loud = finite & (np.abs(rho) > 1e-7 * np.exp(-4 * xs_rho))
    s_first = float(np.exp(2 * xs_rho[loud][0])) if np.any(loud) else None
    neg_frac = float(np.mean(rho[loud] < 0)) if np.any(loud) else None
    chk("rho_arc_sign_structure",
        {"rho_arc_is_zero_below_shat": s_first, "fraction_of_log_s_grid_with_rho<0_above_that": neg_frac,
         "min_rho": float(np.nanmin(rho)) if np.any(finite) else None,
         "max_rho": float(np.nanmax(rho)) if np.any(finite) else None,
         "grid_points": len(xs_rho), "integrator_failures": n_rho_failed},
        "continuation along |p^2| = const arcs (complex DOP853, rtol 1e-11): rho_arc < 0 on part of the axis, and at "
        "most 2% of the arcs fail to integrate",
        neg_frac is not None and neg_frac > 0 and n_rho_failed <= 0.02 * len(xs_rho),
        grade="NUMERICAL", hard=headline,
        note="rho_arc(s) := Im D(-s - i0)/pi with D continued from the Euclidean axis at fixed |p^2|; it jumps at "
             "s = |z_b| of each principal-sheet branch point and is negative on part of the axis.  It is not a spectral "
             "function (no canonical sheet exists once there are complex branch points).")

    # --- pole on the negative real axis of the continuation from the infrared ---------------------------
    def rotate(xrot):
        """Rotate onto the negative real p^2 axis at radius exp(2 xrot); returns (g, lam, relative imaginary leak)."""
        rv_ = vertical(xrot, rtol=1e-13, atol=1e-24, max_steps=8000)
        if rv_.status != 0:
            return None
        g_, l_ = rv_.y[0, -1], rv_.y[1, -1]
        leak = max(abs(g_.imag) / abs(g_), abs(l_.imag) / abs(l_) if abs(l_) > 1e-12 * abs(g_) else 0.0)
        return float(g_.real), float(l_.real), float(leak)

    def rhs_poly(_t, y):
        Q, Pg, Pl = eh_polys(y[0], y[1])
        return [Pg / Q, Pl / Q]

    def ev_big(_t, y):
        return abs(y[0]) - 1e8
    ev_big.terminal = True

    def ev_u(_x, Y):
        return Y[0]
    ev_u.terminal = True

    # Rotation radii.  "From the infrared" means: rotate onto the negative axis at a radius BELOW every
    # principal-sheet branch point, then follow the negative axis outwards.  The three radii are -6, the midpoint
    # and x_hi := min(-3, x_low - 0.5), where x_low is the smallest Re t_b among the Newton-flow end points in the
    # lower half plane that are not classified 'other_sheet'.  DISCLOSURE: the builder and the first repair draft
    # used the fixed radii -6, -4.5, -3; in a tuning run the trajectory Lambda0 G0 = -0.001, which has a
    # principal-sheet pair at zhat = -0.0020 -+ 0.0001 i (x = -3.11), then failed the reality gate (the radius
    # x = -3 lies outside that pair, i.e. on another sheet).  For every trajectory with x_low > -2.5 the radii are
    # unchanged.
    pole, pole_ok, pole_msg = None, False, ""
    low_bp = [b["t_b"].real for b in tested if b["principal_sheet_test"]["verdict"] != "other_sheet"]
    x_low = min(low_bp) if low_bp else None
    x_hi = -3.0 if x_low is None else min(-3.0, x_low - 0.5)
    x_rots = (-6.0, 0.5 * (-6.0 + x_hi), x_hi)
    rots = {xr: rotate(xr) for xr in x_rots} if x_hi > -5.5 else {}
    if not rots:
        pole_msg = "a principal-sheet branch point lies below x = -5: no room for three rotation radii above x_IR"
    elif any(rv_ is None for rv_ in rots.values()):
        pole_msg = "rotation onto the negative axis failed"
    else:
        leak_max = max(rv_[2] for rv_ in rots.values())
        # method 1: integrate (g, lam) along the negative axis until |g| = 1e8; fit g = C/(x_c - x)
        rr = solve_ivp(rhs_poly, [x_hi, 8.0], [rots[x_hi][0], rots[x_hi][1]], method="DOP853",
                       rtol=1e-12, atol=1e-14, events=[ev_big])
        # method 2: integrate (u, r) = (1/g, lam/g), regular through the pole, from three rotation radii
        ur_rows = []
        for xr, (g0_, l0_, lk_) in rots.items():
            ru = solve_ivp(lambda _x, Y: list(eh_ur_rhs(Y[0], Y[1])), [xr, 8.0], [1 / g0_, l0_ / g0_],
                           method="DOP853", rtol=1e-13, atol=1e-16, events=[ev_u])
            if ru.status != 1 or len(ru.t_events[0]) == 0:
                ur_rows.append({"rotation_x": xr, "rel_imag_leak": lk_, "found": False})
                continue
            xc_ = float(ru.t_events[0][0])
            rc_ = float(ru.y_events[0][0][1])
            C_ = -1.0 / eh_ur_rhs(0.0, rc_)[0]
            beyond = solve_ivp(lambda _x, Y: list(eh_ur_rhs(Y[0], Y[1])), [xc_, xc_ + 0.05], [0.0, rc_],
                               method="DOP853", rtol=1e-12, atol=1e-16)
            ur_rows.append({"rotation_x": xr, "rel_imag_leak": lk_, "found": True, "x_c": xc_,
                            "shat_c": math.exp(2 * xc_), "C": C_, "residue_of_D_hat": 2 * C_ / math.exp(2 * xc_),
                            "lam_over_g_at_pole": rc_,
                            "u_at_x_c+0.05_(regular continuation through the pole)":
                                float(beyond.y[0, -1]) if beyond.status == 0 else None})
        if rr.status != 1:
            pole_msg = f"method 1: no blow-up |g| > 1e8 on the negative axis for x < 8 (status {rr.status})"
        elif not all(row["found"] for row in ur_rows):
            pole_msg = "method 2: no zero of u = 1/g found from at least one rotation radius"
        else:
            Cs, xcs, targets = [], [], (1e3, 1e4, 1e5, 1e6, 1e7)
            for gtarget in targets:
                j = int(np.argmax(np.abs(rr.y[0]) >= gtarget))
                xj, gj = rr.t[j], rr.y[0, j]
                bg = rhs_poly(0.0, [gj, rr.y[1, j]])[0]
                Cj = gj * gj / bg                      # simple pole g = C/(x_c - x)  =>  dg/dx = g^2/C
                Cs.append(float(Cj))
                xcs.append(float(xj + Cj / gj))
            s_c = math.exp(2 * xcs[-1])
            res1 = 2 * Cs[-1] / s_c
            s2 = [row["shat_c"] for row in ur_rows]
            res2 = [row["residue_of_D_hat"] for row in ur_rows]
            spread_pos = (max(s2) - min(s2)) / abs(s2[-1])
            spread_res = (max(res2) - min(res2)) / abs(res2[-1])
            m12_pos = abs(s_c - s2[-1]) / s2[-1]
            m12_res = abs(res1 - res2[-1]) / abs(res2[-1])
            rc = ur_rows[-1]["lam_over_g_at_pole"]
            C_formula = -(3 * math.pi / 7) * (1 - 5 / (24 * math.pi * rc))
            pole = {"shat_c": s2[-1], "residue_of_D_hat": res2[-1], "x_c": ur_rows[-1]["x_c"],
                    "lam_over_g_at_pole": rc,
                    "method_1_blow_up_fit": {"shat_c": s_c, "residue_of_D_hat": res1, "x_c_estimates": xcs,
                                             "C_estimates_at_|g|=1e3..1e7": Cs},
                    "method_2_regular_(u,r)_system": ur_rows,
                    "rel_spread_over_three_rotation_radii": {"shat_c": spread_pos, "residue": spread_res},
                    "method_1_vs_method_2_rel_diff": {"shat_c": m12_pos, "residue": m12_res},
                    "C_from_closed_formula_T4(d)": C_formula,
                    "C_formula_vs_blow_up_fit_rel_diff": abs(C_formula - Cs[-1]) / abs(C_formula),
                    "max_rel_imag_leak_after_rotation": leak_max,
                    "rotation_radii_x": list(x_rots),
                    "smallest_x_of_a_lower_half_plane_end_point_not_on_another_sheet": x_low}
            pole_ok = (leak_max < 1e-8 and spread_pos < 1e-7 and spread_res < 1e-6 and m12_pos < 1e-6
                       and m12_res < 1e-5 and pole["C_formula_vs_blow_up_fit_rel_diff"] < 1e-5
                       and abs(Cs[-1] - Cs[-2]) < 1e-3 * abs(Cs[-1]) and res2[-1] < 0)
    chk("negative_axis_pole_of_IR_continuation", pole if pole is not None else {"error": pole_msg},
        "rotation radii below every principal-sheet branch point found (rule in the code comment, fixed before the "
        "run); function real on the negative axis after the rotation (relative imaginary part < 1e-8 at three radii); pole "
        "found by both ODE formulations; three rotation radii agree to 1e-7 (position) and 1e-6 (residue); blow-up fit "
        "and regular (u, r) system agree to 1e-6 and 1e-5; closed formula for C agrees to 1e-5; residue < 0",
        pole_ok, grade="NUMERICAL", hard=True,
        note="on the continuation along the negative real p^2 axis from the infrared, D has a simple pole at timelike "
             "p^2 = -shat_c M_Pl^2 with NEGATIVE residue (the analogue of the pole of the one-loop model N1(a) at "
             "shat = g*).  This sheet is NOT canonical: where a conjugate pair of branch points lies next to the "
             "negative axis the path passes between them.  The pole is a numerical fact about this one continuation "
             "of one scheme-dependent object and adds no obstruction beyond the branch points.")
    out["ir_sheet_pole"] = pole
    if pole is not None:
        # principal-sheet branch points inside the half disc |z| < shat_c (context for the comparison with SPM)
        out["principal_branch_points_with_modulus_below_shat_c"] = [
            {"zhat_b": b["zhat_b"], "abs": b["abs_zhat_b"],
             "angle_from_negative_axis_deg": 180 - abs(180 * b["arg_zhat_b_over_pi"])}
            for b in principal if b["abs_zhat_b"] < pole["shat_c"]]

    # --- Euclidean-axis tests: Widder k = 1 and DENSE scan of complete monotonicity -----------------------
    ncm = cfg["n1_cm_order"]
    t_cm0 = time.time()
    coarse, w1_all_neg, wid_rows = [], True, []
    for i, xq in enumerate(xs_s):
        cm, wid = cm_widder_at(samp[xq][0], samp[xq][1], ncm)
        coarse.append((xq, first_negative(cm)))
        w1_all_neg &= bool(wid[0] < 0)
        if i % max(1, (n_s - 1) // 12) == 0:
            wid_rows.append({"x": float(xq), "widder_signs_k1_4": [int(mp.sign(w_)) for w_ in wid]})
    chk("widder_k1_violated_on_euclidean_axis",
        {"points": len(coarse), "x_range_and_step": [X_S_LO, X_S_HI, grid_step], "all_W1_negative": w1_all_neg,
         "widder_signs_k1_4_at_selected_points": wid_rows},
        "W_1 = d/dz[z D] < 0 at every point of the sample grid", w1_all_neg, grade="REFUTED_OR_OBSTRUCTION", hard=True,
        note="x G(x) strictly decreasing at every tested point (consistent with the exact statement T4)")

    def profile(rows):
        prof = {}
        for xq_, f_ in rows:
            prof.setdefault(f_, []).append(float(xq_))
        return prof

    prof_c = profile(coarse)
    with_viol = [(f_, xq_) for xq_, f_ in coarse if f_ is not None]
    best_c = min(with_viol, key=lambda p_: (p_[0], p_[1])) if with_viol else None
    fine, cm_res = [], None
    if best_c is not None:
        hw, st = mp.mpf(cfg["n1_cm_halfwidth"]), mp.mpf(cfg["n1_cm_fine"])
        x_lo_f, x_hi_f = max(xs_s[0], best_c[1] - hw), min(xs_s[-1], best_c[1] + hw)
        x_start = max(q for q in xs_s if q <= x_lo_f)
        xs_f = [x_lo_f + st * i for i in range(int(mp.floor((x_hi_f - x_lo_f) / st)) + 1)]
        _g, _l, samp_f, _n = taylor_integrate_mp(samp[x_start][0], samp[x_start][1], x_start, xs_f[-1], order, tol,
                                                 samples=xs_f)
        n_fine_cap = min(ncm, best_c[0] + 12)     # orders above the coarse minimum + 12 are irrelevant for the minimum
        for xq in xs_f:
            cm, _w = cm_widder_at(samp_f[xq][0], samp_f[xq][1], n_fine_cap)
            fine.append((xq, first_negative(cm)))
        fine_viol = [(f_, xq_) for xq_, f_ in fine if f_ is not None]
        best_f = min(fine_viol, key=lambda p_: (p_[0], p_[1])) if fine_viol else None
        best = best_f if (best_f is not None and best_f[0] <= best_c[0]) else best_c
        nb, xb = best
        gb_, lb_ = (samp_f[xb] if xb in samp_f else samp[xb])
        prof_f = profile(fine)
        same = sorted(prof_f.get(nb, []))
        cm_b, _w = cm_widder_at(gb_, lb_, nb + 2)
        with mp.workdps(2 * mp.mp.dps):          # same series algebra at doubled working precision
            cm_2, _w2 = cm_widder_at(gb_, lb_, nb + 2)
            dp_ok = bool(first_negative(cm_2) == nb and abs(cm_2[nb] - cm_b[nb]) < abs(cm_2[nb]) * mp.mpf(10) ** (-6))
        c_st = cm_stirling_at(gb_, lb_, nb + 2)   # independent algorithm (other series, Stirling-number formula)
        st_first = first_negative(c_st)
        st_rel = max(float(abs(c_st[n] - mp.factorial(n) * cm_b[n]) / abs(c_st[n])) for n in range(nb + 1))
        st_ok = bool(st_first == nb and st_rel < 1e-6)
        lowest3 = sorted(k_ for k_ in prof_f if k_ is not None)[:3]
        cm_res = {
            "how_determined": "coarse scan of every sample of the uniform grid, then fine re-scan around the coarse "
                              "minimum; first violating order at a point = smallest n with (-1)^n D^(n) < 0; the "
                              "reported value is the minimum over all scanned points, i.e. an UPPER BOUND on the first "
                              "violating order of D (lower bound 2, because D' < 0 everywhere)",
            "first_violating_order_upper_bound": nb, "at_x": float(xb), "at_zhat": math.exp(2 * float(xb)),
            "x_range_with_that_order_on_fine_grid": [same[0], same[-1], len(same)] if same else None,
            "value_(-1)^n z^n D^(n) exp(4x) at_that_order_and_the_previous_one": [float(c_st[nb]), float(c_st[nb - 1])],
            "max_derivative_order_tested_on_coarse_grid": ncm,
            "coarse_grid": {"x_min": X_S_LO, "x_max": X_S_HI, "step": grid_step, "points": n_s},
            "fine_grid": {"x_min": float(xs_f[0]), "x_max": float(xs_f[-1]), "step": float(st), "points": len(xs_f),
                          "max_order_tested": n_fine_cap},
            "coarse_profile_{order: [x_min, x_max, points]}":
                {str(k_): [min(v_), max(v_), len(v_)] for k_, v_ in sorted(prof_c.items(), key=lambda kv: (kv[0] is None, kv[0] or 0))},
            "fine_profile_lowest_three_orders_{order: [x_min, x_max, points]}":
                {str(k_): [min(prof_f[k_]), max(prof_f[k_]), len(prof_f[k_])] for k_ in lowest3},
            "coarse_points_without_violation_up_to_max_order": len(prof_c.get(None, [])),
            "confirmed_at_doubled_working_precision": dp_ok,
            "independent_algorithm_(direct series + Stirling numbers)": {"first_violating_order": st_first,
                                                                          "max_rel_diff_of_values_up_to_that_order": st_rel},
            "x_opt_for_first_RHP_branch_point_(information)":
                (0.5 * math.log(abs(rhp[0]["zhat_b"]) ** 2 / rhp[0]["zhat_b"].real) if rhp else None),
            "seconds": time.time() - t_cm0}
        cm_pass = dp_ok and st_ok
    else:
        cm_res = {"first_violating_order_upper_bound": None, "max_derivative_order_tested_on_coarse_grid": ncm,
                  "coarse_grid": {"x_min": X_S_LO, "x_max": X_S_HI, "step": grid_step, "points": n_s},
                  "seconds": time.time() - t_cm0}
        cm_pass = False if rhp else None     # expectation fixed before the scan: see the gate text
    chk("complete_monotonicity_dense_scan", cm_res,
        "expectation fixed before the scan: a principal-sheet branch point with Re z_b > 0 exists, so (Bernstein) a "
        "sign failure of (-1)^n D^(n) must occur at finite order; gate = it is found within the tested order, "
        "reproduced at doubled working precision and by the independent algorithm (same first order, values within "
        "1e-6).  Without such a branch point the entry is informational.",
        cm_pass, grade="NUMERICAL", hard=True,
        note="signs of (-1)^n d^n D/dz^n from exact Taylor recurrences in mpmath (no finite differences).  The order is "
             "an upper bound from a scan of the stated density, not a property proved for all x.")
    out["cm"] = cm_res

    # --- Schlessinger point method from Euclidean data (mpmath) ------------------------------------
    if label not in cfg["n1_spm_trajectories"]:
        out["spm"] = "not run for this trajectory in this mode (see config n1_spm_trajectories)"
        return out, checks
    t_spm0 = time.time()
    # second, independently integrated data set (tolerance looser by 1e8 => other steps, other errors)
    _g, _l, samp_alt, _n = taylor_integrate_mp(mp.mpf(y_ir[0]), mp.mpf(y_ir[1]), mp.mpf(X_IR), xs_s[-1],
                                               order, tol * mp.mpf(10) ** 8, samples=xs_s)
    data_delta = float(max(abs(samp_alt[q][0] - samp[q][0]) / abs(samp[q][0]) for q in xs_s))

    def spm_run(idxs, dps, data, held=()):
        with mp.workdps(dps):
            zs = [mp.exp(2 * xs_s[i]) for i in idxs]
            zeta = [zv / (1 + zv) for zv in zs]
            Fv = [data[xs_s[i]][0] / zv for i, zv in zip(idxs, zs)]          # F = z D = G_k/G0
            roots, resid, a_cf = spm_poles(zeta, Fv)
            poles, n_art = [], 0
            for r_, q_ in zip(roots, resid):
                if abs(r_) > 100:          # zeta -> infinity is z -> -1: artefact of the conformal variable
                    n_art += 1
                    continue
                zp = r_ / (1 - r_)
                poles.append((complex(zp), complex(q_ / (1 - r_) ** 2 / zp)))  # residue of D = F/z in z
            herr = mp.mpf(0)
            for i in held:
                zv = mp.exp(2 * xs_s[i])
                fx = data[xs_s[i]][0] / zv
                herr = max(herr, abs(spm_eval(a_cf, zeta, zv / (1 + zv)) - fx) / abs(fx))
        return poles, n_art, float(herr)

    def nearest_shift(pp, others_):
        return min(abs(pp[0] - q[0]) for q in others_) / abs(pp[0]) if others_ else float("nan")

    isreal = lambda pp: abs(pp[0].imag) <= 1e-6 * abs(pp[0])
    spm_rows, realneg_by_size = [], []
    zb1 = principal[0]["zhat_b"] if principal else None
    radii = sorted(b["abs_zhat_b"] for b in principal)
    cum_cuts = [0.9 * r_ for r_ in radii if r_ > 2.0][:2] or [5.0, 100.0]     # just inside the cuts of b1, b2
    spm_sizes = list(cfg["n1_spm_sizes"]) + [n_ for n_, labs_ in cfg.get("n1_spm_extra", ()) if label in labs_]
    for npts in spm_sizes:
        idxs = sorted(set(round(i * (n_s - 1) / (npts - 1)) for i in range(npts)))
        rest = [i for i in range(n_s) if i not in idxs]
        held = rest[:: max(1, len(rest) // 24)]
        dps_lo = max(cfg["n1_spm_dps"][0], cfg["n1_spm_dps"][1] * len(idxs))
        dps_hi = 2 * dps_lo
        p_lo, _a1, _h1 = spm_run(idxs, dps_lo, samp)
        ref, n_art, herr = spm_run(idxs, dps_hi, samp, held)
        p_alt, _a2, _h2 = spm_run(idxs, dps_hi, samp_alt)
        sig = [pp for pp in ref if abs(pp[1]) > 1e-8 and abs(pp[0]) < 1e4]
        cplx = [pp for pp in sig if not isreal(pp)]
        realneg = [pp for pp in sig if isreal(pp) and pp[0].real < 0]
        realpos = [pp for pp in sig if isreal(pp) and pp[0].real > 0]
        realneg_by_size.append([(pp[0], pp[1], float(nearest_shift(pp, p_alt))) for pp in realneg])
        prec_shift = float(max((nearest_shift(pp, p_lo) for pp in sig), default=float("nan")))
        data_shifts = [nearest_shift(pp, p_alt) for pp in sig]
        near = None
        if zb1 is not None and cplx:
            dist = lambda pp: min(abs(pp[0] - zb1), abs(pp[0] - np.conj(zb1)))
            cand = min(cplx, key=dist)
            near = {"pole": cand[0], "residue": cand[1], "distance_over_|z_b|": float(dist(cand) / abs(zb1)),
                    "rel_shift_with_second_data_set": float(nearest_shift(cand, p_alt))}
        # cumulative spectral weight on the negative axis: W(S) = int_0^S rho ds  vs  sum of SPM residues in (-S, 0)
        cum = []
        for S_cut in cum_cuts:
            okm = np.isfinite(rho) & (np.exp(2 * xs_rho) <= S_cut)
            w_arc = float(np.trapezoid(rho[okm] * 2 * np.exp(2 * xs_rho[okm]), xs_rho[okm]))
            w_spm = float(sum(pp[1].real for pp in realneg if -S_cut < pp[0].real < 0))
            # diagnostic only (not gated): also count significant COMPLEX poles within 5 degrees of the negative
            # axis (both members of a conjugate pair, i.e. 2 Re(residue)); a pole string can leave the axis slightly
            w_wedge = float(sum(pp[1].real for pp in sig
                                if abs(pp[0]) < S_cut and abs(abs(cmath.phase(pp[0])) - math.pi) < math.radians(5.0)))
            cum.append({"S": S_cut, "W_arc_ODE": w_arc, "W_SPM_pole_string": w_spm,
                        "W_SPM_incl_complex_poles_within_5deg_of_negative_axis_(diagnostic)": w_wedge})
        ir = None
        if pole is not None and realneg:
            cand = min(realneg, key=lambda pp: abs(pp[0].real + pole["shat_c"]))
            ir = {"position_rel_diff": float(abs(cand[0].real + pole["shat_c"]) / pole["shat_c"]),
                  "residue_rel_diff": float(abs(cand[1].real - pole["residue_of_D_hat"]) / abs(pole["residue_of_D_hat"])),
                  "rel_shift_between_working_precisions": float(nearest_shift(cand, p_lo)),
                  "rel_shift_with_second_data_set": float(nearest_shift(cand, p_alt))}
        # calibration: same sampling, same pipeline, on a function with KNOWN singularities of the same type:
        # T(z) = 1/(1 + z/s_c) + (3/10) sqrt((z - z_b)(z - conj z_b))/(|z_b| + z): pole at -s_c, sqrt branch points at z_b
        calib = None
        if zb1 is not None and pole is not None and npts == spm_sizes[-1]:
            with mp.workdps(dps_hi):
                zbm = mp.mpc(zb1.real, zb1.imag)
                scm = mp.mpf(pole["shat_c"])
                Tf = lambda zv: 1 / (1 + zv / scm) + mp.mpf(3) / 10 * mp.sqrt((zv - zbm) * (zv - mp.conj(zbm))).real / (abs(zbm) + zv)
                zs = [mp.exp(2 * xs_s[i]) for i in idxs]
                zeta = [zv / (1 + zv) for zv in zs]
                roots, resid, _a = spm_poles(zeta, [Tf(zv) for zv in zs])
                cpoles = [complex(r_ / (1 - r_)) for r_, q_ in zip(roots, resid) if abs(r_) <= 100 and abs(q_) > 1e-10]
            cc = [zp for zp in cpoles if abs(zp.imag) > 1e-6 * abs(zp)]
            cr = [zp for zp in cpoles if abs(zp.imag) <= 1e-6 * abs(zp) and zp.real < 0]
            calib = {"nearest_complex_pole_dist_over_|z_b|":
                     None if not cc else float(min(min(abs(zp - zb1), abs(zp - np.conj(zb1))) for zp in cc) / abs(zb1)),
                     "nearest_real_pole_to_-s_c_rel_err":
                     None if not cr else float(min(abs(zp.real + pole["shat_c"]) for zp in cr) / pole["shat_c"])}
        spm_rows.append({"n_points": len(idxs), "working_digits": [dps_lo, dps_hi],
                         "held_out_points": len(held), "held_out_rel_err": herr,
                         "map_artefacts_discarded": n_art, "calibration_on_known_function": calib,
                         "n_poles_total": len(ref), "n_significant": len(sig),
                         "n_significant_stable_to_1e-3_under_second_data_set": int(sum(1 for d_ in data_shifts if d_ < 1e-3)),
                         "complex_poles": sorted(cplx, key=lambda pp: abs(pp[0]))[:8],
                         "real_negative_poles": sorted(realneg, key=lambda pp: abs(pp[0]))[:8],
                         "real_positive_poles": sorted(realpos, key=lambda pp: abs(pp[0]))[:4],
                         "nearest_complex_pole_to_first_branch_point": near,
                         "max_rel_pole_shift_between_working_precisions": prec_shift,
                         "cumulative_weight_on_negative_axis": cum,
                         "nearest_real_pole_vs_ODE_negative_axis_pole": ir})
    out["spm"] = {"rows": spm_rows, "max_rel_difference_of_the_two_input_data_sets": data_delta,
                  "seconds": time.time() - t_spm0}
    last, first_row = spm_rows[-1], spm_rows[0]
    prec_ok = all(r["max_rel_pole_shift_between_working_precisions"] < 1e-10 for r in spm_rows)
    d_first = first_row["nearest_complex_pole_to_first_branch_point"]
    d_last = last["nearest_complex_pole_to_first_branch_point"]
    trend_ok = bool(d_first and d_last and d_last["distance_over_|z_b|"] < 0.25
                    and d_last["distance_over_|z_b|"] < d_first["distance_over_|z_b|"])
    cw = last["cumulative_weight_on_negative_axis"][0]
    cw_rel_of = lambda c_: (abs(c_["W_SPM_pole_string"] - c_["W_arc_ODE"]) / abs(c_["W_arc_ODE"])
                            if c_["W_arc_ODE"] != 0 else float("inf"))
    cw_rel = cw_rel_of(cw)
    cw_rel_by_size = [float(cw_rel_of(r["cumulative_weight_on_negative_axis"][0])) for r in spm_rows]
    gates = {"working_precision_resolved_(all sizes, shift < 1e-10)": bool(prec_ok),
             "nearest_complex_pole_to_first_branch_point_at_largest_N_<_0.25|z_b|_and_closer_than_at_smallest_N": trend_ok,
             "cumulative_weight_up_to_0.9|z_b1|_SPM_vs_arc_within_15_percent": bool(cw_rel < 0.15)}
    chk("spm_continuation_from_euclidean_data",
        {"sizes": [r["n_points"] for r in spm_rows], "working_digits": [r["working_digits"] for r in spm_rows],
         "held_out_rel_err": [r["held_out_rel_err"] for r in spm_rows],
         "complex_pole_pairs_found": [len(r["complex_poles"]) // 2 for r in spm_rows],
         "real_negative_pole_string_(zhat, residue)":
             [[(round(pp[0].real, 4), round(pp[1].real, 5)) for pp in r["real_negative_poles"][:4]] for r in spm_rows],
         "complex_pole_string_lower_half_plane_(re, im)":
             [[(round(pp[0].real, 3), round(pp[0].imag, 3)) for pp in r["complex_poles"] if pp[0].imag < 0] for r in spm_rows],
         "ODE_principal_sheet_branch_points_zhat": [b["zhat_b"] for b in principal],
         "nearest_complex_pole_to_ODE_branch_point(dist/|z_b|)":
             [None if r["nearest_complex_pole_to_first_branch_point"] is None
              else r["nearest_complex_pole_to_first_branch_point"]["distance_over_|z_b|"] for r in spm_rows],
         "max_rel_pole_shift_between_working_precisions": [r["max_rel_pole_shift_between_working_precisions"] for r in spm_rows],
         "significant_poles_(total, stable to 1e-3 under the second data set)":
             [[r["n_significant"], r["n_significant_stable_to_1e-3_under_second_data_set"]] for r in spm_rows],
         "max_rel_difference_of_the_two_input_data_sets": data_delta,
         "cumulative_weight_on_negative_axis_largest_N": last["cumulative_weight_on_negative_axis"],
         "cumulative_weight_rel_diff_first_cut": cw_rel,
         "cumulative_weight_rel_diff_first_cut_by_size": cw_rel_by_size,
         "calibration_on_known_function_largest_N": last["calibration_on_known_function"],
         "gates": gates},
        "three gates (listed in value.gates): every size precision-resolved (pole shift < 1e-10 between "
        f"max({cfg['n1_spm_dps'][0]}, {cfg['n1_spm_dps'][1]} N) digits and twice as many, compared in double precision); "
        "nearest complex SPM pole within 0.25 |z_b| of the first ODE branch point at the largest "
        "N and closer than at the smallest N; cumulative negative-axis weight up to 0.9 |z_b1| within 15% of the arc "
        "continuation.  The last two thresholds are loose sanity gates fixed by the first repair engineer AFTER seeing "
        "the builder's standard-mode values (0.037 and 4%); they are not error estimates.  They were NOT changed when a "
        "tuning run of the full configuration (separatrix, N = 128) later gave 19% for the cumulative weight: the "
        "per-size values are listed and the gate is evaluated at the largest size as defined.",
        all(gates.values()) if headline else bool(prec_ok),
        note="Schlessinger point method on F = p^2 D sampled on the Euclidean axis (x in [-3.5, 5.5]) from the "
             "high-precision Taylor solution, variable zeta = z/(1+z).  On trajectories other than the separatrix only "
             "the precision gate is applied (the other two compare with the arc sheet, which need not be the sheet SPM "
             "selects).  Reading: the rational interpolant models cuts by pole strings (complex poles starting near the "
             "ODE branch point z_b1; real negative poles, listed with their residues); whether it also has an isolated "
             "CONVERGED real pole is decided in the entry spm_vs_ode_negative_axis_pole.  SPM alone would not identify "
             "the singularities as square-root branch points.  Poles that move by more than 1e-3 when the input data "
             "are replaced by the second data set are not determined by the data.")
    # --- does the Euclidean-data continuation contain the negative-axis pole of the ODE continuation? ---------
    # Expectation fixed BEFORE the comparison and without reference to the ODE pole: an SPM pole of the largest
    # size counts as CONVERGED if it is real, negative, has |residue| > 1e-6, has a partner at EACH of the two
    # next smaller SPM sizes within 1e-3 (relative) in position and 1e-2 in residue, and moves by less than 1e-3
    # when the input data are replaced by the second data set.  (Two smaller sizes are required because members
    # of a cut-mimicking pole string can coincide between two sizes by accident.)  A converged pole of a rational
    # interpolant is a statement about the analytic function on the sheet the interpolant selects, so every
    # converged SPM pole must coincide with the pole of the ODE continuation along the negative axis (position
    # within 1e-3, residue within 1e-2): otherwise the two continuations contradict each other (passed = False).
    # If SPM has no converged real pole it carries no independent information (passed = None).
    conv_rows = []
    if len(realneg_by_size) >= 3:
        for zp, rs_, dsh in realneg_by_size[-1]:
            trail = []
            for prev_list in (realneg_by_size[-2], realneg_by_size[-3]):
                if not prev_list:
                    trail.append((float("inf"), float("inf")))
                    continue
                q_ = min(prev_list, key=lambda q: abs(zp - q[0]))
                trail.append((float(abs(zp - q_[0]) / abs(zp)), float(abs(rs_ - q_[1]) / abs(rs_))))
            if all(t_[0] < 1e-3 and t_[1] < 1e-2 for t_ in trail) and dsh < 1e-3 and abs(rs_) > 1e-6:
                row = {"zhat": zp.real, "residue": rs_.real,
                       "rel_shift_(position, residue)_vs_the_two_next_smaller_sizes": trail,
                       "rel_shift_with_second_data_set": dsh, "position_rel_diff_to_ODE_pole": None,
                       "residue_rel_diff_to_ODE_pole": None, "agrees_with_ODE_pole": False}
                if pole is not None:
                    row["position_rel_diff_to_ODE_pole"] = float(abs(zp.real + pole["shat_c"]) / pole["shat_c"])
                    row["residue_rel_diff_to_ODE_pole"] = float(abs(rs_.real - pole["residue_of_D_hat"])
                                                                / abs(pole["residue_of_D_hat"]))
                    row["agrees_with_ODE_pole"] = bool(row["position_rel_diff_to_ODE_pole"] < 1e-3
                                                       and row["residue_rel_diff_to_ODE_pole"] < 1e-2)
                conv_rows.append(row)
    n_conv = len(conv_rows)
    confirmed = bool(n_conv >= 1 and all(r["agrees_with_ODE_pole"] for r in conv_rows))
    out["spm_converged_real_negative_poles"] = {
        "criterion": "real, negative, |residue| > 1e-6, a partner within 1e-3 (position) and 1e-2 (residue) at each of "
                     "the two next smaller SPM sizes, and relative shift < 1e-3 under the second data set (defined "
                     "without reference to the ODE pole)",
        "largest_three_sizes": [r["n_points"] for r in spm_rows[-3:]], "poles": conv_rows, "n_converged": n_conv,
        "ODE_negative_axis_pole_confirmed_by_SPM": confirmed}
    chk("spm_vs_ode_negative_axis_pole",
        {"ODE_negative_axis_pole": None if pole is None else {"zhat": -pole["shat_c"], "residue": pole["residue_of_D_hat"]},
         "SPM_converged_real_negative_poles": conv_rows,
         "nearest_SPM_real_pole_to_the_ODE_pole_by_size_(information)":
             [dict(r["nearest_real_pole_vs_ODE_negative_axis_pole"] or {}, n_points=r["n_points"]) for r in spm_rows],
         "principal_branch_points_with_modulus_below_shat_c_(information)":
             out.get("principal_branch_points_with_modulus_below_shat_c")},
        "fixed before the comparison: every CONVERGED real negative SPM pole (|residue| > 1e-6, partner within 1e-3 "
        "in position and 1e-2 in residue at each of the two next smaller sizes, shift < 1e-3 under the second data "
        "set) must coincide with the ODE negative-axis pole (position 1e-3, residue 1e-2) -> True; a converged SPM "
        "pole elsewhere -> False; no converged SPM pole -> informational (no independent information from SPM on this "
        "trajectory)",
        None if n_conv == 0 else confirmed, grade="NUMERICAL",
        note="does a continuation that uses Euclidean data only (SPM) contain the negative-residue pole found by the "
             "ODE continuation along the negative axis?  Where SPM has no converged pole, the pole of the ODE "
             "continuation is NOT independently confirmed on this trajectory (the rational interpolant models cuts "
             "by pole strings; which sheet it selects is not known a priori).  The grade does not depend on the outcome.")
    return out, checks


def sec_N1(mode: str) -> dict:
    cfg = MODES[mode]
    rec = Rec("N1")
    # ---------------- (a) one-loop-type running: exact partial fractions --------------------
    k, p2, G0, wS = sp.symbols("k p2 G0 w", positive=True)
    Gk = G0 / (1 + wS * G0 * k**2)
    gk = Gk * k**2
    ok_flow = sp.simplify(k * sp.diff(gk, k) - (2 * gk - 2 * wS * gk**2)) == 0
    Dp = Gk.subs(k, sp.sqrt(p2)) / p2
    Mgh = 1 / (wS * G0)
    ok_pf = sp.simplify(Dp - G0 * (1 / p2 - 1 / (p2 + Mgh))) == 0
    eta_expr = sp.simplify(k * sp.diff(Gk, k) / Gk)
    res_ghost = sp.simplify(sp.cancel((p2 + Mgh) * Dp).subs(p2, -Mgh))
    w1 = sp.simplify(sp.diff(p2 * Dp, p2))
    rec.add("a_running_solves_one_loop_flow", "k dg/dk = 2 g - 2 w g^2, g* = 1/w, eta_N = -2 w g",
            tol="exact (sympy)", passed=ok_flow and sp.simplify(eta_expr + 2 * wS * gk) == 0,
            grade="THEOREM", hard=True)
    rec.add("a_partial_fractions", "G(k=p)/p^2 = G0 [1/p^2 - 1/(p^2 + 1/(w G0))]", tol="exact (sympy)",
            passed=ok_pf, grade="THEOREM", hard=True)
    rec.add("a_ghost_residue_and_W1", {"residue_at_p2=-1/(w G0)": str(res_ghost), "d/dp2[p2 D]": str(w1)},
            tol="exact",
            passed=(sp.simplify(res_ghost + G0) == 0
                    and sp.simplify(w1 + wS * G0**2 / (1 + wS * G0 * p2) ** 2) == 0),
            grade="REFUTED_OR_OBSTRUCTION", hard=True, kind="exact",
            note="Planck-mass pole with residue exactly -G0 (minus the graviton residue): a Stelle-type ghost at "
                 "M^2 = 1/(w G0) = g* M_Pl^2.  Model assumption: k^2 = p^2.")

    # ---------------- (b) Einstein-Hilbert flow of the lab ---------------------------------
    mp.mp.dps = cfg["n1_dps"]
    fpdata = fixed_point_data()
    gstar, lstar, theta, v = fpdata
    frg = lab_frg()
    gs, ls = float(gstar), float(lstar)
    vd = np.array([complex(v[0]), complex(v[1])])
    vd = vd / np.linalg.norm(vd)

    # validation gate: the complex-RG-time continuation and the pole-extraction formulas used in part (b),
    # applied to the exactly solvable flow of part (a) with w = 1/g*:  g(z) = z/(1 + z/g*), G0 = 1.
    wv = 1.0 / gs
    cont_err = 0.0
    for xv in (-2.0, -1.0, 0.5, 1.5):
        zE = math.exp(2 * xv)
        rv = ivp_budget(lambda _s, y: [-1j * (2 * y[0] - 2 * wv * y[0] ** 2)], 0.0, [zE / (1 + wv * zE)],
                        math.pi / 2, 1e-12, 1e-16, max_steps=3000)
        exact = -zE / (1 - wv * zE)
        cont_err = max(cont_err, abs(rv.y[0, -1] - exact) / abs(exact) if rv.status == 0 else float("inf"))

    def ev_big1(_t, y):
        return abs(y[0]) - 1e8
    ev_big1.terminal = True
    z0 = math.exp(-6.0)
    r1d = solve_ivp(lambda _t, y: [2 * y[0] - 2 * wv * y[0] ** 2], [-3.0, 8.0], [-z0 / (1 - wv * z0)],
                    method="DOP853", rtol=1e-12, atol=1e-14, events=[ev_big1])
    j = int(np.argmax(np.abs(r1d.y[0]) >= 1e7))
    gj = r1d.y[0, j]
    Cj = gj * gj / (2 * gj - 2 * wv * gj * gj)
    s_c1 = math.exp(2 * (r1d.t[j] + Cj / gj))
    res1 = 2 * Cj / s_c1
    ok_val = (r1d.status == 1 and cont_err < 1e-9 and abs(s_c1 - gs) < 1e-6 * gs and abs(res1 + 1) < 1e-6)
    rec.add("b_method_validation_on_exact_one_loop_flow",
            {"continuation_rel_err_g(x - i pi/2)": cont_err, "pole_shat_c": s_c1, "exact_shat_c = g*": gs,
             "residue_of_D_hat": res1, "exact_residue": -1.0},
            tol="continuation 1e-9; pole position and residue 1e-6", passed=ok_val, grade="NUMERICAL", hard=True,
            note="the same vertical-path continuation and the same formulas (C = g^2/beta_g, residue = 2C/shat_c) that "
                 "are used for the Einstein-Hilbert flow reproduce the exact ghost pole of model (a)")

    # context: all trajectories leaving the fixed point, labelled by the phase of the initial displacement
    def classify(phi):
        d0 = 1e-5 * np.real(np.exp(1j * phi) * vd)

        def ev_g(_t, y):
            return y[0] - 1e-12
        ev_g.terminal = True

        def ev_l(_t, y):
            return y[1] - 0.45
        ev_l.terminal = True
        s_ = solve_ivp(eh_rhs_real_lab(frg), [0, -80], [gs + d0[0], ls + d0[1]], method="DOP853", rtol=1e-12,
                       atol=1e-18, events=[ev_g, ev_l])
        if s_.status == 1 and len(s_.t_events[0]) > 0:
            return "Ia", float(s_.y[1, -1] * s_.y[0, -1])       # lam*g = Lambda0*G0 in the infrared
        return "IIIa", None

    grid = np.linspace(0, 2 * math.pi, 25)[:-1]
    scan = []
    for ph in grid:
        typ, l0 = classify(float(ph))
        scan.append({"phi": float(ph), "type": typ, "Lambda0_G0": l0})
    n_Ia = sum(1 for sc in scan if sc["type"] == "Ia")
    rec.add("b_trajectory_classification_scan", scan, tol="DOP853 rtol 1e-12 from g*, lam* + 1e-5 Re(e^{i phi} v)",
            passed=None, grade="NUMERICAL",
            note=f"context only: {n_Ia} of {len(scan)} phases give Type Ia (Lambda0 < 0, reach k -> 0), the rest Type IIIa "
                 "(end on the singular locus Q = 0 at finite k, so no k = p propagator exists for all p). "
                 "The analysed trajectories below are defined by infrared data and integrated IR -> UV instead "
                 "(backward integration from the fixed point is ill-conditioned by exp(Re(theta) * 9 e-folds)).")
    rec.data["fixed_point"] = {"g_star": float(gstar), "lam_star": float(lstar), "theta": complex(theta)}
    rec.data["definitions"] = {
        "object": "D(p^2) := G_k|_(k^2=p^2) / p^2 = g(k=p)/p^4; in Planck units of the trajectory (G0 = 1): "
                  "D_hat(zhat) = g(x)/zhat^2, zhat = G0 k^2 = exp(2x). "
                  "(The brief's 'g(k=p)/p^2' is read with the dimensionful G_k, as in part (a).)",
        "trajectories": "'separatrix': lam = 0 at zhat = exp(-14) (|Lambda0 G0| < 1e-11); 'typeIa_Lambda0G0=c': "
                        "lam = c/zhat there",
        "assumption": "scale identification k^2 = p^2 (naive RG improvement); single-metric Einstein-Hilbert "
                      "truncation, Litim regulator, harmonic gauge: exactly the lab's beta functions",
        "continuation": "complex momenta are reached by integrating the SAME analytic ODE along paths in the complex "
                        "x-plane (zhat = -s - i0  <=>  x = (1/2) ln s - i pi/2); this is exact analytic continuation "
                        "wherever the path avoids the singular locus Q = 0",
        "rho_arc": "Im D_hat(-s - i0)/pi, D_hat continued along the arc |zhat| = s from the Euclidean axis",
    }
    return rec.out()


def sec_N1_traj(mode: str, label: str) -> dict:
    """One trajectory of N1(b) as its own pool task (they are independent and the most expensive part)."""
    cfg = MODES[mode]
    rec = Rec("N1")
    mp.mp.dps = cfg["n1_dps"]
    fpdata = fixed_point_data()
    lam0 = 0.0 if label == "separatrix" else float(label.split("=")[1])
    out, checks = n1_trajectory(label, lam0, cfg, fpdata)
    for (name, value, tol, passed, grade, hard, note, kind) in checks:
        rec.add("b_" + name, value, tol=tol, passed=passed, grade=grade, hard=hard, note=note, kind=kind)
    rec.data["trajectory"] = out
    return rec.out()


# ===========================================================================
# N2 : fictitious ghosts of truncated form factors
# ===========================================================================
def poly_roots_desc(coeffs_low_first):
    """All roots of a polynomial given lowest-degree-first (mpmath, current precision)."""
    return mp.polyroots(list(reversed(coeffs_low_first)), maxsteps=6000, extraprec=8 * mp.mp.dps)


def real_root_bracketed(f, a, b):
    """Simple real root of f in [a, b] (f(a) f(b) < 0 required) by a bracketing solver, followed by an
    explicit verification that f changes sign within a relative distance 10^-(dps/2) of the result
    (half the working digits: the polynomials here lose digits to cancellation at large order)."""
    a, b = mp.mpf(a), mp.mpf(b)
    fa, fb = f(a), f(b)
    if not fa * fb < 0:
        raise RuntimeError(f"real_root_bracketed: no sign change on [{a}, {b}]")
    x = mp.findroot(f, (a, b), solver="illinois", maxsteps=2000, verify=False)
    delta = mp.mpf(10) ** (-(mp.mp.dps // 2)) * max(abs(x), mp.mpf(1) / 10)
    if not (a <= x <= b and f(x - delta) * f(x + delta) < 0):
        raise RuntimeError("real_root_bracketed: root not verified")
    return x


def sec_N2(mode: str) -> dict:
    cfg = MODES[mode]
    rec = Rec("N2")
    mp.mp.dps = cfg["n2_dps"]
    nmax = cfg["n2_nmax"]
    extra = list(cfg["n2_extra_orders"])
    W1e = mp.lambertw(mp.exp(-1))                      # W(1/e) = 0.27846...

    # ---------------- (A) entire, zero-free form factor: inverse propagator z exp(z) -------------
    # G_n(z) = 1/(z s_n(z)), s_n(z) = sum_{j<=n} z^j/j!.  Residue at a root r of s_n: -n!/r^(n+1).
    rowsA = []
    orders_all = list(range(1, nmax + 1)) + [n for n in extra if n <= 64]
    prev_min = mp.mpf(0)
    ok_runaway, ok_resid_formula = True, True
    for n in orders_all:
        cs = [1 / mp.factorial(j) for j in range(n + 1)]
        rts = poly_roots_desc(cs)
        ds = [j * c for j, c in enumerate(cs)][1:]
        res_direct = [1 / (r * mp.polyval(list(reversed(ds)), r)) for r in rts]
        res_formula = [-mp.factorial(n) / r ** (n + 1) for r in rts]
        ok_resid_formula &= all(abs(a_ - b_) <= abs(b_) * mp.mpf(10) ** (-(mp.mp.dps // 2)) for a_, b_ in zip(res_direct, res_formula))
        mods = [abs(r) for r in rts]
        zmin = min(mods)
        ok_runaway &= zmin > prev_min
        prev_min = zmin
        real_roots = [r for r in rts if abs(mp.im(r)) < mp.mpf(10) ** (-(mp.mp.dps // 2)) * (1 + abs(r))]
        row = {"n": n, "min_abs_root": float(zmin), "min_abs_root_over_n": float(zmin / n),
               "n_real_roots": len(real_roots), "max_abs_residue": float(max(abs(q) for q in res_formula)),
               "sum_of_residues_plus_massless": float(abs(1 + sum(res_formula))) if n >= 1 else None}
        if real_roots:
            rr = mp.re(real_roots[0])
            row.update({"real_root": float(rr), "real_root_over_n": float(rr / n),
                        "residue_at_real_root": float(mp.re(-mp.factorial(n) / rr ** (n + 1)))})
        # truncation error of the propagator at fixed Euclidean / timelike points
        for zt, tag in ((mp.mpf(1), "rel_err_at_z=+1"), (mp.mpf("-0.5"), "rel_err_at_z=-0.5")):
            exact = mp.exp(-zt) / zt
            row[tag] = float(abs(1 / (zt * mp.polyval(list(reversed(cs)), zt)) - exact) / abs(exact))
        rowsA.append(row)
    # real root only, for larger odd orders (Szego asymptotics)
    szego = []
    for n in sorted(set([n | 1 for n in extra] + [11, 15, 23, 31])):
        cs = [1 / mp.factorial(j) for j in range(n + 1)]
        f = lambda zv, cs=cs: mp.polyval(list(reversed(cs)), zv)
        rr = real_root_bracketed(f, -(n + 2), 0)       # unique: s_n' = s_(n-1) > 0 for odd n
        szego.append({"n": n, "real_root_over_n": float(rr / n), "minus_W(1/e)": float(-W1e),
                      "log10_abs_residue": float(mp.log10(mp.factorial(n)) - (n + 1) * mp.log10(abs(rr)))})
    vals = [abs(sz["real_root_over_n"]) for sz in szego]
    ok_szego = all(v1 > v2 > float(W1e) for v1, v2 in zip(vals[:-1], vals[1:]))
    ok_res_growth = all(a_["log10_abs_residue"] < b_["log10_abs_residue"] for a_, b_ in zip(szego[:-1], szego[1:]))
    sum_ok = all(r["sum_of_residues_plus_massless"] < 1e-12 * max(1.0, r["max_abs_residue"]) for r in rowsA if r["n"] >= 1)
    rec.add("A_exponential_truncation_poles_run_away",
            {"table": rowsA, "odd_order_real_root_asymptotics": szego},
            tol="min|root| strictly increasing with n; |real root|/n decreasing towards W(1/e) = 0.27846 from above",
            passed=ok_runaway and ok_szego, grade="NUMERICAL", hard=True,
            note="inverse propagator p^2 exp(p^2/M^2): the exact propagator has ONLY the massless pole. Every order-n "
                 "Taylor truncation has n extra poles, all of which leave every bounded region as n grows "
                 "(|z| >= ~0.28 n M^2); for odd n one is a real timelike negative-residue 'ghost'.")
    zz = sp.Symbol("z")
    ok_sn_identity = True
    for n in range(1, 31):
        s_n = sum(zz**j / sp.factorial(j) for j in range(n + 1))
        ok_sn_identity &= sp.expand(sp.diff(s_n, zz) - s_n + zz**n / sp.factorial(n)) == 0
    rec.add("A_residue_formula_exact", "s_n'(z) = s_n(z) - z^n/n!  =>  Res_{z=r} 1/(z s_n(z)) = 1/(r s_n'(r)) = -n!/r^(n+1)",
            tol="exact polynomial identity (sympy), n = 1..30", passed=ok_sn_identity, grade="THEOREM", hard=True,
            note="one-line proof: differentiate the partial sum; at a root s_n(r) = 0.  The sum rule 1 + sum Res = 0 is "
                 "T2 applied to z s_n(z) (degree n + 1 >= 2).")
    rec.add("A_residue_formula_and_sum_rule", "Res = -n!/r^(n+1) at each truncation pole; 1 + sum Res = 0",
            tol="relative 10^-(dps/2)", passed=ok_resid_formula and sum_ok, grade="NUMERICAL", hard=True, kind="numerical",
            note="numerical confirmation, for every tabulated n, that the roots found by the polynomial solver satisfy "
                 "the exact residue formula and the T2 sum rule (a test of the root finder, not of the formula)")
    rec.add("A_residues_do_not_vanish", {"log10|Res| of real ghost vs n": [(sz["n"], sz["log10_abs_residue"]) for sz in szego]},
            tol="|residue| of the real fictitious pole strictly increasing over the tabulated odd orders",
            passed=ok_res_growth, grade="NUMERICAL", hard=True,
            note="Counterexample to a UNIVERSAL residue-decay diagnostic ('a truncation pole is an artefact iff its "
                 "residue tends to zero with the order' -- this lab's/brief's formulation, not a claim of "
                 "arXiv:2009.06637): for the entire form factor z exp(z) the fictitious poles run away to infinity, "
                 "as Platania and Wetterich themselves remark for entire non-local functions (their footnote 1), "
                 "while their residues GROW (|Res| = n!/|r|^(n+1) with |r|/n -> W(1/e) < 1/e).  The literal first "
                 "clause of their conjecture (negative residue at every order => genuine) would misclassify the "
                 "odd-order real pole; they present the residue behaviour as a conjecture illustrated on a "
                 "logarithmic toy model, not as a universal criterion.")
    rec.add("hurwitz_theorem_cited",
            "Hurwitz: if f_n -> f locally uniformly on a domain and f is analytic and not identically zero, then (i) "
            "every zero of f of order m attracts exactly m zeros of f_n, and (ii) any compact subset free of zeros of "
            "f is free of zeros of f_n for large n.  Consequence used here: strictly inside the domain of locally "
            "uniform convergence a truncation pole survives in the limit iff its location converges as the order "
            "grows; this can be tested order by order, is not decided by finitely many orders, and presupposes that "
            "the truncated functions converge at all (in the functional RG the couplings themselves move with the "
            "truncation order).",
            tol=None, passed=None, grade="LITERATURE",
            note="classical theorem (A. Hurwitz 1889; standard textbook proof via Rouche), cited from memory, neither "
                 "proved nor verified here; cases A-D are numerical illustrations")

    # ---------------- (B) Platania-Wetterich QED-like logarithm ----------------------------------
    # P(z) = 1 - a log(1 - z),  P_N(z) = 1 + a sum_{n<=N} z^n/n,  propagator 1/(z P), z = q^2/m_th^2
    rowsB = {}
    okB, okB_sum = True, True
    a_qed = 1 / (mp.mpf("137.036") * 3 * mp.pi)
    for a_lab, a_val in (("alpha_QED/(3 pi)", a_qed), ("0.05", mp.mpf("0.05")), ("0.5", mp.mpf("0.5"))):
        rows = []
        for Nn in sorted(set(n | 1 for n in list(range(1, nmax + 1)) + extra)):   # odd orders carry the real fake ghost
            cs = [mp.mpf(1)] + [a_val / n for n in range(1, Nn + 1)]
            f = lambda zv, cs=cs: mp.polyval(list(reversed(cs)), zv)
            # unique real root: P_N'(z) = a (z^N - 1)/(z - 1) > 0 for z < 0 and odd N
            zr = real_root_bracketed(f, -(4 * (Nn / a_val) ** (mp.mpf(1) / Nn) + 2), 0)
            dP = a_val * (zr ** Nn - 1) / (zr - 1)
            res = 1 / (zr * dP)
            rows.append({"N": Nn, "fake_pole_z": float(zr), "|z|-1": float(abs(zr) - 1),
                         "(N/a)^(1/N)-1": float((Nn / a_val) ** (mp.mpf(1) / Nn) - 1),
                         "residue": float(res), "N*residue": float(Nn * res)})
        dist = [r["|z|-1"] for r in rows]
        resv = [abs(r["residue"]) for r in rows]
        mono = all(d1 > d2 > 0 for d1, d2 in zip(dist[1:-1], dist[2:])) and all(r1 > r2 for r1, r2 in zip(resv[:-1], resv[1:]))
        okB &= mono and all(r["residue"] < 0 for r in rows)
        # T2 sum rule for the truncation: the residues of ALL N fictitious poles of 1/(z P_N(z)) sum to exactly -1
        tot_rows = []
        for Nn in (5, 11, 33):
            cs = [mp.mpf(1)] + [a_val / n for n in range(1, Nn + 1)]
            rts = poly_roots_desc(cs)
            dcs = [j * c for j, c in enumerate(cs)][1:]
            tot = mp.fsum(1 / (r * mp.polyval(list(reversed(dcs)), r)) for r in rts)
            tot_rows.append({"N": Nn, "abs(sum of all N residues + 1)": float(abs(tot + 1))})
            okB_sum &= abs(tot + 1) < mp.mpf(10) ** (-20)
        zL = 1 - mp.exp(1 / a_val)
        rowsB[a_lab] = {"a": float(a_val), "rows": rows, "sum_of_all_fake_residues": tot_rows,
                        "exact_one_loop_function_has_Landau_pole_at_z": (float(zL) if abs(zL) < mp.mpf(10) ** 300 else "-exp(1/a) (overflow)"),
                        "Landau_pole_residue_(1-z)/(a z)": float((1 - zL) / (a_val * zL))}
    rec.add("B_platania_wetterich_log_example", rowsB,
            tol="|z_fake| - 1 decreasing to 0 (N >= 5), |residue| decreasing, residue < 0; residues of all N "
                "fictitious poles sum to -1 within 1e-20 (N = 5, 11, 33)", passed=okB and okB_sum,
            grade="NUMERICAL", hard=True,
            note="reproduces the behaviour reported in arXiv:2009.06637 Sec. III (eqs. (6)-(7), as read from the ar5iv "
                 "HTML through a summarising fetch; not proofread against the PDF): the odd-N fake ghost on the negative "
                 "real z axis sits just outside the circle of convergence |z| = 1 and its "
                 "residue decays ~ -c/N with c = O(1) (tabulated as N*residue).  Computed here in addition: (i) the "
                 "residues of all N fictitious poles sum to exactly -1 at every N (T2), so an individual residue falls "
                 "like 1/N only because the fixed total is shared among N poles; (ii) the untruncated one-loop P itself "
                 "has a Landau zero at z = 1 - exp(1/a), outside the disc and invisible to every truncation.")

    # ---------------- (C) Lee-Wick variant: a genuine ghost that every truncation reproduces -------
    aC, muC = mp.mpf("0.05"), mp.mpf("0.5")
    PC = lambda zv: 1 + aC * mp.log(1 - zv) - zv / muC
    z_true = real_root_bracketed(PC, 0, mp.mpf("0.999"))
    res_true = 1 / (z_true * (-aC / (1 - z_true) - 1 / muC))
    rowsC = []
    for N in list(range(1, nmax + 1)) + extra:
        cs = [mp.mpf(1), -aC - 1 / muC] + [-aC / n for n in range(2, N + 1)]
        f = lambda zv, cs=cs: mp.polyval(list(reversed(cs)), zv)
        zr = real_root_bracketed(f, 0, mp.mpf("0.999"))     # P_N is strictly decreasing on (0, 1)
        dcs = [j * c for j, c in enumerate(cs)][1:]
        res = 1 / (zr * mp.polyval(list(reversed(dcs)), zr))
        rowsC.append({"N": N, "pole_error": float(abs(zr - z_true)), "residue": float(res),
                      "residue_error": float(abs(res - res_true))})
    okC = (rowsC[nmax - 1]["pole_error"] < 1e-5 and all(r["residue"] < 0 for r in rowsC)
           and all(r1["pole_error"] >= r2["pole_error"] for r1, r2 in zip(rowsC[:-1], rowsC[1:])))
    rec.add("C_true_ghost_is_reproduced_by_truncations",
            {"P(z)": "1 + a log(1 - z) - z/mu, a = 0.05, mu = M^2/m_th^2 = 0.5", "exact_pole": float(z_true),
             "exact_residue": float(res_true), "rows": rowsC},
            tol="pole error < 1e-5 at N = 12, monotone convergence, residue < 0 at every order", passed=okC,
            grade="NUMERICAL", hard=True,
            note="Lee-Wick variant of arXiv:2009.06637 eq. (8) with the pole inside the disc of convergence: location "
                 "and (negative) residue converge geometrically ~ z_true^N: a real ghost is stable under truncation.")

    # ---------------- (D) Draper-Knorr-Ripken-Saueressig tanh form factor -------------------------
    # G_C(p^2) = 1/(p^2 (1 + p^2 f_C)), f_C = c G tanh(c G p^2): with w = c G p^2, 1 + w tanh(w).
    ytan = lambda y: y * mp.sin(y) - mp.cos(y)          # y tan y = 1 without the poles of tan
    y1 = real_root_bracketed(ytan, mp.mpf("0.1"), mp.mpf("1.5"))
    tower = [y1] + [real_root_bracketed(ytan, n * mp.pi, n * mp.pi + mp.mpf("1.5")) for n in range(1, 60)]
    res_tower = [-1 / (2 + y * y) for y in tower]            # residue of 1/(w (1 + w tanh w)) at w = +- i y
    partial = float(1 + 2 * sum(res_tower))
    tail = float(-2 * mp.nsum(lambda n: 1 / (n * mp.pi) ** 2, [60, mp.inf]))
    regge_err = float(abs(tower[-1] - 59 * mp.pi) / (59 * mp.pi))
    tanh_c = {}
    for j in range(1, 80):
        tanh_c[2 * j - 1] = mp.mpf(2) ** (2 * j) * (mp.mpf(2) ** (2 * j) - 1) * mp.bernoulli(2 * j) / mp.factorial(2 * j)
    rowsD = []
    for n in [m for m in list(range(2, nmax + 1, 2)) + extra if m % 2 == 0 and m <= 128]:
        cs = [mp.mpf(1)] + [mp.mpf(0)] * n
        for pw in range(2, n + 1, 2):
            cs[pw] = tanh_c[pw - 1]
        rts = poly_roots_desc(cs)
        lowest = min(rts, key=lambda r: abs(r - 1j * y1))
        dcs = [j * c for j, c in enumerate(cs)][1:]
        res_low = 1 / (lowest * mp.polyval(list(reversed(dcs)), lowest))
        others = [abs(r) for r in rts if abs(r - 1j * y1) > 0.2 and abs(r + 1j * y1) > 0.2]
        frac_on_circle = (sum(1 for m_ in others if abs(m_ - mp.pi / 2) < 0.2 * mp.pi / 2) / len(others)) if others else None
        rowsD.append({"order_n_in_p2": n, "lowest_pole_error": float(abs(lowest - 1j * y1)),
                      "lowest_pole_residue": complex(res_low), "exact_residue": float(res_tower[0]),
                      "n_spurious": len(others),
                      "spurious_min_mod": float(min(others)) if others else None,
                      "spurious_max_mod": float(max(others)) if others else None,
                      "fraction_of_spurious_within_20pct_of_radius_pi/2": None if frac_on_circle is None else float(frac_on_circle)})
    lastD = rowsD[-1]
    row12 = next(r for r in rowsD if r["order_n_in_p2"] == nmax - nmax % 2)
    okD = (row12["lowest_pole_error"] < 2e-2
           and all(r1["lowest_pole_error"] > r2["lowest_pole_error"] for r1, r2 in zip(rowsD[:-1], rowsD[1:]))
           and (lastD["fraction_of_spurious_within_20pct_of_radius_pi/2"] or 0) >= 0.8
           and abs(partial + tail) < 1e-3 and regge_err < 1e-3)
    rec.add("D_DKRS_tanh_form_factor",
            {"lowest_pole_w=+-i*y1": float(y1), "radius_of_convergence": float(mp.pi / 2), "rows": rowsD,
             "tower_residues_first5": [float(q) for q in res_tower[:5]],
             "sum_rule_1+2*sum(res)_60_pairs": partial, "analytic_tail_estimate": tail,
             "regge_check_y_59/(59 pi)-1": regge_err},
            tol="lowest pole reproduced (error < 2e-2 at order 12, decreasing with order); >= 80% of the other "
                "truncation poles within 20% of |w| = pi/2 at the largest order; sum rule to 1e-3",
            passed=okD, grade="NUMERICAL", hard=True,
            note="arXiv:2007.00733 eqs. (2),(3),(10) (builder: PDF; verifier: ar5iv HTML): f = c G tanh(c G Delta). Reproduces their "
                 "statement that a finite truncation recovers only the lowest pole while the remaining truncation poles "
                 "accumulate on the circle of convergence. Additional exact facts derived here: every pole pair "
                 "w = +- i y_n (y tan y = 1) has the real NEGATIVE residue -1/(2 + y_n^2) and the residues sum to "
                 "minus the graviton residue; the propagator falls like p^-4 and is therefore not a Stieltjes function "
                 "(T3(i)). Its consistency is argued by DKRS at the level of amplitudes, not of spectral positivity.")

    # ---------------- (E) where does the would-be spin-2 pole sit at the fixed point? -------------
    F = Fraction
    g0, g1, g2, g3 = F("0.00442"), F("-0.0101"), F("0.00754"), F("-0.0050")        # arXiv:0901.2984 eq. (12)
    half_ulp = {"g0": F("0.000005"), "g1": F("0.00005"), "g2": F("0.000005"), "g3": F("0.00005")}
    c2 = -g1 / (2 * g3)
    c2_lo = -(g1 - half_ulp["g1"]) / (2 * (g3 + half_ulp["g3"]))
    c2_hi = -(g1 + half_ulp["g1"]) / (2 * (g3 - half_ulp["g3"]))
    c2_iv = sorted([c2_lo, c2_hi])
    c0 = g1 / (6 * g2)
    GLam = [float(x / (32 * math.pi * y * y)) for x, y in ((g0 - half_ulp["g0"], g1 - half_ulp["g1"]),
                                                             (g0, g1), (g0 + half_ulp["g0"], g1 + half_ulp["g1"]))]
    theta_1l = F(56, 171)                                                    # root of 7(56 - 171 theta) = 0
    c2_theta = c2 * (1 + 2 * theta_1l)
    bms_consistent = min(GLam) <= 0.427 <= max(GLam)
    rec.add("E_BMS_fixed_point_spin2_pole_ratio",
            {"LITERATURE_input_g*": [float(g0), float(g1), float(g2), float(g3)],
             "m2^2/k^2 = -g1/(2 g3)  [theta = 0]": float(c2),
             "interval_from_rounding_of_g1,g3": [float(c2_iv[0]), float(c2_iv[1])],
             "m2^2/k^2 [theta = one-loop value 56/171]": float(c2_theta),
             "m0^2/k^2 = g1/(6 g2)  [theta = 0]": float(c0),
             "cross_check_(G Lambda)* from g0,g1 (lo, mid, hi)": GLam, "quoted_(G Lambda)*": 0.427,
             "BMS_pole_removed_criterion_c2<-1_decidable_from_printed_digits": bool(c2_iv[1] < -1 or c2_iv[0] > -1)},
            tol="interval arithmetic on the printed digits; (G Lambda)* cross-check must bracket 0.427",
            passed=bms_consistent, grade="LITERATURE", hard=False, kind="transcription",
            note="Inputs quoted from arXiv:0901.2984 eqs. (4),(6),(12) (read in the PDF, not recomputed); the ratios are "
                 "computed here with T1. m2^2 < 0: at fixed k the spin-2 kinetic function vanishes at EUCLIDEAN "
                 "p^2 = |m2^2| = 1.01 k^2 (tachyonic-type zero, not a timelike ghost), i.e. exactly at the cutoff "
                 "scale p^2 ~ k^2, outside the regime p^2 << k^2 where a derivative expansion of Gamma_k is controlled, "
                 "and the flat-space reading is itself inconsistent because Lambda* != 0. BMS only determine "
                 "u3 = 1/(2 lam) + theta/lam, so the C^2 coefficient (hence c2) is fixed only up to the unknown theta*; "
                 "they state themselves that the truncation cannot decide whether the pole is removed.")
    om = sp.Symbol("omega")
    om_roots = sorted(sp.solve(sp.Eq(25 + 1098 * om + 200 * om**2, 0), om), key=lambda r: abs(sp.N(r)))
    om_star = om_roots[0]
    q_star = sp.N((83 + 70 * om_star + 8 * om_star**2) / (18 * sp.pi), 30)
    G_star = 2 / q_star
    b_lam = sp.Rational(133, 10) / (16 * sp.pi**2)
    ratio2 = sp.N(1 / (16 * sp.pi * G_star), 20)
    ratio0 = sp.N(1 / (32 * sp.pi * G_star * om_star), 20)
    ok_cp = (abs(float(sp.N(om_star)) + 0.0228) < 5e-4 and abs(float(q_star) - 1.440) < 1e-3
             and abs(float(G_star) - 1.389) < 1e-3)
    lam_run = []
    for lam0 in (1.0, 0.1):
        for efolds in (0, 10, 100, 1000):
            lamk = lam0 / (1 + float(b_lam) * lam0 * efolds)
            lam_run.append({"lam0": lam0, "ln(k/k0)": efolds, "lam(k)": lamk, "m2^2/k^2": float(ratio2) * lamk,
                            "m0^2/k^2": float(ratio0) * lamk})
    rec.add("E_one_loop_fixed_point_spin2_pole_ratio",
            {"omega*": float(sp.N(om_star)), "q*": float(q_star), "Gtilde*": float(G_star),
             "m2^2/k^2 = lam/(16 pi Gtilde*)": f"{float(ratio2):.6f} * lam(k)",
             "m0^2/k^2 = lam/(32 pi Gtilde* omega*)": f"{float(ratio0):.6f} * lam(k)",
             "running": lam_run},
            tol="reproduces omega* = -0.0228, q* = 1.440, Gtilde* = 1.389 of hep-th/0607128",
            passed=ok_cp, grade="LITERATURE", hard=False, kind="transcription",
            note="beta functions quoted from Codello-Percacci hep-th/0607128 eqs. (7),(8),(10) (read in the PDF); "
                 "arithmetic done here. At the asymptotically free one-loop fixed point lam -> 0, so the tree-level "
                 "spin-2 ghost mass in cutoff units m2^2/k^2 -> 0+ (formally deep inside p^2 << k^2), while the "
                 "scalar is tachyonic (omega* < 0). Opposite situation to BMS: here the truncation pole is NOT pushed "
                 "to the cutoff, and the question is the one treated in N3 (what the logarithmic running does to it).")
    rec.data["conclusion"] = (
        "A ghost pole found in a finite-derivative truncation (e.g. R^2 + C^2) implies that THAT polynomial inverse "
        "propagator is not Stieltjes (T2) -- nothing more. It does not imply a ghost of the full theory: zero-free "
        "entire form factors (A) and finite-radius form factors (B, D) produce truncation poles at every finite order "
        "that either run away (A; this is the case Platania and Wetterich set aside in their footnote 1) or pile up on "
        "the circle of convergence (B, D). It does not imply absence either: true poles inside the domain of "
        "convergence are reproduced with converging location and residue (C, lowest pole of D). What can be tested "
        "order by order is convergence of the pole LOCATION (Hurwitz, inside the domain of locally uniform "
        "convergence, and only if the truncated functions converge at all); it is not decided by finitely many "
        "orders. Residue decay is not a universal diagnostic: it describes B (where the fixed total -1 is shared "
        "among N poles) but fails for A, where the residues grow. For quadratic gravity the required higher orders of "
        "the derivative expansion at the fixed point do not exist yet, so the status of the spin-2 pole is OPEN.")
    return rec.out()


# ===========================================================================
# N3 : logarithmic running of the Weyl coupling and the fate of the spin-2 pole
# ===========================================================================
def sec_N3(mode: str) -> dict:
    cfg = MODES[mode]
    rec = Rec("N3")
    mp.mp.dps = cfg["n3_dps"]
    # model: 2 K_2(z) = z/(32 pi G) + z^2/(2 lam(z)), 1/lam(z) = 1/lam0 + (b/2) ln(z/mu^2), b = 133/(160 pi^2)
    # with x = z/m^2, m^2 = lam0/(16 pi G) = mu^2:   K_2 ~ x F(x),  F(x) = 1 + x (1 + eps ln x),  eps = b lam0/2.
    zS, lam0, GS, bS = sp.symbols("z lam0 G b", positive=True)
    xS, epsS = sp.symbols("x epsilon", positive=True)
    m2 = lam0 / (16 * sp.pi * GS)
    K2 = zS / (32 * sp.pi * GS) + zS**2 / 2 * (1 / lam0 + bS / 2 * sp.log(zS / m2))
    ok_model = sp.simplify(sp.expand_log(K2.subs(zS, xS * m2) / (xS * m2 / (32 * sp.pi * GS))
                                         - (1 + xS * (1 + bS * lam0 / 2 * sp.log(xS))), force=True)) == 0
    b_val = mp.mpf(133) / (160 * mp.pi**2)
    rec.add("model_reduction", "2 K_2 = (z/(32 pi G)) * F(z/m^2), F(x) = 1 + x (1 + eps ln x), eps = b lam0/2, b = 133/(160 pi^2)",
            tol="exact (sympy)", passed=ok_model, grade="THEOREM", hard=True,
            note="ASSUMPTIONS: G constant (sub-Planckian regime), one-loop beta_lam = -(133/10) lam^2/(4 pi)^2 "
                 "(hep-th/0607128 eq. (7a)), and the RG logarithm promoted to a form factor ln(k^2) -> ln(p^2) with the "
                 f"principal branch; eps = {float(b_val/2):.6f} * lam0")
    # exact solution: x = exp(u), u = W_k(-exp(1/eps)/eps) - 1/eps; sheet index n = round(Im u / 2 pi)
    eps_c = 1 / mp.lambertw(mp.exp(-1))
    rows = []
    ok_resid, ok_class, ok_sum = True, True, True
    for eps in cfg["n3_eps_grid"]:
        e = mp.mpf(str(eps))
        arg = -mp.exp(1 / e) / e
        sols, mpres = [], {}
        for kbr in range(-3, 4):
            u = mp.lambertw(arg, kbr) - 1 / e
            resid = abs(mp.exp(-u) + 1 + e * u)
            ok_resid &= resid < mp.mpf(10) ** (-(mp.mp.dps - 10)) * (1 + abs(mp.exp(-u)))
            imu = mp.im(u)
            if abs(abs(imu) - mp.pi) < mp.mpf(10) ** (-(mp.mp.dps - 12)):
                sheet = "on the cut"
            else:
                sheet = int(mp.nint(imu / (2 * mp.pi)))
            xk = mp.exp(u)
            # residue of D = 1/(x F(x)) at the pole, with F'(x) = 1 + eps (log x + 1) on its sheet
            res = 1 / (xk * (1 + e * (u + 1)))
            mpres[kbr] = res
            sols.append({"branch_k": kbr, "sheet": sheet, "x": complex(xk) if abs(xk) < mp.mpf(10) ** 300 else "overflow",
                         "log10_abs_x": float(mp.log10(abs(xk))), "arg_x_over_pi": float(imu / mp.pi),
                         "residue": complex(res) if abs(res) < mp.mpf(10) ** 300 else "overflow"})
        first = [s_ for s_ in sols if s_["sheet"] == 0]
        cplx_first = [s_ for s_ in first if abs(s_["arg_x_over_pi"]) > 1e-12]
        real_first = [s_ for s_ in first if abs(s_["arg_x_over_pi"]) <= 1e-12]
        if e < 0:
            verdict = "ghost pole on unphysical sheets (|n| = 1); Landau-type tachyonic pole on the physical sheet"
            expected = (len(cplx_first) == 0 and len(real_first) == 1)
        elif e < eps_c:
            verdict = "complex-conjugate (Lee-Wick) pair on the PHYSICAL sheet; no real-axis pole"
            expected = (len(cplx_first) == 2 and len(real_first) == 0)
        else:
            verdict = "two real Euclidean (tachyonic) poles on the physical sheet"
            expected = (len(cplx_first) == 0 and len(real_first) == 2)
        ok_class &= expected
        row = {"eps": float(e), "lam0 = 2 eps/b": float(2 * e / b_val), "verdict": verdict,
               "matches_expected_pattern": bool(expected),
               "physical_sheet_poles": first, "adjacent_sheet_poles": [s_ for s_ in sols if s_["sheet"] in (1, -1)]}
        # spectral density on the cut, and the sum rule 1 + int rho + sum Res = 0
        rho = lambda yv, e=e: e / ((1 - yv * (1 + e * mp.log(yv))) ** 2 + (mp.pi * e * yv) ** 2)
        brk = [-60, -20, -5, -1, -0.3, -0.1, -0.03, 0, 0.03, 0.1, 0.3, 1, 5, 20, 60]
        integ = mp.quad(lambda t: rho(mp.exp(t)) * mp.exp(t), brk)
        tail = abs(e) * mp.exp(-60) * (1 + 1 / (1 + e * 60) ** 2)   # |int rho| outside |ln y| < 60
        res_sum = sum((mpres[s_["branch_k"]] for s_ in first), mp.mpf(0))
        row["continuum_sign"] = int(mp.sign(e))
        row["int_rho_dy_(|ln y|<60)"] = float(integ)
        row["sum_rule_1+int_rho+sum_Res"] = float(mp.re(1 + integ + res_sum))
        row["sum_rule_tail_bound"] = float(abs(tail))
        ok_sum &= abs(mp.re(1 + integ + res_sum)) < mp.mpf(10) ** (-10)
        rows.append(row)
    rec.add("pole_structure_vs_eps", rows,
            tol="classification must match: eps<0 -> second sheet + Landau tachyon; 0<eps<1/W(1/e) -> Lee-Wick pair "
                "on the physical sheet; eps>1/W(1/e)=3.5911 -> two Euclidean real poles",
            passed=ok_class and ok_resid, grade="NUMERICAL", hard=True,
            note="exact Lambert-W solution of F = 0 on all sheets; residual of every root checked at working precision")
    rec.add("sum_rule_1+int_rho+sum_Res=0", [{"eps": r["eps"], "value": r["sum_rule_1+int_rho+sum_Res"],
                                              "continuum_sign": r["continuum_sign"]} for r in rows],
            tol=1e-10, passed=ok_sum, grade="NUMERICAL", hard=True,
            note="D = 1/(x F): massless pole (residue 1) + physical-sheet poles + cut with rho(y) = eps/((1 - y(1 + eps ln y))^2 "
                 "+ pi^2 eps^2 y^2); closes to 1e-10, which certifies that no physical-sheet singularity was missed. "
                 "sign(rho) = sign(eps): the continuum is POSITIVE for asymptotically free running.")
    # argument-principle count of zeros on the physical sheet, independent of the Lambert-W bookkeeping
    counts = []
    ok_arg = True
    for eps in [e_ for e_ in cfg["n3_eps_grid"] if 0.03 <= abs(e_) <= 6.0][:8]:
        e = mp.mpf(str(eps))
        Fz = lambda xv, lg: 1 + xv * (1 + e * lg)
        dF = lambda lg: 1 + e * (lg + 1)
        Rb, rs = mp.mpf(200), mp.mpf("0.001")
        if e < 0:
            Rb = mp.exp(-1 / e) * 3 + 200
        up = mp.quad(lambda t: dF(mp.log(t) + 1j * mp.pi) / Fz(-t, mp.log(t) + 1j * mp.pi) * (-1), [Rb, 30, 3, 1, 0.3, rs])
        lo = mp.quad(lambda t: dF(mp.log(t) - 1j * mp.pi) / Fz(-t, mp.log(t) - 1j * mp.pi) * (-1), [rs, 0.3, 1, 3, 30, Rb])
        small = mp.quad(lambda ph: dF(mp.log(rs) + 1j * ph) / Fz(rs * mp.exp(1j * ph), mp.log(rs) + 1j * ph)
                        * 1j * rs * mp.exp(1j * ph), [mp.pi, 0, -mp.pi])
        bigc = mp.quad(lambda ph: dF(mp.log(Rb) + 1j * ph) / Fz(Rb * mp.exp(1j * ph), mp.log(Rb) + 1j * ph)
                       * 1j * Rb * mp.exp(1j * ph), mp.linspace(-mp.pi, mp.pi, 17))
        cnt = (up + lo + small + bigc) / (2j * mp.pi)
        row = next(r for r in rows if abs(r["eps"] - float(e)) < 1e-12)
        n_lambert = sum(1 for s_ in row["physical_sheet_poles"] if s_["log10_abs_x"] < float(mp.log10(Rb)))
        ok_arg &= abs(cnt - n_lambert) < 1e-6
        counts.append({"eps": float(e), "argument_principle_count": complex(cnt), "lambert_count_|x|<R": n_lambert,
                       "R": float(Rb)})
    rec.add("argument_principle_cross_check", counts, tol="|count - integer from Lambert W| < 1e-6",
            passed=ok_arg, grade="NUMERICAL", hard=True,
            note="number of zeros of F on the cut plane r < |x| < R from a keyhole contour integral of F'/F")
    phys = next((r for r in rows if abs(r["eps"] - 0.0421) < 1e-9), None)
    if phys is not None:
        pp = [s_ for s_ in phys["physical_sheet_poles"] if s_["arg_x_over_pi"] > 0][0]
        rec.add("benchmark_lam0=1",
                {"eps": phys["eps"], "pole_x = p^2/m2^2": pp["x"], "perturbative_estimate": complex(-1.0, math.pi * phys["eps"]),
                 "residue": pp["residue"], "2*Re(residue)": 2 * pp["residue"].real,
                 "continuum_integral": phys["int_rho_dy_(|ln y|<60)"]},
                tol="|x - (-1 + i pi eps)| < 0.05", passed=abs(pp["x"] - complex(-1, math.pi * phys["eps"])) < 0.05,
                grade="NUMERICAL", hard=True,
                note="for asymptotically free running the tree-level ghost at p^2 = -m2^2 moves OFF the real axis to "
                     "p^2 = -m2^2 (1 -+ i pi eps) on the physical sheet: a Lee-Wick pair with Re(residue) < 0, plus a "
                     "POSITIVE continuum. The Kallen-Lehmann representation fails through T3(d) (complex poles), "
                     "not through a negative continuum.")
    else:
        rec.add("benchmark_lam0=1", "eps = 0.0421 is missing from the eps grid of this mode", tol="benchmark present",
                passed=False, grade="NUMERICAL", hard=True)
    rec.add("interpretations", [
        {"name": "Lee-Wick / CLOP prescription", "refs": "Lee & Wick, Nucl. Phys. B9 (1969) 209; PRD 2 (1970) 1033; "
         "Cutkosky-Landshoff-Olive-Polkinghorne, Nucl. Phys. B12 (1969) 281 [CLOP recalled from memory]; "
         "Grinstein-O'Connell-Wise arXiv:0805.2156",
         "claim": "complex-conjugate pole pairs can be excluded from asymptotic states with a modified contour; "
                  "unitarity argued order by order, microcausality violated at the scale of Im part"},
        {"name": "Anselmi-Piva fakeons", "refs": "arXiv:1801.00915, arXiv:1806.03605",
         "claim": "a different quantisation prescription turns the would-be ghost into a purely virtual particle; "
                  "perturbative unitarity claimed, at the price of violating microcausality"},
        {"name": "Donoghue-Menezes unstable ghost", "refs": "arXiv:1908.04170 (PRL 123, 171601)",
         "claim": "the ghost acquires a width with the 'wrong' sign, is not an asymptotic state; unitarity of the "
                  "stable-state S-matrix argued, with Planck-scale causality uncertainty"},
        {"name": "Bender-Mannheim PT-symmetric quantisation", "refs": "arXiv:0706.0207 [recalled from memory, id not re-verified]",
         "claim": "with a non-Dirac inner product the Pais-Uhlenbeck / fourth-order theory has a positive spectrum"}],
        tol=None, passed=None, grade="LITERATURE",
        note="listed, not endorsed: none of these is a proof of unitarity of the full non-perturbative theory; the first "
             "three references' arXiv ids were seen in the bibliography of arXiv:2007.00733")
    rec.data["critical_eps"] = float(eps_c)
    rec.data["answer"] = ("With asymptotically free logarithmic running of the Weyl coupling (eps > 0) the spin-2 ghost "
                          "does NOT stay on the real axis and does NOT move to an unphysical sheet: it becomes a "
                          "complex-conjugate (Lee-Wick) pair on the physical sheet, for all 0 < eps < 1/W(1/e) = 3.591. "
                          "For the opposite sign of the logarithm it moves to the second sheet and a Landau-type "
                          "tachyon appears on the physical sheet. Model-dependent: one-loop logarithm with k^2 -> p^2.")
    return rec.out()


# ===========================================================================
# L1 : what has actually been computed for the fluctuation graviton
# ===========================================================================
def sec_L1(mode: str) -> dict:
    rec = Rec("L1")
    table = [
        {"arxiv": "1506.07016", "authors": "Christiansen, Knorr, Meibohm, Pawlowski, Reichert", "title": "Local Quantum Gravity",
         "journal": "Phys. Rev. D 92, 121501 (2015)",
         "verified": "abstract page + PDF pp. 2-4 read",
         "what_was_computed": "Euclidean vertex expansion on flat background with full graviton and ghost propagators and "
                              "the dynamical graviton three-point function; momentum-dependent anomalous dimensions "
                              "eta_h(p^2), eta_c(p^2) from Fredholm integral equations; de Donder gauge, Landau limit",
         "numbers_quoted": {"(g*, mu*, lam3*)": [0.66, -0.59, 0.11], "(theta_1/2, theta_3) [their sign convention]": "(-1.4 +- 4.1 i, 14)"},
         "eta_h_fixed_point_value": None,
         "note": "no single fixed-point number for eta_h is printed on the pages read; criterion T3(ii) cannot be tested "
                 "from this paper alone. Claim relevant here: momentum locality of the flows."},
        {"arxiv": "2102.02217", "authors": "Bonanno, Denz, Pawlowski, Reichert", "title": "Reconstructing the graviton",
         "journal": "SciPost Phys. 12, 001 (2022)",
         "verified": "abstract page + PDF pp. 1-7 read",
         "what_was_computed": "RECONSTRUCTION of spectral functions from Euclidean fRG data (flat background, vertex "
                              "expansion with Einstein-Hilbert tensor structures, Lambda_n ~ 0, eta_c ~ 0); fluctuation "
                              "graviton spectral function found positive; background graviton spectral function proven "
                              "to have negative parts with vanishing total weight (Oehme-Zimmermann superconvergence)",
         "numbers_quoted": {"eta_h": 1.03, "Z_h^UV": 0.64, "eta_gbar": -2, "Z_gbar^UV": 24.1},
         "eta_h_fixed_point_value": 1.03,
         "note": "their eqs. (24)-(34): UV form G ~ Z/(p^2)^(1-eta/2); rho ~ 2 sin(pi eta/2) Z/lambda^(2-eta). They "
                 "stress that eta_h is approximation dependent and that negative background spectral weight does not "
                 "by itself signal a unitarity violation.  The verifier's fetch tool reported a possible in-paper "
                 "inconsistency for Z_gbar^UV (24.1 in eq. (25), about 18.5 in a figure caption); not verified."},
        {"arxiv": "2111.13232", "authors": "Fehre, Litim, Pawlowski, Reichert",
         "title": "Lorentzian quantum gravity and the graviton spectral function", "journal": "PRL 130, 081501 (2023) [journal ref recalled]",
         "verified": "abstract page + PDF pp. 1-5 read",
         "what_was_computed": "direct Lorentzian (spectral, Callan-Symanzik-type regulator) flow of the TT graviton "
                              "two-point function on flat Minkowski background, Einstein-Hilbert based, vertices at "
                              "vanishing momentum, multi-graviton continuum not fed back; result: positive spectral "
                              "function = massless delta peak + continuum, rho_h ~ lambda^(eta_h* - 2) in the UV",
         "numbers_quoted": {"(g, eta_h, mu)*": [1.06, 0.96, -0.34], "theta": "2.49 +- 3.17 i",
                            "(c_mu, c_eta)": [1.77, 0.49], "A_h(EFT) = 61/(60 pi)": 0.32, "A_h(flow)": 0.49},
         "eta_h_fixed_point_value": 0.96,
         "note": "they state that the KL representation is ASSUMED for the TT mode and holds only if no poles/cuts "
                 "appear in the complex upper half plane, and that only the on-shell graviton delta peak is gauge "
                 "independent."},
    ]
    rec.add("literature_table", table, tol=None, passed=None, grade="LITERATURE",
            note="every row quoted, none recomputed; 'verified' says what the builder read; the verifier re-read all "
                 "three through the ar5iv HTML (summarising fetch) and found every characterisation in the table "
                 "(reconstructed versus direct, positivity, eta_h) matching")
    # consistency of my reading with the quoted numbers, and the T3(ii) window
    gS, cS = sp.symbols("g c", positive=True)
    eta_formula = 2 * gS / (2 * cS + gS)                                 # arXiv:2111.13232 eq. (13)
    gap_expr = sp.simplify(2 - eta_formula)                                # must equal 4c/(2c+g) > 0 for g, c > 0
    in_window = (sp.simplify(gap_expr - 4 * cS / (2 * cS + gS)) == 0 and gap_expr.is_positive is True
                 and sp.simplify(eta_formula).is_positive is True)
    eta_val = float(eta_formula.subs({gS: 1.06, cS: 0.49}))
    mu_val = -1.06 / (1.77 + 1.06)
    Ah_eft = 61 / (60 * math.pi)
    Ah_flow = 35 / (9 * math.sqrt(3)) - 11 / (2 * math.pi)
    ok_read = (abs(eta_val - 1.04) < 0.006 and abs(mu_val + 0.38) < 0.006 and abs(Ah_eft - 0.32) < 0.006
               and abs(Ah_flow - 0.49) < 0.006)
    rec.add("reading_consistency_2111.13232",
            {"eta_h* = 2 g*/(2 c_eta + g*)": eta_val, "quoted": 1.04, "mu* = -g*/(c_mu + g*)": mu_val, "quoted_mu": -0.38,
             "61/(60 pi)": Ah_eft, "35/(9 sqrt 3) - 11/(2 pi)": Ah_flow},
            tol="agreement with the numbers printed in the paper to their quoted digits", passed=ok_read,
            grade="LITERATURE", hard=False, kind="transcription",
            note="transcription guard: the formulas and constants typed in from the paper reproduce the numbers printed "
                 "there; not a recomputation of the flow and not evidence for any computed claim")
    tests = []
    for src, eta in (("2102.02217 eta_h", 1.03), ("2111.13232 eta_h*", 0.96), ("2111.13232 analytic eta_h*(g*=1.06)", eta_val),
                     ("2102.02217 eta_gbar (background)", -2.0)):
        tests.append({"source": src, "eta": eta, "inside_0<=eta<2": bool(0 <= eta < 2),
                      "sign_of_UV_spectral_density sin(pi eta/2)": int(np.sign(round(math.sin(math.pi * eta / 2), 12)))})
    rec.add("eta_h_formula_inside_window_for_all_couplings",
            {"eta_h*(g, c)": str(eta_formula), "2 - eta_h*": str(gap_expr)},
            tol="exact (sympy, positive symbols): 2 - eta_h* == 4 c/(2 c + g), and both eta_h* and 2 - eta_h* are positive "
                "for all g, c > 0", passed=bool(in_window), grade="LITERATURE", hard=False, kind="exact",
            note="algebra on the formula eta_h* = 2 g*/(2 c_eta + g*) QUOTED from arXiv:2111.13232 eq. (13): whatever the "
                 "values of g* > 0 and c_eta > 0, that formula gives 0 < eta_h* < 2 (inside the NECESSARY window of T3(ii))")
    rec.add("T3ii_applied_to_reported_UV_scaling", {"tests": tests},
            tol=None, passed=None, grade="LITERATURE",
            note="informational table (typed-in literature values against the fixed window 0 <= eta < 2; not a gate, it "
                 "cannot fail): the reported fluctuation-graviton UV scalings (eta_h ~ 1) lie INSIDE the necessary window, "
                 "consistent with the positive rho_h those papers report; the background value eta = -2 lies outside, "
                 "consistent with their proof of negative parts.  Being inside the window is necessary, not sufficient.  "
                 "In arXiv:2111.13232 the power law is stated for the continuum part of the spectral function.")
    rec.data["caveats"] = [
        "All three computations are truncations (Einstein-Hilbert tensor structures, flat background, selected vertices).",
        "eta_h is gauge and approximation dependent; only the on-shell graviton pole is gauge independent (2111.13232).",
        "Positivity of the TT graviton spectral function is neither necessary nor sufficient for unitarity of the S-matrix.",
        "No computation of the graviton spectral function exists for a truncation that includes the C^2 and R^2 "
        "operators with their full momentum dependence (to my knowledge; not verified by a literature search).",
    ]
    return rec.out()


# ===========================================================================
# driver
# ===========================================================================
SECTIONS = {"T1": sec_T1, "T2": sec_T2, "T3": sec_T3, "N1": sec_N1, "N2": sec_N2, "N3": sec_N3, "L1": sec_L1}

# first violating orders of complete monotonicity found by the verifier's independent dense scan
# (_build/verify/A3/p2_cm.py, p2_cm_fine.py: step 0.025 on x in [-3, 6], then 0.005; 70 and 110 digits)
VERIFIER_CM_ORDERS = {"separatrix": 18, "typeIa_Lambda0G0=-0.01": 16, "typeIa_Lambda0G0=-0.1": 8,
                      "typeIa_Lambda0G0=-1.0": 3, "typeIa_Lambda0G0=-5.0": 2}

OPEN_STATEMENT = (
    "OPEN: existence of a fixed-point effective action Gamma_* (all orders of the derivative expansion, i.e. full "
    "form factors f_C(p^2), f_R(p^2)) whose transverse-traceless graviton two-point function, continued to "
    "Lorentzian signature, is a Stieltjes function of p^2: G_TT(p^2) = Z/p^2 + int_0^inf rho(s)/(p^2+s) ds with "
    "Z >= 0 and rho >= 0 (then analytic in C \\ (-inf, 0] with Im G * Im p^2 <= 0), with UV scaling exponent "
    "0 <= eta_h < 2, and with finitely many relevant directions.  A necessary sub-question (NOT equivalent, and "
    "not decided by finitely many orders): does the spin-2 pole of the R + R^2 + C^2 truncation fail to converge "
    "to a finite location as the order of the derivative expansion is increased?  Non-convergence of that one "
    "pole would not be sufficient for the Stieltjes property (other poles, complex branch points, a negative "
    "continuum and eta_h outside [0, 2) remain possible), and Hurwitz's theorem applies only inside the domain of "
    "locally uniform convergence of the derivative expansion, whereas at the Benedetti-Machado-Saueressig fixed "
    "point the candidate zero sits at |p^2| of order k^2, where convergence is unknown.  Caveat: the graviton "
    "propagator is gauge dependent and not an observable; the physical statement is positivity/unitarity of the "
    "S-matrix (amplitudes), for which positivity of rho_h is neither necessary nor sufficient.")

SCOPE_N1B = (
    "ONE object in ONE scheme: the naive RG-improved BACKGROUND propagator D(p^2) := G_k|_(k^2=p^2)/p^2 of the "
    "single-metric Einstein-Hilbert truncation, Litim regulator, harmonic gauge, D = 4 (exactly the beta functions "
    "of critical_point_audit.frg_eh_betas), with the ansatz k^2 = p^2, on trajectories defined by infrared data.  "
    "The branch points sit exactly on the locus Q = 0 where eta_N = g Ne/Q diverges, i.e. where the truncation "
    "itself is outside its domain of validity, so their existence and type (not only their location) are "
    "truncation-artefact candidates.  The conclusion to draw is about the naive RG-improved background propagator, "
    "not about the theory; the fluctuation graviton has an independent anomalous dimension eta_h.")

DIMENSION_INPUTS = (
    "D = 4 and a flat background are INPUTS throughout this part; no dimension and no target geometry is selected, "
    "detected or claimed as an output anywhere in it.  (1) T1 uses the four-dimensional Barnes-Rivers projectors "
    "(P0s = theta theta/3, traces 5, 3, 1, 1), the four-dimensional Weyl tensor and the resulting 4D coefficients "
    "(1/2, 3, -1/4), on flat Euclidean space with Lambda = 0.  (2) T3(iii) uses beta_g = (2 + eta_N) g, so "
    "eta_N = -2 and the 1/p^4 law are the D = 4 values (2 - D in general).  (3) T4 and all of N1(b) use the "
    "Einstein-Hilbert flow at D = 4 only (critical_point_audit.frg_eh_betas(., ., 4) and its replica), with the "
    "Litim regulator and harmonic gauge fixed.  (4) N2(E) and N3 use four-dimensional fixed-point numbers from the "
    "literature and the 4D one-loop coefficient 133/10.  (5) Every propagator, spectral representation and momentum "
    "variable presupposes flat Euclidean / Minkowski space, although the fixed points have Lambda* != 0, for which "
    "flat space is not a solution (this applies to T1, to the BMS reading in N2(E) and equally to N1(b)).  (6) The "
    "scale identification k^2 = p^2 and the Planck unit G0 := G_k at the infrared starting scale are inputs of N1.")

SOURCES = {
    "how_read": {
        "arXiv:0901.2984 (Benedetti, Machado, Saueressig)": "PDF read by the builder and, independently, by the verifier "
                                                              "(pp. 1-8: eqs. (4), (6), (8), (12), (13), (15), (16))",
        "hep-th/0607128 (Codello, Percacci)": "PDF read by the builder (eqs. (7), (8), (10)); not re-fetched by the "
                                               "verifier or the repair engineer; the quoted beta-function coefficients "
                                               "reproduce the published fixed-point numbers",
        "arXiv:2009.06637 (Platania, Wetterich)": "NOT proofread page by page by anyone in this audit: builder, verifier "
                                                   "and repair engineer each read the ar5iv HTML through a summarising "
                                                   "fetch tool (the repair engineer with verbatim segments requested for "
                                                   "footnote 1, the Conclusions and eqs. (6)-(8)); a human should confirm "
                                                   "the wording against the published version (Phys. Lett. B 811, 135911)",
        "arXiv:2007.00733 (Draper, Knorr, Ripken, Saueressig)": "builder: PDF; verifier: ar5iv HTML via a summarising fetch",
        "arXiv:2102.02217, 2111.13232, 1506.07016": "builder: abstract pages and PDF pages (see L1 table); verifier: ar5iv "
                                                    "HTML via a summarising fetch (2102.02217: first 100k characters only)",
        "arXiv:2007.04396": "abstract only",
    },
    "recalled_not_verified": ["Stelle potential formula (Gen. Rel. Grav. 9, 353)", "Widder sufficiency theorem (1938)",
                              "Szego curve / W(1/e) asymptotics of zeros of exponential partial sums (1924)",
                              "Mercer-Roberts estimator (self-tested here on an exact square-root function)",
                              "Bernstein and Hurwitz theorems (classical, cited without proof)",
                              "characterisation of Stieltjes functions by analyticity and Im G * Im z <= 0",
                              "CLOP reference", "Bender-Mannheim arXiv:0706.0207", "journal reference of 2111.13232"],
}

CAVEATS = [
    SCOPE_N1B,
    "'rho_arc' is not a spectral function: it is Im D(-s - i0)/pi continued along arcs |p^2| = const, and it jumps "
    "at the modulus of each principal-sheet branch point.  The negative-residue pole lives on a different, "
    "non-canonical sheet (continuation along the negative axis from the infrared).  No canonical physical sheet "
    "exists once there are complex branch points.",
    "Complex critical exponents (computed here: data.T3.fixed_point) are themselves truncation dependent: arXiv:0901.2984 "
    "eq. (13) reports four REAL exponents once C^2 is included.  The spiral must not be treated as structural, in "
    "either direction; the sign oscillation of the arc discontinuity is shown for D = g/p^4 only, whose fixed-point "
    "term has no discontinuity on the negative axis.",
    "The complete-monotonicity orders are upper bounds from a scan of stated density (a finer scan can only lower "
    "them); they are not properties proved for all x.",
    "Trajectories are defined by infrared data at k = e^-7 M_Pl and integrated upward (well conditioned).  "
    "'Separatrix' means lam = 0 at that scale (|Lambda0 G0| < 1e-11).  Only Lambda0 <= 0 trajectories exist for all "
    "k; Type IIIa (Lambda0 > 0) terminate on Q = 0 and are not analysed.  Moving the infrared starting scale "
    "changes the object slightly (receipt: branch_point_stability, 'definition' ambiguity).",
    "Newton-flow searches that do not converge within the step budget are discarded and counted; seeds whose "
    "vertical path fails are counted.  The list of branch points is therefore not guaranteed complete.  The "
    "principal-sheet verdict uses eight approach distances with thresholds fixed in advance; end points that do "
    "not meet either threshold are reported as 'undetermined' (soft failure), not silently dropped.",
    "The principal-sheet classification of the builder's receipt (two approach distances) was incomplete: the "
    "eight-distance test classifies some further end points as principal-sheet branch points.  The verifier "
    "re-tested only the end points the builder had flagged.",
    "The log-periodic spacing and the sign oscillation come from the linearised flow (asymptotic derivation, not a "
    "theorem) and are verified numerically on the members found.",
    "All numerical gate thresholds of N1(b) were set by the builder or by the two repair engineers with knowledge of "
    "earlier standard-mode results; they are reproducibility gates of the stated findings, not blind predictions.",
    "Thresholds chosen or changed AFTER seeing results (disclosed, not error estimates): (i) the two sanity gates of "
    "the SPM check (nearest complex SPM pole within 0.25 |z_b| of the first ODE branch point; cumulative weight "
    "within 15% of the arc continuation); (ii) the number of approach distances of the principal-sheet test "
    "(six -> eight); (iii) the selection rule for the members of the log-periodic tower (g_b tolerance -> predicted "
    "position within 10%); (iv) the convergence criterion for an SPM pole (stable to 1e-3 / 1e-2 over the three "
    "largest sizes and to 1e-3 under the second data set; the builder's match tolerances 1e-3 and 1e-2 were kept); "
    "(v) the rotation radii of the negative-axis continuation (fixed -6, -4.5, -3 -> below the lowest "
    "principal-sheet branch point found, after Lambda0 G0 = -0.001 failed the reality gate in a tuning run).",
    "The negative-axis pole depends discontinuously on the trajectory as Lambda0 G0 -> 0-: for small |Lambda0 G0| a "
    "conjugate pair of principal-sheet branch points sits next to the negative axis at |p^2| of order |Lambda0 G0| "
    "M_Pl^2, and the continuation 'from the infrared' starts below it, whereas on the separatrix no such pair "
    "exists (compare the pole positions of the separatrix and of the smallest |Lambda0 G0| in headline_numbers).  "
    "This is another expression of the fact that the sheet is not canonical.",
    "Schlessinger point method: a multi-point Pade is ill conditioned; working precision is scaled with the number "
    "of points and every size is run at two precisions and with a second, independently integrated data set.  Poles "
    "that move under the second data set are not determined by the data.  Pointwise spectral densities from SPM are "
    "not comparable with the ODE continuation (pole strings).",
    "T1 is the flat-space tree-level statement at Lambda = 0.  With Lambda != 0 flat space is not a solution.",
    "N2: Hurwitz's theorem is cited, not proved here; it applies only inside the domain of locally uniform "
    "convergence and presupposes that the truncated functions converge at all (in the functional RG the couplings "
    "move with the truncation order).  Cases A-D are illustrations on model form factors, not statements about "
    "quadratic gravity.",
    "N2(E): the BMS ratio depends on the unknown theta*; theta = 0 and the one-loop theta are reported.  Whether "
    "the pole is 'removed' (c2 < -1) is not decidable from the printed digits.  The one-loop quadratic-gravity beta "
    "functions and the BMS fixed point are quoted, not recomputed.",
    "N3 is a model: constant G, one-loop beta_lam, RG logarithm promoted to ln p^2 on the principal branch.",
    "L1 is literature only (truncated, Einstein-Hilbert-based, gauge-dependent computations).  In arXiv:2111.13232 "
    "the UV power law is stated for the continuum part of the spectral function.  The verifier's fetch tool "
    "reported a possible in-paper inconsistency for Z_gbar^UV in arXiv:2102.02217 (24.1 in eq. (25), about 18.5 in "
    "a figure caption); not verified.",
    "Checks of kind 'transcription' compare typed-in literature constants with each other; they guard the "
    "transcription and are not evidence for any computed claim.  They are soft and are counted separately in "
    "meta.check_summary.",
    "Seeds: T1, T2, T3 use the listed seeds; N1, N2, N3 are deterministic (their seed entries are unused).",
]

NOT_DONE = [
    "No computation of the fluctuation-graviton propagator or its spectral function; L1 is literature only.",
    "No derivative expansion beyond R + R^2 + C^2 at the fixed point, so the order-by-order pole-location test "
    "could not be applied to the Stelle pole: its status stays OPEN.",
    "No S-matrix or amplitude-level positivity statement.",
    "Regulator and gauge dependence of the N1(b) singularity structure was not scanned (only the lab's scheme); "
    "no bimetric / fluctuation-field truncation.",
    "Type IIIa (Lambda0 > 0) trajectories were classified but not analysed (G_k is not defined for all k there).",
    "No exhaustive search for branch points: the Newton-flow seeds cover x in [-2, 5] and six starting phases.",
    "No rigorous (interval-arithmetic) enclosure of any branch point, pole or derivative sign; all N1(b) numbers "
    "are floating-point or multiprecision numerics with the stated cross-checks.",
    "arXiv:2009.06637 was not proofread against the PDF or the published version; arXiv:2007.04396 not read beyond "
    "the abstract; hep-th/0607128 not re-fetched; Stelle's 1978 potential formula and the journal references not "
    "checked against sources.",
    "The proof of T1-T4 is in the module docstring and in exact symbolic checks; no formal (machine-checked) proof.",
    "Full mode: the Schlessinger point method is run with up to 96 points on every trajectory and with 128 points on "
    "the separatrix and on Lambda0 G0 = -5 only (cost); standard mode runs it on those two trajectories only, quick "
    "mode on the separatrix with up to 48 points.",
]


class ReceiptPathError(ValueError):
    """Raised before anything is computed when --output names another mode's default receipt."""


def default_receipt_path(mode: str) -> Path:
    """full -> <stem>_results.json (canonical); standard / quick -> <stem>_results_<mode>.json."""
    assert mode in MODES, mode
    return HERE / (f"{STEM}_results.json" if mode == "full" else f"{STEM}_results_{mode}.json")


def script_sha256() -> str:
    return hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()


def _f(x, nd=5):
    """ASCII number for claim texts; 'n/a' if this run did not produce it."""
    try:
        return f"{float(x):.{nd}g}"
    except (TypeError, ValueError):
        return "n/a"


def _zpm(z, nd=5):
    """'(re -+ im i)' for the lower-half-plane member z = {'re':, 'im':} of a conjugate pair."""
    try:
        return f"({float(z['re']):.{nd}g} -+ {abs(float(z['im'])):.{nd}g} i)"
    except (TypeError, KeyError, ValueError):
        return "n/a"


def _tlabel(lab: str) -> str:
    return "separatrix" if lab == "separatrix" else "Lambda0 G0 = " + lab.split("=")[1]


def headline_numbers(data: dict) -> dict:
    """Numbers quoted in the claims, extracted from THIS run (nothing hard-coded)."""
    out = {}
    for lab, tr in data.get("N1", {}).get("trajectories", {}).items():
        cm = tr.get("cm") or {}
        pole = tr.get("ir_sheet_pole") or {}
        stab = tr.get("branch_point_stability") or {}
        spm = tr.get("spm_converged_real_negative_poles")
        out[lab] = {
            "Lambda0_G0": tr.get("Lambda0_G0_input"),
            "eta_min": (tr.get("eta") or {}).get("eta_min"),
            "principal_sheet_branch_points": tr.get("principal_sheet_branch_points"),
            "first_branch_point_(nearest_in_angle_to_Euclidean_axis)":
                tr.get("first_principal_branch_point_(nearest_in_angle_to_Euclidean_axis)"),
            "smallest_modulus_branch_point": tr.get("smallest_modulus_principal_branch_point"),
            "first_branch_point_numerical_rel_error": stab.get("numerical_rel_error_of_zhat_b"),
            "first_branch_point_IR_definition_rel_ambiguity": stab.get("definition_rel_ambiguity_of_zhat_b_(IR start)"),
            "cm_first_violating_order_upper_bound": cm.get("first_violating_order_upper_bound"),
            "cm_at_x": cm.get("at_x"),
            "cm_scan": {"coarse": cm.get("coarse_grid"), "fine": cm.get("fine_grid")},
            "negative_axis_pole_shat_c": pole.get("shat_c"),
            "negative_axis_pole_residue": pole.get("residue_of_D_hat"),
            "negative_axis_pole_confirmed_by_SPM":
                (spm.get("ODE_negative_axis_pole_confirmed_by_SPM") if isinstance(spm, dict) else "SPM not run"),
            "SPM_converged_real_negative_poles": (spm.get("n_converged") if isinstance(spm, dict) else None),
        }
    return out


def aggregate_checks(cfg: dict, data: dict) -> list:
    """Cross-trajectory checks of N1(b), built from the per-trajectory data of this run."""
    trs = data.get("N1", {}).get("trajectories", {})
    out = []
    # (1) independent confirmation of the negative-axis pole by the Euclidean-data continuation (SPM)
    rows, contradiction = [], False
    for lab in cfg["n1_trajectories"]:
        spm = (trs.get(lab) or {}).get("spm_converged_real_negative_poles")
        if not isinstance(spm, dict):
            continue
        bad = [r for r in spm["poles"] if not r["agrees_with_ODE_pole"]]
        contradiction |= bool(bad)
        rows.append({"trajectory": lab, "SPM_converged_real_negative_poles": spm["n_converged"],
                     "ODE_pole_confirmed_by_SPM": spm["ODE_negative_axis_pole_confirmed_by_SPM"],
                     "converged_SPM_poles_not_matching_the_ODE_pole": bad})
    confirmed = [r["trajectory"] for r in rows if r["ODE_pole_confirmed_by_SPM"]]
    ref = "typeIa_Lambda0G0=-5.0"
    ref_required = (ref in cfg["n1_spm_trajectories"] and ref in cfg["n1_trajectories"]
                    and max(cfg["n1_spm_sizes"]) >= 64)
    if contradiction or (ref_required and ref not in confirmed):
        passed = False
    elif confirmed:
        passed = True
    else:
        passed = None
    out.append(make_check(
        "N1.b_negative_axis_pole_independent_confirmation",
        {"per_trajectory": rows, "trajectories_with_SPM": len(rows), "confirmed_on": confirmed,
         "not_confirmed_on": [r["trajectory"] for r in rows if not r["ODE_pole_confirmed_by_SPM"]],
         "reference_trajectory_required_in_this_mode": ref_required},
        "expectation fixed before the comparison (see the per-trajectory entries spm_vs_ode_negative_axis_pole): "
        "False if any converged SPM pole does not coincide with the ODE pole, or if the reference trajectory "
        "Lambda0 G0 = -5 (confirmed by builder and verifier; required when it is analysed with SPM sizes >= 64) is not "
        "confirmed; True if at least one trajectory is confirmed and none contradicts; otherwise informational",
        passed, "NUMERICAL", True,
        "The negative-axis pole of the ODE continuation is independently confirmed (Euclidean data only) on the "
        "trajectories listed under 'confirmed_on' and on no others.  The reference requirement uses prior knowledge "
        "from the builder's and verifier's runs and is a reproducibility gate, not a prediction."))
    # (2) dense-scan complete-monotonicity orders against the verifier's independent dense scan
    cmp_rows, ok, n_cmp = [], True, 0
    for lab, n_ver in VERIFIER_CM_ORDERS.items():
        if lab not in trs:
            continue
        n_here = (trs[lab].get("cm") or {}).get("first_violating_order_upper_bound")
        n_cmp += 1
        ok &= (n_here is not None and n_here <= n_ver)
        cmp_rows.append({"trajectory": lab, "this_run": n_here, "verifier_dense_scan": n_ver,
                         "equal": n_here == n_ver})
    out.append(make_check(
        "N1.b_cm_orders_vs_verifier_dense_scan", cmp_rows,
        "upper bound of this run <= the first violating order found by the verifier's independent dense scan "
        "(18, 16, 8, 3, 2), on every trajectory analysed in this mode",
        (ok if n_cmp else None), "NUMERICAL", True,
        "ported decisive check: the builder's 12-point sampling had given 22, 16, 10, 4, 2.  The verifier's numbers are "
        "typed in (VERIFIER_CM_ORDERS); the numbers of this run are computed.  'equal' is reported per trajectory; a "
        "smaller value here would be a tighter upper bound from a finer scan."))
    return out


def _spm_separatrix_summary(cv: dict) -> dict:
    v = cv.get("N1.b_separatrix.spm_continuation_from_euclidean_data") or {}
    cw = (v.get("cumulative_weight_on_negative_axis_largest_N") or [{}])[0]
    return {"sizes": v.get("sizes"), "dist": v.get("nearest_complex_pole_to_ODE_branch_point(dist/|z_b|)"),
            "prec": v.get("max_rel_pole_shift_between_working_precisions"), "cw": cw,
            "cw_rel": v.get("cumulative_weight_rel_diff_first_cut"),
            "cw_by_size": v.get("cumulative_weight_rel_diff_first_cut_by_size"), "gates": v.get("gates") or {},
            "calib": v.get("calibration_on_known_function_largest_N"), "digits": v.get("working_digits"),
            "stable": v.get("significant_poles_(total, stable to 1e-3 under the second data set)")}


def build_claims(mode: str, cfg: dict, data: dict, checks: list) -> list:
    """Final claims registry.  Every number in a statement or evidence text is formatted from THIS run
    (headline numbers, check values) or is an exact constant computed here; 'n/a' marks a number the run did
    not produce.  Literature values are named as such."""
    cv = {c["name"]: c.get("value") for c in checks}
    hn = headline_numbers(data)
    labs = [lab for lab in cfg["n1_trajectories"] if lab in hn]
    sep = hn.get("separatrix", {})
    W1e = float(mp.lambertw(mp.exp(-1)))
    eps_c = 1.0 / W1e
    th = (data.get("T3", {}).get("fixed_point") or {})
    th_im = th.get("theta_im")
    pred = None
    if th_im:
        pred = -2j * math.pi / complex(th["theta_re"], -th_im)
    per = lambda fn: "; ".join(f"{_tlabel(lab)}: {fn(hn[lab])}" for lab in labs) if labs else "n/a"
    n_traj = len(labs)
    eta_txt = per(lambda h: _f(h["eta_min"], 5))
    bp_first_txt = per(lambda h: (lambda b: "n/a" if not b else
                                  f"{_zpm(b['zhat_b'])} (|z_b| = {_f(b['abs'], 5)}, arg = -+{_f(abs(b['arg_deg']), 4)} deg)")(
        h["first_branch_point_(nearest_in_angle_to_Euclidean_axis)"]))
    bp_small_txt = per(lambda h: (lambda b: "n/a" if not b else f"{_zpm(b['zhat_b'])} (|z_b| = {_f(b['abs'], 5)})")(
        h["smallest_modulus_branch_point"]))
    bp_count_txt = per(lambda h: str(len(h["principal_sheet_branch_points"] or [])))
    bp_err_txt = per(lambda h: f"{_f(h['first_branch_point_numerical_rel_error'], 2)} / "
                               f"{_f(h['first_branch_point_IR_definition_rel_ambiguity'], 2)}")
    cm_txt = per(lambda h: f"n <= {h['cm_first_violating_order_upper_bound']} (at x = ln k = {_f(h['cm_at_x'], 4)})"
                 if h["cm_first_violating_order_upper_bound"] is not None else "no violation found up to the tested order")
    pole_txt = per(lambda h: f"p^2 = -{_f(h['negative_axis_pole_shat_c'], 7)} M_Pl^2, residue {_f(h['negative_axis_pole_residue'], 6)}")
    spm_labs = [lab for lab in labs if hn[lab]["negative_axis_pole_confirmed_by_SPM"] != "SPM not run"]
    spm_yes = [lab for lab in spm_labs if hn[lab]["negative_axis_pole_confirmed_by_SPM"] is True]
    spm_no = [lab for lab in spm_labs if hn[lab]["negative_axis_pole_confirmed_by_SPM"] is not True]
    names = lambda ls: ", ".join(_tlabel(q) for q in ls) if ls else "none"
    cm0 = (sep.get("cm_scan") or {})
    coarse, fine = (cm0.get("coarse") or {}), (cm0.get("fine") or {})
    spm = _spm_separatrix_summary(cv)
    def _spiral_row(lab):
        t_ = cv.get(f"N1.b_{lab}.log_periodic_branch_point_spacing") or {}
        v_ = cv.get(f"N1.b_{lab}.spiral_log_periodic_sign_oscillation_of_rho") or {}
        gaps_ = v_.get("gaps") or []
        return (f"{t_.get('members_of_the_sequence_found', 'n/a')} tower members (last spacing off by "
                f"{_f(t_.get('rel_err_of_last_spacing'), 2)}), {len(v_.get('zero_crossings_x') or [])} sign changes"
                + (f" (last gap {_f(gaps_[-1], 5)})" if gaps_ else ""))
    spiral_txt = "; ".join(f"{_tlabel(lab)}: {_spiral_row(lab)}" for lab in labs) or "n/a"
    spac = cv.get("N1.b_separatrix.log_periodic_branch_point_spacing") or {}
    spir = cv.get("N1.b_separatrix.spiral_log_periodic_sign_oscillation_of_rho") or {}
    lin = (spir.get("linearised_flow_check") or [{}])[-1]
    rho_s = cv.get("N1.b_separatrix.rho_arc_sign_structure") or {}
    mono = cv.get("N1.b_separatrix.monodromy_first_branch_point") or {}
    mr = cv.get("N1.b_separatrix.branch_point_from_real_taylor_coefficients") or {}
    bpchk = cv.get("N1.b_separatrix.complex_branch_points_on_principal_sheet") or {}
    scan = cv.get("N1.b_trajectory_classification_scan") or []
    n_Ia = sum(1 for sc in scan if sc.get("type") == "Ia")
    t2r = cv.get("T2.random_masses_exact_rational") or {}
    t2p = cv.get("T2.real_polynomial_inverse_propagators") or {}
    A = cv.get("N2.A_exponential_truncation_poles_run_away") or {}
    At, Asz = A.get("table") or [], A.get("odd_order_real_root_asymptotics") or []
    Bv = cv.get("N2.B_platania_wetterich_log_example") or {}
    Cv = cv.get("N2.C_true_ghost_is_reproduced_by_truncations") or {}
    Dv = cv.get("N2.D_DKRS_tanh_form_factor") or {}
    Ev = cv.get("N2.E_BMS_fixed_point_spin2_pole_ratio") or {}
    E1 = cv.get("N2.E_one_loop_fixed_point_spin2_pole_ratio") or {}
    n3b = cv.get("N3.benchmark_lam0=1") or {}
    n3rows = cv.get("N3.pole_structure_vs_eps") or []
    n3sum = cv.get("N3.sum_rule_1+int_rho+sum_Res=0") or []
    a_sel = [r for r in At if r["n"] in (1, 3, 11, 12, 64)]
    a_minroot = (f"{', '.join(_f(r['min_abs_root_over_n'], 4) for r in a_sel)} at n = {', '.join(str(r['n']) for r in a_sel)}"
                 if a_sel else "n/a")
    a_res = "; ".join(f"n = {r['n']}: 10^{_f(r['log10_abs_residue'], 4)}" for r in (Asz[:1] + Asz[-1:])) or "n/a"
    b_rng = "; ".join(f"a = {k_}: N*Res from {_f(v_['rows'][0]['N*residue'], 4)} (N = {v_['rows'][0]['N']}) to "
                      f"{_f(v_['rows'][-1]['N*residue'], 4)} (N = {v_['rows'][-1]['N']})" for k_, v_ in Bv.items()) or "n/a"
    c_rows = Cv.get("rows") or []
    c_txt = (f"location error {_f(c_rows[11]['pole_error'], 2)} at N = {c_rows[11]['N']}"
             + (f" and {_f(c_rows[-1]['pole_error'], 2)} at N = {c_rows[-1]['N']}" if len(c_rows) > 12 else "")
             + f", residue negative at every order and converging to the exact {_f(Cv.get('exact_residue'), 6)}"
             if len(c_rows) >= 12 else "n/a")
    d_rows = Dv.get("rows") or []
    d12 = next((r for r in d_rows if r["order_n_in_p2"] == 12), d_rows[0] if d_rows else None)
    d_txt = (f"lowest pole pair error {_f(d12['lowest_pole_error'], 2)} at order {d12['order_n_in_p2']}"
             + (f" and {_f(d_rows[-1]['lowest_pole_error'], 2)} at order {d_rows[-1]['order_n_in_p2']}"
                if d_rows[-1] is not d12 else "")
             + f"; the other truncation poles at the largest order ({d_rows[-1]['order_n_in_p2']}) have |w| in [{_f(d_rows[-1]['spurious_min_mod'], 5)}, {_f(d_rows[-1]['spurious_max_mod'], 5)}] "
             f"(radius of convergence pi/2 = {_f(math.pi / 2, 5)})" if d_rows else "n/a")
    n3x = n3b.get("pole_x = p^2/m2^2") or {}
    n3res = n3b.get("residue") or {}
    n3max = max((abs(r["value"]) for r in n3sum), default=None)

    C = []

    def claim(cid, statement, grade, scope, evidence, keys):
        assert grade in GRADES, grade
        C.append({"id": cid, "statement": statement, "grade": grade, "scope": scope, "evidence": evidence,
                  "receipt_keys": list(keys)})

    claim("T1",
          "Stelle decomposition in the convention S = int sqrt(g)[C^2/(2 lam) - omega R^2/(3 lam) + (2 Lambda - R)/(16 pi G)] "
          "(Euclidean, flat background, Lambda = 0, D = 4): int sqrt(g) C^2|_2 = h[(1/2) p^4 P2]h, int sqrt(g) R^2|_2 = "
          "h[3 p^4 P0s]h, int sqrt(g) R|_2 = h[-(1/4) p^2 (P2 - 2 P0s)]h.  Saturated propagator D = 32 pi G [1/p^2 - "
          "1/(p^2+m2^2)] P2 - 16 pi G [1/p^2 - 1/(p^2+m0^2)] P0s with m2^2 = lam/(16 pi G) = -u1/(2 u3), m0^2 = "
          "lam/(32 pi G omega) = u1/(6 u2).  Res(massive spin-2) = -Res(graviton) identically, so for real couplings the "
          "massive spin-2 state is a ghost (G > 0, lam > 0), a tachyon (G > 0, lam < 0), or the graviton itself has "
          "negative residue (G < 0): no sign choice gives two healthy spin-2 poles.  (u3 is the C^2 coefficient only "
          "modulo the Euler term on Einstein backgrounds: arXiv:0901.2984 eq. (6).)",
          "THEOREM",
          "Tree level; flat Euclidean background with Lambda = 0; four-dimensional projectors; the action taken at face "
          "value as a classical action.  Says nothing by itself about a fully dressed propagator.",
          "Proof in the module docstring; all hard exact checks of section T1 (polynomial identities over QQ[p, h], "
          "exact Fraction spot checks, sympy partial fractions; the Einstein-Hilbert second variation re-derived by "
          "brute force from the non-linear plane-wave metric; the sign table is computed from the derived residues, "
          "not typed in).  Normalisation gate: Newton limit and Stelle potential coefficients (1, -4/3, 1/3).  "
          "Independently re-derived by the verifier in explicit coordinates.",
          ["T1.barnes_rivers_idempotent_orthogonal", "T1.barnes_rivers_completeness", "T1.barnes_rivers_traces",
           "T1.C2_quadratic_form", "T1.R2_quadratic_form", "T1.EH_quadratic_form",
           "T1.bruteforce_EH_second_variation", "T1.stelle_partial_fractions_spin2", "T1.stelle_partial_fractions_spin0",
           "T1.residues", "T1.spin2_no_healthy_sign_choice", "T1.masses_in_BMS_variables",
           "T1.newton_limit_and_stelle_potential"])
    claim("T2",
          "Alternating-residue lemma: for G(z) = 1/prod_{i<=n}(z + a_i) with real a_1 < a_2 < ... < a_n and n >= 2, "
          "Res_{z=-a_i} G = 1/prod_{j != i}(a_j - a_i) has sign (-1)^(i-1), where i counts the a_i in INCREASING order "
          "(the ordering is essential), and the residues sum to zero.  For any real polynomial P of degree >= 2 with "
          "simple roots, sum over roots of 1/P'(root) = 0 and conjugate roots carry conjugate residues.  Hence a real "
          "polynomial inverse propagator of degree >= 2 in p^2 has a negative-residue real pole, a complex-conjugate "
          "(Lee-Wick) pair or a multiple pole; 1/P is never the Stieltjes transform of a positive measure.",
          "THEOREM",
          "Exact statement about rational functions 1/P with P a real polynomial; applies to every local truncation "
          "whose inverse propagator is polynomial in p^2.",
          f"Proof in the module docstring.  Exact checks: symbolic identities n = 2..6 (brute force up to n = "
          f"{cfg['t2_sym_nmax']}, Lagrange form, residue sum, manifestly positive form of (-1)^(i-1) Res_i); exact "
          f"Fraction arithmetic on {t2r.get('trials', 'n/a')} random mass sets (n <= {t2r.get('n_max', 'n/a')}), "
          f"{t2r.get('violations', 'n/a')} violations; exact edge cases (negative leading coefficient, complex pairs, "
          f"repeated root).  Numerical confirmation (not part of the proof): {t2p.get('polynomials_tested', 'n/a')} random "
          f"real polynomials at 50 digits, {t2p.get('skipped_nearly_degenerate_roots', 'n/a')} skipped and counted.",
          ["T2.partial_fractions_symbolic_bruteforce", "T2.partial_fractions_symbolic_lagrange_n2_to_6",
           "T2.residue_sum_vanishes_symbolic_n2_to_6", "T2.residue_sign_alternation_symbolic_n2_to_6",
           "T2.general_real_polynomial_edge_cases", "T2.random_masses_exact_rational"])
    claim("T3",
          "Kallen-Lehmann / Stieltjes necessary conditions: if G(z) = int dmu(s)/(z+s) with mu >= 0, then (a) G is "
          "completely monotone, (b) z G(z) is non-decreasing with limit mu(total), (c) the Widder functionals W_k[G] = "
          "(-1)^(k-1) d^(2k-1)/dz^(2k-1)[z^k G] are >= 0 for all k, (d) G is analytic in the cut plane with Im G * Im z "
          "<= 0, (e) G -> 0 at infinity.  Consequences: (i) decay faster than 1/p^2 excludes a positive measure "
          "(superconvergence); (ii) an EXACT power law c (p^2)^(-1+eta/2), c > 0, is the transform of a positive "
          "measure if and only if 0 <= eta < 2, with rho = (c/pi) sin(pi eta/2) s^(-1+eta/2); for the UV scaling exponent "
          "of a general Stieltjes function 0 <= eta < 2 is NECESSARY but not sufficient (counterexample 2/(z+1) - "
          "1/(z+2), eta = 0, residue -1 at z = -2).  Complete monotonicity alone is strictly weaker than the Stieltjes "
          "property: the ghost dipole 1/z - 1/(z+1) is completely monotone at all orders but has W_1 = -1/(z+1)^2 < 0; "
          "the brief's wording 'Stieltjes (completely monotone)' is therefore wrong.",
          "THEOREM",
          "Necessary conditions only (sufficiency of the Widder hierarchy is LITERATURE, recalled, not used).  The "
          "'iff' holds for exact power laws only.",
          "Proof in the module docstring.  Exact checks: kernel identities up to k = "
          f"{cfg['t3_kmax']} (sympy), ghost-dipole counterexample, exact signs for 12 power laws, closed-form Beta "
          "integral (rational and symbolic exponent), exact counterexample for asymptotic scaling.  Numerical "
          "confirmations (graded NUMERICAL, not part of the proof): 30-digit quadrature of the dispersion integral "
          "and of the interpolating family (1 + z/a)^(eta/2)/z.",
          ["T3.kernel_complete_monotonicity", "T3.kernel_xG_monotone", "T3.kernel_widder_hierarchy",
           "T3.CM_does_not_imply_Stieltjes", "T3.power_law_window", "T3.power_law_dispersion_integral_exact",
           "T3.uv_scaling_window_is_necessary_not_sufficient"])
    claim("T3iii",
          "At a non-Gaussian fixed point in D = 4, beta_g = (2 + eta_N) g forces eta_N = -2 (2 - D in general), where "
          "eta_N is the anomalous dimension of the BACKGROUND Newton coupling.  With k^2 = p^2 this gives G = g*/p^4, "
          "which violates T3(b), (i), (ii): z G(z) is strictly decreasing and tends to 0.",
          "REFUTED_OR_OBSTRUCTION",
          "Obstruction for the naive RG-improved background propagator only: the fluctuation graviton has an "
          "independent eta_h, k = p is an ansatz, and the propagator is gauge dependent.  D = 4 is an input.",
          f"Exact: beta_g == (2 + eta_N) g identically (sympy), W_1[1/x^2] = -1/x^2.  Numerical confirmation: lab fixed "
          f"point reproduced (g* = {_f(th.get('g_star'), 6)}, lam* = {_f(th.get('lam_star'), 6)}, theta = "
          f"{_f(th.get('theta_re'), 6)} +- {_f(th_im, 6)} i), eta_N + 2 = 0 there to 1e-30; replica of the lab beta "
          f"functions agrees with critical_point_audit.frg_eh_betas at "
          f"{(cv.get('T3.replica_of_lab_beta_functions') or {}).get('points_compared', 'n/a')} random points (maximal relative "
          f"deviation {_f((cv.get('T3.replica_of_lab_beta_functions') or {}).get('max_rel_dev'), 2)}).  LITERATURE: the same "
          "conclusion is stated in arXiv:2102.02217 (eta_gbar = -2, vanishing total spectral weight).",
          ["T3.beta_g_equals_(2+eta_N)g", "T3.naive_fixed_point_propagator_violates_positivity",
           "T3.eta_N_at_fixed_point", "T3.lab_fixed_point_reproduced", "T3.replica_of_lab_beta_functions"])
    claim("T4",
          "Structure of the lab's D = 4 Einstein-Hilbert flow (Litim regulator, harmonic gauge), w = 1 - 2 lam: (a) "
          "it is a rational vector field, beta_g = Pg/Q, beta_lam = Pl/Q, eta_N = g Ne/Q with Q = 12 pi w^2 - g(6 - 5w), "
          "Ne = 20w - 36 - 28w^2; the apparent pole at lam = 1/2 cancels, so Q = 0 is the only singular locus.  (b) "
          "Ne < 0 for every real w (discriminant -3632), hence eta_N < 0 wherever g > 0 and Q > 0.  (c) The signs of g "
          "and Q are constant along every real solution, so eta_N < 0 on the whole interval of existence of every "
          "trajectory that starts in {g > 0, Q > 0} (all trajectories emanating from the perturbative infrared).  (d) "
          "In u = 1/g, r = lam/g the flow is regular through a simple pole of g, with g = C/(x_c - x)(1 + o(1)), "
          "C = -(3 pi/7)(1 - 5/(24 pi r_c)).  (Supersedes the builder's claim T3-desing.)",
          "THEOREM",
          "Exact WITHIN this truncation and scheme (single-metric Einstein-Hilbert, Litim, harmonic gauge, D = 4); "
          "says nothing about other truncations.",
          "Proof in the module docstring, T4; identities (a), (b), (d) verified symbolically (sympy), (c) is the "
          "connectedness / uniqueness argument of the docstring.  The hypotheses g > 0, Q > 0 are sampled along every "
          "numerical trajectory (N1.b_*.eta_N_negative_along_whole_trajectory).",
          ["T3.desingularised_flow_identity", "T3.eta_N_negative_exact_within_truncation",
           "T3.ur_system_identity_and_pole_coefficient"])
    claim("N1a",
          "One-loop-type running G_k = G0/(1 + w G0 k^2) with k^2 = p^2 gives exactly G0[1/p^2 - 1/(p^2 + 1/(w G0))]: "
          "a pole at M^2 = 1/(w G0) = g* M_Pl^2 with residue exactly -G0, and d/dp^2[p^2 D] = -w G0^2/(1 + w G0 p^2)^2 < 0.",
          "REFUTED_OR_OBSTRUCTION",
          "Exact for this model running and the ansatz k^2 = p^2; an obstruction for that RG-improved object only.",
          "sympy-exact partial fractions; the running solves k dg/dk = 2g - 2w g^2 with eta_N = -2 w g.",
          ["N1.a_running_solves_one_loop_flow", "N1.a_partial_fractions", "N1.a_ghost_residue_and_W1"])
    claim("N1b-eta",
          "For D(p^2) := G_k|_(k=p)/p^2 built from the lab's Einstein-Hilbert flow, eta_N < 0 at every scale on every "
          "complete trajectory that starts in the perturbative infrared (exact within the truncation, T4), so "
          "d/dp^2[p^2 D] = eta_N G_k/(2 k^2) < 0: the necessary condition T3(b) fails at every Euclidean momentum, with "
          f"no continuation needed.  Minimum of eta_N on the analysed trajectories ({n_traj} in this run): {eta_txt}.",
          "REFUTED_OR_OBSTRUCTION", SCOPE_N1B,
          f"T4 (exact sign).  Numerics of this run: eta_N < 0, g > 0, Q > 0 at all {cfg['n1_eta_points']} sampled scales "
          f"of every trajectory; W_1 < 0 at every point of the high-precision grid; mpmath Taylor integrator "
          f"({cfg['n1_dps']} digits) agrees with scipy DOP853 driven by the lab function to better than 1e-9.  Context: "
          f"{n_Ia} of {len(scan)} phases around the fixed point give Type Ia trajectories, the rest Type IIIa (no "
          "k = p propagator for all p).",
          [f"N1.b_{lab}.eta_N_negative_along_whole_trajectory" for lab in labs]
          + [f"N1.b_{lab}.widder_k1_violated_on_euclidean_axis" for lab in labs]
          + [f"N1.b_{lab}.mp_taylor_vs_dop853_lab_flow" for lab in labs]
          + ["T3.eta_N_negative_exact_within_truncation", "N1.b_trajectory_classification_scan"])
    claim("N1b-branch",
          "The naive RG-improved Einstein-Hilbert background propagator D(p^2) has square-root branch points at complex "
          "p^2 on the principal sheet (the sheet reached from the Euclidean axis along arcs |p^2| = const) on every "
          "analysed trajectory.  A function with a real-axis spectral representation is analytic in the cut plane, so "
          "this object has no Kallen-Lehmann representation, not even with a signed rho.  First branch point (nearest "
          f"in angle to the Euclidean axis; units M_Pl^2 = 1/G0): {bp_first_txt}.  Smallest-modulus principal-sheet "
          f"branch point: {bp_small_txt}.  Number of principal-sheet branch points found: {bp_count_txt}.",
          "REFUTED_OR_OBSTRUCTION", SCOPE_N1B + "  The search is not exhaustive (non-converged searches are discarded "
          "and counted), so the lists are lower bounds on the set of branch points.",
          "Continuation is exact: the same analytic ODE integrated along paths in complex t = ln k.  Branch points "
          "located by a Newton flow onto Q = 0; principal-sheet verdict from eight approach distances along the straight "
          "path from the Euclidean axis (|g - g_b| ratio per factor 4 -> 2, |Q| decreasing).  Separatrix, this run: "
          f"{bpchk.get('newton_flows_started', 'n/a')} Newton flows started, "
          f"{bpchk.get('newton_flows_discarded_(no convergence within step budget)', 'n/a')} discarded, "
          f"{bpchk.get('count_undetermined', 'n/a')} end points undetermined; monodromy: one turn changes g by "
          f"{_f((mono.get('enclosing_loop_|g(2 pi) - g(0)|, |g(4 pi) - g(0)|') or [None, None])[0], 3)}, two turns return to "
          f"{_f((mono.get('enclosing_loop_|g(2 pi) - g(0)|, |g(4 pi) - g(0)|') or [None, None])[1], 2)}, non-enclosing "
          f"control loop {_f((mono.get('control_loop_(centre t_b + 2.5 radii, not enclosing)_|g(2 pi) - g(0)|, |g(4 pi) - g(0)|') or [None])[0], 2)}; "
          f"independent estimate from real Taylor coefficients (Mercer-Roberts, order {mr.get('order', 'n/a')}): relative "
          f"difference {_f(mr.get('relative_difference'), 2)} (estimator self-test {_f(mr.get('estimator_selftest_rel_err_on_exact_sqrt_function'), 2)}).  "
          f"Relative error of the first branch point (integration tolerances / moving the infrared starting scale): {bp_err_txt}.  "
          "The verifier located the same points independently (own flow transcription, Q as independent variable).",
          [f"N1.b_{lab}.complex_branch_points_on_principal_sheet" for lab in labs]
          + [f"N1.b_{lab}.branch_point_classification_complete" for lab in labs]
          + [f"N1.b_{lab}.branch_point_location_stability" for lab in labs]
          + [f"N1.b_{lab}.monodromy_first_branch_point" for lab in labs]
          + [f"N1.b_{lab}.branch_point_from_real_taylor_coefficients" for lab in labs])
    claim("N1b-cm",
          "D(p^2) is not completely monotone on any analysed trajectory: the smallest derivative order n with "
          f"(-1)^n D^(n) < 0 somewhere on the scanned part of the Euclidean axis is {cm_txt}.  These are UPPER BOUNDS on "
          "the first violating order (a finer scan can only lower them); the lower bound is 2, because D > 0 and "
          "D' < 0 everywhere (T4).",
          "NUMERICAL", SCOPE_N1B + "  The orders are properties of the scan, not proved for all x.",
          "How the order was determined: every point of a uniform grid in x = ln k (x in ["
          f"{_f(coarse.get('x_min'), 3)}, {_f(coarse.get('x_max'), 3)}], step {_f(coarse.get('step'), 3)}, "
          f"{coarse.get('points', 'n/a')} points) is tested up to derivative order {cfg['n1_cm_order']}; the neighbourhood "
          f"of the minimum is re-scanned with step {_f(fine.get('step'), 3)}; the value at the minimising point is "
          "recomputed at doubled working precision and with an independent algorithm (Taylor series of the "
          "non-desingularised beta functions + Stirling-number formula).  Signs come from exact series recurrences in "
          f"mpmath ({cfg['n1_dps']} digits), no finite differences.  The builder's values 22, 16, 10, 4, 2 came from 12 "
          "sample points per trajectory and are superseded; the verifier's independent dense scan gave 18, 16, 8, 3, 2 "
          "(compared in N1.b_cm_orders_vs_verifier_dense_scan).",
          [f"N1.b_{lab}.complete_monotonicity_dense_scan" for lab in labs] + ["N1.b_cm_orders_vs_verifier_dense_scan"])
    claim("N1b-spiral",
          "For D = g/p^4 the complex critical exponents generate (a) a log-periodic tower of branch points with spacing "
          f"Delta t = -2 pi i/conj(theta) = {_f(pred.real, 6) if pred else 'n/a'} - {_f(abs(pred.imag), 6) if pred else 'n/a'} i "
          f"in ln k (ratio about {_f(abs(cmath.exp(2 * pred)), 3) if pred else 'n/a'} in |p^2|), winding through the "
          "sheets, and (b) an arc-continued discontinuity Im D(-s - i0) that changes sign every pi/Im(theta) = "
          f"{_f(math.pi / th_im, 5) if th_im else 'n/a'} in ln k, amplified by exp(pi Im(theta)/2) = "
          f"{_f(math.exp(math.pi * th_im / 2), 4) if th_im else 'n/a'} relative to the Euclidean oscillation.  This is "
          "shown for THIS object, whose fixed-point term g*/p^4 has no discontinuity on the negative axis, so that the "
          "oscillating subleading term decides the sign; for an improved quantity whose leading term has a non-integer "
          "power or a logarithm, the leading discontinuity has a definite sign and dominates.  Complex critical "
          "exponents are themselves truncation dependent (four real exponents in the R^2 + C^2 truncation of "
          "arXiv:0901.2984 eq. (13)).",
          "NUMERICAL", SCOPE_N1B + "  Asymptotic statement derived from the linearised flow (not a theorem), verified "
          "on the members found; adds no obstruction beyond N1b-branch for this object.",
          f"Separatrix, this run: {spac.get('members_of_the_sequence_found', 'n/a')} members of the tower found, relative "
          f"errors of the spacings {', '.join(_f(e_, 2) for e_ in (spac.get('rel_err_of_each_spacing') or [])) or 'n/a'}; "
          f"zero crossings of the arc-continued density: gaps {', '.join(_f(g_, 5) for g_ in (spir.get('gaps') or [])) or 'n/a'} "
          f"against {_f(spir.get('predicted_gap_pi/Im(theta)'), 5)}; analytically continued linearised flow within "
          f"{_f(lin.get('rel_err'), 2)} of the numerical continuation at x = {lin.get('x', 'n/a')}; arc density negative on "
          f"{_f(rho_s.get('fraction_of_log_s_grid_with_rho<0_above_that'), 3)} of the log-s grid above s = "
          f"{_f(rho_s.get('rho_arc_is_zero_below_shat'), 4)}.  All trajectories (tower members found by the Newton "
          f"flow; sign changes of the arc density beyond the last principal-sheet branch point and below x = 8.5): "
          f"{spiral_txt}.  The spiral check asks for at least three sign changes inside the scanned window; "
          "trajectories that fail it are listed under checks_in_this_run.  (Builder graded this "
          "REFUTED_OR_OBSTRUCTION and concluded 'for any k = p improved quantity'; narrowed and regraded.)",
          [f"N1.b_{lab}.log_periodic_branch_point_spacing" for lab in labs]
          + [f"N1.b_{lab}.spiral_log_periodic_sign_oscillation_of_rho" for lab in labs]
          + [f"N1.b_{lab}.rho_arc_sign_structure" for lab in labs])
    claim("N1b-pole",
          "On the continuation along the negative real p^2 axis from the infrared, D has a simple pole at timelike p^2 "
          f"with NEGATIVE residue (graviton residue = 1): {pole_txt}.  This sheet is not canonical (where a conjugate "
          "pair of branch points lies next to the negative axis the path passes between them), so the pole is a "
          "numerical fact about one continuation of one scheme-dependent object and is not a second obstruction beyond "
          f"the branch points.  Independent confirmation from Euclidean data alone (Schlessinger point method) exists on "
          f"{len(spm_yes)} of the {len(spm_labs)} trajectories analysed with SPM in this run ({names(spm_yes)}); on the "
          f"others ({names(spm_no)}) SPM has no converged pole there.",
          "NUMERICAL", SCOPE_N1B,
          "Two ODE formulations (blow-up fit g = C/(x_c - x); regular (u, r) system of T4(d) started from three rotation "
          "radii) and the closed formula for C agree within the gates of the check; the function is real on the "
          "negative axis after the rotation (relative imaginary part gated at 1e-8).  The same continuation code "
          "reproduces the exact pole of model N1(a).  SPM comparison with the expectation fixed before the comparison "
          "(a converged SPM pole must coincide with the ODE pole; no converged pole = no independent information).",
          [f"N1.b_{lab}.negative_axis_pole_of_IR_continuation" for lab in labs]
          + [f"N1.b_{lab}.spm_vs_ode_negative_axis_pole" for lab in spm_labs]
          + ["N1.b_method_validation_on_exact_one_loop_flow", "N1.b_negative_axis_pole_independent_confirmation"])
    gate_txt = "; ".join(f"{k_}: {'met' if v_ else 'NOT met'}" for k_, v_ in spm["gates"].items()) or "n/a"
    cwl = spm["cw_by_size"] or []
    cw_mono = ("decreases monotonically with the size" if cwl and all(a_ >= b_ for a_, b_ in zip(cwl[:-1], cwl[1:]))
               else "does not decrease monotonically with the size")
    claim("N1b-spm",
          "Schlessinger point method (multi-point Pade) on Euclidean data of the separatrix: number of converged real "
          f"poles in this run = {sep.get('SPM_converged_real_negative_poles', 'n/a')}; the interpolant lays a string of "
          "complex poles that approaches the first ODE branch point as the number of points grows, and a string of real "
          "negative poles with negative residues, i.e. it models cuts with negative spectral weight.  The agreement "
          "of the cumulative negative-axis weight with the ODE continuation along arcs is qualitative only: its "
          f"relative difference per SPM size is {[_f(q, 2) for q in cwl]} and {cw_mono}.  SPM alone would not have "
          "identified square-root branch points.",
          "NUMERICAL", SCOPE_N1B + "  Qualitative statement about one reconstruction method; the two comparison gates "
          "are loose sanity thresholds fixed after seeing the builder's values, not error estimates.",
          f"Separatrix, this run: sizes {spm['sizes']}, working digits {spm['digits']}; maximal relative pole shift "
          f"between the two working precisions per size {[_f(q, 2) for q in (spm['prec'] or [])]} (gate 1e-10 at every "
          f"size); distance of the nearest complex SPM pole to the first ODE branch point, in units of |z_b|, per size "
          f"{[_f(q, 3) for q in (spm['dist'] or [])]}; calibration on a function with the same known singularities at the "
          f"largest size: {spm['calib']}; cumulative weight on the negative axis up to S = {_f(spm['cw'].get('S'), 4)} at "
          f"the largest size: arc continuation {_f(spm['cw'].get('W_arc_ODE'), 5)} vs SPM real-pole string "
          f"{_f(spm['cw'].get('W_SPM_pole_string'), 5)} (relative difference {_f(spm['cw_rel'], 2)}; including complex "
          f"SPM poles within 5 degrees of the negative axis, diagnostic only: "
          f"{_f(spm['cw'].get('W_SPM_incl_complex_poles_within_5deg_of_negative_axis_(diagnostic)'), 5)}); significant "
          f"poles (total, stable under the second data set) per size {spm['stable']}.  Gates of the check in this run: "
          f"{gate_txt}.",
          [f"N1.b_{lab}.spm_continuation_from_euclidean_data" for lab in spm_labs])
    claim("N2-truncation",
          "A ghost pole of a finite-derivative truncation implies only that the truncated polynomial inverse propagator "
          "is not Stieltjes (T2).  In the model form factors studied here: truncation poles of a zero-free entire form "
          "factor (z exp z) run away with the order; those of finite-radius form factors pile up on the circle of "
          "convergence; genuine poles inside the domain of convergence are reproduced with converging location and "
          "residue.  What can be tested order by order is convergence of the pole LOCATION (Hurwitz, inside the domain "
          "of locally uniform convergence, and only if the truncated functions converge at all); it is not decided by "
          "finitely many orders.",
          "NUMERICAL",
          "Model form factors (exponential, logarithm, Lee-Wick variant, tanh); orders up to those tabulated.  Not a "
          "statement about quadratic gravity, for which the higher orders of the derivative expansion at the fixed "
          "point do not exist.",
          f"(A) p^2 exp(p^2/M^2): min|root|/n = {a_minroot}, tending slowly to W(1/e) = {_f(W1e, 6)}; for odd n one real "
          f"timelike pole with negative residue.  (C) Lee-Wick variant with a genuine pole: {c_txt}.  (D) tanh form "
          f"factor of arXiv:2007.00733: {d_txt}.",
          ["N2.A_exponential_truncation_poles_run_away", "N2.C_true_ghost_is_reproduced_by_truncations",
           "N2.D_DKRS_tanh_form_factor", "N2.A_residue_formula_exact", "N2.A_residue_formula_and_sum_rule"])
    claim("N2-hurwitz",
          "Hurwitz's theorem: if f_n -> f locally uniformly on a domain and f is analytic and not identically zero, "
          "every zero of f of order m attracts exactly m zeros of f_n and compact sets free of zeros of f are free of "
          "zeros of f_n for large n.  Used here only as the reason why pole-location convergence is the right "
          "order-by-order test.",
          "LITERATURE",
          "Classical theorem (A. Hurwitz 1889), cited from memory; neither proved nor verified in this script.  "
          "(Builder had graded it THEOREM.)",
          "Cited; cases A-D of N2 are numerical illustrations.",
          ["N2.hurwitz_theorem_cited"])
    claim("N2-residue-criterion",
          "Residue decay with the truncation order is NOT a universal diagnostic of a fictitious pole (this lab's "
          "formulation of a 'residue criterion'; not a claim of arXiv:2009.06637).  Counterexample: for the entire "
          "form factor z exp(z) the fictitious poles of the order-n truncation run away to infinity while their "
          f"residues GROW, |Res| = n!/|r|^(n+1) (real pole of odd order: |Res| = {a_res}).  In the logarithmic example of "
          f"Platania and Wetterich the real fictitious pole does have a residue decaying like -c/N ({b_rng}); the residues "
          "of all N fictitious poles sum to exactly -1 at every N (T2), so an individual residue falls like 1/N because a "
          "fixed total is shared among N poles.  The diagnostic that can be tested order by order is convergence of the "
          "pole location (N2-truncation).",
          "NUMERICAL",
          "A counterexample on one model form factor, computed at the tabulated orders; the residue formula is exact.  "
          "It does not refute arXiv:2009.06637 (see claim L2-PW): that paper sets entire form factors aside itself.  "
          "(Builder had graded this REFUTED_OR_OBSTRUCTION as a refutation of 'the Platania-Wetterich residue criterion'.)",
          "Exact residue formula -n!/r^(n+1) (polynomial identity s_n' = s_n - z^n/n!, sympy, n <= 30); growth of the "
          "residue of the real odd-order pole over the tabulated orders; log example for a = alpha_QED/(3 pi), 0.05, 0.5 "
          "with |z_fake| - 1 decreasing and residue negative and decreasing in modulus; sum of all N residues = -1 to "
          "1e-20 for N = 5, 11, 33.",
          ["N2.A_residues_do_not_vanish", "N2.A_residue_formula_exact", "N2.B_platania_wetterich_log_example"])
    claim("L2-PW",
          "What Platania and Wetterich (arXiv:2009.06637) state, as read: ghost-like poles of an effective action "
          "truncated at finite order in derivatives can be fictitious; on a QED-like logarithmic toy model the residue "
          "of the truncation pole is negative, decreases in modulus with the truncation order and vanishes once all "
          "operators are included.  In their Conclusions they formulate this as a CONJECTURE (their word): a pole whose "
          "residue is negative and stays negative at every truncation order corresponds to a genuine degree of freedom, "
          "whereas one whose residue decreases with the order and tends to zero is likely a fake ghost.  Their footnote "
          "1 adds that the argument is not restricted to a logarithm and that for an effective action given by an "
          "entire non-local function there is no branch cut and the fake poles slowly move to infinity.  Case N2(A) "
          "reproduces that remark; the literal first clause of the conjecture would misclassify the odd-order real "
          "pole of z exp(z), whose residue is negative at every odd order, and the authors do not present the residue "
          "behaviour as a universal criterion.",
          "LITERATURE",
          "Paraphrase of the ar5iv HTML read through a summarising fetch tool by builder, verifier and repair engineer; "
          "NOT proofread against the PDF or the published version (Phys. Lett. B 811, 135911).",
          "Eqs. (6)-(8) of the paper (logarithm, its truncation, Lee-Wick variant) are the ones used in N2(B), N2(C).",
          ["N2.B_platania_wetterich_log_example", "N2.A_residues_do_not_vanish"])
    claim("N2-DKRS-exact",
          "The propagator 1/(p^2 (1 + w tanh w)), w = c G p^2, of Draper-Knorr-Ripken-Saueressig has poles at w = +- i y_n "
          "(y tan y = 1), each with the real negative residue -1/(2 + y_n^2); the residues sum to minus the graviton "
          "residue.  It falls like p^-4 and is not a Stieltjes function (T3(i)).",
          "NUMERICAL",
          "The form factor is quoted from arXiv:2007.00733 (LITERATURE input); its authors argue consistency at the "
          "level of amplitudes, not of spectral positivity.",
          f"Residue formula derived by hand (derivative w - 2/w at the zero); numerics of this run: lowest y_1 = "
          f"{_f(Dv.get('lowest_pole_w=+-i*y1'), 9)}, sum rule 1 + 2 sum(60 pairs) = {_f(Dv.get('sum_rule_1+2*sum(res)_60_pairs'), 6)} "
          f"against the analytic tail {_f(Dv.get('analytic_tail_estimate'), 6)}, Regge spacing y_59/(59 pi) - 1 = "
          f"{_f(Dv.get('regge_check_y_59/(59 pi)-1'), 3)}.",
          ["N2.D_DKRS_tanh_form_factor"])
    claim("N2-ratio",
          "Would-be spin-2 pole in cutoff units, from published fixed-point values and T1.  Benedetti-Machado-Saueressig "
          f"fixed point: m2^2/k^2 = -g1/(2 g3) = {_f(Ev.get('m2^2/k^2 = -g1/(2 g3)  [theta = 0]'), 4)} (rounding interval "
          f"[{_f((Ev.get('interval_from_rounding_of_g1,g3') or [None, None])[0], 5)}, "
          f"{_f((Ev.get('interval_from_rounding_of_g1,g3') or [None, None])[1], 5)}]) if theta = 0, "
          f"{_f(Ev.get('m2^2/k^2 [theta = one-loop value 56/171]'), 4)} with the one-loop theta = 56/171; m0^2/k^2 = "
          f"{_f(Ev.get('m0^2/k^2 = g1/(6 g2)  [theta = 0]'), 4)}.  So the zero of the spin-2 kinetic function is at EUCLIDEAN "
          "p^2 = |m2^2| of order k^2 (tachyonic-type, not a timelike ghost), at the cutoff scale and outside p^2 << k^2; "
          "the removal criterion c2 < -1 of that paper is undecidable from the printed digits.  Codello-Percacci "
          f"one-loop fixed point: m2^2/k^2 = {E1.get('m2^2/k^2 = lam/(16 pi Gtilde*)', 'n/a')} -> 0+, m0^2/k^2 = "
          f"{E1.get('m0^2/k^2 = lam/(32 pi Gtilde* omega*)', 'n/a')} (scalar tachyonic since omega* < 0).",
          "LITERATURE",
          "Inputs quoted from arXiv:0901.2984 eqs. (4), (6), (12) and hep-th/0607128 eqs. (7), (8), (10), not "
          "recomputed; only the arithmetic with T1 is done here.  The C^2 coefficient is fixed only up to the unknown "
          "theta*; the flat-space reading is inconsistent with Lambda* != 0.",
          "Transcription guards (soft, not evidence for a computed claim): (G Lambda)* recomputed from the printed g0, "
          "g1 brackets the printed 0.427; omega*, q*, Gtilde* of hep-th/0607128 reproduced to the quoted digits.",
          ["N2.E_BMS_fixed_point_spin2_pole_ratio", "N2.E_one_loop_fixed_point_spin2_pole_ratio"])
    claim("N3",
          "Model: one-loop logarithmic running of the Weyl coupling promoted to a form factor.  The spin-2 pole "
          "condition is 1 + x(1 + eps ln x) = 0 (x = p^2/m2^2, eps = (133/(320 pi^2)) lam0), solved exactly by x = "
          "exp(W_k(-e^(1/eps)/eps) - 1/eps).  For asymptotically free running, 0 < eps < 1/W(1/e) = "
          f"{_f(eps_c, 8)}, the ghost becomes a complex-conjugate (Lee-Wick) pair on the PHYSICAL sheet with Re(residue) "
          "< 0 and the cut carries POSITIVE spectral density; for larger eps there are two Euclidean real poles; for "
          "eps < 0 the pole moves to the second sheet and a Landau-type tachyon appears on the physical sheet.  "
          f"Benchmark lam0 = 1 (eps = {_f(n3b.get('eps'), 4)}): x = {_f(n3x.get('re'), 6)} +- {_f(abs(n3x.get('im', float('nan'))), 6)} i, "
          f"residue {_f(n3res.get('re'), 5)} -+ {_f(abs(n3res.get('im', float('nan'))), 3)} i.",
          "NUMERICAL",
          "Model-dependent: G constant, one-loop beta_lam (hep-th/0607128), ln k^2 -> ln p^2 on the principal branch.  "
          "The Kallen-Lehmann representation fails here through complex poles (T3(d)), not through a negative continuum.",
          f"Model reduction sympy-exact; Lambert-W classification over {len(n3rows)} values of eps matches the expected "
          f"pattern, every root residual at working precision ({cfg['n3_dps']} digits); argument-principle zero counts on "
          f"the cut plane agree with the Lambert-W bookkeeping; sum rule 1 + int rho + sum Res = 0 closes to "
          f"{_f(n3max, 2)} or better.",
          ["N3.model_reduction", "N3.pole_structure_vs_eps", "N3.sum_rule_1+int_rho+sum_Res=0",
           "N3.argument_principle_cross_check", "N3.benchmark_lam0=1", "N3.interpretations"])
    claim("L1",
          "Published fluctuation-graviton results, quoted not recomputed: arXiv:1506.07016 (momentum-dependent eta_h, "
          "eta_c; fixed point (g, mu, lam3)* = (0.66, -0.59, 0.11)); arXiv:2102.02217 (spectral functions RECONSTRUCTED "
          "from Euclidean data: fluctuation graviton positive with eta_h about 1.03, background graviton with negative "
          "parts, eta = -2 and zero total weight); arXiv:2111.13232 (direct Lorentzian flow: positive spectral function, "
          "massless delta peak plus continuum, (g, eta_h, mu)* = (1.06, 0.96, -0.34), continuum ~ lambda^(eta_h - 2)).  "
          "The reported eta_h values lie inside the necessary window 0 <= eta < 2 of T3(ii); the background value -2 "
          "lies outside.",
          "LITERATURE",
          "All three are Einstein-Hilbert-based truncations on a flat background, gauge dependent; none includes C^2 / "
          "R^2 form factors.  Being inside the window is necessary, not sufficient, for positivity.",
          "Read by the builder (abstract pages and PDF pages listed in the L1 table) and by the verifier (ar5iv HTML "
          "through a summarising fetch).  Transcription guards: eta_h* = 2g*/(2 c_eta + g*), mu*, A_h reproduce the "
          "printed digits.",
          ["L1.literature_table", "L1.reading_consistency_2111.13232", "L1.eta_h_formula_inside_window_for_all_couplings",
           "L1.T3ii_applied_to_reported_UV_scaling"])
    claim("OPEN", OPEN_STATEMENT, "OPEN",
          "Lemma A(2), ghost-free Lorentzian unitarity at the fixed point.  Nothing in this part decides it.",
          "Nothing in this script proves or disproves it.  T1-T4 fix what any candidate must satisfy; N1-N3 show that "
          "the finite local truncations and the naive k = p improvements examined here fail; L1 shows that the only "
          "positive evidence comes from Einstein-Hilbert-based truncations in the literature.",
          ["SYNTHESIS.open_statement"])
    return C


def registry_check(claims: list, checks: list) -> dict:
    """Hard self-check of the claims registry: every receipt key names a check of this run; every THEOREM claim is
    backed only by hard checks of kind 'exact' that passed."""
    by = {c["name"]: c for c in checks}
    missing, weak = [], []
    for cl in claims:
        for key in cl["receipt_keys"]:
            if key not in by:
                missing.append(f"{cl['id']}: {key}")
            elif cl["grade"] == "THEOREM":
                c = by[key]
                if not (c["hard"] and c["kind"] == "exact" and c["passed"] is True):
                    weak.append(f"{cl['id']}: {key}")
    return make_check("REGISTRY.claims_backed_by_checks",
                      {"claims": len(claims), "missing_receipt_keys": missing,
                       "THEOREM_claims_with_a_key_that_is_not_a_passed_hard_exact_check": weak},
                      "every receipt key of every claim names a check of this run; every receipt key of a THEOREM claim "
                      "is a hard check of kind 'exact' that passed", not missing and not weak, "NUMERICAL", True,
                      "bookkeeping gate of the registry itself (fails if a section crashed, a check was renamed, or an "
                      "exact check behind a theorem failed)", kind="exact")


def build_disputes(cfg: dict, data: dict) -> list:
    trs = data.get("N1", {}).get("trajectories", {})
    rows = []
    for lab in cfg["n1_trajectories"]:
        tr = trs.get(lab) or {}
        spm = tr.get("spm_converged_real_negative_poles")
        if not isinstance(spm, dict):
            continue
        below = tr.get("principal_branch_points_with_modulus_below_shat_c") or []
        rows.append({"trajectory": lab,
                     "principal_branch_points_with_|z_b|<s_c": len(below),
                     "smallest_angle_from_negative_axis_deg": min((b["angle_from_negative_axis_deg"] for b in below), default=None),
                     "SPM_reproduces_the_ODE_pole": spm["ODE_negative_axis_pole_confirmed_by_SPM"]})
    ang_no = [r["smallest_angle_from_negative_axis_deg"] for r in rows
              if not r["SPM_reproduces_the_ODE_pole"] and r["smallest_angle_from_negative_axis_deg"] is not None]
    ang_yes = [r["smallest_angle_from_negative_axis_deg"] for r in rows
               if r["SPM_reproduces_the_ODE_pole"] and r["smallest_angle_from_negative_axis_deg"] is not None]
    ang_txt = (f"In this run: largest such angle on a trajectory where SPM does NOT reproduce the pole = "
               f"{_f(max(ang_no), 4) if ang_no else 'n/a'} deg; smallest such angle on a trajectory where it does = "
               f"{_f(min(ang_yes), 4) if ang_yes else 'n/a'} deg ("
               f"{sum(1 for r in rows if r['SPM_reproduces_the_ODE_pole'])} of {len(rows)} trajectories reproduce it).")
    no_bp_no_match = [r["trajectory"] for r in rows
                      if r["principal_branch_points_with_|z_b|<s_c"] == 0 and not r["SPM_reproduces_the_ODE_pole"]]
    if not (ang_no and ang_yes):
        compat_txt = "This mode has too few trajectories with SPM to test any angle threshold."
    elif max(ang_no) < min(ang_yes) and not no_bp_no_match:
        compat_txt = ("These data are compatible with the verifier's rule for any threshold between the two angles, a "
                      "value this lab did not know in advance.")
    else:
        compat_txt = ("These data are NOT compatible with the verifier's rule for any single angle threshold "
                      f"(trajectories without such a branch point and without a match: {no_bp_no_match}).")
    return [
        {"item": "code defect 'spm_vs_ode_ghost_pole_cross_check' (suggested fix: expect no match if a principal-sheet "
                 "branch point with |z_b| < s_c lies within a stated angle of the negative axis, otherwise require the match)",
         "position": "Defect accepted and repaired (the check can now fail and its grade is fixed), but with a different "
                     "expectation rule.  The suggested rule needs an angle threshold that is not known a priori; it would "
                     "have to be read off the answer.  The table lists, per trajectory, the smallest angle from the negative "
                     "axis of the principal-sheet branch points with |z_b| < s_c and whether SPM reproduces the pole.  "
                     + ang_txt + "  " + compat_txt + "  The implemented rule does not refer to the ODE pole "
                     "at all: an SPM "
                     "pole is 'converged' by a criterion on SPM alone (stable over the three largest sizes and under a "
                     "second data set), and every converged SPM pole must coincide with the ODE pole.",
         "evidence": rows},
        {"item": "grade of N2-residue-criterion (verifier: keep REFUTED_OR_OBSTRUCTION for the universal reading "
                 "attributed to the lab's own formulation)",
         "position": "Regraded NUMERICAL (counterexample at tabulated orders, with the exact residue formula as a "
                     "THEOREM-grade check), and the content of arXiv:2009.06637 moved to a separate LITERATURE claim "
                     "(L2-PW).  Reason: under the audit standard REFUTED_OR_OBSTRUCTION is reserved for a statement of the "
                     "program or of the brief shown false, or a genuine obstruction; DERIVATION.md contains no residue "
                     "criterion, the universal reading is this lab's own formulation, and the orchestrator asked that "
                     "'refuted' no longer be applied to that paper.  The mathematics is undisputed.",
         "evidence": "claims N2-residue-criterion and L2-PW; checks N2.A_residue_formula_exact, N2.A_residues_do_not_vanish"},
        {"item": "exit status (verifier: return a distinct non-zero exit code when a soft check fails, or promote the "
                 "headline reproducibility checks to hard)",
         "position": "The second alternative was taken, because the uniform contract of the nine parts requires a non-zero "
                     "exit status if and only if a hard check fails.  Soft failures are named in the last lines of stdout "
                     "and listed in meta.check_summary.",
         "evidence": "checks with hard = true in section N1 (trajectory, eta_N, Taylor-vs-DOP853, branch points, stability, "
                     "monodromy, negative-axis pole, Widder, dense CM scan; spacing / spiral / arc sign on the separatrix)"},
    ]


def _run_section(args):
    name, mode = args
    t0 = time.time()
    if name.startswith("N1b:"):
        out = sec_N1_traj(mode, name.split(":", 1)[1])
    else:
        out = SECTIONS[name](mode)
    out["seconds"] = time.time() - t0
    return out


def run(mode: str = "standard", workers=None, output=None) -> dict:
    """Run all sections (independent worker processes), write the receipt and print the summary.
    mode: 'quick' | 'standard' | 'full'.  workers: number of worker processes (default 3).  output: receipt path
    (default: the mode's own receipt, see default_receipt_path; another mode's default receipt is never overwritten).
    Returns the receipt dict; receipt['meta']['check_summary']['hard_failed'] lists the failed hard checks."""
    assert mode in MODES, mode
    cfg = MODES[mode]
    workers = DEFAULT_WORKERS if workers is None else max(1, int(workers))
    out_path = Path(output).resolve() if output else default_receipt_path(mode)
    for other in MODES:
        if other != mode and out_path == default_receipt_path(other).resolve():
            raise ReceiptPathError(f"refusing to write the {mode} receipt to the default receipt path of mode "
                                   f"'{other}' ({out_path.name})")
    sha = script_sha256()
    t0 = time.time()
    started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    traj_tasks = [f"N1b:{lab}" for lab in cfg["n1_trajectories"]]
    names = ["T1", "T2", "T3", "N1"] + traj_tasks + ["N2", "N3", "L1"]            # order of the receipt
    big = {lab for _n, labs_ in cfg.get("n1_spm_extra", ()) for lab in labs_}
    submit_order = (sorted(traj_tasks, key=lambda t_: t_.split(":", 1)[1] not in big)     # most expensive tasks first
                    + ["N2", "T2", "N3", "T1", "T3", "N1", "L1"])
    results, errors = {}, {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futs = {name: pool.submit(_run_section, (name, mode)) for name in submit_order}
        for name, fut in futs.items():
            try:
                results[name] = fut.result()
            except Exception as exc:  # recorded as a hard failure below; never silent
                errors[name] = "".join(traceback.format_exception(type(exc), exc, exc.__traceback__))
    checks = []
    for name in names:
        if name in results:
            checks.extend(results[name]["checks"])
        else:
            checks.append(make_check(f"{name}.section_completed", errors[name], None, False, "NUMERICAL", True,
                                     "section raised an exception; traceback in value"))
    data = {n: results[n]["data"] for n in results if not n.startswith("N1b:")}
    data.setdefault("N1", {})["trajectories"] = {n.split(":", 1)[1]: results[n]["data"]["trajectory"]
                                                 for n in names if n.startswith("N1b:") and n in results}
    checks.extend(aggregate_checks(cfg, data))
    checks.append(make_check("SYNTHESIS.open_statement", OPEN_STATEMENT, None, None, "OPEN", False,
                             "nothing in this script proves or disproves this statement"))
    claims = build_claims(mode, cfg, data, checks)
    checks.append(registry_check(claims, checks))
    by = {c["name"]: c for c in checks}
    for cl in claims:      # status of the backing checks IN THIS RUN, so that a failed check is visible in the registry
        ks = [by[k_] for k_ in cl["receipt_keys"] if k_ in by]
        cl["checks_in_this_run"] = {"passed": sum(1 for c in ks if c["passed"] is True),
                                    "failed": [c["name"] for c in ks if c["passed"] is False],
                                    "informational": [c["name"] for c in ks if c["passed"] is None]}
    hard_fail = [c["name"] for c in checks if c["hard"] and c["passed"] is False]
    soft_fail = [c["name"] for c in checks if (not c["hard"]) and c["passed"] is False]
    summary = {
        "n_checks": len(checks),
        "hard_passed": sum(1 for c in checks if c["hard"] and c["passed"] is True),
        "hard_failed": hard_fail,
        "soft_passed": sum(1 for c in checks if (not c["hard"]) and c["passed"] is True),
        "soft_failed": soft_fail,
        "informational": sum(1 for c in checks if c["passed"] is None),
        "soft_passed_of_kind_transcription_(not evidence for computed claims)":
            sum(1 for c in checks if c["kind"] == "transcription" and c["passed"] is True),
        "checks_by_grade": {g: sum(1 for c in checks if c["grade"] == g) for g in GRADES},
        "claims_by_grade": {g: sum(1 for c in claims if c["grade"] == g) for g in GRADES},
    }
    runtime = time.time() - t0
    receipt = {
        "meta": {
            "part": "A3",
            "title": "Lemma A(2): Lorentzian continuation, Kallen-Lehmann positivity, Ostrogradsky / Lee-Wick ghosts",
            "script": Path(__file__).name,
            "script_sha256": sha,
            "mode": mode,
            "workers": workers,
            "seeds": dict(SEEDS, note="deterministic; T1, T2, T3 draw from random.Random / numpy default_rng with these "
                                      "seeds; N1, N2, N3 are deterministic and do not use theirs"),
            "versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
                         "sympy": sp.__version__, "mpmath": mp.__version__, "mpmath_backend": mp.libmp.BACKEND,
                         "platform": platform.platform()},
            "runtime_s": round(runtime, 1),
            "started_utc": started,
            "section_seconds": {n: round(results[n]["seconds"], 1) for n in names if n in results},
            "config": jsonable(dict(cfg)),
            "receipt_path": str(out_path),
            "check_summary": summary,
        },
        "claims": claims,
        "checks": checks,
        "dimension_inputs": DIMENSION_INPUTS,
        "caveats": CAVEATS,
        "not_done": NOT_DONE,
        "open_statements": [OPEN_STATEMENT],
        "disputes": build_disputes(cfg, data),
        "headline_numbers": headline_numbers(data),
        "data": data,
        "sources": SOURCES,
    }
    out_path.write_text(json.dumps(jsonable(receipt), indent=1, ensure_ascii=True), encoding="ascii")

    def log(msg):
        print(msg.encode("ascii", "backslashreplace").decode("ascii"), flush=True)

    log(f"[{STEM}] mode={mode} workers={workers} runtime={runtime:.1f}s checks={len(checks)} claims={len(claims)}")
    for c in checks:
        status = {True: "PASS", False: "FAIL", None: "INFO"}[c["passed"]]
        log(f"  {status:4s} {'H' if c['hard'] else ' '} {c['grade']:22s} {c['name']}")
    log(f"receipt: {out_path}")
    log(f"transcription guards among the passed soft checks (not evidence for computed claims): "
        f"{summary['soft_passed_of_kind_transcription_(not evidence for computed claims)']}")
    log(f"hard checks: {summary['hard_passed']} passed, {len(hard_fail)} failed"
        + ("".join(f"\n  HARD FAILURE: {n}" for n in hard_fail)))
    log(f"soft checks: {summary['soft_passed']} passed, {len(soft_fail)} failed"
        + ("".join(f"\n  soft failure: {n}" for n in soft_fail)))
    log(f"informational entries (not counted as passed): {summary['informational']}")
    return receipt


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Lemma A(2) lab, part A3: Kallen-Lehmann / Stieltjes positivity and ghost "
                                             "audit (see the module docstring).")
    grp = ap.add_mutually_exclusive_group()
    grp.add_argument("--quick", action="store_true", help="smoke test (about a minute)")
    grp.add_argument("--standard", action="store_true", help="default sizes (several minutes with 3 workers)")
    grp.add_argument("--full", action="store_true", help="production tier, canonical receipt (20-25 min, 3 workers)")
    ap.add_argument("--workers", type=int, default=DEFAULT_WORKERS, help="worker processes (default 3)")
    ap.add_argument("--output", default=None, help="receipt path (default: the mode's own receipt)")
    args = ap.parse_args(argv)
    mode = "full" if args.full else "quick" if args.quick else "standard"
    try:
        receipt = run(mode, workers=args.workers, output=args.output)
    except ReceiptPathError as exc:          # invalid invocation: usage error (status 2), nothing was computed
        ap.error(str(exc))
    return 1 if receipt["meta"]["check_summary"]["hard_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
