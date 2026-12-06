#!/usr/bin/env python3
"""
lemma_a_quadratic_matter.py  --  Lemma A(1), part A2 (repaired after independent audit)
========================================================================================
Weyl-squared direction, Standard-Model matter back-reaction, gauge couplings,
and a correction audit of the existing D-scan (critical_point_audit.py).

Modules
  X  Correction audit of the D-scan in critical_point_audit.frg_eh_betas
     (independent heat-kernel re-derivation of Reuter's d-dimensional
     Einstein-Hilbert flow, exact enumeration of ALL fixed points for
     D = 3..11 from an exact rational cubic, comparison with Fischer-Litim
     hep-th/0602203 and Litim hep-th/0312114, sign analysis of the schematic
     gauge formula, source inspection of the audited script, erratum text
     with corrected rows D = 3..11).
  M  Matter back-reaction at the D = 4 fixed point: Einstein-Hilbert Litim flow
     with N_S scalars, N_D Dirac fermions, N_V abelian vectors derived from
     heat-kernel coefficients (type I / type II cutoffs), plus the
     Dona-Eichhorn-Percacci (arXiv:1311.2898) closure with separate anomalous
     dimensions implemented from their printed eqs. (21)-(34), and the
     Eichhorn-Versteegen (arXiv:1709.07252) single-metric flow.  Existence
     regions in the (N_S, N_D) plane, and the SHEET structure along the two
     coordinate axes (pure-gravity sheet versus other sheets).
  G  Gauge sector on top of the matter-dressed fixed points (f_g from eight
     literature formulas, U(1) bound, infrared focusing).
  Q  Quadratic gravity: one-loop higher-derivative system of Codello-Percacci
     (hep-th/0607128) in exact arithmetic, with an exact Ricci-flat count of
     the Riem^2 coefficient; non-perturbative R + R^2 + C^2 flow of
     Benedetti-Machado-Saueressig (arXiv:0902.4630) re-derived from their
     trace formula (26) and heat-kernel coefficients (B14), further zeros and
     their position relative to the propagator poles, continuation in the
     number of scalars; summary table of relevant directions.

Tiers (wall time with --workers 3 on an idle 12-core machine)
  --quick     about 25 s   coarse (N_S, N_D) maps for 3 schemes, 400 multi-starts
  --standard  about 1 min  71 x 81 maps for 10 schemes at N_V = 12, 8000 multi-starts
  --full      about 20-25 min  131 x 121 maps for 10 schemes at 16 values of N_V
              (0, 3, ..., 45), axis profiles at all N_V, D up to 40, 4000 random
              points per D, 1000 one-loop trajectories to T = 1e6, 400000
              multi-starts in two boxes and two formulations, scalar continuation
              to the end of the G > 0 branch

Epistemic grades (exactly one per claim and per check record):
  THEOREM                 proved below and/or verified by a HARD check in exact
                          (rational / symbolic) arithmetic
  NUMERICAL               reproducible numerics inside a stated truncation
  LITERATURE              quoted from a named source that was read, NOT recomputed
  REFUTED_OR_OBSTRUCTION  a statement of the program or of the brief shown false
  OPEN                    exact statement that remains unproven

Receipt contract (shared by all parts of the audit lab)
  run(mode='standard', workers=None, output=None) -> dict ; CLI --quick|--standard|--full,
  --workers N (default 3), --output PATH.  Default receipt: full ->
  lemma_a_quadratic_matter_results.json, standard -> ..._results_standard.json,
  quick -> ..._results_quick.json.  Top-level keys: meta, claims, checks,
  dimension_inputs, caveats, not_done, open_statements, disputes (+ module data).
  Exit status is non-zero iff a HARD check fails.  A check with passed = null is
  informational and is never counted as passed.

Source handling: every formula transcribed from the literature was read from
the arXiv text of the cited paper (builder session, verifier session or repair
session; see meta.sources); each transcription is validated in this script
against benchmark numbers printed in the same paper.  Nothing here is
"truncation free": every NUMERICAL statement holds inside the truncation named
in the record.  D = 4 is an INPUT of modules M, G, Q (see dimension_inputs).

History: built by a builder, audited by an independent verifier, then repaired.
This version implements the audit's corrections: claim X-5 split and reworded
(no gauge fixed point is claimed for any D > 4), M-3 scoped to the
Einstein-Hilbert truncation, M-4 reports the sheet structure, G-2 and Q1-3
regraded, Q1-1 reworded (reduced flow), Q2-3 corrected (count; spurious-root
candidates; 'no selection principle' withdrawn); every THEOREM-graded check is a
hard exact check, no result is typed in, numerical failures are counted, each
mode writes its own receipt.  The one suggestion of the audit that was not
adopted is recorded with evidence under the receipt key "disputes".

-------------------------------------------------------------------------------
PROOFS of the THEOREM-graded statements (each is also a hard exact check)
-------------------------------------------------------------------------------
[P-X1] Fixed-point cubic of the Reuter type-Ia flow (claim X-1).
  With Litim's cutoff every threshold integral is 2/Gamma(n+1) - eta/Gamma(n+2)
  times a power of 1/(1-2 lam) (comment block above eh_coeffs).  Put
  x = 1/(1-2 lam), lam = (x-1)/(2x).  A0 and A1 are then polynomials in x of
  degree 1 and 2 with coefficients linear in eta_N.  beta_g = 0 with g != 0
  forces eta_N = 2 - d; inserting this into beta_lam = 0 and eliminating g via
  eta_N = 4 g (4 pi)^(1-d/2) A1 gives  d (x-1) A1(x) + (d-2) x A0(x) = 0, a
  polynomial of degree <= 3 in x.  1/Gamma(d/2) = (d/2)(d/2+1)/Gamma(d/2+2) and
  1/Gamma(d/2+1) = (d/2+1)/Gamma(d/2+2), so after multiplication by
  Gamma(d/2+2) all coefficients are rational in d: for integer (or rational) d
  the cubic has rational coefficients (no numerical rationalisation is used).
  The number of real roots in (0, oo) is counted exactly by Sturm's theorem;
  g* = (2-d)/(4 (4 pi)^(1-d/2) A1(x*)) and lam* = (x*-1)/(2 x*) < 1/2.  QED

[P-X4] Litim's alpha -> infinity flow (claim X-4): with P1, P2 of
  hep-th/0312114 eq. (4), substitution of his eq. (9),
  lam* = (d^2-d-4 - sqrt(2d(d^2-d-4)))/(2(d-4)(d+1)), g* = 2 lam*^2/(d^2-d-4),
  gives P1 = P2 = 0 identically in d (sympy, symbolic d; hard check X4).  At
  d = 4 the limit is (1/4, 1/64) and the characteristic polynomial of minus the
  stability matrix has the roots (5 +- i sqrt(167))/3.  QED

[P-X5b] Sign analysis of the schematic gauge formula (claim X-5b).  Let
  y = g^2 >= 0 and beta(y) = y (c - b0 y), c := (D-4) - f_g g_N.  Zeros: y = 0
  and y* = c/b0.  beta'(0) = c and beta'(y*) = -c.  A zero is UV-attractive iff
  beta' < 0 there (the flow dy/dt = beta is towards it for t -> +oo).
  b0 > 0:  c > 0 -> y* > 0 is UV-attractive;  c < 0 -> y = 0 is UV-attractive;
           c = 0 -> beta = -b0 y^2 < 0, y = 0 attracts y > 0 logarithmically.
  b0 < 0:  y* >= 0 needs c <= 0 and then beta'(y*) = -c >= 0 (not attractive);
           y = 0 is UV-attractive iff c < 0.  Hence for c > 0 there is NO
           UV-attractive zero with y >= 0.
  This is a statement about a polynomial that appears only in a docstring of the
  audited lab; it is NOT a statement about gauge theories in D > 4.  QED

[P-M1] Matter coefficients (claim M-1): the per-field contributions listed in
  the comment block above eh_coeffs are summed symbolically; the result equals
  Dona-Eichhorn-Percacci eqs. (21),(22) identically in (G, Lambda, N_S, N_D,
  N_V, five anomalous dimensions) for d = 4, 5, 6 (hard check M0a).  Setting
  eta = 0, lam = 0 in d = 4 the R-coefficient is (N_S + 2 N_D - 4 N_V)/6 for a
  type-II cutoff and (N_S - N_D - N_V)/6 for a type-I cutoff with Litim's shape
  function (hard check M0c).  For the four background closures the fixed-point
  condition is the explicit polynomial of hard check M0d, whose constant term
  is proportional to (40 - 2 m1) [type II gravity] or (14 - m1) [type Ia],
  m1 := N_S + 2 N_D - 4 N_V.  QED

[P-G] Gauge fixed-point structure (check G2): for beta = -f g + b g^3/(16 pi^2)
  the zeros are g = 0 and g*^2 = 16 pi^2 f/b; d beta/dg = -f at 0 and +2f at g*.
  Hence for b > 0, f > 0 the free point is UV-attractive and g* is UV-repulsive
  (an upper bound g(k) <= g* on UV-complete trajectories); for b < 0, f >= 0
  beta < 0 for all g > 0.  QED.   FLP integral (check G0): for the optimised
  regulator r = (1/x - 1) theta(1-x) eq. (47) of arXiv:1101.5552 reduces to
  int_0^1 (1-x) x (x - 4 lam) dx / (1-2 lam)^2 = (1 - 8 lam)/(12 (1-2 lam)^2).  QED

[P-Q1] One-loop higher-derivative gravity (claims Q1-1, Q1-3a).
  (a) At lambda = 0 the printed beta functions of omega and theta vanish
  identically (they are proportional to lambda), so the literal zero set is a
  two-parameter family.  In the reduced RG time ds = lambda dt/(4 pi)^2 the flow
  is d omega/ds = -(25 + 1098 omega + 200 omega^2)/60, d theta/ds =
  7(56 - 171 theta)/90, whose zeros are omega* = (-549 +- 7 sqrt(6049))/200 and
  theta* = 56/171; (G, Lambda) then solve 2 = q(omega*) G, Lambda = G/(2 pi).
  The stability matrix at lambda = 0 has characteristic polynomial
  l^3 (l+2)(l+4).  Since d lambda/ds = -(133/10) lambda, i.e. lambda ~ 1/t, a
  perturbation with d(delta)/ds = -a delta decays like t^(-a/(133/10)): this
  gives the exponent sqrt(6049)/57 for omega (root nearest zero) and 1 for
  theta.  All of this is exact GIVEN the printed one-loop coefficients, which
  are LITERATURE (not recomputed).
  (b) Ricci-flat count of the Riem^2 coefficient.  For a Laplace-type operator
  -D^2 - E on a bundle with curvature Omega, on a Ricci-flat background the
  Riem^2 part of the trace of the heat-kernel coefficient b_4 is
  (dim/180) Riem^2 + (1/12) tr Omega^2 + (1/2) tr E^2.  For vectors
  tr Omega^2 = -Riem^2, E = 0: 4/180 - 1/12 = -11/180.  For symmetric tensors
  with the Lichnerowicz operator (E h)_{ab} = 2 R_{acbd} h^{cd}:
  tr Omega^2 = -6 Riem^2, tr E^2 = 3 Riem^2: 10/180 - 1/2 + 3/2 = 190/180.
  [Index proof: tr_V Omega^2 = R_abmn R_bamn = -Riem^2; on symmetric tensors
  (Omega_mn h)_ab = R_acmn h_cb + R_bcmn h_ac gives -(d+2) Riem^2 = -6 Riem^2;
  tr E^2 = 2 (R_acbd R_acbd + R_acbd R_cbda) = 2 (1 + 1/2) Riem^2 by the
  cyclic identity.]  The three traces are also
  evaluated in exact integer arithmetic on three explicit Ricci-flat algebraic
  curvature tensors (self-dual, anti-self-dual, mixed; hard check Q1a').  This
  is a complete verification: each trace is an O(4)-invariant quadratic form on
  Weyl tensors W+ (+) W-, a sum of two inequivalent irreducible SO(4) modules,
  hence of the form a |W+|^2 + b |W-|^2 (Schur), and the self-dual and the
  anti-self-dual tensor fix a and b.  Fourth-order gravity
  on a Ricci-flat background: the graviton operator factorises into two
  second-order tensor operators (2 x 190/180), Faddeev-Popov ghosts count -2 x
  (-11/180) = +22/180, the third ghost -1 x (-11/180) = +11/180: total 413/180
  = 133/20 - 196/45.  The same count with one tensor factor and no third ghost
  gives 212/180 = 53/45, the known Einstein-gravity value.  The factorisation
  and the ghost weights are standard structural inputs (Fradkin-Tseytlin; de
  Berredo-Peixoto-Shapiro hep-th/0412249), not re-derived here.  QED

[P-Q2] R + R^2 + C^2 (claim Q2-1): the eight trace-expansion coefficients are
  obtained by series expansion of the trace formula with the optimised cutoff
  and coincide with the transcription of the printed (C14),(C16) as sympy
  identities in seven variables (hard check Q2a); setting g0 = g1 = 0 and all
  scale derivatives to zero gives d_t g3 (4 pi)^2 = 413/180 (hard check Q2b).

CLI:  python lemma_a_quadratic_matter.py [--quick|--standard|--full] [--workers N] [--output PATH]
"""
from __future__ import annotations

import argparse
import ast
import collections
import hashlib
import json
import math
import os
import platform
import sys
import time
import traceback
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

sys.dont_write_bytecode = True      # importing the audited lab must not create files outside lemmas/
from pathlib import Path

# All linear algebra here is 2x2 .. 5x5: keep BLAS single-threaded so that the
# worker processes do not oversubscribe a shared machine.
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import mpmath as mp
import numpy as np
import scipy
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import root

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
STEM = "lemma_a_quadratic_matter"
SEED = 20261202
GRADES = ("THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN")
PI = math.pi
DEFAULT_WORKERS = 3

SM = (4.0, 22.5, 12.0)
SM_NU = (4.0, 24.0, 12.0)
PURE = (0.0, 0.0, 0.0)

# Counters of numerical events that would otherwise be silent (non-finite values
# masked in vectorised scans, Newton failures, roots outside the search window).
# Worker processes return their own counters; the driver sums them into the receipt.
STATS = collections.Counter()


def default_receipt_path(mode: str) -> Path:
    suffix = {"full": "_results.json", "standard": "_results_standard.json",
              "quick": "_results_quick.json"}[mode]
    return HERE / (STEM + suffix)


# =============================================================================
# Receipt plumbing
# =============================================================================
def jsonable(o):
    if isinstance(o, dict):
        return {str(k): jsonable(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [jsonable(v) for v in o]
    if isinstance(o, (bool, np.bool_)):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, (float, np.floating)):
        f = float(o)
        return f if math.isfinite(f) else str(f)
    if isinstance(o, (complex, np.complexfloating)):
        return {"re": float(o.real), "im": float(o.imag)}
    if isinstance(o, np.ndarray):
        return jsonable(o.tolist())
    if isinstance(o, mp.mpf):
        return float(o)
    if isinstance(o, mp.mpc):
        return {"re": float(o.real), "im": float(o.imag)}
    if isinstance(o, Fraction):
        return str(o)
    if isinstance(o, sp.Basic):
        return str(o)
    return o


class Receipt:
    """Collects check records.  passed is True / False / None (None = informational,
    never counted as passed).  A failed HARD check makes the run exit non-zero."""

    def __init__(self, verbose: bool = True):
        self.checks = []
        self.verbose = verbose

    def add(self, name, grade, value=None, tolerance=None, passed=None, hard=False,
            reference=None, detail=""):
        if grade not in GRADES:
            raise ValueError(f"unknown grade {grade!r}")
        if passed is None and hard:
            raise ValueError(f"informational record {name!r} cannot be a hard check")
        if grade == "THEOREM" and not (hard and passed is not None):
            raise ValueError(f"THEOREM record {name!r} must be a hard check with a computed outcome")
        rec = {
            "name": name,
            "passed": None if passed is None else bool(passed),
            "hard": bool(hard),
            "detail": detail,
            "grade": grade,
            "value": jsonable(value),
            "tolerance": jsonable(tolerance),
            "reference": reference,
        }
        self.checks.append(rec)
        if self.verbose:
            tag = "INFO" if passed is None else ("PASS" if passed else "FAIL")
            kind = "    " if passed is None else ("hard" if hard else "soft")
            vs = json.dumps(rec["value"])
            if len(vs) > 150:
                vs = vs[:147] + "..."
            print(f"  [{tag}] [{kind}] [{grade:<22s}] {name}: {vs}", flush=True)
        return rec

    def passed_of(self, prefix):
        """Outcome (True/False/None) of the unique check whose name starts with `prefix`."""
        hits = [c for c in self.checks if c["name"].startswith(prefix)]
        if len(hits) != 1:
            raise KeyError(f"{len(hits)} checks match prefix {prefix!r}")
        return hits[0]["passed"]

    def tally(self):
        hp = [c["name"] for c in self.checks if c["hard"] and c["passed"] is True]
        hf = [c["name"] for c in self.checks if c["hard"] and c["passed"] is False]
        sp_ = [c["name"] for c in self.checks if (not c["hard"]) and c["passed"] is True]
        sf = [c["name"] for c in self.checks if (not c["hard"]) and c["passed"] is False]
        info = [c["name"] for c in self.checks if c["passed"] is None]
        return {"hard_passed": len(hp), "hard_failed": len(hf), "hard_failed_names": hf,
                "soft_passed": len(sp_), "soft_failed": len(sf), "soft_failed_names": sf,
                "informational": len(info), "n_checks": len(self.checks)}


def rnd(x, n=6):
    """Round reals / complex / containers for compact receipts."""
    if isinstance(x, (list, tuple, np.ndarray)):
        return [rnd(v, n) for v in x]
    if isinstance(x, dict):
        return {k: rnd(v, n) for k, v in x.items()}
    if isinstance(x, (complex, np.complexfloating)):
        return {"re": rnd(float(x.real), n), "im": rnd(float(x.imag), n)}
    if isinstance(x, (float, np.floating)):
        if not math.isfinite(x):
            return str(x)
        if x == 0:
            return 0.0
        return float(f"{x:.{n}g}")
    return x


def pub_match(mine: float, published: float, decimals: int, slack: float = 1.02) -> bool:
    """True iff `mine` rounds to the published number at the printed precision."""
    return abs(mine - published) <= 0.5 * 10.0 ** (-decimals) * slack + 1e-12


def pub_match_trunc(mine: float, published: float, decimals: int) -> bool:
    """True iff `mine` rounds OR truncates to the published number (differs by
    strictly less than one unit of the last printed digit)."""
    return abs(mine - published) < 10.0 ** (-decimals)


def pub_match_kind(mine: float, published: float, decimals: int) -> str:
    """'round' if it matches under rounding, 'trunc' if only under truncation, else 'no'."""
    if pub_match(mine, published, decimals, slack=1.0):
        return "round"
    return "trunc" if pub_match_trunc(mine, published, decimals) else "no"


# =============================================================================
# ENGINE: Einstein-Hilbert + minimally coupled matter, Litim cutoff, d dims,
#         derived from heat-kernel coefficients.
# -----------------------------------------------------------------------------
# Ansatz  Gamma_k = (16 pi G)^-1 int sqrt(g) (2 Lambda - R) + gauge fixing
# (harmonic gauge alpha = 1) + ghosts + free matter.  For a field with Hessian
# Delta = -D^2 + c R acting on n components, statistics factor s (+1/2 real
# boson, -1 complex Grassmann ghost, -1/2 Dirac fermion after squaring),
# "mass" w (= -2 lambda for gravitons) and anomalous dimension eta:
#   type I  cutoff R_k(-D^2):
#       A0 += s n Q_{d/2}[N/(P+w)]
#       A1 += s ( n/6 Q_{d/2-1}[N/(P+w)] - n c Q_{d/2}[N/(P+w)^2] )
#   type II cutoff R_k(-D^2 + c R):
#       A0 += s n Q_{d/2}[N/(P+w)]
#       A1 += s n (1/6 - c) Q_{d/2-1}[N/(P+w)]
# with N = d_t R_k - eta R_k and  d_t Gamma_k = (4 pi)^(-d/2) int sqrt(g) k^d
# (A0 + A1 R/k^2).  Litim cutoff R_k = (k^2 - z) theta(k^2 - z):
#   Q_n[N/(P+w)^p] = k^{2(n-p+1)} (2/Gamma(n+1) - eta/Gamma(n+2)) / (1+w)^p .
# Hessian data (Reuter hep-th/9605030): traceless graviton c_T = (d^2-3d+4)/
# (d(d-1)) on (d-1)(d+2)/2 components, trace c_S = (d-4)/d, ghost c_V = -1/d
# on d components; scalar c = 0; Dirac D-slash^2 = -D^2 + R/4 on 2^[d/2]
# components; Maxwell (Feynman gauge) c = 1/d on d components plus a scalar
# ghost.  Then
#   eta_N = 4 g (4 pi)^(1-d/2) A1 ,   beta_g = (d - 2 + eta_N) g ,
#   beta_lambda = -(2 - eta_N) lambda + 2 g (4 pi)^(1-d/2) A0 .
# =============================================================================
def eh_coeffs(d, lam, etas, NS, ND, NV, grav_cut, mat_cut, gam=math.gamma, one=1.0):
    """(A0, A1) for per-field anomalous dimensions etas = (h, c, S, D, V)."""
    half = one / 2
    n2 = d * half
    w = -2 * lam
    nT = (d - 1) * (d + 2) * half
    cT = (d * d - 3 * d + 4) * one / (d * (d - 1))
    cS = (d - 4) * one / d
    fields = [
        (nT, cT, half, w, etas[0], grav_cut),            # traceless graviton
        (one, cS, half, w, etas[0], grav_cut),           # trace
        (d * one, -one / d, -one, 0, etas[1], grav_cut),  # diffeo ghosts
    ]
    if NS != 0:
        fields.append((NS * one, 0, half, 0, etas[2], mat_cut))
    if ND != 0:
        nspin = 2 ** (int(d) // 2)
        fields.append((ND * nspin * one, one / 4, -half, 0, etas[3], mat_cut))
    if NV != 0:
        fields.append((NV * d * one, one / d, half, 0, etas[4], mat_cut))
        fields.append((NV * one, 0, -one, 0, 0, mat_cut))   # abelian ghosts
    # Litim threshold integrals  Q_n[N/(P+w)^p]/k^(2(n-p+1)) = (2/Gamma(n+1) - eta/Gamma(n+2))/(1+w)^p
    G0, G1, G2 = gam(n2), gam(n2 + 1), gam(n2 + 2)
    A0 = 0
    A1 = 0
    for (n, c, s, ww, eta, cut) in fields:
        prop = one / (1 + ww)
        q_hi = (2 * one / G1 - eta / G2) * prop          # n = d/2,   p = 1
        q_lo = (2 * one / G0 - eta / G1) * prop          # n = d/2-1, p = 1
        A0 = A0 + s * n * q_hi
        if cut == "I":
            A1 = A1 + s * (n * q_lo / 6 - n * c * q_hi * prop)   # q_hi*prop: n = d/2, p = 2
        elif cut == "II":
            A1 = A1 + s * n * (one / 6 - c) * q_lo
        else:
            raise ValueError(cut)
    return A0, A1


# ----- Dona-Eichhorn-Percacci anomalous dimensions, arXiv:1311.2898 (23)-(34) --
def dep_etas(g, lam, d, NS, ND, NV, full):
    """(eta_h, eta_c, eta_S, eta_D, eta_V); `full` solves the linear system,
    otherwise the leading ('1L') terms.  Vectorised over numpy g, lam."""
    P = (4 * PI) ** (d / 2) * math.gamma(d / 2)
    u = 1.0 - 2.0 * lam
    a0 = -4 * PI * (d - 2) * (-896 + 264 * d + 1076 * d**2 - 434 * d**3 + 21 * d**4 + d**5)
    a1 = 16 * PI * (d - 2) * (-2048 + 2552 * d - 318 * d**2 - 125 * d**3 + 2 * d**4 + d**5)
    a2 = -16 * PI * (12544 - 25760 * d + 16968 * d**2 - 4228 * d**3 + 354 * d**4
                     - 17 * d**5 + d**6)
    a3 = 4096 * PI * (d - 2) * (-32 + 50 * d - 19 * d**2 + 2 * d**3)
    a4 = -2048 * PI * (d - 2) * (-32 + 50 * d - 19 * d**2 + 2 * d**3)
    a = (a0 + a1 * lam + a2 * lam**2 + a3 * lam**3 + a4 * lam**4) / (
        P * d**2 * (d**2 - 4) * (3 * d - 2) * u**4)
    c = 8 * PI * (d - 1) * (128 + 720 * d - 350 * d**2 + 29 * d**3
                            + 32 * (d - 2) * (d + 4) * lam) / (
        P * d**2 * (d + 2) * (d + 4) * (3 * d - 2) * u**3)
    e = -128 * PI * (32 - 50 * d + 23 * d**2) / (P * d**2 * (d + 2) * (d + 4) * (3 * d - 2))
    b = 64 * PI * (-8 + 4 * d + 18 * d**2 - 7 * d**3 + 2 * (4 - 9 * d**2 + 3 * d**3) * lam) / (
        P * d**2 * (d**2 - 4) * u**2)
    dd = 64 * PI * (4 - 4 * d - 9 * d**2 + 4 * d**3) / (P * d**2 * (d**2 - 4) * (d + 4) * u**2)
    f = 64 * PI * (4 - 9 * d**2 + 3 * d**3) / (P * d**2 * (d**2 - 4) * (d + 4) * u)
    nsp = 2 ** (int(d) // 2)
    K = 32 * PI * g / P
    hS = -NS * K / (d**2 * (d + 2) * (3 * d - 2))
    hS0 = hS * (d - 2) ** 3
    hSS = hS * 2 * (8 - 10 * d + d**2) / (d + 4)
    hD = ND * nsp * (K / 2) * (d - 1) * (d - 2) / (d**3 * (3 * d - 2))
    hD0 = 2 * hD
    hDD = hD * (d - 2) / (d + 1)
    hV = -NV * K * (d - 1) * (d - 2) / (d**2 * (d + 2) * (3 * d - 2))
    hV0 = hV * (d**2 - 12 * d + 8)
    hVV = -hV * 2 * (16 - d) / (d + 4)
    eS = -K * (2 / ((d + 2) * u**2) + 2 / ((d + 2) * u) + (d + 1) * (d - 4) / (2 * d * u**2))
    MSh = K * (2 / ((d + 2) * (d + 4) * u**2) + (d + 1) * (d - 4) / (2 * d * (d + 2) * u**2))
    MSS = K * 2 / ((d + 2) * (d + 4) * u)
    AD = (d - 1) * (d**2 + 9 * d - 8) / (8 * d * (d - 2) * (d + 1) * u**2)
    BD = (d - 1) ** 2 / (2 * d * (d + 1) * (d - 2) * u)
    CD = (d - 1) * (2 * d**2 - 3 * d - 4) / (4 * d * (d - 2) * u**2)
    eD = K * (AD + BD - CD)
    MDh = K * (-AD / (d + 3) + CD / (d + 2))
    MDD = -K * BD / (d + 2)
    AV = (d - 1) * (16 + 10 * d - 9 * d**2 + d**3) / (2 * d**2 * (d - 2) * u**2)
    BV = 4 * (d - 1) * (2 * d - 5) / (d * (d**2 - 4) * u)
    CV = 4 * (d - 1) * (2 * d - 5) / (d * (d**2 - 4) * u**2)
    eV = -K * (AV + BV + CV)
    MVh = K * (AV / (d + 2) + CV / (d + 4))
    MVV = K * BV / (d + 4)
    if not full:
        return (a * g + hS0 + hD0 + hV0, b * g, eS, eD, eV)
    den_c = 1.0 - f * g
    lhs = (1.0 - c * g - e * g * dd * g / den_c - hSS * MSh / (1.0 - MSS)
           - hDD * MDh / (1.0 - MDD) - hVV * MVh / (1.0 - MVV))
    rhs = (a * g + hS0 + hD0 + hV0 + e * g * b * g / den_c + hSS * eS / (1.0 - MSS)
           + hDD * eD / (1.0 - MDD) + hVV * eV / (1.0 - MVV))
    eh = rhs / lhs
    ec = (b * g + dd * g * eh) / den_c
    return (eh, ec, (eS + MSh * eh) / (1.0 - MSS), (eD + MDh * eh) / (1.0 - MDD),
            (eV + MVh * eh) / (1.0 - MVV))


ZERO5 = (0.0, 0.0, 0.0, 0.0, 0.0)


def eh_flow(g, lam, NS=0.0, ND=0.0, NV=0.0, grav="I", mat="II", closure="bgRG", d=4.0):
    """(beta_g, beta_lambda, eta_N, etas).  Closures:
       bg1L    : all anomalous dimensions dropped on the r.h.s. ("one loop")
       bgRG    : background-field approximation, eta_h := eta_N self-consistently
       dep1L   : DEP leading anomalous dimensions (their '1L')
       depFull : DEP linear system solved ('full', "RG improved")"""
    cd = (4 * PI) ** (1 - d / 2)
    if closure == "bg1L":
        A0, A1 = eh_coeffs(d, lam, ZERO5, NS, ND, NV, grav, mat)
        etaN = 4 * g * cd * A1
        etas = ZERO5
    elif closure == "bgRG":
        A0a, A1a = eh_coeffs(d, lam, ZERO5, NS, ND, NV, grav, mat)
        A0b, A1b = eh_coeffs(d, lam, (1.0, 0.0, 0.0, 0.0, 0.0), NS, ND, NV, grav, mat)
        kap = 4 * g * cd
        etaN = kap * A1a / (1 - kap * (A1b - A1a))
        A0 = A0a + etaN * (A0b - A0a)
        etas = (etaN, 0.0, 0.0, 0.0, 0.0)
    elif closure in ("dep1L", "depFull"):
        if mat != "II":
            raise ValueError("DEP closure is defined with type II matter cutoff")
        etas = dep_etas(g, lam, d, NS, ND, NV, full=(closure == "depFull"))
        A0, A1 = eh_coeffs(d, lam, etas, NS, ND, NV, grav, mat)
        etaN = 4 * g * cd * A1
    else:
        raise ValueError(closure)
    return (d - 2 + etaN) * g, -(2 - etaN) * lam + 2 * g * cd * A0, etaN, etas


def ev_flow(G, L, NS, ND, NV):
    """Eichhorn-Versteegen arXiv:1709.07252 eqs. (4.8)-(4.9): single-metric
    approximation, gauge beta = 1, alpha = 0, eta_h = 0, type II matter."""
    m1 = 2 * ND + NS - 4 * NV
    m0 = NS - 4 * ND + 2 * NV
    u = 1 - 2 * L
    bG = 2 * G + G * G / (6 * PI) * m1 - G * G / (6 * PI) * (14 + 6 / u + 9 / u**2)
    bL = (-2 * L + G / (4 * PI) * m0 + G / (6 * PI) * L * m1 - 3 / (2 * PI) * G
          - 7 / (3 * PI) * G * L - 3 * G / (4 * PI * u**2) + 7 * G / (4 * PI * u))
    return bG, bL


SCHEMES = {
    # name: (gravity cutoff, matter cutoff, closure)
    "II/II/bg1L": ("II", "II", "bg1L"),
    "II/II/bgRG": ("II", "II", "bgRG"),
    "Ia/II/bg1L": ("I", "II", "bg1L"),
    "Ia/II/bgRG": ("I", "II", "bgRG"),
    "Ia/I/bgRG": ("I", "I", "bgRG"),
    "II/I/bgRG": ("II", "I", "bgRG"),
    "II/II/dep1L": ("II", "II", "dep1L"),
    "Ia/II/dep1L": ("I", "II", "dep1L"),
    "II/II/depFull": ("II", "II", "depFull"),
    "Ia/II/depFull": ("I", "II", "depFull"),
    "EV17(beta=1,alpha=0,eta=0)": ("EV", "II", "EV"),
}


def flow2(z, NS, ND, NV, scheme):
    grav, mat, closure = SCHEMES[scheme]
    if closure == "EV":
        return list(ev_flow(z[0], z[1], NS, ND, NV))
    bg, bl, _, _ = eh_flow(z[0], z[1], NS, ND, NV, grav, mat, closure)
    return [bg, bl]


def fp_residual(z, NS, ND, NV, scheme):
    bg, bl = flow2(z, NS, ND, NV, scheme)
    return max(abs(bg) / max(abs(z[0]), 1e-12), abs(bl) / (1.0 + abs(z[1])))


# Search window used consistently by every enumerator and by the continuation:
# fixed points with g* > G_MAX or 1 - 2 lam* > X_INV_MAX are run-away solutions
# next to a divergence of g* (exponents > 1e5) and are treated as non-existent.
G_MAX = 1.0e3
X_INV_MAX = 1.0e3


def polish(z0, NS, ND, NV, scheme, tol=1e-9):
    """Newton polish; returns (g, lam) inside the search window, or None.  Every
    outcome is counted in STATS (keys 'polish:*') so that a numerical failure
    can be told apart from 'no fixed point' in the receipt."""
    try:
        sol = root(flow2, np.asarray(z0, float), args=(NS, ND, NV, scheme), method="hybr",
                   options={"xtol": 1e-14})
    except (FloatingPointError, ZeroDivisionError, OverflowError):
        STATS["polish:solver_exception"] += 1
        return None
    z = sol.x
    if not np.all(np.isfinite(z)):
        STATS["polish:nonfinite_iterate"] += 1
        return None
    if z[1] >= 0.5:
        STATS["polish:rejected_lam>=1/2"] += 1
        return None
    if z[0] <= 1e-7:
        STATS["polish:rejected_g<=1e-7(Gaussian_or_negative)"] += 1
        return None
    if z[0] > G_MAX or (1.0 - 2.0 * z[1]) > X_INV_MAX:
        STATS["polish:rejected_outside_window(g>1e3_or_1-2lam>1e3)"] += 1
        return None
    try:
        res = fp_residual(z, NS, ND, NV, scheme)
    except (ZeroDivisionError, OverflowError):
        STATS["polish:residual_exception"] += 1
        return None
    if not (res < tol):
        STATS["polish:not_converged(residual>=1e-9)"] += 1
        return None
    STATS["polish:ok"] += 1
    return float(z[0]), float(z[1])


def stability(z, NS, ND, NV, scheme):
    """theta = -eig(d beta / d(g, lam)), central differences at two step sizes;
    returns (thetas sorted by Re desc, estimated abs error)."""
    def jac(h):
        J = np.zeros((2, 2))
        for j in range(2):
            dz = h * max(1.0, abs(z[j]))
            zp = list(z)
            zm = list(z)
            zp[j] += dz
            zm[j] -= dz
            fp = flow2(zp, NS, ND, NV, scheme)
            fm = flow2(zm, NS, ND, NV, scheme)
            J[0, j] = (fp[0] - fm[0]) / (2 * dz)
            J[1, j] = (fp[1] - fm[1]) / (2 * dz)
        return J
    t1 = -np.linalg.eigvals(jac(1e-6))
    t2 = -np.linalg.eigvals(jac(4e-6))
    t1 = np.array(sorted(t1, key=lambda t: (-t.real, -t.imag)))
    t2 = np.array(sorted(t2, key=lambda t: (-t.real, -t.imag)))
    return t1, float(np.max(np.abs(t1 - t2)))


def describe_fp(z, NS, ND, NV, scheme):
    th, err = stability(z, NS, ND, NV, scheme)
    grav, mat, closure = SCHEMES[scheme]
    rec = {
        "g": z[0], "lam": z[1],
        "theta": [complex(t) for t in th],
        "theta_fd_err": err,
        "n_relevant": int(sum(1 for t in th if t.real > 0)),
        "theta_abs_max": float(max(abs(t) for t in th)),
        "pole_distance_1_minus_2lam": 1.0 - 2.0 * z[1],
        "g_times_lam": z[0] * z[1],
    }
    if closure != "EV":
        _, _, etaN, etas = eh_flow(z[0], z[1], NS, ND, NV, grav, mat, closure)
        rec["eta_N"] = float(etaN)
        if closure.startswith("dep"):
            rec["eta_h_c_S_D_V"] = [float(e) for e in etas]
    return rec


_XS_FIT = np.array([0.2, 0.5, 0.8, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0])


def bg_cubic(NS, ND, NV, grav, mat, closure, d=4.0):
    """Background-field closures: with x = 1/(1-2 lam) the fixed-point condition
    is EXACTLY a polynomial of degree <= 3,
        P(x) = d (x-1) alpha_eff(x) + (d-2) x A0_eff(x) ,
    where eta_N = 2-d is inserted (bgRG) or dropped (bg1L) on the r.h.s. and
    g = (2-d) / (4 (4 pi)^(1-d/2) alpha_eff).  Returns the numerically fitted
    coefficients and the max relative misfit (polynomial-ness check)."""
    def parts(x):
        lam = (x - 1) / (2 * x)
        A0a, A1a = eh_coeffs(d, lam, ZERO5, NS, ND, NV, grav, mat)
        if closure == "bg1L":
            return A1a, A0a
        A0b, A1b = eh_coeffs(d, lam, (1.0, 0.0, 0.0, 0.0, 0.0), NS, ND, NV, grav, mat)
        e = 2 - d
        return A1a + e * (A1b - A1a), A0a + e * (A0b - A0a)

    def P(x):
        al, a0 = parts(x)
        return d * (x - 1) * al + (d - 2) * x * a0

    ys = P(_XS_FIT)
    co = np.polyfit(_XS_FIT, ys, 3)
    misfit = float(np.max(np.abs(np.polyval(co, _XS_FIT) - ys)) / (np.max(np.abs(ys)) + 1e-300))
    return co, misfit, parts


def enumerate_bg(NS, ND, NV, scheme, d=4.0):
    """ALL fixed points with lam < 1/2 and g > 0 of a background-field closure."""
    grav, mat, closure = SCHEMES[scheme]
    co, misfit, parts = bg_cubic(NS, ND, NV, grav, mat, closure, d)
    if misfit > 1e-9:
        raise AssertionError(f"fixed-point condition is not a cubic (misfit {misfit:.2e})")
    # strip numerically vanishing leading coefficients (type II is quadratic)
    scale = np.max(np.abs(co))
    while len(co) > 1 and abs(co[0]) < 1e-12 * scale:
        co = co[1:]
    out = []
    cd = (4 * PI) ** (1 - d / 2)
    for r in np.roots(co):
        # near-real roots are kept (a double root at a fold comes out as a complex pair with
        # tiny imaginary parts); the Newton polish below is the arbiter
        if abs(r.imag) > 1e-5 * max(1.0, abs(r.real)) or r.real <= 0:
            continue
        x = float(r.real)
        al, _ = parts(x)
        if al == 0:
            continue
        g = (2 - d) / (4 * cd * al)
        lam = (x - 1) / (2 * x)
        if g <= 0:
            continue
        z = polish((g, lam), NS, ND, NV, scheme)
        if z is not None:
            out.append(z)
    return _dedupe(out)


def _dedupe(zs, rtol=1e-6):
    out = []
    for z in zs:
        if not any(abs(z[0] - w[0]) <= rtol * max(1, abs(w[0]))
                   and abs(z[1] - w[1]) <= rtol * max(1, abs(w[1])) for w in out):
            out.append(z)
    return sorted(out, key=lambda z: z[0])


_XGRID = np.logspace(-3.0, 3.0, 6001)


def _dep1L_resultant(xs, NS, ND, NV, grav, mat, d, want_quadratics=False):
    """DEP '1L' closure at fixed x = 1/(1-2 lam).  All anomalous dimensions are
    g times a rational function of lam, so BOTH fixed-point conditions are
    quadratics in g:
        beta_g/g = 0 :  a1 g^2 + b1 g + c1 = 0
        beta_lam = 0 :  a2 g^2 + b2 g + c2 = 0      (with eta_N = 2 - d inserted)
    They have a common root iff the resultant
        R(x) = (a1 c2 - a2 c1)^2 - (a1 b2 - a2 b1)(b1 c2 - b2 c1)
    vanishes, and then g = -(a1 c2 - a2 c1)/(a1 b2 - a2 b1).  R is a single-valued
    rational function of x (no branches, no folds).  Returns (R, g_common, lam)
    [and the two coefficient triples if want_quadratics].  NOTE: the formula for the
    common root is ill-conditioned where the two quadratics nearly share both roots;
    enumerate_dep1L therefore seeds Newton with the roots of the quadratics as well."""
    lam = (xs - 1) / (2 * xs)
    cd = (4 * PI) ** (1 - d / 2)
    kap = 4 * cd
    ehat = dep_etas(1.0, lam, d, NS, ND, NV, full=False)
    A0_0, A1_0 = eh_coeffs(d, lam, ZERO5, NS, ND, NV, grav, mat)
    al1 = 0.0
    a01 = 0.0
    for i in range(5):
        unit = [0.0] * 5
        unit[i] = 1.0
        A0_i, A1_i = eh_coeffs(d, lam, tuple(unit), NS, ND, NV, grav, mat)
        al1 = al1 + (A1_i - A1_0) * ehat[i]
        a01 = a01 + (A0_i - A0_0) * ehat[i]
    a1, b1, c1 = kap * al1, kap * A1_0, (d - 2) + 0.0 * lam
    a2, b2, c2 = 2 * cd * a01, 2 * cd * A0_0, -d * lam
    with np.errstate(all="ignore"):
        p_ = a1 * c2 - a2 * c1
        q_ = a1 * b2 - a2 * b1
        R = p_ * p_ - q_ * (b1 * c2 - b2 * c1)
        gc = -p_ / q_
    if want_quadratics:
        return R, gc, lam, (a1, b1, c1), (a2, b2, c2)
    return R, gc, lam


def _positive_quadratic_roots(a, b, c):
    """real roots > 0 of a g^2 + b g + c = 0 (scalars; a may vanish)."""
    if not (math.isfinite(a) and math.isfinite(b) and math.isfinite(c)):
        return []
    if abs(a) < 1e-300:
        return [-c / b] if (b != 0 and -c / b > 0) else []
    disc = b * b - 4 * a * c
    if disc < 0:
        if disc > -1e-10 * (b * b + abs(4 * a * c)):       # numerically a double root
            disc = 0.0
        else:
            return []
    s_ = math.sqrt(disc)
    # numerically stable pair
    qq = -0.5 * (b + (s_ if b >= 0 else -s_))
    roots = []
    if qq != 0:
        roots.append(c / qq)
    roots.append(qq / a)
    return [r for r in roots if math.isfinite(r) and r > 0]


def enumerate_dep1L(NS, ND, NV, scheme, d=4.0):
    """Fixed points (lam < 1/2, g > 0) of the DEP '1L' closure from the zeros of
    the resultant R(x) on a 6001-point log grid in x = 1/(1 - 2 lam) in
    [1e-3, 1e3]; cells with a sign change are refined on a 65-point sub-grid, and
    cells where |R| has a same-sign local minimum (a nearly double root, i.e. a
    nearby saddle-node) are re-scanned on 129 points.  Every candidate is
    Newton-polished on the full 2D system.  Complete up to pairs of roots closer
    than the refined spacing (relative 2e-5 in x)."""
    grav, mat, closure = SCHEMES[scheme]
    assert closure == "dep1L"
    cands = []

    def brackets(xs, refine):
        R, gc, lam = _dep1L_resultant(xs, NS, ND, NV, grav, mat, d)
        fin = np.isfinite(R)
        nbad = int(fin.size - np.count_nonzero(fin))
        if nbad:
            STATS["resultant:nonfinite_grid_points_masked"] += nbad
        sgn = np.sign(R)
        idx = np.where(fin[:-1] & fin[1:] & (sgn[:-1] * sgn[1:] < 0))[0]
        for i in idx:
            if refine:
                brackets(np.linspace(xs[i], xs[i + 1], 65), False)
            else:
                t = R[i] / (R[i] - R[i + 1])
                xr = xs[i] + t * (xs[i + 1] - xs[i])
                Rr, gr, lr, q1, q2 = _dep1L_resultant(np.array([xr]), NS, ND, NV, grav, mat, d,
                                                      want_quadratics=True)
                seeds_g = []
                if np.isfinite(gr[0]) and gr[0] > 0:
                    seeds_g.append(float(gr[0]))
                # roots of the two quadratics themselves: a common root is a root of both; keep the
                # positive roots of the first that are matched (5%) by a root of the second
                r1 = _positive_quadratic_roots(float(q1[0][0]), float(q1[1][0]), float(q1[2][0]))
                r2 = _positive_quadratic_roots(float(q2[0][0]), float(q2[1][0]), float(q2[2][0]))
                for ga in r1:
                    if any(abs(ga - gb) <= 0.05 * max(ga, gb) for gb in r2) and \
                            not any(abs(ga - gs_) <= 1e-6 * max(ga, gs_) for gs_ in seeds_g):
                        seeds_g.append(ga)
                if seeds_g:
                    for gs_ in seeds_g:
                        cands.append((gs_, float(lr[0])))
                    if not (np.isfinite(gr[0]) and gr[0] > 0):
                        STATS["resultant:common-root_formula_gave_no_positive_g_but_a_quadratic_root_was_used"] += 1
                else:
                    STATS["resultant:bracket_without_positive_common_root"] += 1
        if refine:
            aR = np.abs(R)
            mid = np.where(fin[:-2] & fin[1:-1] & fin[2:] & (aR[1:-1] < aR[:-2]) & (aR[1:-1] < aR[2:])
                           & (sgn[:-2] == sgn[2:]) & (sgn[1:-1] == sgn[2:]))[0] + 1
            if len(mid) > 64:
                STATS["resultant:near_double_root_cells_beyond_cap_of_64_not_rescanned"] += len(mid) - 64
            for i in mid[:64]:
                brackets(np.linspace(xs[i - 1], xs[i + 1], 129), False)

    brackets(_XGRID, True)
    out = []
    for c in cands:
        z = polish(c, NS, ND, NV, scheme)
        if z is not None:
            out.append(z)
    return _dedupe(out)


def scan2d(NS, ND, NV, scheme, nx=260, ng=260, extra_seeds=()):
    """Generic 2D enumeration: cells of a (log x, log g) grid on which BOTH beta
    functions change sign are Newton-polished.  Used for the depFull / EV
    closures and as an independent cross-check of the 1D enumerations."""
    grav, mat, closure = SCHEMES[scheme]
    xs = np.logspace(-2.5, 2.5, nx)
    gs = np.logspace(-2.5, 3.5, ng)
    X, Gm = np.meshgrid(xs, gs, indexing="ij")
    L = (X - 1) / (2 * X)
    with np.errstate(all="ignore"):
        if closure == "EV":
            bg, bl = ev_flow(Gm, L, NS, ND, NV)
        else:
            bg, bl, _, _ = eh_flow(Gm, L, NS, ND, NV, grav, mat, closure)
    fin = np.isfinite(bg) & np.isfinite(bl)
    nbad = int(fin.size - np.count_nonzero(fin))
    if nbad:
        STATS["scan2d:nonfinite_grid_points_masked"] += nbad
    sg = np.sign(np.where(fin, bg, 0.0))
    sl = np.sign(np.where(fin, bl, 0.0))

    def mixed(s):
        c = np.stack([s[:-1, :-1], s[1:, :-1], s[:-1, 1:], s[1:, 1:]])
        return (c.min(axis=0) < 0) & (c.max(axis=0) > 0)

    okc = fin[:-1, :-1] & fin[1:, :-1] & fin[:-1, 1:] & fin[1:, 1:]
    # a sign change through a POLE has huge |beta| at the cell corners; a zero does not
    with np.errstate(all="ignore"):
        mag = np.maximum(np.abs(np.where(fin, bg / Gm, np.inf)), np.abs(np.where(fin, bl, np.inf)) / (1 + np.abs(L)))
    small = (np.maximum.reduce([mag[:-1, :-1], mag[1:, :-1], mag[:-1, 1:], mag[1:, 1:]]) < 1e3)
    ii, jj = np.where(mixed(sg) & mixed(sl) & okc & small)
    seeds = [(math.sqrt(gs[j] * gs[j + 1]),
              (math.sqrt(xs[i] * xs[i + 1]) - 1) / (2 * math.sqrt(xs[i] * xs[i + 1])))
             for i, j in zip(ii, jj)]
    if len(seeds) > 4000:
        STATS["scan2d:seed_cells_beyond_cap_of_4000_dropped"] += len(seeds) - 4000
    seeds = seeds[:4000] + list(extra_seeds)
    out = []
    for s in seeds:
        z = polish(s, NS, ND, NV, scheme)
        if z is not None:
            out.append(z)
    return _dedupe(out)


def fps_beyond_pole(NS, ND, NV, scheme, n=500):
    """Fixed points with lam > 1/2 (beyond the propagator pole), 2D sign scan on
    lam - 1/2 in [1e-3, 200], g in [1e-2, 1e4] (log grids) + Newton.
    Returns [(g, lam, thetas)]."""
    grav, mat, closure = SCHEMES[scheme]
    lams = 0.5 + np.logspace(-3, math.log10(200.0), n)
    gs = np.logspace(-2, 4, n)
    L, Gm = np.meshgrid(lams, gs, indexing="ij")
    with np.errstate(all="ignore"):
        bg, bl, _, _ = eh_flow(Gm, L, NS, ND, NV, grav, mat, closure)
    fin = np.isfinite(bg) & np.isfinite(bl)
    sg = np.sign(np.where(fin, bg, 0.0))
    sl = np.sign(np.where(fin, bl, 0.0))

    def mixed(s_):
        c = np.stack([s_[:-1, :-1], s_[1:, :-1], s_[:-1, 1:], s_[1:, 1:]])
        return (c.min(axis=0) < 0) & (c.max(axis=0) > 0)

    ii, jj = np.where(mixed(sg) & mixed(sl))
    if len(ii) > 2000:
        STATS["beyond_pole:seed_cells_beyond_cap_of_2000_dropped"] += len(ii) - 2000
    out = []
    for i, j in zip(ii[:2000], jj[:2000]):
        z0 = [math.sqrt(gs[j] * gs[j + 1]), 0.5 * (lams[i] + lams[i + 1])]
        sol = root(flow2, z0, args=(NS, ND, NV, scheme), method="hybr", options={"xtol": 1e-14})
        z = sol.x
        if not (np.all(np.isfinite(z)) and z[0] > 1e-6 and z[1] > 0.5):
            STATS["beyond_pole:seed_left_region_or_nonfinite"] += 1
            continue
        if not (fp_residual(z, NS, ND, NV, scheme) <= 1e-9):
            STATS["beyond_pole:not_converged"] += 1
            continue
        if any(abs(z[0] - w[0]) < 1e-6 * max(1, w[0]) and abs(z[1] - w[1]) < 1e-6 for w in out):
            continue
        out.append((float(z[0]), float(z[1])))
    return [(g_, l_, stability((g_, l_), NS, ND, NV, scheme)[0]) for g_, l_ in sorted(out)]


def enumerate_fps(NS, ND, NV, scheme):
    closure = SCHEMES[scheme][2]
    if closure in ("bg1L", "bgRG"):
        return enumerate_bg(NS, ND, NV, scheme)
    if closure == "dep1L":
        return enumerate_dep1L(NS, ND, NV, scheme)
    if closure == "depFull":
        seeds = enumerate_dep1L(NS, ND, NV, scheme.replace("depFull", "dep1L"))
        return scan2d(NS, ND, NV, scheme, extra_seeds=seeds)
    return scan2d(NS, ND, NV, scheme)


def continue_fp(z_start, n_from, n_to, scheme, max_field_step=0.25, min_step=1e-4):
    """Continuation of a fixed point along the straight segment n_from -> n_to in
    (N_S, N_D, N_V).  A step is accepted only if Newton converges AND the jump in
    (log g, log x) is small; otherwise the step is halved.  Returns (z, ok)."""
    n_from = np.asarray(n_from, float)
    n_to = np.asarray(n_to, float)
    span = float(np.max(np.abs(n_to - n_from)))
    if span == 0:
        return z_start, True
    z = tuple(z_start)
    s = 0.0
    ds = min(1.0, max_field_step / span)
    ds_min = min_step / span
    while s < 1.0 - 1e-12:
        step = min(ds, 1.0 - s)
        n = n_from + (s + step) * (n_to - n_from)
        zn = polish(z, n[0], n[1], n[2], scheme)
        ok = False
        if zn is not None:
            jump = max(abs(math.log(zn[0] / z[0])),
                       abs(math.log((1 - 2 * z[1]) / (1 - 2 * zn[1]))))
            ok = jump < 0.35
        if ok:
            z = zn
            s += step
            ds = min(ds * 1.5, max_field_step / span)
        else:
            ds = step / 2
            if ds < ds_min:
                STATS["continuation:segment_stopped(step<1e-4_field_units)"] += 1
                return z, False
    return z, True


def connected_fp(NS, ND, NV, scheme):
    """Continuation of the pure-gravity fixed point of the scheme, adding (as in
    DEP Sec. IV.C.5) first the vectors, then the scalars, then the fermions."""
    start = _pure_fp(scheme)
    if start is None:
        return None, False
    z, ok = continue_fp(start, (0, 0, 0), (0, 0, NV), scheme)
    if ok:
        z, ok = continue_fp(z, (0, 0, NV), (NS, 0, NV), scheme)
    if ok:
        z, ok = continue_fp(z, (NS, 0, NV), (NS, ND, NV), scheme)
    return z, ok


_PURE_CACHE = {}


def _pure_fp(scheme):
    """The pure-gravity fixed point of a scheme: the unique one with 2 relevant
    directions closest to the Reuter values (hard-asserted where used)."""
    if scheme not in _PURE_CACHE:
        fps = enumerate_fps(0.0, 0.0, 0.0, scheme)
        good = []
        for z in fps:
            th, _ = stability(z, 0.0, 0.0, 0.0, scheme)
            if all(t.real > 0 for t in th):
                good.append(z)
        _PURE_CACHE[scheme] = min(good, key=lambda z: z[0]) if good else None
    return _PURE_CACHE[scheme]


# =============================================================================
# MODULE X : correction audit of the D-scan
# =============================================================================
FL_TABLES = {  # Fischer-Litim hep-th/0602203, Tables 1-4, row r_opt, D = 4..11: (values, printed decimals)
    "tau": ([0.137, 0.478, 0.963, 1.544, 2.192, 2.888, 3.623, 4.389], [3, 3, 3, 3, 3, 3, 3, 3]),
    "theta_re": ([1.48, 2.69, 4.33, 6.27, 8.46, 10.9, 13.5, 16.4], [2, 2, 2, 2, 2, 1, 1, 1]),
    "theta_im": ([3.04, 5.15, 7.14, 9.05, 10.9, 12.7, 14.5, 16.2], [2, 2, 2, 2, 1, 1, 1, 1]),
    "theta_abs": ([3.38, 5.81, 8.35, 11.0, 13.8, 16.8, 19.8, 23.1], [2, 2, 2, 1, 1, 1, 1, 1]),
}


def exact_reuter_cubic(D):
    """Exact fixed-point cubic of the Reuter type-Ia / harmonic-gauge / Litim-cutoff
    Einstein-Hilbert flow for integer or rational D (proof [P-X1] in the module
    docstring).  The three Gamma functions are replaced by their exact rational
    ratios to S = Gamma(D/2+2), so every coefficient is a sympy Rational by
    construction; no numerical rationalisation (nsimplify) is involved.
    Returns (x, integer-coefficient Poly, A1_eff(x) in units of 1/S)."""
    x = sp.Symbol("x", positive=True)
    one = sp.Integer(1)
    d = sp.Rational(D)
    n2 = d / 2
    ratios = {n2 + 2: one, n2 + 1: one / (n2 + 1), n2: one / ((n2 + 1) * n2)}   # Gamma(.)/S

    def gam(a):
        return ratios[sp.Rational(a)]

    lam = (x - 1) / (2 * x)
    z5 = (0, 0, 0, 0, 0)
    u5 = (1, 0, 0, 0, 0)
    A0a, A1a = eh_coeffs(d, lam, z5, 0, 0, 0, "I", "II", gam=gam, one=one)
    A0b, A1b = eh_coeffs(d, lam, u5, 0, 0, 0, "I", "II", gam=gam, one=one)
    e = 2 - d
    al = sp.together(A1a + e * (A1b - A1a))
    a0 = sp.together(A0a + e * (A0b - A0a))
    Pexpr = sp.expand(sp.cancel(d * (x - 1) * al + (d - 2) * x * a0))
    poly = sp.Poly(Pexpr, x)
    coeffs = poly.all_coeffs()
    if not all(isinstance(c, sp.Rational) for c in coeffs):
        raise AssertionError(f"non-rational cubic coefficients in D={D}: {coeffs}")
    den = sp.ilcm(*[c.q for c in coeffs])
    icoeffs = [int(c * den) for c in coeffs]
    gg = 0
    for c in icoeffs:
        gg = math.gcd(gg, abs(c))
    icoeffs = [c // gg for c in icoeffs]
    if icoeffs[0] < 0:
        icoeffs = [-c for c in icoeffs]
    return x, sp.Poly(icoeffs, x), sp.cancel(al)


def reuter_fps_exact(D, digits=30):
    """All real roots of the exact cubic with the associated (g*, lam*) to `digits` digits.
    Returns (poly, n_pos_Sturm, n_real_Sturm, [dict(x, g, lam)])."""
    x, poly, al = exact_reuter_cubic(D)
    d = sp.Rational(D)
    n_pos = int(poly.count_roots(0, sp.oo))
    if poly.eval(0) == 0:
        n_pos -= 1                                   # count_roots includes the endpoint 0
    n_real = int(poly.count_roots(-sp.oo, sp.oo))
    S = sp.gamma(d / 2 + 2)
    cd = (4 * sp.pi) ** (1 - d / 2)
    out = []
    for r in poly.nroots(n=digits + 6, maxsteps=400):
        if abs(sp.im(r)) > sp.Float(10) ** (-(digits - 4)):
            continue
        xr = sp.re(r)
        alv = al.subs(x, xr)
        gstar = sp.N((2 - d) * S / (4 * cd * alv), digits)
        lstar = sp.N((xr - 1) / (2 * xr), digits)
        out.append({"x": float(xr), "g": float(gstar), "lam": float(lstar),
                    "g_digits": str(gstar), "lam_digits": str(lstar)})
    return poly, n_pos, n_real, out


def litim_flow_exprs(d):
    """Litim hep-th/0312114 eq. (4)-(5) (harmonic background gauge, alpha->inf,
    optimised cutoff); g is rescaled by c_d = Gamma(d/2+2) (4 pi)^(d/2-1)."""
    lam, g = sp.symbols("lam g", real=True)
    P1 = (-16 * lam**3 + 4 * lam**2 * (4 - 10 * d * g - 3 * d**2 * g + d**3 * g)
          + 4 * lam * (10 * d * g + d**2 * g - d**3 * g - 1)
          + d * (2 + d) * (d - 16 * g + 8 * d * g - 3) * g)
    P2 = 8 * (lam**2 - lam - d * g) + 2
    den = P2 + 4 * (d + 2) * g
    return lam, g, P1, P2, P1 / den, (d - 2) * g * P2 / den


def _fd_thetas(fun, z, h=1e-6):
    """theta = -eig(Jacobian) of a 2-component flow by central differences at two step
    sizes; returns (thetas sorted by Im desc, abs difference between the two estimates)."""
    def jac(hh):
        J = np.zeros((2, 2))
        for j in range(2):
            dz = hh * max(1.0, abs(z[j]))
            zp = list(z)
            zm = list(z)
            zp[j] += dz
            zm[j] -= dz
            fp_ = fun(zp[0], zp[1])
            fm_ = fun(zm[0], zm[1])
            J[0, j] = (fp_[0] - fm_[0]) / (2 * dz)
            J[1, j] = (fp_[1] - fm_[1]) / (2 * dz)
        return J
    key = lambda t: (-t.imag, -t.real)
    t1 = sorted(-np.linalg.eigvals(jac(h)), key=key)
    t2 = sorted(-np.linalg.eigvals(jac(4 * h)), key=key)
    return t1, float(max(abs(a - b) for a, b in zip(t1, t2)))


def module_X(rc: Receipt, mode: str) -> dict:
    print("\n=== MODULE X : correction audit of the existing D-scan ===", flush=True)
    if str(PARENT) not in sys.path:
        sys.path.insert(0, str(PARENT))
    from critical_point_audit import frg_eh_betas  # read-only import of the audited lab
    out = {}
    rng = np.random.default_rng(SEED)

    # X0. universal 2 + epsilon coefficient: B1(lam=0; d=2) = -38/3  (Reuter (5.6))
    _, A1a = eh_coeffs(sp.Integer(2), sp.Integer(0), (0, 0, 0, 0, 0), 0, 0, 0, "I", "II",
                       gam=sp.gamma, one=sp.Integer(1))
    B1_d2 = 4 * A1a
    rc.add("X0 engine reproduces Reuter's universal d=2 coefficient B1(0) = -38/3", "THEOREM",
           value=str(B1_d2), passed=bool(isinstance(B1_d2, sp.Rational) and B1_d2 == sp.Rational(-38, 3)),
           hard=True, reference="hep-th/9605030 eq. (5.6)",
           detail="exact rational arithmetic from the heat-kernel/Hessian data of the engine "
                  "(Gamma(1), Gamma(2), Gamma(3) are exact integers; no nsimplify)")

    # X1. independent derivation == audited function, D = 3..11
    nrand = {"quick": 40, "standard": 400, "full": 4000}[mode]
    worst = 0.0
    n_sentinel = 0
    for D in range(3, 12):
        for _ in range(nrand):
            g = float(10 ** rng.uniform(-2, 2.5))
            lam = float(rng.uniform(-1.5, 0.45))
            ref = frg_eh_betas(g, lam, D)
            if ref[0] == 1e6:
                n_sentinel += 1          # audited function returns its 1e6 sentinel (pole guard)
                continue
            mine = eh_flow(g, lam, grav="I", mat="II", closure="bgRG", d=float(D))[:2]
            for a, b in zip(ref, mine):
                worst = max(worst, abs(a - b) / (1.0 + abs(a)))
    rc.add("X1 heat-kernel re-derivation equals critical_point_audit.frg_eh_betas (D=3..11)",
           "NUMERICAL", value={"max_rel_diff": worst, "random_points_per_D": nrand,
                               "points_skipped_because_audited_function_returned_its_sentinel": n_sentinel},
           tolerance=1e-9, passed=bool(worst < 1e-9 and n_sentinel < 0.01 * 9 * nrand), hard=True,
           reference="hep-th/9605030 eqs. (4.40)-(4.43); arXiv:0805.2909 eq. (39)",
           detail="The D-dependence coded in frg_eh_betas IS Reuter's type-Ia harmonic-gauge "
                  "formula with Litim threshold functions; no error in the formula itself.")
    out["formula_check_max_rel_diff"] = worst

    # X2. reproduce the artefact: the lab's own start grid at D = 6, 7, 8
    def lab_search(D, g0s, l0s):
        ends = []
        found = None
        for g0 in g0s:
            for l0 in l0s:
                res = root(lambda z: frg_eh_betas(z[0], z[1], D), [g0, l0], method="hybr")
                acc = False
                if res.success and res.x[0] > 1e-4 and -1.0 < res.x[1] < 0.48:
                    bg, bl = frg_eh_betas(res.x[0], res.x[1], D)
                    acc = bool(abs(bg) < 1e-8 and abs(bl) < 1e-8)
                kind = ("accepted non-Gaussian root" if acc else
                        "Gaussian point (0,0), rejected by the filter g > 1e-4"
                        if (res.success and abs(res.x[0]) < 1e-4 and abs(res.x[1]) < 1e-4) else
                        "solver reported failure" if not res.success else "other rejected end point")
                ends.append({"start": [g0, l0], "end": [float(res.x[0]), float(res.x[1])], "kind": kind})
                if acc and found is None:
                    found = [float(res.x[0]), float(res.x[1])]
        return found, ends

    lab_g0, lab_l0 = [0.5, 1.0, 2.5, 5.0], [0.05, 0.15, 0.25, -0.05]
    wide_g0 = [0.5, 1.0, 2.5, 5.0, 10.0, 20.0, 50.0, 100.0, 300.0, 1e3, 1e4, 1e5]
    art = {}
    for D in (3, 4, 5, 6, 7, 8):
        a, ends = lab_search(D, lab_g0, lab_l0)
        b, _ = lab_search(D, wide_g0, lab_l0 + [0.28, 0.32])
        kinds = collections.Counter(e["kind"] for e in ends)
        art[f"D={D}"] = {"lab_start_grid": a, "wide_start_grid": b,
                         "lab_start_grid_end_points_by_kind": dict(kinds),
                         "max_g0_in_lab_start_grid": max(lab_g0)}
    out["artefact_reproduction"] = art
    rc.add("X2 the published 'D=6: no fixed point' is a root-finder start-grid artefact",
           "REFUTED_OR_OBSTRUCTION", value=rnd(art),
           passed=(art["D=6"]["lab_start_grid"] is None and art["D=6"]["wide_start_grid"] is not None),
           hard=False,
           reference="critical_point_audit.py test_module_2_coupled_frg; Paper 2 Table 1 row D=6",
           detail="Same function, same solver (scipy hybr): with the lab's 16 starts "
                  "(g0 <= 5) no root is returned at D=6; adding starts with g0 >= 10 finds it. "
                  "SOFT because it depends on scipy's hybr iteration from given starts; the existence "
                  "statement itself is the exact check X3a.")

    # X3. exact enumeration of ALL fixed points of the Reuter-Ia flow, D = 3..11
    table = {}
    all_ok = True
    fl_ok = True
    fl_cmp = {}
    for D in range(3, 12):
        poly, n_pos, n_real, fps = reuter_fps_exact(D)
        phys = [f for f in fps if f["x"] > 0 and f["g"] > 0]
        rec = {"cubic_integer_coeffs": [int(c) for c in poly.all_coeffs()],
               "n_positive_real_roots_x_Sturm": n_pos, "n_real_roots_x_Sturm": n_real,
               "n_roots_with_g_positive": len(phys),
               "all_real_roots_[x,g,lam]": [[rnd(f["x"], 10), rnd(f["g"], 10), rnd(f["lam"], 10)] for f in fps]}
        if not (len(phys) == 1 and n_pos == 1 and n_real == 1):
            all_ok = False
            table[f"D={D}"] = rec
            continue
        gs, ls = phys[0]["g"], phys[0]["lam"]
        # residual and exponents from the AUDITED function itself
        bg, bl = frg_eh_betas(gs, ls, D)
        resid = max(abs(bg) / gs, abs(bl))
        th, th_err = _fd_thetas(lambda a, b: frg_eh_betas(a, b, D), (gs, ls))
        tau = ls * gs ** (2.0 / (D - 2))
        n_weyl = D * (D + 1) * (D + 2) * (D - 3) // 12 if D >= 4 else 0
        rec.update({"g_star": gs, "lam_star": ls, "g_star_30digits": phys[0]["g_digits"],
                    "lam_star_30digits": phys[0]["lam_digits"], "residual_in_frg_eh_betas": resid,
                    "theta": [complex(t) for t in th], "theta_fd_err": th_err,
                    "uv_attractive": bool(all(t.real > 0 for t in th)),
                    "tau_lam_g^(2/(D-2))": tau, "N_Weyl": n_weyl, "ym_canonical_dim_D-4": D - 4})
        if not (resid < 1e-8 and ls < 0.5):
            all_ok = False
        if D >= 4:
            i = D - 4
            mine = {"tau": tau, "theta_re": th[0].real, "theta_im": abs(th[0].imag), "theta_abs": abs(th[0])}
            fl_cmp[f"D={D}"] = {k: {"mine": rnd(v, 6), "published": FL_TABLES[k][0][i],
                                    "printed_decimals": FL_TABLES[k][1][i],
                                    "match": pub_match(v, FL_TABLES[k][0][i], FL_TABLES[k][1][i])}
                                for k, v in mine.items()}
            fl_ok = fl_ok and all(v["match"] for v in fl_cmp[f"D={D}"].values())
        table[f"D={D}"] = rec
    out["exact_enumeration"] = table
    n_fl = sum(len(v) for v in fl_cmp.values())
    n_fl_ok = sum(1 for v in fl_cmp.values() for w in v.values() if w["match"])
    out["fischer_litim_comparison"] = {"n_numbers": n_fl, "n_matching": n_fl_ok, "per_D": fl_cmp}
    rc.add("X3a Reuter-Ia EH flow: fixed-point condition is an exact integer cubic in "
           "x=1/(1-2 lam) with exactly one real root, which is positive and has g*>0, lam*<1/2, "
           "for every D=3..11",
           "THEOREM", value={k: {"cubic": v["cubic_integer_coeffs"],
                                 "n_pos_roots": v["n_positive_real_roots_x_Sturm"],
                                 "n_real_roots": v["n_real_roots_x_Sturm"],
                                 "n_g_positive": v["n_roots_with_g_positive"]} for k, v in table.items()},
           passed=all_ok, hard=True,
           detail="Exact rational arithmetic (sympy Rational coefficients by construction, proof [P-X1]) "
                  "+ Sturm root counts on (0,oo) and on the real line; the root is then evaluated to 30 "
                  "digits and the residual is checked in the audited function (< 1e-8).  Statement is "
                  "about the Einstein-Hilbert truncation with Litim cutoff, harmonic gauge alpha=1, type Ia.")
    uv_all = all(v.get("uv_attractive", False) for v in table.values())
    rc.add("X3b non-Gaussian fixed point of frg_eh_betas for D=3..11 (values, residuals, exponents): "
           "UV-attractive (complex pair with positive real part) in every D", "NUMERICAL",
           value={k: {"g*": rnd(v.get("g_star"), 8), "lam*": rnd(v.get("lam_star"), 8),
                      "theta": rnd(v.get("theta"), 6), "resid": rnd(v.get("residual_in_frg_eh_betas"), 3),
                      "theta_fd_err": rnd(v.get("theta_fd_err"), 2),
                      "UV_attr": v.get("uv_attractive")} for k, v in table.items()},
           tolerance="residual < 1e-8; exponents by central differences at two step sizes",
           passed=uv_all, hard=True,
           detail="The gravitational NGFP is UV-attractive for all D=3..11 in this truncation.")
    rc.add(f"X3c agreement with Fischer-Litim Tables 1-4 (row r_opt), D=4..11: {n_fl_ok} of {n_fl} numbers",
           "NUMERICAL", value=fl_cmp, tolerance="rounding at the printed number of decimals (stored explicitly)",
           passed=bool(fl_ok and n_fl == 32), hard=True, reference="hep-th/0602203",
           detail="Fischer-Litim use the tensor structure of Reuter (Feynman gauge) with "
                  "optimised cutoff, i.e. the same equations as frg_eh_betas.")

    # X3e. wide / non-integer D: exact rational cubic + Sturm; exponents in floating point
    dlist = {"quick": ["5/2", "12", "16"],
             "standard": ["11/5", "5/2", "7/2", "12", "14", "16", "18", "20", "22", "24", "26"],
             "full": ["21/10", "11/5", "5/2", "7/2", "9/2"] + [str(v) for v in range(12, 41)]}[mode]
    wide = {}
    wide_ok = True
    for Ds in dlist:
        Dr = sp.Rational(Ds)
        Dv = float(Dr)
        poly, n_pos, n_real, fps = reuter_fps_exact(Dr)
        recs = []
        for f in fps:
            ent = {"x": rnd(f["x"], 8), "g": rnd(f["g"], 8), "lam": rnd(f["lam"], 8)}
            if f["x"] > 0 and f["g"] > 0:
                flow = lambda a, b: eh_flow(a, b, grav="I", mat="II", closure="bgRG", d=Dv)[:2]
                bgv, blv = flow(f["g"], f["lam"])
                thv, err = _fd_thetas(flow, (f["g"], f["lam"]))
                ent.update({"residual": float(max(abs(bgv) / f["g"], abs(blv) / (1 + abs(f["lam"])))),
                            "theta": rnd([complex(t_) for t_ in thv], 6), "theta_fd_err": rnd(err, 2),
                            "uv_attractive": bool(all(t.real > 0 for t in thv)),
                            "exponents_real": bool(all(abs(t.imag) < 1e-7 * max(1.0, abs(t.real)) for t in thv))})
            else:
                ent["note"] = ("x < 0 (lam > 1/2, beyond the pole)" if f["x"] <= 0 else "g < 0")
            recs.append(ent)
        physical = [r_ for r_ in recs if "theta" in r_]
        good = [r_ for r_ in physical if r_["uv_attractive"] and r_["lam"] < 0.5 and r_["residual"] < 1e-8]
        wide[f"D={Ds}"] = {"D": Dv, "cubic_integer_coeffs": [int(c) for c in poly.all_coeffs()],
                           "n_positive_real_roots_x_Sturm": n_pos, "n_real_roots_x_Sturm": n_real,
                           "real_roots": recs, "n_fps_g>0_x>0": len(physical),
                           "n_uv_attractive_fps_g>0_lam<1/2": len(good)}
        wide_ok = wide_ok and len(good) >= 1
    out["wide_D_scan"] = wide
    summ_w = {
        "D_list": dlist,
        "D_with_real_exponents_at_the_UV_attractive_fp": [k[2:] for k, v in wide.items() if any(
            r_.get("uv_attractive") and r_.get("exponents_real") for r_ in v["real_roots"])],
        "D_with_more_than_one_real_root_x": [k[2:] for k, v in wide.items() if v["n_real_roots_x_Sturm"] > 1],
        "D_with_a_second_fp_g>0_x>0": [k[2:] for k, v in wide.items() if v["n_fps_g>0_x>0"] > 1],
        "D_with_exactly_one_uv_attractive_fp": [k[2:] for k, v in wide.items()
                                                if v["n_uv_attractive_fps_g>0_lam<1/2"] == 1],
    }
    out["wide_D_summary"] = summ_w
    rc.add("X3e a UV-attractive NGFP (g*>0, lam*<1/2) of the same flow exists for every non-integer "
           f"and large D scanned ({len(dlist)} values from {dlist[0]} to {dlist[-1]})", "NUMERICAL",
           value={"summary": summ_w,
                  "fps": {k: [[r_["g"], r_["lam"], r_.get("uv_attractive")] for r_ in v["real_roots"]]
                          for k, v in wide.items()}},
           tolerance="roots of the exact rational cubic (Sturm counts exact); residual < 1e-8; exponents "
                     "by central differences in floating point", passed=bool(wide_ok), hard=False,
           detail="No upper critical dimension is seen in this truncation; g* grows faster than "
                  "exponentially with D (cf. arXiv:0805.2909 Sec. IV.F), lam* stays below 1/2.  Additional "
                  "real roots of the cubic (g < 0 or lam > 1/2) and, for the largest D, a second g > 0 root "
                  "that is not UV-attractive are listed per D.")
    orch = {"D=6": (13.795, 0.2592), "D=7": (75.9, 0.273)}
    oc = {k: {"brief_candidate": v, "mine": [rnd(table[k]["g_star"], 6), rnd(table[k]["lam_star"], 6)],
              "match": bool(abs(table[k]["g_star"] / v[0] - 1) < 2e-3 and abs(table[k]["lam_star"] - v[1]) < 6e-4)}
          for k, v in orch.items()}
    rc.add("X3d candidate values named in the brief for D=6, D=7 confirmed", "NUMERICAL", value=oc,
           tolerance="relative 2e-3 / absolute 6e-4", passed=all(v["match"] for v in oc.values()),
           hard=False)

    # X4. Litim's analytic flow (different gauge): closed-form fixed point, symbolic in d
    dsym = sp.Symbol("d", positive=True)
    lam_s, g_s, P1, P2, bl_e, bg_e = litim_flow_exprs(dsym)
    s_ = sp.sqrt(2 * dsym * (dsym**2 - dsym - 4))
    ls_d = (dsym**2 - dsym - 4 - s_) / (2 * (dsym - 4) * (dsym + 1))
    gs_d = 2 * ls_d**2 / (dsym**2 - dsym - 4)
    sym_P2 = sp.simplify(sp.expand(P2.subs({lam_s: ls_d, g_s: gs_d})
                                   * (2 * (dsym - 4) * (dsym + 1)) ** 2 * (dsym**2 - dsym - 4)))
    sym_P1 = sp.simplify(sp.expand(sp.together(P1.subs({lam_s: ls_d, g_s: gs_d}))))
    lit = {"symbolic_in_d": {"P1_at_eq9": str(sym_P1), "P2_at_eq9_times_positive_factor": str(sym_P2)}}
    lit_ok = bool(sym_P1 == 0 and sym_P2 == 0)
    Jsym = sp.Matrix([[sp.diff(bl_e, lam_s), sp.diff(bl_e, g_s)],
                      [sp.diff(bg_e, lam_s), sp.diff(bg_e, g_s)]])
    tested_d = [sp.Rational(7, 2)] + [sp.Integer(v) for v in range(5, 12)] + [sp.Rational(13, 2)]
    for D in tested_d:
        ls = ls_d.subs(dsym, D)
        gs = gs_d.subs(dsym, D)
        r1 = sp.simplify(P1.subs({dsym: D, lam_s: ls, g_s: gs}))
        r2 = sp.simplify(P2.subs({dsym: D, lam_s: ls, g_s: gs}))
        Jn = np.array(Jsym.subs({dsym: D}).subs({lam_s: ls, g_s: gs}).evalf(30), dtype=complex)
        th = -np.linalg.eigvals(Jn)
        cdD = sp.gamma(sp.Rational(D) / 2 + 2) * (4 * sp.pi) ** (sp.Rational(D) / 2 - 1)
        lit[f"d={D}"] = {"P1_at_fp": str(r1), "P2_at_fp": str(r2), "lam_star": float(ls),
                         "g_star_with_c_d": float(gs * cdD), "theta": [complex(t) for t in th]}
        lit_ok = lit_ok and (r1 == 0) and (r2 == 0) and (float(ls) < 0.5) and all(t.real > 0 for t in th)
    # d = 4 : limit of eq. (9) is lam* = 1/4, g* = 1/64 (rescaled); theta = (5 +- i sqrt(167))/3
    lim4 = (sp.limit(ls_d, dsym, 4), sp.limit(gs_d, dsym, 4))
    r1 = sp.simplify(P1.subs({dsym: 4, lam_s: sp.Rational(1, 4), g_s: sp.Rational(1, 64)}))
    r2 = sp.simplify(P2.subs({dsym: 4, lam_s: sp.Rational(1, 4), g_s: sp.Rational(1, 64)}))
    J4 = Jsym.subs({dsym: 4}).subs({lam_s: sp.Rational(1, 4), g_s: sp.Rational(1, 64)})
    charpoly = sp.factor((-J4).charpoly().as_expr())
    ev4 = sorted([sp.simplify(e) for e in (-J4).eigenvals().keys()], key=lambda e: sp.im(e))
    exact4 = (sp.simplify(ev4[1] - (5 + sp.I * sp.sqrt(167)) / 3) == 0)
    lit["d=4"] = {"limit_of_eq9": [str(lim4[0]), str(lim4[1])], "P1_at_fp": str(r1), "P2_at_fp": str(r2),
                  "lam_star": 0.25, "g_star_with_c_d": float(sp.Rational(1, 64) * 24 * sp.pi),
                  "theta_exact": [str(e) for e in ev4], "charpoly_of_minus_J": str(charpoly)}
    lit_ok = bool(lit_ok and r1 == 0 and r2 == 0 and exact4
                  and lim4 == (sp.Rational(1, 4), sp.Rational(1, 64)))
    out["litim_alpha_inf_flow"] = lit
    rc.add("X4 Litim's alpha->infinity flow: closed-form NGFP (his eq. 9) solves P1=P2=0 identically "
           "in d (symbolic); two UV-attractive directions at d=7/2, 5..11, 13/2; d=4 exponents exactly "
           "(5 +- i sqrt 167)/3",
           "THEOREM", value=rnd(lit, 6), passed=lit_ok, hard=True, reference="hep-th/0312114 eqs. (4),(9),(10)",
           detail="Independent gauge and flow; second confirmation that an EH-truncation NGFP with two "
                  "UV-attractive directions exists at each of the listed d, in particular D=6.  The "
                  "statement about UV-attractivity is for the listed d only (see X4b for small d).")

    # X4b. where does the real part of Litim's exponents change sign?  (mpmath, 30 digits)
    mp.mp.dps = 30
    f_J = sp.lambdify((dsym, lam_s, g_s), Jsym, "mpmath")
    f_ls = sp.lambdify(dsym, ls_d, "mpmath")
    f_gs = sp.lambdify(dsym, gs_d, "mpmath")

    def re_theta_min(dv):
        dv = mp.mpf(dv)
        J = f_J(dv, f_ls(dv), f_gs(dv))
        ev = mp.eig(mp.matrix(J), left=False, right=False)
        return min(mp.re(-e) for e in ev)

    d_exist = (1 + mp.sqrt(17)) / 2            # d^2 - d - 4 > 0: the closed form is real for d > 2.5616
    probes = {dv: float(re_theta_min(dv)) for dv in ("2.57", "2.6", "2.65", "2.7", "2.75", "3", "3.5")}
    a_, b_ = mp.mpf("2.6"), mp.mpf("2.75")
    fa, fb = re_theta_min(a_), re_theta_min(b_)
    d_cross = None
    if fa < 0 < fb:
        for _ in range(60):
            m_ = (a_ + b_) / 2
            fm = re_theta_min(m_)
            if fm < 0:
                a_ = m_
            else:
                b_ = m_
        d_cross = float((a_ + b_) / 2)
    out["litim_small_d"] = {"closed_form_real_for_d_above": float(d_exist),
                            "min_Re_theta_at_probes": probes,
                            "Re_theta_changes_sign_at_d": d_cross}
    rc.add("X4b Litim's closed-form fixed point for small d: real for d > (1+sqrt 17)/2 = 2.5616, but the "
           "real part of the exponents is NEGATIVE below d_c and positive above", "NUMERICAL",
           value=out["litim_small_d"], tolerance="bisection on [2.6, 2.75], 30-digit arithmetic",
           passed=bool(d_cross is not None and probes["2.6"] < 0 < probes["2.7"]), hard=False,
           reference="hep-th/0312114 eq. (9)",
           detail="Corrects the builder's wording 'in every D > 2.56': two UV-attractive directions hold "
                  "only for d above d_c (about 2.69), not on the whole interval of existence.")

    # X5. D = 3, 4, 5 rows of Paper-2 Table 1 re-checked
    paper = {"D=3": (0.199, 0.063, 1.148, 0.827), "D=4": (0.707, 0.193, 1.475, 3.043),
             "D=5": (2.853, 0.237, 2.687, 5.154)}
    okp = True
    cmp_ = {}
    for k, (pg, pl, pr, pi_) in paper.items():
        t = table[k]
        m = (t["g_star"], t["lam_star"], t["theta"][0].real, abs(t["theta"][0].imag))
        good = all(pub_match(a, b, 3) for a, b in zip(m, (pg, pl, pr, pi_)))
        cmp_[k] = {"paper": [pg, pl, pr, pi_], "mine": rnd(list(m), 6), "match": good}
        okp = okp and good
    rc.add("X5 Paper-2 Table 1 rows D=3,4,5 are numerically correct", "NUMERICAL", value=cmp_,
           tolerance="3 decimals", passed=okp, hard=False,
           detail="Soft: a failure would be a finding about the paper, not a defect of this lab.")

    # X6. the schematic gauge formula of the audited lab's DOCSTRING (never evaluated by that lab)
    #     beta_{g^2}(y) = y [ (D-4) - f_g g_N - b0 y ],  y = g^2
    c_, b0_, y_ = sp.symbols("c b0 y", real=True)
    beta_y = y_ * (c_ - b0_ * y_)
    zeros = sp.solve(sp.Eq(beta_y, 0), y_)
    dbeta = sp.diff(beta_y, y_)
    slope0 = sp.simplify(dbeta.subs(y_, 0))
    ystar = [z for z in zeros if z != 0][0]
    slope_star = sp.simplify(dbeta.subs(y_, ystar))
    cp, bp = sp.symbols("c_pos b_pos", positive=True)
    signs = {
        "b0>0, c>0: y*=c/b0 > 0 and beta'(y*) = -c < 0  (UV-attractive interacting zero)":
            bool((ystar.subs({c_: cp, b0_: bp}) > 0) == True and (slope_star.subs({c_: cp}) < 0) == True),
        "b0>0, c<0: beta'(0) = c < 0  (Gaussian zero UV-attractive), y* < 0":
            bool((slope0.subs({c_: -cp}) < 0) == True and (ystar.subs({c_: -cp, b0_: bp}) < 0) == True),
        "b0<0, c>0: y* = c/b0 < 0 and beta'(0) = c > 0  (NO UV-attractive zero with y >= 0)":
            bool((ystar.subs({c_: cp, b0_: -bp}) < 0) == True and (slope0.subs({c_: cp}) > 0) == True),
        "b0<0, c<0: beta'(0) = c < 0 (Gaussian zero UV-attractive), y* > 0 with beta'(y*) = -c > 0":
            bool((slope0.subs({c_: -cp}) < 0) == True and (ystar.subs({c_: -cp, b0_: -bp}) > 0) == True
                 and (slope_star.subs({c_: -cp}) > 0) == True),
    }
    x6a_ok = bool(all(signs.values()) and sp.simplify(ystar - c_ / b0_) == 0
                  and slope0 == c_ and sp.simplify(slope_star + c_) == 0)
    rc.add("X6a sign analysis of the schematic formula beta(y) = y (c - b0 y), c = (D-4) - f_g g_N: "
           "zeros 0 and c/b0 with slopes c and -c", "THEOREM",
           value={"zeros": [str(z) for z in zeros], "slope_at_0": str(slope0), "slope_at_ystar": str(slope_star),
                  "sign_cases": signs}, passed=x6a_ok, hard=True,
           reference="critical_point_audit.py module docstring, line 32 (formula only; never evaluated there)",
           detail="Proof [P-X5b].  Algebra of a polynomial; no physical claim about gauge theories in D > 4.")
    x6 = {}
    fg_lab = 0.03     # the audited lab's benchmark value of f_g (a D=4 number, used there for U(1) only)
    for D in range(5, 12):
        gN = table[f"D={D}"]["g_star"]
        cval = D - 4 - fg_lab * gN
        x6[f"D={D}"] = {
            "g_N_star": rnd(gN, 6), "c=(D-4)-0.03*g_N*": rnd(cval, 4),
            "critical_f_g=(D-4)/g_N*": rnd((D - 4) / gN, 4),
            "b0>0 (non-abelian sign)": ("interacting zero y* = %.4g / b0, UV-attractive" % cval if cval > 0 else
                                        "Gaussian zero UV-attractive, exponent %.4g" % (-cval)),
            "b0<0 (abelian sign)": ("no UV-attractive zero with y >= 0" if cval > 0 else
                                    "Gaussian zero UV-attractive, exponent %.4g" % (-cval))}
    out["gauge_formula_D_gt_4"] = {
        "status": "SCHEMATIC.  The formula beta_{g^2} = (D-4) g^2 - b0 g^4 - f_g g_N* g^2 appears only in the "
                  "module docstring of critical_point_audit.py (line 32).  That lab never evaluates it: its "
                  "verdict is the Boolean `n_weyl > 0 and uv_attractive and ym_linear == 0`.  f_g and b0 are "
                  "D-independent constants there and f_g = 0.03 is a D = 4 benchmark, so the split between "
                  "D = 5,6,7 and D >= 8 below depends on the normalisation of g_N*(D); only the dichotomy "
                  "'b0 > 0: always a UV-attractive zero / b0 < 0: none unless f_g g_N > D-4' is meaningful.  "
                  "As physics the one-loop form is extrapolated to D-4 = 1..7 and is not trusted.",
        "table_at_f_g=0.03": x6}
    rc.add("X6b the docstring formula evaluated at the computed g_N*(D), f_g = 0.03, for both signs of b0 "
           "(illustration of X6a; schematic)", "NUMERICAL", value=out["gauge_formula_D_gt_4"], passed=None,
           detail="Informational.  Shows that the audited lab's 'non-renormalizable => Fail' column is not "
                  "derived from its own formula; it does NOT show that gauge theories have UV fixed points "
                  "in D > 4.")
    out["gauge_theories_above_four_dimensions_literature"] = {
        "source": "H. Gies, 'Renormalizability of gauge theories in extra dimensions', Phys. Rev. D 68 (2003) "
                  "085015, arXiv:hep-th/0305208",
        "what_was_read": "abstract (arXiv listing), read in the repair session",
        "content": "Non-perturbative (exact RG) study of SU(N) gauge theories WITHOUT gravity: a non-Gaussian "
                   "UV-stable fixed point would make D > 4 gauge theories renormalizable; the scenario has a "
                   "critical dimension D_cr above which the fixed point disappears, estimated as "
                   "5 <~ D_cr < 6; the abstract states that the results exclude non-perturbative "
                   "renormalizability of gauge theories in D = 6 and higher dimensions.",
        "relevance": "The only non-perturbative literature result quoted here on gauge theories above four "
                     "dimensions.  It concerns pure Yang-Mills theory and one truncation; it is neither "
                     "recomputed nor extended to the gauge-gravity system in this lab."}
    rc.add("X6c non-perturbative literature on gauge theories in D > 4 (Gies hep-th/0305208, abstract)",
           "LITERATURE", value=out["gauge_theories_above_four_dimensions_literature"], passed=None,
           reference="arXiv:hep-th/0305208")

    # X6d. source inspection of the audited script: is the gauge formula ever evaluated?
    audited_path = PARENT / "critical_point_audit.py"
    a_src = audited_path.read_text(encoding="utf-8")
    a_tree = ast.parse(a_src)
    a_doc = ast.get_docstring(a_tree, clean=False) or ""
    doc_end = a_tree.body[0].end_lineno if a_tree.body else 0
    formula_lines = [i + 1 for i, ln in enumerate(a_src.splitlines()) if "b0 g^4" in ln]
    names_used = {n.id for n in ast.walk(a_tree) if isinstance(n, ast.Name)}
    verdict_tests = sorted({ast.unparse(n.value.test).replace("(", "").replace(")", "")
                            for n in ast.walk(a_tree)
                            if isinstance(n, ast.Assign) and isinstance(n.value, ast.IfExp)
                            and any(isinstance(t, ast.Name) and t.id == "verdict" for t in n.targets)})
    verdict_lines = sorted({n.lineno for n in ast.walk(a_tree)
                            if isinstance(n, ast.Assign) and isinstance(n.value, ast.IfExp)
                            and any(isinstance(t, ast.Name) and t.id == "verdict" for t in n.targets)})
    start_grid = sorted({ast.unparse(n.iter) for n in ast.walk(a_tree)
                         if isinstance(n, ast.For) and isinstance(n.target, ast.Name) and n.target.id in ("g0", "l0")})
    insp = {
        "audited_file_sha256": hashlib.sha256(audited_path.read_bytes()).hexdigest(),
        "lines_containing_the_formula_'b0 g^4'": formula_lines,
        "module_docstring_ends_at_line": doc_end,
        "formula_is_in_the_module_docstring": bool("b0 g^4" in a_doc),
        "identifiers_b0_or_beta_g2_used_in_code": sorted(n for n in names_used if n in ("b0", "beta_g2", "b_0")),
        "verdict_expression(s)": verdict_tests, "verdict_assigned_at_line(s)": verdict_lines,
        "start_grids_of_the_root_search": start_grid,
    }
    insp_ok = bool(insp["formula_is_in_the_module_docstring"] and formula_lines
                   and all(ln <= doc_end for ln in formula_lines)
                   and not insp["identifiers_b0_or_beta_g2_used_in_code"]
                   and verdict_tests == ["n_weyl > 0 and uv_attractive and ym_linear == 0"]
                   and start_grid == ["[0.05, 0.15, 0.25, -0.05]", "[0.5, 1.0, 2.5, 5.0]"])
    out["audited_source_inspection"] = insp
    rc.add("X6d source inspection of critical_point_audit.py: the gauge formula occurs only in the module "
           "docstring, no code evaluates it (no coefficient b0 exists in the code), the verdict is the Boolean "
           "'n_weyl > 0 and uv_attractive and ym_linear == 0', and the root search uses the 4 x 4 start grid "
           "with g0 <= 5", "REFUTED_OR_OBSTRUCTION", value=insp, passed=insp_ok, hard=False,
           reference="critical_point_audit.py (read-only; parsed with ast, not executed for this check)",
           detail="Soft: it describes the audited file as found on disk (sha256 recorded); if that file is "
                  "changed later this check flags that the erratum text must be re-examined.")

    # X7. the verdict of the audited D-scan does not depend on the gravitational fixed point
    truth = {}
    for D in range(3, 12):
        t = table[f"D={D}"]
        nw = t.get("N_Weyl", 0) > 0
        uv = bool(t.get("uv_attractive", False))
        marg = (D - 4 == 0)
        truth[f"D={D}"] = {"N_Weyl>0": nw, "UV_attractive_NGFP(computed here)": uv, "D-4==0": marg,
                           "audited_rule(all three)": bool(nw and uv and marg),
                           "rule_without_fixed_point_condition": bool(nw and marg),
                           "marginality_alone": marg}
    x7_ok = bool(all(v["UV_attractive_NGFP(computed here)"] for v in truth.values())
                 and all(v["audited_rule(all three)"] == v["marginality_alone"] for v in truth.values())
                 and all((not v["D-4==0"]) or v["N_Weyl>0"] for v in truth.values()))
    out["verdict_truth_table"] = truth
    rc.add("X7 in the audited D-scan the verdict 'UNIQUE MATCH' is decided by D-4 == 0 alone: the "
           "gravitational fixed point is UV-attractive for every D=3..11 and N_Weyl > 0 is implied by D = 4",
           "REFUTED_OR_OBSTRUCTION", value=truth, passed=x7_ok, hard=True,
           reference="critical_point_audit.py line 427: verdict = n_weyl > 0 and uv_attractive and ym_linear == 0",
           detail="Exact Boolean table from computed inputs.  Refutes 'D = 4 is selected by critical-point "
                  "existence': gravitational fixed-point existence does not discriminate the dimension, and "
                  "the remaining criterion (a classically dimensionless gauge coupling) is equivalent to "
                  "D = 4, i.e. an input.")

    # X8. erratum (self-contained text built from the computed rows)
    def row(D):
        t = table[f"D={D}"]
        th = t["theta"][0]
        return {"D": D, "N_Weyl": t["N_Weyl"], "g_star": rnd(t["g_star"], 6), "lam_star": rnd(t["lam_star"], 6),
                "theta_re": rnd(th.real, 5), "theta_im": rnd(abs(th.imag), 5),
                "uv_attractive": t["uv_attractive"], "D_minus_4": D - 4,
                "in_original_table": D <= 6,
                "original_entry": {3: "(0.199, 0.063), 1.148 +- 0.827i", 4: "(0.707, 0.193), 1.475 +- 3.043i",
                                   5: "(2.853, 0.237), 2.687 +- 5.154i",
                                   6: "None (harmonic Litim), ---"}.get(D, "not in the table (scan stops at D = 6)")}
    rows = [row(D) for D in range(3, 12)]
    k6 = art["D=6"]["lab_start_grid_end_points_by_kind"]
    lines = [
        "ERRATUM to the dimension scan of critical_point_audit.py (module 2), to its stored result",
        "critical_point_results.json, and to Paper 2, Table 1 (tab:frg-dimensions).",
        "",
        "1. Wrong entry.  Row D = 6 of Table 1 reads 'None (harmonic Litim)' with exponents '---';",
        "   critical_point_results.json has module_2_coupled_frg['D=6'].has_NGFP = false; the script",
        "   prints 'D = 6: No physical NGFP found'.  This is a root-finder miss, not a property of the",
        "   equations.  The function frg_eh_betas is correct (Reuter's type-Ia, harmonic-gauge",
        "   Einstein-Hilbert flow with Litim threshold functions).  Its 16 start points",
        "   (g0 in {0.5, 1, 2.5, 5} x lam0 in {0.05, 0.15, 0.25, -0.05}) end as follows at D = 6: %s;" % (
            "; ".join("%d x %s" % (v, k) for k, v in sorted(k6.items()))),
        "   the fixed point sits at g* = %.4f, outside the reach of starts with g0 <= 5." % table["D=6"]["g_star"],
        "",
        "2. Corrected rows (same function; Einstein-Hilbert truncation, harmonic gauge alpha = 1, type Ia,",
        "   Litim cutoff; the fixed-point condition is an exact integer cubic with one real root for each D):",
        "   D  N_Weyl   g*            lam*        theta' +- i theta''      UV-attractive   D-4",
    ]
    for r_ in rows:
        lines.append("   %-2d %-7d  %-12.6g  %-10.6g  %8.5g +- %-8.5g i   %-13s   %+d%s" % (
            r_["D"], r_["N_Weyl"], r_["g_star"], r_["lam_star"], r_["theta_re"], r_["theta_im"],
            "yes" if r_["uv_attractive"] else "NO", r_["D_minus_4"],
            "" if r_["in_original_table"] else "   (not in the original table)"))
    lines += [
        "   Rows D = 3, 4, 5 of the original table are numerically correct; row D = 6 is replaced by the",
        "   line above; rows D = 7..11 are added.",
        "",
        "3. Affected statements.  (a) Paper 2, Table 1, row D = 6 and the phrases 'selects D = 4 purely",
        "   from continuum critical-point existence' and 'Exclusively at D = 4, an UV-attractive",
        "   gravitational continuum critical point ...'; (b) DERIVATION.md lines 54-57 ('coupled",
        "   Wetterich FRG uniquely selects D = 4 ... as the sole dimension uniting ...'), lines 320-322",
        "   and line 355 ('4D Wetterich FRG uniqueness'); (c) critical_point_results.json,",
        "   module_2_coupled_frg['D=6'].",
        "",
        "4. What the corrected scan shows.  A UV-attractive gravitational fixed point exists for every",
        "   D = 3..11 in this truncation, so its existence does not discriminate the dimension.  The",
        "   conjunction 'N_Weyl > 0 and UV-attractive gravitational fixed point and D - 4 = 0' is still",
        "   literally true only at D = 4, but it is uninformative: its second member holds for every D",
        "   and its third member alone is equivalent to D = 4 (and implies the first, N_Weyl(4) = 10).",
        "   D <= 3 was excluded by N_Weyl = 0 and D >= 5 by D - 4 != 0 before any fixed point was",
        "   computed.  The gauge formula beta_{g^2} = (D-4) g^2 - b0 g^4 - f_g g_N g^2 quoted in the",
        "   docstring of the audited script is never evaluated by it; no statement about gauge fixed",
        "   points in D > 4 follows from the scan in either direction.",
        "",
        "5. Supportable restatement.  D = 4 is the dimension in which the gauge coupling is classically",
        "   dimensionless (marginal) and the Weyl tensor does not vanish.  Both are kinematical inputs",
        "   (the first is equivalent to D = 4); neither is a selection by critical-point existence.",
    ]
    erratum = {
        "text": "\n".join(lines),
        "text_lines": lines,
        "corrected_rows_D3_to_D11": rows,
        "wrong_entries": [
            "Paper 2, Table 1 (tab:frg-dimensions), row D=6, column 'Grav. UV Fixed Pt.': "
            "'None (harmonic Litim)' and exponents '---'.",
            "critical_point_results.json: module_2_coupled_frg['D=6'].has_NGFP = false.",
            "critical_point_audit.py prints 'D = 6: No physical NGFP found'.",
        ],
        "unaffected": [
            "N_Weyl = D(D+1)(D+2)(D-3)/12 vanishes for D <= 3 and is positive for D >= 4 (kinematics).",
            "The Yang-Mills coupling g^2 has canonical dimension L^(D-4); it is classically "
            "marginal only at D=4 (kinematics).",
            "The D=3,4,5 fixed-point values and exponents of Table 1 (check X5).",
        ],
        "literally_true_but_uninformative": [
            "'Sole dimension uniting propagating Weyl curvature, a UV-attractive gravitational fixed point "
            "and marginality of the gauge coupling': true, because the third condition alone is "
            "equivalent to D = 4 (check X7); the fixed point adds no discrimination.",
        ],
        "not_supported": [
            "Any wording that D=6 (or any D>4) fails because a gravitational UV fixed point is absent.",
            "'D = 4 is selected by continuum critical-point existence'.",
            "'Above D=4 the gauge sector has no continuum limit' as a result of the scan: the scan does "
            "not compute any gauge beta function; whether D > 4 gauge-gravity systems are UV complete "
            "is open here (literature: Gies hep-th/0305208, pure Yang-Mills, D >= 6 excluded).",
        ],
        "supportable_restatement": "D = 4 is the dimension in which the gauge coupling is classically "
            "dimensionless and the Weyl tensor does not vanish; both are kinematical inputs (the first is "
            "equivalent to D = 4), not a selection by critical-point existence.",
    }
    out["erratum"] = erratum
    rc.add("X8 erratum for Paper 2 Table 1 / critical_point_results.json / DERIVATION.md (text and "
           "corrected rows D=3..11 in module_X.erratum)", "REFUTED_OR_OBSTRUCTION",
           value={"corrected_rows_D3_to_D11": rows, "text_lines": lines}, passed=None,
           detail="Informational record; the supporting computed checks are X1, X2, X3a, X3b, X7.")
    return out


# =============================================================================
# MODULE M : matter back-reaction (assignment M1)
# =============================================================================
DEP_TABLE_I = {   # arXiv:1311.2898 Table I (no matter): lam, G, th1, th2, eta_h, eta_c
    "II/II/dep1L": (0.010, 0.772, 3.298, 1.954, 0.269, -0.806),
    "II/II/depFull": (0.009, 0.776, 3.317, 1.925, 0.299, -0.814),
    "Ia/II/depFull": (-0.049, 1.579, 3.991, 1.290, 0.540, -1.390),
}
DEP_TABLE_III = {  # Table III (SM): lam, G, th1, th2, eta_h, eta_c, eta_S, eta_D, eta_V
    "II/II/dep1L": (-2.399, 1.762, 3.961, 1.644, 2.983, -0.139, -0.076, -0.015, -0.133),
    "II/II/depFull": (-2.348, 1.735, 3.922, 1.651, 2.914, -0.129, -0.072, 0.004, -0.145),
    "Ia/II/dep1L": (-3.591, 2.627, 3.964, 2.178, 4.434, -0.137, -0.076, -0.004, -0.144),
    "Ia/II/depFull": (-3.504, 2.580, 3.919, 2.187, 4.319, -0.125, -0.073, 0.016, -0.158),
}
DEP_ENTRY_NAMES = ("lam", "G", "theta_1", "theta_2", "eta_h", "eta_c", "eta_S", "eta_D", "eta_V")
# The two printed entries known NOT to be reproduced (found by the builder, confirmed by the
# verifier): (table, scheme, entry) -> value given by the transcribed formulas.  Anything else
# that deviates fails hard check M1b.
DEP_KNOWN_DEVIATIONS = {
    ("Table I (no matter)", "II/II/dep1L", "theta_2"): 1.9514,     # printed 1.954 (Table IV prints 1.95)
    ("Table III (SM)", "Ia/II/dep1L", "theta_2"): 2.1794,          # printed 2.178
}
DEP_TABLE_IV = {   # Table IV ('1L-II'): (NS, ND, NV): G, lam, th1, th2, eta_h   (None = no FP)
    "no matter": ((0, 0, 0), (0.77, 0.01, 3.30, 1.95, 0.27)),
    "SM": ((4, 22.5, 12), (1.76, -2.40, 3.96, 1.64, 2.98)),
    "SM + dm scalar": ((5, 22.5, 12), (1.87, -2.50, 3.96, 1.63, 3.15)),
    "SM + 3 nu_R": ((4, 24, 12), (2.15, -3.20, 3.97, 1.65, 3.71)),
    "SM + 3 nu_R + axion + dm": ((6, 24, 12), (2.50, -3.62, 3.96, 1.63, 4.28)),
    "MSSM": ((49, 30.5, 12), None),
    "SU(5) GUT": ((124, 24, 24), None),
    "SO(10) GUT": ((97, 24, 45), None),
}
CPR_TABLE_II = {   # arXiv:0805.2909 Table II: lam, G, theta', theta''
    "Ia/II/bgRG": (0.1932, 0.7073, 1.475, 3.043),
    "Ia/II/bg1L": (0.1213, 1.1718, 1.868, 1.398),
    "II/II/bgRG": (0.0924, 0.5557, 2.425, 1.270),
    "II/II/bg1L": (0.0467, 0.7745, 2.310, 0.382),
}
CPR_TABLE_II_NOT_IMPLEMENTED = {  # quoted only (LITERATURE): lam, G, theta', theta''
    "Ib with field redefinition": (0.1715, 0.7012, 1.689, 2.486),
    "Ib without field redefinition": (0.1677, 0.7204, 1.794, 2.393),
    "III (spectrally adjusted)": (0.2742, 0.3321, 1.752, 2.069),
}
EV_SCHEME = "EV17(beta=1,alpha=0,eta=0)"
THETA_CENSUS_THRESHOLDS = (10.0, 30.0, 100.0, 1000.0)   # descriptive bins, fixed before any run


def m1_of(model, mat="II"):
    """Matter combination multiplying R in the Newton-coupling flow (hard check M0c)."""
    NS, ND, NV = model
    return NS + 2 * ND - 4 * NV if mat == "II" else NS - ND - NV


def symbolic_engine_checks(rc: Receipt):
    """Exact identities tying the heat-kernel engine to the printed literature formulas."""
    G, L, NS, ND, NV = sp.symbols("G Lambda N_S N_D N_V", real=True)
    eh, ec, eS, eD, eV = sp.symbols("eta_h eta_c eta_S eta_D eta_V", real=True)
    one = sp.Integer(1)
    ok_all = True
    for D in (4, 5, 6):
        d = sp.Integer(D)
        nsp = 2 ** (D // 2)
        A0, A1 = eh_coeffs(d, L, (eh, ec, eS, eD, eV), NS, ND, NV, "II", "II", gam=sp.gamma, one=one)
        cd = (4 * sp.pi) ** (1 - d / 2)
        etaN = 4 * G * cd * A1
        mine_G = (d - 2 + etaN) * G
        mine_L = -(2 - etaN) * L + 2 * G * cd * A0
        pref = (4 * sp.pi) ** (d / 2)
        br2 = (d * (5 * d - 7) * (d - eh) / (1 - 2 * L) + 4 * (d + 6) * (d - ec)
               - 2 * NS * (d - eS) - ND * nsp * (d - eD) + 2 * NV * (d * (8 - d) - (6 - d) * eV))
        br1 = (d * (d + 1) * (d + 2 - eh) / (1 - 2 * L) - 4 * d * (d + 2 - ec)
               + 2 * NS * (2 + d - eS) - 2 * ND * nsp * (2 + d - eD) + 2 * NV * (d**2 - 4 - d * eV))
        dep_G = (d - 2) * G - 4 * sp.pi * G**2 / (3 * d * pref * sp.gamma(d / 2)) * br2
        dep_L = (-2 * L + 8 * sp.pi * G / (pref * d * (d + 2) * sp.gamma(d / 2)) * br1
                 - 4 * sp.pi * G * L / (3 * d * pref * sp.gamma(d / 2)) * br2)
        ok = (sp.simplify(mine_G - dep_G) == 0) and (sp.simplify(mine_L - dep_L) == 0)
        ok_all = ok_all and ok
    rc.add("M0a heat-kernel engine (type II, per-field anomalous dimensions) == DEP eqs. (21)-(22) "
           "identically in d = 4, 5, 6", "THEOREM", value=bool(ok_all), passed=ok_all, hard=True,
           reference="arXiv:1311.2898 eqs. (21),(22)",
           detail="sympy identity in (G, Lambda, N_S, N_D, N_V, eta_h, eta_c, eta_S, eta_D, eta_V). "
                  "The matter coefficients are therefore DERIVED here, not copied.")

    # perturbative forms: eta -> 0, expand to first order in Lambda
    res = {}
    okp = True
    for label, cut, (c46, c16) in (("type II gravity (DEP 35-36)", "II", (46, 16)),
                                   ("type Ia gravity (DEP 46-47)", "I", (22, -8))):
        A0, A1 = eh_coeffs(sp.Integer(4), L, (0, 0, 0, 0, 0), NS, ND, NV, cut, "II", gam=sp.gamma, one=one)
        etaN = G / sp.pi * A1
        bG = sp.series((2 + etaN) * G, L, 0, 1).removeO()
        bL = sp.series(-(2 - etaN) * L + G / (2 * sp.pi) * A0, L, 0, 2).removeO()
        tG = 2 * G + G**2 / (6 * sp.pi) * (NS + 2 * ND - 4 * NV - c46)
        tL = (-2 * L + G / (4 * sp.pi) * (NS - 4 * ND + 2 * NV + 2)
              + G * L / (6 * sp.pi) * (NS + 2 * ND - 4 * NV - c16))
        good = (sp.simplify(bG - tG) == 0) and (sp.simplify(sp.expand(bL - tL)) == 0)
        res[label] = bool(good)
        okp = okp and good
    rc.add("M0b engine reproduces DEP's perturbative beta functions: coefficients (-46, +2, -16) "
           "for type II and (-22, +2, +8) for type Ia gravity", "THEOREM", value=res, passed=okp,
           hard=True, reference="arXiv:1311.2898 eqs. (35),(36),(46),(47)")

    # type I matter coefficients for the Litim cutoff: N_S - N_D - N_V
    z5 = (0, 0, 0, 0, 0)
    A0, A1 = eh_coeffs(sp.Integer(4), sp.Integer(0), z5, NS, ND, NV, "II", "I", gam=sp.gamma, one=one)
    A0g, A1g = eh_coeffs(sp.Integer(4), sp.Integer(0), z5, 0, 0, 0, "II", "I", gam=sp.gamma, one=one)
    m1_I = sp.expand(6 * (A1 - A1g))
    # CPR eq. (23) for a general shape function: 1/2 [ (1/6) Q1 nS - (2/3 Q1 - Q2) nD + (1/3 Q1 - Q2) nM ]
    Q1s, Q2s = sp.symbols("Q1 Q2", positive=True)
    cpr23_gen = sp.expand(6 * sp.Rational(1, 2) * (sp.Rational(1, 6) * Q1s * NS - (sp.Rational(2, 3) * Q1s - Q2s) * ND
                                                  + (sp.Rational(1, 3) * Q1s - Q2s) * NV))
    cpr23 = sp.expand(cpr23_gen.subs({Q1s: 2, Q2s: 1}))        # Litim: Q1 = 2, Q2 = 1 (units of k^2, k^0)
    A0b, A1b = eh_coeffs(sp.Integer(4), sp.Integer(0), z5, NS, ND, NV, "II", "II", gam=sp.gamma, one=one)
    m1_II = sp.expand(6 * (A1b - A1g))
    m0 = sp.expand(2 * (A0 - A0g))
    okm = (m1_I == NS - ND - NV) and (sp.expand(m1_I - cpr23) == 0) and (m1_II == NS + 2 * ND - 4 * NV) \
        and (m0 == NS - 4 * ND + 2 * NV)
    rc.add("M0c matter enters the Newton-coupling flow as N_S + 2 N_D - 4 N_V (type II) but "
           "N_S - N_D - N_V (type I, Litim cutoff); the cosmological-constant flow as N_S - 4 N_D + 2 N_V",
           "THEOREM", value={"type_II": str(m1_II), "type_I_Litim": str(m1_I), "A0": str(m0),
                             "CPR_eq23_with_Litim_Q1=2_Q2=1": str(cpr23),
                             "CPR_eq23_general_shape_function": str(cpr23_gen),
                             "fermion_coefficient_type_I_general_shape": str(cpr23_gen.coeff(ND)),
                             "vector_coefficient_type_I_general_shape": str(cpr23_gen.coeff(NV))},
           passed=bool(okm), hard=True,
           reference="arXiv:0805.2909 eqs. (21),(23)",
           detail="The fermion and vector contributions change between type I and type II (for the Litim "
                  "shape function the fermion term even changes SIGN): the dominant scheme ambiguity of the "
                  "matter sector.  The type-I fermion coefficient is -((2/3) Q1 - Q2) up to normalisation "
                  "and depends on the cutoff shape through the threshold integrals Q1, Q2; its sign is "
                  "computed here for the Litim shape only.  DEP (after Dona-Percacci arXiv:1209.3649, not "
                  "re-derived here) argue that fermions must be treated with type II.")

    # M0d closed-form fixed-point polynomials of the background closures (ported from the audit)
    x = sp.Symbol("x", positive=True)
    lam = (x - 1) / (2 * x)
    d4 = sp.Integer(4)
    polys = {}
    okd = True
    for grav in ("II", "I"):
        for mat in ("II", "I"):
            for clo in ("bg1L", "bgRG"):
                A0a, A1a = eh_coeffs(d4, lam, z5, NS, ND, NV, grav, mat, gam=sp.gamma, one=one)
                if clo == "bg1L":
                    al, a0 = A1a, A0a
                else:
                    A0b_, A1b_ = eh_coeffs(d4, lam, (1, 0, 0, 0, 0), NS, ND, NV, grav, mat, gam=sp.gamma, one=one)
                    al, a0 = A1a - 2 * (A1b_ - A1a), A0a - 2 * (A0b_ - A0a)
                P = sp.expand(sp.cancel(d4 * (x - 1) * al + 2 * x * a0))
                m1s = (NS + 2 * ND - 4 * NV) if mat == "II" else (NS - ND - NV)
                m0s = NS - 4 * ND + 2 * NV
                if grav == "II" and clo == "bg1L":
                    cf = 22 * x**2 + (12 - 2 * m1s - 3 * m0s) * x - (40 - 2 * m1s)
                    gcf = 2 * sp.pi / (sp.Rational(13, 3) * x + sp.Rational(10, 3) - m1s / 6)
                    txt = "22 x^2 + (12 - 2 m1 - 3 m0) x - (40 - 2 m1);  g = 2 pi/(13 x/3 + 10/3 - m1/6)"
                elif grav == "II":
                    cf = 38 * x**2 + (-14 - 2 * m1s - 3 * m0s) * x - (40 - 2 * m1s)
                    gcf = 2 * sp.pi / (sp.Rational(13, 2) * x + sp.Rational(10, 3) - m1s / 6)
                    txt = "38 x^2 - (14 + 2 m1 + 3 m0) x - (40 - 2 m1);  g = 2 pi/(13 x/2 + 10/3 - m1/6)"
                elif clo == "bgRG":
                    cf = 24 * x**3 - 59 * x**2 + (41 - m1s - sp.Rational(3, 2) * m0s) * x - (14 - m1s)
                    gcf = 12 * sp.pi / (24 * x**2 - 15 * x + 14 - m1s)
                    txt = "24 x^3 - 59 x^2 + (41 - m1 - 3 m0/2) x - (14 - m1);  g = 12 pi/(24 x^2 - 15 x + 14 - m1)"
                else:
                    cf = 18 * x**3 - 43 * x**2 + (36 - m1s - sp.Rational(3, 2) * m0s) * x - (14 - m1s)
                    gcf = 24 * sp.pi / (36 * x**2 - 20 * x + 28 - 2 * m1s)
                    txt = "18 x^3 - 43 x^2 + (36 - m1 - 3 m0/2) x - (14 - m1);  g = 24 pi/(36 x^2 - 20 x + 28 - 2 m1)"
                ratio = sp.cancel(P / cf)
                gdiff = sp.simplify(sp.cancel(-2 * sp.pi / al) - gcf)
                good = bool(isinstance(ratio, sp.Rational) and ratio != 0 and gdiff == 0)
                okd = okd and good
                key = "%s/%s/%s" % ("Ia" if grav == "I" else "II", mat, clo)
                polys[key] = {"polynomial_in_x=1/(1-2lam)": txt,
                              "m1": "N_S + 2 N_D - 4 N_V" if mat == "II" else "N_S - N_D - N_V",
                              "m0": "N_S - 4 N_D + 2 N_V", "engine/closed_form": str(ratio),
                              "g_formula_identical": bool(gdiff == 0), "identity_holds": good}
    # Standard-Model specialisations quoted in the audit: 11 x^2 + 98 x - 19 and 19 x^2 + 85 x - 19
    smsub = {NS: 4, ND: sp.Rational(45, 2), NV: 12}
    m1sm = (NS + 2 * ND - 4 * NV).subs(smsub)
    m0sm = (NS - 4 * ND + 2 * NV).subs(smsub)
    sm1L = sp.Poly(22 * x**2 + (12 - 2 * m1sm - 3 * m0sm) * x - (40 - 2 * m1sm), x)
    smRG = sp.Poly(38 * x**2 + (-14 - 2 * m1sm - 3 * m0sm) * x - (40 - 2 * m1sm), x)
    sm_ok = bool(sm1L == sp.Poly(2 * (11 * x**2 + 98 * x - 19), x) and smRG == sp.Poly(2 * (19 * x**2 + 85 * x - 19), x)
                 and m1sm == 1 and m0sm == -62)
    rc.add("M0d background closures (d=4): the fixed-point condition is an explicit polynomial in "
           "x = 1/(1-2 lam) whose constant term is -(40 - 2 m1) for type II gravity and -(14 - m1) for "
           "type Ia, m1 = N_S + 2 N_D - 4 N_V (type-II matter) or N_S - N_D - N_V (type-I matter); "
           "SM, type II: 11 x^2 + 98 x - 19 (one-loop), 19 x^2 + 85 x - 19 (RG-improved)", "THEOREM",
           value={"per_scheme": polys, "SM_m1": str(m1sm), "SM_m0": str(m0sm),
                  "SM_polynomials_match": sm_ok}, passed=bool(okd and sm_ok), hard=True,
           reference="closed forms derived independently in the audit (verify/A2/m4_bounds.py); here "
                     "obtained from the engine by exact symbolic arithmetic",
           detail="Consequences (elementary).  Type II gravity, m1 < 20: leading coefficient > 0 and constant "
                  "term < 0, so exactly one root x > 0, and g = 2 pi/(13 x/3 [or 13 x/2] + (20 - m1)/6) > 0: "
                  "exactly one fixed point with g* > 0, lam* < 1/2.  As m1 -> 20 from below with m0 very "
                  "negative (fermion direction) the root x -> 0+, i.e. lam* -> -infinity: the fixed point "
                  "runs away at the surface m1 = 20 (type II gravity) / m1 = 14 (type Ia).  With type-I "
                  "matter m1 = N_S - N_D - N_V DEcreases with N_D, so that surface is never reached in the "
                  "fermion direction.")
    return ok_all and okp and okm and okd and sm_ok


def _region_worker(task):
    """One scheme, one N_V: classify every (N_S, N_D) grid point.  Returns the map record
    together with this worker's numerical-event counters and CPU time."""
    scheme, NV, ns_list, nd_list = task
    # Vectorised scans evaluate the flows across poles on purpose; non-finite values are masked
    # AND counted (STATS), Newton failures are counted in polish().
    np.seterr(all="ignore")
    STATS.clear()
    t0 = time.time()
    c0 = time.process_time()
    if ns_list[0] != 0 or nd_list[0] != 0:
        raise ValueError("region grid must start at (N_S, N_D) = (0, 0): the lattice continuation "
                         "starts from the pure-gravity + vectors point")
    nS, nD = len(ns_list), len(nd_list)
    exist_any = np.zeros((nD, nS), dtype=bool)     # some FP with g>0, lam<1/2
    count = np.zeros((nD, nS), dtype=int)
    count_two = np.zeros((nD, nS), dtype=int)      # number of FPs with two relevant directions
    axis_census = {}                               # N_D = 0 row: every two-relevant FP [g, lam, theta_max]
    # the depFull closure has no fast complete enumerator: continuation only
    do_enum = SCHEMES[scheme][2] != "depFull"
    for i, ND in enumerate(nd_list if do_enum else []):
        for j, NS in enumerate(ns_list):
            fps = enumerate_fps(NS, ND, NV, scheme)
            count[i, j] = len(fps)
            exist_any[i, j] = len(fps) > 0
            for z in fps:
                th, _ = stability(z, NS, ND, NV, scheme)
                if all(t.real > 0 for t in th):
                    count_two[i, j] += 1
                    if i == 0:
                        axis_census.setdefault(NS, []).append(
                            [rnd(z[0], 5), rnd(z[1], 5), rnd(float(max(abs(t) for t in th)), 4)])
    exist_two = count_two > 0
    # ---- lattice continuation (BFS) of the pure-gravity fixed point over the grid
    conn = np.zeros((nD, nS), dtype=bool)
    tmax = np.full((nD, nS), np.nan)
    zmap = {}
    max_step_ratio = [1.0, None, None]     # largest ratio of theta_abs_max between a site and the neighbour it was continued from
    z00, ok = connected_fp(ns_list[0], nd_list[0], NV, scheme)
    if ok:
        th, _ = stability(z00, ns_list[0], nd_list[0], NV, scheme)
        ok = all(t.real > 0 for t in th)
    if ok:
        conn[0, 0] = True
        zmap[(0, 0)] = z00
        tmax[0, 0] = max(abs(t) for t in th)
        frontier = [(0, 0)]
        while frontier:
            nxt = []
            for (i, j) in frontier:
                for (a, b) in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
                    if 0 <= a < nD and 0 <= b < nS and not conn[a, b]:
                        z, ok2 = continue_fp(zmap[(i, j)], (ns_list[j], nd_list[i], NV),
                                             (ns_list[b], nd_list[a], NV), scheme)
                        if ok2:
                            th, _ = stability(z, ns_list[b], nd_list[a], NV, scheme)
                            if all(t.real > 0 for t in th):
                                conn[a, b] = True
                                zmap[(a, b)] = z
                                tmax[a, b] = max(abs(t) for t in th)
                                step_ratio = max(tmax[a, b] / tmax[i, j], tmax[i, j] / tmax[a, b])
                                if step_ratio > max_step_ratio[0]:
                                    max_step_ratio = [float(step_ratio), [ns_list[j], nd_list[i]], [ns_list[b], nd_list[a]]]
                                nxt.append((a, b))
                            else:
                                STATS["region:continued_point_rejected(not_two_relevant)"] += 1
            frontier = nxt
    else:
        STATS["region:no_start_point_at_(0,0,N_V)"] += 1

    # ---- axis paths (no lattice detours): N_D = 0 axis in N_S, then the N_S = 4 column in N_D
    def walk(z_start, pts):
        """sequential continuation along consecutive models; stops at the first failure or at the
        first point without two relevant directions.
        Returns ([[coordinate, g, lam, theta_max, z]], reason for stopping)."""
        prof = []
        z = z_start
        reason = "end of the grid reached (window edge)"
        for k in range(len(pts)):
            if k > 0:
                z, okw = continue_fp(z, pts[k - 1][1], pts[k][1], scheme)
                if not okw:
                    reason = ("continuation fails between %g and %g (fold, divergence or exit from the "
                              "search window)" % (pts[k - 1][0], pts[k][0]))
                    break
            th_, _ = stability(z, *pts[k][1], scheme)
            if not all(t.real > 0 for t in th_):
                reason = ("fixed point continues to %g but has fewer than two relevant directions there "
                          "(theta = %s)" % (pts[k][0], ", ".join("%.3g%+.3gi" % (t.real, t.imag) for t in th_)))
                break
            prof.append([pts[k][0], rnd(z[0], 5), rnd(z[1], 5), rnd(float(max(abs(t) for t in th_)), 4), z])
        return prof, reason

    axis_S, why_S = walk(z00, [(NS, (NS, 0.0, NV)) for NS in ns_list]) if ok else ([], "no start point")
    j4 = ns_list.index(4.0) if 4.0 in ns_list else None
    axis_D4, why_D4 = [], "N_S = 4 not reached on the axis"
    if j4 is not None and len(axis_S) > j4:
        axis_D4, why_D4 = walk(axis_S[j4][4], [(ND, (4.0, ND, NV)) for ND in nd_list])
    # compare lattice and axis-path fixed points on the N_D = 0 row
    n_same = 0
    first_diff = None
    for ent in axis_S:
        jj = ns_list.index(ent[0])
        if conn[0, jj]:
            zl = zmap[(0, jj)]
            same = abs(zl[0] - ent[4][0]) < 1e-6 * max(1.0, abs(zl[0])) and abs(zl[1] - ent[4][1]) < 1e-6
            n_same += int(same)
            if not same and first_diff is None:
                first_diff = ent[0]

    def rle(row):
        """run-length encoding of one map row: tokens 'n*c' = n consecutive characters c"""
        toks = []
        prev, n_ = None, 0
        for ch in row:
            if ch == prev:
                n_ += 1
            else:
                if prev is not None:
                    toks.append("%d*%s" % (n_, prev))
                prev, n_ = ch, 1
        if prev is not None:
            toks.append("%d*%s" % (n_, prev))
        return " ".join(toks)

    rows = lambda M: [rle("".join("#" if v else "." for v in M[i])) for i in range(nD - 1, -1, -1)]

    def decade_rows():
        out_ = []
        for i in range(nD - 1, -1, -1):
            out_.append(rle("".join("." if not conn[i, j] else str(int(min(9, max(0, math.floor(math.log10(tmax[i, j]))))))
                                    for j in range(nS))))
        return out_

    def site(i, j):
        if i is None or j is None or not conn[i, j]:
            return None
        z = zmap[(i, j)]
        return {"N_S": ns_list[j], "N_D": nd_list[i], "g_star": rnd(z[0], 5), "lam_star": rnd(z[1], 5),
                "theta_abs_max": rnd(float(tmax[i, j]), 5)}

    def last_idx(mask):
        idx = [k for k, m in enumerate(mask) if m]
        return idx[-1] if idx else None

    iS0 = last_idx(conn[:, 0])
    jD0 = last_idx(conn[0, :])
    iS4 = last_idx(conn[:, j4]) if j4 is not None else None
    census = {}
    for T in THETA_CENSUS_THRESHOLDS:
        tame = conn & (tmax <= T)
        jt = last_idx(tame[0, :])
        census["theta_abs_max<=%g" % T] = {"n_sites": int(tame.sum()),
                                           "max_N_S_at_N_D=0": ns_list[jt] if jt is not None else None}
    prof_S4 = None
    if j4 is not None:
        prof_S4 = [[nd_list[i], rnd(zmap[(i, j4)][0], 5), rnd(zmap[(i, j4)][1], 5), rnd(float(tmax[i, j4]), 4)]
                   for i in range(nD) if conn[i, j4]]
    prof_D0 = [[ns_list[j], rnd(zmap[(0, j)][0], 5), rnd(zmap[(0, j)][1], 5), rnd(float(tmax[0, j]), 4)]
               for j in range(nS) if conn[0, j]]
    coexist_axis = sorted(NS for NS, v in axis_census.items() if len(v) > 1)
    return {
        "scheme": scheme, "N_V": NV,
        "N_S_axis": [ns_list[0], ns_list[-1], ns_list[1] - ns_list[0]],
        "N_D_axis": [nd_list[0], nd_list[-1], nd_list[1] - nd_list[0]],
        "n_points": int(nS * nD),
        "enumeration_done": bool(do_enum),
        "n_exist_any_fp_g_positive": int(exist_any.sum()) if do_enum else None,
        "n_exist_two_relevant": int(exist_two.sum()) if do_enum else None,
        "n_sites_with_two_or_more_two_relevant_fps": int((count_two > 1).sum()) if do_enum else None,
        "n_connected_to_pure_gravity": int(conn.sum()),
        "max_fp_count_at_a_point": int(count.max()) if do_enum else None,
        "connected_max_N_D_at_N_S=0": nd_list[iS0] if iS0 is not None else None,
        "connected_max_N_S_at_N_D=0": ns_list[jD0] if jD0 is not None else None,
        "connected_max_N_D_at_N_S=4": (nd_list[iS4] if iS4 is not None else None),
        "boundary_site_N_S_direction_at_N_D=0": site(0, jD0),
        "boundary_site_N_D_direction_at_N_S=0": site(iS0, 0),
        "boundary_site_N_D_direction_at_N_S=4": site(iS4, j4),
        "connected_all_points": bool(conn.all()),
        "connected_theta_abs_max_overall": rnd(float(np.nanmax(tmax)), 5) if conn.any() else None,
        "connected_g_star_max_overall": rnd(max(z[0] for z in zmap.values()), 5) if zmap else None,
        "connected_census_by_theta_abs_max": census,
        "largest_theta_abs_max_ratio_in_one_lattice_step_[ratio,from_(N_S,N_D),to_(N_S,N_D)]":
            [rnd(max_step_ratio[0], 4), max_step_ratio[1], max_step_ratio[2]],
        "axis_path_N_D=0": {
            "definition": "sequential continuation pure gravity -> N_V vectors -> N_S scalars at N_D = 0 "
                          "(no lattice detour), two relevant directions required at every grid point",
            "max_N_S": axis_S[-1][0] if axis_S else None,
            "why_it_ends": why_S,
            "last_point_[N_S,g,lam,theta_abs_max]": axis_S[-1][:4] if axis_S else None,
            "profile_[N_S,g,lam,theta_abs_max]": [e[:4] for e in axis_S],
            "n_points_where_lattice_and_axis_fixed_points_coincide": n_same,
            "first_N_S_where_they_differ": first_diff},
        "axis_path_N_S=4": {
            "definition": "the N_D = 0 axis path up to N_S = 4, then N_D Dirac fermions (DEP's order)",
            "max_N_D": axis_D4[-1][0] if axis_D4 else None,
            "why_it_ends": why_D4,
            "last_point_[N_D,g,lam,theta_abs_max]": axis_D4[-1][:4] if axis_D4 else None},
        "two_relevant_fps_on_N_D=0_axis_where_more_than_one": (
            {("%g" % NS): axis_census[NS] for NS in coexist_axis} if do_enum else None),
        "n_connected_but_missed_by_enumeration": int((conn & ~exist_two).sum()) if do_enum else None,
        "n_two_relevant_but_not_connected": int((exist_two & ~conn).sum()) if do_enum else None,
        "map_rows_encoding": "each row is run-length encoded from N_S = first to last: token 'n*c' means n "
                             "consecutive sites with character c; '#' = yes, '.' = no; in the theta map a digit d "
                             "means floor(log10(theta_abs_max)) = d at a connected site; first row = largest N_D",
        "map_connected_rows_top_is_max_N_D": rows(conn),
        "map_two_relevant_rows_top_is_max_N_D": rows(exist_two) if do_enum else None,
        "map_connected_floor_log10_theta_abs_max_rows_top_is_max_N_D": decade_rows(),
        "profile_N_S=4_[N_D,g*,lam*,theta_abs_max]": prof_S4,
        "profile_N_D=0_[N_S,g*,lam*,theta_abs_max]": prof_D0,
        "numerical_event_counters": dict(STATS),
        "seconds": round(time.time() - t0, 2),
        "cpu_seconds": round(time.process_time() - c0, 2),
    }


AXIS_SCHEMES = ["II/II/bg1L", "II/II/bgRG", "Ia/II/bg1L", "Ia/II/bgRG", "Ia/I/bgRG", "II/I/bgRG",
                "II/II/dep1L", "Ia/II/dep1L", "II/II/depFull", "Ia/II/depFull"]
AXIS_NS_MAX = 130            # N_D = 0 axis: N_S = 0, 1, ..., AXIS_NS_MAX
AXIS_ND_MAX = 60.0           # N_S = 4 column: N_D = 0, 0.5, ..., AXIS_ND_MAX
AXIS_ND_STEP = 0.5
# Values established by the independent audit (verify/A2: m4_bounds.py, m4_dep.py, m4_dep2.py,
# m4_dep3.py) for N_V = 12, N_D = 0: (end of the pure-gravity sheet, last N_S with any two-relevant
# fixed point).  Used ONLY as the reference of soft check M1k; all quoted numbers are recomputed.
AUDIT_SHEET_ENDS = {"II/II/dep1L": (7, 10), "Ia/II/dep1L": (16, 28), "II/II/depFull": (6, 6),
                    "Ia/II/depFull": (17, 17), "II/II/bg1L": (65, 65)}


def _axis_worker(task):
    """Sheet structure along the two coordinate axes quoted in claim M-4 (same ranges in every
    mode): the N_D = 0 axis in N_S and the N_S = 4 column in N_D.  For every site: ALL two-relevant
    fixed points with g > 0, lam < 1/2 returned by the enumerator, and the sequential continuation
    ('axis path') of the pure-gravity fixed point.  The pure-gravity SHEET is the set of fixed points
    on the axis path; any other two-relevant fixed point belongs to another sheet."""
    scheme, NV = task
    np.seterr(all="ignore")
    STATS.clear()
    c0 = time.process_time()

    def two_relevant(model):
        out_ = []
        for z in enumerate_fps(*model, scheme):
            th, _ = stability(z, *model, scheme)
            if all(t.real > 0 for t in th):
                out_.append([z[0], z[1], float(max(abs(t) for t in th)), float(min(t.real for t in th))])
        return out_

    def walk(z, pts):
        prof = []
        why = "end of the scanned range reached"
        for k in range(len(pts)):
            if k > 0:
                z, okw = continue_fp(z, pts[k - 1][1], pts[k][1], scheme)
                if not okw:
                    why = ("continuation fails between %g and %g (fold, divergence or exit from the search "
                           "window)" % (pts[k - 1][0], pts[k][0]))
                    break
            th, _ = stability(z, *pts[k][1], scheme)
            if not all(t.real > 0 for t in th):
                why = ("fixed point continues to %g but has fewer than two relevant directions there "
                       "(theta = %s)" % (pts[k][0], ", ".join("%.3g%+.3gi" % (t.real, t.imag) for t in th)))
                break
            prof.append([pts[k][0], z[0], z[1], float(max(abs(t) for t in th)), float(min(t.real for t in th)), z])
        return prof, why

    def same(p_, f):
        return abs(p_[0] - f[0]) < 1e-6 * max(1.0, abs(f[0])) and abs(p_[1] - f[1]) < 1e-6

    def analyse(pts, z_start):
        prof, why = walk(z_start, pts) if z_start is not None else ([], "no start point")
        census = {c: two_relevant(m) for c, m in pts}
        coords = [c for c, _ in pts]
        nonempty = [c for c in coords if census[c]]
        contiguous_end = None
        for c in coords:
            if not census[c]:
                break
            contiguous_end = c
        axis_end = prof[-1][0] if prof else None
        missing = sum(1 for e in prof if not any(same((e[1], e[2]), f) for f in census[e[0]]))
        on_path = {e[0]: (e[1], e[2]) for e in prof}
        other = []          # two-relevant fixed points NOT on the axis path: [coord, g, lam, theta_max, min Re theta]
        for c in coords:
            for f in census[c]:
                p_ = on_path.get(c)
                if p_ is None or not same(p_, f):
                    other.append([c] + f)
        beyond = [o for o in other if axis_end is not None and contiguous_end is not None
                  and axis_end < o[0] <= contiguous_end]
        return {
            "range_[first,last,step]": [coords[0], coords[-1], coords[1] - coords[0]],
            "pure_gravity_sheet_last_coordinate": axis_end,
            "pure_gravity_sheet_ends_because": why,
            "pure_gravity_sheet_reaches_end_of_range": bool(axis_end == coords[-1]),
            "pure_gravity_sheet_last_point_[coord,g*,lam*,theta_abs_max,min_Re_theta]":
                rnd(prof[-1][:5], 5) if prof else None,
            "pure_gravity_sheet_theta_abs_max_range":
                rnd([min(e[3] for e in prof), max(e[3] for e in prof)], 5) if prof else None,
            "pure_gravity_sheet_g_star_range":
                rnd([min(e[1] for e in prof), max(e[1] for e in prof)], 5) if prof else None,
            "last_coordinate_with_any_two_relevant_fp_(contiguous_from_0)": contiguous_end,
            "coordinates_with_a_two_relevant_fp_after_a_gap":
                [c for c in nonempty if contiguous_end is not None and c > contiguous_end],
            "n_axis_path_points_missing_from_the_enumeration": missing,
            "n_two_relevant_fps_not_on_the_pure_gravity_sheet": len(other),
            "other_sheet_beyond_the_end_of_the_pure_gravity_sheet": {
                "n_sites": len({o[0] for o in beyond}),
                "coordinates": sorted({o[0] for o in beyond}),
                "theta_abs_max_range": rnd([min(o[3] for o in beyond), max(o[3] for o in beyond)], 5) if beyond else None,
                "g_star_range": rnd([min(o[1] for o in beyond), max(o[1] for o in beyond)], 5) if beyond else None,
                "points_[coord,g*,lam*,theta_abs_max,min_Re_theta]": rnd(beyond, 5)},
            "coexisting_two_relevant_fps_within_the_pure_gravity_range_[coord,g*,lam*,theta_abs_max,min_Re_theta]":
                rnd([o for o in other if axis_end is not None and o[0] <= axis_end], 5),
            "pure_gravity_sheet_profile_[coord,g*,lam*,theta_abs_max,min_Re_theta]": [rnd(e[:5], 5) for e in prof],
        }, prof

    z00, ok = connected_fp(0.0, 0.0, NV, scheme)
    pts_S = [(float(n_), (float(n_), 0.0, NV)) for n_ in range(0, AXIS_NS_MAX + 1)]
    resS, profS = analyse(pts_S, z00 if ok else None)
    z4 = profS[4][5] if len(profS) > 4 else None
    nd_vals = [float(v) for v in np.arange(0.0, AXIS_ND_MAX + 1e-9, AXIS_ND_STEP)]
    pts_D = [(nd_, (4.0, nd_, NV)) for nd_ in nd_vals]
    resD, _ = analyse(pts_D, z4)
    return {"scheme": scheme, "N_V": NV, "enumerator_complete": bool(SCHEMES[scheme][2] != "depFull"),
            "N_D=0 axis (coordinate N_S)": resS, "N_S=4 column (coordinate N_D)": resD,
            "numerical_event_counters": dict(STATS), "cpu_seconds": round(time.process_time() - c0, 2)}


def module_M(rc: Receipt, mode: str, workers: int) -> dict:
    print("\n=== MODULE M : matter back-reaction at the D = 4 fixed point ===", flush=True)
    out = {}
    symbolic_engine_checks(rc)

    # ---- M1a pure gravity benchmarks (CPR Table II)
    cmp_ = {}
    ok = True
    pure = {}
    trunc_only = []
    for scheme, (pl, pg, pr, pi_) in CPR_TABLE_II.items():
        fps = enumerate_fps(0.0, 0.0, 0.0, scheme)
        recs = [describe_fp(z, 0.0, 0.0, 0.0, scheme) for z in fps]
        two = [r for r in recs if r["n_relevant"] == 2]
        pure[scheme] = recs
        if len(two) != 1:
            ok = False
            cmp_[scheme] = {"error": f"{len(two)} fixed points with two relevant directions"}
            continue
        r = two[0]
        m = (r["lam"], r["g"], r["theta"][0].real, abs(r["theta"][0].imag))
        kinds = [pub_match_kind(a, b, dec) for a, b, dec in zip(m, (pl, pg, pr, pi_), (4, 4, 3, 3))]
        good = all(k != "no" for k in kinds)
        for nm, k, a, b in zip(("lam", "G", "theta'", "theta''"), kinds, m, (pl, pg, pr, pi_)):
            if k == "trunc":
                trunc_only.append("%s %s: %.5f vs printed %s" % (scheme, nm, a, b))
        cmp_[scheme] = {"published": [pl, pg, pr, pi_], "mine": rnd(list(m), 7), "match": good,
                        "match_kind_each": kinds, "n_fixed_points_g>0": len(recs)}
        ok = ok and good
    out["pure_gravity_all_fps"] = {k: rnd(v, 8) for k, v in pure.items()}
    out["CPR_table_II"] = {"comparison": cmp_, "entries_matching_only_under_truncation": trunc_only}
    rc.add("M1a pure-gravity fixed points reproduce Codello-Percacci-Rahmede Table II "
           "(type Ia, Ia one-loop, II, II one-loop): 16 numbers", "NUMERICAL",
           value={"comparison": cmp_, "entries_matching_only_under_truncation": trunc_only},
           tolerance="< 1 unit of the last printed digit (4 / 3 decimals); 'round' or 'trunc' recorded per entry",
           passed=ok, hard=True, reference="arXiv:0805.2909 Table II",
           detail="Pure-gravity numbers of each scheme; Ia/II/bgRG is also the existing lab's "
                  "(g*, lam*) = (0.707, 0.193).")

    # ---- M1b DEP Table I and III, with an explicit whitelist of the two known deviations
    dep_cmp = {}
    okd = True
    n_num = 0
    n_match = 0
    deviating = {}
    for label, table, model, decs in (("Table I (no matter)", DEP_TABLE_I, PURE, 3),
                                      ("Table III (SM)", DEP_TABLE_III, SM, 3)):
        dep_cmp[label] = {}
        for scheme, pubv in table.items():
            z, okc = connected_fp(*model, scheme)
            if not okc:
                dep_cmp[label][scheme] = {"error": "continuation from pure gravity failed"}
                okd = False
                continue
            r = describe_fp(z, *model, scheme)
            th = sorted([t.real for t in r["theta"]], reverse=True)
            mine = [r["lam"], r["g"], th[0], th[1]] + r["eta_h_c_S_D_V"][: len(pubv) - 4]
            flags = [pub_match_trunc(a, b, decs) for a, b in zip(mine, pubv)]
            n_num += len(flags)
            n_match += sum(flags)
            for nm, fl, a in zip(DEP_ENTRY_NAMES, flags, mine):
                if not fl:
                    deviating[(label, scheme, nm)] = a
            dep_cmp[label][scheme] = {"published": list(pubv), "mine": rnd(mine, 6),
                                      "match_each": flags,
                                      "max_abs_dev": rnd(max(abs(a - b) for a, b in zip(mine, pubv)), 3),
                                      "theta_imag_parts": rnd([t.imag for t in r["theta"]], 3)}
    unexpected = {" | ".join(k): rnd(v, 6) for k, v in deviating.items() if k not in DEP_KNOWN_DEVIATIONS}
    known_seen = {" | ".join(k): {"mine": rnd(v, 6), "expected_from_formulas": DEP_KNOWN_DEVIATIONS[k],
                                  "reproduced": bool(abs(v - DEP_KNOWN_DEVIATIONS[k]) < 5e-4)}
                  for k, v in deviating.items() if k in DEP_KNOWN_DEVIATIONS}
    okd = bool(okd and not unexpected and all(v["reproduced"] for v in known_seen.values())
               and n_num == 54)
    out["DEP_tables_I_III"] = dep_cmp
    out["DEP_tables_I_III_summary"] = {"n_numbers": n_num, "n_matching": n_match,
                                       "known_deviations_seen": known_seen, "unexpected_deviations": unexpected}
    rc.add("M1b faithful implementation of DEP eqs. (21)-(34) reproduces their Tables I and III "
           f"({n_match} of {n_num} printed numbers at printed precision; deviations must be exactly the "
           "two whitelisted entries)", "NUMERICAL",
           value={"summary": out["DEP_tables_I_III_summary"], "tables": dep_cmp},
           tolerance="agreement to < 1 unit of the 3rd printed decimal (the paper truncates); the only "
                     "tolerated deviations are theta_2 = 1.9514 vs printed 1.954 (Table I, 1L-II) and "
                     "2.1794 vs printed 2.178 (Table III, 1L-Ia); any other deviating entry fails",
           passed=okd, hard=True, reference="arXiv:1311.2898 Tables I, III")

    # ---- M1c DEP Table IV
    t4 = {}
    ok4 = True
    for name, ((NS, ND, NV), pubv) in DEP_TABLE_IV.items():
        scheme = "II/II/dep1L"
        z, okc = connected_fp(NS, ND, NV, scheme)
        allf = [describe_fp(w, NS, ND, NV, scheme) for w in enumerate_fps(NS, ND, NV, scheme)]
        two = [f for f in allf if f["n_relevant"] == 2]
        if pubv is None:
            good = (not okc) and len(two) == 0
            t4[name] = {"published": "no viable fixed point", "connected_fp_found": bool(okc),
                        "n_fps_g>0": len(allf), "n_fps_two_relevant": len(two),
                        "all_fps_[g,lam,theta]": [[rnd(f["g"], 5), rnd(f["lam"], 5), rnd(f["theta"], 4)]
                                                  for f in allf], "match": good}
        else:
            if not okc:
                t4[name] = {"error": "continuation failed"}
                ok4 = False
                continue
            r = describe_fp(z, NS, ND, NV, scheme)
            th = sorted([t.real for t in r["theta"]], reverse=True)
            mine = [r["g"], r["lam"], th[0], th[1], r["eta_h_c_S_D_V"][0]]
            good = all(pub_match_trunc(a, b, 2) for a, b in zip(mine, pubv))
            t4[name] = {"published": list(pubv), "mine": rnd(mine, 5), "match": good}
        ok4 = ok4 and good
    out["DEP_table_IV"] = t4
    rc.add("M1c DEP Table IV (specific matter models, '1L-II'): 5 models with a fixed point "
           "reproduced, MSSM / SU(5) / SO(10) have no viable one", "NUMERICAL", value=t4,
           tolerance="2 decimals", passed=ok4, hard=True, reference="arXiv:1311.2898 Table IV")

    # ---- M1d large-N_V asymptotics (DEP Table II): G->0, lam->3/8, theta->(4,2), eta_h->9/10
    asym = {}
    for NVbig in (1e3, 1e4, 1e5, 1e6):
        fps = enumerate_fps(0.0, 0.0, NVbig, "II/II/dep1L")
        two = [describe_fp(z, 0.0, 0.0, NVbig, "II/II/dep1L") for z in fps]
        two = [f for f in two if f["n_relevant"] == 2]
        if two:
            f = two[0]
            asym[f"N_V={NVbig:g}"] = {"g": rnd(f["g"], 5), "lam": rnd(f["lam"], 6),
                                      "theta": rnd(sorted([t.real for t in f["theta"]], reverse=True), 5),
                                      "eta_h": rnd(f["eta_h_c_S_D_V"][0], 5),
                                      "eta_c": rnd(f["eta_h_c_S_D_V"][1], 5),
                                      "eta_V": rnd(f["eta_h_c_S_D_V"][4], 5)}
    last = asym.get("N_V=1e+06")
    oka = bool(last and abs(last["lam"] - 0.375) < 2e-3 and abs(last["theta"][0] - 4) < 2e-2
               and abs(last["theta"][1] - 2) < 2e-2 and abs(last["eta_h"] - 0.9) < 2e-2 and last["g"] < 1e-3)
    out["DEP_large_NV"] = asym
    rc.add("M1d large-N_V limit approaches DEP Table II (G*->0, lam*->3/8, theta->(4,2), eta_h->9/10)",
           "NUMERICAL", value=asym, tolerance="2e-2 at N_V = 1e6", passed=oka, hard=True,
           reference="arXiv:1311.2898 Table II")

    # ---- M1e Eichhorn-Versteegen single-metric flow, SM
    ev_fps = [describe_fp(z, *SM, EV_SCHEME) for z in enumerate_fps(*SM, EV_SCHEME)]
    ev_two = [f for f in ev_fps if f["n_relevant"] == 2]
    okev = len(ev_two) >= 1 and any(pub_match(f["g"], 2.73, 2) and pub_match(f["lam"], -3.76, 2) for f in ev_two)
    out["EV_SM_fps"] = rnd(ev_fps, 6)
    rc.add("M1e Eichhorn-Versteegen eqs. (4.8)-(4.9) with SM matter: (G*, Lambda*) = (2.73, -3.76)",
           "NUMERICAL", value=[[rnd(f["g"], 5), rnd(f["lam"], 5), rnd(f["theta"], 4)] for f in ev_fps],
           tolerance="2 decimals", passed=okev, hard=True, reference="arXiv:1709.07252 eq. (4.10)")

    # ---- M1f cross-validation of the enumeration methods
    xval = {}
    okx = True
    probes = [PURE, SM, SM_NU, (10.0, 5.0, 12.0), (40.0, 5.0, 12.0), (7.5, 0.0, 12.0)]
    prng = np.random.default_rng(SEED + 3)
    n_rand_probe = {"quick": 2, "standard": 12, "full": 60}[mode]
    probes += [(float(round(prng.uniform(0, 70), 1)), float(round(prng.uniform(0, 40), 1)), 12.0)
               for _ in range(n_rand_probe)]
    n_same_sets = 0
    for scheme in ("Ia/II/bgRG", "II/II/bgRG", "II/II/dep1L", "Ia/II/dep1L"):
        for model in probes:
            a = enumerate_fps(*model, scheme)
            b = scan2d(*model, scheme, nx=420, ng=420)
            same = (len(a) == len(b)) and all(
                abs(p[0] - q[0]) < 1e-6 * max(1, abs(p[0])) and abs(p[1] - q[1]) < 1e-6 * max(1, abs(p[1]))
                for p, q in zip(a, b))
            n_same_sets += int(same)
            xval[f"{scheme} {model}"] = {"n_1d": len(a), "n_2d": len(b), "same": bool(same)}
            # the 2D scan has a finite window; it may only MISS roots, never add ones
            subset = all(any(abs(p[0] - q[0]) < 1e-6 * max(1, abs(p[0])) and
                             abs(p[1] - q[1]) < 1e-6 * max(1, abs(p[1])) for p in a) for q in b)
            okx = okx and subset
    out["enumeration_cross_validation"] = xval
    rc.add("M1f every fixed point found by the independent 2D sign-scan is also returned by the "
           "exact-cubic (background closures) / resultant (DEP 1L closure) enumerations "
           f"({n_same_sets} of {len(xval)} probes give identical sets)", "NUMERICAL",
           value=xval, passed=okx, hard=True,
           detail="'same' = identical sets; the 2D scan covers g in [3e-3, 3e3], lam in [-158, 0.4984] and "
                  "may itself miss roots (e.g. nearly degenerate pairs), so only inclusion is asserted.")

    # ---- M1g benchmark models in every scheme (continuation is run for EVERY scheme, EV included)
    models = {"pure gravity": PURE, "SM (4, 45/2, 12)": SM, "SM + 3 nu_R (4, 24, 12)": SM_NU}
    bench = {}
    for mname, model in models.items():
        bench[mname] = {}
        for scheme in SCHEMES:
            allf = [describe_fp(z, *model, scheme) for z in enumerate_fps(*model, scheme)]
            z, okc = connected_fp(*model, scheme)
            conn = describe_fp(z, *model, scheme) if okc else None
            if conn is not None and conn["n_relevant"] != 2:
                conn = None
            bench[mname][scheme] = {
                "connected_to_pure_gravity_fp": rnd(conn, 7) if conn else None,
                "n_all_fps_g>0_lam<1/2": len(allf),
                "all_fps_[g,lam,n_rel]": [[rnd(f["g"], 6), rnd(f["lam"], 6), f["n_relevant"]] for f in allf],
            }
    out["benchmarks"] = bench

    def spread(mname, key, schemes):
        vals = [bench[mname][s]["connected_to_pure_gravity_fp"][key] for s in schemes
                if bench[mname][s]["connected_to_pure_gravity_fp"]]
        return [min(vals), max(vals)] if vals else None

    def th_re(t):
        return t["re"] if isinstance(t, dict) else t.real

    def th_im(t):
        return t["im"] if isinstance(t, dict) else t.imag

    typeII = [s for s in SCHEMES if SCHEMES[s][1] == "II"]
    typeI = [s for s in SCHEMES if SCHEMES[s][1] == "I"]
    summ = {}
    for mname in models:
        ent = {}
        for label, sl in (("type-II matter schemes", typeII), ("type-I matter schemes", typeI)):
            have = [s for s in sl if bench[mname][s]["connected_to_pure_gravity_fp"]]
            cfp = lambda s: bench[mname][s]["connected_to_pure_gravity_fp"]
            ent[label] = {
                "n_schemes": len(sl), "n_with_connected_fp": len(have),
                "schemes_without_connected_fp": [s for s in sl if s not in have],
                "g_star_range": rnd(spread(mname, "g", sl), 5),
                "lam_star_range": rnd(spread(mname, "lam", sl), 5),
                "pole_distance_range": rnd(spread(mname, "pole_distance_1_minus_2lam", sl), 5),
                "n_relevant_set": sorted({cfp(s)["n_relevant"] for s in have}),
                "theta_1_range": rnd([min(max(th_re(t) for t in cfp(s)["theta"]) for s in have),
                                      max(max(th_re(t) for t in cfp(s)["theta"]) for s in have)], 5) if have else None,
                "theta_2_range": rnd([min(min(th_re(t) for t in cfp(s)["theta"]) for s in have),
                                      max(min(th_re(t) for t in cfp(s)["theta"]) for s in have)], 5) if have else None,
                "theta_complex_in": [s for s in have if any(abs(th_im(t)) > 1e-6 for t in cfp(s)["theta"])],
            }
        summ[mname] = ent
    out["benchmark_spread"] = summ
    sm_ok = all(bench[m_][s]["connected_to_pure_gravity_fp"] is not None
                for m_ in ("SM (4, 45/2, 12)", "SM + 3 nu_R (4, 24, 12)") for s in SCHEMES)
    scheme_axes = {
        "n_scheme_variants": len(SCHEMES),
        "what_varies": "gravity cutoff type {Ia, II} x matter cutoff type {I, II} x closure {bg1L, bgRG, dep1L, "
                       "depFull}, plus the Eichhorn-Versteegen single-metric flow",
        "what_is_shared_by_all": "the Einstein-Hilbert truncation, the Litim shape function, free minimally "
                                 "coupled matter with abelian vectors, and the SAME matter heat-kernel "
                                 "coefficients (N_S + 2 N_D - 4 N_V, N_S - 4 N_D + 2 N_V for type II)",
        "not_independent": [
            "bg1L vs bgRG: same equations, eta_N dropped or kept on the right-hand side",
            "dep1L vs depFull: same DEP anomalous dimensions, leading order vs resummed",
            "the four DEP-closure variants share one transcription of DEP eqs. (23)-(34)",
            "EV17: single-metric approximation of the same truncation in another gauge, type-II matter",
            "all nine type-II-matter variants contain the matter content only through m1 and m0"],
        "conclusion": "11 variants of ONE truncation, not 11 independent confirmations",
    }
    out["scheme_independence"] = scheme_axes
    rc.add("M1g Einstein-Hilbert truncation: for the Standard Model AND for SM + 3 nu_R a fixed point with "
           "g*>0, lam*<1/2 and two relevant directions is reached by continuation from the pure-gravity "
           "fixed point in every scheme variant (EV flow included; values quoted as a spread)",
           "NUMERICAL", value={"spread": summ, "scheme_variants": scheme_axes}, passed=bool(sm_ok),
           hard=True,
           detail="Schemes = {gravity type Ia | II} x {matter type I | II} x {one-loop | RG-improved "
                  "background approximation | DEP anomalous dimensions 1L/full} + Eichhorn-Versteegen. "
                  "With type-II matter the SM drives lam* strongly NEGATIVE (away from the pole at 1/2). "
                  "These are variants of one truncation and are NOT independent confirmations.")

    # ---- M1g' path (in)dependence of the continuation to the Standard-Model point; profile of the
    #      straight-line path (number of relevant directions at every sampled point)
    n_tau = {"quick": 21, "standard": 41, "full": 201}[mode]
    taus = np.linspace(0.0, 1.0, n_tau)
    path = {}
    ok_path = True
    ok_two_along = True
    for scheme in SCHEMES:
        mat = SCHEMES[scheme][1]
        z0 = _pure_fp(scheme)
        zA, okA = connected_fp(*SM, scheme)
        zB, okB = continue_fp(z0, PURE, SM, scheme)
        zC, okC = continue_fp(z0, PURE, (0.0, SM[1], 0.0), scheme)
        stopC = None
        if not okC:
            stopC = "fermion leg"
        if okC:
            zC, okC = continue_fp(zC, (0.0, SM[1], 0.0), (SM[0], SM[1], 0.0), scheme)
            stopC = None if okC else "scalar leg"
        if okC:
            zC, okC = continue_fp(zC, (SM[0], SM[1], 0.0), SM, scheme)
            stopC = None if okC else "vector leg"
        same = bool(okA and okB and abs(zA[0] - zB[0]) < 1e-6 * max(1, zA[0]) and abs(zA[1] - zB[1]) < 1e-6 * max(1, abs(zA[1])))
        ok_path = ok_path and same
        # profile along the straight line tau * SM
        z = z0
        prof = []
        okp = True
        for k_, tau in enumerate(taus):
            model = tuple(float(tau) * v for v in SM)
            if k_ > 0:
                z, okp = continue_fp(z, tuple(float(taus[k_ - 1]) * v for v in SM), model, scheme)
                if not okp:
                    break
            th, _ = stability(z, *model, scheme)
            prof.append((float(tau), z[0], z[1], int(sum(1 for t in th if t.real > 0)),
                         float(max(abs(t.imag) for t in th)), float(max(abs(t) for t in th))))
        two_all = bool(okp and len(prof) == n_tau and all(p[3] == 2 for p in prof))
        ok_two_along = ok_two_along and two_all
        real_from = None
        for p in prof:
            if p[4] > 1e-6:
                real_from = None
            elif real_from is None:
                real_from = p[0]
        steep = max((abs(math.log(prof[k_ + 1][1] / prof[k_][1])), 0.5 * (prof[k_ + 1][0] + prof[k_][0]))
                    for k_ in range(len(prof) - 1)) if len(prof) > 1 else (None, None)
        # the fermions-first path: where would the divergence surface be crossed (background closures)?
        thr = {"II": 20.0, "I": 14.0}.get(SCHEMES[scheme][0])
        nd_cross = (thr / 2.0 if (mat == "II" and thr is not None
                                  and SCHEMES[scheme][2] in ("bg1L", "bgRG")) else None)
        path[scheme] = {
            "vectors -> scalars -> fermions (DEP order)": rnd(list(zA), 6) if okA else None,
            "straight line": rnd(list(zB), 6) if okB else None,
            "fermions -> scalars -> vectors": (rnd(list(zC), 6) if okC else
                                               "fails on the %s: the fixed point leaves the search window "
                                               "(g* -> large, lam* -> -large) before the vectors are added"
                                               % stopC),
            "DEP order and straight line agree": same,
            "straight_line_profile": {
                "n_samples": n_tau, "n_reached": len(prof),
                "two_relevant_at_every_sample": two_all,
                "min_n_relevant": min(p[3] for p in prof) if prof else None,
                "exponents_real_for_tau>=": real_from,
                "largest_step_in_ln_g_between_samples_[step,tau]": rnd(list(steep), 4),
                "theta_abs_max_along_path": rnd(max(p[5] for p in prof), 5) if prof else None},
            "fermions_first_m1_threshold_reached_at_N_D (background closures, N_S = N_V = 0)": nd_cross,
        }
    out["SM_path_check"] = path
    rc.add("M1g' the Standard-Model fixed point is the same along the DEP path and along the straight "
           "line from pure gravity in every scheme (a path that adds the 22.5 Dirac fermions BEFORE the "
           "12 vectors fails for type-II matter)", "NUMERICAL",
           value={k: {kk: vv for kk, vv in v.items() if kk != "straight_line_profile"} for k, v in path.items()},
           passed=bool(ok_path), hard=True,
           detail="'Connected to the pure-gravity fixed point' therefore means: reached along the stated "
                  "paths; for the background closures with type-II matter this is the side m1 = N_S + 2 N_D - "
                  "4 N_V < 20 (type II gravity) / < 14 (type Ia) of the surface where lam* -> -infinity "
                  "(check M0d); fermions alone cross it at N_D = 10 / 7.  It does NOT mean 'reachable along "
                  "every path'.")
    rc.add(f"M1g'' two relevant directions at every one of {n_tau} sampled points of the straight-line path "
           "pure gravity -> Standard Model, in every scheme", "NUMERICAL",
           value={k: v["straight_line_profile"] for k, v in path.items()}, passed=bool(ok_two_along),
           hard=True,
           detail="No fold and no change of the number of relevant directions on the sampled path "
                  "(Einstein-Hilbert truncation only; cf. the f(R) sister lab, where the corresponding "
                  "homotopy does not reach Standard-Model content for N >= 3).")

    # ---- M1g''' the near cancellation the type-II result rests on
    canc = {}
    for mname, model in (("SM (4, 45/2, 12)", SM), ("SM + 3 nu_R (4, 24, 12)", SM_NU)):
        NS_, ND_, NV_ = model
        m1 = m1_of(model, "II")
        canc[mname] = {
            "type-II matter: m1 = N_S + 2 N_D - 4 N_V": {"scalars": NS_, "fermions": 2 * ND_, "vectors": -4 * NV_,
                                                         "sum": m1},
            "cancellation_ratio |sum| / (sum of |terms|)": rnd(abs(m1) / (NS_ + 2 * ND_ + 4 * NV_), 4),
            "runaway_threshold_m1": {"type II gravity": 20, "type Ia gravity": 14},
            "margin_in_m1": {"type II gravity": 20 - m1, "type Ia gravity": 14 - m1},
            "margin_in_Dirac_fermions": {"type II gravity": (20 - m1) / 2, "type Ia gravity": (14 - m1) / 2},
            "vector_coefficient_at_which_the_margin_closes (instead of -4)": {
                "type II gravity": rnd(-4 + (20 - m1) / NV_, 4), "type Ia gravity": rnd(-4 + (14 - m1) / NV_, 4)},
            "m1_without_the_12_vectors": NS_ + 2 * ND_,
            "type-I matter: N_S - N_D - N_V (no cancellation; fermions anti-screen)": m1_of(model, "I"),
        }
    out["type_II_near_cancellation"] = canc
    rc.add("M1g''' the type-II Standard-Model fixed point rests on the near cancellation "
           "N_S + 2 N_D - 4 N_V = 4 + 45 - 48 = +1 (threshold 20 / 14)", "NUMERICAL", value=canc, passed=None,
           detail="Informational, computed from the matter content and check M0d.  A 40% (type II gravity) or "
                  "27% (type Ia) reduction of the vector coefficient, or dropping the gauge bosons, removes "
                  "the fixed point; no such sensitivity exists with type-I matter.")
    out["cross_reference_f(R)_sister_lab"] = {
        "source": "part A1 of this audit lab (lemma_a_fr.py), claims A1-C11 and A1-C12 as audited; quoted "
                  "here from that part's audit record, NOT recomputed in this script",
        "A1-C11": "in f(R) truncations with Standard-Model matter the type-I fixed point sits near "
                  "(g*, lam*) = (1.02, -1.28) (comparable to this lab's type-I range), whereas the type-II "
                  "candidate sits near (8.9, -11.7) with a number of relevant directions drifting with the "
                  "order N: a factor 3-6 away from the Einstein-Hilbert values found here",
        "A1-C12": "along the linear matter homotopy at fixed order N >= 3 the pure-gravity branch does not "
                  "reach Standard-Model content (it stalls at tau about 0.11-0.15 and, where followed by "
                  "arclength continuation, turns back); at N = 1, 2 the homotopy does connect",
        "consequence": "neither the location nor the connectivity of the type-II Standard-Model fixed point "
                       "is robust under enlargement of the truncation; claim M-3 must always carry the "
                       "qualifier 'in the Einstein-Hilbert truncation'",
    }

    # ---- M1h existence region in the (N_S, N_D) plane
    if mode == "quick":
        ns_list = [float(v) for v in range(0, 69, 4)]
        nd_list = [float(v) for v in np.arange(0, 40.01, 4.0)]
        schemes = ["II/II/bgRG", "Ia/II/bgRG", "II/II/dep1L"]
        nvs = [12.0]
    elif mode == "standard":
        ns_list = [float(v) for v in range(0, 71)]
        nd_list = [float(v) for v in np.arange(0, 40.01, 0.5)]
        schemes = ["II/II/bg1L", "II/II/bgRG", "Ia/II/bg1L", "Ia/II/bgRG", "Ia/I/bgRG", "II/I/bgRG",
                   "II/II/dep1L", "Ia/II/dep1L", "II/II/depFull", "Ia/II/depFull"]
        nvs = [12.0]
    else:
        # production tier: window large enough for the GUT field contents of DEP Table IV
        # (SU(5): N_S = 124, N_V = 24; SO(10): N_S = 97, N_V = 45; MSSM: N_D = 30.5)
        ns_list = [float(v) for v in range(0, 131)]
        nd_list = [float(v) for v in np.arange(0, 60.01, 0.5)]
        schemes = ["II/II/bg1L", "II/II/bgRG", "Ia/II/bg1L", "Ia/II/bgRG", "Ia/I/bgRG", "II/I/bgRG",
                   "II/II/dep1L", "Ia/II/dep1L", "II/II/depFull", "Ia/II/depFull"]
        nvs = [float(v) for v in range(0, 46, 3)]          # 0, 3, ..., 45 (16 values)
    # DEP's Fig. 12 shows a second, disconnected island at N_S ~ 35..68, N_D <~ 12.  Probe it.
    island = {}
    for model in ((40.0, 0.0, 12.0), (45.0, 0.0, 12.0), (50.0, 5.0, 12.0), (60.0, 2.0, 12.0),
                  (65.0, 1.0, 12.0)):
        inside = [describe_fp(z, *model, "II/II/dep1L") for z in enumerate_fps(*model, "II/II/dep1L")]
        beyond = fps_beyond_pole(*model, "II/II/dep1L")
        island[str(model)] = {
            "fps_with_lam<1/2_[g,lam,n_rel]": [[rnd(f["g"], 5), rnd(f["lam"], 5), f["n_relevant"]] for f in inside],
            "fps_with_lam>1/2_[g,lam,theta]": [[rnd(g_, 5), rnd(l_, 5), rnd([complex(t_) for t_ in th_], 4)] for g_, l_, th_ in beyond]}
    out["DEP_island_probe"] = island
    n_isl = sum(1 for v in island.values()
                if any(all(t["re"] > 0 for t in f[2]) for f in v["fps_with_lam>1/2_[g,lam,theta]"]))
    isl_ok = (all(all(f[2] < 2 for f in v["fps_with_lam<1/2_[g,lam,n_rel]"]) for v in island.values())
              and n_isl == len(island))
    rc.add("M1h' at five probe points inside the region of DEP's Fig. 12 island (N_S ~ 35..68) the only "
           "two-relevant fixed points of the transcribed 1L-II equations have lam* > 1/2 (beyond the "
           "graviton-propagator pole); none with lam* < 1/2", "NUMERICAL", value=island, passed=bool(isl_ok),
           hard=False,
           reference="arXiv:1311.2898 Figs. 12, 13",
           detail="Identification of these points with DEP's island is an INFERENCE from their location: "
                  "DEP's text calls the second fixed point 'probably an artifact of the truncation' but does "
                  "not state that it has lam* > 1/2.  Points with lam* >= 1/2 are excluded from all maps below.")
    tasks = [(s, nv, ns_list, nd_list) for nv in nvs for s in schemes]
    # longest tasks first so that the pool stays balanced
    cost = {"dep1L": 3, "depFull": 1, "bgRG": 1, "bg1L": 1}
    order = sorted(range(len(tasks)), key=lambda i_: -cost[SCHEMES[tasks[i_][0]][2]])
    t0 = time.time()
    results = [None] * len(tasks)
    with ProcessPoolExecutor(max_workers=workers) as ex:
        axis_nvs = [12.0] + ([v for v in nvs if v != 12.0] if mode == "full" else [])
        fut_axis = [ex.submit(_axis_worker, (s_, nv_)) for nv_ in axis_nvs for s_ in AXIS_SCHEMES]
        for i_, res_ in zip(order, ex.map(_region_worker, [tasks[i_] for i_ in order])):
            results[i_] = res_
        axis_all = [f_.result() for f_ in fut_axis]
    axis = {r_["scheme"]: r_ for r_ in axis_all if r_["N_V"] == 12.0}
    out["axis_profiles_N_V=12"] = axis
    out["axis_profiles_other_N_V"] = {"%s N_V=%g" % (r_["scheme"], r_["N_V"]): r_ for r_ in axis_all
                                      if r_["N_V"] != 12.0}
    out["region_maps"] = results
    out["region_maps_seconds"] = round(time.time() - t0, 1)
    out["region_maps_cpu_seconds"] = round(sum(r["cpu_seconds"] for r in results), 1)
    region_stats = collections.Counter()
    for r in list(results) + list(axis_all):
        region_stats.update(r["numerical_event_counters"])
    out["region_numerical_event_counters"] = dict(region_stats)

    def bkey(r):
        return f"{r['scheme']} N_V={r['N_V']:g}"

    brief = {bkey(r): {
        "n_points": r["n_points"], "n_connected": r["n_connected_to_pure_gravity"],
        "n_two_relevant_any_branch": r["n_exist_two_relevant"],
        "lattice_max_N_D_at_N_S=0": r["connected_max_N_D_at_N_S=0"],
        "lattice_max_N_S_at_N_D=0": r["connected_max_N_S_at_N_D=0"],
        "lattice_max_N_D_at_N_S=4": r["connected_max_N_D_at_N_S=4"],
        "axis_path_max_N_S_at_N_D=0": r["axis_path_N_D=0"]["max_N_S"],
        "axis_path_N_D=0_why_it_ends": r["axis_path_N_D=0"]["why_it_ends"],
        "axis_path_max_N_D_at_N_S=4": r["axis_path_N_S=4"]["max_N_D"],
        "axis_path_N_S=4_why_it_ends": r["axis_path_N_S=4"]["why_it_ends"],
        "boundary_site_N_S_direction_[N_S,g*,lam*,theta_abs_max] lattice": (
            None if r["boundary_site_N_S_direction_at_N_D=0"] is None else
            [r["boundary_site_N_S_direction_at_N_D=0"][k] for k in ("N_S", "g_star", "lam_star", "theta_abs_max")]),
        "boundary_site_N_S_direction_[N_S,g*,lam*,theta_abs_max] axis path":
            r["axis_path_N_D=0"]["last_point_[N_S,g,lam,theta_abs_max]"],
        "boundary_site_N_D_direction_at_N_S=4_[N_D,g*,lam*,theta_abs_max]": (
            None if r["boundary_site_N_D_direction_at_N_S=4"] is None else
            [r["boundary_site_N_D_direction_at_N_S=4"][k] for k in ("N_D", "g_star", "lam_star", "theta_abs_max")]),
        "first_N_S_where_lattice_and_axis_fixed_points_differ": r["axis_path_N_D=0"]["first_N_S_where_they_differ"],
        "N_S_on_axis_with_two_coexisting_two_relevant_fps": (
            sorted(float(k) for k in r["two_relevant_fps_on_N_D=0_axis_where_more_than_one"])
            if r["two_relevant_fps_on_N_D=0_axis_where_more_than_one"] else []),
        "census_by_theta_abs_max": r["connected_census_by_theta_abs_max"],
        "theta_abs_max_overall": r["connected_theta_abs_max_overall"],
        "g_star_max_overall": r["connected_g_star_max_overall"],
        "whole_window_connected": r["connected_all_points"],
        "SM_margin_in_N_D_at_N_S=4": (None if r["connected_max_N_D_at_N_S=4"] is None
                                      else r["connected_max_N_D_at_N_S=4"] - 22.5),
        "N_D_bound_is_window_edge": bool(r["connected_max_N_D_at_N_S=4"] == nd_list[-1]),
        "N_S_bound_is_window_edge": bool(r["connected_max_N_S_at_N_D=0"] == ns_list[-1]),
        "n_connected_but_missed_by_enumeration": r["n_connected_but_missed_by_enumeration"],
        "n_two_relevant_but_not_connected": r["n_two_relevant_but_not_connected"]}
        for r in results}
    b12 = {k.split(" N_V")[0]: v for k, v in brief.items() if k.endswith("N_V=12")}
    t2 = [v["lattice_max_N_D_at_N_S=4"] for k, v in b12.items() if SCHEMES[k][1] == "II" and v["lattice_max_N_D_at_N_S=4"] is not None]
    t1 = [v["lattice_max_N_D_at_N_S=4"] for k, v in b12.items() if SCHEMES[k][1] == "I" and v["lattice_max_N_D_at_N_S=4"] is not None]
    digest = {
        "type-II matter: max N_D at N_S=4, N_V=12 (range over schemes)": [min(t2), max(t2)] if t2 else None,
        "type-I matter: max N_D at N_S=4, N_V=12 (range over schemes)": [min(t1), max(t1)] if t1 else None,
        "N_D window edge": nd_list[-1], "N_S window edge": ns_list[-1],
        "scalar direction at N_D=0, N_V=12 per scheme": {
            k: {"axis_path_max_N_S": v["axis_path_max_N_S_at_N_D=0"],
                "axis_path_why_it_ends": v["axis_path_N_D=0_why_it_ends"],
                "axis_path_last_point_[N_S,g*,lam*,theta_abs_max]":
                    v["boundary_site_N_S_direction_[N_S,g*,lam*,theta_abs_max] axis path"],
                "lattice_max_N_S": v["lattice_max_N_S_at_N_D=0"],
                "lattice_last_point_[N_S,g*,lam*,theta_abs_max]":
                    v["boundary_site_N_S_direction_[N_S,g*,lam*,theta_abs_max] lattice"],
                "lattice_bound_is_window_edge": v["N_S_bound_is_window_edge"],
                "max_N_S_with_theta_abs_max<=30 (lattice)":
                    v["census_by_theta_abs_max"]["theta_abs_max<=30"]["max_N_S_at_N_D=0"]}
            for k, v in b12.items()},
        "SM N_D": 22.5, "SM + 3 nu_R N_D": 24.0}
    out["region_digest"] = digest
    # perturbative bounds of DEP eqs. (39),(40) and their type-Ia analogues at N_V = 12, N_S = 4
    pert = {"type II: G* pole N_D < 23 + 2 N_V - N_S/2": 23 + 24 - 2,
            "type II: Lambda* pole N_D < 31/2 + 2 N_V - N_S/2": 15.5 + 24 - 2,
            "type Ia: G* pole N_D < 11 + 2 N_V - N_S/2": 11 + 24 - 2,
            "type Ia: Lambda* pole N_D < 7/2 + 2 N_V - N_S/2": 3.5 + 24 - 2}
    out["perturbative_bounds_N_S=4_N_V=12"] = pert
    rc.add("M1h existence region of a g*>0 fixed point connected to pure gravity in the (N_S, N_D) "
           "plane, per scheme and N_V (data digest)", "NUMERICAL",
           value={"grid": {"N_S": [ns_list[0], ns_list[-1], ns_list[1] - ns_list[0]],
                           "N_D": [nd_list[0], nd_list[-1], nd_list[1] - nd_list[0]], "N_V": nvs},
                  "digest_N_V=12": digest, "per_scheme": brief, "perturbative_N_D_bounds_at_N_S=4": pert},
           passed=None,
           detail="'lattice' = reached from (N_S,N_D)=(0,0) by nearest-neighbour continuation inside the "
                  "window, two relevant directions and lam* < 1/2 required at every site; 'axis path' = "
                  "sequential continuation along the N_D = 0 axis (then up the N_S = 4 column) without "
                  "detours.  The two differ where the fixed-point surface has a cusp: the lattice walk goes "
                  "around the cusp and lands on the upper branch, whose exponents and g* run away before the "
                  "fixed point disappears (theta_abs_max is recorded per site and binned).  Full maps: "
                  "module_M.region_maps.")

    # real checks on the maps
    missed = {k: v["n_connected_but_missed_by_enumeration"] for k, v in brief.items()
              if v["n_connected_but_missed_by_enumeration"] is not None}
    rc.add("M1i self-audit of the maps: no lattice-connected site is missed by the complete enumerators "
           f"({len(missed)} enumerated scheme x N_V maps)", "NUMERICAL", value=missed,
           passed=bool(len(missed) > 0 and all(v == 0 for v in missed.values())), hard=True,
           detail="Every continued fixed point must also be a root returned by the exact-cubic / resultant "
                  "enumeration at the same site.  History: in the first production run of the repaired lab this "
                  "check FAILED at one site (Ia/II/dep1L, N_V = 45, (N_S, N_D) = (117, 47.5), a fixed point on a "
                  "runaway sheet with g* = 200): the common-root formula of the resultant method is "
                  "ill-conditioned where the two quadratics nearly share both roots, and the candidate was "
                  "dropped.  Cause fixed: the enumerator now also seeds Newton with the roots of the quadratics "
                  "(counter 'resultant:common-root_formula_gave_no_positive_g_but_a_quadratic_root_was_used').")
    # closed-form fermion-direction bound of the background closures (type-II matter) vs the maps
    cf = {}
    cf_other = {}
    for r in results:
        grav, mat, clo = SCHEMES[r["scheme"]]
        if clo not in ("bg1L", "bgRG") or mat != "II" or 4.0 not in ns_list:
            continue
        thr = 20.0 if grav == "II" else 14.0
        allowed = [nd for nd in nd_list if 4.0 + 2 * nd - 4 * r["N_V"] < thr]
        expect = max(allowed) if allowed else None
        got = r["connected_max_N_D_at_N_S=4"]
        ent = {"closed_form_last_grid_N_D_with_m1<threshold": expect, "lattice_map": got,
               "axis_path": r["axis_path_N_S=4"]["max_N_D"],
               "bound_N_D<": (thr - 4.0 + 4 * r["N_V"]) / 2.0, "window_edge": nd_list[-1],
               "equal": bool(expect == got)}
        (cf if r["N_V"] == 12.0 else cf_other)[bkey(r)] = ent
    rc.add("M1j fermion-direction limit at N_S = 4, N_V = 12 of the type-II-matter background closures "
           "equals the closed-form bound m1 < 20 (type II gravity) / m1 < 14 (type Ia) from check M0d",
           "NUMERICAL", value=cf, passed=bool(len(cf) > 0 and all(v["equal"] for v in cf.values())), hard=True,
           detail="N_V = 12: N_D < 32 (type II gravity), N_D < 29 (type Ia); the last grid point below the "
                  "bound must be the last lattice-connected point (two relevant directions up to the edge; "
                  "independently confirmed in the audit for N_V = 12).")
    if cf_other:
        bad_ = sorted(k_ for k_, v_ in cf_other.items() if not v_["equal"])
        rc.add("M1j' the same comparison for the other N_V of the production tier: the lattice-connected "
               "limit at N_S = 4 equals the closed-form bound in %d of %d type-II-matter background-closure "
               "maps" % (len(cf_other) - len(bad_), len(cf_other)), "NUMERICAL",
               value={"maps_where_they_differ": {k_: cf_other[k_] for k_ in bad_}, "all": cf_other},
               passed=bool(not bad_), hard=False,
               detail="Soft: the closed form guarantees existence of the root for m1 below the threshold, "
                      "not two relevant directions and not connection to the pure-gravity sheet; a mismatch "
                      "is a FINDING about the sheet structure, not a defect (see M1j'' and claim M-4).")
    # sheet structure on the N_D = 0 axis and the N_S = 4 column (mode-independent ranges, N_V = 12)
    AXS, AXD = "N_D=0 axis (coordinate N_S)", "N_S=4 column (coordinate N_D)"
    sheet = {}
    for sname, r in axis.items():
        a, b = r[AXS], r[AXD]
        o = a["other_sheet_beyond_the_end_of_the_pure_gravity_sheet"]
        sheet[sname] = {
            "scalar_direction_N_D=0": {
                "pure_gravity_sheet_ends_at_N_S": a["pure_gravity_sheet_last_coordinate"],
                "why": a["pure_gravity_sheet_ends_because"],
                "is_end_of_scanned_range": a["pure_gravity_sheet_reaches_end_of_range"],
                "last_point_[N_S,g*,lam*,theta_abs_max,min_Re_theta]":
                    a["pure_gravity_sheet_last_point_[coord,g*,lam*,theta_abs_max,min_Re_theta]"],
                "last_N_S_with_any_two_relevant_fp": a["last_coordinate_with_any_two_relevant_fp_(contiguous_from_0)"],
                "other_sheet_beyond_the_pure_gravity_sheet": {
                    "N_S": o["coordinates"], "theta_abs_max_range": o["theta_abs_max_range"],
                    "g_star_range": o["g_star_range"]}},
            "fermion_direction_N_S=4": {
                "pure_gravity_sheet_ends_at_N_D": b["pure_gravity_sheet_last_coordinate"],
                "why": b["pure_gravity_sheet_ends_because"],
                "is_end_of_scanned_range": b["pure_gravity_sheet_reaches_end_of_range"],
                "last_point_[N_D,g*,lam*,theta_abs_max,min_Re_theta]":
                    b["pure_gravity_sheet_last_point_[coord,g*,lam*,theta_abs_max,min_Re_theta]"],
                "last_N_D_with_any_two_relevant_fp": b["last_coordinate_with_any_two_relevant_fp_(contiguous_from_0)"],
                "SM_margin_in_N_D": (None if b["pure_gravity_sheet_last_coordinate"] is None
                                     else b["pure_gravity_sheet_last_coordinate"] - 22.5)},
            "enumerator_complete": r["enumerator_complete"]}
    out["sheet_structure_N_V=12"] = sheet
    got = {k: (sheet[k]["scalar_direction_N_D=0"]["pure_gravity_sheet_ends_at_N_S"],
               sheet[k]["scalar_direction_N_D=0"]["last_N_S_with_any_two_relevant_fp"]) for k in AUDIT_SHEET_ENDS}
    cmp_sheet = {k: {"audit_(pure-gravity sheet end, last N_S with any two-relevant fp)": list(v),
                     "computed": [got[k][0], got[k][1]],
                     "equal": bool(got[k][0] == v[0] and got[k][1] == v[1])} for k, v in AUDIT_SHEET_ENDS.items()}
    rc.add("M1k sheet structure in the scalar direction (N_D = 0, N_V = 12): the pure-gravity sheet ends at "
           "N_S = %g (DEP 1L, type II) and %g (DEP 1L, type Ia); two-relevant fixed points at larger N_S (up to "
           "%g and %g) lie on a different sheet; DEP 'full': %g and %g; II/II one-loop background closure: %g"
           % (got["II/II/dep1L"][0], got["Ia/II/dep1L"][0], got["II/II/dep1L"][1], got["Ia/II/dep1L"][1],
              got["II/II/depFull"][0], got["Ia/II/depFull"][0], got["II/II/bg1L"][0]), "NUMERICAL",
           value={"comparison_with_the_audit": cmp_sheet,
                  "per_scheme": {k: v["scalar_direction_N_D=0"] for k, v in sheet.items()}},
           tolerance="integer limits must equal the values found independently by the audit",
           passed=bool(all(v["equal"] for v in cmp_sheet.values())), hard=False,
           reference="verify/A2/m4_bounds.py, m4_dep.py, m4_dep2.py, m4_dep3.py",
           detail="Pure-gravity sheet = fixed points reached by sequential continuation along the axis; the "
                  "complete enumerators list every other two-relevant fixed point.  For the DEP '1L' closures "
                  "the other sheet has exponents and g* that run away before it disappears (ranges recorded); "
                  "the builder's limits 10 and 28 were reached on that sheet around a cusp by the lattice walk.  "
                  "The audit's suggestion to 'reject a continuation step when theta_max jumps by more than a "
                  "fixed factor' was NOT adopted as a region definition: along the upper sheet theta_abs_max "
                  "varies continuously, so any jump factor would be a tuned selection rule; the axis-path "
                  "definition has no tunable number (see disputes).")
    miss_axis = {k: [r[AXS]["n_axis_path_points_missing_from_the_enumeration"],
                     r[AXD]["n_axis_path_points_missing_from_the_enumeration"]]
                 for k, r in axis.items() if r["enumerator_complete"]}
    cf_axis = {}
    for sname, r in axis.items():
        grav, mat, clo = SCHEMES[sname]
        if clo in ("bg1L", "bgRG") and mat == "II":
            thr = 20.0 if grav == "II" else 14.0
            bound = (thr - 4.0 + 48.0) / 2.0                 # N_S = 4, N_V = 12:  4 + 2 N_D - 48 < thr
            nd_grid = [float(v) for v in np.arange(0.0, AXIS_ND_MAX + 1e-9, AXIS_ND_STEP)]
            expect = max(nd for nd in nd_grid if nd < bound)
            cf_axis[sname] = {"closed_form_bound_N_D<": bound, "last_grid_point_below_the_bound": expect,
                              "pure_gravity_sheet_ends_at_N_D": r[AXD]["pure_gravity_sheet_last_coordinate"],
                              "equal": bool(r[AXD]["pure_gravity_sheet_last_coordinate"] == expect)}
    rc.add("M1k' consistency of the axis profiles: every fixed point on an axis path is returned by the "
           "complete enumerator at the same site, and for the four type-II-matter background closures the "
           "fermion-direction end at N_S = 4, N_V = 12 is the last half-integer below the closed-form bound "
           "(N_D < 32 type II gravity, N_D < 29 type Ia)", "NUMERICAL",
           value={"axis_path_points_missing_from_enumeration_[N_S axis, N_D column]": miss_axis,
                  "closed_form_comparison": cf_axis},
           passed=bool(len(miss_axis) == 8 and all(v == [0, 0] for v in miss_axis.values())
                       and len(cf_axis) == 4 and all(v["equal"] for v in cf_axis.values())), hard=True,
           detail="Closed form: check M0d (the root x > 0 exists iff m1 = N_S + 2 N_D - 4 N_V is below 20 / 14); "
                  "the audit confirmed two relevant directions up to the edge for N_V = 12.")
    # closed-form fermion bound versus the complete census along the N_S = 4 column, every N_V examined
    LASTANY = "last_coordinate_with_any_two_relevant_fp_(contiguous_from_0)"
    nd_grid_ax = [float(v) for v in np.arange(0.0, AXIS_ND_MAX + 1e-9, AXIS_ND_STEP)]
    cen = {}
    early = {}
    for r_ in axis_all:
        grav, mat, clo = SCHEMES[r_["scheme"]]
        if clo not in ("bg1L", "bgRG") or mat != "II":
            continue
        thr = 20.0 if grav == "II" else 14.0
        bound = (thr - 4.0 + 4.0 * r_["N_V"]) / 2.0
        below = [nd for nd in nd_grid_ax if nd < bound]
        expect = max(below) if below else None
        col = r_[AXD]
        key = "%s N_V=%g" % (r_["scheme"], r_["N_V"])
        cen[key] = {"closed_form_bound_N_D<": bound, "last_scanned_N_D_below_the_bound": expect,
                    "bound_beyond_scanned_range": bool(bound > nd_grid_ax[-1]),
                    "last_N_D_with_any_two_relevant_fp": col[LASTANY],
                    "pure_gravity_sheet_ends_at_N_D": col["pure_gravity_sheet_last_coordinate"],
                    "census_equals_closed_form": bool(col[LASTANY] == expect)}
        if col["pure_gravity_sheet_last_coordinate"] != expect:
            o_ = col["other_sheet_beyond_the_end_of_the_pure_gravity_sheet"]
            early[key] = {"pure_gravity_sheet_ends_at_N_D": col["pure_gravity_sheet_last_coordinate"],
                          "why": col["pure_gravity_sheet_ends_because"],
                          "last_point_[N_D,g*,lam*,theta_abs_max,min_Re_theta]":
                              col["pure_gravity_sheet_last_point_[coord,g*,lam*,theta_abs_max,min_Re_theta]"],
                          "closed_form_last_N_D": expect,
                          "other_sheet_N_D": o_["coordinates"], "other_sheet_g_star_range": o_["g_star_range"],
                          "other_sheet_theta_abs_max_range": o_["theta_abs_max_range"]}
    out["fermion_bound_census_vs_closed_form"] = cen
    out["pure_gravity_sheet_ends_before_the_closed_form_fermion_bound"] = early
    rc.add("M1j'' type-II-matter background closures, N_S = 4: the last N_D with ANY two-relevant fixed point "
           "equals the closed-form bound in every (scheme, N_V) column examined (%d columns); the pure-gravity "
           "sheet itself ends earlier in %d of them" % (len(cen), len(early)), "NUMERICAL",
           value={"columns_where_the_pure_gravity_sheet_ends_earlier": early, "all_columns": cen},
           passed=bool(len(cen) > 0 and all(v_["census_equals_closed_form"] for v_ in cen.values())), hard=False,
           detail="Complete exact-cubic census along the column.  Where the pure-gravity sheet ends before the "
                  "bound (a fold), the two-relevant fixed points up to the bound lie on another sheet (large "
                  "g*, strongly negative lam*) that is not connected to the pure-gravity fixed point along "
                  "this column.  N_V = 12 only in the quick and standard tiers.")
    # type-I matter: no fermion bound (direct enumeration far beyond the scanned column)
    big = {}
    for sname in ("Ia/I/bgRG", "II/I/bgRG"):
        big[sname] = {}
        for nd_big in (60.0, 100.0, 200.0, 400.0):
            fps_b = [describe_fp(z, 4.0, nd_big, 12.0, sname) for z in enumerate_fps(4.0, nd_big, 12.0, sname)]
            two_b = [f for f in fps_b if f["n_relevant"] == 2]
            big[sname]["N_D=%g" % nd_big] = {
                "n_two_relevant_fps": len(two_b),
                "[g*,lam*,theta]": [[rnd(f["g"], 5), rnd(f["lam"], 5), rnd(f["theta"], 4)] for f in two_b]}
    out["type_I_matter_large_N_D"] = big
    rc.add("M1l type-I matter: no fermion-direction bound at N_S = 4, N_V = 12; a two-relevant fixed point "
           "with g* > 0, lam* < 1/2 exists at N_D = 60, 100, 200, 400 in both type-I-matter schemes",
           "NUMERICAL", value=big,
           passed=bool(all(v["n_two_relevant_fps"] >= 1 for d_ in big.values() for v in d_.values())), hard=False,
           detail="Exact-cubic enumeration at each N_D (no continuation).  With type-I matter and the Litim shape "
                  "function the fermions enter the Newton-coupling flow with the opposite sign (check M0c).")
    return out


# =============================================================================
# MODULE G : gauge sector on top of the matter-dressed fixed point (assignment M2)
# =============================================================================
MZ = 91.1876
ALPHA_EM_INV_MZ = 127.951
SIN2_TW = 0.23122
ALPHA_S_MZ = 0.1180
MPL = 1.220890e19          # GeV, Planck mass G^(-1/2)
MPL_REDUCED = 2.435e18     # GeV
B_Y, B_2, B_3 = 41.0 / 6.0, -19.0 / 6.0, -7.0
LAB_FG_BENCH = 0.03        # benchmark used by critical_point_audit.py (multiplies g_N* there)

FG_EV = "EV17/CE17: g(1-4lam)/(4pi(1-2lam)^2)"
FG_FLP_LAM = "FLP11 eta_N=-2, alpha=0, with lam: g(1-8lam)/(8pi(1-2lam)^2)"


def fg_formulas(g, lam):
    """Gravitational contribution f_g to beta_{g_i} = -f_g g_i + b_i g_i^3/(16 pi^2), evaluated
    at a gravitational fixed point (g, lam).  All formulas transcribed from the cited papers."""
    u = 1.0 - 2.0 * lam
    out = {
        # Christiansen-Eichhorn 1702.07724 eq.(21) at eta=0, mu_h=-2 lam; Eichhorn-Versteegen (4.6)
        FG_EV: g * (1 - 4 * lam) / (4 * PI * u**2),
        # Eichhorn-Held 1707.01107, display of eq. (5)
        "EH17: 5g(1-4lam)/(18pi(1-2lam)^2)": 5 * g * (1 - 4 * lam) / (18 * PI * u**2),
        # Daum-Harst-Reuter 0910.4938 eq. (4.23)/(4.29); Harst-Reuter 1101.6007 eq. (2.1c); Phi^1_1(0)=1
        "DHR09/HR11 one-loop: 3g/pi": 3 * g / PI,
        # Folkerts-Litim-Pawlowski 1101.5552 eqs. (32)-(33), r_g = r_A = r_opt, lam = 0
        "FLP11 one-loop, alpha=0, lam=0: g/(4pi)": g / (4 * PI),
        "FLP11 one-loop, alpha=1, lam=0: g/(2pi)": g / (2 * PI),
        # FLP eqs. (28)-(30) with eta_N = -2, eta_A -> 0, lam = 0: I0 = (1+alpha)/12
        "FLP11 eta_N=-2, alpha=0, lam=0: g/(8pi)": g / (8 * PI),
        # FLP eq. (47) (eta_N = -2, d_t lam = 0, optimised regulator): I0 = (1-8 lam)/(12 (1-2 lam)^2),
        # integral evaluated exactly in check G0; f_g = 3 g I0/(2 pi)
        FG_FLP_LAM: g * (1 - 8 * lam) / (8 * PI * u**2),
    }
    # DHR eq. (4.31), g_YM -> 0, eta_N = -2, Phi^1_1(0) = 1, tilde-Phi^1_1(0) = 1/2
    den = 1 - 3 * g / (2 * PI) - 2 * lam * g / PI
    out["DHR09 RG-improved (4.31), eta_N=-2"] = (-0.5 * (-(6 / PI) * g + (4 / PI) * lam * g) / den
                                                 if den != 0 else float("nan"))
    return out


# (fixed-point source, formula) pairs in which the fixed point and the f_g formula come from the
# SAME flow (same gauge, regulator and approximation).  Everything else in the table inserts a fixed
# point of one scheme into a formula of another.
SELF_CONSISTENT_PAIRS = {("EV17(beta=1,alpha=0,eta=0)", FG_EV)}


def module_G(rc: Receipt, mode: str, mout: dict) -> dict:
    print("\n=== MODULE G : gauge sector on the matter-dressed fixed point ===", flush=True)
    out = {}
    # exact evaluation of the FLP integrals for the optimised regulator
    xx = sp.Symbol("x", positive=True)
    lam_ = sp.Symbol("lambda", real=True)
    I0_1L = sp.integrate(xx * (1 - xx), (xx, 0, 1))                     # (1+alpha) * this
    I0_m2 = sp.integrate(xx * (1 - xx) * (1 - (1 - xx)), (xx, 0, 1))    # eta_N = -2, lam = 0
    I1 = sp.integrate(xx * xx * (1 - xx), (xx, 0, 1))
    # eq. (47): I0 = int dx [r_A/(1+r_A)] (1 - 4 lam/x) / (1 - 2 lam/x + r_g)^2 ; r_opt = (1/x - 1) theta(1-x):
    #   r/(1+r) = 1 - x,  1 - 2 lam/x + r = (1 - 2 lam)/x  on (0,1); the integrand vanishes for x > 1
    I0_lam = sp.simplify(sp.integrate((1 - xx) * (1 - 4 * lam_ / xx) * xx**2, (xx, 0, 1)) / (1 - 2 * lam_) ** 2)
    lam_crit = sp.solve(sp.Eq(sp.numer(sp.together(I0_lam)), 0), lam_)
    g0_ok = bool(I0_1L == sp.Rational(1, 6) and I0_m2 == sp.Rational(1, 12) and I1 == sp.Rational(1, 12)
                 and sp.simplify(I0_lam - (1 - 8 * lam_) / (12 * (1 - 2 * lam_) ** 2)) == 0
                 and lam_crit == [sp.Rational(1, 8)] and I0_lam.subs(lam_, 0) == I0_m2)
    out["FLP_integrals"] = {"I0_1L": str(I0_1L), "I0_etaN=-2_lam=0": str(I0_m2), "I1": str(I1),
                            "I0_etaN=-2_with_lam": str(sp.factor(I0_lam)),
                            "lambda_crit(I0=0)": [str(v) for v in lam_crit]}
    rc.add("G0 Folkerts-Litim-Pawlowski integrals for r_g = r_A = r_opt: I0(one loop) = (1+alpha)/6, "
           "I0(eta_N=-2, lam=0) = I1 = (1+alpha)/12, and with a cosmological constant (their eq. 47) "
           "I0 = (1 - 8 lam)/(12 (1 - 2 lam)^2), zero at lam = 1/8", "THEOREM",
           value=out["FLP_integrals"], passed=g0_ok,
           hard=True, reference="arXiv:1101.5552 eqs. (28)-(33), (37), (45)-(47)",
           detail="1/(1+r_opt) = x on [0,1]; eta_A,grav = -(3 I/pi) g_N, f_g = -eta_A,grav/2 = 3 g I/(2 pi).  "
                  "Eq. (47) as read on ar5iv in the repair session: I0 = int dx [r_A/(1+r_A)] (1 - 4 lam/x) / "
                  "(1 - 2 lam/x + r_g)^2, and the sentence 'we find stability for lam <= lam_crit = 1/8' for the "
                  "sharp and the optimised regulator.  Only the optimised-regulator integral is recomputed "
                  "here; the sharp-regulator value is quoted.  Corrects the builder's caveat that the source "
                  "has no cosmological-constant dependence.")

    # SM one-loop extrapolation (computed, not assumed)
    aY_inv_MZ = ALPHA_EM_INV_MZ * (1 - SIN2_TW)
    a2_inv_MZ = ALPHA_EM_INV_MZ * SIN2_TW
    a3_inv_MZ = 1 / ALPHA_S_MZ

    def run_inv(a_inv, b, mu):
        return a_inv - b / (2 * PI) * math.log(mu / MZ)

    sm = {}
    for label, mu in (("M_Pl=1.22089e19", MPL), ("reduced M_Pl=2.435e18", MPL_REDUCED)):
        aY = run_inv(aY_inv_MZ, B_Y, mu)
        sm[label] = {"alpha_Y_inv": aY, "alpha_1_inv_GUT_norm": 0.6 * aY,
                     "alpha_2_inv": run_inv(a2_inv_MZ, B_2, mu), "alpha_3_inv": run_inv(a3_inv_MZ, B_3, mu),
                     "g_Y": math.sqrt(4 * PI / aY),
                     "f_g_required_for_exact_prediction": B_Y * (4 * PI / aY) / (16 * PI**2)}
    gY_173 = math.sqrt(4 * PI / run_inv(aY_inv_MZ, B_Y, 173.0))
    sm["g_Y(173 GeV)"] = gY_173
    sm["g_Y(M_Z)"] = math.sqrt(4 * PI / aY_inv_MZ)
    sm["alpha_Y_inv(M_Z)"] = aY_inv_MZ
    out["SM_one_loop"] = sm
    lab = (33.29, 49.46, 52.41)
    mine = (sm["M_Pl=1.22089e19"]["alpha_1_inv_GUT_norm"], sm["M_Pl=1.22089e19"]["alpha_2_inv"],
            sm["M_Pl=1.22089e19"]["alpha_3_inv"])
    rc.add("G1 SM one-loop couplings extrapolated to M_Pl (computed here): alpha_Y^-1(M_Pl), g_Y(M_Pl), "
           "and agreement with the existing gauge lab's (33.29, 49.46, 52.41)", "NUMERICAL",
           value=rnd(sm, 6), tolerance="0.01 vs existing lab",
           passed=all(abs(a - b) < 0.011 for a, b in zip(mine, lab)), hard=False,
           detail="Inputs alpha_em^-1(M_Z)=127.951, sin^2 theta_W=0.23122, alpha_s=0.1180, one loop, "
                  "no thresholds; b_Y=41/6 (hypercharge normalisation), b_2=-19/6, b_3=-7.")
    fg_req = sm["M_Pl=1.22089e19"]["f_g_required_for_exact_prediction"]

    # G2: computed sign analysis of beta = -f g + b g^3/(16 pi^2)
    gs_, fs_, bs_ = sp.symbols("g f b", real=True)
    fp_, bp_, gp_ = sp.symbols("f_pos b_pos g_pos", positive=True)
    beta_g = -fs_ * gs_ + bs_ * gs_**3 / (16 * sp.pi**2)
    dbeta_g = sp.diff(beta_g, gs_)
    gstar2 = sp.solve(sp.Eq(sp.cancel(beta_g / gs_), 0), gs_**2)[0]           # 16 pi^2 f / b
    slope0 = dbeta_g.subs(gs_, 0)
    slope_star = sp.simplify(dbeta_g.subs(gs_**2, gstar2))
    cases = {
        "identities: g*^2 = 16 pi^2 f/b, beta'(0) = -f, beta'(g*) = 2 f":
            bool(sp.simplify(gstar2 - 16 * sp.pi**2 * fs_ / bs_) == 0 and slope0 == -fs_
                 and sp.simplify(slope_star - 2 * fs_) == 0),
        "abelian b>0, f>0: g=0 UV-attractive (beta'(0) < 0); g*^2 > 0 with beta'(g*) > 0 (UV-repulsive)":
            bool((slope0.subs(fs_, fp_) < 0) == True and (gstar2.subs({fs_: fp_, bs_: bp_}) > 0) == True
                 and (slope_star.subs(fs_, fp_) > 0) == True),
        "abelian b>0, f<0: g=0 UV-repulsive and no zero with g^2 > 0 (Landau pole not cured)":
            bool((slope0.subs(fs_, -fp_) > 0) == True and (gstar2.subs({fs_: -fp_, bs_: bp_}) < 0) == True),
        "non-abelian b<0, f>=0: beta < 0 for all g > 0 (asymptotic freedom preserved)":
            bool((beta_g.subs({fs_: fp_, bs_: -bp_, gs_: gp_}) < 0) == True
                 and (beta_g.subs({fs_: 0, bs_: -bp_, gs_: gp_}) < 0) == True),
        "non-abelian b<0, f<0: g=0 UV-repulsive; g*^2 = 16 pi^2 |f|/|b| > 0 with beta'(g*) < 0":
            bool((slope0.subs(fs_, -fp_) > 0) == True and (gstar2.subs({fs_: -fp_, bs_: -bp_}) > 0) == True
                 and (slope_star.subs(fs_, -fp_) < 0) == True),
    }
    out["gauge_beta_sign_analysis"] = {
        "cases": cases,
        "bound_direction": "abelian, f_g > 0: UV-complete trajectories have g(k) <= g* above M_Pl, i.e. "
                           "alpha_Y^-1(M_Pl) >= b_Y/(4 pi f_g): a LOWER bound on alpha_Y^-1 (an upper bound "
                           "on the coupling)",
        "f_g_needed_for_equality_with_SM": rnd(fg_req, 5),
        "cf_literature": "0.096/pi^2 = %.5f in arXiv:1709.07252 eq. (4.4)" % (0.096 / PI**2)}
    rc.add("G2 gauge fixed-point structure of beta = -f_g g + b g^3/(16 pi^2): zeros 0 and "
           "g*^2 = 16 pi^2 f_g/b with slopes -f_g and +2 f_g", "THEOREM",
           value=out["gauge_beta_sign_analysis"], passed=bool(all(cases.values())), hard=True,
           detail="Proof [P-G]; every sign case is evaluated symbolically (sympy, positive symbols).  "
                  "Observational viability of the U(1) sector requires f_g >= b_Y g_Y(M_Pl)^2/(16 pi^2).")

    # collect fixed points: computed (module M) and literature
    fps = {}
    bench = mout["benchmarks"]
    for mname, per in bench.items():
        for scheme, ent in per.items():
            c = ent["connected_to_pure_gravity_fp"]
            if c:
                fps[f"{mname} | {scheme}"] = (c["g"], c["lam"], "computed")
    lit_fps = {
        "pure gravity | CPR type Ib (lit.)": (0.7012, 0.1715),
        "pure gravity | CPR type III (lit.)": (0.3321, 0.2742),
        "pure gravity | Litim alpha->inf (exact, module X)": (24 * PI / 64, 0.25),
        "pure gravity | Lauscher-Reuter R^2 (lit.)": (0.292, 0.330),
        "pure gravity | BMS R^2+C^2 (lit.)": (1.960, 0.218),
        "pure gravity | Codello-Percacci one-loop HD (lit.)": (1.389, 0.221),
    }
    for k, (g, l) in lit_fps.items():
        fps[k] = (g, l, "literature values")

    ir_log = B_Y / (8 * PI**2) * math.log(MPL / 173.0)      # 1/g_IR^2 = 1/g*^2 + ir_log

    def u1(fg, mu=MPL):
        if not (fg > 0):
            return None
        gstar2_ = 16 * PI**2 * fg / B_Y
        inv_ir = 1 / gstar2_ + B_Y / (8 * PI**2) * math.log(mu / 173.0)
        return {"g_Y_star": math.sqrt(gstar2_), "alpha_Y_star_inv": 4 * PI / gstar2_,
                "g_Y_IR_173GeV_on_critical_trajectory": math.sqrt(1 / inv_ir)}

    table = {}
    for name, (g, l, src) in fps.items():
        scheme_of = name.split(" | ")[1]
        row = {"g_star": rnd(g, 6), "lam_star": rnd(l, 6), "fixed_point_source": src, "f_g": {}}
        for fname, fg in fg_formulas(g, l).items():
            ent = {"f_g": rnd(fg, 5), "sign": ("+" if fg > 0 else ("0" if fg == 0 else "-")),
                   "f_g_over_required": rnd(fg / fg_req, 4),
                   "fixed_point_and_formula_from_the_same_flow": bool((scheme_of, fname) in SELF_CONSISTENT_PAIRS)}
            uu = u1(fg)
            if uu:
                ent.update(rnd(uu, 5))
                ent["SM_satisfies_bound_g_Y(M_Pl)<=g_Y*"] = bool(fg >= fg_req)
            row["f_g"][fname] = ent
        vals = [v["f_g"] for v in row["f_g"].values() if isinstance(v["f_g"], float)]
        row["f_g_range_over_formulas"] = [min(vals), max(vals)]
        table[name] = row
    out["fg_table"] = table
    n_formulas = len(next(iter(table.values()))["f_g"])

    def collect(filter_fn):
        vals = []
        for name, row in table.items():
            if filter_fn(name, row):
                vals += [(v["f_g"], name, fname) for fname, v in row["f_g"].items() if isinstance(v["f_g"], float)]
        return vals

    is_sm = lambda n, r: n.startswith("SM (4") and r["fixed_point_source"] == "computed"
    is_smnu = lambda n, r: n.startswith("SM + 3 nu_R") and r["fixed_point_source"] == "computed"
    sm_trip = collect(is_sm)
    smnu_trip = collect(is_smnu)
    sm_comp = [t[0] for t in sm_trip]
    sm_comp_II = [t[0] for t in collect(lambda n, r: is_sm(n, r) and SCHEMES[n.split(" | ")[1]][1] == "II")]
    pg_all = [t[0] for t in collect(lambda n, r: n.startswith("pure gravity"))]
    neg_cases = {}
    zero_cases = {}
    neg_self_consistent = []
    for n, r in table.items():
        for fname, v in r["f_g"].items():
            if isinstance(v["f_g"], float) and v["f_g"] < -1e-12:
                neg_cases.setdefault(fname, []).append(n)
                if v["fixed_point_and_formula_from_the_same_flow"]:
                    neg_self_consistent.append([n, fname])
            if isinstance(v["f_g"], float) and abs(v["f_g"]) <= 1e-12:
                zero_cases.setdefault(fname, []).append(n)
    self_consistent_rows = {n: {fname: v["f_g"] for fname, v in r["f_g"].items()
                                if v["fixed_point_and_formula_from_the_same_flow"]}
                            for n, r in table.items()
                            if any(v["fixed_point_and_formula_from_the_same_flow"] for v in r["f_g"].values())}
    per_formula = {}
    for fname in next(iter(table.values()))["f_g"]:
        for label, pred in (("SM, type-II matter schemes",
                             lambda n, r: is_sm(n, r) and SCHEMES[n.split(" | ")[1]][1] == "II"),
                            ("SM, type-I matter schemes",
                             lambda n, r: is_sm(n, r) and SCHEMES[n.split(" | ")[1]][1] == "I")):
            vv = [r["f_g"][fname]["f_g"] for n, r in table.items() if pred(n, r)]
            if not vv:
                continue
            lo, hi = min(vv), max(vv)
            ent = {"f_g_min_max": rnd([lo, hi], 4)}
            if lo > 0:
                ent["alpha_Y_star_inv_min_max"] = rnd([B_Y / (4 * PI * hi), B_Y / (4 * PI * lo)], 4)
                ent["g_Y_star_min_max"] = rnd([u1(lo)["g_Y_star"], u1(hi)["g_Y_star"]], 4)
                ent["critical_g_Y_IR_173GeV_min_max"] = rnd(
                    [u1(lo)["g_Y_IR_173GeV_on_critical_trajectory"],
                     u1(hi)["g_Y_IR_173GeV_on_critical_trajectory"]], 4)
            per_formula.setdefault(fname, {})[label] = ent
    lmax_ir = math.sqrt(1 / ir_log)
    lam_sm = {"type-II matter": [r["lam_star"] for n, r in table.items()
                                 if (is_sm(n, r) or is_smnu(n, r)) and SCHEMES[n.split(" | ")[1]][1] == "II"],
              "type-I matter": [r["lam_star"] for n, r in table.items()
                                if (is_sm(n, r) or is_smnu(n, r)) and SCHEMES[n.split(" | ")[1]][1] == "I"]}
    lam_sm_max = {k: (max(v) if v else None) for k, v in lam_sm.items()}
    lam_all_max = max(v for v in lam_sm_max.values() if v is not None)
    # the audited lab's benchmark: g_1*^2 = 16 pi^2 (0.03 g_N*) / b_Y with ITS g_N* (type Ia pure gravity)
    gN_lab = bench["pure gravity"]["Ia/II/bgRG"]["connected_to_pure_gravity_fp"]["g"]
    lab_alpha_inv = B_Y / (4 * PI * LAB_FG_BENCH * gN_lab)
    sm_alpha_range = [B_Y / (4 * PI * max(sm_comp)), B_Y / (4 * PI * min(sm_comp))]
    lab_inside = bool(sm_alpha_range[0] <= lab_alpha_inv <= sm_alpha_range[1])
    i_min = min(range(len(sm_trip)), key=lambda i_: sm_trip[i_][0])
    ev_ir = u1(fg_formulas(2.73, -3.76)[FG_EV])["g_Y_IR_173GeV_on_critical_trajectory"]
    summary = {
        "f_g_required_for_exact_prediction": rnd(fg_req, 5),
        "n_formulas": n_formulas, "n_SM_scheme_formula_combinations": len(sm_comp),
        "n_SM+3nuR_scheme_formula_combinations": len(smnu_trip),
        "existing_lab_benchmark": {
            "f_g_times_gN": rnd(LAB_FG_BENCH * gN_lab, 5), "g_N_star_used": rnd(gN_lab, 6),
            "alpha_Y_star_inv = b_Y/(4 pi 0.03 g_N*)": rnd(lab_alpha_inv, 5),
            "inside_computed_SM_spread": lab_inside,
            "Harst-Reuter_formula_3g/pi_at_the_same_g_N*": rnd(3 * gN_lab / PI, 5),
            "ratio_Harst-Reuter_formula / lab_benchmark": rnd((3 * gN_lab / PI) / (LAB_FG_BENCH * gN_lab), 4),
            "note": "the audited script attributes f_g = 0.03 to 'Harst-Reuter 2011'; the formula of that "
                    "source (3 g/pi) is larger by the ratio given, so the benchmark matches no formula "
                    "evaluated here",
            "position": ("inside the computed spread" if lab_inside else
                         "just outside the computed spread (above its upper end %.4g)" % sm_alpha_range[1]
                         if lab_alpha_inv > sm_alpha_range[1] else "below the computed spread")},
        "SM_fixed_points_all_schemes_f_g_min_max": rnd([min(sm_comp), max(sm_comp)], 4),
        "SM_fixed_points_typeII_matter_f_g_min_max": rnd([min(sm_comp_II), max(sm_comp_II)], 4),
        "SM_alpha_Y_star_inv_min_max": rnd(sm_alpha_range, 4),
        "SM_one_loop_alpha_Y_inv_at_MPl": rnd(sm["M_Pl=1.22089e19"]["alpha_Y_inv"], 5),
        "largest_lam_star_at_SM_and_SM+3nuR_fixed_points": rnd(lam_sm_max, 5),
        "all_matter_dressed_lam_star_below_1/8 (smallest sign threshold among the formulas)":
            bool(lam_all_max < 0.125),
        "SM_f_g_nonnegative_in_all_combinations": bool(min(sm_comp) >= 0),
        "SM_bound_satisfied_in_all_combinations": bool(min(sm_comp) >= fg_req),
        "SM_smallest_margin_f_g_over_required": rnd(min(sm_comp) / fg_req, 4),
        "SM_smallest_margin_at": [sm_trip[i_min][1], sm_trip[i_min][2]],
        "SM+3nuR_f_g_min_max": rnd([min(t[0] for t in smnu_trip), max(t[0] for t in smnu_trip)], 4),
        "SM+3nuR_bound_satisfied_in_all_combinations": bool(min(t[0] for t in smnu_trip) >= fg_req),
        "pure_gravity_f_g_min_max": rnd([min(pg_all), max(pg_all)], 4),
        "negative_f_g_cases_by_formula": neg_cases,
        "vanishing_f_g_cases_by_formula": zero_cases,
        "negative_f_g_cases_with_fixed_point_and_formula_from_the_same_flow": neg_self_consistent,
        "self_consistent_evaluations": self_consistent_rows,
        "per_formula_spread_over_gravity_schemes": per_formula,
        "infrared_focusing": {
            "relation": "1/g_Y(173 GeV)^2 = 1/g_Y*^2 + b_Y ln(M_Pl/173 GeV)/(8 pi^2)",
            "b_Y ln(M_Pl/173 GeV)/(8 pi^2)": rnd(ir_log, 5),
            "critical_g_Y(173GeV)_range_for_f_g_in_[required, infinity)": rnd([gY_173, lmax_ir], 4),
            "largest_possible_excess_over_observed": rnd(lmax_ir / gY_173 - 1, 3),
            "excess_of_Eichhorn_Versteegen_value_(from 2.73, -3.76)": rnd(ev_ir / gY_173 - 1, 3)},
        "observed_g_Y(173GeV)_one_loop_from_MZ_inputs": rnd(gY_173, 4),
    }
    out["summary"] = summary
    rc.add(f"G3 f_g >= required value at every SM-dressed and SM+3nu_R-dressed fixed point, in all "
           f"{len(sm_comp)} + {len(smnu_trip)} scheme x formula combinations evaluated", "NUMERICAL", value=summary,
           passed=bool(summary["SM_bound_satisfied_in_all_combinations"]
                       and summary["SM+3nuR_bound_satisfied_in_all_combinations"]), hard=False,
           detail="f_g > 0 at every matter-dressed fixed point in every formula evaluated (non-abelian "
                  "asymptotic freedom preserved): the largest lam* among them is %.4g (type-II matter) / %.4g "
                  "(type-I matter), below the smallest sign threshold 1/8 of the formulas.  The SIZE of f_g "
                  "varies by a factor %.0f between formulas and schemes; the SM value alpha_Y^-1(M_Pl) = %.2f "
                  "satisfies the bound in all of them (smallest margin: factor %.2f), i.e. the bound is not "
                  "saturated and nothing is predicted.  Statement scoped to the combinations evaluated; all but "
                  "the EV/EV pairs insert a fixed point of one flow into the formula of another."
                  % (lam_sm_max["type-II matter"], lam_sm_max["type-I matter"], max(sm_comp) / min(sm_comp),
                     sm["M_Pl=1.22089e19"]["alpha_Y_inv"], min(sm_comp) / fg_req))
    rc.add("G4 for PURE gravity no scheme-independent sign of f_g is established: every negative value "
           "in the table comes from inserting a fixed point of one flow into the f_g formula of another; "
           "the one self-consistent evaluation (Eichhorn-Versteegen flow and formula) is positive",
           "NUMERICAL",
           value={"negative_f_g_by_formula": neg_cases, "exactly_zero_f_g_by_formula": zero_cases,
                  "negative_cases_from_one_flow": neg_self_consistent,
                  "self_consistent_evaluations": self_consistent_rows,
                  "lam_star_values": {k: v[1] for k, v in lit_fps.items()},
                  "within_source_thresholds": {"CE17/EV17/EH17": "f_g ~ (1 - 4 lam): sign change at lam = 1/4",
                                               "FLP11 (optimised, sharp)": "I0 >= 0 iff lam <= 1/8 (check G0)"}},
           passed=bool(len(neg_cases) > 0 and not neg_self_consistent
                       and all(min(v.values()) > 0 for v in self_consistent_rows.values())
                       and len(self_consistent_rows) >= 1),
           hard=False,
           detail="lam* = 0.193 (Ia), 0.092 (II), 0.172 (Ib), 0.218 (BMS) < 1/4 < 0.274 (III), 0.330 "
                  "(Lauscher-Reuter R^2); Litim's alpha->infinity fixed point has lam* = 1/4 exactly; with the "
                  "FLP threshold 1/8 several more turn negative.  The RG-improved Daum-Harst-Reuter expression "
                  "(4.31) additionally has a pole (1 - 3g/(2 pi) - 2 lam g/pi = 0).  Because every "
                  "negative case mixes schemes, this is a scheme-spread evaluation, NOT a demonstration that "
                  "f_g is negative in any consistent computation (regraded from REFUTED_OR_OBSTRUCTION).")
    verdict = ("BOUND, scheme dependent; not a prediction. (i) Sign: f_g > 0 in all %d SM-dressed "
               "scheme x formula combinations evaluated -> asymptotic freedom of SU(2), SU(3) preserved and a "
               "UV-complete U(1) possible. (ii) Bound: alpha_Y^-1(M_Pl) >= b_Y/(4 pi f_g); the SM one-loop "
               "value %.2f satisfies it in all combinations (smallest margin: factor %.2f). (iii) A prediction "
               "of alpha_Y would need f_g = %.4g exactly; computed values range over [%.3g, %.3g]. (iv) The "
               "often-quoted closeness of the critical IR value to the observed g_Y is largely infrared "
               "focusing: ANY f_g above the required value maps to g_Y(173 GeV) in [%.4f, %.4f]. (v) The "
               "existing lab's benchmark f_g g_N* = 0.03 x %.4f was arbitrary; its alpha_Y*^-1 = %.1f lies %s "
               "(computed spread of alpha_Y*^-1: [%.3g, %.3g])."
               % (len(sm_comp), sm["M_Pl=1.22089e19"]["alpha_Y_inv"], min(sm_comp) / fg_req, fg_req,
                  min(sm_comp), max(sm_comp), gY_173, lmax_ir, gN_lab, lab_alpha_inv,
                  summary["existing_lab_benchmark"]["position"], sm_alpha_range[0], sm_alpha_range[1]))
    out["verdict"] = verdict
    rc.add("G5 status of the U(1) statement: prediction, bound, or numerology?", "NUMERICAL",
           value=verdict, passed=None)
    # reproduce EV: g_Y* = 1.05 and g_Y,IR = 0.487 from (G*, Lambda*) = (2.73, -3.76)
    fg_ev = fg_formulas(2.73, -3.76)[FG_EV]
    uev = u1(fg_ev)
    ir_pl = uev["g_Y_IR_173GeV_on_critical_trajectory"]
    ir_red = u1(fg_ev, MPL_REDUCED)["g_Y_IR_173GeV_on_critical_trajectory"]
    out["EV_reproduction"] = {"f_g": fg_ev, **uev, "g_Y_IR_with_reduced_MPl": ir_red}
    rc.add("G6 reproduction of Eichhorn-Versteegen (4.10): g_Y* = 1.05 from (G*, Lambda*) = (2.73, -3.76)",
           "NUMERICAL", value={"f_g": rnd(fg_ev, 5), "g_Y_star": rnd(uev["g_Y_star"], 5), "published": 1.05},
           tolerance="rounding at 2 decimals", passed=bool(pub_match(uev["g_Y_star"], 1.05, 2)),
           hard=True, reference="arXiv:1709.07252 eqs. (4.6),(4.7),(4.10)")
    rc.add("G6' Eichhorn-Versteegen's infrared value g_Y(IR) = 0.487 lies between the one-loop values obtained "
           "here with the two usual matching scales (M_Pl and reduced M_Pl)", "NUMERICAL",
           value={"with_M_Pl": rnd(ir_pl, 5), "with_reduced_M_Pl": rnd(ir_red, 5), "published": 0.487},
           tolerance="bracketing by the two matching scales (their matching scale and loop order are not "
                     "specified, so no closer comparison is meaningful)",
           passed=bool(min(ir_pl, ir_red) <= 0.487 <= max(ir_pl, ir_red)), hard=False,
           reference="arXiv:1709.07252 eq. (4.11)",
           detail="Criterion changed in the repair: the builder used |difference| < 0.005 with M_Pl, a tolerance "
                  "set after seeing the value 0.4846; the bracketing criterion needs no tuned number.")
    return out


# =============================================================================
# MODULE Q : quadratic gravity
# =============================================================================
def ricci_flat_traces():
    """Exact integer arithmetic for proof [P-Q1](b).  Builds explicit Ricci-flat
    algebraic curvature tensors in four Euclidean dimensions,
        R_abcd = A_ij S^i_ab S^j_cd + B_ij T^i_ab T^j_cd ,
    S^i (T^i) the three self-dual (anti-self-dual) two-forms with entries 0, +-1 and
    A, B symmetric traceless integer 3x3 matrices, verifies the Riemann symmetries,
    the cyclic identity and Ricci-flatness entry by entry, and evaluates
        tr_V Omega^2,  tr_Sym Omega^2,  tr_Sym E^2   with (E h)_ab = 2 R_acbd h_cd
    in units of Riem^2 = R_abcd R_abcd.  Completeness of the test: these traces are
    O(4)-invariant quadratic forms on the space of Weyl tensors W+ (+) W-, which is a
    sum of two inequivalent irreducible SO(4) modules; by Schur's lemma each form is
    a |W+|^2 + b |W-|^2.  One purely self-dual and one purely anti-self-dual tensor
    fix a and b; a mixed tensor is evaluated in addition."""
    def two_form(entries):
        F = np.zeros((4, 4), dtype=np.int64)
        for (a, b, s) in entries:
            F[a, b] += s
            F[b, a] -= s
        return F

    S = [two_form([(0, 1, 1), (2, 3, 1)]), two_form([(0, 2, 1), (3, 1, 1)]), two_form([(0, 3, 1), (1, 2, 1)])]
    T = [two_form([(0, 1, 1), (2, 3, -1)]), two_form([(0, 2, 1), (3, 1, -1)]), two_form([(0, 3, 1), (1, 2, -1)])]
    A = np.array([[1, 2, 0], [2, -3, 1], [0, 1, 2]], dtype=np.int64)
    B = np.array([[2, -1, 3], [-1, 1, 0], [3, 0, -3]], dtype=np.int64)
    Z = np.zeros((3, 3), dtype=np.int64)
    eye = np.eye(4, dtype=np.int64)
    res = {}
    ok = True
    for label, (a_, b_) in (("self-dual", (A, Z)), ("anti-self-dual", (Z, B)), ("mixed", (A, B))):
        R = np.zeros((4, 4, 4, 4), dtype=np.int64)
        for i in range(3):
            for j in range(3):
                R += a_[i, j] * np.einsum("ab,cd->abcd", S[i], S[j]) + b_[i, j] * np.einsum("ab,cd->abcd", T[i], T[j])
        sym_ok = bool(np.array_equal(R, -R.transpose(1, 0, 2, 3)) and np.array_equal(R, -R.transpose(0, 1, 3, 2))
                      and np.array_equal(R, R.transpose(2, 3, 0, 1)))
        cyc_ok = bool(not np.any(R + R.transpose(0, 2, 3, 1) + R.transpose(0, 3, 1, 2)))
        ricci_ok = bool(not np.any(np.einsum("acbc->ab", R)))
        riem2 = int(np.einsum("abcd,abcd->", R, R))
        # vectors: (Omega_mn)^a_b = R_abmn
        trV = int(np.einsum("abmn,bamn->", R, R))
        # two-tensors h_ab: (Omega_mn h)_ab = R_acmn h_cb + R_bcmn h_ac ; index pairs (ab),(cd) -> 16 x 16
        O = (np.einsum("acmn,bd->mnabcd", R, eye) + np.einsum("bdmn,ac->mnabcd", R, eye)).reshape(4, 4, 16, 16)
        O2 = np.zeros((16, 16), dtype=np.int64)
        for m in range(4):
            for n in range(4):
                O2 += O[m, n] @ O[m, n]
        E = (2 * np.einsum("acbd->abcd", R)).reshape(16, 16)
        E2 = E @ E

        def tr_sym(M):
            # trace over symmetric two-tensors: (1/2) sum_ab ( M[(ab),(ab)] + M[(ab),(ba)] )
            M4 = M.reshape(4, 4, 4, 4)
            twice = int(np.einsum("abab->", M4) + np.einsum("abba->", M4))
            return Fraction(twice, 2)

        trS_O2, trS_E2 = tr_sym(O2), tr_sym(E2)
        good = bool(sym_ok and cyc_ok and ricci_ok and riem2 > 0 and trV == -riem2
                    and trS_O2 == -6 * riem2 and trS_E2 == 3 * riem2)
        ok = ok and good
        res[label] = {"Riemann_symmetries": sym_ok, "cyclic_identity": cyc_ok, "Ricci_flat": ricci_ok,
                      "Riem^2": riem2, "tr_V Omega^2 / Riem^2": str(Fraction(trV, riem2)),
                      "tr_Sym Omega^2 / Riem^2": str(trS_O2 / riem2), "tr_Sym E^2 / Riem^2": str(trS_E2 / riem2),
                      "as_expected(-1,-6,3)": good}
    # Riem^2 coefficients of tr b_4 on a Ricci-flat background: dim/180 + (1/12) tr Omega^2 + (1/2) tr E^2
    vec = Fraction(4, 180) + Fraction(1, 12) * (-1)
    ten = Fraction(10, 180) + Fraction(1, 12) * (-6) + Fraction(1, 2) * 3
    return ok, res, vec, ten


def module_Q1(rc: Receipt, mode: str) -> dict:
    print("\n=== MODULE Q1 : one-loop higher-derivative gravity (Codello-Percacci) ===", flush=True)
    out = {}
    lam, om, th, G, L = sp.symbols("lambda omega theta G Lambda", real=True)
    k = 1 / (4 * sp.pi) ** 2
    q = (83 + 70 * om + 8 * om**2) / (18 * sp.pi)
    b_lam = -k * sp.Rational(133, 10) * lam**2
    b_om = -k * (25 + 1098 * om + 200 * om**2) / 60 * lam
    b_th = k * 7 * (56 - 171 * th) / 90 * lam
    b_L = (-2 * L + k * ((1 + 20 * om**2) / (256 * sp.pi * G * om**2) * lam**2
                         + (1 + 86 * om + 40 * om**2) / (12 * om) * lam * L)
           - (1 + 10 * om**2) / (64 * sp.pi**2 * om) * lam + 2 * G / sp.pi - q * G * L)
    b_G = 2 * G - k * (3 + 26 * om - 40 * om**2) / (12 * om) * lam * G - q * G**2
    betas = [b_lam, b_om, b_th, b_G, b_L]
    varz = [lam, om, th, G, L]

    # Q1a cross-source consistency of the three universal beta functions
    c2_run = sp.simplify(sp.diff(1 / (2 * lam), lam) * b_lam / k)              # d_t (1/(2 lam))
    r2_run = sp.simplify((sp.diff(-om / (3 * lam), lam) * b_lam + sp.diff(-om / (3 * lam), om) * b_om) / k)
    e_run = sp.simplify((sp.diff(th / lam, lam) * b_lam + sp.diff(th / lam, th) * b_th) / k)
    xi = sp.Symbol("xi")
    b_xi_from_cp = sp.simplify((sp.diff(-3 * lam / om, lam) * b_lam + sp.diff(-3 * lam / om, om) * b_om) / k)
    b_xi_dep = -(10 * lam**2 - 5 * lam * xi + sp.Rational(5, 36) * xi**2)
    ok_a = (c2_run == sp.Rational(133, 20)
            and sp.simplify(r2_run - (sp.Rational(10, 9) * om**2 + sp.Rational(5, 3) * om + sp.Rational(5, 36))) == 0
            and sp.simplify(e_run - sp.Rational(196, 45)) == 0
            and sp.simplify(b_xi_from_cp - b_xi_dep.subs(xi, -3 * lam / om)) == 0)
    rc.add("Q1a the printed (lambda, omega, theta) beta functions are equivalent to the classic "
           "coefficients beta_2 = 133/20 (C^2), beta_3 = 10 w^2/9 + 5 w/3 + 5/36 (R^2), |beta_1| = 196/45 "
           "(Euler), and to the xi-form of de Berredo-Peixoto-Shapiro eq.(40) / DEP eq.(43)", "THEOREM",
           value={"d_t[1/(2 lam)] (4pi)^2": str(c2_run), "d_t[-omega/(3 lam)] (4pi)^2": str(sp.expand(r2_run)),
                  "d_t[theta/lam] (4pi)^2": str(e_run)}, passed=bool(ok_a), hard=True,
           reference="hep-th/0607128 eqs. (7a)-(7c); hep-th/0412249 eqs. (38),(40); arXiv:1311.2898 eq. (43)",
           detail="Algebraic identity between three independently printed sources (exact, sympy).  The "
                  "coefficients 133/10, (25,1098,200)/60, 7(56,171)/90 themselves are LITERATURE: the one-loop "
                  "divergences of fourth-order gravity were NOT recomputed here.")

    # Q1a' Ricci-flat count of the Riem^2 coefficient (proof [P-Q1](b)), exact integer arithmetic
    rf_ok, rf_res, c_vec, c_ten = ricci_flat_traces()
    total_hd = 2 * c_ten - 2 * c_vec - 1 * c_vec          # two tensor factors, FP ghosts (-2), third ghost (-1)
    total_eh = c_ten - 2 * c_vec                          # Einstein gravity: one tensor factor, FP ghosts
    riem2_bms = sp.Rational(1, 180) * 2 + sp.Rational(10, 9) * 2 - sp.Rational(2, 360) + sp.Rational(2, 30)
    e_coeff = sp.Rational(133, 20) - sp.Rational(413, 180)
    q1a2 = {
        "explicit_Ricci_flat_tensors": rf_res,
        "vector_operator_Riem^2_coefficient": str(c_vec), "Lichnerowicz_tensor_operator_Riem^2_coefficient": str(c_ten),
        "fourth_order_gravity: 2 x tensor + 2 x |vector| (FP ghosts) + 1 x |vector| (third ghost)": str(total_hd),
        "Einstein_gravity: tensor + 2 x |vector|": str(total_eh),
        "second_route_sum_of_BMS_(B14)_coefficients": str(riem2_bms),
        "133/20 - 196/45": str(sp.Rational(133, 20) - sp.Rational(196, 45)),
        "133/20 + 196/45": str(sp.Rational(133, 20) + sp.Rational(196, 45)),
        "implied_running_of_the_Euler_coefficient = 413/180 - 133/20": str(-e_coeff),
    }
    ok_a2 = bool(rf_ok and c_vec == Fraction(-11, 180) and c_ten == Fraction(190, 180)
                 and total_hd == Fraction(413, 180) and total_eh == Fraction(53, 45)
                 and riem2_bms == sp.Rational(413, 180)
                 and sp.Rational(133, 20) - sp.Rational(196, 45) == sp.Rational(413, 180)
                 and e_coeff == sp.Rational(196, 45))
    out["riem2_count"] = q1a2
    rc.add("Q1a' Ricci-flat heat-kernel count: the coefficient of Riem^2 runs with 413/180 = (2 x 190 + 22 "
           "+ 11)/180 = 133/20 - 196/45 (Einstein gravity: 212/180 = 53/45), so the Euler coefficient runs "
           "with -196/45", "THEOREM", value=q1a2, passed=ok_a2, hard=True,
           reference="proof [P-Q1](b) in the module docstring; hep-th/0412249 eq. (38); arXiv:0902.4630 (B14)",
           detail="Exact integer/rational arithmetic: tr Omega^2 and tr E^2 are evaluated on three explicit "
                  "Ricci-flat curvature tensors (self-dual, anti-self-dual, mixed), which by Schur's lemma "
                  "fixes them on all Ricci-flat backgrounds.  Structural inputs NOT re-derived: factorisation "
                  "of the fourth-order graviton operator into two second-order tensor operators and the ghost "
                  "weights (-2 Faddeev-Popov, -1 third ghost).")
    out["euler_sign_convention"] = {
        "computed_here": "d_t[coefficient of E in the action] (4 pi)^2 = -196/45 when the C^2 coefficient runs "
                         "with +133/20 (check Q1a'); Codello-Percacci's eqs. (7a),(7c) give d_t[theta/lambda] "
                         "(4 pi)^2 = +196/45 (check Q1a).  Hence (7c) with theta* = +56/171 describes an "
                         "action term -(theta/lambda) E.",
        "read_in_sources (not proved here)": {
            "hep-th/0607128 eq. (1)": "prints + (theta/lambda) E",
            "hep-th/0412249 eqs. (1),(38),(40)": "action - (1/rho) E; counterterm +(133/20) C^2 - (196/45) E; "
                                                "d rho/dt = -(196/45) rho^2; theta = lambda/rho then gives "
                                                "exactly (7c)",
            "arXiv:0902.4630 eq. (25)": "prints the same plus sign as hep-th/0607128 eq. (1)",
            "who_read_them": "builder (arXiv PDF) and independently the verifier (ar5iv)"},
        "consequence": "under the action as printed in hep-th/0607128 eq. (1) the fixed point would read "
                       "theta* = -56/171; magnitudes, G*, Lambda*, omega* and all exponents are unaffected "
                       "(the Euler term is topological in D = 4)."}
    rc.add("Q1a'' the Euler-term sign in the printed actions (hep-th/0607128 eq. 1 and arXiv:0902.4630 eq. 25: "
           "+(theta/lambda) E; hep-th/0412249: -(1/rho) E)", "LITERATURE",
           value=out["euler_sign_convention"], passed=None,
           reference="hep-th/0607128 eq. (1),(7c); hep-th/0412249 eqs. (1),(38),(40); arXiv:0902.4630 eq. (25)",
           detail="A reading of printed equations, not a computation.  Only the sign convention of theta is at "
                  "stake.")

    # Q1b fixed points.  (i) literal zero set at lambda = 0 is a two-parameter family; (ii) reduced flow
    fam = {lam: 0, G: 2 / q, L: 1 / (sp.pi * q)}
    fam_resid = [sp.simplify(b.subs(fam)) for b in betas]
    family_ok = all(r == 0 for r in fam_resid)
    red_om = sp.cancel(b_om / (k * lam))                    # d omega / ds ,  ds = lambda dt/(4 pi)^2
    red_th = sp.cancel(b_th / (k * lam))                    # d theta / ds
    red_lam = sp.cancel(b_lam / (k * lam**2))               # d ln(lambda) / ds = -133/10
    om_roots = sorted(sp.solve(sp.Eq(red_om, 0), om), key=lambda r: float(r))          # [-5.467, -0.0228]
    th_roots = sp.solve(sp.Eq(red_th, 0), th)
    GL_sol = sp.solve([sp.cancel(b_G.subs(lam, 0) / G), b_L.subs(lam, 0)], [G, L], dict=True)
    closed_ok = bool(len(om_roots) == 2 and len(th_roots) == 1 and th_roots[0] == sp.Rational(56, 171)
                     and all(any(sp.simplify(w - (-549 + s_ * 7 * sp.sqrt(6049)) / 200) == 0 for s_ in (1, -1))
                             for w in om_roots)
                     and len(GL_sol) == 1 and sp.simplify(GL_sol[0][G] - 2 / q) == 0
                     and sp.simplify(GL_sol[0][L] - 1 / (sp.pi * q)) == 0
                     and red_lam == sp.Rational(-133, 10))
    th_star = th_roots[0]
    xl = sp.Symbol("l")
    fps = []
    for w in om_roots:
        qs = sp.simplify(q.subs(om, w))
        Gs = sp.simplify(GL_sol[0][G].subs(om, w))
        Ls = sp.simplify(GL_sol[0][L].subs(om, w))
        sub = {lam: 0, om: w, th: th_star, G: Gs, L: Ls}
        J = sp.Matrix(5, 5, lambda i, j: sp.diff(betas[i], varz[j])).subs(sub).applyfunc(sp.simplify)
        cp = sp.factor(J.charpoly(xl).as_expr())
        cp_ok = bool(sp.simplify(sp.expand(cp - xl**3 * (xl + 2) * (xl + 4))) == 0)
        # marginal sector in the reduced RG time s
        dw = sp.simplify(sp.diff(red_om, om).subs(om, w))
        dth = sp.simplify(sp.diff(red_th, th))
        p_om = sp.simplify(-dw / (-red_lam))               # delta omega ~ t^(-p_om)
        p_th = sp.simplify(-dth / (-red_lam))
        fps.append({
            "omega_star": str(w), "omega_star_float": float(w), "theta_star": str(th_star),
            "q_star": float(qs), "G_star": float(Gs), "Lambda_star": float(Ls),
            "G_star_Lambda_star": float(Gs * Ls),
            "zero_of_reduced_flow": bool(sp.simplify(red_om.subs(om, w)) == 0 and red_th.subs(th, th_star) == 0),
            "characteristic_polynomial_of_stability_matrix": str(cp),
            "characteristic_polynomial_is_l^3(l+2)(l+4)": cp_ok,
            "power_law_exponents_(minus nonzero roots)": sorted([-int(r_) for r_ in sp.roots(sp.Poly(cp, xl)) if r_ != 0],
                                                               reverse=True),
            "multiplicity_of_the_zero_eigenvalue": int(sp.roots(sp.Poly(cp, xl)).get(sp.Integer(0), 0)),
            "marginal_sector": {
                "lambda": "d ln(lambda)/ds = %s < 0: lambda(t) ~ (4 pi)^2/(13.3 t), asymptotically free "
                          "(marginally relevant) for lambda > 0" % red_lam,
                "omega: delta_omega ~ t^(-p), p": str(p_om), "p_omega_float": float(p_om),
                "p_omega_equals_+sqrt(6049)/57": bool(sp.simplify(p_om - sp.sqrt(6049) / 57) == 0),
                "p_omega_equals_-sqrt(6049)/57": bool(sp.simplify(p_om + sp.sqrt(6049) / 57) == 0),
                "theta: delta_theta ~ t^(-p), p": str(p_th),
                "omega_direction_UV_attractive": bool(float(p_om) > 0),
                "theta_direction_UV_attractive": bool(float(p_th) > 0)},
        })
    out["literal_zero_set_at_lambda=0"] = {
        "statement": "beta_omega and beta_theta are proportional to lambda; at lambda = 0 all five beta functions "
                     "vanish on the two-parameter family (omega, theta) -> (0, omega, theta, 2/q(omega), "
                     "1/(pi q(omega))), q(omega) != 0",
        "residuals_on_the_family (symbolic in omega, theta)": [str(r) for r in fam_resid],
        "all_zero": bool(family_ok)}
    out["reduced_flow"] = {"d omega/ds": str(red_om), "d theta/ds": str(red_th), "d ln lambda/ds": str(red_lam),
                           "s": "ds = lambda dt/(4 pi)^2", "theta_star_solved": str(th_star),
                           "omega_star_solved": [str(w) for w in om_roots]}
    out["fixed_points"] = fps
    uvfp = fps[1]
    pub_ok = (pub_match_trunc(uvfp["omega_star_float"], -0.0228, 4)
              and pub_match(fps[0]["omega_star_float"], -5.467, 3)
              and pub_match(uvfp["G_star"], 1.389, 3) and pub_match(uvfp["Lambda_star"], 0.221, 3)
              and pub_match(uvfp["q_star"], 1.440, 3) and pub_match(uvfp["G_star_Lambda_star"], 0.307, 3))
    ok_b = bool(family_ok and closed_ok and pub_ok
                and all(f["zero_of_reduced_flow"] and f["characteristic_polynomial_is_l^3(l+2)(l+4)"]
                        and f["power_law_exponents_(minus nonzero roots)"] == [4, 2] for f in fps)
                and uvfp["marginal_sector"]["p_omega_equals_+sqrt(6049)/57"]
                and fps[0]["marginal_sector"]["p_omega_equals_-sqrt(6049)/57"]
                and uvfp["marginal_sector"]["theta: delta_theta ~ t^(-p), p"] == "1")
    rc.add("Q1b one-loop HD gravity: at lambda = 0 the literal zero set is a two-parameter family; the fixed "
           "points of the REDUCED flow d(omega, theta)/ds are omega* = (-549 +- 7 sqrt(6049))/200, "
           "theta* = 56/171 (both solved for), with G* = 2/q*, Lambda* = 1/(pi q*); characteristic polynomial "
           "of the stability matrix l^3 (l+2)(l+4)", "THEOREM",
           value={"literal_zero_set": out["literal_zero_set_at_lambda=0"], "reduced_flow": out["reduced_flow"],
                  "fixed_points": fps}, passed=ok_b, hard=True,
           reference="hep-th/0607128 eqs. (7)-(10)",
           detail="Exact (sympy) given the printed one-loop beta functions (one loop in the higher-derivative "
                  "couplings, cutoff-induced terms for G and Lambda).  The zeros are found by solving "
                  "beta_omega/lambda = 0 and beta_theta/lambda = 0; the residuals of beta_omega, beta_theta at "
                  "lambda = 0 are NOT used (they vanish for every omega, theta).  Reproduces the printed "
                  "omega* = (-5.467, -0.0228), q* = 1.440, G* = 1.389, Lambda* = 0.221, Lambda* G* = 0.307.")
    n_marg_uv = (int(bool(red_lam < 0)) + int(bool(uvfp["marginal_sector"]["omega_direction_UV_attractive"]))
                 + int(bool(uvfp["marginal_sector"]["theta_direction_UV_attractive"])))
    ok_c = bool(red_lam < 0 and uvfp["marginal_sector"]["omega_direction_UV_attractive"]
                and uvfp["marginal_sector"]["theta_direction_UV_attractive"]
                and not fps[0]["marginal_sector"]["omega_direction_UV_attractive"]
                and uvfp["power_law_exponents_(minus nonzero roots)"] == [4, 2]
                and uvfp["multiplicity_of_the_zero_eigenvalue"] == 3 and n_marg_uv == 3)
    rc.add("Q1c relevant directions at the one-loop UV fixed point (omega* = -0.0228): 2 power-law "
           "relevant (exponents exactly 4 and 2, the canonical dimensions) + 3 marginal directions that "
           "are UV-attractive at second order (lambda asymptotically free; omega, theta approach their "
           "fixed values like t^(-sqrt(6049)/57) = t^-1.364 and t^-1): the fixed point is UV-attractive in all "
           "5 couplings, so ALL couplings of the truncation are free parameters", "THEOREM",
           value={"power_law_relevant": len(uvfp["power_law_exponents_(minus nonzero roots)"]),
                  "marginal_directions (multiplicity of the zero eigenvalue)": uvfp["multiplicity_of_the_zero_eigenvalue"],
                  "marginal_directions_UV_attractive_at_second_order": n_marg_uv,
                  "irrelevant": 5 - len(uvfp["power_law_exponents_(minus nonzero roots)"]) - n_marg_uv,
                  "p_omega": uvfp["marginal_sector"]["omega: delta_omega ~ t^(-p), p"],
                  "p_omega_float": uvfp["marginal_sector"]["p_omega_float"],
                  "p_theta": uvfp["marginal_sector"]["theta: delta_theta ~ t^(-p), p"],
                  "p_omega_at_the_other_root": fps[0]["marginal_sector"]["omega: delta_omega ~ t^(-p), p"]},
           passed=ok_c, hard=True, reference="hep-th/0607128 ('UV-attractive in all five couplings')",
           detail="Signs computed from the reduced flow.  The other root omega* = -5.467 is UV-repulsive in "
                  "omega and has q* < 0, i.e. G* < 0.  No predictivity is gained at this order: contrast with "
                  "the non-perturbative R^2+C^2 result (Q2), 3 relevant + 1 irrelevant.")

    # Q1d numerical check of 5-dimensional UV attractivity + basin boundary
    f_num = sp.lambdify(varz, betas, "numpy")
    star = np.array([0.0, uvfp["omega_star_float"], float(th_star), uvfp["G_star"], uvfp["Lambda_star"]])
    rng = np.random.default_rng(SEED + 1)
    ntraj = {"quick": 6, "standard": 48, "full": 1000}[mode]
    T_end = {"quick": 1e4, "standard": 1e5, "full": 1e6}[mode]
    t_eval = [T_end / 100, T_end / 10, T_end]
    conv = 0
    n_int_fail = 0
    n_not_monotone = 0
    slopes = []
    worst_final = 0.0
    for _ in range(ntraj):
        y0 = [10 ** rng.uniform(-1.3, 0.3), -(10 ** rng.uniform(-2.5, 0.0)), rng.uniform(-1, 1),
              rng.uniform(0.3, 3.0), rng.uniform(-0.3, 0.6)]
        sol = solve_ivp(lambda t, y: f_num(*y), (0, T_end), y0, method="LSODA", t_eval=t_eval,
                        rtol=1e-10, atol=1e-13)
        if not sol.success or sol.y.shape[1] != 3:
            n_int_fail += 1
            continue
        dist = np.linalg.norm(sol.y.T - star, axis=1)
        if dist[2] < dist[1] < dist[0]:
            conv += 1
            slopes.append(math.log(dist[2] / dist[1]) / math.log(10.0))
        else:
            n_not_monotone += 1
        worst_final = max(worst_final, float(dist[2]))
    # basin boundary: q(omega) < 0 between its two roots -> G blows up in finite RG time
    q_roots = sorted(float(r) for r in sp.solve(sp.Eq(83 + 70 * om + 8 * om**2, 0), om))
    yb = [0.3, -2.0, 0.3, 1.0, 0.1]
    blow_events = lambda t, y: y[3] - 1e6
    blow_events.terminal = True
    solb = solve_ivp(lambda t, y: f_num(*y), (0, 50.0), yb, method="LSODA", events=blow_events,
                     rtol=1e-9, atol=1e-12)
    blew = len(solb.t_events[0]) > 0
    out["uv_attractivity_numerics"] = {
        "n_trajectories": ntraj, "n_converging_monotonically": conv,
        "n_integration_failures": n_int_fail, "n_not_monotone": n_not_monotone, "T_end": T_end,
        "mean_log10_distance_slope_last_decade": float(np.mean(slopes)) if slopes else None,
        "std_of_slope_over_trajectories": float(np.std(slopes)) if slopes else None,
        "worst_final_distance": worst_final,
        "q_negative_for_omega_in": q_roots,
        "blow_up_example_omega0=-2": {"G_reached_1e6": bool(blew),
                                      "at_t": float(solb.t_events[0][0]) if blew else None}}
    rc.add("Q1d numerical integration of the 5-coupling flow towards the UV from random initial data "
           "(lambda0 in [0.05,2], omega0 in [-1,-0.003], theta0 in [-1,1], G0 in [0.3,3], Lambda0 in "
           "[-0.3,0.6]): all trajectories converge to the fixed point, distance ~ 1/t", "NUMERICAL",
           value=out["uv_attractivity_numerics"], tolerance="slope -1 +- 0.1 expected (log approach)",
           passed=bool(conv == ntraj and slopes and abs(np.mean(slopes) + 1.0) < 0.1 and blew), hard=False,
           detail="Integration failures and non-monotone trajectories are counted, not skipped.  Also "
                  "recorded: the basin is NOT global.  q(omega) < 0 between its roots, where G-tilde diverges "
                  "at finite RG time before omega (which runs only logarithmically) can reach omega* "
                  "(example omega0 = -2).")

    # Q1e minimally coupled matter added to the one-loop system (type II; coefficients from the engine)
    NS, ND, NV = sp.symbols("N_S N_D N_V", nonnegative=True)
    one = sp.Integer(1)
    z5 = (0, 0, 0, 0, 0)
    A0m, A1m = eh_coeffs(sp.Integer(4), sp.Integer(0), z5, NS, ND, NV, "II", "II", gam=sp.gamma, one=one)
    A0g, A1g = eh_coeffs(sp.Integer(4), sp.Integer(0), z5, 0, 0, 0, "II", "II", gam=sp.gamma, one=one)
    m1s = sp.expand(6 * (A1m - A1g))            # N_S + 2 N_D - 4 N_V
    m0s = sp.expand(2 * (A0m - A0g))            # N_S - 4 N_D + 2 N_V
    # module M: beta_g gains g^2 m1/(6 pi); beta_lam gains g lam m1/(6 pi) + g m0/(4 pi)
    bG_m = b_G.subs(lam, 0) + G**2 * m1s / (6 * sp.pi)
    bL_m = b_L.subs(lam, 0) + G * L * m1s / (6 * sp.pi) + G * m0s / (4 * sp.pi)
    q_eff = q - m1s / (6 * sp.pi)
    sol_m = sp.solve([sp.cancel(bG_m / G), bL_m], [G, L], dict=True)
    closed_m = bool(len(sol_m) == 1 and sp.simplify(sol_m[0][G] - 2 / q_eff) == 0
                    and sp.simplify(sol_m[0][L] - sol_m[0][G] * (8 + m0s) / (16 * sp.pi)) == 0)
    Jm = sp.Matrix([[sp.diff(bG_m, G), sp.diff(bG_m, L)], [sp.diff(bL_m, G), sp.diff(bL_m, L)]]).subs(
        {G: sol_m[0][G], L: sol_m[0][L]}).applyfunc(sp.simplify)
    exps_m = sorted([-e for e in Jm.eigenvals().keys()], key=lambda e: -float(e))
    jac_ok = bool(Jm[0, 0] == -2 and Jm[0, 1] == 0 and Jm[1, 1] == -4 and exps_m == [4, 2])
    c_lam = sp.Rational(133, 10) + NS / 60 + ND / 10 + NV / 5       # DEP eq. (43)-(45) (LITERATURE)
    c_xi2 = sp.Rational(5, 36) + NS / 72
    c_lam_pos = bool(all(c_lam.coeff(v) > 0 for v in (NS, ND, NV)) and c_lam.subs({NS: 0, ND: 0, NV: 0}) > 0)
    xr = sp.Symbol("x_r")   # x = xi/lambda ; omega = -3/x
    fp_x = sp.solve(sp.Eq(c_xi2 * xr**2 - (5 + c_lam) * xr + 10, 0), xr)
    mat = {}
    ok_models = True
    for name, model in (("pure gravity", PURE), ("SM", SM), ("SM + 3 nu_R", SM_NU)):
        sub = {NS: sp.Rational(model[0]), ND: sp.Rational(model[1]), NV: sp.Rational(model[2])}
        xs_ = sorted([sp.simplify(r.subs(sub)) for r in fp_x], key=lambda r: float(r))
        w_uv = -3 / xs_[1]                   # larger x <-> omega closest to 0 (UV-attractive branch)
        w_other = -3 / xs_[0]
        Gs = sp.simplify(sol_m[0][G].subs(sub).subs(om, w_uv))
        Ls = sp.simplify(sol_m[0][L].subs(sub).subs(om, w_uv))
        Jn = sp.Matrix([[sp.diff(bG_m, G), sp.diff(bG_m, L)], [sp.diff(bL_m, G), sp.diff(bL_m, L)]]).subs(sub).subs(
            {om: w_uv, G: Gs, L: Ls})
        ev_n = sorted([-complex(sp.N(e, 30)) for e in Jn.eigenvals().keys()], key=lambda t_: -t_.real)
        resid_n = max(abs(float(sp.N(bG_m.subs(sub).subs({om: w_uv, G: Gs, L: Ls}), 30))),
                      abs(float(sp.N(bL_m.subs(sub).subs({om: w_uv, G: Gs, L: Ls}), 30))))
        mat[name] = {"c_lambda": float(c_lam.subs(sub)),
                     "weyl_coupling_asymptotically_free": bool(c_lam.subs(sub) > 0),
                     "omega_star_uv": float(w_uv), "omega_star_other": float(w_other),
                     "q_eff": float(q_eff.subs(sub).subs(om, w_uv)),
                     "G_star": float(Gs), "Lambda_star": float(Ls),
                     "residual_of_(beta_G, beta_Lambda)_with_matter": resid_n,
                     "exponents_G_Lambda_from_the_2x2_Jacobian": [rnd(t_.real, 12) for t_ in ev_n],
                     "G_star_positive": bool(Gs > 0)}
        ok_models = (ok_models and c_lam.subs(sub) > 0 and resid_n < 1e-20 and Gs > 0
                     and abs(ev_n[0] - 4) < 1e-20 and abs(ev_n[1] - 2) < 1e-20)
    ok_e = bool(ok_models and closed_m and jac_ok and c_lam_pos and m1s == NS + 2 * ND - 4 * NV
                and m0s == NS - 4 * ND + 2 * NV
                and abs(mat["pure gravity"]["omega_star_uv"] - uvfp["omega_star_float"]) < 1e-12
                and abs(mat["pure gravity"]["G_star"] - uvfp["G_star"]) < 1e-12)
    out["with_matter"] = mat
    out["with_matter_general"] = {
        "m1_from_engine": str(m1s), "m0_from_engine": str(m0s),
        "G_star": "2/(q(omega*) - m1/(6 pi))", "Lambda_star": "G* (8 + m0)/(16 pi)",
        "closed_forms_equal_direct_solve": closed_m,
        "Jacobian_of_(beta_G, beta_Lambda)_at_the_fixed_point (symbolic in omega, N_S, N_D, N_V)": str(Jm.tolist()),
        "exponents (symbolic)": [str(e) for e in exps_m],
        "c_lambda": str(c_lam), "c_lambda_positive_for_all_matter_contents": c_lam_pos,
        "G_star_positive_iff": "N_S + 2 N_D - 4 N_V < 6 pi q(omega*)"}
    rc.add("Q1e one-loop HD gravity + minimally coupled matter (type II): the Weyl coupling stays "
           "asymptotically free for ANY matter content (coefficient 133/10 + N_S/60 + N_D/10 + N_V/5 > 0); "
           "G* = 2/(q* - (N_S+2N_D-4N_V)/(6 pi)), Lambda* = G*(8 + N_S - 4N_D + 2N_V)/(16 pi); the 2x2 "
           "Jacobian of (beta_G, beta_Lambda) is lower triangular with diagonal (-2, -4): exponents 4, 2",
           "THEOREM", value={"general": out["with_matter_general"], "models": mat}, passed=ok_e, hard=True,
           reference="arXiv:1311.2898 eqs. (43)-(45); arXiv:0805.2909 eq. (21); hep-th/0607128 eq. (8)",
           detail="Exact (sympy) given the printed one-loop gravity betas, the matter coefficients of the "
                  "lambda and xi flows quoted from arXiv:1311.2898 (LITERATURE) and the matter heat-kernel "
                  "terms N_S + 2 N_D - 4 N_V, N_S - 4 N_D + 2 N_V taken from the engine (check M0c).  The "
                  "exponents are computed from the Jacobian, both symbolically and at the three models; "
                  "(G*, Lambda*) are obtained by a direct solve and compared with the closed forms.")
    out["literature_not_obtained"] = {
        "Niedermaier PRL 103:101303 / Nucl.Phys.B833:226": "perturbative non-Gaussian fixed point for "
        "(g_N, lambda) with asymptotically free higher-derivative couplings; NOT obtained in any session and "
        "NOT compared.  No graded record is attached to it (see not_done)."}
    return out


def bms_build():
    """R + R^2 + C^2 on generic Einstein backgrounds, optimised cutoff: expansion
    coefficients of the two non-universal traces of arXiv:0902.4630 eq. (26),
    re-derived here from the trace formula with the heat-kernel coefficients (B14):
        S_2T = 1/2 Tr_2T[W_2(Delta)],   S_hh = 1/2 Tr_0[W_h(Delta)],
        Tr_s[W] = (4 pi)^-2 int ( Q_2[W] tr a_0 + Q_1[W] tr a_2 + Q_0[W] tr a_4 )."""
    g0, g1, g2, g3, d1, d2, d3 = sp.symbols("g0 g1 g2 g3 d1 d2 d3", real=True)
    r, z = sp.symbols("r z", real=True)
    gb = 2 * g2 - g3 / 3
    dgb = 2 * d2 - d3 / 3

    def Q(n, W):
        if n == 0:
            return W.subs(z, 0)
        return sp.integrate(sp.expand(z ** (n - 1) * sp.numer(W)), (z, 0, 1)) / sp.denom(W) / sp.gamma(n)

    def ser(e, kk):
        return sp.diff(e, r, kk).subs(r, 0) / sp.factorial(kk)

    # transverse-traceless sector (z < 1: P = 1, R_k = 1 - z, d_t R_k = 2, d_t P^2 = 4)
    N2 = 2 * d3 * (1 - z**2) + 8 * g3 - (d1 + 2 * g1 + dgb * r) * (1 - z) - 2 * (g1 + gb * r)
    D2 = 2 * g3 - (g1 + gb * r) - g1 * r / 2 - g0
    W2 = N2 / D2          # D2 is z-independent
    Q2, Q1, Q0 = Q(2, W2), Q(1, W2), Q(0, W2)
    Ct1 = 5 * ser(Q2, 0)
    Ct2 = 5 * ser(Q2, 1) - sp.Rational(5, 3) * ser(Q1, 0)
    Ct3 = ser(Q0, 0)
    Ct4 = 5 * ser(Q2, 2) - sp.Rational(5, 3) * ser(Q1, 1) - sp.Rational(29, 48) * ser(Q0, 0)
    # scalar (hh) sector
    Nh = 6 * d2 * (1 - z**2) + 24 * g2 + (d1 + 2 * g1 - 2 * d2 * r) * (1 - z) + 2 * (g1 - 2 * g2 * r)
    Dh = 6 * g2 + (g1 - 2 * g2 * r) + sp.Rational(2, 3) * g0
    Wh = Nh / Dh
    Q2, Q1, Q0 = Q(2, Wh), Q(1, Wh), Q(0, Wh)
    C1 = ser(Q2, 0)
    C2 = ser(Q2, 1) + ser(Q1, 0) / 6
    C3 = ser(Q0, 0)
    C4 = ser(Q2, 2) + ser(Q1, 1) / 6 + ser(Q0, 0) / 80
    syms = (g0, g1, g2, g3, d1, d2, d3)
    return syms, (C1, C2, C3, C4), (Ct1, Ct2, Ct3, Ct4)


def bms_transcribed(g0, g1, g2, g3, d1, d2, d3):
    """Direct transcription of arXiv:0902.4630 eqs. (C14), (C16) with (C8) for the
    optimised cutoff: Upsilon^p_{n,m} = 1/(Gamma(n+1) s^p),
    tilde-Upsilon^p_{n,m,l} = [int_0^1 z^(n-1) (1+z)^l (1-z) dz / Gamma(n)] / s^p."""
    R = sp.Rational
    It = {(1, 0): R(1, 2), (1, 1): R(2, 3), (2, 0): R(1, 6), (2, 1): R(1, 4)}

    def mk(s):
        Y = lambda n, p: 1 / (sp.factorial(n) * s**p)
        Yt = lambda n, l, p: It[(n, l)] / s**p
        return Y, Yt

    gb = 2 * g2 - g3 / 3
    dgb = 2 * d2 - d3 / 3
    s = 6 * g2 + g1 + R(2, 3) * g0
    Y, Yt = mk(s)
    C1 = 24 * g2 * Y(2, 1) + 2 * g1 * Y(2, 1) + 6 * d2 * Yt(2, 1, 1) + (2 * g1 + d1) * Yt(2, 0, 1)
    C2 = (4 * g2 * (12 * g2 * Y(2, 2) - Y(2, 1) + Y(1, 1) + g1 * Y(2, 2)) + R(1, 3) * g1 * Y(1, 1)
          - d2 * (2 * Yt(2, 0, 1) - 12 * g2 * Yt(2, 1, 2) - Yt(1, 1, 1))
          + (2 * g1 + d1) * (2 * g2 * Yt(2, 0, 2) + R(1, 6) * Yt(1, 0, 1)))
    C3 = ((12 * g2 + g1) * 2 + 6 * d2 + 2 * g1 + d1) / s
    C4 = (g2 * (96 * g2**2 * Y(2, 3) - 8 * g2 * (Y(2, 2) - Y(1, 2) - g1 * Y(2, 3))
                + R(2, 3) * (g1 * Y(1, 2) - Y(1, 1)))
          + d2 * (24 * g2**2 * Yt(2, 1, 3) - 2 * g2 * (2 * Yt(2, 0, 2) - Yt(1, 1, 2)) - R(1, 3) * Yt(1, 0, 1))
          + g2 * (2 * g1 + d1) * (4 * g2 * Yt(2, 0, 3) + R(1, 3) * Yt(1, 0, 2)) + C3 / 80)
    s = 2 * g3 - g1 - g0
    Y, Yt = mk(s)
    Ct1 = 40 * g3 * Y(2, 1) - 10 * g1 * Y(2, 1) + 10 * d3 * Yt(2, 1, 1) - 5 * (2 * g1 + d1) * Yt(2, 0, 1)
    Ct2 = (10 * gb * (4 * g3 * Y(2, 2) - Y(2, 1) - g1 * Y(2, 2))
           + 5 * g1 * (4 * g3 * Y(2, 2) + R(2, 3) * Y(1, 1) - g1 * Y(2, 2)) - R(40, 3) * g3 * Y(1, 1)
           + 5 * d3 * (2 * gb * Yt(2, 1, 2) + g1 * Yt(2, 1, 2) - R(2, 3) * Yt(1, 1, 1))
           - 5 * (2 * g1 + d1) * (gb * Yt(2, 0, 2) - R(1, 3) * Yt(1, 0, 1) + R(1, 2) * g1 * Yt(2, 0, 2))
           - 5 * dgb * Yt(2, 0, 1))
    Ct3 = ((4 * g3 - g1) * 2 + 2 * d3 - (2 * g1 + d1)) / s
    Ct4 = (5 * gb * g1 * (8 * g3 * Y(2, 3) - Y(2, 2) - 2 * g1 * Y(2, 3) + R(2, 3) * Y(1, 2))
           + R(10, 3) * gb * (Y(1, 1) - 4 * g3 * Y(1, 2)) - R(20, 3) * g1 * g3 * Y(1, 2)
           + 5 * gb**2 * (8 * g3 * Y(2, 3) - 2 * Y(2, 2) - 2 * g1 * Y(2, 3))
           + 5 * g1**2 * (2 * g3 * Y(2, 3) + R(1, 3) * Y(1, 2) - R(1, 2) * g1 * Y(2, 3))
           + 5 * (2 * g1 + d1) * (gb * (R(1, 3) * Yt(1, 0, 2) - g1 * Yt(2, 0, 3) - gb * Yt(2, 0, 3))
                                  + R(1, 6) * g1 * Yt(1, 0, 2) - R(1, 4) * g1**2 * Yt(2, 0, 3))
           + 5 * d3 * (gb * (2 * gb * Yt(2, 1, 3) + 2 * g1 * Yt(2, 1, 3) - R(2, 3) * Yt(1, 1, 2))
                       - R(1, 3) * g1 * Yt(1, 1, 2) + R(1, 2) * g1**2 * Yt(2, 1, 3))
           - 5 * dgb * (gb * Yt(2, 0, 2) + R(1, 2) * g1 * Yt(2, 0, 2) - R(1, 3) * Yt(1, 0, 1))
           - R(29, 48) * Ct3)
    return (C1, C2, C3, C4), (Ct1, Ct2, Ct3, Ct4)


_BMS_CACHE = {}


def bms_system():
    """The four implicit flow equations F_i(g, gdot; n_s) = 0 of arXiv:0902.4630 eq. (29)
    (optimised cutoff, n_s minimally coupled scalars), assembled from the re-derived
    trace coefficients of bms_build().  F is linear in the scale derivatives gdot
    (hard check Q2a'), so the explicit beta functions are beta = -(dF/dgdot)^-1 F(g, 0)
    and, at a zero of F(g, 0), d beta/dg = -(dF/dgdot)^-1 dF/dg (implicit-function
    theorem, exact derivatives).  Built once per process."""
    if "sys" in _BMS_CACHE:
        return _BMS_CACHE["sys"]
    syms, C, Ct = bms_build()
    g0, g1, g2, g3, d1, d2, d3 = syms
    d0 = sp.Symbol("d0", real=True)
    nsym = sp.Symbol("n_s", real=True)
    K1 = 1 / (4 * sp.pi) ** 2
    R = sp.Rational
    # Litim threshold functions at zero argument: Phi^p_n(0) = 1/Gamma(n+1); phi = 2
    P12, P11, P22, P21, P32, phi = R(1, 2), sp.Integer(1), R(1, 2), sp.Integer(1), R(1, 2), sp.Integer(2)
    rhs0 = -4 * g0 + K1 / 2 * (C[0] + Ct[0] + (2 * nsym - 8) * P12)
    rhs1 = -2 * g1 + K1 / 2 * (C[1] + Ct[1] + (nsym - 7) / 3 * P11 - R(2, 3) * P22)
    rhs3 = K1 * (C[2] / 360 + R(5, 9) * Ct[2] + (11 + nsym) / 360 * phi)
    rhs23 = K1 * (C[3] / 2 + Ct[3] / 2 - R(1, 18) * P21 - R(1, 9) * P32 + (nsym / 160 - R(1, 15)) * phi)
    F = [d0 - rhs0, d1 - rhs1, (d2 - d3 / 6) - rhs23, d3 - rhs3]
    gs = [g0, g1, g2, g3]
    ds = [d0, d1, d2, d3]
    zero_d = {d0: 0, d1: 0, d2: 0, d3: 0}
    Fd = sp.Matrix(4, 4, lambda i, j: sp.diff(F[i], ds[j]))
    Fg0 = sp.Matrix(4, 4, lambda i, j: sp.diff(F[i].subs(zero_d), gs[j]))
    F0 = [f.subs(zero_d) for f in F]
    args = gs + [nsym]
    S = {
        "syms": syms, "C": C, "Ct": Ct, "F": F, "gs": gs, "ds": ds, "n_s": nsym, "rhs3": rhs3, "K1": K1,
        "Fd_sym": Fd,
        "F0_mp": sp.lambdify(args, F0, "mpmath"), "Fd_mp": sp.lambdify(args, Fd, "mpmath"),
        "Fg_mp": sp.lambdify(args, Fg0, "mpmath"),
        "F0_np": sp.lambdify(args, F0, "numpy"), "Fd_np": sp.lambdify(args, Fd, "numpy"),
    }
    _BMS_CACHE["sys"] = S
    return S


def bms_explicit_beta_mp(gv, nsv=0):
    """Explicit beta functions (d_t g0..g3) at 30 digits: -(dF/dgdot)^-1 F(g, 0)."""
    S = bms_system()
    gv = [mp.mpf(v) for v in gv]
    nsv = mp.mpf(nsv)
    A = mp.matrix(S["Fd_mp"](*gv, nsv))
    b = mp.matrix(S["F0_mp"](*gv, nsv))
    x = mp.lu_solve(A, -b)
    return [x[i] for i in range(4)]


def bms_fixed_point(start, nsv=0, tol=1e-22, maxsteps=200):
    """Newton (mpmath, 30 digits) on the fixed-point conditions F(g, 0) = 0; raises ValueError
    if it does not converge."""
    S = bms_system()
    nsv = mp.mpf(nsv)
    sol = mp.findroot(lambda a, b, c, e: S["F0_mp"](a, b, c, e, nsv), [mp.mpf(v) for v in start],
                      tol=tol, maxsteps=maxsteps)
    return [sol[i] for i in range(4)]


def bms_describe(v, nsv=0):
    """Location, stability coefficients (implicit-function theorem, exact derivatives) and the
    quantities that locate a zero relative to the singular hypersurfaces of the flow."""
    S = bms_system()
    nsm = mp.mpf(nsv)
    A = mp.matrix(S["Fd_mp"](*v, nsm))
    B = mp.matrix(S["Fg_mp"](*v, nsm))
    J = -(mp.inverse(A) * B)
    th = sorted([-complex(e) for e in mp.eig(J, left=False, right=False)], key=lambda t: (-t.real, -t.imag))
    resid = max(abs(x) for x in S["F0_mp"](*v, nsm))
    gN = -1 / (16 * mp.pi * v[1])
    return {"n_s": float(nsv), "g0_g1_g2_g3": [float(x) for x in v],
            "g_Newton": float(gN), "lambda_cosmological": float(v[0] * 8 * mp.pi * gN),
            "theta": th, "n_relevant": int(sum(1 for t in th if t.real > 0)),
            "n_irrelevant": int(sum(1 for t in th if t.real < 0)),
            "all_real": bool(all(abs(t.imag) < 1e-8 for t in th)),
            "residual": float(resid),
            "TT_denominator_2g3-g1-g0": float(2 * v[3] - v[1] - v[0]),
            "hh_denominator_6g2+g1+2g0/3": float(6 * v[2] + v[1] + 2 * v[0] / 3),
            "det_dF_dgdot": float(mp.det(A))}


Q2_STD_BOX = {"g0": [-0.01, 0.02], "g1": [-0.05, -0.002], "g2": [-0.01, 0.03], "g3": [-0.03, 0.03]}
Q2_WIDE_BOX = {"g0": [-0.03, 0.06], "g1": [-0.15, -0.0005], "g2": [-0.03, 0.09], "g3": [-0.09, 0.09]}
Q2_BOXES = {"standard box": Q2_STD_BOX, "wide box (3 x)": Q2_WIDE_BOX}
Q2_FORMULATIONS = ("explicit beta", "implicit conditions")
Q2_NEAR_POLE_RATIO = 1.0e-2     # |denominator| below 1% of its value at the published point = "on the pole"


def _q2_multistart_worker(task):
    """One chunk of the multi-start search: float64 Newton (scipy hybr) from uniform random
    starts in a box, on either the explicit beta functions or the implicit fixed-point
    conditions F(g, 0) = 0.  Every start is accounted for in the counters."""
    box_name, formulation, chunk, nstart = task
    np.seterr(all="ignore")
    S = bms_system()
    F0n, Fdn = S["F0_np"], S["Fd_np"]
    box = Q2_BOXES[box_name]

    def f_imp(v):
        return np.array(F0n(v[0], v[1], v[2], v[3], 0.0), dtype=float)

    def f_exp(v):
        return -np.linalg.solve(np.array(Fdn(v[0], v[1], v[2], v[3], 0.0), dtype=float), f_imp(v))

    fun = f_exp if formulation == "explicit beta" else f_imp
    rng = np.random.default_rng([SEED, 2, list(Q2_BOXES).index(box_name), Q2_FORMULATIONS.index(formulation), chunk])
    cnt = collections.Counter()
    found = []
    c0 = time.process_time()
    for _ in range(nstart):
        st = [rng.uniform(*box["g0"]), rng.uniform(*box["g1"]), rng.uniform(*box["g2"]), rng.uniform(*box["g3"])]
        try:
            sol_ = root(fun, st, method="hybr", options={"xtol": 1e-13})
            v = [float(x) for x in sol_.x]
            if not np.all(np.isfinite(v)):
                cnt["end point not finite"] += 1
                continue
            if max(abs(x) for x in v) >= 10:
                cnt["end point outside |g_i| < 10"] += 1
                continue
            res = float(np.max(np.abs(fun(v))))
        except (np.linalg.LinAlgError, ZeroDivisionError, FloatingPointError, OverflowError):
            cnt["exception in the solver (singular matrix / overflow)"] += 1
            continue
        if not (sol_.success and res < 1e-10):
            cnt["not converged (solver flag or residual >= 1e-10)"] += 1
            continue
        cnt["converged"] += 1
        if not any(max(abs(a - b) for a, b in zip(v, w)) < 1e-7 for w in found):
            found.append(v)
    return {"box": box_name, "formulation": formulation, "chunk": chunk, "n_starts": nstart,
            "found": found, "counters": dict(cnt), "cpu_seconds": round(time.process_time() - c0, 2)}


def module_Q2(rc: Receipt, mode: str, workers: int) -> dict:
    print("\n=== MODULE Q2 : non-perturbative R + R^2 + C^2 (Benedetti-Machado-Saueressig) ===", flush=True)
    out = {}
    mp.mp.dps = 30
    S = bms_system()
    syms, C, Ct = S["syms"], S["C"], S["Ct"]
    g0, g1, g2, g3, d1, d2, d3 = syms
    Cq, Ctq = bms_transcribed(*syms)
    names = ["C1", "C2", "C3", "C4", "Ct1", "Ct2", "Ct3", "Ct4"]
    diffs = {}
    for nm, mine, theirs in zip(names, list(C) + list(Ct), list(Cq) + list(Ctq)):
        diffs[nm] = bool(sp.simplify(mine - theirs) == 0)
    out["derived_equals_transcribed"] = diffs
    rc.add("Q2a trace-expansion coefficients C_1..C_4, C~_1..C~_4 re-derived from the BMS trace formula "
           "(26) and heat-kernel coefficients (B14) coincide identically with the printed eqs. (C14),(C16)",
           "THEOREM", value=diffs, passed=bool(all(diffs.values()) and len(diffs) == 8), hard=True,
           reference="arXiv:0902.4630 eqs. (26),(B14),(C4)-(C8),(C14),(C16)",
           detail="sympy identity in (g0,g1,g2,g3, d_t g1, d_t g2, d_t g3).  Guards against transcription "
                  "errors in either direction; all numerics below use the DERIVED coefficients.")
    lin = all(sp.simplify(sp.diff(f, a, b)) == 0 for f in S["F"] for a in S["ds"] for b in S["ds"])
    Fd_s = S["Fd_sym"]
    col0 = bool(Fd_s[0, 0] == 1 and Fd_s[1, 0] == 0 and Fd_s[2, 0] == 0 and Fd_s[3, 0] == 0)
    rc.add("Q2a' the four flow equations (29) are linear in the scale derivatives of the couplings, so the "
           "explicit beta functions are -(dF/dgdot)^-1 F(g,0) and are singular exactly where "
           "det(dF/dgdot) = 0 or a regularised-propagator denominator vanishes", "THEOREM",
           value={"all_second_derivatives_in_gdot_vanish": bool(lin),
                  "first_column_of_dF/dgdot_is_(1,0,0,0) (d_t g0 enters only its own equation)": col0},
           passed=bool(lin and col0), hard=True, reference="arXiv:0902.4630 eq. (29)",
           detail="Exact symbolic check on the assembled equations; the denominators are "
                  "2 g3 - g1 - g0 (transverse-traceless sector) and 6 g2 + g1 + 2 g0/3 (scalar sector) at "
                  "vanishing background curvature.")
    # universal one-loop limit: d_t g3 -> 413/180 /(4 pi)^2 when g0, g1 -> 0, dots -> 0, n_s = 0
    uni = sp.simplify(S["rhs3"].subs({d1: 0, d2: 0, d3: 0, g0: 0, g1: 0, S["n_s"]: 0}) / S["K1"])
    rc.add("Q2b universal one-loop limit of the re-derived flow: d_t g3 (4 pi)^2 -> 413/180", "THEOREM",
           value=str(uni), passed=bool(uni == sp.Rational(413, 180)), hard=True,
           reference="hep-th/0412249 eq. (38): 133/20 - 196/45 = 413/180; Ricci-flat count of check Q1a'",
           detail="Exact (sympy).  The value 413/180 is compared with the independent Ricci-flat count of "
                  "check Q1a' and with the counterterm of hep-th/0412249; the builder's reference to a sentence "
                  "of arXiv:0902.4630 below eq. (29) could not be located by the audit and is dropped.")

    # ---- Q2c published fixed point, n_s = 0
    pub = [0.00442, -0.0101, 0.00754, -0.0050]
    pub_decs = [5, 4, 5, 4]
    pub_theta = [2.51, 1.69, 8.40, -2.11]
    pub_gl = {"g*": (1.960, 3), "lambda*": (0.218, 3), "g*lambda*": (0.427, 3)}
    try:
        fp = bms_fixed_point(pub, 0)
        d0_ = bms_describe(fp, 0)
    except (ValueError, ZeroDivisionError) as exc:
        rc.add("Q2c non-perturbative R + R^2 + C^2 fixed point reproduced", "NUMERICAL",
               value=f"root finding failed: {exc}", passed=False, hard=True)
        out["fixed_point"] = None
        return out
    fpf = d0_["g0_g1_g2_g3"]
    mine_sorted = sorted([t.real for t in d0_["theta"]], reverse=True)
    pub_sorted = sorted(pub_theta, reverse=True)
    fp_kind = [pub_match_kind(a, b, d_) for a, b, d_ in zip(fpf, pub, pub_decs)]
    th_kind = [pub_match_kind(a, b, 2) for a, b in zip(mine_sorted, pub_sorted)]
    gl_mine = {"g*": d0_["g_Newton"], "lambda*": d0_["lambda_cosmological"],
               "g*lambda*": d0_["g_Newton"] * d0_["lambda_cosmological"]}
    gl_kind = {k_: pub_match_kind(gl_mine[k_], v_[0], v_[1]) for k_, v_ in pub_gl.items()}
    d0_["g_lambda_product"] = gl_mine["g*lambda*"]
    d0_["u2_star"], d0_["u3_star"] = fpf[2], fpf[3]
    out["fixed_point"] = d0_
    reproduced = bool(all(k_ != "no" for k_ in fp_kind + th_kind + list(gl_kind.values())) and d0_["residual"] < 1e-20)
    rc.add("Q2c non-perturbative R + R^2 + C^2 fixed point reproduced from the re-derived flow: "
           "(g0,g1,g2,g3)*, (g*, lambda*, g* lambda*) and the four stability coefficients", "NUMERICAL",
           value={"mine_fp": rnd(fpf, 7), "published_fp": pub, "fp_match_kind": fp_kind,
                  "mine_theta": rnd(mine_sorted, 6), "published_theta": pub_sorted, "theta_match_kind": th_kind,
                  "mine (g*, lambda*, g*lambda*)": rnd(gl_mine, 6),
                  "published (g*, lambda*, g*lambda*)": {k_: v_[0] for k_, v_ in pub_gl.items()},
                  "g_lambda_match_kind": gl_kind,
                  "residual": d0_["residual"], "n_relevant": d0_["n_relevant"],
                  "n_irrelevant": d0_["n_irrelevant"], "all_real": d0_["all_real"],
                  "TT_denominator": rnd(d0_["TT_denominator_2g3-g1-g0"], 5),
                  "hh_denominator": rnd(d0_["hh_denominator_6g2+g1+2g0/3"], 5)},
           tolerance="each number rounds ('round') or truncates ('trunc') to the printed one; recorded per entry",
           passed=reproduced, hard=True,
           reference="arXiv:0901.2984 eqs. (12),(13); arXiv:0902.4630 Tables III, IV",
           detail="Truncation: EH + R^2 + C^2 on generic Einstein backgrounds (only two of the three "
                  "four-derivative couplings are resolved), optimised cutoff, 'universal' gauge fixing, "
                  "n_s = 0.  The fixed point has THREE relevant and ONE irrelevant direction, all real.  "
                  "30-digit Newton on F(g,0) = 0; stability coefficients from the implicit-function theorem "
                  "with exact derivatives.")

    # ---- Q2c-x cross-checks of the numerics: displaced start, finite-difference Jacobian of explicit betas
    def fd_thetas(v, nsv):
        h = mp.mpf(10) ** -10
        Jn = mp.matrix(4, 4)
        for j in range(4):
            a = list(v)
            b_ = list(v)
            a[j] += h
            b_[j] -= h
            bp, bm = bms_explicit_beta_mp(a, nsv), bms_explicit_beta_mp(b_, nsv)
            for i in range(4):
                Jn[i, j] = (bp[i] - bm[i]) / (2 * h)
        return sorted([-complex(e) for e in mp.eig(Jn, left=False, right=False)], key=lambda t: (-t.real, -t.imag))

    try:
        fp_b = bms_fixed_point([0.0047, -0.0095, 0.0080, -0.0046], 0)
        drift = float(max(abs(a - b) for a, b in zip(fp, fp_b)))
        th_fd = fd_thetas(fp, 0)
        th_diff = float(max(abs(a - b) for a, b in zip(th_fd, d0_["theta"])))
        expl_res = float(max(abs(x) for x in bms_explicit_beta_mp(fp, 0)))
        xok = bool(drift < 1e-18 and th_diff < 1e-6 and expl_res < 1e-18)
        xval = {"distance_between_roots_from_published_and_from_displaced_start": drift,
                "max_abs_difference_theta_(finite differences of explicit betas) - theta_(implicit function theorem)":
                    th_diff, "residual_of_explicit_beta_at_the_root": expl_res}
    except (ValueError, ZeroDivisionError) as exc:
        xok, xval = False, f"failed: {exc}"
    rc.add("Q2c-x numerical cross-checks at the fixed point: Newton from a start displaced by 5-10% reaches "
           "the same root; stability coefficients from finite differences of the explicit beta functions "
           "equal those from the implicit-function theorem", "NUMERICAL", value=xval,
           tolerance="1e-18 (root), 1e-6 (exponents)", passed=xok, hard=True,
           detail="Ported from the audit (verify/A2/q2_check.py): two algorithms for the stability matrix, "
                  "same coefficient functions.")

    # ---- Q2c' one scalar: published benchmark (g*, lam*, u2*, u3*) = (2.279, 0.251, 0.010, -0.0043),
    #      theta = (2.67, 1.39, 7.86, -1.50)   [arXiv:0902.4630 Tables III, IV]
    pub_s = {"g": 2.279, "lam": 0.251, "u2": 0.010, "u3": -0.0043, "theta": [7.86, 2.67, 1.39, -1.50]}
    start_s = [pub_s["lam"] / (8 * PI * pub_s["g"]), -1 / (16 * PI * pub_s["g"]), pub_s["u2"], pub_s["u3"]]
    sc = None
    try:
        sc = bms_describe(bms_fixed_point(start_s, 1), 1)
        ths = [t.real for t in sc["theta"]]
        kinds_s = {"g*": pub_match_kind(sc["g_Newton"], pub_s["g"], 3),
                   "lam*": pub_match_kind(sc["lambda_cosmological"], pub_s["lam"], 3),
                   "u2*": pub_match_kind(sc["g0_g1_g2_g3"][2], pub_s["u2"], 3),
                   "u3*": pub_match_kind(sc["g0_g1_g2_g3"][3], pub_s["u3"], 4),
                   "theta": [pub_match_kind(a, b, 2) for a, b in zip(ths, pub_s["theta"])]}
        ok_s = bool(all(v_ != "no" for k_, v_ in kinds_s.items() if k_ != "theta")
                    and all(v_ != "no" for v_ in kinds_s["theta"]) and sc["residual"] < 1e-20)
        out["with_one_scalar"] = sc
        rc.add("Q2c' same flow with one minimally coupled scalar (n_s = 1): published fixed point and "
               "stability coefficients reproduced", "NUMERICAL",
               value={"mine": {"g*": rnd(sc["g_Newton"], 6), "lam*": rnd(sc["lambda_cosmological"], 6),
                               "u2*": rnd(sc["g0_g1_g2_g3"][2], 5), "u3*": rnd(sc["g0_g1_g2_g3"][3], 5),
                               "g*lam*": rnd(sc["g_Newton"] * sc["lambda_cosmological"], 5), "theta": rnd(ths, 5)},
                      "published": pub_s, "match_kind": kinds_s, "n_relevant": sc["n_relevant"],
                      "residual": sc["residual"]},
               tolerance="each number rounds or truncates to the printed one", passed=ok_s, hard=True,
               reference="arXiv:0902.4630 Tables III, IV (row 'R^2 + C^2 + scalar')")
    except (ValueError, ZeroDivisionError) as exc:
        rc.add("Q2c' same flow with one minimally coupled scalar (n_s = 1)", "NUMERICAL",
               value=f"root finding failed: {exc}", passed=False, hard=True)

    # ---- Q2c'' exploratory continuation in n_s (own try block, own check)
    hh_pub = d0_["hh_denominator_6g2+g1+2g0/3"]
    tt_pub = d0_["TT_denominator_2g3-g1-g0"]
    if sc is not None:
        try:
            out["scalar_continuation"] = _q2_scalar_continuation(mode, sc, hh_pub, tt_pub)
            scn = out["scalar_continuation"]
            ns_max = scn["n_s_max_requested"]
            pole = scn["u2_star_diverges_at_n_s"]
            detz = scn["det_dF_dgdot_zero_at_n_s"]
            okc = bool(scn["continuation_stopped_at_n_s"] is None and scn["n_polish_failures"] == 0
                       and pole is not None and 2.395 < pole < 2.5
                       and (ns_max < 4.0 or (detz is not None and abs(detz - 3.9128361) < 1e-3)))
            rc.add("Q2c'' exploratory continuation of the R + R^2 + C^2 fixed point in the number n_s of "
                   "minimally coupled scalars (n_s from 1 to %g): the branch is followed without interruption; "
                   "u2* passes through infinity and det(dF/dgdot) vanishes at the fixed point where the audit "
                   "located them independently" % ns_max, "NUMERICAL",
                   value=scn, tolerance="audit values: 1/u2* = 0 inside (2.395, 2.5); det = 0 at 3.9128361 "
                                        "(compared to 1e-3; only if n_s_max >= 4).  'Without interruption' = no "
                                        "numerical failure up to n_s_max or up to the point where G* diverges",
                   passed=okc, hard=False,
                   reference="arXiv:0902.4630 eq. (29) (n_s = 0, 1 published); verify/A2/q2b_poles.py",
                   detail="Scalars only (n_s treated as continuous, steps of 0.002, 30-digit polish at the "
                          "listed n_s); only integer n_s is physical.  The fixed-point position is continued "
                          "with the scale derivatives set to zero, which is regular; where dF/dgdot is singular "
                          "AT the fixed point the stability coefficients diverge and change sign through "
                          "infinity.  Beyond the point where u2* passes through infinity the scalar-sector "
                          "denominator 6 g2 + g1 + 2 g0/3 has the opposite sign to the published n_s = 0, 1 "
                          "points: that part of the branch lies in a different sign domain of the flow.  "
                          "Standard-Model fermions and gauge bosons are NOT part of this truncation; nothing "
                          "is claimed about the SM in the Weyl-squared direction.  Not in the literature; "
                          "confirmed at the listed n_s <= 8 by the audit's independent solve only.  Criterion "
                          "revised after the first production run: the builder's code required G* > 0 at every "
                          "step and reported the point where g1* crosses zero (G* diverges, n_s about 15.6) as a "
                          "stop; it is now recorded as the end of the G > 0 branch, a finding of the production "
                          "tier that the audit did not cover.")
        except (ValueError, ZeroDivisionError, np.linalg.LinAlgError) as exc:
            rc.add("Q2c'' exploratory continuation of the R + R^2 + C^2 fixed point in n_s", "NUMERICAL",
                   value=f"continuation failed: {exc}", passed=False, hard=False)

    # ---- Q2d multi-start search for further zeros of the fixed-point conditions (n_s = 0)
    n_per = {"quick": (1, 200), "standard": (4, 1000), "full": (20, 5000)}[mode]      # (chunks, starts per chunk)
    boxes = ["standard box"] if mode != "full" else list(Q2_BOXES)
    tasks = [(bname, form, ch, n_per[1]) for bname in boxes for form in Q2_FORMULATIONS for ch in range(n_per[0])]
    t0 = time.time()
    if len(tasks) * n_per[1] <= 1000 or workers <= 1:
        chunks = [_q2_multistart_worker(t_) for t_ in tasks]
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            chunks = list(ex.map(_q2_multistart_worker, tasks))
    per_search = {}
    cands = []                                   # [float64 root, set of (box, formulation)]
    for ch in chunks:
        key = "%s | %s" % (ch["box"], ch["formulation"])
        ps = per_search.setdefault(key, {"n_starts": 0, "outcomes": collections.Counter(), "cpu_seconds": 0.0})
        ps["n_starts"] += ch["n_starts"]
        ps["outcomes"].update(ch["counters"])
        ps["cpu_seconds"] = round(ps["cpu_seconds"] + ch["cpu_seconds"], 2)
        for v in ch["found"]:
            for c_ in cands:
                if max(abs(a - b) for a, b in zip(v, c_[0])) < 1e-7:
                    c_[1].add(key)
                    break
            else:
                cands.append([v, {key}])
    accounted = all(ps["n_starts"] == sum(ps["outcomes"].values()) for ps in per_search.values())
    polish = collections.Counter()
    roots_ = []                                  # [30-digit root, set of searches]
    for v, keys in cands:
        try:
            s2 = bms_fixed_point(v, 0, tol=1e-20, maxsteps=60)
        except (ValueError, ZeroDivisionError):
            polish["30-digit polish did not converge (candidate dropped)"] += 1
            continue
        if max(abs(float(a) - b) for a, b in zip(s2, v)) >= 1e-7:
            polish["30-digit polish moved the candidate by more than 1e-7 (candidate dropped)"] += 1
            continue
        for r_ in roots_:
            if max(abs(a - b) for a, b in zip(s2, r_[0])) < mp.mpf(10) ** -9:
                r_[1] |= keys
                polish["duplicate after polish"] += 1
                break
        else:
            roots_.append([s2, set(keys)])
            polish["accepted"] += 1

    def in_box(v, box):
        return bool(all(box[k_][0] <= x <= box[k_][1] for k_, x in zip(("g0", "g1", "g2", "g3"), v)))

    listed = []
    for s2, keys in sorted(roots_, key=lambda r_: -float(r_[0][1])):
        d_ = bms_describe(s2, 0)
        v = d_["g0_g1_g2_g3"]
        is_pub = bool(max(abs(a - b) for a, b in zip(v, fpf)) < 1e-8)
        r_tt = d_["TT_denominator_2g3-g1-g0"] / tt_pub
        r_hh = d_["hh_denominator_6g2+g1+2g0/3"] / hh_pub
        on_pole = [nm for nm, r__ in (("TT", r_tt), ("hh", r_hh)) if abs(r__) < Q2_NEAR_POLE_RATIO]
        across = [nm for nm, r__ in (("TT", r_tt), ("hh", r_hh)) if r__ < 0 and abs(r__) >= Q2_NEAR_POLE_RATIO]
        rel = ("published fixed point" if is_pub else
               "on the %s propagator pole (|denominator| < %g of its value at the published point)"
               % (" and ".join(on_pole), Q2_NEAR_POLE_RATIO) if on_pole else
               "across the %s propagator-pole hypersurface (denominator of opposite sign)" % " and ".join(across)
               if across else "same sign domain as the published point")
        listed.append({
            "g": rnd(v, 7), "g_Newton": rnd(d_["g_Newton"], 6), "lambda": rnd(d_["lambda_cosmological"], 6),
            "theta": rnd(d_["theta"], 5), "n_relevant": d_["n_relevant"], "residual": d_["residual"],
            "G_Newton_positive": bool(v[1] < 0), "g0_positive": bool(v[0] > 0),
            "TT_denominator_2g3-g1-g0": rnd(d_["TT_denominator_2g3-g1-g0"], 5),
            "hh_denominator_6g2+g1+2g0/3": rnd(d_["hh_denominator_6g2+g1+2g0/3"], 5),
            "TT_denominator_over_published": rnd(r_tt, 4), "hh_denominator_over_published": rnd(r_hh, 4),
            "det_dF_dgdot": rnd(d_["det_dF_dgdot"], 4),
            "inside_standard_start_box": in_box(v, Q2_STD_BOX),
            "inside_wide_start_box": in_box(v, Q2_WIDE_BOX),
            "found_by": sorted(keys), "is_published_point": is_pub,
            "relation_to_published_point": rel,
            "class": ("published" if is_pub else "on pole" if on_pole else "across pole" if across
                      else "same domain")})
    extra = [o for o in listed if not o["is_published_point"]]
    counts = {
        "n_distinct_zeros": len(listed), "published_point_found": bool(any(o["is_published_point"] for o in listed)),
        "n_further_zeros": len(extra),
        "n_further_with_G>0": sum(1 for o in extra if o["G_Newton_positive"]),
        "n_further_with_G>0_and_g0>0": sum(1 for o in extra if o["G_Newton_positive"] and o["g0_positive"]),
        "n_further_inside_standard_start_box": sum(1 for o in extra if o["inside_standard_start_box"]),
        "n_further_outside_standard_start_box": sum(1 for o in extra if not o["inside_standard_start_box"]),
        "n_further_across_a_propagator_pole": sum(1 for o in extra if o["class"] == "across pole"),
        "n_further_on_a_propagator_pole": sum(1 for o in extra if o["class"] == "on pole"),
        "n_further_in_the_same_sign_domain": sum(1 for o in extra if o["class"] == "same domain"),
        "n_further_found_from_the_standard_box": sum(1 for o in extra if any(k_.startswith("standard box") for k_ in o["found_by"])),
        "n_further_found_only_from_the_wide_box": sum(1 for o in extra if not any(k_.startswith("standard box") for k_ in o["found_by"])),
    }
    out["multistart"] = {
        "searches": {k_: {"n_starts": v_["n_starts"], "outcomes": dict(v_["outcomes"]),
                          "cpu_seconds": v_["cpu_seconds"]} for k_, v_ in per_search.items()},
        "start_boxes": {b_: Q2_BOXES[b_] for b_ in boxes},
        "seconds": round(time.time() - t0, 1),
        "n_float64_candidates": len(cands), "polish_outcomes": dict(polish),
        "published_point_denominators": {"TT_2g3-g1-g0": tt_pub, "hh_6g2+g1+2g0/3": hh_pub},
        "near_pole_threshold": Q2_NEAR_POLE_RATIO,
        "near_pole_threshold_note": "chosen AFTER the audit's observation that one zero has an hh denominator "
                                    "6e-4 of the published value; the ratios themselves are listed per zero, so "
                                    "the classification can be redone with any other threshold",
        "counts": counts, "distinct_zeros": listed}
    rc.add("Q2d multi-start search for zeros of the R + R^2 + C^2 fixed-point conditions: every start is "
           "accounted for and the published fixed point is among the zeros found", "NUMERICAL",
           value={"searches": out["multistart"]["searches"], "polish_outcomes": dict(polish), "counts": counts},
           passed=bool(accounted and counts["published_point_found"]), hard=True,
           detail="float64 Newton (scipy hybr) from uniform random starts, on the explicit beta functions and "
                  "on the implicit conditions F(g,0) = 0, then a 30-digit polish on F(g,0) = 0 of every "
                  "distinct candidate; discarded candidates are counted by reason.  No claim of completeness: "
                  "the list is a lower bound on the set of zeros.")
    rc.add("Q2d' every further zero found lies across a propagator-pole hypersurface from the published "
           "fixed point or on such a pole (%d across, %d on a pole, %d in the same sign domain, of %d)"
           % (counts["n_further_across_a_propagator_pole"], counts["n_further_on_a_propagator_pole"],
              counts["n_further_in_the_same_sign_domain"], counts["n_further_zeros"]), "NUMERICAL",
           value={"counts": counts,
                  "zeros_[g_Newton, class, TT ratio, hh ratio, theta_max, inside standard box]": [
                      [o["g_Newton"], o["class"], o["TT_denominator_over_published"],
                       o["hh_denominator_over_published"],
                       rnd(max(abs(complex(t["re"], t["im"])) for t in o["theta"]), 4),
                       o["inside_standard_start_box"]] for o in listed]},
           passed=bool(counts["n_further_zeros"] > 0 and counts["n_further_in_the_same_sign_domain"] == 0),
           hard=False,
           detail="The flow is singular on the hypersurfaces 2 g3 - g1 - g0 = 0 and 6 g2 + g1 + 2 g0/3 = 0; a "
                  "zero on the other side of one of them, or sitting on one, is a standard spurious-root "
                  "candidate of a polynomial-in-couplings truncation (it cannot be reached from the published "
                  "fixed point without crossing a singularity of the beta functions).  This replaces the "
                  "builder's statement that a selection principle is missing.  A failure of this check would "
                  "mean a further zero in the SAME sign domain was found, which would be a finding.")
    return out


def _q2_scalar_continuation(mode, sc, hh_pub, tt_pub):
    """Follow the n_s = 1 fixed point of the R + R^2 + C^2 flow in n_s (float64 Newton in the
    variable t = 1/g2, which is regular where u2* passes through infinity), with a 30-digit
    polish and full description at the listed n_s."""
    S = bms_system()
    F0n, Fdn = S["F0_np"], S["Fd_np"]

    def fp_conditions(w, nsv):
        """fixed-point conditions F(g, 0) = 0 in the variables (g0, g1, t = 1/g2, g3)"""
        return np.array(F0n(w[0], w[1], 1.0 / w[2], w[3], nsv), dtype=float)

    def beta_scaled(w, nsv):
        """explicit beta functions in (g0, g1, t, g3), third component times t^2: regular where
        u2* passes through infinity (t = 0), singular where det(dF/dgdot) = 0"""
        b_ = -np.linalg.solve(np.array(Fdn(w[0], w[1], 1.0 / w[2], w[3], nsv), dtype=float), fp_conditions(w, nsv))
        return np.array([b_[0], b_[1], b_[2] * w[2] ** 2, b_[3]])

    def det_M(w, nsv):
        return float(np.linalg.det(np.array(Fdn(w[0], w[1], 1.0 / w[2], w[3], nsv), dtype=float)))

    track = []
    ns_max = {"quick": 3.0, "standard": 8.0, "full": 20.0}[mode]
    z1 = sc["g0_g1_g2_g3"]
    w = np.array([z1[0], z1[1], 1.0 / z1[2], z1[3]])
    k = 1000                       # n_s in units of 1/1000
    pole_at = None
    stopped = None
    det_events = []
    det_zero = None
    g_div = None
    n_polish_fail = 0
    n_hp_confirm = 0
    det_prev = det_M(w, 1.0)
    det_prev2 = det_prev
    with np.errstate(all="ignore"):
        while k < int(round(ns_max * 1000)):
            k += 2
            nsv = k / 1000.0
            scale = np.maximum(np.abs(w), [1e-4, 1e-4, 0.5, 1e-4])
            wn = None
            # two equivalent formulations of the fixed-point condition; the first is regular at
            # the u2 pole, the second where the explicit beta functions are singular
            for fun in (beta_scaled, fp_conditions):
                try:
                    cand_ = root(fun, w, args=(nsv,), method="hybr", options={"xtol": 1e-13}).x
                except (np.linalg.LinAlgError, ZeroDivisionError, FloatingPointError):
                    continue
                # residual in the formulation solved (tight) and in the direct conditions
                # (loose: their float64 round-off grows next to the u2 pole)
                if not (np.all(np.isfinite(cand_))
                        and float(np.max(np.abs(fun(cand_, nsv)))) < 1e-10
                        and np.max(np.abs(cand_ - w) / scale) < 0.5):
                    continue
                direct_ok = float(np.max(np.abs(fp_conditions(cand_, nsv)))) < 1e-9 * max(1.0, abs(1.0 / cand_[2]))
                if not direct_ok:
                    # float64 cannot decide: confirm with a 30-digit Newton on F(g,0) = 0 from the candidate
                    n_hp_confirm += 1
                    try:
                        vv = bms_fixed_point([cand_[0], cand_[1], 1.0 / cand_[2], cand_[3]], nsv, tol=1e-20, maxsteps=60)
                        direct_ok = bool(abs(vv[2] * cand_[2] - 1) < 1e-6
                                         and all(abs(vv[i_] - cand_[i_]) < 1e-6 * max(abs(cand_[i_]), 1e-4)
                                                 for i_ in (0, 1, 3)))
                    except (ValueError, ZeroDivisionError):
                        direct_ok = False
                if direct_ok:
                    wn = cand_
                    break
            if wn is None:
                stopped = nsv
                break
            if wn[1] >= 0:
                # g1* = -1/(16 pi G*) reaches zero: G* diverges and would be negative beyond.  This is
                # the end of the branch with G > 0, not a failure of the continuation.
                g_div = nsv - 0.002 * wn[1] / (wn[1] - w[1])        # linear interpolation of g1* = 0
                break
            if w[2] > 0 >= wn[2] and pole_at is None:
                pole_at = nsv - 0.002 * wn[2] / (wn[2] - w[2])       # 1/u2* = 0 (linear interpolation)
            det_now = det_M(wn, nsv)
            if det_prev * det_now < 0:
                # a sign change through ZERO has |det| shrinking towards the crossing; a sign
                # change through INFINITY (at the u2 pole) has |det| growing
                through_zero = abs(det_prev) < abs(det_prev2)
                det_events.append({
                    "n_s": round(nsv - 0.002 * det_now / (det_now - det_prev), 4) if through_zero
                    else round(nsv - 0.001, 3),
                    "det_before_after": [rnd(det_prev, 3), rnd(det_now, 3)],
                    "kind": ("det(dF/dgdot) = 0: explicit beta functions singular at the fixed point"
                             if through_zero else "det(dF/dgdot) changes sign through infinity (u2 pole)")})
                if through_zero and det_zero is None:
                    # refine by bisection in n_s with a 30-digit re-solve at every step
                    a_, b_ = mp.mpf(nsv) - mp.mpf("0.002"), mp.mpf(nsv)
                    va = [mp.mpf(float(w[0])), mp.mpf(float(w[1])), 1 / mp.mpf(float(w[2])), mp.mpf(float(w[3]))]

                    def det_at(nn, start):
                        vv = bms_fixed_point(start, nn, tol=1e-22)
                        return mp.det(mp.matrix(S["Fd_mp"](*vv, mp.mpf(nn)))), vv

                    da, va = det_at(a_, va)
                    for _ in range(40):
                        m_ = (a_ + b_) / 2
                        dm, vm = det_at(m_, va)
                        if da * dm <= 0:
                            b_ = m_
                        else:
                            a_, da, va = m_, dm, vm
                    det_zero = float((a_ + b_) / 2)
            det_prev2 = det_prev
            det_prev = det_now
            w = wn
            if k % 1000 == 0 or k in (2500, 3500):
                zc = [float(w[0]), float(w[1]), float(1.0 / w[2]), float(w[3])]
                try:
                    cur = bms_describe(bms_fixed_point(zc, nsv), nsv)
                except (ValueError, ZeroDivisionError):
                    n_polish_fail += 1
                    track.append({"n_s": nsv, "note": "30-digit polish failed", "float64_g": rnd(zc, 5)})
                    continue
                hh = cur["hh_denominator_6g2+g1+2g0/3"]
                tt = cur["TT_denominator_2g3-g1-g0"]
                track.append({"n_s": nsv, "integer_n_s": bool(k % 1000 == 0),
                              "g*": rnd(cur["g_Newton"], 5), "lam*": rnd(cur["lambda_cosmological"], 5),
                              "u2*": rnd(cur["g0_g1_g2_g3"][2], 4), "u3*": rnd(cur["g0_g1_g2_g3"][3], 4),
                              "theta": rnd([complex(t) for t in cur["theta"]], 4),
                              "n_relevant": cur["n_relevant"], "residual": cur["residual"],
                              "hh_denominator": rnd(hh, 4), "TT_denominator": rnd(tt, 4),
                              "det_dF_dgdot": rnd(cur["det_dF_dgdot"], 4),
                              "same_sign_domain_as_published_n_s=0_point": bool(hh * hh_pub > 0 and tt * tt_pub > 0)})
    good = [t for t in track if "n_relevant" in t]
    ints = [t for t in good if t["integer_n_s"]]
    return {
        "track": track, "u2_star_diverges_at_n_s": pole_at,
        "u2_pole_note": "linear interpolation of 1/u2* between consecutive steps of 0.002",
        "sign_changes_of_det_dF_dgdot_along_the_branch": det_events,
        "det_dF_dgdot_zero_at_n_s": det_zero,
        "continuation_stopped_at_n_s": stopped, "n_s_max_requested": ns_max, "n_polish_failures": n_polish_fail,
        "continuation_stopped_note": "None unless no acceptable Newton step was found (a numerical failure)",
        "G_star_diverges_at_n_s": g_div,
        "G_star_divergence_note": "g1* = -1/(16 pi G*) reaches zero (linear interpolation between steps of 0.002): "
                                  "the branch with G* > 0 ends there; g0*, g2*, g3* stay finite",
        "end_of_the_followed_branch": ("continuation failed at n_s = %g" % stopped if stopped is not None else
                                       "G* diverges at n_s = %.4f (end of the G > 0 branch)" % g_div
                                       if g_div is not None else "n_s_max = %g reached" % ns_max),
        "n_steps_confirmed_by_30_digit_Newton_because_float64_residual_was_inconclusive": n_hp_confirm,
        "n_relevant_sequence": [[t["n_s"], t["n_relevant"]] for t in good],
        "n_relevant_at_integer_n_s": [[t["n_s"], t["n_relevant"]] for t in ints],
        "integer_n_s_where_n_relevant_differs_from_3": [t["n_s"] for t in ints if t["n_relevant"] != 3],
        "smallest_positive_Re_theta_at_those": {("%g" % t["n_s"]): min(x["re"] for x in t["theta"] if x["re"] > 0)
                                                for t in ints if t["n_relevant"] != 3},
        "first_listed_n_s_in_the_other_sign_domain": next(
            (t["n_s"] for t in good if not t["same_sign_domain_as_published_n_s=0_point"]), None),
        "listed_n_s_in_the_same_sign_domain_as_the_published_point": [
            t["n_s"] for t in good if t["same_sign_domain_as_published_n_s=0_point"]],
    }


def module_Q3(rc: Receipt, mout: dict, q1: dict, q2: dict, xout: dict) -> dict:
    print("\n=== MODULE Q3 : relevant directions per truncation ===", flush=True)
    rows = []

    def add(trunc, n_rel, n_irr, n_marg, grade, exps, ref, note=""):
        if grade not in GRADES:
            raise ValueError(grade)
        rows.append({"truncation": trunc, "n_relevant": n_rel, "n_irrelevant": n_irr,
                     "n_marginal": n_marg, "grade": grade, "exponents": exps, "reference": ref, "note": note})

    pg = mout["benchmarks"]["pure gravity"]
    for s in ("Ia/II/bgRG", "II/II/bgRG", "II/II/depFull", "Ia/II/depFull"):
        c = pg[s]["connected_to_pure_gravity_fp"]
        add(f"Einstein-Hilbert, D=4, scheme {s}", c["n_relevant"], 2 - c["n_relevant"], 0, "NUMERICAL",
            c["theta"], "this script (module M); arXiv:0805.2909, arXiv:1311.2898")
    add("Einstein-Hilbert, D=4, Litim alpha->infinity gauge", 2, 0, 0, "THEOREM",
        xout["litim_alpha_inf_flow"]["d=4"]["theta_exact"], "this script (check X4); hep-th/0312114")
    sm = mout["benchmarks"]["SM (4, 45/2, 12)"]
    for s in ("Ia/II/bgRG", "II/II/dep1L", "Ia/I/bgRG"):
        c = sm[s]["connected_to_pure_gravity_fp"]
        if c:
            add(f"Einstein-Hilbert + SM matter, scheme {s}", c["n_relevant"], 2 - c["n_relevant"], 0,
                "NUMERICAL", c["theta"], "this script (module M)")
    uv = q1["fixed_points"][1]
    add("one-loop R + R^2 + C^2 + E (5 couplings)", len(uv["power_law_exponents_(minus nonzero roots)"]), 0, 3,
        "THEOREM", uv["power_law_exponents_(minus nonzero roots)"] + ["0 (x3, UV-attractive at 2nd order)"],
        "this script (checks Q1b, Q1c) from the printed betas of hep-th/0607128",
        "all five couplings UV-attractive: 2 power-law + 3 logarithmic; exact GIVEN the printed one-loop "
        "coefficients, which are literature")
    fp = q2.get("fixed_point")
    if fp:
        add("non-perturbative R + R^2 + C^2 on Einstein backgrounds (4 couplings)", fp["n_relevant"],
            fp["n_irrelevant"], 0, "NUMERICAL", fp["theta"], "this script (check Q2c) from arXiv:0902.4630",
            "three relevant, one irrelevant, all real")
    add("non-perturbative R + R^2 + C^2 (published)", 3, 1, 0, "LITERATURE", [2.51, 1.69, 8.40, -2.11],
        "arXiv:0901.2984 eq. (13)")
    add("R + R^2 + C^2 + one minimally coupled scalar (published)", 3, 1, 0, "LITERATURE",
        [2.67, 1.39, 7.86, -1.50], "arXiv:0902.4630 Table IV", "fixed point (g*, lam*) = (2.279, 0.251)")
    sc1 = q2.get("with_one_scalar")
    if isinstance(sc1, dict):
        add("R + R^2 + C^2 + one minimally coupled scalar (recomputed)", sc1["n_relevant"], 4 - sc1["n_relevant"],
            0, "NUMERICAL", sc1["theta"], "this script (check Q2c') from arXiv:0902.4630")
    for tr in q2.get("scalar_continuation", {}).get("track", []):
        if "n_relevant" in tr and tr.get("n_s") in (2.0, 2.5, 3.0, 3.5, 4.0):
            add("R + R^2 + C^2 + %g minimally coupled scalars (exploratory continuation%s)"
                % (tr["n_s"], "" if tr["integer_n_s"] else "; NON-INTEGER n_s, not physical"),
                tr["n_relevant"], 4 - tr["n_relevant"], 0, "NUMERICAL", tr["theta"],
                "this script (check Q2c''); not in the literature",
                "scalars only; (g*, lam*, u2*, u3*) = (%s, %s, %s, %s); %s sign domain as the published point"
                % (tr["g*"], tr["lam*"], tr["u2*"], tr["u3*"],
                   "same" if tr["same_sign_domain_as_published_n_s=0_point"] else "DIFFERENT"))
    add("R^2 truncation, exponential cutoff s=1 (Lauscher-Reuter)", 3, 0, 0, "LITERATURE",
        ["2.15 +- 3.79 i", 28.8], "hep-th/0205062 eq. (5.33) and text; values also in arXiv:0902.4630 Tables III, IV",
        "(lam*, g*, beta*) = (0.330, 0.292, 0.005) and the exponents were confirmed by the audit through "
        "arXiv:0902.4630; the statement that theta_3 varies between 8.4 and 28.8 with the cutoff was read by "
        "the builder only")
    add("f(R) polynomial, order n=2 (CPR, optimised cutoff)", 3, 0, 0, "LITERATURE",
        ["1.376 +- 2.325 i", 26.862], "arXiv:0805.2909 Table IV")
    n8 = ["2.407 +- 2.545 i", 1.398, -4.167, "-3.519 +- 5.153 i", -7.464, -10.242, -12.298]
    add("f(R) polynomial, order n=8 (CPR)", 3, 6, 0, "LITERATURE", n8, "arXiv:0805.2909 Table IV",
        "nine couplings: one relevant complex pair + one relevant real exponent; one irrelevant complex pair "
        "+ four irrelevant real exponents")
    add("f(R) polynomial up to R^34 (Falls-Litim-Nikolakopoulos-Rahmede)", 3, None, 0, "LITERATURE",
        "three relevant directions, stable with order", "arXiv:1410.4815",
        "abstract (fixed point for polynomial actions up to the 34th power of the Ricci scalar) and Sec. IV.B "
        "('three relevant directions') read on ar5iv in the repair session; the f(R) system is treated "
        "quantitatively by part A1 of this lab")
    add("EH + two-loop Goroff-Sagnotti counterterm (Gies-Knorr-Lippoldt-Saueressig)", 2, 1, 0, "LITERATURE",
        "two ultraviolet attractive and one repulsive direction", "arXiv:1601.01800 (Phys. Rev. Lett. 116, 211302)",
        "abstract read in the repair session (the builder had quoted this row from memory); three couplings; "
        "numbers not recomputed")
    # consistency of the n = 8 row: 9 exponents, 3 relevant, 6 irrelevant (complex pairs count twice)
    def count(exps):
        n_pos = n_neg = 0
        for e in exps:
            if isinstance(e, str):
                re_ = float(e.split("+-")[0])
                mult = 2
            else:
                re_, mult = float(e), 1
            if re_ > 0:
                n_pos += mult
            else:
                n_neg += mult
        return n_pos, n_neg
    n8_counts = count(n8)
    recomputed = [r for r in rows if r["grade"] in ("NUMERICAL", "THEOREM")]
    eh_rows = [r for r in recomputed if r["truncation"].startswith("Einstein-Hilbert")]
    table_ok = bool(n8_counts == (3, 6) and len(eh_rows) >= 5 and all(r["n_relevant"] == 2 for r in eh_rows)
                    and (fp is None or (fp["n_relevant"], fp["n_irrelevant"]) == (3, 1)))
    rc.add("Q3 number of relevant directions in each available truncation: every Einstein-Hilbert row "
           "recomputed here has 2, the recomputed R + R^2 + C^2 row has 3 + 1, and the quoted f(R) n = 8 row "
           "is internally consistent (9 exponents = 3 relevant + 6 irrelevant)", "NUMERICAL",
           value={"rows": rows, "n8_row_counts_(relevant, irrelevant)": list(n8_counts)}, passed=table_ok,
           hard=False,
           detail="Each row carries its own grade.  Pattern: 2 (EH) -> 3 (any truncation containing R^2), "
                  "with every further operator tested so far irrelevant; the perturbative one-loop HD "
                  "system is the exception (all couplings marginally relevant).  Along the exploratory scalar "
                  "continuation of the R^2 + C^2 flow the count is not constant (see check Q2c''), but the "
                  "rows beyond n_s about 2.4 lie in a different sign domain of the flow and non-integer n_s "
                  "is not physical.")
    lr = {"(lam*, g*, beta*)": [0.330, 0.292, 0.005], "theta": ["2.15 +- 3.79 i", 28.8],
          "cutoff": "exponential shape function, s = 1, type I", "theta_3_range_over_cutoffs": [8.4, 28.8],
          "status": "values confirmed by the audit through arXiv:0902.4630 Tables III, IV; the range over "
                    "cutoffs was read by the builder only"}
    rc.add("Q3b Lauscher-Reuter R^2-truncation values (for comparison with part A1's f(R) N=2 result)",
           "LITERATURE", value=lr, passed=None, reference="hep-th/0205062 eq. (5.33); arXiv:0902.4630 Tables III, IV")
    rc.add("Q3c Benedetti-Machado-Saueressig published values", "LITERATURE",
           value={"(g0,g1,g2,g3)*": [0.00442, -0.0101, 0.00754, -0.0050], "g*": 1.960, "lam*": 0.218,
                  "u2*": 0.008, "u3*": -0.0050, "g*lam*": 0.427, "theta": [2.51, 1.69, 8.40, -2.11]},
           passed=None, reference="arXiv:0901.2984 eqs. (12),(13); arXiv:0902.4630 Tables III-IV")
    return {"table": rows}


# =============================================================================
# open statements, declared inputs, caveats
# =============================================================================
OPEN_STATEMENTS = [
    "A1-OPEN-1 (truncation independence). Let T_n be any exhausting sequence of finite truncations of the "
    "diffeomorphism-invariant theory space containing {1, R, R^2, C^2}. Prove that the D=4 fixed point "
    "g_n* converges as n -> infinity and that dim(UV critical surface of T_n) is eventually constant "
    "(conjecturally 3).  Known: 2 in EH; 3 in every truncation containing R^2 (f(R) to R^34, R^2+C^2); no "
    "truncation contains simultaneously C^2 and the Goroff-Sagnotti term C^3 on a generic background.  "
    "Inside R + R^2 + C^2 the fixed-point conditions have further zeros with G > 0 (module Q2d); every one "
    "found lies across, or on, a propagator-pole hypersurface from the published fixed point, i.e. they are "
    "standard spurious-root candidates.  What is open is a PROOF that the published zero is the continuation "
    "of the Reuter fixed point and that no further zero exists in its sign domain (the multi-start search is "
    "not exhaustive).",
    "A1-OPEN-2 (Weyl direction off Einstein backgrounds). The R + R^2 + C^2 flow resolves only two of the "
    "three four-derivative couplings (Einstein-space projection: C^2 and E are indistinguishable).  State "
    "and prove the sign of the critical exponent of the Weyl-squared coupling on a background that "
    "separates C^2 from E, and show that the one-loop statement 'all five couplings UV-attractive' "
    "(module Q1) is or is not an artefact of the one-loop approximation, as hep-th/0607128 itself conjectures.",
    "A1-OPEN-3 (ghost freedom). At the R^2 + C^2 fixed point the transverse-traceless two-point function "
    "is fourth order with u3* = -0.0050 and 2 g3* - g1* - g0* < 0 at p^2 = k^2 (module Q2).  Prove or refute "
    "that the full momentum-dependent TT propagator at k -> 0 on the trajectory leaving this fixed point has "
    "no additional pole with negative residue in the Lorentzian continuation (form-factor / spectral-"
    "function statement; nothing in this script addresses it).",
    "A1-OPEN-4 (matter, beyond the background approximation). For the Standard-Model field content prove "
    "existence of a fixed point with g* > 0 in a bi-metric (fluctuation-field) computation with "
    "self-interacting, gauged matter, and that its existence is independent of the type-I / type-II "
    "regularisation of the fermions.  Module M shows that inside the Einstein-Hilbert truncation the answer "
    "is scheme dependent at the qualitative level for general (N_S, N_D): type-II matter gives a bounded "
    "existence region, type-I matter none; the f(R) sister lab (part A1) finds that neither the location "
    "nor the connectivity of the type-II Standard-Model point survives enlargement of the truncation.",
    "A1-OPEN-5 (gauge sector). Prove that the gravitational contribution f_g to the gauge beta functions "
    "is non-negative at the gravity-matter fixed point in a gauge- and regulator-independent definition "
    "of the coupling (e.g. from a scattering amplitude), and determine its value.  Module G: for pure "
    "gravity no scheme-independent sign is established (each source has its own threshold: lam* = 1/4 in "
    "the Christiansen-Eichhorn / Eichhorn-Versteegen form, lam* = 1/8 in Folkerts-Litim-Pawlowski); for SM "
    "matter the sign is positive in all scheme x formula combinations evaluated but the size spans two "
    "orders of magnitude, so no number for alpha_Y follows.",
    "A1-OPEN-6 (dimension selection). No statement of the form 'a UV-attractive gravitational fixed point "
    "exists only in D=4' is available: in the Einstein-Hilbert truncation it exists for every D = 3..11 "
    "(module X).  The criterion that does single out D = 4, a classically dimensionless (marginal) gauge "
    "coupling, is EQUIVALENT to D = 4: it is an input, not a selection, and it makes the condition "
    "N_Weyl > 0 redundant.  What remains open is whether any mechanism INSIDE the fixed-point analysis "
    "distinguishes D = 4; e.g. (i) whether the gravity-matter fixed point with Standard-Model field content "
    "exists in D = 5, 6 (Dona-Eichhorn-Percacci report: barely compatible in d = 5, not compatible in d = 6, "
    "within one scheme; not recomputed here), and (ii) whether gauge theories coupled to gravity are UV "
    "complete above four dimensions (Gies hep-th/0305208, pure Yang-Mills without gravity: critical "
    "dimension between 5 and 6; not recomputed here).",
]

DIMENSION_INPUTS = (
    "D is an INPUT everywhere in this part and is never selected by it.  "
    "(1) Module X treats D as an external parameter (integers 3..11 exactly, further integer and rational "
    "values numerically).  For each D the flow is a background-field heat-kernel expansion on a smooth "
    "D-dimensional Riemannian manifold, so a continuum D-manifold is assumed for every D; the module "
    "shows that the existence of a UV-attractive gravitational fixed point does not depend on D.  "
    "(2) Modules M, G, Q1, Q2, Q3 are hard-wired to D = 4: d = 4 in all flows, four-component Dirac "
    "spinors (the Standard Model is counted as N_D = 45/2), the four-dimensional one-loop Standard-Model "
    "gauge beta coefficients (b_Y = 41/6, b_2 = -19/6, b_3 = -7), the heat-kernel coefficients a_0, a_2, "
    "a_4 of four dimensions, the Euler term treated as topological, Ricci-flat four-dimensional "
    "backgrounds in check Q1a', and the Benedetti-Machado-Saueressig flow on four-dimensional Einstein "
    "backgrounds.  The symbolic identity M0a is additionally checked for d = 5, 6 as an identity only.  "
    "(3) Target geometry: background spheres / generic Einstein spaces / Ricci-flat spaces enter as the "
    "usual projection device of the functional renormalisation group and are named in the records; a "
    "smooth manifold is presupposed throughout and nothing here derives it.  "
    "(4) The Standard-Model field content (N_S, N_D, N_V) = (4, 45/2, 12) and the measured gauge couplings "
    "at M_Z are inputs.  "
    "(5) The one criterion in the audited D-scan that singles out D = 4, a classically dimensionless gauge "
    "coupling ([g^2] = L^(D-4)), is equivalent to D = 4: it is an input assumption, not a selection, and it "
    "makes the condition N_Weyl > 0 redundant.  No statement of this part selects D = 4."
)

CAVEATS = [
    "Everything is inside a truncation.  Module M is Einstein-Hilbert only, with free, minimally coupled "
    "matter and abelian vectors; no Yukawa, gauge or Higgs self-interactions feed back into gravity.  The "
    "f(R) sister lab (part A1) finds that the type-II Standard-Model fixed point moves by a factor 3-6 and "
    "is no longer connected to the pure-gravity branch along the linear homotopy at f(R) order N >= 3.",
    "The 11 'schemes' of module M are variants of ONE truncation with ONE set of matter heat-kernel "
    "coefficients (module_M.scheme_independence); they are not independent confirmations.  The four "
    "DEP-closure variants share one transcription of Dona-Eichhorn-Percacci eqs. (23)-(34), which neither "
    "the builder nor the audit re-derived; it is validated only through the printed tables (52 of 54 "
    "numbers).",
    "The one-loop higher-derivative coefficients (133/10, the omega polynomial, 7(56-171 theta)/90, "
    "q(omega), the cutoff-induced terms) and the matter coefficients of the lambda and xi flows are "
    "literature.  They were read from the sources and cross-checked between three papers, but the "
    "one-loop divergences of fourth-order gravity were not recomputed; every THEOREM about module Q1 is "
    "'exact GIVEN the printed coefficients'.",
    "Benchmark matching: Fischer-Litim numbers are compared by rounding at the printed precision; the "
    "other tables by 'rounds or truncates to the printed number' because several papers truncate.  The "
    "entries that match only under truncation are listed per table in the receipt.",
    "'Connected to the pure-gravity fixed point' means: reached by continuation along the stated path with "
    "two relevant directions and lambda* < 1/2 at every sampled point.  It is path dependent near cusps of "
    "the fixed-point surface; the lattice maps (module_M.region_maps) can therefore include sites on a "
    "different sheet.  Claim M-4 quotes the axis-path numbers and reports the other sheet separately.  "
    "Fixed points with g* > 1e3 or 1 - 2 lambda* > 1e3 are treated as non-existent (counted in "
    "numerical_event_counters).",
    "For the DEP 'full' closure there is no complete enumerator: the 2D sign scan seeded with the '1L' "
    "roots can miss roots.  Statements about 'no other two-relevant fixed point' are therefore complete "
    "only for the background closures (exact cubic) and the DEP '1L' closure (resultant, up to pairs of "
    "roots closer than 2e-5 relative in x).",
    "The f_g table deliberately inserts fixed points from one gauge/regulator into f_g formulas derived "
    "in another; only the Eichhorn-Versteegen flow with its own formula is self-consistent.  It shows a "
    "spread, not a calculation in a consistent scheme.",
    "The U(1) numbers use one-loop Standard-Model running without thresholds.  With "
    "Daum-Harst-Reuter-type f_g the fixed point g_Y* is 5-8, where the one-loop gauge beta function is "
    "not trustworthy.",
    "The R^2 + C^2 scalar continuation and the list of further zeros are exploratory.  They were confirmed "
    "at the listed points by the audit's independent solve, concern scalars only, and say nothing about "
    "the Standard Model in the Weyl-squared direction.  The multi-start search is not exhaustive.  The "
    "1% threshold for 'on a propagator pole' was fixed after seeing the data (ratios are listed).",
    "The schematic gauge formula of the audited lab is analysed as a polynomial only (claim X-5b); its "
    "evaluation at f_g = 0.03 and the computed g_N*(D) is an illustration whose D = 5,6,7 versus D >= 8 "
    "split depends on the normalisation of g_N and on a D = 4 benchmark value.",
    "The X2 artefact check depends on scipy's hybr iteration from the audited lab's start points and is "
    "soft for that reason; the existence statement itself (X3a) is exact.",
    "numpy floating-point warnings are switched off (np.seterr(all='ignore')) because the vectorised scans "
    "evaluate the flows across poles on purpose; non-finite values are masked AND counted, Newton "
    "failures and window rejections are counted per reason (numerical_event_counters).  A counted "
    "failure is not distinguishable from 'no fixed point' at a single site without looking at the "
    "counters; the complete enumerators and the self-audit checks M1i, M1k' guard the quoted limits.",
    "Wall-clock timings depend on the load of a machine shared with other jobs.",
]

NOT_DONE = [
    "No comparison with Niedermaier's perturbative fixed point (PRL 103:101303; Nucl. Phys. B 833:226): "
    "the source was not obtained in any session; no graded record refers to it.",
    "No recomputation of the one-loop divergences of fourth-order gravity, of the "
    "Dona-Eichhorn-Percacci anomalous dimensions (eqs. 23-34), or of any literature f_g formula other "
    "than the Folkerts-Litim-Pawlowski optimised-regulator integral.",
    "No Standard-Model fermions or gauge bosons in the R + R^2 + C^2 flow; only n_s scalars, as in the "
    "published flow.",
    "No bi-metric (fluctuation-field) gravity-matter computation beyond implementing DEP's printed "
    "anomalous dimensions; no interacting or non-abelian matter back-reaction.",
    "No type Ib or type III gravity cutoffs; their published fixed-point values are used only as "
    "literature inputs to the f_g table.",
    "Nothing on ghost freedom, reflection positivity or Lorentzian continuation; recorded only as an "
    "open statement (part A3 of the lab treats spectral positivity).",
    "Standard-Model matter in D = 5, 6 was not recomputed; DEP's statement is quoted in an open "
    "statement only.  No gauge beta function in D > 4 is computed.",
    "No character-by-character comparison of the full printed expressions (C14), (C16) of "
    "arXiv:0902.4630 against the source beyond what the audit did (eq. 29, B14 and the opening terms); the "
    "transcription is validated by the identity Q2a with the independent re-derivation and by the "
    "published fixed points.",
    "The range 8.4-28.8 of the Lauscher-Reuter exponent over cutoffs was read by the builder and not "
    "re-verified in the audit or the repair.",
]

def build_disputes(mout):
    """Items where the audit's suggestion was not followed, with evidence computed in this run."""
    ev = {}
    single = []      # maps that cannot change sheet: type II gravity background closures have exactly ONE fixed point (M0d)
    changed = []     # maps whose lattice limit on the N_D = 0 axis exceeds the axis-path limit
    unchanged = []   # all other maps
    try:
        for r in mout["region_maps"]:
            if r["N_V"] != 12.0:
                continue
            key = "largest_theta_abs_max_ratio_in_one_lattice_step_[ratio,from_(N_S,N_D),to_(N_S,N_D)]"
            ax = r["axis_path_N_D=0"]["max_N_S"]
            la = r["connected_max_N_S_at_N_D=0"]
            grav, mat, clo = SCHEMES[r["scheme"]]
            one_sheet = bool(grav == "II" and clo in ("bg1L", "bgRG"))
            chg = bool(ax is not None and la is not None and la > ax)
            ev[r["scheme"]] = {"largest_single_step_ratio_of_theta_abs_max": r[key][0], "at_[from,to]": r[key][1:],
                               "exactly_one_fixed_point_exists_(no_sheet_change_possible)": one_sheet,
                               "lattice_limit_exceeds_axis_path_limit_on_the_N_D=0_axis": chg,
                               "grid_steps_[N_S,N_D]": [r["N_S_axis"][2], r["N_D_axis"][2]]}
            if one_sheet:
                single.append(r[key][0])
            if chg:
                changed.append(r[key][0])
            else:
                unchanged.append(r[key][0])
    except (KeyError, TypeError) as exc:
        ev = {"not available": repr(exc)}
    d = [dict(x) for x in DISPUTES_STATIC]
    d[0]["evidence_computed_in_this_run (N_V = 12 lattice maps)"] = {
        "per_map": ev,
        "largest_single_step_ratio_on_maps_with_exactly_one_fixed_point": max(single) if single else None,
        "largest_single_step_ratio_on_maps_without_a_demonstrated_sheet_change": max(unchanged) if unchanged else None,
        "largest_single_step_ratios_on_maps_with_a_demonstrated_sheet_change": sorted(changed),
        "reading": "ordinary variation without a sheet change already produces single-step ratios of the first "
                   "two sizes; the lattice walk can change sheet with a largest single-step ratio as small as "
                   "the smallest entry of the third.  All numbers depend on the grid spacing (compare the quick, "
                   "standard and full receipts), and a factor chosen in the gap between them would be a number "
                   "tuned after seeing the answer."}
    return d


DISPUTES_STATIC = [
    {
        "item": "M-4 / code defect 3, third part of the suggested fix: 'reject a continuation step when "
                "theta_max jumps by more than a fixed factor'",
        "position": "No disagreement about the finding: it is accepted in full and reproduced (pure-gravity "
                    "sheet ends at N_S = 7 and 16 for the DEP 1L closures; the builder's 10 and 28 lie on "
                    "another sheet), and the first two parts of the suggested fix are implemented (axis-path "
                    "result reported next to the lattice result; theta_abs_max and g* stored per boundary "
                    "site and binned).  Only the jump-factor rule is not adopted as a region definition, "
                    "because it needs a tuned, grid-dependent number; claim M-4 quotes the axis-path limits, "
                    "which need none, and the complete census of two-relevant fixed points.",
        "evidence": "Computed below; see also module_M.axis_profiles_N_V=12 (theta_abs_max along both sheets) "
                    "and module_M.region_maps[*].connected_census_by_theta_abs_max (lattice sites binned at "
                    "the fixed thresholds 10, 30, 100, 1000).",
    },
]

NOTES_FOR_REPORT = [
    "Erratum (module_X.erratum, self-contained text with corrected rows D = 3..11): the D = 6 entry 'None "
    "(harmonic Litim)' of the existing D-scan is a root-finder miss; the audited function is correct and has "
    "a UV-attractive fixed point for every D = 3..11.",
    "A careful reader SHOULD conclude: (i) gravitational fixed-point existence does not discriminate the "
    "dimension; (ii) what singles out D = 4 in the existing argument is the classical marginality of the "
    "gauge coupling together with N_Weyl > 0, a kinematical input equivalent to D = 4; (iii) inside the "
    "Einstein-Hilbert truncation the Standard Model has a gravity fixed point with two relevant directions in "
    "all scheme variants tried, but existence for general matter content is scheme dependent in kind; (iv) the "
    "U(1) statement is a bound satisfied with a margin, not a prediction; (v) the published R + R^2 + C^2 fixed "
    "point (3 relevant + 1 irrelevant) is reproduced to all printed digits.",
    "A careful reader should NOT conclude: that any gauge theory has a UV fixed point in D > 4 (claim X-5b is "
    "algebra of a schematic formula; literature points the other way for D >= 6); that the Standard-Model "
    "fixed point is 'connected to the Reuter fixed point' without the qualifier 'in the Einstein-Hilbert "
    "truncation, along the stated paths'; that 11 schemes are 11 confirmations; that f_g is negative in any "
    "consistent computation; that the further zeros of the R + R^2 + C^2 flow compete with the published "
    "fixed point; or that anything here bears on Lemma A's unitarity clause or on persistence beyond finite "
    "truncations.",
    "Source corrections found by the builder and kept: the f_g formula 5(1-4 lam)/(18 pi (1-2 lam)^2) is "
    "Eichhorn-Held (arXiv:1707.01107), not Eichhorn-Versteegen; the bound on alpha_Y is a LOWER bound on "
    "alpha_Y^-1(M_Pl); Codello-Percacci eq. (1) and Benedetti-Machado-Saueressig eq. (25) print the Euler "
    "term with the sign opposite to the one their beta functions correspond to (immaterial for results).",
    "The audited lab's benchmark f_g = 0.03 matches no source formula (audit cross-part note) and its "
    "alpha_Y*^-1 lies just outside the spread computed here; its printed comparison range '33-55' mixes "
    "GUT-normalised alpha_1^-1 with alpha_Y^-1.",
]


def _fmt_poly(coeffs):
    """integer coefficient list -> 'a x^3 - b x^2 + ...' (ASCII)."""
    n = len(coeffs) - 1
    parts = []
    for i, c in enumerate(coeffs):
        p = n - i
        if c == 0:
            continue
        mon = "" if p == 0 else ("x" if p == 1 else "x^%d" % p)
        mag = abs(c)
        term = ("%d" % mag if (mag != 1 or p == 0) else "") + (" " if (mon and (mag != 1)) else "") + mon
        parts.append(("- " if c < 0 else "+ ") + term)
    s_ = " ".join(parts)
    return s_[2:] if s_.startswith("+ ") else "-" + s_[2:]


def build_claims(xout, mout, gout, q1, q2, q3):
    """The claims registry (final wording).  Every number quoted in a statement is taken from the
    module outputs of THIS run."""
    f4 = lambda v: "n/a" if v is None else "%.4g" % v
    rng2 = lambda o, k_: (o.get(k_) or [None, None])
    dset = lambda lst: ("D in {%s}" % ", ".join(lst)) if lst else "no scanned D"
    C = []

    def add(cid, grade, statement, scope, evidence, checks, receipt_keys):
        if grade not in GRADES:
            raise ValueError(grade)
        C.append({"id": cid, "statement": statement, "grade": grade, "scope": scope, "evidence": evidence,
                  "receipt_keys": list(receipt_keys) + ["checks: " + ", ".join(checks)] if checks else list(receipt_keys),
                  "supporting_checks": list(checks)})

    # ------------------------------------------------------------------ module X
    tab = xout["exact_enumeration"]
    t4, t6, t7 = tab["D=4"], tab["D=6"], tab["D=7"]
    art6 = xout["artefact_reproduction"]["D=6"]["lab_start_grid_end_points_by_kind"]
    fl = xout["fischer_litim_comparison"]
    ws = xout["wide_D_summary"]
    small = xout["litim_small_d"]
    add("X-1", "THEOREM",
        "Reuter's type-Ia, harmonic-gauge (alpha = 1) Einstein-Hilbert flow with Litim threshold functions, "
        "re-derived here from heat-kernel and Hessian data: for every D = 3..11 the fixed-point condition is "
        "an exact integer cubic in x = 1/(1 - 2 lambda) (D = 4: %s; D = 6: %s) with exactly one real root; "
        "that root is positive and has g* > 0, lambda* < 1/2.  This is the flow coded in "
        "critical_point_audit.frg_eh_betas (agreement to %.1e on random points for D = 3..11; the D-dependence "
        "of the audited function is correct)."
        % (_fmt_poly(t4["cubic_integer_coeffs"]), _fmt_poly(t6["cubic_integer_coeffs"]),
           xout["formula_check_max_rel_diff"]),
        "Einstein-Hilbert truncation, Litim cutoff, harmonic gauge, type Ia cutoff, D = 3..11.  The identity "
        "of the engine with the audited function is numerical (check X1); the cubic and its root count are "
        "exact.",
        "Proof [P-X1] in the docstring; sympy Rational coefficients by construction (no nsimplify), Sturm "
        "root counts on (0, oo) and on the real line; universal d = 2 coefficient B1(0) = -38/3 exact.",
        ["X0", "X1", "X3a"], ["module_X.exact_enumeration"])
    add("X-2", "REFUTED_OR_OBSTRUCTION",
        "The entry 'None (harmonic Litim)' for D = 6 in Paper 2, Table 1, the stored value "
        "module_2_coupled_frg['D=6'].has_NGFP = false in critical_point_results.json and the printed line "
        "'D = 6: No physical NGFP found' are wrong.  The audited function itself has a UV-attractive fixed "
        "point at D = 6: g* = %.4f, lambda* = %.6f, theta = %.3f +- %.3f i (D = 7: g* = %.3f, lambda* = %.5f, "
        "theta = %.3f +- %.3f i).  The 'None' is a root-finder miss: the audited script's 16 start points "
        "(g0 <= 5) end as follows at D = 6: %s."
        % (t6["g_star"], t6["lam_star"], t6["theta"][0].real, abs(t6["theta"][0].imag),
           t7["g_star"], t7["lam_star"], t7["theta"][0].real, abs(t7["theta"][0].imag),
           "; ".join("%d x %s" % (v, k) for k, v in sorted(art6.items()))),
        "Statement about the audited function frg_eh_betas (Einstein-Hilbert truncation).  The artefact "
        "reproduction depends on scipy's hybr iteration (soft check X2); the existence of the root does not "
        "(exact cubic, X3a; residual in the audited function < 1e-8).",
        "Same function, same solver, same start grid re-run here; wider starts find the root; corrected rows "
        "for D = 3..11 and the full erratum text are in module_X.erratum.  Rows D = 3, 4, 5 of the table are "
        "numerically correct (X5).",
        ["X2", "X3a", "X3b", "X3d", "X5", "X6d", "X8"], ["module_X.artefact_reproduction", "module_X.erratum"])
    add("X-3", "NUMERICAL",
        "The fixed points of the same flow for D = 4..11 agree with Fischer-Litim hep-th/0602203 Tables 1-4 "
        "(row r_opt) in %d of %d printed numbers (tau, theta', theta'', |theta|; rounding at the printed "
        "precision).  A UV-attractive fixed point with g* > 0, lambda* < 1/2 exists for every further D "
        "scanned (%d values from %s to %s); no upper critical dimension is seen in this truncation.  In the "
        "scanned set the exponents at that fixed point are real for %s; further real roots of the cubic "
        "(g < 0 or lambda > 1/2) appear for %s; a second root with g > 0 (not UV-attractive) appears for %s."
        % (fl["n_matching"], fl["n_numbers"], len(ws["D_list"]), ws["D_list"][0], ws["D_list"][-1],
           dset(ws["D_with_real_exponents_at_the_UV_attractive_fp"]),
           dset(ws["D_with_more_than_one_real_root_x"]), dset(ws["D_with_a_second_fp_g>0_x>0"])),
        "Einstein-Hilbert truncation; the list of scanned D depends on the run mode (meta.mode); roots from "
        "the exact rational cubic, exponents in floating point.",
        "Check X3c is hard (32 numbers); the wide-D scan is soft.",
        ["X3c", "X3e"], ["module_X.fischer_litim_comparison", "module_X.wide_D_scan", "module_X.wide_D_summary"])
    add("X-4", "THEOREM",
        "Litim's independent alpha -> infinity flow (hep-th/0312114 eq. 4): his closed-form fixed point "
        "(eq. 9) satisfies P1 = P2 = 0 identically in d (symbolic).  At d = 7/2, 5, 6, ..., 11 and 13/2 it has "
        "lambda* < 1/2 and two UV-attractive directions; at d = 4 (limit lambda* = 1/4, g* = 1/64) the "
        "exponents are exactly (5 +- i sqrt(167))/3.",
        "The UV-attractivity statement holds at the listed d only: the closed form is real for "
        "d > (1 + sqrt 17)/2 = %.4f but the real part of the exponents is negative below d = %.3f "
        "(NUMERICAL, check X4b)." % (small["closed_form_real_for_d_above"],
                                     small["Re_theta_changes_sign_at_d"] if small["Re_theta_changes_sign_at_d"] else float("nan")),
        "Proof [P-X4]; sympy exact substitution, exact characteristic polynomial at d = 4, 30-digit "
        "evaluation of exact eigenvalue expressions at the other listed d; formulas read from the arXiv "
        "source by the builder and re-read by the audit.",
        ["X4", "X4b"], ["module_X.litim_alpha_inf_flow", "module_X.litim_small_d"])
    add("X-5a", "REFUTED_OR_OBSTRUCTION",
        "The program's statement that D = 4 is selected by continuum critical-point existence is not "
        "supported by its own D-scan: gravitational fixed-point existence does not discriminate the "
        "dimension.  A UV-attractive gravitational fixed point exists in the audited function for every "
        "D = 3..11 (exact cubic; D = 6 included) and for every further D scanned.  The audited verdict "
        "'N_Weyl > 0 and UV-attractive fixed point and D - 4 == 0' is decided by D - 4 == 0 alone.  What "
        "remains of the D = 4 argument is the classical marginality of the gauge coupling ([g^2] = L^(D-4)) "
        "together with the non-vanishing Weyl tensor (N_Weyl > 0 iff D >= 4).  These are kinematical inputs, "
        "the first being equivalent to D = 4 and implying the second; they are not a selection by "
        "critical-point existence.",
        "Refutes a statement of the program (Paper 2 Sec. on continuum critical points, DERIVATION.md lines "
        "54-57, 320-322, 355).  Einstein-Hilbert truncation for the gravitational part; the kinematical part "
        "is truncation independent.",
        "Hard checks X3a, X3b, X7 (exact Boolean table from computed inputs); source inspection X6d.",
        ["X3a", "X3b", "X6d", "X7"], ["module_X.verdict_truth_table", "module_X.erratum"])
    add("X-5b", "THEOREM",
        "The schematic gauge formula beta_{g^2} = (D-4) g^2 - b0 g^4 - f_g g_N g^2, which appears only in the "
        "docstring of the audited script and is never evaluated by it, is the polynomial beta(y) = y (c - b0 y) "
        "in y = g^2 >= 0 with c = D - 4 - f_g g_N.  Its zeros are y = 0 and y* = c/b0 with slopes c and -c.  "
        "Hence for b0 > 0 it has a UV-attractive zero with y >= 0 for every c != 0 (y* if c > 0, the origin if "
        "c < 0), whereas for b0 < 0 (abelian sign) it has none when c > 0.  This is algebra of that formula "
        "only: no gauge fixed point is claimed here for any D > 4.",
        "A polynomial identity.  The formula is schematic (f_g, b0 independent of D; f_g = 0.03 is a D = 4 "
        "benchmark), a one-loop form extrapolated to D - 4 = 1..7; as physics it is not trusted.",
        "Proof [P-X5b]; sympy sign analysis with positive symbols (hard check X6a).  Illustration at the "
        "computed g_N*(D) and f_g = 0.03 for both signs of b0 in module_X.gauge_formula_D_gt_4 "
        "(informational, normalisation dependent).",
        ["X6a", "X6b", "X6d"], ["module_X.gauge_formula_D_gt_4", "module_X.audited_source_inspection"])
    add("X-5c", "OPEN",
        "Whether gauge theories coupled to gravity are UV complete in any dimension D > 4 is open in this "
        "lab: neither the audited script nor this script computes a gauge beta function in D > 4.  The one "
        "non-perturbative literature result quoted (Gies, hep-th/0305208, abstract read; SU(N) Yang-Mills "
        "theory WITHOUT gravity) finds a UV fixed point only below a critical dimension estimated between "
        "5 and 6 and states that non-perturbative renormalizability is excluded for D = 6 and higher.",
        "Literature statement not recomputed; pure Yang-Mills, one truncation; not extended to the "
        "gauge-gravity system.",
        "module_X.gauge_theories_above_four_dimensions_literature (LITERATURE record X6c).",
        ["X6c"], ["module_X.gauge_theories_above_four_dimensions_literature"])

    # ------------------------------------------------------------------ module M
    cpr = mout["CPR_table_II"]
    dsum = mout["DEP_tables_I_III_summary"]
    spread = mout["benchmark_spread"]
    sm_s, nu_s = spread["SM (4, 45/2, 12)"], spread["SM + 3 nu_R (4, 24, 12)"]
    sII, sI = sm_s["type-II matter schemes"], sm_s["type-I matter schemes"]
    nII = nu_s["type-II matter schemes"]
    canc = mout["type_II_near_cancellation"]["SM (4, 45/2, 12)"]
    n_schemes = mout["scheme_independence"]["n_scheme_variants"]
    sheet = mout["sheet_structure_N_V=12"]
    sc_ = lambda k: sheet[k]["scalar_direction_N_D=0"]
    fd_ = lambda k: sheet[k]["fermion_direction_N_S=4"]
    typeII_s = [k for k in sheet if SCHEMES[k][1] == "II"]
    typeI_s = [k for k in sheet if SCHEMES[k][1] == "I"]
    fend = [fd_(k)["pure_gravity_sheet_ends_at_N_D"] for k in typeII_s]
    o_II, o_Ia = sc_("II/II/dep1L")["other_sheet_beyond_the_pure_gravity_sheet"], sc_("Ia/II/dep1L")["other_sheet_beyond_the_pure_gravity_sheet"]
    add("M-1", "THEOREM",
        "The matter contributions are derived from heat-kernel coefficients, not copied: with type-II cutoff "
        "and per-field anomalous dimensions the engine equals Dona-Eichhorn-Percacci eqs. (21),(22) "
        "identically in d = 4, 5, 6 and reproduces their perturbative coefficients (-46, +2, -16) for type-II "
        "and (-22, +2, +8) for type-Ia gravity.  Matter enters the Newton-coupling flow as N_S + 2 N_D - 4 N_V "
        "(type II) but as N_S - N_D - N_V (type I with the Litim shape function), and the cosmological-"
        "constant flow as N_S - 4 N_D + 2 N_V.  For the four background closures the fixed-point condition is "
        "an explicit polynomial in x = 1/(1 - 2 lambda) whose constant term is -(40 - 2 m1) (type II gravity) "
        "or -(14 - m1) (type Ia), m1 the Newton-flow combination; for the Standard Model with type-II cutoffs "
        "it is 11 x^2 + 98 x - 19 (one-loop) and 19 x^2 + 85 x - 19 (RG-improved).",
        "d = 4 (identity M0a also at d = 5, 6); free minimally coupled matter, abelian vectors.  The sign of "
        "the type-I fermion term is for the Litim shape function: in general the coefficient is "
        "-((2/3) Q1 - Q2) up to normalisation and depends on the cutoff shape.",
        "Proof [P-M1]; sympy identities in all couplings, matter numbers and anomalous dimensions; type-I "
        "coefficients also match Codello-Percacci-Rahmede eq. (23).",
        ["M0a", "M0b", "M0c", "M0d"], [])
    add("M-2", "NUMERICAL",
        "Published benchmarks are reproduced: Codello-Percacci-Rahmede Table II pure gravity (16 of 16 numbers "
        "in four schemes, including the audited lab's 0.707 / 0.193 / 1.475 +- 3.043 i; matching only under "
        "truncation: %s); Dona-Eichhorn-Percacci Tables I and III (%d of %d numbers; the two deviating "
        "entries are theta_2 = 1.9514 against the printed 1.954 and 2.1794 against the printed 2.178), "
        "Table IV (five models with a fixed point; MSSM, SU(5), SO(10) without), the large-N_V limit "
        "(lambda* -> 3/8, theta -> (4, 2), eta_h -> 9/10); Eichhorn-Versteegen's Standard-Model point "
        "(G*, Lambda*) = (2.73, -3.76)."
        % ("; ".join(cpr["entries_matching_only_under_truncation"]) or "none",
           dsum["n_matching"], dsum["n_numbers"]),
        "Reproduction of printed numbers; DEP eqs. (23)-(34) are transcribed, not re-derived, and are "
        "validated only by these tables.  Any deviating entry other than the two whitelisted ones fails the "
        "hard check M1b.",
        "Hard checks; match criterion and per-entry 'round'/'trunc' flags in the receipt.",
        ["M1a", "M1b", "M1c", "M1d", "M1e"],
        ["module_M.CPR_table_II", "module_M.DEP_tables_I_III", "module_M.DEP_tables_I_III_summary",
         "module_M.DEP_table_IV", "module_M.DEP_large_NV"])
    add("M-3", "NUMERICAL",
        "In the Einstein-Hilbert truncation (free minimally coupled matter, abelian vectors) the Standard "
        "Model (4, 45/2, 12) and the Standard Model with three right-handed neutrinos (4, 24, 12) have a "
        "fixed point with g* > 0, lambda* < 1/2 and two relevant directions in all %d scheme variants "
        "studied.  It is reached from the pure-gravity fixed point by continuation along the "
        "vectors-scalars-fermions path and along the straight line, with two relevant directions at every "
        "sampled point; a path that adds the fermions first fails for type-II matter.  'Connected' therefore "
        "means: on the same side of the surface N_S + 2 N_D - 4 N_V = 20 (type II gravity) or 14 (type Ia) "
        "where lambda* -> -infinity (background closures).  Standard Model, type-II matter (%d variants): "
        "g* in [%s, %s], lambda* in [%s, %s], 1 - 2 lambda* in [%s, %s], theta_1 in [%s, %s], theta_2 in "
        "[%s, %s]; type-I matter (%d variants): g* in [%s, %s], lambda* in [%s, %s].  With three right-handed "
        "neutrinos, type II: g* in [%s, %s], lambda* in [%s, %s].  The %d variants are NOT independent "
        "confirmations: they share the truncation, the Litim shape function and the same matter heat-kernel "
        "coefficients, and the type-II result rests on the near cancellation N_S + 2 N_D - 4 N_V = 4 + 45 - "
        "48 = +%g (margin to the threshold: %g or %g units, i.e. %g or %g Dirac fermions).  The f(R) sister "
        "lab (part A1) finds neither the location nor the connectivity of the type-II point robust under "
        "enlargement of the truncation."
        % (n_schemes, sII["n_schemes"], f4(sII["g_star_range"][0]), f4(sII["g_star_range"][1]),
           f4(sII["lam_star_range"][0]), f4(sII["lam_star_range"][1]),
           f4(sII["pole_distance_range"][0]), f4(sII["pole_distance_range"][1]),
           f4(sII["theta_1_range"][0]), f4(sII["theta_1_range"][1]),
           f4(sII["theta_2_range"][0]), f4(sII["theta_2_range"][1]),
           sI["n_schemes"], f4(sI["g_star_range"][0]), f4(sI["g_star_range"][1]),
           f4(sI["lam_star_range"][0]), f4(sI["lam_star_range"][1]),
           f4(nII["g_star_range"][0]), f4(nII["g_star_range"][1]),
           f4(nII["lam_star_range"][0]), f4(nII["lam_star_range"][1]), n_schemes,
           canc["type-II matter: m1 = N_S + 2 N_D - 4 N_V"]["sum"],
           canc["margin_in_m1"]["type II gravity"], canc["margin_in_m1"]["type Ia gravity"],
           canc["margin_in_Dirac_fermions"]["type II gravity"], canc["margin_in_Dirac_fermions"]["type Ia gravity"]),
        "Einstein-Hilbert truncation ONLY.  Variants = gravity cutoff type {Ia, II} x matter cutoff type "
        "{I, II} x closure {one-loop, RG-improved background, DEP anomalous dimensions 1L / full} + the "
        "Eichhorn-Versteegen single-metric flow (module_M.scheme_independence says which are not "
        "independent).  Cross-reference, quoted from the audit record and not recomputed here: part A1 "
        "(lemma_a_fr.py), claims A1-C11 (type-II Standard-Model candidate near (g*, lambda*) = (8.9, -11.7) "
        "with a drifting number of relevant directions, a factor 3-6 from the values here; type-I values "
        "comparable) and A1-C12 (along the linear matter homotopy at f(R) order N >= 3 the pure-gravity "
        "branch stalls at tau about 0.11-0.15 and, where followed by arclength continuation, returns to "
        "tau = 0; at N = 1, 2 it connects).",
        "Hard checks: continuation in every variant including the Eichhorn-Versteegen flow (M1g), path "
        "comparison (M1g'), relevant directions along the straight line (M1g''); near cancellation computed "
        "(M1g''').  The audit re-solved the Standard-Model point in 7 of the 11 variants with its own "
        "equations.",
        ["M1g", "M1g'", "M1g''", "M1g'''", "M0d"],
        ["module_M.benchmarks", "module_M.benchmark_spread", "module_M.SM_path_check",
         "module_M.scheme_independence", "module_M.type_II_near_cancellation",
         "module_M.cross_reference_f(R)_sister_lab"])
    add("M-4", "NUMERICAL",
        "Existence of the fixed point for general matter content at N_V = 12 is scheme dependent at the "
        "qualitative level, and it has a sheet structure.  Fermion direction at N_S = 4 (steps of 1/2): with "
        "type-II matter the pure-gravity sheet ends at N_D = %s (range over %d variants; closed form for the "
        "background closures: N_D < 32 with type II gravity, N_D < 29 with type Ia), so the Standard Model "
        "(N_D = 22.5) is inside with a margin of %g to %g Dirac fermions; with type-I matter there is no bound "
        "up to N_D = %g (and a fixed point still exists at N_D = 400).  Scalar direction at N_D = 0: with the "
        "DEP '1L' closures the pure-gravity sheet ends at N_S = %g (type II) and %g (type Ia), consistent with "
        "the DEP 'full' closures (%g and %g); two-relevant fixed points found at larger N_S, up to %g and %g, "
        "lie on a DIFFERENT sheet whose exponents run away (theta_max from %s to %s and from %s to %s, g* up "
        "to %s) before it disappears.  With the one-loop type-II background closure the bound N_S = %g is "
        "genuine (two relevant directions are lost above it); with the other background closures the "
        "pure-gravity sheet reaches the end of the scanned range N_S = %d."
        % ("%g to %g" % (min(fend), max(fend)), len(typeII_s), min(fend) - 22.5, max(fend) - 22.5,
           min(fd_(k)["pure_gravity_sheet_ends_at_N_D"] for k in typeI_s),
           sc_("II/II/dep1L")["pure_gravity_sheet_ends_at_N_S"], sc_("Ia/II/dep1L")["pure_gravity_sheet_ends_at_N_S"],
           sc_("II/II/depFull")["pure_gravity_sheet_ends_at_N_S"], sc_("Ia/II/depFull")["pure_gravity_sheet_ends_at_N_S"],
           sc_("II/II/dep1L")["last_N_S_with_any_two_relevant_fp"], sc_("Ia/II/dep1L")["last_N_S_with_any_two_relevant_fp"],
           f4(rng2(o_II, "theta_abs_max_range")[0]), f4(rng2(o_II, "theta_abs_max_range")[1]),
           f4(rng2(o_Ia, "theta_abs_max_range")[0]), f4(rng2(o_Ia, "theta_abs_max_range")[1]),
           f4(max([v_ for v_ in (rng2(o_II, "g_star_range")[1], rng2(o_Ia, "g_star_range")[1]) if v_ is not None],
                  default=None)),
           sc_("II/II/bg1L")["pure_gravity_sheet_ends_at_N_S"], AXIS_NS_MAX),
        "Einstein-Hilbert truncation, N_V = 12, the 10 variants with a matter-number dependence implemented "
        "in the engine.  'Pure-gravity sheet' = sequential continuation along the axis with two relevant "
        "directions and lambda* < 1/2 at every site; complete enumeration of all other two-relevant fixed "
        "points for the background and DEP '1L' closures (not for DEP 'full').  The two-dimensional lattice "
        "maps (module_M.region_maps; grid depends on the run mode) use nearest-neighbour continuation, which "
        "can go around a cusp onto the other sheet; they are data, the quoted limits are the axis-path ones.  "
        "Closed-form fermion bound at the N_V examined in this run (N_V in {%s}; %d type-II-matter "
        "background-closure columns): the pure-gravity sheet ends before the bound, by a fold, in %s."
        % (", ".join(sorted({k_.split("N_V=")[1] for k_ in mout["fermion_bound_census_vs_closed_form"]}, key=float)),
           len(mout["fermion_bound_census_vs_closed_form"]),
           ("; ".join("%s (N_D = %g instead of %g)" % (k_, v_["pure_gravity_sheet_ends_at_N_D"], v_["closed_form_last_N_D"])
                      for k_, v_ in sorted(mout["pure_gravity_sheet_ends_before_the_closed_form_fermion_bound"].items()))
            or "none of them")),
        "Checks M1k (soft; integer limits equal the audit's independent values), M1k' (hard; axis points are "
        "enumerated roots, closed-form fermion bound), M1l (type I at N_D up to 400), M1i, M1j (maps).",
        ["M1h", "M1i", "M1j", "M1j''", "M1k", "M1k'", "M1l", "M0d"],
        ["module_M.sheet_structure_N_V=12", "module_M.axis_profiles_N_V=12", "module_M.region_maps",
         "module_M.region_digest", "module_M.type_I_matter_large_N_D"])
    isl = mout["DEP_island_probe"]
    add("M-5", "NUMERICAL",
        "In this script's transcription of Dona-Eichhorn-Percacci's '1L-II' equations, at the %d probe points "
        "inside the region of the disconnected island of their Fig. 12 (N_S about 35-68) the only fixed "
        "points with two relevant directions have lambda* > 1/2, beyond the graviton-propagator pole (for "
        "example (45, 0, 12): %s; (65, 1, 12): %s); none has lambda* < 1/2.  That these points ARE the "
        "island of the figure is an inference from their location: the source calls the second fixed point "
        "probably an artifact of the truncation but does not state that it has lambda* > 1/2."
        % (len(isl),
           ", ".join("g* = %s, lambda* = %s" % (f4(f[0]), f4(f[1]))
                     for f in isl["(45.0, 0.0, 12.0)"]["fps_with_lam>1/2_[g,lam,theta]"]
                     if all(t["re"] > 0 for t in f[2])) or "none found",
           ", ".join("g* = %s, lambda* = %s" % (f4(f[0]), f4(f[1]))
                     for f in isl["(65.0, 1.0, 12.0)"]["fps_with_lam>1/2_[g,lam,theta]"]
                     if all(t["re"] > 0 for t in f[2])) or "none found"),
        "Five probe points, DEP '1L' closure with type II cutoffs; 2D sign scan on lambda - 1/2 in "
        "[1e-3, 200] plus Newton; points with lambda* >= 1/2 are excluded from all maps.",
        "Soft check M1h'; the audit re-solved two of the points independently.",
        ["M1h'"], ["module_M.DEP_island_probe"])

    # ------------------------------------------------------------------ module G
    gs = gout["summary"]
    smpl = gout["SM_one_loop"]["M_Pl=1.22089e19"]
    evf = gs["per_formula_spread_over_gravity_schemes"][FG_EV]["SM, type-II matter schemes"]
    foc = gs["infrared_focusing"]
    labb = gs["existing_lab_benchmark"]
    add("G-1", "NUMERICAL",
        "At every Standard-Model-dressed fixed point of module M, f_g > 0 in all %d scheme x formula "
        "combinations evaluated (%d literature formulas), so non-abelian asymptotic freedom is preserved and "
        "a U(1) fixed point exists.  The U(1) statement is a bound, not a prediction: UV completeness needs "
        "g_Y(M_Pl) <= g_Y*, i.e. alpha_Y^-1(M_Pl) >= b_Y/(4 pi f_g), a LOWER bound on alpha_Y^-1.  One-loop "
        "Standard-Model running gives alpha_Y^-1(M_Pl) = %.2f (g_Y = %.4f), which requires f_g >= %.5f; the "
        "computed f_g span [%s, %s], i.e. alpha_Y*^-1 in [%s, %s].  The bound is satisfied in all combinations "
        "evaluated (smallest margin: factor %.2f) and saturated in none.  With the Christiansen-Eichhorn / "
        "Eichhorn-Versteegen formula and type-II matter: f_g in [%s, %s], alpha_Y*^-1 in [%s, %s], g_Y* in "
        "[%s, %s], critical g_Y(173 GeV) in [%s, %s] against %.4f from the measured couplings.  The audited "
        "lab's benchmark f_g = 0.03 (alpha_Y*^-1 = %.1f) lies %s."
        % (gs["n_SM_scheme_formula_combinations"], gs["n_formulas"], smpl["alpha_Y_inv"], smpl["g_Y"],
           gs["f_g_required_for_exact_prediction"],
           f4(gs["SM_fixed_points_all_schemes_f_g_min_max"][0]), f4(gs["SM_fixed_points_all_schemes_f_g_min_max"][1]),
           f4(gs["SM_alpha_Y_star_inv_min_max"][0]), f4(gs["SM_alpha_Y_star_inv_min_max"][1]),
           gs["SM_smallest_margin_f_g_over_required"],
           f4(evf["f_g_min_max"][0]), f4(evf["f_g_min_max"][1]),
           f4(evf["alpha_Y_star_inv_min_max"][0]), f4(evf["alpha_Y_star_inv_min_max"][1]),
           f4(evf["g_Y_star_min_max"][0]), f4(evf["g_Y_star_min_max"][1]),
           f4(evf["critical_g_Y_IR_173GeV_min_max"][0]), f4(evf["critical_g_Y_IR_173GeV_min_max"][1]),
           gs["observed_g_Y(173GeV)_one_loop_from_MZ_inputs"],
           labb["alpha_Y_star_inv = b_Y/(4 pi 0.03 g_N*)"], labb["position"]),
        "Scoped to the scheme x formula combinations evaluated; all but the Eichhorn-Versteegen flow with "
        "its own formula insert a fixed point of one flow into the f_g formula of another.  One-loop "
        "Standard-Model running without thresholds; Einstein-Hilbert fixed points of module M.",
        "Formulas of Christiansen-Eichhorn, Eichhorn-Versteegen, Eichhorn-Held, Daum-Harst-Reuter, "
        "Harst-Reuter, Folkerts-Litim-Pawlowski (with and without cosmological constant; optimised-regulator "
        "integrals recomputed exactly, G0).  Sign structure of the gauge beta function computed (G2).  "
        "Eichhorn-Versteegen's g_Y* = 1.05 reproduced (G6).",
        ["G0", "G1", "G2", "G3", "G5", "G6", "G6'"],
        ["module_G.summary", "module_G.fg_table", "module_G.verdict", "module_G.gauge_beta_sign_analysis"])
    neg = gs["negative_f_g_cases_by_formula"]
    add("G-2", "NUMERICAL",
        "For pure gravity no scheme-independent sign of f_g is established.  Each source has its own "
        "threshold: f_g is proportional to (1 - 4 lambda*) in the Christiansen-Eichhorn / "
        "Eichhorn-Versteegen / Eichhorn-Held form and to (1 - 8 lambda*) in the Folkerts-Litim-Pawlowski "
        "form with the optimised regulator (their lambda_crit = 1/8, recomputed), and published "
        "pure-gravity values of lambda* lie on both sides of each.  Every negative value in the table "
        "(%d fixed-point x formula cases) inserts a fixed point of one flow into the formula of another; "
        "the number of negative cases in which fixed point and formula come from the same flow is %d, and "
        "the self-consistent Eichhorn-Versteegen evaluation is positive.  Separately, any f_g above the "
        "required value maps to a critical g_Y(173 GeV) in [%.4f, %.4f] (largest possible excess over the "
        "observed value %.0f%%, Eichhorn-Versteegen's %.0f%%), so the quoted agreement is largely infrared "
        "focusing."
        % (sum(len(v) for v in neg.values()),
           len(gs["negative_f_g_cases_with_fixed_point_and_formula_from_the_same_flow"]),
           foc["critical_g_Y(173GeV)_range_for_f_g_in_[required, infinity)"][0],
           foc["critical_g_Y(173GeV)_range_for_f_g_in_[required, infinity)"][1],
           100 * foc["largest_possible_excess_over_observed"],
           100 * foc["excess_of_Eichhorn_Versteegen_value_(from 2.73, -3.76)"]),
        "A scheme-spread evaluation, regraded from REFUTED_OR_OBSTRUCTION: no self-consistent computation "
        "with negative f_g is exhibited.  Literature fixed-point values are inputs (LITERATURE).",
        "Soft check G4; table module_G.fg_table with a flag per entry saying whether fixed point and "
        "formula come from the same flow.",
        ["G0", "G4"], ["module_G.summary", "module_G.fg_table"])

    # ------------------------------------------------------------------ module Q1
    fps = q1["fixed_points"]
    uv, other = fps[1], fps[0]
    num = q1["uv_attractivity_numerics"]
    wm = q1["with_matter"]["SM"]
    add("Q1-1", "THEOREM",
        "One-loop higher-derivative gravity (beta functions of Codello-Percacci, hep-th/0607128, as "
        "printed).  At lambda = 0 the beta functions of omega and theta vanish identically, so the literal "
        "zero set is a two-parameter family; the fixed points are those of the REDUCED flow "
        "d(omega, theta)/ds, ds = lambda dt/(4 pi)^2: omega* = (-549 +- 7 sqrt(6049))/200 = (%.5f, %.4f), "
        "theta* = 56/171, with G* = 2/q* = %.4f and Lambda* = 1/(pi q*) = %.4f at the root nearest zero.  The "
        "stability matrix there has characteristic polynomial l^3 (l+2)(l+4): two power-law relevant "
        "directions with exponents exactly 4 and 2 and three marginal ones, which are UV-attractive at second "
        "order (lambda asymptotically free; delta omega ~ t^(-sqrt(6049)/57) = t^(-%.4f); delta theta ~ t^-1), "
        "so all five couplings are free parameters.  The other root has q* < 0, hence G* = %.4f < 0, and is "
        "UV-repulsive in omega."
        % (uv["omega_star_float"], other["omega_star_float"], uv["G_star"], uv["Lambda_star"],
           uv["marginal_sector"]["p_omega_float"], other["G_star"]),
        "Exact GIVEN the printed one-loop coefficients (133/10, (25, 1098, 200)/60, 7(56, 171)/90, q(omega), "
        "cutoff-induced terms), which are literature and were not recomputed; one loop in the "
        "higher-derivative couplings; D = 4.",
        "Proof [P-Q1](a); sympy: zeros of beta_omega/lambda and beta_theta/lambda are solved for, the "
        "two-parameter family is verified symbolically, characteristic polynomial factorised exactly.  The "
        "three universal coefficients are cross-checked as identities against de Berredo-Peixoto-Shapiro "
        "eq. (40) and DEP eq. (43) (Q1a).",
        ["Q1a", "Q1b", "Q1c"], ["module_Q1.fixed_points", "module_Q1.reduced_flow",
                                "module_Q1.literal_zero_set_at_lambda=0"])
    add("Q1-2", "NUMERICAL",
        "Numerical integration of the five-coupling one-loop flow towards the UV converges to that fixed "
        "point for %d of %d random initial conditions in the stated box (%d integration failures), the "
        "distance falling like 1/t (mean slope %.3f, spread %.3f over trajectories).  The basin is not "
        "global: q(omega) < 0 for %.2f < omega < %.2f, where G diverges at finite RG time (example "
        "omega0 = -2: t = %.2f).  With minimally coupled matter the Weyl coupling stays asymptotically free "
        "for any content (coefficient 133/10 + N_S/60 + N_D/10 + N_V/5 > 0) and the exponents of (G, Lambda) "
        "remain exactly 4 and 2 (computed from the Jacobian); for the Standard Model G* = %.4f, "
        "Lambda* = %.4f."
        % (num["n_converging_monotonically"], num["n_trajectories"], num["n_integration_failures"],
           num["mean_log10_distance_slope_last_decade"], num["std_of_slope_over_trajectories"],
           num["q_negative_for_omega_in"][0], num["q_negative_for_omega_in"][1],
           num["blow_up_example_omega0=-2"]["at_t"] if num["blow_up_example_omega0=-2"]["at_t"] else float("nan"),
           wm["G_star"], wm["Lambda_star"]),
        "LSODA, rtol 1e-10, integration to T = %g; the number of trajectories depends on the run mode.  The "
        "matter extension is exact given the printed one-loop gravity betas, the matter coefficients quoted "
        "from arXiv:1311.2898 and the type-II matter heat-kernel terms of the engine (hard check Q1e)."
        % num["T_end"],
        "Soft check Q1d (numerics), hard check Q1e (exact).",
        ["Q1d", "Q1e"], ["module_Q1.uv_attractivity_numerics", "module_Q1.with_matter",
                         "module_Q1.with_matter_general"])
    add("Q1-3a", "THEOREM",
        "Heat-kernel counting on Ricci-flat backgrounds gives d_t[coefficient of Riem^2] (4 pi)^2 = 413/180 "
        "= (2 x 190 + 22 + 11)/180 = 133/20 - 196/45 for fourth-order gravity (and 212/180 = 53/45 for "
        "Einstein gravity), so, with the Weyl-squared coefficient running with 133/20, the Euler coefficient "
        "runs with -196/45.",
        "D = 4, Ricci-flat backgrounds.  Structural inputs not re-derived: factorisation of the fourth-order "
        "graviton operator into two second-order tensor operators, and the ghost weights.",
        "Proof [P-Q1](b); exact integer arithmetic on explicit self-dual, anti-self-dual and mixed Ricci-flat "
        "curvature tensors (tr Omega^2 and tr E^2 in units of Riem^2 are -1 for vectors and -6, +3 for "
        "symmetric tensors); second route through the Benedetti-Machado-Saueressig coefficients (B14) and "
        "the universal limit Q2b.",
        ["Q1a'", "Q2b"], ["module_Q1.riem2_count"])
    add("Q1-3b", "LITERATURE",
        "Sign of the Euler term in the printed actions: hep-th/0607128 eq. (1) and arXiv:0902.4630 eq. (25) "
        "print + (theta/lambda) E, whereas the beta function (7c) with theta* = +56/171 corresponds to an "
        "action term - (theta/lambda) E, the convention of de Berredo-Peixoto-Shapiro hep-th/0412249 "
        "(eqs. 1, 38, 40).  Under the action as printed the fixed point would read theta* = -56/171; "
        "magnitudes, the other fixed-point values and all exponents are unaffected.",
        "A reading of printed equations by the builder (arXiv PDF) and independently by the audit (ar5iv); "
        "the arithmetic it rests on is claim Q1-3a.",
        "module_Q1.euler_sign_convention (informational LITERATURE record Q1a'').",
        ["Q1a''", "Q1a", "Q1a'"], ["module_Q1.euler_sign_convention"])

    # ------------------------------------------------------------------ module Q2
    fp = q2["fixed_point"]
    s1 = q2["with_one_scalar"]
    ms = q2["multistart"]
    cn = ms["counts"]
    scn = q2.get("scalar_continuation", {})
    add("Q2-1", "THEOREM",
        "The non-perturbative R + R^2 + C^2 flow of Benedetti-Machado-Saueressig is implemented from their "
        "trace formula (26) and heat-kernel coefficients (B14): the eight trace-expansion coefficients "
        "re-derived here coincide identically with a transcription of their printed eqs. (C14), (C16); the "
        "four flow equations are linear in the scale derivatives of the couplings; and the universal one-loop "
        "limit d_t g3 (4 pi)^2 = 413/180 is recovered.",
        "D = 4, generic Einstein backgrounds, optimised cutoff.  The transcription of (C14), (C16) was made "
        "by the builder; the audit compared eq. (29), (B14) and the opening terms of each coefficient with "
        "the source.",
        "Proof [P-Q2]; sympy identities in (g0..g3 and the three scale derivatives).",
        ["Q2a", "Q2a'", "Q2b"], ["module_Q2.derived_equals_transcribed"])
    th0 = sorted([t.real for t in fp["theta"]], reverse=True)
    th1 = sorted([t.real for t in s1["theta"]], reverse=True)
    add("Q2-2", "NUMERICAL",
        "The published R + R^2 + C^2 fixed point is reproduced: (g0, g1, g2, g3)* = (%.7f, %.7f, %.7f, %.7f), "
        "i.e. g* = %.4f, lambda* = %.5f, g* lambda* = %.4f, with stability coefficients (%.3f, %.3f, %.3f, "
        "%.3f): %d relevant and %d irrelevant directions, all real.  With one minimally coupled scalar: "
        "(g*, lambda*, u2*, u3*) = (%.4f, %.4f, %.5f, %.5f), theta = (%.3f, %.3f, %.3f, %.3f)."
        % (fp["g0_g1_g2_g3"][0], fp["g0_g1_g2_g3"][1], fp["g0_g1_g2_g3"][2], fp["g0_g1_g2_g3"][3],
           fp["g_Newton"], fp["lambda_cosmological"], fp["g_lambda_product"], th0[0], th0[1], th0[2], th0[3],
           fp["n_relevant"], fp["n_irrelevant"],
           s1["g_Newton"], s1["lambda_cosmological"], s1["g0_g1_g2_g3"][2], s1["g0_g1_g2_g3"][3],
           th1[0], th1[1], th1[2], th1[3]),
        "Truncation: Einstein backgrounds (only two of the three four-derivative couplings are resolved), "
        "optimised cutoff, n_s = 0 and 1.  Published: (0.00442, -0.0101, 0.00754, -0.0050), 1.960, 0.218, "
        "0.427, theta (2.51, 1.69, 8.40, -2.11); one scalar (2.279, 0.251, 0.010, -0.0043), theta (2.67, "
        "1.39, 7.86, -1.50); g0* matches the printed 0.00442 only under truncation.",
        "30-digit Newton on the fixed-point conditions, residual %.1e; stability coefficients from the "
        "implicit-function theorem with exact derivatives, cross-checked by finite differences of the "
        "explicit beta functions and by a displaced start (Q2c-x)." % fp["residual"],
        ["Q2c", "Q2c-x", "Q2c'"], ["module_Q2.fixed_point", "module_Q2.with_one_scalar"])
    track_txt = ", ".join("%d at n_s = %g" % (n_, s_) for s_, n_ in scn.get("n_relevant_sequence", []))
    add("Q2-3", "NUMERICAL",
        "Two exploratory findings about the same flow.  (a) The fixed-point conditions have at least %d "
        "further zeros (%d with G > 0, of which %d also have g0 > 0; %d of the %d lie outside the standard "
        "start box and were reached by Newton iterations leaving it).  %d of them lie across a "
        "propagator-pole hypersurface from the published fixed point (a regularised-propagator denominator, "
        "2 g3 - g1 - g0 or 6 g2 + g1 + 2 g0/3, has the opposite sign), %d on such a pole (denominator "
        "below 1%% of its value at the published point) and %d in the same sign domain: zeros across or "
        "on a pole are standard spurious-root candidates, because they cannot be reached from the published "
        "fixed point without crossing a singularity of the beta functions.  (b) Following the fixed point in "
        "the number n_s of scalars (only integer n_s is physical): u2* passes through infinity at "
        "n_s = %s, beyond which the branch is in a different sign domain of the scalar-sector denominator; "
        "det(dF/dgdot) vanishes at the fixed point at n_s = %s, where the explicit beta functions are "
        "singular; the number of relevant directions along the branch is %s; at integer n_s it differs from "
        "3 only at n_s in {%s}.%s"
        % (cn["n_further_zeros"], cn["n_further_with_G>0"], cn["n_further_with_G>0_and_g0>0"],
           cn["n_further_outside_standard_start_box"], cn["n_further_zeros"],
           cn["n_further_across_a_propagator_pole"], cn["n_further_on_a_propagator_pole"],
           cn["n_further_in_the_same_sign_domain"],
           ("%.4f" % scn["u2_star_diverges_at_n_s"]) if scn.get("u2_star_diverges_at_n_s") else "(not reached)",
           ("%.5f" % scn["det_dF_dgdot_zero_at_n_s"]) if scn.get("det_dF_dgdot_zero_at_n_s") else "(not reached in this mode)",
           track_txt or "(not available)",
           ", ".join("%g" % v for v in scn.get("integer_n_s_where_n_relevant_differs_from_3", [])) or "none",
           ("  Beyond n_s = 4 the fixed-point value g* grows without bound and G* diverges at n_s = %.2f, where "
            "the branch with G* > 0 ends (production tier only; not covered by the audit)."
            % scn["G_star_diverges_at_n_s"]) if scn.get("G_star_diverges_at_n_s") else ""),
        "Exploratory.  Multi-start search: %s; no completeness claim (the list is a lower bound on the set "
        "of zeros).  Continuation in steps of 0.002: %s (range depends on the run mode).  Scalars "
        "only: Standard-Model fermions and vectors are not in this truncation.  Not in the literature; "
        "confirmed at the listed points by the audit's independent solve.  The builder's statement that a "
        "selection principle among the zeros is missing is WITHDRAWN."
        % ("; ".join("%s: %d starts" % (k_, v_["n_starts"]) for k_, v_ in ms["searches"].items()),
           scn.get("end_of_the_followed_branch", "?")),
        "Hard check Q2d (every start accounted for, published point found); soft checks Q2d' (pole "
        "classification) and Q2c'' (continuation; pole and determinant zero where the audit located them).",
        ["Q2d", "Q2d'", "Q2c''"], ["module_Q2.multistart", "module_Q2.scalar_continuation"])

    # ------------------------------------------------------------------ module Q3 and open statements
    add("Q3-1", "LITERATURE",
        "Relevant directions per truncation.  Recomputed here (NUMERICAL / THEOREM rows of the table): "
        "Einstein-Hilbert 2 (all schemes, with or without Standard-Model matter); one-loop "
        "R + R^2 + C^2 + E: 2 power-law plus 3 marginally relevant; non-perturbative R + R^2 + C^2: 3 relevant, "
        "1 irrelevant.  Quoted only: Lauscher-Reuter R^2 truncation (lambda*, g*, beta*) = (0.330, 0.292, "
        "0.005), theta = 2.15 +- 3.79 i and 28.8; Codello-Percacci-Rahmede f(R) n = 2: 1.376 +- 2.325 i and "
        "26.862; n = 8: 2.407 +- 2.545 i, 1.398 and six negative (-4.167, -3.519 +- 5.153 i, -7.464, -10.242, "
        "-12.298); Falls et al. up to R^34: three relevant; Gies-Knorr-Lippoldt-Saueressig "
        "(Einstein-Hilbert plus the Goroff-Sagnotti term): two UV-attractive and one repulsive direction.",
        "Each table row carries its own grade.  Literature rows were read from the sources named in the "
        "rows (builder; the audit confirmed the Lauscher-Reuter and Codello-Percacci-Rahmede numbers; the "
        "Gies-Knorr-Lippoldt-Saueressig abstract and the Falls et al. abstract and Sec. IV.B were read in "
        "the repair) and are not recomputed; the one item read by the builder only (the range of the "
        "Lauscher-Reuter exponent over cutoffs) is marked in its row.",
        "module_Q3.table; soft consistency check Q3.",
        ["Q3", "Q3b", "Q3c"], ["module_Q3.table"])
    add("OPEN-A1", "OPEN",
        "Six exact open statements remain for Lemma A(1) (verbatim in open_statements): (1) convergence of "
        "g*_n and eventual constancy of the critical-surface dimension along an exhausting sequence of "
        "truncations, including a proof that the published R + R^2 + C^2 zero is the continuation of the "
        "Reuter fixed point; (2) the sign of the Weyl-squared exponent on a background separating C^2 from "
        "E; (3) absence of a negative-residue pole in the Lorentzian TT propagator on the trajectory leaving "
        "the R^2 + C^2 fixed point; (4) a g* > 0 fixed point for Standard-Model content in a bi-metric "
        "computation with interacting, gauged matter, independent of type-I/II fermion regularisation; "
        "(5) a gauge- and regulator-independent non-negative f_g with a definite value; (6) any mechanism "
        "inside the fixed-point analysis that distinguishes D = 4 (marginality of the gauge coupling is an "
        "input equivalent to D = 4).",
        "Nothing in this script addresses unitarity or truncation independence; every numerical statement "
        "holds only inside its named truncation.",
        "open_statements.", [], ["open_statements"])
    return C


# =============================================================================
# driver
# =============================================================================
def run(mode: str = "standard", workers=None, output=None) -> dict:
    """Run the lab in the given mode, write the receipt (default path by mode unless `output` is
    given) and return it as a dict.  result['summary']['hard_failed'] > 0 iff a hard check failed."""
    if mode not in ("quick", "standard", "full"):
        raise ValueError(mode)
    workers = DEFAULT_WORKERS if workers is None else int(workers)
    if workers < 1:
        raise ValueError("workers must be >= 1")
    out_path = Path(output) if output else default_receipt_path(mode)
    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    # Vectorised scans evaluate the flows across poles on purpose: floating-point warnings are
    # switched off, non-finite values are masked AND counted (STATS), see CAVEATS.
    np.seterr(all="ignore")
    STATS.clear()
    _PURE_CACHE.clear()
    t0 = time.time()
    started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    rc = Receipt()
    print(f"{STEM}.py  mode={mode}  workers={workers}  seed={SEED}  sha256={script_sha[:16]}...", flush=True)
    timing = {}
    outs = {}

    def timed(label, fn, *args):
        t1 = time.time()
        try:
            res = fn(*args)
        except Exception as exc:        # a crash of a module is a HARD failure, never silent
            tb = traceback.format_exc()
            print(tb, flush=True)
            rc.add(f"{label} completed without an exception", "NUMERICAL",
                   value={"exception": repr(exc), "traceback": tb.splitlines()[-12:]}, passed=False, hard=True,
                   detail="The module raised; later modules that depend on it will fail as well.")
            res = {"crashed": repr(exc)}
        timing[label] = round(time.time() - t1, 2)
        print(f"  ({label}: {timing[label]} s)", flush=True)
        outs[label] = res
        return res

    xout = timed("module_X", module_X, rc, mode)
    mout = timed("module_M", module_M, rc, mode, workers)
    gout = timed("module_G", module_G, rc, mode, mout)
    q1 = timed("module_Q1", module_Q1, rc, mode)
    q2 = timed("module_Q2", module_Q2, rc, mode, workers)
    q3 = timed("module_Q3", module_Q3, rc, mout, q1, q2, xout)

    # ---- claims registry and its consistency with the checks
    try:
        claims = build_claims(xout, mout, gout, q1, q2, q3)
        claims_error = None
    except Exception as exc:
        tb = traceback.format_exc()
        print(tb, flush=True)
        claims = []
        claims_error = {"exception": repr(exc), "traceback": tb.splitlines()[-12:]}

    def find(prefix):
        hits = [c for c in rc.checks if c["name"] == prefix or c["name"].startswith(prefix + " ")]
        return hits

    reg_problems = []
    for cl in claims:
        sup = []
        for pfx in cl["supporting_checks"]:
            hits = find(pfx)
            if len(hits) != 1:
                reg_problems.append(f"{cl['id']}: {len(hits)} checks match '{pfx}'")
                continue
            sup.append({"check": pfx, "passed": hits[0]["passed"], "hard": hits[0]["hard"],
                        "grade": hits[0]["grade"]})
        cl["supporting_checks"] = sup
        failed = [s_["check"] for s_ in sup if s_["passed"] is False]
        cl["supporting_checks_failed"] = failed
        if cl["grade"] == "THEOREM":
            hard_exact = [s_ for s_ in sup if s_["hard"] and s_["grade"] == "THEOREM"]
            if not hard_exact:
                reg_problems.append(f"{cl['id']}: THEOREM claim without a hard THEOREM-graded check")
            if any(s_["passed"] is not True for s_ in hard_exact):
                reg_problems.append(f"{cl['id']}: a hard exact check behind a THEOREM claim did not pass")
    ids = [cl["id"] for cl in claims]
    if len(set(ids)) != len(ids):
        reg_problems.append("duplicate claim ids")
    if claims_error:
        reg_problems.append("build_claims raised: " + claims_error["exception"])
    rc.add("R0 claims registry: every claim has a grade from the vocabulary, every referenced check exists "
           "exactly once, and every THEOREM claim is backed by hard exact checks that passed", "NUMERICAL",
           value={"n_claims": len(claims), "problems": reg_problems,
                  "claims_by_grade": {g_: sum(1 for cl in claims if cl["grade"] == g_) for g_ in GRADES}},
           passed=bool(not reg_problems and len(claims) > 0), hard=True,
           detail="Bookkeeping invariant of the receipt.")

    tally = rc.tally()
    wall = time.time() - t0
    counters = collections.Counter(STATS)
    if isinstance(mout, dict):
        counters.update(mout.get("region_numerical_event_counters", {}))
    audited = PARENT / "critical_point_audit.py"
    result = {
        "meta": {
            "part": "A2",
            "script": script_path.name,
            "script_sha256": script_sha,
            "mode": mode,
            "workers": workers,
            "seeds": {"base": SEED, "X1 random points": SEED, "M1f random probes": SEED + 3,
                      "Q1d trajectories": SEED + 1,
                      "Q2d multistart": "numpy SeedSequence [SEED, 2, box index, formulation index, chunk index]"},
            "versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
                         "sympy": sp.__version__, "mpmath": mp.__version__, "platform": platform.platform()},
            "runtime_s": round(wall, 2),
            "module_seconds": timing,
            "started_utc": started,
            "cpu_count": os.cpu_count(),
            "receipt_path": str(out_path),
            "assignment": "A2: dimension-scan erratum, Einstein-Hilbert + matter, gauge contribution, one-loop "
                          "and non-perturbative R + R^2 + C^2",
            "audited_inputs_sha256": {"critical_point_audit.py": hashlib.sha256(audited.read_bytes()).hexdigest()
                                      if audited.is_file() else None},
            "history": "built by a builder agent, audited by an independent verifier (all claim verdicts and "
                       "code defects of that audit are addressed in this version), repaired in two sessions",
            "sources": {
                "read_from_the_arXiv_PDF_by_the_builder": [
                    "hep-th/9605030", "hep-th/0312114", "hep-th/0602203", "hep-th/0607128", "hep-th/0412249",
                    "hep-th/0205062", "arXiv:0805.2909", "arXiv:0901.2984", "arXiv:0902.4630", "arXiv:0910.4938",
                    "arXiv:1101.6007", "arXiv:1101.5552", "arXiv:1311.2898", "arXiv:1702.07724",
                    "arXiv:1707.01107", "arXiv:1709.07252", "arXiv:1803.04027"],
                "re-read_on_ar5iv_by_the_verifier": [
                    "hep-th/9605030", "hep-th/0602203", "hep-th/0312114", "hep-th/0607128", "hep-th/0412249",
                    "arXiv:0805.2909", "arXiv:0902.4630", "arXiv:1311.2898", "arXiv:1709.07252",
                    "arXiv:1702.07724", "arXiv:1707.01107", "arXiv:1101.6007", "arXiv:0910.4938",
                    "arXiv:1101.5552", "hep-th/0305208 (abstract)"],
                "read_in_the_repair_sessions": [
                    "hep-th/0305208 (abstract)", "arXiv:1601.01800 (abstract)",
                    "arXiv:1410.4815 (abstract; Sec. IV.B on ar5iv)",
                    "arXiv:1101.5552 (abstract; Sec. VIII eqs. 45-47 on ar5iv)"],
                "not_obtained": ["Niedermaier PRL 103:101303 / Nucl. Phys. B 833:226"]},
        },
        "claims": claims,
        "checks": rc.checks,
        "summary": tally,
        "dimension_inputs": DIMENSION_INPUTS,
        "caveats": CAVEATS,
        "not_done": NOT_DONE,
        "open_statements": OPEN_STATEMENTS,
        "disputes": build_disputes(mout),
        "notes_for_report": NOTES_FOR_REPORT,
        "numerical_event_counters": dict(counters),
        "module_X": xout,
        "module_M": mout,
        "module_G": gout,
        "module_Q1": q1,
        "module_Q2": q2,
        "module_Q3": q3,
    }
    result = jsonable(result)
    text = json.dumps(result, indent=1, ensure_ascii=True)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_path.with_name(out_path.name + ".tmp")
    tmp.write_text(text, encoding="ascii")
    os.replace(tmp, out_path)
    print(f"\nreceipt: {out_path}  ({len(text)} bytes)")
    print(f"mode: {mode}   workers: {workers}   runtime: {wall:.1f} s   claims: {len(claims)}")
    print(f"HARD CHECKS: passed {tally['hard_passed']}, failed {tally['hard_failed']}")
    for nm in tally["hard_failed_names"]:
        print(f"  HARD FAILURE: {nm}")
    print(f"SOFT CHECKS: passed {tally['soft_passed']}, failed {tally['soft_failed']}")
    for nm in tally["soft_failed_names"]:
        print(f"  soft failure: {nm}")
    print(f"INFORMATIONAL RECORDS (not counted as passed): {tally['informational']}", flush=True)
    return result


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Lemma A, part A2: D-scan erratum, Einstein-Hilbert + matter, "
                                             "gauge contribution, quadratic gravity.")
    grp = ap.add_mutually_exclusive_group()
    grp.add_argument("--quick", action="store_true", help="smoke tier (about half a minute)")
    grp.add_argument("--standard", action="store_true", help="default tier (a few minutes)")
    grp.add_argument("--full", action="store_true", help="production tier (about 20-25 minutes with 3 workers)")
    ap.add_argument("--workers", type=int, default=DEFAULT_WORKERS, help="worker processes (default 3)")
    ap.add_argument("--output", type=str, default=None,
                    help="receipt path (default: %s_results[_standard|_quick].json next to the script)" % STEM)
    args = ap.parse_args(argv)
    mode = "quick" if args.quick else ("full" if args.full else "standard")
    result = run(mode, workers=args.workers, output=args.output)
    return 1 if result["summary"]["hard_failed"] > 0 else 0


if __name__ == "__main__":
    sys.exit(main())
