"""
Lemma C3 -- Lorentzian phase interference versus the entropic (Kleitman-Rothschild) classes.

QUESTION.  Is Lorentzian phase interference exp(i*beta*S) with a Benincasa-Dowker(-Glaser) action
necessary and / or sufficient to remove the entropic classes of posets from the causal-set path sum,
and what does it NOT do?  (Part C3 of the Lemma C lab; repaired after an independent audit.)

GRADES.  Every CLAIM in the receipt carries exactly one grade:
  THEOREM                 proved below (section PROOFS) and / or verified by exact arithmetic or
                          exhaustive enumeration through hard checks
  NUMERICAL               reproducible evidence inside a stated finite ensemble / size, with errors
  LITERATURE              quoted from a named paper, NOT recomputed here
  REFUTED_OR_OBSTRUCTION  a statement of the program or of the brief shown false, or an obstruction
  OPEN                    the precise statement that remains unproven
CHECKS are computed records {name, passed, hard, detail}.  passed = null means "table, no pass
criterion"; such records are counted as informational, never as passed.

UNIFORM CONTRACT.
  Python:  run(mode='standard', workers=None, output=None) -> dict
  CLI:     python lemma_c_lorentzian.py [--quick | --standard | --full] [--workers N] [--output PATH]
           (default mode standard, default workers 3; --seed S is allowed only together with --output)
  Receipts (default path by mode, no mode overwrites another mode's receipt):
           full -> lemma_c_lorentzian_results.json (canonical), standard -> ..._results_standard.json,
           quick -> ..._results_quick.json
  Receipt keys: meta, claims, checks, dimension_inputs, caveats, not_done, open_statements, disputes,
           check_tally, literature, changes_after_verification, results.
  Exit status is non-zero if and only if a hard check fails.  ASCII output, deterministic seeds.
  Tiers:   quick    seconds; smoke test of every code path (two sprinkling sizes, no scaling criteria)
           standard about 2 minutes with 3 workers
           full     production, about 20-25 minutes with 3 workers: exhaustive enumeration of all posets
                    to N = 9, exact class (5,10,4), sprinklings to N = 4096, continuum integral to M = 240

SOURCES (as read by the builder and re-read by the verifier; see the caveats in the receipt for how).
  arXiv:1001.2725  Benincasa-Dowker            eq (13): S/hbar = N - 2N_1 + 4N_2 - 2N_3 in d = 2 (their N_i
                                               are (i+1)-element inclusive intervals, our N_{i-1});
                                               eq (14): d = 4, N - N_1 + 9N_2 - 16N_3 + 8N_4
  arXiv:1305.2588  Dowker-Glaser               eq (41), Tables 1,2: S_d = -alpha_d (l/lp)^(d-2) [N + (beta_d/alpha_d) sum C_i N_i]
                                               alpha_2=-2, beta_2=4, C=(1,-2,1); alpha_4=-4/sqrt6, beta_4=4/sqrt6,
                                               C=(1,-9,16,-8); -alpha_3=beta_3=(pi/(3 sqrt2))^(2/3)/Gamma(5/3), C=(1,-27/8,9/4)
  arXiv:1709.00064 Loomis-Carlip               two-level orders, saddle point, eqs (4.7), (4.13)-(4.15), appendix
  arXiv:2009.07623 Mathur-Singh-Surya          link action, k-layer orders, Sec. 3.1 remark on d = 2, Sec. 3.4 "KR + dust"
  arXiv:2209.00327 Carlip-Carlip-Surya         KR orders with the full BD action
  arXiv:2311.18238 Carlip-Carlip-Surya         K-layered sets, any dimension (abstract only)
  arXiv:2405.14059 Carlip (review)             status summary, what is not covered
  arXiv:1504.05902 Henson-Rideout-Sorkin-Surya onset of the KR regime (n ~ 40 ... > 85)

CONVENTIONS AND DIMENSION INPUTS.  N_J = number of related pairs x < y with exactly J elements strictly
between (N_0 = links).  Every action is S = unit * s_int with s_int an INTEGER combination:
  BD2    : unit 2            s_int =  N - 2 N0 + 4 N1 - 2 N2     (Dowker-Glaser normalisation, d = 2)
  BD2n13 : unit 1            s_int =  N - 2 N0 + 4 N1 - 2 N2     (Benincasa-Dowker eq (13) normalisation, d = 2)
  BD3    : unit zeta3 / 8    s_int = 8N - 8 N0 + 27 N1 - 18 N2   (Dowker-Glaser, d = 3)
  BD4    : unit 4/sqrt(6)    s_int =  N -   N0 + 9 N1 - 16 N2 + 8 N3   (Dowker-Glaser, d = 4)
  LINK4  : unit 4/sqrt(6)    s_int =  N -   N0                    (link action of arXiv:2009.07623)
with l = l_p; the coupling beta multiplies S (for d = 4 beta = (l/l_p)^2).  theta := beta*unit is the
phase per unit of s_int and phi := |k0|*theta the PHASE PER LINK.  The dimension d is an INPUT of every
one of these actions; nothing in this lab selects a dimension.  In d = 2 the action has no free scale,
so the phase per link is fixed by the normalisation: 4 (Dowker-Glaser) or 2 (Benincasa-Dowker (13)).
Sprinklings into flat d = 2, 3, 4 Alexandrov intervals are TEST ENSEMBLES (target geometries used as
probes), and the three-layer proportions (n/4, n/2, n/4) are the Kleitman-Rothschild input.

PROOFS (the THEOREM claims refer to these by number).

 P1 (bilayer factorisation).  In a poset of height <= 2 no element lies strictly between two related
    elements (that would be a 3-chain), so every relation is a link and N_J = 0 for J >= 1.  For fixed
    layers L1, L2 (|L1| = n1, |L2| = n2) the orders are the subsets E of L1 x L2, N0 = |E|, so the density
    of states in N0 is C(n1 n2, N0) and for S = a N - b N0 + (terms in N_{J>0})
        sum_E exp(i beta S) = e^{i beta a N} (1 + e^{-i beta b})^{n1 n2},
    hence |Z| = |2 cos(beta b / 2)|^{n1 n2}; with the Boltzmann weight, e^{-beta a N}(1+e^{beta b})^{n1 n2},
    and sum_E exp(-eps |E|) = (1 + e^{-eps})^{n1 n2}.

 P2 (no sign condition).  Let a class of orders have action S = a N - b N0 on every member (all classes
    of two-level orders, by P1) and let g(k) >= 0 be the number of members with N0 = k.  Then
    Z = e^{i beta a N} P(phi) with P(phi) = sum_k g(k) e^{-i phi k}, phi = beta b.  k is an integer, so
    P(phi + 2 pi) = P(phi); g is real, so P(-phi) is the complex conjugate of P(phi).  Hence |Z| = |P| is
    an even and 2 pi-periodic function of phi, and |P(2 pi - phi)| = |P(phi)|.  In the variable
    beta' = phi/2 = -mu lambda_0/2 of arXiv:1709.00064 this is |Z(beta')| = |Z(pi - beta')|, a map that
    reverses the sign of tan(beta') and keeps |cos(beta')|.  So no condition on the sign of tan(beta') can
    be a property of the exact sum.

 P3 (all labelled two-level orders).  A labelled poset of height <= 2 on N points is the same thing as a
    set B of k non-minimal elements together with, for each b in B, a NON-EMPTY set of minimal elements
    below it (a subset of the N - k others); N0 = total size of these sets.  Hence the density of states
    is sum_k C(N,k) [(1+x)^{N-k} - 1]^k and Z_N = e^{i a N} sum_k C(N,k) [w^{N-k} - 1]^k, w = 1 + z,
    z = e^{-i phi}.
    (i)  If |w| <= 1 then |w^m - 1| <= 2 and |Z_N| <= sum_k C(N,k) 2^k = 3^N.
    (ii) If rho = |w| > 1 put q = 1/w.  For N = 2n and k = n + j the term is
         C(N,n+j) w^{n^2-j^2} (1 - q^{n-j})^{n+j}, so
         Z_N / (e^{iaN} C(N,n) w^{n^2}) = sum_j [C(N,n+j)/C(N,n)] q^{j^2} (1 - q^{n-j})^{n+j}.
         For fixed j the summand tends to q^{j^2}.  For j <= n/2 it is bounded by e^{K} rho^{-j^2} with
         K = sup_n 2n rho^{-n/2} < infinity (since (1+t)^m <= e^{mt}); for j > n/2 it is bounded by
         4^n rho^{-n^2/4}, and there are at most n such terms.  By dominated convergence the sum tends to
         theta_3(q) = sum_{j in Z} q^{j^2} = prod_{m>=1} (1 - q^{2m})(1 + q^{2m-1})^2, which is non-zero
         for |q| < 1 (Jacobi triple product).  For N = 2n+1 the same argument with half-integer j gives
         Z_N / (e^{iaN} C(N,n) w^{n(n+1)}) -> sum_{j in Z+1/2} q^{j^2 - 1/4} = q^{-1/4} theta_2(q)
         = 2 prod_{m>=1} (1 - q^{2m})(1 + q^{2m})^2, again non-zero.  Hence ln|Z_N| = (N^2/4) ln|w| + O(N).
    So the exp(c N^2) growth of the sum over ALL labelled two-level orders is absent if and only if
    |1 + z| <= 1, i.e. |cos(phi/2)| <= 1/2, i.e. tan^2(phi/2) >= 3.

 P4 (link action on k-layer classes).  Take layers L_1..L_k and an arbitrary set E of pairs between
    CONSECUTIVE layers; the order is the transitive closure.  A chosen pair (a,b), a in L_i, b in L_{i+1},
    is a link (an element strictly between would lie in a layer strictly between).  A relation between
    non-consecutive layers exists only through an intermediate element, so it is not a link.  The
    consecutive-layer relations of the closure are exactly E, so distinct E give distinct orders and
    N0 = |E|: the density of states in N0 is C(M, N0), M = sum_i n_i n_{i+1}, and the link-action sum is
    e^{i theta N}(1+z)^M exactly.

 P5 (tail families).  Let E12 be a free bilayer incidence on (L1, L2) and let every b in L2 carry a
    private chain b < c_1 < ... < c_L.  For a < b the elements strictly between a and c_t are exactly
    b, c_1, ..., c_{t-1}; so each relation of E12 creates one interval of each size J = 0..L and nothing
    else depends on E12: s_int = const + kappa_L |E12| with kappa_L = k_0 + ... + k_{min(L,3)}.
    BD4: kappa = -1, 8, -8, 0, 0, ...; BD2: -2, 2, 0, 0, ...; BD3: -8, 19, 1, 1, ...  (the Dowker-Glaser
    coefficients sum to zero in d = 2, 4 and to -1/8 in d = 3).  For kappa_L = 0 all 2^{n1 n2} members
    (distinct orders) have the same action.  The L = 1 family is the j = 1 block family of P6.

 P6 (block families).  L2 = n3 disjoint blocks of j elements, top element c above exactly block c,
    E12 free.  For a in L1 and block c let i = number of elements of block c above a: this contributes i
    links and, if i >= 1, the relation (a,c) with i elements between, i.e. x^{k0 i + kappa(i)},
    kappa(i) = k_i for i = 1,2,3 and 0 otherwise.  The pairs (a,c) are independent, so
        sum_{E12} x^{s_int} = x^{kN N + k0 j n3} f_j(x)^{n1 n3},  f_j(x) = sum_i C(j,i) x^{k0 i + kappa(i)}.
    With n1 = N/2, n3 = N/(2(j+1)): |Z_family| = exp(r_j N^2), r_j = ln|f_j| / (4(j+1)); the family has
    2^{n1 j n3} members.  Positivity at every coupling: write z = x^{k0}, w_i = x^{k_i}; then
        f_j = (1+z)^j + j z (w_1 - 1) + C(j,2) z^2 (w_2 - 1) + C(j,3) z^3 (w_3 - 1).
    If |1+z| > 1 the bilayer class has rate (1/4) ln|1+z| > 0.  If |1+z| <= 1 the first term is bounded
    and the rest is a polynomial in j whose coefficients vanish only if w_1 = w_2 = w_3 = 1.  BD4:
    w_3 = x^8 = 1 and w_1 = x^9 = 1 force x = 1, which is outside the window; BD2: w_2 = x^{-2} = z = 1 is
    outside the window.  So |f_j| -> infinity with j and some r_j > 0.  By continuity and compactness of
    the closed window, inf over couplings of the best rate is > 0.

 P7 (thin limit).  At fixed (n2, n3) the complete three-layer class sum is
    Z(n1) = x^{kN N} sum_{E23} x^{k0 |E23|} Phi(E23)^{n1}, a finite sum of exponentials in n1.  Grouping
    equal values, Z(n1) x^{-kN N} = sum_lambda C_lambda lambda^{n1} with distinct lambda and C_lambda != 0;
    its generating function sum_{n1} (...) t^{n1} = sum_lambda C_lambda / (1 - lambda t) has radius of
    convergence 1 / max|lambda| (distinct simple poles cannot cancel), so by Cauchy-Hadamard
    limsup |Z(n1)|^{1/n1} = max{|lambda| : C_lambda != 0}.  NOTE: this class has 2^{n1 n2 + n2 n3} members,
    i.e. entropy LINEAR in N at fixed (n2, n3).

 P8 (hourglass).  K_{a,2,c}: a bottom elements below 2 middle elements below c top elements, complete.
    Links: 2a + 2c.  Each of the ac bottom-top relations has exactly the 2 middle elements between.
    So (N0,N1,N2,N3) = (2(a+c), 0, ac, 0), S_BD4 = zeta4 (N - 2(a+c) - 16ac) -> -4 zeta4 N^2 and
    S_BD2 = 2(N - 4(a+c) - 2ac) -> -N^2 for a = c = (N-2)/2.

 P9 (capacity).  A finite poset is the transitive closure of its covering relation, so it is determined
    by the set of upper covers of each element.  If every element has at most kappa upper covers there
    are at most (sum_{j<=kappa} C(N-1,j))^N = exp(O(kappa N ln N)) labelled posets.

 P10 (diamonds).  An elementary diamond i -> j1 -> k, i -> j2 -> k of the Hasse graph contains a 3-chain,
    so the diamond count vanishes on every poset of height <= 2 and on the tail families (two distinct
    2-link paths between the same end points do not exist there).  On the uniform three-layer ensemble
    m(a,c) = number of common middle neighbours is Binomial(n2, 1/4), so E[N_J] = n1 n3 C(n2,J)
    (1/4)^J (3/4)^{n2-J} for J >= 1 and E[#diamonds] = n1 n3 C(n2,2)/16.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import platform
import sys
import time
import traceback
from fractions import Fraction
from pathlib import Path

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")          # one BLAS thread per process; the pool provides the parallelism

import numpy as np

HERE = Path(__file__).resolve().parent
SCRIPT_NAME = "lemma_c_lorentzian.py"
RECEIPT_BY_MODE = {"full": "lemma_c_lorentzian_results.json",
                   "standard": "lemma_c_lorentzian_results_standard.json",
                   "quick": "lemma_c_lorentzian_results_quick.json"}
sys.dont_write_bytecode = True               # importing the existing labs must not create files outside lemmas/
sys.path.insert(0, str(HERE.parent))

ZETA4 = 4.0 / math.sqrt(6.0)
ZETA3 = (math.pi / (3.0 * math.sqrt(2.0))) ** (2.0 / 3.0) / math.gamma(5.0 / 3.0)

# name -> (dimension, unit, (kN, k0, k1, k2, k3))
ACTIONS = {
    "BD2": (2, 2.0, (1, -2, 4, -2, 0)),
    "BD2n13": (2, 1.0, (1, -2, 4, -2, 0)),
    "BD3": (3, ZETA3 / 8.0, (8, -8, 27, -18, 0)),
    "BD4": (4, ZETA4, (1, -1, 9, -16, 8)),
    "LINK4": (4, ZETA4, (1, -1, 0, 0, 0)),
}

DEFAULT_SEED = 20261202
BASE_SEED = DEFAULT_SEED
DEFAULT_WORKERS = 3

# OEIS values, RECALLED from memory (not fetched); they are used only as an external benchmark,
# the internal exactness gates are that sum_P N!/e(P) is an integer and that two code paths agree.
OEIS_A001035_LABELED = {1: 1, 2: 3, 3: 19, 4: 219, 5: 4231, 6: 130023, 7: 6129859, 8: 431723379,
                        9: 44511042511}
OEIS_A006455_NATURAL = {1: 1, 2: 2, 3: 7, 4: 40, 5: 357, 6: 4824, 7: 96428, 8: 2800472,
                        9: 116473461}
# Exact class sums at z = -1 that the independent verifier reproduced with its own code
# (_build/verify/C3/v_three.py).  Benchmark only: typed in from the verifier's report, never an input.
VERIFIER_Z_AT_MINUS_ONE = {
    ((2, 4, 2), "BD4", False): 2368, ((3, 6, 3), "BD4", False): 124150272,
    ((4, 8, 4), "BD4", False): 300193150615552,
    ((2, 4, 2), "BD2", False): -1344, ((3, 6, 3), "BD2", False): -82140000,
    ((4, 8, 4), "BD2", False): 457576646639616,
    ((3, 6, 3), "BD4", True): -7759520, ((4, 8, 4), "BD4", True): -2768240504960,
}
# Labelled posets at N = 7 by height (1, 2, 3, >= 4) and labelled 2D orders at N = 4, 5, 6 from the verifier's
# independent direct enumeration (_build/verify/C3/v_posets.py, v_posets7.py).  Benchmark only, never an input.
VERIFIER_HEIGHT_COUNTS_N7 = (1, 227892, 2583126, 3318840)
VERIFIER_2D_COUNTS = {4: 219, 5: 4231, 6: 129183}


class LabError(RuntimeError):
    """Integrity violation inside a computation (replaces bare asserts, survives python -O)."""


def require(cond, msg):
    if not cond:
        raise LabError(msg)


# ----------------------------------------------------------------------------------------------
# receipt plumbing
# ----------------------------------------------------------------------------------------------
class Receipt:
    """checks: list of {name, passed: true|false|null, hard, detail, kind, claims, data}."""

    def __init__(self) -> None:
        self.checks: list[dict] = []

    def add(self, name, passed, hard, detail, data=None, claims=(), kind="exact"):
        require(kind in ("exact", "numerical", "table"), "bad check kind")
        if passed is not None:
            passed = bool(passed)
        if hard and passed is None:
            passed = False                       # a hard check must have been evaluated
            detail = "NOT EVALUATED (counted as failed). " + detail
        if kind == "table" and passed is not None:
            raise LabError("a table record has no pass criterion: %s" % name)
        rec = {"name": name, "passed": passed, "hard": bool(hard), "detail": detail, "kind": kind,
               "claims": list(claims)}
        if data is not None:
            rec["data"] = data
        self.checks.append(rec)
        flag = "INFO" if passed is None else ("PASS" if passed else "FAIL")
        print("  [%s] [%s] %s" % (flag, "hard" if hard else ("soft" if passed is not None else "----"), name))

    def tally(self) -> dict:
        hp = [c["name"] for c in self.checks if c["hard"] and c["passed"] is True]
        hf = [c["name"] for c in self.checks if c["hard"] and c["passed"] is not True]
        sp = [c["name"] for c in self.checks if not c["hard"] and c["passed"] is True]
        sf = [c["name"] for c in self.checks if not c["hard"] and c["passed"] is False]
        info = [c["name"] for c in self.checks if not c["hard"] and c["passed"] is None]
        return {"hard_passed": len(hp), "hard_failed": len(hf), "hard_failures": hf,
                "soft_passed": len(sp), "soft_failed": len(sf), "soft_failures": sf,
                "informational": len(info)}


def jsonable(x):
    if isinstance(x, dict):
        return {str(k): jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [jsonable(v) for v in x]
    if isinstance(x, (np.integer,)):
        return jsonable(int(x))
    if isinstance(x, (np.floating,)):
        return jsonable(float(x))
    if isinstance(x, (np.bool_,)):
        return bool(x)
    if isinstance(x, np.ndarray):
        return jsonable(x.tolist())
    if isinstance(x, complex):
        return {"re": jsonable(x.real), "im": jsonable(x.imag)}
    if isinstance(x, Fraction):
        return {"num": str(x.numerator), "den": str(x.denominator)}
    if isinstance(x, bool):
        return x
    if isinstance(x, int) and abs(x) > 2 ** 53:
        return str(x)
    if isinstance(x, float) and not math.isfinite(x):
        return str(x)                         # "inf", "-inf", "nan": keep the receipt strict JSON
    return x


def fmt(x, nd=3):
    """Short ASCII number formatting for generated sentences."""
    if x is None:
        return "n/a"
    if isinstance(x, str):
        return x
    if isinstance(x, (int, np.integer)):
        return str(int(x))
    x = float(x)
    if not math.isfinite(x):
        return str(x)
    if x == 0:
        return "0"
    if abs(x) >= 1e5 or abs(x) < 1e-3:
        return "%.*e" % (max(nd - 1, 0), x)
    return "%.*g" % (nd, x)


# ----------------------------------------------------------------------------------------------
# generic poset tools
# ----------------------------------------------------------------------------------------------
def abundances(tc: np.ndarray) -> tuple[int, int, int, int, int]:
    """(N0, N1, N2, N3, R) of a transitively closed strict order given as a boolean matrix."""
    a = tc.astype(np.float64)
    btw = (a @ a)[tc]
    c = np.bincount(np.rint(btw).astype(np.int64), minlength=4)
    return int(c[0]), int(c[1]), int(c[2]), int(c[3]), int(tc.sum())


def s_int(action: str, n: int, ab) -> int:
    k = ACTIONS[action][2]
    return k[0] * n + k[1] * ab[0] + k[2] * ab[1] + k[3] * ab[2] + k[4] * ab[3]


def closure_layers(blocks: list[np.ndarray], sizes: list[int]) -> np.ndarray:
    """Transitive closure of a layered order with link blocks between consecutive layers."""
    n = sum(sizes)
    off = np.concatenate([[0], np.cumsum(sizes)])
    tc = np.zeros((n, n), dtype=bool)
    for i, b in enumerate(blocks):
        tc[off[i]:off[i + 1], off[i + 1]:off[i + 2]] = b
    reach = tc.astype(np.float64)
    cur = reach.copy()
    for _ in range(len(sizes)):
        cur = (cur @ tc.astype(np.float64) > 0).astype(np.float64)
        reach = ((reach + cur) > 0).astype(np.float64)
    return reach > 0


def diamonds(tc: np.ndarray) -> tuple[int, int]:
    """(number of elementary M10 diamonds i->j1->k, i->j2->k built from Hasse links, max link degree).
    Same definition as m10_to_manifold_audit.dag_observables['plaquettes']."""
    a = tc.astype(np.float64)
    links = tc & (np.rint(a @ a) == 0)
    li = links.astype(np.float64)
    l2 = np.rint(li @ li)
    d = int(np.sum(l2 * (l2 - 1.0) / 2.0))
    deg = int(max(links.sum(axis=0).max(), links.sum(axis=1).max())) if tc.shape[0] else 0
    return d, deg


def abund_diamonds_fast(tc: np.ndarray):
    """((N0,N1,N2,N3,R), diamonds, max link degree) with two float32 products.  Every entry of the
    products is an integer count <= n < 2^24, so float32 arithmetic is exact (hard gate G0'')."""
    n = tc.shape[0]
    require(n < (1 << 22), "abund_diamonds_fast: n too large for exact float32 counts")
    a = tc.astype(np.float32)
    p = a @ a
    btw = np.rint(p[tc]).astype(np.int64)
    c = np.bincount(np.minimum(btw, 4), minlength=5)
    links = tc & (p < 0.5)
    del p, a
    li = links.astype(np.float32)
    l2 = li @ li
    s1 = float(l2.sum(dtype=np.float64))
    s2 = float(np.einsum("ij,ij->", l2, l2, dtype=np.float64))
    d = int(round((s2 - s1) / 2.0))
    deg = int(max(links.sum(axis=0).max(), links.sum(axis=1).max())) if n else 0
    return (int(c[0]), int(c[1]), int(c[2]), int(c[3]), int(tc.sum())), d, deg


# independent reference implementation (bit masks, no matrix products); ported from the verifier's
# _build/verify/C3/v_common.py
def ref_closure(n: int, pairs) -> list:
    up = [0] * n
    for i, j in pairs:
        up[i] |= 1 << j
    changed = True
    while changed:
        changed = False
        for i in range(n):
            u = up[i]
            new = u
            m = u
            while m:
                j = (m & -m).bit_length() - 1
                new |= up[j]
                m &= m - 1
            if new != u:
                up[i] = new
                changed = True
    return up


def ref_counts(n: int, up: list):
    """(N0..N3, R, diamonds, max link degree) from up-set bit masks."""
    dn = [0] * n
    for i in range(n):
        m = up[i]
        while m:
            j = (m & -m).bit_length() - 1
            dn[j] |= 1 << i
            m &= m - 1
    cnt = [0, 0, 0, 0]
    rel = 0
    cov = [0] * n
    indeg = [0] * n
    for i in range(n):
        m = up[i]
        while m:
            j = (m & -m).bit_length() - 1
            m &= m - 1
            rel += 1
            b = bin(up[i] & dn[j]).count("1")
            if b <= 3:
                cnt[b] += 1
            if b == 0:
                cov[i] |= 1 << j
                indeg[j] += 1
    d = 0
    for i in range(n):
        paths: dict = {}
        m = cov[i]
        while m:
            j = (m & -m).bit_length() - 1
            m &= m - 1
            mm = cov[j]
            while mm:
                k = (mm & -mm).bit_length() - 1
                mm &= mm - 1
                paths[k] = paths.get(k, 0) + 1
        for v in paths.values():
            d += v * (v - 1) // 2
    deg = max([bin(c).count("1") for c in cov] + indeg) if n else 0
    return (cnt[0], cnt[1], cnt[2], cnt[3], rel), d, deg


def ref_extend(posets, n: int):
    """Generator.  Direct enumeration of labelled posets, independent of the naturally-labelled / N!/e(P) route.
    posets: list of tuples up[0..n-1] (bit masks of the elements above each element).  Adds the element n in
    all consistent ways: a down-closed set D below it and an up-closed set U above it with D < U elementwise.
    Every labelled poset on n+1 points arises exactly once.  Ported from the verifier's v_posets_lib.py."""
    full = (1 << n) - 1
    for up in posets:
        dn = [0] * n
        for i in range(n):
            m = up[i]
            while m:
                j = (m & -m).bit_length() - 1
                dn[j] |= 1 << i
                m &= m - 1
        for D in range(1 << n):
            ok_d = True
            m = D
            common_up = full
            while m:
                j = (m & -m).bit_length() - 1
                m &= m - 1
                if dn[j] & ~D:
                    ok_d = False
                    break
                common_up &= up[j]
            if not ok_d:
                continue
            cand = common_up & ~D
            sub = cand
            while True:
                U = sub
                ok_u = True
                m = U
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    if up[j] & ~U:
                        ok_u = False
                        break
                if ok_u:
                    new = list(up)
                    m = D
                    while m:
                        j = (m & -m).bit_length() - 1
                        m &= m - 1
                        new[j] |= (1 << n) | U
                    new.append(U)
                    yield tuple(new)
                if sub == 0:
                    break
                sub = (sub - 1) & cand


def ref_height(n: int, up) -> int:
    dn = [0] * n
    for i in range(n):
        m = up[i]
        while m:
            j = (m & -m).bit_length() - 1
            dn[j] |= 1 << i
            m &= m - 1
    h = [0] * n
    for i in sorted(range(n), key=lambda i: bin(dn[i]).count("1")):
        best = 0
        m = dn[i]
        while m:
            j = (m & -m).bit_length() - 1
            m &= m - 1
            best = max(best, h[j])
        h[i] = best + 1
    return max(h) if n else 0


def ref_hist_key(n: int, up) -> tuple:
    """(min(height,4), N0, N1, N2, N3, maximal number of upper covers of an element) of a labelled poset."""
    (c0, c1, c2, c3, _rel), _d, _deg = ref_counts(n, list(up))
    dn = [0] * n
    for i in range(n):
        m = up[i]
        while m:
            j = (m & -m).bit_length() - 1
            dn[j] |= 1 << i
            m &= m - 1
    maxup = 0
    for i in range(n):
        m = up[i]
        k = 0
        while m:
            j = (m & -m).bit_length() - 1
            m &= m - 1
            if (up[i] & dn[j]) == 0:          # no element strictly between: j covers i
                k += 1
        maxup = max(maxup, k)
    return (min(ref_height(n, up), 4), c0, c1, c2, c3, maxup)


def direct_labelled_histograms(nmax: int):
    """({N: {key: number of labelled posets}} for N = 1..nmax, list of all labelled posets on nmax points);
    key as in ref_hist_key."""
    out = {}
    posets = [()]
    for n in range(nmax):
        posets = list(ref_extend(posets, n))
        hist: dict = {}
        for up in posets:
            key = ref_hist_key(n + 1, up)
            hist[key] = hist.get(key, 0) + 1
        out[n + 1] = hist
    return out, posets


def direct_chunk_task(args) -> dict:
    """Worker: histogram of all one-point extensions of a chunk of labelled posets (direct enumerator)."""
    n = args["n"]
    hist: dict = {}
    cnt = 0
    for up in ref_extend(args["posets"], n):
        key = ref_hist_key(n + 1, up)
        hist[key] = hist.get(key, 0) + 1
        cnt += 1
    return {"kind": "direct", "N": n + 1, "hist": hist, "children": cnt}


def tc_to_up(tc: np.ndarray) -> list:
    n = tc.shape[0]
    return [int(sum(1 << int(j) for j in np.nonzero(tc[i])[0])) for i in range(n)]


def gauss_pow(a: int, b: int, m: int) -> tuple[int, int]:
    """(a + i b)^m with exact Python integers."""
    ra, rb = 1, 0
    pa, pb = a, b
    while m:
        if m & 1:
            ra, rb = ra * pa - rb * pb, ra * pb + rb * pa
        pa, pb = pa * pa - pb * pb, 2 * pa * pb
        m >>= 1
    return ra, rb


def eval_dos(dos: dict, theta: float, prec_digits: int | None = None):
    """sum_s g(s) exp(i theta s) for an exact integer density of states; mpmath if requested."""
    if prec_digits is None:
        tot = 0j
        for s, g in dos.items():
            tot += float(g) * complex(math.cos(theta * s), math.sin(theta * s))
        return tot
    import mpmath as mp
    with mp.workdps(prec_digits):
        tot = mp.mpc(0)
        th = mp.mpf(theta)
        for s, g in dos.items():
            tot += mp.mpf(g) * mp.expj(th * s)
        return tot


def log10_abs_dos(dos: dict, theta, total_bits: int) -> float:
    """log10 |sum g(s) e^{i theta s}| evaluated with enough mpmath digits to beat cancellation.
    theta may be a float or one of the strings 'pi', 'pi/2' (evaluated at working precision)."""
    import mpmath as mp
    digits = int(total_bits * 0.302) + 40
    with mp.workdps(digits):
        if theta == "pi":
            th = +mp.pi
        elif theta == "pi/2":
            th = mp.pi / 2
        else:
            th = mp.mpf(theta)
        tot = mp.mpc(0)
        for s, g in dos.items():
            tot += mp.mpf(g) * mp.expj(th * s)
        a = abs(tot)
        return float(mp.log10(a)) if a > 0 else float("-inf")


def kernel_gates(rc: Receipt) -> None:
    """G0: abundance kernel against the existing program lab (import only);
    G0': matrix kernels against the independent bit-mask reference; G0'': fast float32 kernel."""
    print("\n[G0] kernel gates")
    rng = np.random.default_rng([BASE_SEED, 90])
    try:
        from critical_point_audit import interval_abundances
        same = True
        ncmp = 0
        for _ in range(20):
            n = int(rng.integers(5, 40))
            tc = closure_layers([rng.random((n // 3, n // 3)) < 0.4, rng.random((n // 3, n - 2 * (n // 3))) < 0.4],
                                [n // 3, n // 3, n - 2 * (n // 3)])
            same &= tuple(abundances(tc)[:4]) == tuple(interval_abundances(tc))
            ncmp += 1
        rc.add("G0 abundance kernel equals critical_point_audit.interval_abundances on random layered orders",
               same, True, "%d random three-layer orders, exact integer equality of (N0,N1,N2,N3)" % ncmp,
               claims=["C3-T1"])
    except ImportError as exc:
        rc.add("G0 abundance kernel equals critical_point_audit.interval_abundances on random layered orders",
               False, False, "NOT RUN: the existing lab could not be imported (%s). Reported as a soft failure; "
               "the independent gate G0' below does not depend on that file." % exc, kind="numerical")
    ok = True
    ncmp = 0
    for trial in range(36):
        n = int(rng.integers(4, 26))
        if trial % 3 == 0:                              # random layered order
            a, b = max(1, n // 3), max(1, n // 3)
            b12, b23 = rng.random((a, b)) < 0.5, rng.random((b, n - a - b)) < 0.5
            tc = closure_layers([b12, b23], [a, b, n - a - b])
            pairs = [(int(i), a + int(j)) for i, j in zip(*np.nonzero(b12))]                 + [(a + int(i), a + b + int(j)) for i, j in zip(*np.nonzero(b23))]
            ok &= tc_to_up(tc) == ref_closure(tc.shape[0], pairs)     # closure_layers against the bit-mask closure
        elif trial % 3 == 1:                            # random 2D order (intersection of two linear orders)
            p = rng.permutation(n)
            tc = (np.arange(n)[:, None] < np.arange(n)[None, :]) & (p[:, None] < p[None, :])
        else:                                           # transitive closure of a random DAG
            g = np.triu(rng.random((n, n)) < 0.25, 1)
            r = g.astype(np.float64)
            for _ in range(n):
                r = ((r + r @ r) > 0).astype(np.float64)
            tc = r > 0
        ab = abundances(tc)
        dd = diamonds(tc)
        fast = abund_diamonds_fast(tc)
        ref = ref_counts(tc.shape[0], tc_to_up(tc))
        ok &= (tuple(ab) == tuple(ref[0])) and (dd == (ref[1], ref[2])) and (fast == ((ab), dd[0], dd[1]))
        ncmp += 1
    rc.add("G0' interval abundances, diamond count and max link degree: matrix kernels (float64 and fast float32) "
           "equal an independent bit-mask implementation", ok, True,
           "%d random posets (layered, 2D orders, closures of random DAGs), n = 4..25; exact integer equality; on the "
           "layered cases the transitive closure itself is compared with an independent bit-mask closure; "
           "the reference is ported from the verifier's own code" % ncmp, claims=["C3-T1", "C3-O4a"])


# ----------------------------------------------------------------------------------------------
# L1  bilayer factorisation (P1), coupling windows, symmetry (P2)
# ----------------------------------------------------------------------------------------------
TAN_LC_RIGOROUS = math.sqrt(27.0 / 4.0 * math.exp(-0.5) - 1.0)     # Loomis-Carlip (4.15): 1.759...


L1_SHAPES = {"quick": [(2, 2), (2, 3), (3, 3), (2, 5)],
             "standard": [(1, 4), (2, 2), (2, 3), (3, 3), (2, 5), (3, 4), (2, 7), (4, 4)],
             "full": [(1, 4), (2, 2), (2, 3), (3, 3), (2, 5), (3, 4), (2, 7), (4, 4), (3, 6)]}
L1B_SIZES = {"quick": [8, 40], "standard": [8, 40, 100, 200], "full": [8, 40, 100, 200, 400]}


def bilayer_enum_task(args) -> dict:
    """Worker: exhaustive enumeration of one bilayer class through the GENERIC interval-abundance kernel."""
    n1, n2 = args["shape"]
    m = n1 * n2
    n = n1 + n2
    dos0: dict = {}
    higher = 0
    for code in range(1 << m):
        bits = np.array([(code >> t) & 1 for t in range(m)], dtype=bool).reshape(n1, n2)
        tc = np.zeros((n, n), dtype=bool)
        tc[:n1, n1:] = bits
        ab = abundances(tc)
        higher += ab[1] + ab[2] + ab[3]
        dos0[ab[0]] = dos0.get(ab[0], 0) + 1
    return {"kind": "bilayer_enum", "shape": [n1, n2], "dos0": dos0, "higher": higher}


def l1b_task(args) -> dict:
    """Worker: exact Gaussian-rational evaluation of sum_k C(M,k) z^k at z = (3-4i)/5 for the equal-halves
    bilayer class on N points:  sum_k C(m,k) (3-4i)^k 5^(m-k)  versus  (8-4i)^m   [both are 5^m sum_E z^{|E|}]."""
    n = args["N"]
    m = (n // 2) * (n - n // 2)
    re = im = 0
    c = 1
    pa, pb = 1, 0
    p5 = 5 ** m
    for k in range(m + 1):
        re += c * pa * p5
        im += c * pb * p5
        c = c * (m - k) // (k + 1)
        pa, pb = pa * 3 + pb * 4, pb * 3 - pa * 4
        p5 //= 5
    ea, eb = gauss_pow(8, -4, m)
    same = (re == ea) and (im == eb)
    mod2 = Fraction(ea * ea + eb * eb, 25 ** m * 4 ** m)
    closed = Fraction(4, 5) ** m
    return {"kind": "l1b", "N": n, "n1*n2": m, "explicit_sum_equals_(1+z)^M": same,
            "|Z|^2/count^2 == (4/5)^M": mod2 == closed,
            "log10(|Z|/count)": 0.5 * m * math.log10(0.8),
            "log10|Z|": m * math.log10(math.sqrt(3.2))}


def l1_bilayer(mode: str, rc: Receipt, enum_res: list, l1b_rows: list) -> dict:
    print("\n[L1] bilayer factorisation")
    out: dict = {}
    shapes = L1_SHAPES[mode]
    # (a) exhaustive enumeration through the GENERIC interval-abundance code (worker tasks): the density of
    #     states in N0 must be the binomial coefficient and N1 = N2 = N3 = 0 for every order.
    by_shape = {tuple(r["shape"]): r for r in enum_res}
    require(set(by_shape) == set(shapes), "l1_bilayer: enumeration results do not cover the configured shapes")
    enum_rows = []
    all_ok = True
    dos_by_shape = {}
    for n1, n2 in shapes:
        m = n1 * n2
        dos0 = by_shape[(n1, n2)]["dos0"]
        higher = by_shape[(n1, n2)]["higher"]
        ok = (higher == 0) and all(dos0.get(k, 0) == math.comb(m, k) for k in range(m + 1)) \
            and sum(dos0.values()) == 2 ** m
        all_ok &= ok
        dos_by_shape[(n1, n2)] = dos0
        enum_rows.append({"n1": n1, "n2": n2, "orders": 2 ** m, "dos_is_binomial_and_NJ>0_vanish": ok})
    rc.add("L1a bilayer: exhaustive enumeration gives N1=N2=N3=0 and density of states C(n1 n2, N0)",
           all_ok, True, "all 2^(n1 n2) orders of %d shapes (up to %d orders) through the generic abundance kernel; "
           "exact integers" % (len(shapes), max(r["orders"] for r in enum_rows)),
           data={"rows": enum_rows}, claims=["C3-T1", "C3-V1"])

    # (a') closed forms for all three BD actions, Lorentzian (with phase) and Euclidean, from the
    #      ENUMERATED density of states
    worst_l = worst_e = worst_r = 0.0
    ncmp = 0
    betas_l = (0.3, 1.0, 1.7, 2.9, -0.8)
    betas_e = (0.25, 1.0, -0.5)
    eps_list = (0.5, 2.0, 5.0)
    for (n1, n2), dos0 in dos_by_shape.items():
        m, n = n1 * n2, n1 + n2
        for act in ("BD2", "BD2n13", "BD3", "BD4"):
            _d, unit, k = ACTIONS[act]
            a_, b_ = unit * k[0], unit * abs(k[1])
            for beta in betas_l:
                z = sum(g * complex(math.cos(beta * unit * (k[0] * n + k[1] * kk)), math.sin(beta * unit * (k[0] * n + k[1] * kk)))
                        for kk, g in dos0.items())
                closed = complex(math.cos(beta * a_ * n), math.sin(beta * a_ * n)) * (1 + complex(math.cos(beta * b_), -math.sin(beta * b_))) ** m
                worst_l = max(worst_l, abs(z - closed) / 2 ** m,
                              abs(abs(z) - abs(2 * math.cos(beta * b_ / 2)) ** m) / 2 ** m)
                ncmp += 1
            for beta in betas_e:
                ze = sum(g * math.exp(-beta * unit * (k[0] * n + k[1] * kk)) for kk, g in dos0.items())
                closed_e = math.exp(-beta * a_ * n) * (1 + math.exp(beta * b_)) ** m
                worst_e = max(worst_e, abs(ze / closed_e - 1))
                ncmp += 1
        for eps in eps_list:
            zr = sum(g * math.exp(-eps * kk) for kk, g in dos0.items())
            worst_r = max(worst_r, abs(zr / (1 + math.exp(-eps)) ** m - 1))
            ncmp += 1
    rc.add("L1a' enumerated bilayer sums equal the closed forms for BD2 (both normalisations), BD3, BD4: "
           "Lorentzian e^{i beta a N}(1+e^{-i beta b})^M, Euclidean e^{-beta a N}(1+e^{beta b})^M, and "
           "sum_E exp(-eps|E|) = (1+e^{-eps})^M",
           worst_l < 1e-12 and worst_e < 1e-11 and worst_r < 1e-12, True,
           "%d comparisons; max deviation Lorentzian %.1e (in units of the class size), Euclidean %.1e and real "
           "per-link weight %.1e (relative); beta in %s / %s, eps in %s" % (ncmp, worst_l, worst_e, worst_r, betas_l, betas_e, eps_list),
           data={"max_dev_lorentz": worst_l, "max_dev_euclid": worst_e, "max_dev_real_link_weight": worst_r},
           claims=["C3-T1", "C3-T5a", "C3-T6", "C3-V4"])

    # (b) exact evaluation at N up to 400 with Gaussian rationals (worker tasks): z = e^{-i phi}, cos phi = 3/5.
    sizes = L1B_SIZES[mode]
    rows = sorted([{k: v for k, v in r.items() if not k.startswith("_") and k != "kind"} for r in l1b_rows], key=lambda r: r["N"])
    require([r["N"] for r in rows] == sizes, "l1_bilayer: exact large-N results do not cover the configured sizes")
    ok_all = all(r["explicit_sum_equals_(1+z)^M"] and r["|Z|^2/count^2 == (4/5)^M"] for r in rows)
    rc.add("L1b exact Gaussian-rational evaluation of sum_k C(M,k) z^k, z=(3-4i)/5, up to N=%d" % sizes[-1],
           ok_all, True, "explicit binomial sum equals (8-4i)^M / 5^M and |Z|^2/count^2 = (4/5)^M with exact integers. "
           "Here |1+z|^2 = 16/5 > 1: |Z|/count decays (10^%.1f at N=%d) while |Z| itself grows (10^+%.1f): relative "
           "suppression is not absolute suppression." % (rows[-1]["log10(|Z|/count)"], sizes[-1], rows[-1]["log10|Z|"]),
           data={"rows": rows}, claims=["C3-T1"])

    # (c) coupling windows.  |Z_bilayer| = |2 cos(phi/2)|^(n1 n2) with phi = phase per link; checked on the
    #     enumerated density of states at the window edges, at the centre and just inside / outside.
    tab = []
    win_ok = True
    worst_w = 0.0
    for name in ("BD2", "BD2n13", "BD3", "BD4"):
        d, unit, k = ACTIONS[name]
        b_link = abs(k[1]) * unit                         # S changes by -b_link per link
        beta_lo, beta_hi = (2 * math.pi / 3) / b_link, (4 * math.pi / 3) / b_link
        for (n1, n2), dos0 in dos_by_shape.items():
            m = n1 * n2
            for phi, expect in ((2 * math.pi / 3, "one"), (4 * math.pi / 3, "one"), (math.pi, "zero"),
                                (2 * math.pi / 3 + 0.05, "below"), (2 * math.pi / 3 - 0.05, "above"),
                                (4 * math.pi / 3 - 0.05, "below"), (4 * math.pi / 3 + 0.05, "above")):
                beta = phi / b_link
                z = abs(sum(g * complex(math.cos(beta * unit * k[1] * kk), math.sin(beta * unit * k[1] * kk)) for kk, g in dos0.items()))
                pred = abs(2 * math.cos(phi / 2)) ** m
                worst_w = max(worst_w, abs(z - pred) / max(1.0, pred))
                if expect == "one":
                    win_ok &= abs(z - 1.0) < 1e-9
                elif expect == "zero":
                    win_ok &= z < 1e-9
                elif expect == "below":
                    win_ok &= z < 1.0
                else:
                    win_ok &= z > 1.0
        tab.append({"action": name, "d": d, "phase_per_link_at_beta_1": b_link,
                    "first_window_beta_in": [beta_lo, beta_hi],
                    "period_in_beta": 2 * math.pi / b_link,
                    "|2cos(phi/2)|_at_beta_1": abs(2 * math.cos(b_link / 2)),
                    "absolutely_suppressed_at_beta_1": abs(2 * math.cos(b_link / 2)) < 1})
    win_ok &= worst_w < 1e-9
    rc.add("L1c coupling windows from the enumerated sums: |Z| = 1 at phase per link 2pi/3 and 4pi/3, 0 at pi, "
           "< 1 just inside and > 1 just outside, for BD2 (both normalisations), BD3, BD4",
           win_ok, True, "all enumerated shapes; max deviation from |2cos(phi/2)|^M: %.1e. Phase per link at beta = 1: %s. "
           "The criterion |cos(phi/2)| < 1/2 is even and 2pi-periodic in phi."
           % (worst_w, ", ".join("%s %.4f" % (t["action"], t["phase_per_link_at_beta_1"]) for t in tab)),
           data={"windows": tab}, claims=["C3-T1", "C3-T5a", "C3-V1"])

    # (d) symmetry of the exact sum (P2) and the d = 2 value in both normalisations
    sym_dev = 0.0
    nsym = 0
    test_phis = (0.37, 1.1, 2.0, 2.6, 4.0)
    dos_sets = [("bilayer %s" % (s,), d0) for s, d0 in dos_by_shape.items()]
    for nn in (5, 8, 11):
        dos_sets.append(("all labelled two-level orders N=%d" % nn, height2_formula_dos(nn)))
    for _label, d0 in dos_sets:
        cnt = float(sum(d0.values()))
        for phi in test_phis:
            z0 = abs(sum(g * complex(math.cos(phi * kk), -math.sin(phi * kk)) for kk, g in d0.items()))
            for other in (-phi, phi + 2 * math.pi, 2 * math.pi - phi):
                z1 = abs(sum(g * complex(math.cos(other * kk), -math.sin(other * kk)) for kk, g in d0.items()))
                sym_dev = max(sym_dev, abs(z0 - z1) / cnt)
                nsym += 1
    rc.add("L1d-sym the exact sum over a class of two-level orders is even and 2pi-periodic in the phase per link: "
           "|Z(phi)| = |Z(-phi)| = |Z(phi+2pi)| = |Z(2pi-phi)|, i.e. |Z(beta')| = |Z(pi-beta')| in the variable "
           "beta' = phi/2 of arXiv:1709.00064", sym_dev < 1e-12, True,
           "%d comparisons on the enumerated bilayer densities of states and on the exact density of states of all labelled "
           "two-level orders (N = 5, 8, 11); max deviation %.1e of the class size. beta' -> pi - beta' reverses the sign "
           "of tan(beta') and keeps |cos(beta')| (proof P2)." % (nsym, sym_dev),
           data={"max_dev": sym_dev}, claims=["C3-R1a"])
    d2_rows = []
    d2_ok = True
    for (n1, n2), dos0 in dos_by_shape.items():
        m = n1 * n2
        row = {"n1": n1, "n2": n2, "M": m}
        for name in ("BD2", "BD2n13"):
            _d, unit, k = ACTIONS[name]
            z = abs(sum(g * complex(math.cos(unit * k[1] * kk), math.sin(unit * k[1] * kk)) for kk, g in dos0.items()))
            row["|Z|_%s" % name] = z
            row["|2cos(phi/2)|^M_%s" % name] = abs(2 * math.cos(unit * abs(k[1]) / 2)) ** m
            d2_ok &= abs(z - row["|2cos(phi/2)|^M_%s" % name]) < 1e-9 * max(1.0, z)
        d2_ok &= row["|Z|_BD2"] < 1.0 and row["|Z|_BD2n13"] > 1.0
        d2_rows.append(row)
    c2, c1 = abs(2 * math.cos(2.0)), abs(2 * math.cos(1.0))
    out["d2"] = {"|2cos(2)| (Dowker-Glaser, mu*lambda0 = -4)": c2, "|2cos(1)| (Benincasa-Dowker eq 13)": c1,
                 "tan(2)": math.tan(2.0), "tan(pi-2)": math.tan(math.pi - 2.0), "LC_rigorous_tan_threshold": TAN_LC_RIGOROUS,
                 "mirror_point_inside_LC_window": math.tan(math.pi - 2.0) > TAN_LC_RIGOROUS,
                 "log10|Z|_at_n1=n2=100_DG": 10000 * math.log10(c2), "log10|Z|_at_n1=n2=100_BD13": 10000 * math.log10(c1),
                 "rows": d2_rows}
    rc.add("L1d the d = 2 fixed-partition bilayer sum from the enumeration: |Z| = |2cos 2|^M < 1 in the Dowker-Glaser "
           "normalisation (mu*lambda0 = -4) and |2cos 1|^M > 1 in the Benincasa-Dowker eq (13) normalisation",
           d2_ok and (math.tan(math.pi - 2.0) > TAN_LC_RIGOROUS), True,
           "every enumerated shape: |Z| equals the closed form to 1e-9 and is < 1 (DG, |2cos2| = %.4f) resp. > 1 "
           "(BD13, |2cos1| = %.4f). beta' = 2 has tan = %.3f < 0; its mirror pi - 2 has tan = %.3f > %.3f, i.e. it lies "
           "inside the sufficient window (4.15) of arXiv:1709.00064." % (c2, c1, math.tan(2.0), math.tan(math.pi - 2.0), TAN_LC_RIGOROUS),
           data=out["d2"], claims=["C3-R1b"])
    out["enumeration"] = enum_rows
    out["exact_large_N"] = rows
    out["windows"] = tab
    out["sym_max_dev"] = sym_dev
    return out


def integral_task(args) -> dict:
    """Continuum integral of arXiv:1709.00064 eq (4.7) (x = 2p, M = n^2/4, beta' = -mu lambda0/2):
        I(beta') = int_0^1 exp(M (h(x) - 2 i beta' x)) dx,   h(x) = -x ln x - (1-x) ln(1-x),
    against the exact discrete sum S = sum_k C(M,k) e^{-2 i beta' k} = (1 + e^{-2 i beta'})^M that it replaces
    (sum_k -> M int dx).  Two independent quadratures (tanh-sinh with error estimate, composite Gauss-Legendre).
    Ported from the verifier's _build/verify/C3/v_integral.py."""
    import mpmath as mp
    M = args["M"]
    beta = args["beta"]
    # digits: the largest term is 2^M and the exact sum is as small as |2 cos beta'|^M
    dps = int(M * (0.302 + max(0.0, -math.log10(abs(2 * math.cos(beta)))))) + 50
    with mp.workdps(dps):
        b = mp.mpf(beta)

        def h(x):
            return -x * mp.log(x) - (1 - x) * mp.log(1 - x)

        def f(x):
            return mp.exp(M * (h(x) - 2j * b * x))

        v1, e1 = mp.quad(f, mp.linspace(0, 1, 2 * M + 1), maxdegree=6, error=True)
        nodes = mp.calculus.quadrature.GaussLegendre(mp.mp).calc_nodes(4, mp.mp.prec)
        panels = 3 * M
        hh = mp.mpf(1) / panels
        v2 = mp.mpc(0)
        for p in range(panels):
            a = p * hh
            for x, w in nodes:
                v2 += w * hh / 2 * f(a + (x + 1) / 2 * hh)
        s_closed = (1 + mp.expj(-2 * b)) ** M
        s_direct = mp.fsum([mp.binomial(M, k) * mp.expj(-2 * b * k) for k in range(M + 1)])
        mi1, mi2 = abs(M * v1), abs(M * v2)
        res = {"kind": "integral", "M": M, "label": args["label"], "beta": beta, "tan_beta": math.tan(beta),
               "abs_cos_beta": abs(math.cos(beta)), "dps": dps,
               "M|I|_tanh_sinh": float(mi1), "tanh_sinh_error_estimate_rel_mpmath_heuristic": float(abs(M * e1) / mi1),
               "M|I|_gauss_legendre": float(mi2), "quadratures_rel_diff": float(abs(mi1 - mi2) / mi1),
               "log10_M|I|": float(mp.log10(mi1)),
               "log10|S_exact|": float(mp.log10(abs(s_closed))),
               "direct_sum_rel_dev": float(abs(s_direct - s_closed) / abs(s_closed)),
               "log10(M|I|/|S|)": float(mp.log10(mi1 / abs(s_closed))),
               "laplace_ratio_sqrt(2 pi M)/(2|cos|)": math.sqrt(2 * math.pi * M) / (2 * abs(math.cos(beta)))}
    return res


def l1_integral_analyse(ints, rc: Receipt) -> dict:
    """R1c: what the continuum integral does and does not reproduce."""
    print("\n[L1-int] exact sum versus the continuum integral")
    ints = sorted(ints, key=lambda r: (r["M"], r["label"]))
    quad_ok = all(r["quadratures_rel_diff"] < 1e-4 and r["direct_sum_rel_dev"] < 1e-20 for r in ints) and len(ints) > 0
    rc.add("L1-int-a continuum integral I(beta') of arXiv:1709.00064 (4.7): two independent quadratures agree, and the "
           "direct discrete sum equals (1+e^{-2 i beta'})^M", quad_ok, True,
           "%d integrals, M in %s; tanh-sinh versus composite Gauss-Legendre: max relative difference %.1e (gate 1e-4; "
           "the Gauss-Legendre rule is limited by the x ln x end-point singularity); direct sum versus closed form: max "
           "relative deviation %.1e (gate 1e-20). The heuristic error estimate of mpmath's tanh-sinh rule is recorded but "
           "not used as a gate (it misfires at M = 240 although the value is stable to 14 digits under changes of "
           "precision, panel number and degree; checked once during the repair)."
           % (len(ints), sorted({r["M"] for r in ints}), max([r["quadratures_rel_diff"] for r in ints] or [float("nan")]),
              max([r["direct_sum_rel_dev"] for r in ints] or [float("nan")])),
           data={"rows": ints}, kind="numerical", claims=["C3-R1c"])
    by = {(r["M"], r["label"]): r for r in ints}
    Ms = sorted({r["M"] for r in ints})
    # (i) tan > 0, |2cos| > 1: the integral reproduces the sum up to the Laplace prefactor
    r_ok = [by[(M, "0.6")] for M in Ms if (M, "0.6") in by]
    lap = [abs(10 ** r["log10(M|I|/|S|)"] / r["laplace_ratio_sqrt(2 pi M)/(2|cos|)"] - 1) for r in r_ok]
    rc.add("L1-int-b for beta' = 0.6 (tan > 0, |2cos| > 1) the integral reproduces the exact sum: M|I|/|S| equals the "
           "Laplace prefactor sqrt(2 pi M)/(2|cos beta'|)", (max(lap) < 0.05) if lap else None, False,
           "relative deviation from the Laplace prefactor: %s for M = %s (criterion < 5%%)"
           % ([fmt(v) for v in lap], [r["M"] for r in r_ok]), kind="numerical", claims=["C3-R1c"])
    # (ii) mirror point pi - 0.6: same exact sum, but the integral misses it by many orders of magnitude
    r_mir = [by[(M, "pi-0.6")] for M in Ms if (M, "pi-0.6") in by]
    rc.add("L1-int-c for beta' = pi - 0.6 (same exact sum, tan < 0) the integral is NOT an approximation of the sum: "
           "it is smaller by many orders of magnitude", all(r["log10(M|I|/|S|)"] < -5 for r in r_mir) if r_mir else None, False,
           "log10(M|I|/|S|) = %s for M = %s (criterion < -5), while log10|S| = %s"
           % ([fmt(r["log10(M|I|/|S|)"]) for r in r_mir], [r["M"] for r in r_mir], [fmt(r["log10|S_exact|"]) for r in r_mir]),
           kind="numerical", claims=["C3-R1c"])
    # (iii) inside the window, both signs of tan: the exact sum is exponentially small, the integral is not.
    #       I(beta') = e^{-i beta' M} * (real number) by the symmetry x -> 1-x, and that real number can change sign
    #       with M, so a single M|I| may be accidentally small: the criterion uses the largest value over M per coupling.
    inw = [r for r in ints if r["label"] in ("2", "pi-2", "1.2", "pi-1.2")]
    rng_mi = [min(r["M|I|_tanh_sinh"] for r in inw), max(r["M|I|_tanh_sinh"] for r in inw)] if inw else None
    rng_s = [min(r["log10|S_exact|"] for r in inw), max(r["log10|S_exact|"] for r in inw)] if inw else None
    per_beta = {}
    for r in inw:
        per_beta.setdefault(r["label"], []).append(r["M|I|_tanh_sinh"])
    crit = (all(r["M|I|_tanh_sinh"] < 1.0 and r["log10(M|I|/|S|)"] > 0.5 for r in inw)
            and all(max(v) > 1e-2 for v in per_beta.values())) if inw else None
    rc.add("L1-int-d inside the window |cos beta'| < 1/2 the continuum integral is not exponentially small for EITHER "
           "sign of tan beta', while the exact sum is",
           crit, False, "M|I| between %s and %s for beta' in {2, pi-2, 1.2, pi-1.2}, M = %s, while log10|S| ranges from %s "
           "to %s. Criterion (written in the repair, knowing the values at M = 40, 120): every M|I| < 1, every M|I| > 3|S|, "
           "and for each coupling the largest M|I| over M exceeds 1e-2. Values by coupling: %s"
           % (fmt(rng_mi[0]) if inw else "n/a", fmt(rng_mi[1]) if inw else "n/a", Ms,
              fmt(rng_s[0]) if inw else "n/a", fmt(rng_s[1]) if inw else "n/a",
              "; ".join("beta' = %s: %s" % (k, ", ".join(fmt(x) for x in v)) for k, v in per_beta.items())),
           kind="numerical", claims=["C3-R1c"])
    return {"rows": ints, "M_values": Ms, "in_window_M|I|_range": rng_mi, "in_window_log10|S|_range": rng_s,
            "laplace_rel_dev_beta0.6": lap,
            "mirror_log10(M|I|/|S|)": {r["M"]: r["log10(M|I|/|S|)"] for r in r_mir}}


def height2_formula_dos(n: int) -> dict:
    """Exact density of states in N0 of ALL labelled posets of height <= 2 on n points:
    sum_k C(n,k) [(1+x)^(n-k) - 1]^k  (k = number of non-minimal elements); proof P3."""
    dos: dict[int, int] = {}
    for k in range(n + 1):
        base = [math.comb(n - k, j) for j in range(n - k + 1)]
        base[0] -= 1
        poly = [1]
        for _ in range(k):
            new = [0] * (len(poly) + len(base) - 1)
            for i, a in enumerate(poly):
                if a:
                    for j, b in enumerate(base):
                        new[i + j] += a * b
            poly = new
        c = math.comb(n, k)
        for e, a in enumerate(poly):
            if a:
                dos[e] = dos.get(e, 0) + c * a
    return dos


ALL2_SIZES = {"quick": [10, 20, 40], "standard": [10, 20, 40, 80, 200], "full": [10, 20, 40, 80, 120, 200, 300]}
ALL2_PHIS = {"phi=0.9 (|1+z|>1)": 0.9,
             "phi=1.5 (|1+z|>1)": 1.5,
             "tan^2(phi/2)=3.05 (between sqrt3 and 1.759)": 2 * math.atan(math.sqrt(3.05)),
             "phi=BD4 beta=1.5": 1.5 * ZETA4,
             "phi=4 (BD2 Dowker-Glaser, no free scale)": 4.0,
             "phi=pi (z=-1)": math.pi}


def all2_cases(mode: str) -> list:
    sizes = ALL2_SIZES[mode]
    return [(label, phi, n) for label, phi in ALL2_PHIS.items() for n in sizes + [s + 1 for s in sizes[-2:]]]


def all2_task(args) -> dict:
    """Worker: exact sum over ALL labelled two-level orders on N points at one coupling (proof P3), with the
    theta-function limit check of P3(ii) when |1+z| > 1.  Multiprecision with adaptive digits."""
    import mpmath as mp
    label, phi, n = args["label"], args["phi"], args["N"]
    growth = max(abs(2.0 * math.cos(phi / 2.0)), 1.0)
    with mp.workdps(int(0.25 * n * n * math.log10(growth)) + n + 60):
        z = mp.expj(-mp.mpf(phi))
        tot = mp.mpc(0)
        for k in range(n + 1):
            tot += mp.binomial(n, k) * ((1 + z) ** (n - k) - 1) ** k
        w = 1 + z
        nh = n // 2
        if abs(w) > 1:
            q = 1 / w
            if n % 2 == 0:
                lim = mp.fsum([q ** (j * j) for j in range(-80, 81)])
                norm = mp.binomial(n, nh) * w ** (nh * nh)
            else:
                lim = mp.fsum([q ** (j * (j + 1)) for j in range(-80, 80)])
                norm = mp.binomial(n, nh) * w ** (nh * (nh + 1))
            ratio = tot / norm
            th = {"ratio_abs": float(abs(ratio)), "theta_abs": float(abs(lim)), "rel_dev": float(abs(ratio - lim) / abs(lim))}
        else:
            th = None
        la = float(mp.log(abs(tot))) if abs(tot) > 0 else float("-inf")
        mod1z = float(abs(w))
    return {"kind": "all2", "case": label, "phi": phi, "|1+z|": mod1z, "N": n, "ln|Z|": la,
            "ln|Z|/N^2": la / n ** 2, "ln|Z|/N": la / n,
            "(1/4)ln|1+z|": 0.25 * math.log(mod1z) if mod1z > 1e-9 else None,
            "N ln3": n * math.log(3), "theta_limit_check": th}


def l1_all_two_level(mode: str, rc: Receipt, task_rows: list) -> dict:
    """Sum over ALL labelled two-level orders (all bipartitions), exact, up to N = 300 (rows from worker tasks)."""
    print("\n[L1e] all labelled posets of height <= 2")
    sizes = ALL2_SIZES[mode]
    phis = ALL2_PHIS
    rows = [{k: v for k, v in r.items() if not k.startswith("_") and k != "kind"} for r in task_rows]
    require(sorted((r["case"], r["N"]) for r in rows) == sorted((c[0], c[2]) for c in all2_cases(mode)),
            "l1_all_two_level: task results do not cover the configured cases")
    bound_ok = True
    nb = 0
    for r in rows:
        if r["|1+z|"] <= 1.0:
            bound_ok &= r["ln|Z|"] <= r["N"] * math.log(3) + 1e-9
            nb += 1
    rows.sort(key=lambda r: (list(phis).index(r["case"]), r["N"]))
    rc.add("L1e exact sum over ALL labelled two-level orders, Z = e^{i a N} sum_k C(N,k)[(1+z)^(N-k)-1]^k: "
           "|Z| <= 3^N whenever |1+z| <= 1", bound_ok and nb > 0, True,
           "%d evaluations with |1+z| <= 1 (mpmath, adaptive precision), N up to %d; the bound is proof P3(i), the "
           "formula itself is checked against exhaustive enumeration in L3b" % (nb, max(r["N"] for r in rows)),
           data={"rows": rows}, claims=["C3-T2"])
    grow = [r for r in rows if r["theta_limit_check"] is not None]
    by_case: dict = {}
    for r in grow:
        by_case.setdefault(r["case"], []).append(r)
    th_ok = True
    th_rows = []
    for case, rr in by_case.items():
        rr = sorted(rr, key=lambda r: r["N"])
        last_even = [r for r in rr if r["N"] % 2 == 0][-1]
        last_odd = [r for r in rr if r["N"] % 2 == 1][-1]
        first = rr[0]
        for r in (last_even, last_odd):
            dev = r["theta_limit_check"]["rel_dev"]
            th_rows.append({"case": case, "N": r["N"], "|Z/(C(N,[N/2]) w^([N/2][(N+1)/2]))|": r["theta_limit_check"]["ratio_abs"],
                            "|theta limit|": r["theta_limit_check"]["theta_abs"], "rel_dev": dev, "N*rel_dev": r["N"] * dev})
            th_ok &= dev < 5.0 / r["N"] and r["theta_limit_check"]["theta_abs"] > 0.05
        th_ok &= last_even["theta_limit_check"]["rel_dev"] < first["theta_limit_check"]["rel_dev"]
    rc.add("L1e' for |1+z| > 1 the normalised sum Z/(C(N,[N/2]) w^([N/2][(N+1)/2])) approaches the non-zero theta "
           "constant of proof P3(ii) (theta_3(1/w) for even N, q^(-1/4) theta_2 for odd N), so ln|Z| = (N^2/4) ln|1+z| + O(N)",
           th_ok if th_rows else None, False,
           "largest even and odd N of each growing case: relative deviation from the limit %s (criterion < 5/N, "
           "decreasing in N, |limit| > 0.05)" % ", ".join("%s@N=%d" % (fmt(t["rel_dev"]), t["N"]) for t in th_rows),
           data={"rows": th_rows}, kind="numerical", claims=["C3-T2"])
    nmax = max(r["N"] for r in rows if r["N"] in sizes)
    inside = [r for r in rows if r["|1+z|"] < 1.0 and r["N"] == nmax and r["phi"] != math.pi]
    rc.add("L1e'' inside the window the labelled two-level sum still grows exponentially in N at the sizes computed "
           "(ln|Z|/N > 0): it is bounded by 3^N but it is not exp(-b N^2)",
           all(r["ln|Z|/N"] > 0 for r in inside) if inside else None, False,
           "N = %d: ln|Z|/N = %s" % (nmax, ", ".join("%s (%s)" % (fmt(r["ln|Z|/N"]), r["case"]) for r in inside)),
           data={"rows": [{"case": r["case"], "N": r["N"], "ln|Z|/N": r["ln|Z|/N"]} for r in inside]},
           kind="numerical", claims=["C3-N0"])
    return {"rows": rows, "theta_rows": th_rows, "inside_rows": inside, "N_max": nmax}


# ----------------------------------------------------------------------------------------------
# L3  exhaustive small-N path sum (all naturally labelled posets, exact labelled weights N!/e(P))
# ----------------------------------------------------------------------------------------------
POPC = np.array([bin(i).count("1") for i in range(1 << 10)], dtype=np.uint8)


def children_of(parents: np.ndarray) -> np.ndarray:
    """All one-point extensions (new element is maximal and gets the last label) of naturally
    labelled posets given as rows of transitively closed down-set bit masks."""
    n, k = parents.shape
    full = (1 << k) - 1
    outs = []
    for m in range(1 << k):
        ok = np.ones(n, dtype=bool)
        notm = np.uint16(full & ~m)
        for i in range(k):
            if (m >> i) & 1:
                ok &= (parents[:, i] & notm) == 0
        idx = np.nonzero(ok)[0]
        if idx.size:
            ch = np.empty((idx.size, k + 1), dtype=np.uint16)
            ch[:, :k] = parents[idx]
            ch[:, k] = m
            outs.append(ch)
    return np.concatenate(outs)


def two_dim_flags(comp: np.ndarray) -> np.ndarray:
    """Vectorised Golumbic test: order dimension <= 2  <=>  the incomparability graph is a
    comparability graph  <=>  no implication class of the Gamma relation contains an edge
    together with its reverse.  comp[a, b] is the (symmetric) comparability indicator."""
    N, _, n = comp.shape
    eye = np.eye(N, dtype=bool)[:, :, None]
    inc = ~comp & ~eye
    lab = np.empty((N, N, n), dtype=np.uint8)
    for a in range(N):
        for b in range(N):
            lab[a, b] = a * N + b
    triples = [(a, b, c) for a in range(N) for b in range(N) for c in range(b + 1, N) if a != b and a != c]
    masks = {}
    for (a, b, c) in triples:
        mk = inc[a, b] & inc[a, c] & comp[b, c]
        if mk.any():
            masks[(a, b, c)] = mk
    changed = True
    sweeps = 0
    while changed:
        changed = False
        sweeps += 1
        require(sweeps <= 4 * N * N, "two_dim_flags: label propagation failed to converge")
        for (a, b, c), mk in masks.items():
            for p, q in (((a, b), (a, c)), ((b, a), (c, a))):
                x = lab[p]
                y = lab[q]
                upd = mk & (x != y)
                if upd.any():
                    changed = True
                    mn = np.minimum(x, y)
                    lab[p] = np.where(upd, mn, x)
                    lab[q] = np.where(upd, mn, y)
    bad = np.zeros(n, dtype=bool)
    for a in range(N):
        for b in range(a + 1, N):
            bad |= inc[a, b] & (lab[a, b] == lab[b, a])
    return ~bad


def two_dim_reference(dmask: list) -> bool:
    """Slow independent test: P is 2-dimensional iff for some linear extension L1 the relation
    P + (reverse of L1 on incomparable pairs) is again a linear order."""
    N = len(dmask)
    lt = [[bool((dmask[j] >> i) & 1) for j in range(N)] for i in range(N)]
    for perm in itertools.permutations(range(N)):
        pos = [0] * N
        for r, v in enumerate(perm):
            pos[v] = r
        if any(lt[i][j] and pos[i] > pos[j] for i in range(N) for j in range(N)):
            continue
        score = [0] * N
        for i in range(N):
            for j in range(N):
                if i != j and (lt[i][j] or (not lt[j][i] and pos[i] > pos[j])):
                    score[i] += 1
        if sorted(score) == list(range(N)):
            return True
    return False


def poset_keys(D: np.ndarray, with_covers: bool = False):
    """Pack (height, is2D, N0, N1, N2, N3, R, e(P)) of each poset into one int64.
    Bit budget (N <= 9): h 4, is2D 1, N0 5 (<= 20), N1/N2/N3 6 each (<= 36), R 6 (<= 36), e(P) from bit 34.
    with_covers: also return the maximal number of upper covers of an element."""
    n, N = D.shape
    require(N <= 9, "poset_keys: bit packing is sized for N <= 9")
    full = (1 << N) - 1
    U = np.zeros((n, N), dtype=np.uint16)
    comp = np.zeros((N, N, n), dtype=bool)
    nj = np.zeros((4, n), dtype=np.int64)
    R = np.zeros(n, dtype=np.int64)
    H = np.ones((n, N), dtype=np.int64)
    upc = np.zeros((n, N), dtype=np.int64)
    for j in range(N):
        for i in range(j):
            rel = ((D[:, j] >> i) & 1).astype(bool)
            comp[i, j] = rel
            comp[j, i] = rel
            U[:, i] |= (rel.astype(np.uint16) << j).astype(np.uint16)
    for j in range(N):
        for i in range(j):
            rel = comp[i, j]
            btw = POPC[U[:, i] & D[:, j]]
            R += rel
            for J in range(4):
                nj[J] += rel & (btw == J)
            upc[:, i] += rel & (btw == 0)
            H[:, j] = np.maximum(H[:, j], np.where(rel, H[:, i] + 1, 0))
    height = H.max(axis=1)
    f = np.zeros((1 << N, n), dtype=np.uint32)
    f[0] = 1
    for S in range(1, 1 << N):
        valid = np.ones(n, dtype=bool)
        acc = np.zeros(n, dtype=np.uint32)
        notS = np.uint16(full & ~S)
        for i in range(N):
            if (S >> i) & 1:
                valid &= (D[:, i] & notS) == 0
                acc += f[S ^ (1 << i)]
        f[S] = np.where(valid, acc, 0)
    e = f[full].astype(np.int64)
    require(bool((e >= 1).all()), "poset_keys: a poset without linear extension")
    require(int(nj[0].max(initial=0)) < 32 and int(max(nj[1].max(initial=0), nj[2].max(initial=0), nj[3].max(initial=0))) < 64
            and int(R.max(initial=0)) < 64, "poset_keys: bit field overflow")
    is2d = two_dim_flags(comp).astype(np.int64)
    keys = (height | (is2d << 4) | (nj[0] << 5) | (nj[1] << 10) | (nj[2] << 16) | (nj[3] << 22)
            | (R << 28) | (e << 34))
    if with_covers:
        return keys, upc.max(axis=1)
    return keys


def unpack_key(key: int) -> dict:
    return {"h": key & 15, "two_d": (key >> 4) & 1, "N0": (key >> 5) & 31, "N1": (key >> 10) & 63,
            "N2": (key >> 16) & 63, "N3": (key >> 22) & 63, "R": (key >> 28) & 63, "e": key >> 34}


def hist_of(D: np.ndarray) -> dict:
    hist: dict = {}
    step = 60000
    for s in range(0, D.shape[0], step):
        keys, cnt = np.unique(poset_keys(D[s:s + step]), return_counts=True)
        for k, c in zip(keys.tolist(), cnt.tolist()):
            hist[k] = hist.get(k, 0) + c
    return hist


def l3_chunk_task(args) -> dict:
    """Worker: histogram of packed keys for all children of a chunk of parents."""
    parents = args["parents"]
    ch = children_of(parents)
    return {"kind": "l3", "N": parents.shape[1] + 1, "hist": hist_of(ch), "children": int(ch.shape[0])}


def l3_build_levels(n_store: int, n_levels: int):
    """Arrays of all naturally labelled posets for N <= n_levels (main process); histograms for N <= n_store."""
    levels = {1: np.zeros((1, 1), dtype=np.uint16)}
    hists = {}
    for n in range(1, n_levels + 1):
        if n > 1:
            levels[n] = children_of(levels[n - 1])
        if n <= n_store:
            hists[n] = hist_of(levels[n])
    return levels, hists


def l3_class_dos(hist: dict, n: int) -> dict:
    """class (h, two_d) -> {(N0,N1,N2,N3): [natural_count, labelled_count]} with exact integers."""
    fact = math.factorial(n)
    acc: dict = {}
    for key, c in hist.items():
        u = unpack_key(key)
        cls = (min(u["h"], 4), u["two_d"])
        ab = (u["N0"], u["N1"], u["N2"], u["N3"])
        slot = acc.setdefault(cls, {}).setdefault(ab, [0, Fraction(0)])
        slot[0] += c
        slot[1] += Fraction(c * fact, u["e"])
    for cls in acc:
        for ab, slot in acc[cls].items():
            require(slot[1].denominator == 1, "labelled multiplicity sum_P N!/e(P) is not an integer")
            slot[1] = int(slot[1])
    return acc


def hourglass_check(rc: Receipt) -> dict:
    """K_{a,2,c}: a bottom elements below 2 middle elements below c top elements (complete); proof P8."""
    ok = True
    rows = []
    for a, c in ((1, 1), (2, 3), (3, 3), (5, 4), (20, 20), (99, 99)):
        tc = closure_layers([np.ones((a, 2), dtype=bool), np.ones((2, c), dtype=bool)], [a, 2, c])
        ab = abundances(tc)
        n = a + c + 2
        s4, s2 = s_int("BD4", n, ab), s_int("BD2", n, ab)
        ok &= ab[:4] == (2 * a + 2 * c, 0, a * c, 0) and s4 == n - 2 * (a + c) - 16 * a * c and s2 == n - 4 * (a + c) - 2 * a * c
        rows.append({"a": a, "c": c, "N": n, "s_int_BD4": s4, "s_int_BD4/N^2": s4 / n ** 2,
                     "S_BD2/N^2": 2 * s2 / n ** 2})
    rc.add("L3f hourglass orders K_{a,2,c}: (N0,N1,N2,N3) = (2(a+c), 0, ac, 0), s_BD4 = N - 2(a+c) - 16ac, "
           "s_BD2 = N - 4(a+c) - 2ac", ok, True,
           "6 sizes up to N = %d through the generic kernel, exact integers; s_BD4/N^2 = %.3f at N = %d (limit -4), "
           "S_BD2/N^2 = %.3f (limit -1): the Euclidean weight exp(-beta S), beta > 0, is exp(+c N^2) on a SINGLE order"
           % (rows[-1]["N"], rows[-1]["s_int_BD4/N^2"], rows[-1]["N"], rows[-1]["S_BD2/N^2"]),
           data={"rows": rows}, claims=["C3-T4a"])
    lo, hi = 1e-6, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if 16 * mid > math.log(1 + math.exp(mid)):
            hi = mid
        else:
            lo = mid
    xstar = hi
    rc.add("L3f' leading-order comparison: single hourglass weight exp(4 x N^2) versus the LINK-ACTION value "
           "(1+e^x)^(N^2/4) of the KR class weight, x = beta*zeta4 (root of 16x = ln(1+e^x))", None, False,
           "x* = %.5f, beta* = %.5f. This compares with the link-action value of the Euclidean KR class sum, which is "
           "NOT a bound on the true class sum with the full action (the class contains members with N_2 of order "
           "N^2/16); it is a leading-order comparison, not a theorem." % (xstar, xstar / ZETA4),
           data={"x_star": xstar, "beta_star": xstar / ZETA4}, kind="table", claims=["C3-T4b"])
    return {"rows": rows, "x_star": xstar, "beta_star": xstar / ZETA4}


def l3_analyse(hists: dict, rc: Receipt, direct: dict, cap_rows=None) -> dict:
    print("\n[L3] exhaustive small-N path sum")
    out: dict = {"per_N": {}}
    out["hourglass"] = hourglass_check(rc)
    nmax = max(hists)
    counts_ok = True
    count_rows = []
    cls_dos = {}
    for n in sorted(hists):
        nat = sum(hists[n].values())
        cls_dos[n] = l3_class_dos(hists[n], n)
        lab = sum(v[1] for d in cls_dos[n].values() for v in d.values())
        ok = (nat == OEIS_A006455_NATURAL[n]) and (lab == OEIS_A001035_LABELED[n])
        counts_ok &= ok
        count_rows.append({"N": n, "naturally_labelled": nat, "labelled": lab, "matches_recalled_OEIS": ok})
    out["counts"] = count_rows
    rc.add("L3a enumeration: number of naturally labelled posets and sum_P N!/e(P) (labelled posets) for N <= %d "
           "equal the OEIS A006455 / A001035 values" % nmax, counts_ok, True,
           "computed counts: %s labelled posets at N = %d. The OEIS values are RECALLED from memory (benchmark typed "
           "into the script, not fetched); internal exactness: every class sum of N!/e(P) is an integer (enforced)."
           % (count_rows[-1]["labelled"], nmax), data={"rows": count_rows}, claims=["C3-N4"])
    bench = []
    if 7 in cls_dos:
        got = [sum(v[1] for (h, _t), d in cls_dos[7].items() if h == hh for v in d.values()) for hh in (1, 2, 3, 4)]
        bench.append(("height classes N=7", got == list(VERIFIER_HEIGHT_COUNTS_N7)))
    for n, ref in VERIFIER_2D_COUNTS.items():
        if n in cls_dos:
            got2 = sum(v[1] for (_h, t), d in cls_dos[n].items() if t == 1 for v in d.values())
            bench.append(("2D orders N=%d" % n, got2 == ref))
    rc.add("L3a' labelled posets by height class at N = 7 and labelled 2D orders at N = 4, 5, 6 equal the counts of "
           "the verifier's independent direct enumeration", all(b for _n, b in bench) and len(bench) > 0, True,
           "%d comparisons (%s); benchmark values typed in from the verifier's report (own code, no N!/e(P) weights); "
           "they are a benchmark, not an input" % (len(bench), ", ".join(n for n, _b in bench)), claims=["C3-N4"])
    # independent route: direct enumeration of all labelled posets (no natural labelling, no N!/e(P) weights)
    direct = {n: h for n, h in direct.items() if n in cls_dos}
    dir_ok = True
    ndir = 0
    cap_ok = True
    ncap = 0
    for n, hd in direct.items():
        a: dict = {}
        for (h, c0, c1, c2, c3, _mu), c in hd.items():
            a[(h, c0, c1, c2, c3)] = a.get((h, c0, c1, c2, c3), 0) + c
        b: dict = {}
        for (h, _t), d in cls_dos[n].items():
            for ab, v in d.items():
                b[(h,) + tuple(ab)] = b.get((h,) + tuple(ab), 0) + v[1]
        dir_ok &= (a == b) and (sum(a.values()) == OEIS_A001035_LABELED[n])
        ndir += len(a)
        for r in (cap_rows or []):
            if r["N"] == n:
                got = sum(c for (h, c0, c1, c2, c3, mu), c in hd.items() if mu <= r["kappa"])
                cap_ok &= got == r["labelled_posets_with_max_upper_covers<=kappa"]
                ncap += 1
    rc.add("L3a'' independent route: direct enumeration of ALL labelled posets (one-point insertion with a down-set and "
           "an up-set, no natural labelling, no N!/e(P) weights) gives the same labelled histogram over (height class, "
           "N0, N1, N2, N3) for N = 1..%d, and the same capacity counts" % max(direct),
           dir_ok and ndir > 0 and len(direct) > 0 and cap_ok and (ncap > 0 or not cap_rows), True,
           "%d histogram bins compared (%s labelled posets at N = %d), %d capacity counts compared; exact integers. The "
           "enumerator is ported from the verifier's v_posets_lib.py and shares no code with the weighted enumeration."
           % (ndir, sum(direct[max(direct)].values()), max(direct), ncap), claims=["C3-N4", "C3-T6", "C3-T2"])
    out["direct_enumeration_N_max"] = max(direct)
    f_ok = True
    for n in sorted(hists):
        dos = {}
        for (h, _t), d in cls_dos[n].items():
            if h <= 2:
                for ab, v in d.items():
                    f_ok &= (ab[1] == ab[2] == ab[3] == 0)
                    dos[ab[0]] = dos.get(ab[0], 0) + v[1]
        f_ok &= dos == height2_formula_dos(n)
    rc.add("L3b enumerated density of states of ALL labelled height<=2 posets equals sum_k C(N,k)[(1+x)^(N-k)-1]^k "
           "(and N1 = N2 = N3 = 0 on every one)", f_ok, True, "exact integers, N = 1..%d (two independent code paths)" % nmax,
           claims=["C3-T2", "C3-T1"])
    hira = all(t == 1 for n in hists if n <= 5 for (h, t) in cls_dos[n])
    rc.add("L3c every poset with N <= 5 is flagged 2-dimensional (Hiraguchi: dim <= N/2)", hira, True,
           "exact; gate on the 2D-order test (the inequality is recalled, not sourced)", claims=["C3-N4"])
    classes = [("h=1", lambda h, t: h == 1), ("h=2", lambda h, t: h == 2), ("h=3", lambda h, t: h == 3),
               ("h>=4", lambda h, t: h >= 4), ("2D-order", lambda h, t: t == 1), ("not-2D", lambda h, t: t == 0)]
    height_names = ["h=1", "h=2", "h=3", "h>=4"]
    phis = [math.pi / 6, math.pi / 3, math.pi / 2, 2 * math.pi / 3, 5 * math.pi / 6, math.pi]
    betas_e = [-1.0, 0.25, 1.0]
    part_dev = 0.0
    part_cnt_ok = True
    npart = 0
    for n in sorted(hists):
        if n < 4:
            continue
        tot_lab = sum(v[1] for d in cls_dos[n].values() for v in d.values())
        tot_nat = sum(hists[n].values())
        rec: dict = {"labelled_total": tot_lab, "fraction_by_class": {}}
        for name, sel in classes:
            lab = sum(v[1] for (h, t), d in cls_dos[n].items() if sel(h, t) for v in d.values())
            nat = sum(v[0] for (h, t), d in cls_dos[n].items() if sel(h, t) for v in d.values())
            rec["fraction_by_class"][name] = {"labelled": lab / tot_lab, "natural": nat / tot_nat, "labelled_count": lab}
        part_cnt_ok &= sum(rec["fraction_by_class"][x]["labelled_count"] for x in height_names) == tot_lab
        part_cnt_ok &= rec["fraction_by_class"]["2D-order"]["labelled_count"] + rec["fraction_by_class"]["not-2D"]["labelled_count"] == tot_lab
        hg_sig = {(2 * (a + (n - 2 - a)), 0, a * (n - 2 - a), 0) for a in range(1, n - 2)}
        k1_sig = {(n - 1, a * (n - 1 - a), 0, 0) for a in range(1, n - 1)}
        for act in ("BD2", "BD4"):
            _d, unit, kk = ACTIONS[act]
            arec: dict = {"euclid": {}, "lorentz": {}}
            cdos: dict = {}
            for name, sel in classes:
                dd: dict = {}
                for (h, t), d in cls_dos[n].items():
                    if sel(h, t):
                        for ab, v in d.items():
                            s = s_int(act, n, ab)
                            dd[s] = dd.get(s, 0) + v[1]
                cdos[name] = dd
            for be in betas_e:
                ze = {name: sum(g * math.exp(-be * unit * s) for s, g in cdos[name].items()) for name, _ in classes}
                tot = sum(ze[x] for x in height_names)
                part_dev = max(part_dev, abs(ze["2D-order"] + ze["not-2D"] - tot) / tot)
                npart += 1
                er = {name: ze[name] / tot for name, _ in classes}
                er["dominant_height_class"] = max(height_names, key=lambda x: ze[x])
                sref = min(be * unit * s_int(act, n, ab) for d in cls_dos[n].values() for ab in d)
                bins = [((h, t, ab), v[1] * math.exp(-(be * unit * s_int(act, n, ab) - sref)))
                        for (h, t), d in cls_dos[n].items() for ab, v in d.items()]
                btot = sum(w for _, w in bins)
                (bh, bt, bab), bw = max(bins, key=lambda x: x[1])
                sig = hg_sig if be > 0 else k1_sig
                er["dominant_bin"] = {"height(4 means >=4)": bh, "two_d": bt, "N0,N1,N2,N3": list(bab), "weight_fraction": bw / btot,
                                      "is_height3_K_{a,%d,c}_signature" % (2 if be > 0 else 1): bool(bh == 3 and tuple(bab) in sig)}
                er["weight_fraction_of_height3_bins_with_K_{a,%d,c}_signature" % (2 if be > 0 else 1)] = \
                    sum(w for (h, t, ab), w in bins if h == 3 and tuple(ab) in sig) / btot
                arec["euclid"]["beta=%g" % be] = er
            for phi in phis:
                th = phi / abs(kk[1])
                zl = {name: eval_dos(cdos[name], th) for name, _ in classes}
                ztot = sum(zl[x] for x in height_names)
                part_dev = max(part_dev, abs(zl["2D-order"] + zl["not-2D"] - ztot) / tot_lab)
                npart += 1
                sabs = sum(abs(zl[x]) for x in height_names)
                row = {"theta": th, "beta": th / unit, "|Z|/count": abs(ztot) / tot_lab}
                for name, _ in classes:
                    cnt = sum(cdos[name].values())
                    row[name] = {"|Z_c|/count_c": (abs(zl[name]) / cnt) if cnt else None,
                                 "|Z_c|/sum_heights|Z_c|": abs(zl[name]) / sabs}
                row["dominant_height_class_by_|Z_c|"] = max(height_names, key=lambda x: abs(zl[x]))
                arec["lorentz"]["phase_per_link=%.4f" % phi] = row
            rec[act] = arec
        out["per_N"][n] = rec
    ns = sorted(out["per_N"])
    fr3 = {n: out["per_N"][n]["fraction_by_class"]["h=3"]["natural"] for n in ns}
    out["fraction_height3_natural"] = fr3
    trend = {}
    for act in ("BD2", "BD4"):
        lk = list(out["per_N"][nmax][act]["lorentz"])
        trend[act] = {
            "euclid_beta=1_fraction_h<=3": {n: sum(out["per_N"][n][act]["euclid"]["beta=1"][x] for x in ("h=1", "h=2", "h=3")) for n in ns},
            "euclid_beta=1_dominant": {n: out["per_N"][n][act]["euclid"]["beta=1"]["dominant_height_class"] for n in ns},
            "euclid_beta=-1_dominant": {n: out["per_N"][n][act]["euclid"]["beta=-1"]["dominant_height_class"] for n in ns},
            "euclid_dominant_bin": {"beta=%g" % be: {n: out["per_N"][n][act]["euclid"]["beta=%g" % be]["dominant_bin"] for n in ns} for be in betas_e},
            "euclid_beta=1_fraction_2D": {n: out["per_N"][n][act]["euclid"]["beta=1"]["2D-order"] for n in ns},
            "lorentz_dominant_by_phase": {k: {n: out["per_N"][n][act]["lorentz"][k]["dominant_height_class_by_|Z_c|"] for n in ns} for k in lk},
            "lorentz_|Z|/count": {k: {n: out["per_N"][n][act]["lorentz"][k]["|Z|/count"] for n in ns} for k in lk},
            "lorentz_h=2_coherence": {k: {n: out["per_N"][n][act]["lorentz"][k]["h=2"]["|Z_c|/count_c"] for n in ns} for k in lk},
            "lorentz_h=3_coherence": {k: {n: out["per_N"][n][act]["lorentz"][k]["h=3"]["|Z_c|/count_c"] for n in ns} for k in lk},
            "lorentz_h>=4_coherence": {k: {n: out["per_N"][n][act]["lorentz"][k]["h>=4"]["|Z_c|/count_c"] for n in ns} for k in lk},
        }
    out["trend"] = trend
    out["labelled_2D_fraction"] = {n: out["per_N"][n]["fraction_by_class"]["2D-order"]["labelled"] for n in ns}
    out["labelled_height_fractions"] = {n: {x: out["per_N"][n]["fraction_by_class"][x]["labelled"] for x in height_names} for n in ns}
    out["N_max"] = nmax
    rc.add("L3e class-resolved sums over ALL labelled posets, N = 4..%d: the partition by height and the partition "
           "by (2D order / not 2D) give the same total counts and the same Euclidean and Lorentzian sums" % nmax,
           part_cnt_ok and part_dev < 1e-9 and npart > 0, True,
           "exact integer counts; %d float sums (2 actions, 3 Euclidean couplings, 6 phases per N), max relative "
           "deviation between the two partitions %.1e" % (npart, part_dev),
           data={"labelled_fraction_that_are_2D_orders": out["labelled_2D_fraction"],
                 "labelled_height_fractions": out["labelled_height_fractions"],
                 "BD4_lorentz_|Z|/count": trend["BD4"]["lorentz_|Z|/count"],
                 "BD4_euclid_dominant_bin": trend["BD4"]["euclid_dominant_bin"],
                 "BD2_euclid_dominant_bin": trend["BD2"]["euclid_dominant_bin"]}, claims=["C3-N4"])
    rc.add("L3d fraction of height-3 posets among naturally labelled posets (computed table)", None, False,
           "fractions %s. The builder used a sentence attributed to arXiv:1504.05902 as a benchmark; the verifier did "
           "not locate that sentence in the paper, so no pass criterion is attached."
           % ", ".join("%.3f (N=%d)" % (fr3[n], n) for n in ns), data={"fraction_height3_natural": fr3},
           kind="table", claims=["C3-N4"])
    return out


def capacity_bound_check(levels: dict, rc: Receipt) -> dict:
    """Exact check of the capacity counting bound (P9) on all labelled posets of the stored levels."""
    rows = []
    ok = True
    for n in sorted(levels):
        if n < 3:
            continue
        D = levels[n]
        fact = math.factorial(n)
        tots = {1: Fraction(0), 2: Fraction(0)}
        step = 60000
        for s in range(0, D.shape[0], step):
            keys, mx = poset_keys(D[s:s + step], with_covers=True)
            es = keys >> 34
            for kappa in (1, 2):
                ev, ec = np.unique(es[mx <= kappa], return_counts=True)
                for e, c in zip(ev.tolist(), ec.tolist()):
                    tots[kappa] += Fraction(c * fact, e)
        for kappa in (1, 2):
            require(tots[kappa].denominator == 1, "capacity count is not an integer")
            bound = sum(math.comb(n - 1, j) for j in range(kappa + 1)) ** n
            ok &= int(tots[kappa]) <= bound
            rows.append({"N": n, "kappa": kappa, "labelled_posets_with_max_upper_covers<=kappa": int(tots[kappa]), "bound": bound})
    cap = []
    for n in (64, 256, 1024, 4096):
        for kappa in (4, 8):
            bound = n * math.log(sum(math.comb(n - 1, j) for j in range(kappa + 1)))
            cap.append({"N": n, "kappa": kappa, "ln(count) <=": bound, "(ln2/4) N^2": math.log(2) / 4 * n * n,
                        "ratio": bound / (math.log(2) / 4 * n * n)})
    nmax = max(r["N"] for r in rows)
    rc.add("L4-iii(d) capacity bound (P9): labelled posets in which every element has at most kappa upper covers "
           "number at most (sum_{j<=kappa} C(N-1,j))^N; verified on ALL labelled posets with N <= %d, kappa = 1, 2" % nmax,
           ok and len(rows) > 0, True,
           "exact counts, e.g. N = %d: %s. The verifier reproduced the counts for N <= 6 with independent code. Evaluated "
           "bound: ln(count) <= %.3g at N = 1024, kappa = 8, against (ln2/4) N^2 = %.3g."
           % (nmax, ", ".join("kappa=%d: %d <= %d" % (r["kappa"], r["labelled_posets_with_max_upper_covers<=kappa"], r["bound"])
                              for r in rows if r["N"] == nmax),
              next(c["ln(count) <="] for c in cap if c["N"] == 1024 and c["kappa"] == 8), math.log(2) / 4 * 1024 ** 2),
           data={"rows": rows, "bound_table": cap}, claims=["C3-T6", "C3-V4"])
    return {"rows": rows, "bound_table": cap}


# ----------------------------------------------------------------------------------------------
# L2  three-layer orders: exact density of states, sampling with an honest noise floor,
#     conditional (semi-analytic) evaluation
# ----------------------------------------------------------------------------------------------
# Ensemble ("3-layer transitive-closure ensemble" = naturally labelled 3-PQL orders with fixed
# filling of arXiv:2009.07623): layers L1, L2, L3 of sizes (n1, n2, n3); E12 subset of L1 x L2 and
# E23 subset of L2 x L3 are arbitrary (2^(n1 n2 + n2 n3) labelled orders, all distinct); a < c for
# a in L1, c in L3 iff they have a common middle neighbour; m(a,c) = number of such neighbours.
# N0 = |E12| + |E23| and N_J = #{(a,c): m(a,c) = J} for J >= 1.
# variant 'dhar': every pair (a,c) is related (k-layer orders of Dhar / Proemel-Steger-Taraz); pairs
# with m = 0 are then additional links.
def composition_blocks(total: int, parts: int, block: int):
    """All compositions of `total` into `parts` non-negative parts, in blocks of at most `block` rows."""
    it = itertools.combinations(range(total + parts - 1), parts - 1)
    while True:
        chunk = list(itertools.islice(it, block))
        if not chunk:
            return
        bars = np.array(chunk, dtype=np.int64).reshape(len(chunk), parts - 1)
        prev = np.concatenate([np.full((bars.shape[0], 1), -1, dtype=np.int64), bars], axis=1)
        nxt = np.concatenate([bars, np.full((bars.shape[0], 1), total + parts - 1, dtype=np.int64)], axis=1)
        yield nxt - prev - 1


def compositions(total: int, parts: int) -> np.ndarray:
    return np.concatenate(list(composition_blocks(total, parts, 200000)))


def type_permutations(n3: int) -> list:
    """Action of the permutations of the top layer on the 2^n3 middle-element types (subsets of L3)."""
    T = 1 << n3
    out = []
    for perm in itertools.permutations(range(n3)):
        idx = np.zeros(T, dtype=np.int64)
        for t in range(T):
            s = 0
            for b in range(n3):
                if (t >> b) & 1:
                    s |= 1 << perm[b]
            idx[t] = s
        out.append(idx)
    return out


def canonical_filter(comps: np.ndarray, perms: list):
    """Keep one representative (the lexicographically smallest image) of every orbit of type-multiplicity
    vectors under relabelling of the top layer; returns (keep mask, orbit size)."""
    n = comps.shape[0]
    keep = np.ones(n, dtype=bool)
    stab = np.zeros(n, dtype=np.int64)
    rows = np.arange(n)
    for idx in perms:
        img = comps[:, idx]
        diff = img != comps
        anyd = diff.any(axis=1)
        first = diff.argmax(axis=1)
        keep &= ~(anyd & (img[rows, first] < comps[rows, first]))
        stab += ~anyd
    require(bool((stab >= 1).all()) and bool((len(perms) % stab == 0).all()), "canonical_filter: bad stabiliser")
    return keep, len(perms) // stab


def phi_block(comps: np.ndarray, n2: int, n3: int, kk, dhar: bool = False, want_good: bool = False):
    """For every multiset of middle-element types (subset of L3 above each middle element) in `comps`:
    H[row, e - emin] = #{U subset of L2 : k0 |U| + sum_c kappa(|U cap D_c|) = e}, so that the sum over
    the up-set U(a) of ONE bottom element a is Phi(x) = sum_e H x^e; all bottom elements are independent.
    good[row] = #{U : |U cap D_c| is 0 or >= 4 for every c} (no interval of size 1, 2, 3 created)."""
    T = 1 << n3
    ncomp = comps.shape[0]
    seq = np.repeat(np.tile(np.arange(T), ncomp), comps.reshape(-1)).reshape(ncomp, n2)
    tb = ((seq[:, :, None] >> np.arange(n3)[None, None, :]) & 1).astype(np.int16)
    kap = np.array([kk[1] if dhar else 0, kk[2], kk[3], kk[4], 0], dtype=np.int64)
    k0 = kk[1]
    emin = min(0, k0 * n2) + n3 * int(kap.min())
    emax = max(0, k0 * n2) + n3 * int(kap.max())
    H = np.zeros((ncomp, emax - emin + 1), dtype=np.uint32)
    ar = np.arange(ncomp)
    m = np.zeros((ncomp, n3), dtype=np.int16)
    size = 0
    H[ar, kap[np.minimum(m, 4)].sum(axis=1) - emin] += 1
    good = np.ones(ncomp, dtype=np.int64) if want_good else None
    gray_prev = 0
    for g in range(1, 1 << n2):
        gray = g ^ (g >> 1)
        diff = gray ^ gray_prev
        b = diff.bit_length() - 1
        sign = 1 if (gray >> b) & 1 else -1
        m += sign * tb[:, b, :]
        size += sign
        H[ar, k0 * size + kap[np.minimum(m, 4)].sum(axis=1) - emin] += 1
        if want_good:
            good += ((m == 0) | (m >= 4)).all(axis=1)
        gray_prev = gray
    fact = np.array([math.factorial(i) for i in range(n2 + 1)], dtype=np.int64)
    mult = fact[n2] // np.prod(fact[comps], axis=1)
    e23 = (comps * np.array([bin(t).count("1") for t in range(T)])[None, :]).sum(axis=1)
    return H, emin, e23, mult, good


def phi_histograms(n2: int, n3: int, kk, dhar: bool = False):
    """All structures at once (used by the thin-limit evaluation)."""
    comps = compositions(n2, 1 << n3)
    H, emin, e23, mult, _good = phi_block(comps, n2, n3, kk, dhar)
    return comps, mult, e23, H, emin


def three_layer_dos(n1: int, n2: int, n3: int, action: str, dhar: bool = False, sym: bool = True,
                    want_p0: bool = False):
    """Exact integer density of states {s_int: count} of the complete 3-layer ensemble (Kronecker
    substitution: each Laurent polynomial is one big integer, Phi^n1 is one integer power).
    sym: use one representative per orbit of E23-structures under relabelling of the top layer.
    Returns (dos, info); info['p0'] = exact P(N1 = N2 = N3 = 0) as a Fraction if want_p0."""
    require(n2 <= 20, "three_layer_dos: n2 too large for the int64 multinomials")
    kk = ACTIONS[action][2]
    T = 1 << n3
    perms = type_permutations(n3)
    k0 = kk[1]
    M = n1 * n2 + n2 * n3
    LB = max(4, M // 8 + 2)
    shift_min = min(0, k0 * n2 * n3)
    total = 0
    p0_num = 0
    n_struct = 0
    emin = None
    for raw in composition_blocks(n2, T, 200000):
        if sym and len(perms) > 1:
            keep, orbit = canonical_filter(raw, perms)
            comps_all, orbit_all = raw[keep], orbit[keep]
        else:
            comps_all, orbit_all = raw, np.ones(raw.shape[0], dtype=np.int64)
        for s in range(0, comps_all.shape[0], 20000):
            cb = comps_all[s:s + 20000]
            ob = orbit_all[s:s + 20000]
            H, emin, e23, mult, good = phi_block(cb, n2, n3, kk, dhar, want_p0)
            require(int(H.max()) < (1 << 24), "three_layer_dos: histogram entry exceeds 3 bytes")
            nb = H.shape[1]
            arr = np.zeros((cb.shape[0], nb, LB), dtype=np.uint8)
            arr[:, :, 0] = H & 255
            arr[:, :, 1] = (H >> 8) & 255
            arr[:, :, 2] = (H >> 16) & 255
            groups: dict = {}
            for r in range(cb.shape[0]):
                gk = (arr[r].tobytes(), int(k0 * e23[r] - shift_min))
                groups[gk] = groups.get(gk, 0) + int(mult[r]) * int(ob[r])
            for (rawb, sh), mu in groups.items():
                total += (pow(int.from_bytes(rawb, "little"), n1) * mu) << (8 * LB * sh)
            if want_p0:
                for r in range(cb.shape[0]):
                    p0_num += int(mult[r]) * int(ob[r]) * int(good[r]) ** n1
            n_struct += cb.shape[0]
    n = n1 + n2 + n3
    base_e = n1 * emin + shift_min + kk[0] * n
    dos = {}
    mask = (1 << (8 * LB)) - 1
    j = 0
    while total:
        c = total & mask
        if c:
            dos[base_e + j] = c
        total >>= 8 * LB
        j += 1
    require(sum(dos.values()) == 1 << M, "three_layer_dos: density of states does not sum to the class size 2^M")
    info = {"structures_evaluated": n_struct, "p0": Fraction(p0_num, 1 << M) if want_p0 else None}
    return dos, info


def three_layer_bruteforce(n1: int, n2: int, n3: int, action: str, dhar: bool = False) -> dict:
    """Independent check through explicit closure matrices and the generic abundance code."""
    m12, m23 = n1 * n2, n2 * n3
    n = n1 + n2 + n3
    dos = {}
    for code in range(1 << (m12 + m23)):
        b12 = np.array([(code >> t) & 1 for t in range(m12)], dtype=bool).reshape(n1, n2)
        b23 = np.array([(code >> (m12 + t)) & 1 for t in range(m23)], dtype=bool).reshape(n2, n3)
        tc = closure_layers([b12, b23], [n1, n2, n3])
        if dhar:
            tc[:n1, n1 + n2:] = True
        s = s_int(action, n, abundances(tc))
        dos[s] = dos.get(s, 0) + 1
    return dos


def expected_nj_exact(n1: int, n2: int, n3: int, J: int) -> Fraction:
    """E[N_J] = n1 n3 C(n2,J) (1/4)^J (3/4)^(n2-J) on the uniform 3-layer ensemble, J >= 1 (proof P10)."""
    if J > n2:
        return Fraction(0)
    return Fraction(n1 * n3 * math.comb(n2, J) * 3 ** (n2 - J), 4 ** n2)


def three_layer_moments_bruteforce(n1: int, n2: int, n3: int) -> dict:
    """Exact totals over the whole class (explicit closures, generic kernels): sum of N_J, sum of the
    diamond count, number of members with N1 = N2 = N3 = 0 and with zero diamonds."""
    m12, m23 = n1 * n2, n2 * n3
    tot = [0, 0, 0, 0]
    dsum = 0
    zero_nj = 0
    zero_d = 0
    for code in range(1 << (m12 + m23)):
        b12 = np.array([(code >> t) & 1 for t in range(m12)], dtype=bool).reshape(n1, n2)
        b23 = np.array([(code >> (m12 + t)) & 1 for t in range(m23)], dtype=bool).reshape(n2, n3)
        tc = closure_layers([b12, b23], [n1, n2, n3])
        ab = abundances(tc)
        for J in range(4):
            tot[J] += ab[J]
        d = diamonds(tc)[0]
        dsum += d
        zero_nj += (ab[1] + ab[2] + ab[3]) == 0
        zero_d += d == 0
    return {"sum_NJ": tot, "sum_diamonds": dsum, "members_with_N1=N2=N3=0": int(zero_nj), "members_with_zero_diamonds": int(zero_d),
            "members": 1 << (m12 + m23)}


def exact_integer_at_special(dos: dict, action: str):
    """Exact value of Z at the coupling where the per-link factor is z = -1."""
    k0 = abs(ACTIONS[action][2][1])
    if k0 == 1:          # theta = pi, phases (-1)^s
        return {"theta": "pi", "Z_exact": sum(g * (1 - 2 * (s & 1)) for s, g in dos.items()), "Z_imag": 0}
    re = im = 0          # k0 = 2: theta = pi/2, phases i^s
    for s, g in dos.items():
        r = s % 4
        re += g * (1, 0, -1, 0)[r]
        im += g * (0, 1, 0, -1)[r]
    return {"theta": "pi/2", "Z_exact": re, "Z_imag": im}


PHI_GRID = [0.3, 0.6, 0.9, 1.2, 1.5, 1.8, 2.05, 2.3, 2.6, 2.9, 3.1416]


def l2_exact_task(args) -> dict:
    """Worker: exact density of states of a complete 3-layer class (one or more actions) and its evaluation."""
    n1, n2, n3 = args["shape"]
    dhar = args.get("dhar", False)
    res = {"kind": "l2_exact", "shape": [n1, n2, n3], "dhar": dhar, "actions": {}, "p0_exact": None,
           "kr_proportions": bool(args.get("kr", True))}
    M = n1 * n2 + n2 * n3
    n = n1 + n2 + n3
    for act in args["actions"]:
        want_p0 = bool(args.get("want_p0", False)) and not dhar and res["p0_exact"] is None
        dos, info = three_layer_dos(n1, n2, n3, act, dhar, True, want_p0)
        if want_p0:
            res["p0_exact"] = info["p0"]
        kk = ACTIONS[act][2]
        rows = []
        for phi in PHI_GRID:
            th = phi / abs(kk[1])
            lz = log10_abs_dos(dos, th, M)
            llink = M * math.log10(abs(math.cos(phi / 2))) + M * math.log10(2.0)
            rows.append({"phase_per_link": phi, "theta": th, "beta": th / ACTIONS[act][1],
                         "log10|Z|": lz, "log10(|Z|/count)": lz - M * math.log10(2.0),
                         "log10|Z_link|": llink, "log10(|Z|/|Z_link|)": lz - llink,
                         "in_bilayer_window": abs(2 * math.cos(phi / 2)) < 1})
        sp = exact_integer_at_special(dos, act)
        mod2 = sp["Z_exact"] ** 2 + sp["Z_imag"] ** 2
        # precision gate of the multiprecision evaluation: the same sum at exactly z = -1 against the exact integer
        sp["mp_log10_abs"] = log10_abs_dos(dos, sp["theta"], M)
        sp["exact_is_zero"] = mod2 == 0
        if mod2 > 0:
            import mpmath as mp
            with mp.workdps(60):
                l_exact = float(mp.log10(mp.sqrt(mp.mpf(mod2))))
            sp["log10|Z|_exact"] = l_exact
            sp["log2|Z|"] = l_exact / math.log10(2.0)
        else:
            sp["log10|Z|_exact"] = None
            sp["log2|Z|"] = None
        entry = {"rows": rows, "special": sp, "dos_support": [min(dos), max(dos)], "dos_bins": len(dos),
                 "structures_evaluated": info["structures_evaluated"], "dos": dos}
        if act == "LINK4":
            entry["dos_is_binomial"] = all(dos.get(n - k, 0) == math.comb(M, k) for k in range(M + 1)) and len(dos) == M + 1
        res["actions"][act] = entry
    return res


def l2_validate_small(rc: Receipt, mode: str) -> dict:
    shapes = [(2, 2, 2), (2, 3, 2), (1, 3, 3), (3, 2, 2)] if mode != "quick" else [(2, 2, 2), (1, 3, 2)]
    ok = True
    ncmp = 0
    mom_ok = True
    p0_ok = True
    zero_d_ok = True
    rows = []
    for sh in shapes:
        n1, n2, n3 = sh
        mom = three_layer_moments_bruteforce(*sh)
        Mb = n1 * n2 + n2 * n3
        for act in ("BD4", "BD2", "BD3", "LINK4"):
            for dhar in (False, True):
                bf = three_layer_bruteforce(*sh, act, dhar)
                d_sym, info = three_layer_dos(*sh, act, dhar, True, not dhar)
                d_all, _i2 = three_layer_dos(*sh, act, dhar, False, False)
                ok &= (d_sym == bf) and (d_all == bf)
                ncmp += 2
                if not dhar:
                    p0_ok &= info["p0"] == Fraction(mom["members_with_N1=N2=N3=0"], mom["members"])
        # exact expectations (P10): sum over the class of N_J and of the diamond count
        exp_nj = [Fraction(Mb, 2)] + [expected_nj_exact(n1, n2, n3, J) for J in (1, 2, 3)]
        mom_ok &= all(Fraction(mom["sum_NJ"][J], mom["members"]) == exp_nj[J] for J in range(4))
        mom_ok &= Fraction(mom["sum_diamonds"], mom["members"]) == Fraction(n1 * n3 * math.comb(n2, 2), 16)
        zero_d_ok &= mom["members_with_zero_diamonds"] >= 2 ** (n1 * n2) + 2 ** (n2 * n3) - 1
        rows.append({"shape": list(sh), **mom})
    rev_ok = True
    nrev = 0
    rev_cases = [((2, 4, 3), (3, 4, 2)), ((1, 5, 3), (3, 5, 1)), ((2, 5, 3), (3, 5, 2))] if mode != "quick" else [((2, 3, 3), (3, 3, 2))]
    for sa, sb in rev_cases:
        for act in ("BD4", "BD2", "BD3"):
            for dhar in (False, True):
                rev_ok &= three_layer_dos(*sa, act, dhar)[0] == three_layer_dos(*sb, act, dhar)[0]
                nrev += 1
    rc.add("L2a'' order reversal: the density of states of the complete class (n1, n2, n3) equals that of (n3, n2, n1)",
           rev_ok and nrev > 0, True, "%d comparisons (%s; 3 actions, 2 ensemble variants), exact integers; the two sides "
           "run through different type spaces (2^n3 against 2^n1 middle-element types)" % (nrev, rev_cases),
           claims=["C3-N1"])
    rc.add("L2a type-composition / Kronecker density of states (with and without the top-layer symmetry reduction) "
           "equals brute-force closure enumeration", ok, True,
           "%d comparisons: %d shapes x 4 actions x 2 ensemble variants x 2 code paths; exact integers; exact "
           "P(N1=N2=N3=0) from the type method equals the brute-force count: %s" % (ncmp, len(shapes), p0_ok),
           data={"shapes": [list(s) for s in shapes]}, claims=["C3-T3", "C3-N1"])
    rc.add("L2a' exact P(N1 = N2 = N3 = 0) from the type-composition method equals the brute-force count", p0_ok, True,
           "%d shapes, exact fractions" % len(shapes), claims=["C3-N2"])
    rc.add("L2g exact class averages on the uniform 3-layer ensemble: E[N_0] = M/2, E[N_J] = n1 n3 C(n2,J)(1/4)^J(3/4)^(n2-J) "
           "(J = 1,2,3) and E[#diamonds] = n1 n3 C(n2,2)/16", mom_ok, True,
           "exhaustive over all members of %d small shapes (up to %d orders), explicit closures and generic kernels, "
           "exact fractions (proof P10)" % (len(shapes), max(r["members"] for r in rows)),
           data={"rows": rows}, claims=["C3-N2", "C3-O4a"])
    rc.add("L4-iii(b) the complete 3-layer class contains at least 2^(n1 n2) + 2^(n2 n3) - 1 members with ZERO "
           "diamonds (E23 or E12 empty), so sum_class exp(-eps * #diamonds) >= 2^(n1 n2) for every eps > 0",
           zero_d_ok, True, "exhaustive count of zero-diamond members on %d small shapes: %s"
           % (len(shapes), ", ".join("%s: %d of %d" % (tuple(r["shape"]), r["members_with_zero_diamonds"], r["members"]) for r in rows)),
           claims=["C3-O4a", "C3-V4"])
    return {"rows": rows}


def thin_sum(mult, e23, Phi, th, k0, n1):
    """log-modulus and conditioning of sum_k mult_k e^{i th k0 e23_k} Phi_k^{n1} (float)."""
    aphi = np.abs(Phi)
    lt = np.log(mult.astype(np.float64)) + n1 * np.log(np.maximum(aphi, 1e-300))
    ref = lt.max()
    terms = np.exp(lt - ref) * np.exp(1j * (th * k0 * e23 + n1 * np.angle(Phi)))
    tot = terms.sum()
    cond = float(np.sum(np.abs(terms)) / max(abs(tot), 1e-300))
    return ref, tot, cond


def thin_limit_task(args) -> dict:
    """Complete 3-layer class at fixed (n2, n3), n1 -> infinity (proof P7):
    Z(n1) = x^{kN N} sum_{E23} x^{k0|E23|} Phi(E23)^{n1}  =>  limsup |Z|^{1/n1} = max |Phi| over structures with
    non-vanishing total coefficient.  Float evaluation with an explicit conditioning number."""
    n2, n3 = args["n2"], args["n3"]
    res = {"kind": "thin", "n2": n2, "n3": n3, "rows": []}
    for act in args["actions"]:
        kk = ACTIONS[act][2]
        comps, mult, e23, H, emin = phi_histograms(n2, n3, kk)
        es = np.arange(H.shape[1]) + emin
        for phi in args["phis"]:
            th = phi / abs(kk[1])
            Phi = H.astype(np.float64) @ np.exp(1j * th * es)
            aphi = np.abs(Phi)
            imax = int(np.argmax(aphi))
            lam = float(aphi[imax])
            # total coefficient of the maximal modulus (all structures within 1e-9 of the maximum)
            sel = np.nonzero(aphi > lam * (1 - 1e-9))[0]
            groups: dict = {}
            for i in sel.tolist():
                gk = (round(float(Phi[i].real / lam), 7), round(float(Phi[i].imag / lam), 7))
                groups[gk] = groups.get(gk, 0j) + float(mult[i]) * complex(math.cos(th * kk[1] * e23[i]), math.sin(th * kk[1] * e23[i]))
            coef = max(abs(v) for v in groups.values())
            row = {"action": act, "phase_per_link": phi, "max|Phi|": lam, "ln max|Phi|": math.log(lam),
                   "typical_link_value_|1+z|^n2": abs(2 * math.cos(phi / 2)) ** n2,
                   "max|Phi|/2^n2": lam / 2 ** n2, "argmax_type_multiplicities": comps[imax].tolist(),
                   "argmax_|E23|": int(e23[imax]), "leading_coefficient_abs": float(abs(coef)),
                   "in_bilayer_window": abs(2 * math.cos(phi / 2)) < 1, "growth": []}
            for n1 in args["n1s"]:
                ref, tot, cond = thin_sum(mult, e23, Phi, th, kk[1], n1)
                row["growth"].append({"n1": n1, "ln|Z|": float(ref + math.log(max(abs(tot), 1e-300))),
                                      "ln|Z|/n1": float((ref + math.log(max(abs(tot), 1e-300))) / n1),
                                      "conditioning": cond, "reliable": cond < 1e8})
            res["rows"].append(row)
    return res


def thin_representation_check(rc: Receipt, mode: str) -> None:
    """The exponential-sum representation of P7 against brute-force enumeration of small complete classes."""
    cases = [(3, 2, [1, 2, 3]), (2, 2, [1, 2, 3, 4])] if mode != "quick" else [(2, 2, [1, 2, 3])]
    worst = 0.0
    ncmp = 0
    for n2, n3, n1s in cases:
        for act in ("BD4", "BD2"):
            kk = ACTIONS[act][2]
            comps, mult, e23, H, emin = phi_histograms(n2, n3, kk)
            es = np.arange(H.shape[1]) + emin
            for n1 in n1s:
                bf = three_layer_bruteforce(n1, n2, n3, act)
                n = n1 + n2 + n3
                Mb = n1 * n2 + n2 * n3
                for phi in (0.9, 2.3, 2.6):
                    th = phi / abs(kk[1])
                    Phi = H.astype(np.float64) @ np.exp(1j * th * es)
                    z_rep = complex(math.cos(th * kk[0] * n), math.sin(th * kk[0] * n)) * np.sum(
                        mult * np.exp(1j * th * kk[1] * e23) * Phi ** n1)
                    worst = max(worst, abs(z_rep - eval_dos(bf, th)) / 2 ** Mb)
                    ncmp += 1
    rc.add("L2j-rep the finite exponential-sum representation Z(n1) = x^(kN N) sum_E23 x^(k0|E23|) Phi(E23)^n1 equals "
           "brute-force enumeration of small complete 3-layer classes", worst < 1e-10 and ncmp > 0, True,
           "%d comparisons (2 actions, 3 couplings), max deviation %.1e of the class size" % (ncmp, worst),
           claims=["C3-O3a"])


def kr_sample_task(args) -> dict:
    """Direct sampling of the uniform 3-layer ensemble with fixed layers."""
    n1, n2, n3 = args["shape"]
    n = n1 + n2 + n3
    rng = np.random.default_rng(args["seed"])
    ns = args["n_samples"]
    out_s = {a: [] for a in ("BD2", "BD4", "LINK4")}
    njs = np.zeros(4)
    njq = np.zeros(4)
    zero_all = 0
    dsum = 0.0
    dsq = 0.0
    batch = max(1, min(ns, 2_000_000 // max(1, n1 * n2 * 2)))
    done = 0
    while done < ns:
        b = min(batch, ns - done)
        e12 = (rng.random((b, n1, n2)) < 0.5)
        e23 = (rng.random((b, n2, n3)) < 0.5)
        m = np.rint(np.matmul(e12.astype(np.float32), e23.astype(np.float32))).astype(np.int64)
        n0 = e12.sum(axis=(1, 2)) + e23.sum(axis=(1, 2))
        nj = [n0] + [(m == J).sum(axis=(1, 2)) for J in (1, 2, 3)]
        for J in range(4):
            njs[J] += nj[J].sum()
            njq[J] += float((nj[J].astype(np.float64) ** 2).sum())
        zero_all += int(((nj[1] + nj[2] + nj[3]) == 0).sum())
        dper = (m * (m - 1) // 2).sum(axis=(1, 2)).astype(np.float64)
        dsum += float(dper.sum())
        dsq += float((dper * dper).sum())
        for a in out_s:
            k = ACTIONS[a][2]
            out_s[a].append(k[0] * n + k[1] * nj[0] + k[2] * nj[1] + k[3] * nj[2] + k[4] * nj[3])
        done += b
    dmean = dsum / ns
    dvar = max(dsq / ns - dmean * dmean, 0.0) * ns / max(ns - 1, 1)
    njm = njs / ns
    njv = np.maximum(njq / ns - njm * njm, 0.0) * ns / max(ns - 1, 1)
    res = {"kind": "kr_sample", "shape": [n1, n2, n3], "N": n, "n_samples": ns, "floor": 1 / math.sqrt(ns),
           "kr_proportions": bool(args.get("kr", True)),
           "mean_NJ": njm.tolist(), "sem_NJ": np.sqrt(njv / ns).tolist(), "zero_NJ_events": zero_all, "P(N1=N2=N3=0)": zero_all / ns,
           "mean_diamonds": dmean, "sem_diamonds": math.sqrt(dvar / ns),
           "expected_diamonds_exact": n1 * n3 * math.comb(n2, 2) / 16.0,
           "expected_NJ_exact": [(n1 * n2 + n2 * n3) / 2.0] + [n1 * n3 * math.comb(n2, J) * 0.25 ** J * 0.75 ** (n2 - J) for J in (1, 2, 3)],
           "actions": {}}
    M = n1 * n2 + n2 * n3
    for a in out_s:
        s = np.concatenate(out_s[a]).astype(np.float64)
        kk = ACTIONS[a][2]
        rows = []
        for phi in PHI_GRID:
            th = phi / abs(kk[1])
            mean = np.exp(1j * th * s).mean()
            rows.append({"phase_per_link": phi, "theta": th, "re": float(mean.real), "im": float(mean.imag),
                         "|mean|": float(abs(mean)), "floor_1/sqrt(n)": 1 / math.sqrt(ns),
                         "above_3x_floor": bool(abs(mean) > 3 / math.sqrt(ns)),
                         "link_prediction": abs(math.cos(phi / 2)) ** M})
        res["actions"][a] = {"rows": rows, "s_mean": float(s.mean()), "s_std": float(s.std(ddof=1)),
                             "s_std_err": float(s.std(ddof=1) / math.sqrt(2 * (ns - 1)))}
    return res


def conditional_task(args) -> dict:
    """Semi-analytic evaluation: given the middle-top incidence E23, the sum over E12 factorises over the
    bottom elements, Z/count = x^{kN N} E_{E23}[ x^{k0|E23|} G(E23)^{n1} ], G = E_U[x^{k0|U|} prod_c w(|U cap D_c|)],
    and G is computed EXACTLY (all 2^n2 subsets U) for each sampled E23 (E23 uniform, i.i.d.)."""
    n1, n2, n3 = args["shape"]
    n = n1 + n2 + n3
    rng = np.random.default_rng(args["seed"])
    ns = args["n_samples"]
    acts = ("BD2", "BD4")
    blk = 1 << min(n2, 20)
    ubits = ((np.arange(blk, dtype=np.int64)[:, None] >> np.arange(min(n2, 20))[None, :]) & 1).astype(np.float32)
    usize_lo = ubits.sum(axis=1).astype(np.int64)
    hi_bits = max(0, n2 - 20)
    hists = {a: [] for a in acts}
    e23s = []
    info = {}
    for a in acts:
        kk = ACTIONS[a][2]
        kap = np.array([0, kk[2], kk[3], kk[4], 0], dtype=np.int64)
        emin = min(0, kk[1] * n2) + n3 * int(kap.min())
        emax = max(0, kk[1] * n2) + n3 * int(kap.max())
        info[a] = (kk, kap, emin, emax)
    for _ in range(ns):
        e23 = (rng.random((n2, n3)) < 0.5)
        e23s.append(int(e23.sum()))
        ef = e23.astype(np.float32)
        hh = {a: np.zeros(info[a][3] - info[a][2] + 1, dtype=np.int64) for a in acts}
        for hi in range(1 << hi_bits):
            hib = np.array([(hi >> t) & 1 for t in range(hi_bits)], dtype=np.float32)
            base = hib @ ef[20:] if hi_bits else 0.0
            m = np.rint(ubits @ ef[:min(n2, 20)] + base).astype(np.int64)
            sz = usize_lo + int(hib.sum()) if hi_bits else usize_lo
            mc = np.minimum(m, 4)
            for a in acts:
                kk, kap, emin, emax = info[a]
                e = kk[1] * sz + kap[mc].sum(axis=1) - emin
                hh[a] += np.bincount(e, minlength=emax - emin + 1)
        for a in acts:
            hists[a].append(hh[a])
    e23s = np.array(e23s, dtype=np.float64)
    res = {"kind": "conditional", "shape": [n1, n2, n3], "N": n, "n_samples": ns, "actions": {}}
    M = n1 * n2 + n2 * n3
    for a in acts:
        kk, kap, emin, emax = info[a]
        Hm = np.array(hists[a], dtype=np.float64)
        es = np.arange(emax - emin + 1) + emin
        rows = []
        for phi in PHI_GRID:
            th = phi / abs(kk[1])
            G = (Hm @ np.exp(1j * th * es)) / 2.0 ** n2
            z = complex(math.cos(th * kk[1]), math.sin(th * kk[1]))
            g0 = ((1 + z) / 2) ** n2
            A = np.exp(1j * th * kk[1] * e23s) * G ** n1
            A0 = np.exp(1j * th * kk[1] * e23s) * g0 ** n1
            link_exact = ((1 + z) / 2) ** M
            cv = link_exact + (A - A0).mean()
            cv_err = float(np.sqrt((np.abs(A - A0) ** 2).mean() / ns))
            cvz = cv * complex(math.cos(th * kk[0] * n), math.sin(th * kk[0] * n))
            lnG = np.log(np.maximum(np.abs(G), 1e-300))
            rows.append({"phase_per_link": phi, "theta": th,
                         "mean_ln|G|/n2": float(lnG.mean() / n2), "std_ln|G|/n2": float(lnG.std(ddof=1) / n2) if ns > 1 else None,
                         "sem_ln|G|/n2": float(lnG.std(ddof=1) / n2 / math.sqrt(ns)) if ns > 1 else None,
                         "ln|cos(phi/2)|": math.log(abs(math.cos(phi / 2))) if abs(math.cos(phi / 2)) > 0 else None,
                         "log10_bound_mean|G|^n1": float(np.log10(max(np.mean(np.abs(G) ** n1), 1e-300))),
                         "log10_link_prediction": M * math.log10(abs(math.cos(phi / 2))) if abs(math.cos(phi / 2)) > 0 else None,
                         "direct_|mean A|": float(abs(A.mean())), "direct_err": float(np.sqrt((np.abs(A) ** 2).mean() / ns)),
                         "control_variate_|Z|/count": float(abs(cv)), "control_variate_err": cv_err,
                         "control_variate_Z/count_re": float(cvz.real), "control_variate_Z/count_im": float(cvz.imag),
                         "control_variate_significant": bool(abs(cv) > 3 * cv_err),
                         "rms_rel_dev_typical_G^n1_from_link": float(np.sqrt((np.abs(A - A0) ** 2).mean()) / max(abs(g0) ** n1, 1e-300))})
        res["actions"][a] = rows
    return res


# ----------------------------------------------------------------------------------------------
# structured families: tail families (P5) and block families (P6)
# ----------------------------------------------------------------------------------------------
def tail_family_poset(e12: np.ndarray, tail: int) -> np.ndarray:
    """Bilayer (L1, L2) with relation set e12; every element of L2 is the bottom of its own chain
    b < c_1 < ... < c_tail.  Returns the transitively closed order."""
    n1, n2 = e12.shape
    n = n1 + n2 * (1 + tail)
    tc = np.zeros((n, n), dtype=bool)
    for b in range(n2):
        chain = [n1 + b] + [n1 + n2 + b * tail + t for t in range(tail)]
        below = np.nonzero(e12[:, b])[0]
        for i, x in enumerate(chain):
            tc[below, x] = True
            for y in chain[i + 1:]:
                tc[x, y] = True
    return tc


def kappa_tail(action: str, tail: int) -> int:
    """kappa_L = k_0 + ... + k_min(L,3) (proof P5), computed from the action coefficients."""
    kk = ACTIONS[action][2]
    return int(sum(kk[1:2 + min(tail, 3)]))


def l4_flat_families(mode: str, rc: Receipt) -> dict:
    print("\n[L4-flat] tail families: flat directions of the BD action")
    rng = np.random.default_rng([BASE_SEED, 77])
    tails = {"BD2": (0, 1, 2, 3), "BD4": (0, 1, 2, 3, 4), "BD3": (0, 1, 2, 3)}
    exhaustive = [(2, 2), (2, 3), (3, 3)] if mode != "quick" else [(2, 2), (2, 3)]
    big = {"quick": [(8, 4)], "standard": [(8, 4), (24, 6), (60, 15)], "full": [(8, 4), (24, 6), (60, 15), (120, 30)]}[mode]
    rows = []
    ok = True
    zero_diamonds = True
    distinct_ok = True
    n_orders = 0
    n_dia = 0
    for act, tl in tails.items():
        for tail in tl:
            kappa = kappa_tail(act, tail)
            for (n1, n2) in exhaustive:
                resid = set()
                seen = set()
                for code in range(1 << (n1 * n2)):
                    e12 = np.array([(code >> t) & 1 for t in range(n1 * n2)], dtype=bool).reshape(n1, n2)
                    tc = tail_family_poset(e12, tail)
                    resid.add(s_int(act, tc.shape[0], abundances(tc)) - kappa * int(e12.sum()))
                    seen.add(tc.tobytes())
                    zero_diamonds &= diamonds(tc)[0] == 0
                    n_dia += 1
                    n_orders += 1
                ok &= len(resid) == 1
                distinct_ok &= len(seen) == 1 << (n1 * n2)
            for (n1, n2) in big:
                resid = set()
                for _ in range(6):
                    e12 = rng.random((n1, n2)) < rng.uniform(0.1, 0.9)
                    tc = tail_family_poset(e12, tail)
                    resid.add(s_int(act, tc.shape[0], abundances(tc)) - kappa * int(e12.sum()))
                    zero_diamonds &= diamonds(tc)[0] == 0
                    n_dia += 1
                    n_orders += 1
                ok &= len(resid) == 1
            rows.append({"action": act, "tail_length": tail, "kappa_L = s_int change per bottom-middle relation": kappa,
                         "|Z_family|/count": "1 for every beta" if kappa == 0 else "|cos(%d*theta/2)|^(n1 n2)" % abs(kappa)})
    nbig = big[-1][0] + 5 * big[-1][1]
    flat = [(r["action"], r["tail_length"]) for r in rows if r["kappa_L = s_int change per bottom-middle relation"] == 0]
    expected_flat = {("BD2", 2), ("BD2", 3), ("BD4", 3), ("BD4", 4)}
    rc.add("L4-flat-a tail families: s_int = const + kappa_L |E12| with kappa_L = k_0 + ... + k_min(L,3) "
           "(exhaustive over all incidences for small sizes, random incidences up to N = %d)" % nbig,
           ok and set(flat) == expected_flat, True,
           "%d orders, 3 actions, tails 0..4, exact integers through the generic kernel. kappa: BD4 %s, BD2 %s, BD3 %s. "
           "Flat (kappa = 0): %s, i.e. chains of d/2 + 1 further elements for d = 2, 4; none for d = 3 (proof P5)."
           % (n_orders, [kappa_tail("BD4", t) for t in tails["BD4"]], [kappa_tail("BD2", t) for t in tails["BD2"]],
              [kappa_tail("BD3", t) for t in tails["BD3"]], ", ".join("%s tail %d" % f for f in flat)),
           data={"rows": rows}, claims=["C3-O1", "C3-V3"])
    rc.add("L4-flat-b tail families: the 2^(n1 n2) incidences give 2^(n1 n2) DISTINCT orders",
           distinct_ok, True, "exhaustive for the shapes %s and every tail length (closure matrices compared byte by byte); "
           "with kappa_L = 0 all of them have the same action, so |sum exp(i beta S)| = 2^(n1 n2) at every coupling"
           % (exhaustive,), claims=["C3-O1", "C3-V3"])
    rc.add("L4-flat-c the M10 diamond count vanishes on every member of the tail families (all tail lengths, "
           "tail 0 = bilayer)", zero_diamonds, True, "%d orders checked, exact (proof P10)" % n_dia,
           claims=["C3-O4a"])
    # entropy of the flat families and of the trivial constant-action slice of the bilayer class (N = 200)
    N = 200
    ex = {"N": N,
          "BD4_tail3": {"n1": N // 2, "n2": N // 8, "log2(count)": (N // 2) * (N // 8), "entropy_coefficient": "(ln2/16) N^2 (n1 = N/2, n2 = N/8)"},
          "BD2_tail2": {"n1": 101, "n2": 33, "log2(count)": 101 * 33, "entropy_coefficient": "(ln2/12) N^2 (n1 = N/2, n2 = N/6)"},
          "trivial_slice_of_bilayer_class": {"definition": "members of the fixed-partition bilayer class with N0 = M/2 exactly (M = n1 n2 = %d)" % ((N // 2) ** 2),
                                             "log2(count) = log2 C(M, M/2)": math.log2(math.comb((N // 2) ** 2, (N // 2) ** 2 // 2)),
                                             "log2(2^M)": (N // 2) ** 2},
          "KR_log2(count) (n/4, n/2, n/4)": (N // 4) * (N // 2) * 2}
    return {"rows": rows, "examples": ex, "flat_cases": [list(f) for f in flat]}


def f_block_poly(j: int, kk) -> dict:
    """f_j(x) = sum_i C(j,i) x^{k0 i + kappa(i)}: sum over the up-set of ONE bottom element inside ONE block of j
    middle elements that all lie below one private top element (kappa(i) = k_i for i = 1,2,3, else 0)."""
    kap = [0, kk[2], kk[3], kk[4]]
    poly: dict = {}
    for i in range(j + 1):
        e = kk[1] * i + (kap[i] if i <= 3 else 0)
        poly[e] = poly.get(e, 0) + math.comb(j, i)
    return poly


def block_scan(action: str, grid: int, jmax: int) -> dict:
    """Best growth rate per N^2 over the bilayer class and the block families j <= jmax on the grid
    phi = 2 pi t / grid, t = 1..grid-1 (phi = phase per link).  Closed form of proof P6:
    f_j = (1+z)^j + j z (w1-1) + C(j,2) z^2 (w2-1) + C(j,3) z^3 (w3-1)."""
    kk = ACTIONS[action][2]
    phi = np.arange(1, grid) * (2 * math.pi / grid)
    th = phi / abs(kk[1])
    x = np.exp(1j * th)
    z = x ** kk[1]
    w1, w2, w3 = x ** kk[2], x ** kk[3], x ** kk[4]
    bil = np.log(np.maximum(np.abs(1 + z), 1e-300)) / 4.0
    best = np.full(phi.shape, -np.inf)
    bestj = np.zeros(phi.shape, dtype=np.int64)
    pw = np.ones_like(z)
    for j in range(1, jmax + 1):
        pw = pw * (1 + z)
        f = pw + j * z * (w1 - 1)
        if j >= 2:
            f = f + math.comb(j, 2) * z ** 2 * (w2 - 1)
        if j >= 3:
            f = f + math.comb(j, 3) * z ** 3 * (w3 - 1)
        r = np.log(np.maximum(np.abs(f), 1e-300)) / (4.0 * (j + 1))
        upd = r > best
        best = np.where(upd, r, best)
        bestj = np.where(upd, j, bestj)
    r3 = np.maximum(bil, best)
    i = int(np.argmin(r3))
    inwin = np.abs(1 + z) <= 1.0
    nondeg = np.maximum(np.maximum(np.abs(w1 - 1), np.abs(w2 - 1)), np.abs(w3 - 1))
    step = max(1, (grid - 1) // 20)
    return {"action": action, "grid_points": grid - 1, "jmax": jmax,
            "min_rate": float(r3[i]), "argmin_phase_per_link": float(phi[i]), "bilayer_rate_at_argmin": float(bil[i]),
            "best_block_j_at_argmin": int(bestj[i]), "best_block_rate_at_argmin": float(best[i]),
            "all_positive": bool((r3 > 0).all()),
            "largest_best_j_inside_window": int(bestj[inwin].max()) if inwin.any() else None,
            "min_over_window_of_max_i|w_i-1|": float(nondeg[inwin].min()) if inwin.any() else None,
            "table": [{"phase_per_link": float(phi[t]), "bilayer_rate": float(bil[t]), "best_block_j": int(bestj[t]),
                       "best_block_rate": float(best[t]), "max_rate_height<=3": float(r3[t])} for t in range(step - 1, grid - 1, step)]}


def l2_block_families(mode: str, rc: Receipt) -> dict:
    """Three-layer block families B_j(n1, n3): L2 = n3 disjoint blocks of j elements, top element c lies above exactly
    block c, bottom-middle incidence free.  Exact: sum over E12 = x^{kN N + k0 j n3} * f_j(x)^(n1 n3)   (proof P6)."""
    print("\n[L2-block] block families inside the height-3 class")
    ok = True
    checked = []
    for act in ("BD4", "BD2", "BD3"):
        kk = ACTIONS[act][2]
        for (n1, j, n3) in ([(2, 2, 2), (2, 3, 1), (1, 2, 3), (3, 2, 1), (2, 1, 2), (2, 4, 1)] if mode != "quick" else [(2, 2, 2), (2, 3, 1), (2, 1, 2)]):
            n2 = j * n3
            n = n1 + n2 + n3
            b23 = np.zeros((n2, n3), dtype=bool)
            for c in range(n3):
                b23[c * j:(c + 1) * j, c] = True
            dos: dict = {}
            for code in range(1 << (n1 * n2)):
                b12 = np.array([(code >> t) & 1 for t in range(n1 * n2)], dtype=bool).reshape(n1, n2)
                sv = s_int(act, n, abundances(closure_layers([b12, b23], [n1, n2, n3])))
                dos[sv] = dos.get(sv, 0) + 1
            pred = {kk[0] * n + kk[1] * j * n3: 1}
            fj = f_block_poly(j, kk)
            for _ in range(n1 * n3):
                new: dict = {}
                for e1, c1 in pred.items():
                    for e2, c2 in fj.items():
                        new[e1 + e2] = new.get(e1 + e2, 0) + c1 * c2
                pred = new
            ok &= dos == pred
            checked.append([act, n1, j, n3])
    rc.add("L2k block families: sum over the free bottom-middle incidence equals x^(kN N + k0 j n3) f_j(x)^(n1 n3) exactly",
           ok and len(checked) > 0, True, "%d cases (action, n1, j, n3), exact integer density of states against brute-force "
           "closure enumeration; includes j = 1, which is the tail-1 family of proof P5" % len(checked),
           data={"checked (action, n1, j, n3)": checked}, claims=["C3-O2a"])
    # closed form used by the scan against the polynomial, and the tail-1 identification
    dev = 0.0
    ncmp = 0
    for act in ("BD4", "BD2"):
        kk = ACTIONS[act][2]
        for phi in (0.4, 1.3, 2.2, 2.9, 3.7, 5.1):
            th = phi / abs(kk[1])
            x = complex(math.cos(th), math.sin(th))
            z = x ** kk[1]
            w = [None, x ** kk[2], x ** kk[3], x ** kk[4]]
            for j in range(1, 13):
                direct = sum(c * x ** e for e, c in f_block_poly(j, kk).items())
                closed = (1 + z) ** j + sum(math.comb(j, i) * z ** i * (w[i] - 1) for i in (1, 2, 3) if i <= j)
                dev = max(dev, abs(direct - closed) / max(1.0, abs(direct)))
                ncmp += 1
            # j = 1: f_1 = 1 + x^(k0 + k1), i.e. the tail-1 factor with kappa_1 = k0 + k1
            f1 = sum(c * x ** e for e, c in f_block_poly(1, kk).items())
            dev = max(dev, abs(abs(f1) - abs(2 * math.cos(kappa_tail(act, 1) * th / 2))))
            ncmp += 1
    rc.add("L2k' closed form f_j = (1+z)^j + j z (w1-1) + C(j,2) z^2 (w2-1) + C(j,3) z^3 (w3-1) equals the polynomial "
           "f_j, and |f_1| = |2 cos(kappa_1 theta/2)| (the j = 1 block family is the tail-1 family)",
           dev < 1e-9 and ncmp > 0, True, "%d comparisons (BD4, BD2; j <= 12; 6 couplings), max deviation %.1e" % (ncmp, dev),
           claims=["C3-O2a"])
    grid, jmax = {"quick": (400, 60), "standard": (4000, 200), "full": (40000, 400)}[mode]
    scans = {act: block_scan(act, grid, jmax) for act in ("BD4", "BD2")}
    coarse = {act: block_scan(act, 400, 60) for act in ("BD4", "BD2")}
    nd = {a: s["min_over_window_of_max_i|w_i-1|"] for a, s in scans.items()}
    rc.add("L2l-nondeg hypothesis of proof P6 on the grid: inside the closed window |1+z| <= 1 the three numbers "
           "w_1 - 1, w_2 - 1, w_3 - 1 never vanish together (BD4 and BD2)",
           all(v is not None and v > 0.05 for v in nd.values()), True,
           "min over the in-window grid points of max_i |w_i - 1|: BD4 %s, BD2 %s (grid of %d points per period); the "
           "algebraic statement is proved in P6, this is its numerical counterpart" % (fmt(nd["BD4"]), fmt(nd["BD2"]), grid - 1),
           kind="numerical", claims=["C3-O2a"])
    pos = all(s["all_positive"] for s in scans.values())
    jcap = all(s["largest_best_j_inside_window"] is not None and s["largest_best_j_inside_window"] < jmax for s in scans.values())
    rc.add("L2l at every coupling of the grid the best exactly known rate r (|Z_family| = exp(r N^2), bilayer class or "
           "block family with j <= %d) is positive" % jmax, pos, False,
           "grid of %d couplings over one period: min of the best rate = %s (BD4, at phase per link %s, block j = %d) and "
           "%s (BD2, at %s, block j = %d); on the builder's 399-point grid with j <= 60: %s and %s. These are GRID values; "
           "ln2/4 = %.4f is the unweighted KR rate. The best j stays below the cap j = %d inside the window: %s."
           % (grid - 1, fmt(scans["BD4"]["min_rate"], 4), fmt(scans["BD4"]["argmin_phase_per_link"], 5), scans["BD4"]["best_block_j_at_argmin"],
              fmt(scans["BD2"]["min_rate"], 4), fmt(scans["BD2"]["argmin_phase_per_link"], 5), scans["BD2"]["best_block_j_at_argmin"],
              fmt(coarse["BD4"]["min_rate"], 4), fmt(coarse["BD2"]["min_rate"], 4), math.log(2) / 4, jmax, jcap),
           data={"scan": scans, "builder_grid_399_j60": {a: {k: v for k, v in s.items() if k != "table"} for a, s in coarse.items()}},
           kind="numerical", claims=["C3-O2b", "C3-V3"])
    return {"scan": scans, "coarse": {a: {k: v for k, v in s.items() if k != "table"} for a, s in coarse.items()},
            "grid_points": grid - 1, "jmax": jmax, "ln2/4": math.log(2) / 4}


# ----------------------------------------------------------------------------------------------
# L2 analysis: exact class sums, sampling, conditional evaluation, thin limit
# ----------------------------------------------------------------------------------------------
def exact_first_moment(shape, action: str, dhar: bool) -> Fraction:
    """E[s_int] over the uniform complete 3-layer class from the exact expectations of proof P10
    (transitive-closure ensemble; in the Dhar variant the pairs with m = 0 are additional links)."""
    n1, n2, n3 = shape
    kk = ACTIONS[action][2]
    n = n1 + n2 + n3
    M = n1 * n2 + n2 * n3
    e = Fraction(kk[0] * n) + Fraction(kk[1] * M, 2)
    for J in (1, 2, 3):
        e += kk[1 + J] * expected_nj_exact(n1, n2, n3, J)
    if dhar:
        e += kk[1] * Fraction(n1 * n3 * 3 ** n2, 4 ** n2)
    return e


def poisson_interval(k: int, conf: float = 0.95):
    """Exact (Garwood) two-sided interval for a Poisson mean given k events."""
    from scipy.stats import chi2
    a = 1.0 - conf
    lo = 0.0 if k == 0 else 0.5 * float(chi2.ppf(a / 2, 2 * k))
    hi = 0.5 * float(chi2.ppf(1 - a / 2, 2 * k + 2))
    return lo, hi


def l2_analyse(exact, thin, krs, conds, rc: Receipt) -> dict:
    print("\n[L2] three-layer orders")
    out: dict = {"exact": {}, "sampling": [], "conditional": [], "thin_limit": thin}
    # merge the per-action tasks into one record per (shape, variant)
    merged: dict = {}
    for r in exact:
        key = (tuple(r["shape"]), bool(r["dhar"]))
        m = merged.setdefault(key, {"shape": list(r["shape"]), "dhar": bool(r["dhar"]), "actions": {}, "p0_exact": None,
                                    "kr_proportions": bool(r.get("kr_proportions", True))})
        m["actions"].update(r["actions"])
        if r.get("p0_exact") is not None:
            m["p0_exact"] = r["p0_exact"]
    exact = [merged[k] for k in sorted(merged, key=lambda k: (sum(k[0]), k[0], k[1]))]
    tag_of = lambda r: "%s%s" % (tuple(r["shape"]), "-dhar" if r["dhar"] else "")
    # (i) link action on the complete class: exactly binomial (proof P4)
    link = [r for r in exact if "LINK4" in r["actions"] and not r["dhar"]]
    binom_ok = all(r["actions"]["LINK4"]["dos_is_binomial"] for r in link)
    rc.add("L2b link action on the complete 3-layer class: the density of states is C(n1 n2 + n2 n3, N0) exactly, so "
           "Z_link = e^{i theta N}(1+z)^M with no o(n^2) correction", binom_ok and len(link) > 0, True,
           "%d classes: %s (up to 2^%d orders), exact integers from the type-composition algorithm (proof P4)"
           % (len(link), ", ".join(str(tuple(r["shape"])) for r in link),
              max([r["shape"][0] * r["shape"][1] + r["shape"][1] * r["shape"][2] for r in link] or [0])),
           claims=["C3-T3", "C3-T5a", "C3-V1"])
    # exact first moment of every density of states (independent of the type-composition algorithm)
    mom_ok = True
    nmom = 0
    for r in exact:
        M = r["shape"][0] * r["shape"][1] + r["shape"][1] * r["shape"][2]
        for a, v in r["actions"].items():
            m1 = Fraction(sum(s * g for s, g in v["dos"].items()), 1 << M)
            mom_ok &= m1 == exact_first_moment(r["shape"], a, r["dhar"])
            nmom += 1
    rc.add("L2b' first moment of every exact density of states equals the closed-form class average of s_int "
           "(E[N_0] = M/2, E[N_J] = n1 n3 C(n2,J)(1/4)^J(3/4)^(n2-J))", mom_ok and nmom > 0, True,
           "%d densities of states (every class, action and ensemble variant of this run), exact fractions; this check "
           "does not use the type-composition algorithm on the right-hand side (proof P10)" % nmom,
           claims=["C3-N1"])
    # benchmark: exact integers at z = -1 against the verifier's independent computation
    bench_ok = True
    nbench = 0
    gate_ok = True
    ngate = 0
    summ = []
    for r in exact:
        tag = tag_of(r)
        M = r["shape"][0] * r["shape"][1] + r["shape"][1] * r["shape"][2]
        out["exact"][tag] = {a: {"rows": v["rows"], "special": v["special"], "dos_support": v["dos_support"], "dos_bins": v["dos_bins"],
                                 "structures_evaluated": v["structures_evaluated"],
                                 "dos": {str(s): str(g) for s, g in sorted(v["dos"].items())}}
                             for a, v in r["actions"].items()}
        out["exact"][tag]["kr_proportions"] = r["kr_proportions"]
        out["exact"][tag]["P(N1=N2=N3=0)_exact"] = r["p0_exact"]
        for a, v in r["actions"].items():
            sp = v["special"]
            bk = (tuple(r["shape"]), a, r["dhar"])
            if bk in VERIFIER_Z_AT_MINUS_ONE:
                bench_ok &= (sp["Z_exact"] == VERIFIER_Z_AT_MINUS_ONE[bk]) and (sp["Z_imag"] == 0)
                nbench += 1
            if sp["exact_is_zero"]:
                gate_ok &= sp["mp_log10_abs"] - M * math.log10(2.0) < -30.0
            else:
                gate_ok &= abs(sp["mp_log10_abs"] - sp["log10|Z|_exact"]) < 1e-9
            ngate += 1
        for a in ("BD4", "BD2"):
            if a not in r["actions"]:
                continue
            rows = r["actions"][a]["rows"]
            inw = [x for x in rows if x["in_bilayer_window"] and x["phase_per_link"] < 3.14]
            outw = [x for x in rows if not x["in_bilayer_window"]]
            sp = r["actions"][a]["special"]
            l2z = sp["log2|Z|"]
            summ.append({"class": tag, "action": a, "N": sum(r["shape"]), "kr_proportions": r["kr_proportions"], "binary_choices": M,
                         "log10(|Z|/count)_min_max_over_couplings": [min(x["log10(|Z|/count)"] for x in rows), max(x["log10(|Z|/count)"] for x in rows)],
                         "log10(|Z_link|/count)_min_max_over_couplings_excl_3.1416": [min(x["log10|Z_link|"] - M * math.log10(2.0) for x in rows if x["phase_per_link"] < 3.14),
                                                                                    max(x["log10|Z_link|"] - M * math.log10(2.0) for x in rows if x["phase_per_link"] < 3.14)],
                         "outside_window_log10(|Z|/|Z_link|)_min_max": [min(x["log10(|Z|/|Z_link|)"] for x in outw), max(x["log10(|Z|/|Z_link|)"] for x in outw)] if outw else None,
                         "inside_window_log10(|Z|/|Z_link|)_min_max": [min(x["log10(|Z|/|Z_link|)"] for x in inw), max(x["log10(|Z|/|Z_link|)"] for x in inw)] if inw else None,
                         "inside_window_max_log10|Z|": max(x["log10|Z|"] for x in inw) if inw else None,
                         "Z_at_z=-1_exact": [str(sp["Z_exact"]), str(sp["Z_imag"])],
                         "log2|Z|_at_z=-1": l2z,
                         "log2|Z|/binary_choices_at_z=-1": (l2z / M) if l2z is not None else None})
    out["exact_summary"] = summ
    rc.add("L2c exact integers Z(z = -1) of the complete 3-layer classes equal the values obtained by the independent "
           "verifier with its own code", bench_ok and nbench > 0, True,
           "%d class sums compared (benchmark values typed in from the verifier's report, _build/verify/C3/v_three.py; "
           "they are a benchmark, not an input): %s" % (nbench, "; ".join(
               "%s %s: %s" % (s["class"], s["action"], s["Z_at_z=-1_exact"][0]) for s in summ if s["N"] <= 16)),
           claims=["C3-N1"])
    rc.add("L2c' multiprecision evaluation of the class sums reproduces the exact integer at z = -1 (precision gate)",
           gate_ok and ngate > 0, True, "%d densities of states: |log10|Z|_mp - log10|Z|_exact| < 1e-9 where the integer is "
           "non-zero, and |Z|_mp/count < 1e-30 where it is exactly zero (link action)" % ngate, claims=["C3-N1"])
    kr_tc = [s for s in summ if "dhar" not in s["class"] and s["kr_proportions"]]
    grow = all(s["inside_window_max_log10|Z|"] is not None and s["inside_window_max_log10|Z|"] > 0 for s in kr_tc)
    z_m1 = all(s["log2|Z|_at_z=-1"] is not None and s["log2|Z|_at_z=-1"] > 0 for s in kr_tc)
    rc.add("L2d finite-size finding: for every complete 3-layer class in KR proportions computed here the full-BD "
           "amplitude has |Z| > 1 somewhere inside the bilayer window, and at z = -1 (where the link amplitude vanishes "
           "identically) it is a non-zero integer", (grow and z_m1) if kr_tc else None, False,
           "classes %s; log2|Z|/M at z = -1: %s. Exact finite sums; no statement about large N."
           % (", ".join("%s/%s" % (s["class"], s["action"]) for s in kr_tc),
              ", ".join("%s (%s/%s)" % (fmt(s["log2|Z|/binary_choices_at_z=-1"], 4), s["class"], s["action"]) for s in kr_tc)),
           data={"summary": summ}, kind="numerical", claims=["C3-N1"])
    # (ii) direct sampling
    exact_lookup = {tuple(r["shape"]): r for r in exact if not r["dhar"]}
    samp_ok = True
    ncomp = 0
    worst_all = 0.0
    std_dev = []
    samp_rows = []
    p0_rows = []
    for r in sorted(krs, key=lambda x: (x["N"], x["shape"])):
        sh = tuple(r["shape"])
        ns = r["n_samples"]
        lo, hi = poisson_interval(r["zero_NJ_events"])
        entry = {"N": r["N"], "shape": list(sh), "kr_proportions": r["kr_proportions"], "n_samples": ns, "floor": r["floor"],
                 "zero_NJ_events": r["zero_NJ_events"], "P(N1=N2=N3=0)": r["P(N1=N2=N3=0)"],
                 "P(N1=N2=N3=0)_poisson_95%_interval": [lo / ns, hi / ns],
                 "mean_NJ": r["mean_NJ"], "sem_NJ": r["sem_NJ"], "expected_NJ_exact": r["expected_NJ_exact"],
                 "mean_diamonds": r["mean_diamonds"], "sem_diamonds": r["sem_diamonds"], "expected_diamonds_exact": r["expected_diamonds_exact"]}
        if sh in exact_lookup and exact_lookup[sh]["p0_exact"] is not None:
            p0 = exact_lookup[sh]["p0_exact"]
            entry["P(N1=N2=N3=0)_exact"] = float(p0)
            p0_rows.append({"shape": list(sh), "exact": float(p0), "events": r["zero_NJ_events"], "expected_events": float(p0) * ns,
                            "n_samples": ns, "consistent": abs(r["zero_NJ_events"] - float(p0) * ns) <= 4.0 * math.sqrt(float(p0) * ns) + 4.0})
        for a in ("BD4", "BD2", "LINK4"):
            rows = r["actions"][a]["rows"]
            entry[a] = [{"phase_per_link": x["phase_per_link"], "|mean|": x["|mean|"], "above_3x_floor": x["above_3x_floor"],
                         "link_prediction": x["link_prediction"]} for x in rows]
            entry[a + "_n_points_above_floor"] = sum(x["above_3x_floor"] for x in rows)
            entry[a + "_s_std"] = r["actions"][a]["s_std"]
            if sh in exact_lookup and a in exact_lookup[sh]["actions"]:
                dos = exact_lookup[sh]["actions"][a]["dos"]
                cnt = sum(dos.values())
                worst = 0.0
                for x in rows:
                    ze = eval_dos(dos, x["theta"]) / cnt
                    worst = max(worst, abs(complex(x["re"], x["im"]) - ze) * math.sqrt(ns))
                    ncomp += 1
                entry[a + "_max_dev_from_exact_in_units_of_1/sqrt(n)"] = worst
                worst_all = max(worst_all, worst)
                samp_ok &= worst < 5.0
                m1 = Fraction(sum(s * g for s, g in dos.items()), cnt)
                var = Fraction(sum(s * s * g for s, g in dos.items()), cnt) - m1 * m1
                sd = math.sqrt(float(var))
                std_dev.append({"shape": list(sh), "action": a, "sampled_std": r["actions"][a]["s_std"], "exact_std": sd,
                                "z": (r["actions"][a]["s_std"] - sd) / max(r["actions"][a]["s_std_err"], 1e-300)})
        samp_rows.append(entry)
    out["sampling"] = samp_rows
    rc.add("L2e direct sampling of the uniform 3-layer ensemble agrees with the exact class sum wherever the latter exists",
           samp_ok and ncomp > 0, True,
           "%d comparisons (shape x action x coupling): |mean - exact| < 5/sqrt(n) at every one; largest deviation %.2f/sqrt(n). "
           "The check fails if no comparison could be made." % (ncomp, worst_all),
           data={"rows": [{k: v for k, v in e.items() if k.endswith("1/sqrt(n)") or k in ("N", "shape", "n_samples")} for e in samp_rows
                          if any(k.endswith("1/sqrt(n)") for k in e)]},
           kind="numerical", claims=["C3-N1", "C3-N2"])
    rc.add("L2e' sampled standard deviation of s_int agrees with the exact standard deviation from the density of states",
           all(abs(x["z"]) < 5 for x in std_dev) if std_dev else None, False,
           "%d comparisons, largest |z| = %s (criterion 5 standard errors of the sampled std, normal-theory error)"
           % (len(std_dev), fmt(max([abs(x["z"]) for x in std_dev] or [0.0]))), data={"rows": std_dev}, kind="numerical",
           claims=["C3-N1"])
    rc.add("L2f direct sampling at larger N: number of the %d couplings at which |<exp(i beta S)>| exceeds 3x the noise "
           "floor n^(-1/2) (table)" % len(PHI_GRID), None, False,
           "a mean of n unit phasors has modulus of order n^(-1/2); nothing is claimed below 3 n^(-1/2). BD4 points above the "
           "floor by N: %s" % ", ".join("%d:%d" % (e["N"], e["BD4_n_points_above_floor"]) for e in samp_rows if e["kr_proportions"]),
           data={"rows": [{"N": e["N"], "shape": e["shape"], "n_samples": e["n_samples"], "floor": e["floor"],
                           "BD4_above_floor": e["BD4_n_points_above_floor"], "BD2_above_floor": e["BD2_n_points_above_floor"],
                           "zero_NJ_events": e["zero_NJ_events"], "P(N1=N2=N3=0)": e["P(N1=N2=N3=0)"],
                           "P(N1=N2=N3=0)_poisson_95%_interval": e["P(N1=N2=N3=0)_poisson_95%_interval"],
                           "P(N1=N2=N3=0)_exact": e.get("P(N1=N2=N3=0)_exact")} for e in samp_rows]},
           kind="table", claims=["C3-N2"])
    rc.add("L2f' the sampled number of orders with N1 = N2 = N3 = 0 is consistent with the exact probability",
           all(x["consistent"] for x in p0_rows) if p0_rows else None, False,
           "; ".join("%s: %d events, %s expected (exact P = %s)" % (tuple(x["shape"]), x["events"], fmt(x["expected_events"]), fmt(x["exact"]))
                     for x in p0_rows) + " (criterion |k - nP| <= 4 sqrt(nP) + 4)", data={"rows": p0_rows}, kind="numerical",
           claims=["C3-N2"])
    zs = []
    for e in samp_rows:
        for J in (1, 2, 3):
            if e["sem_NJ"][J] > 0:
                zs.append((e["mean_NJ"][J] - e["expected_NJ_exact"][J]) / e["sem_NJ"][J])
        if e["sem_diamonds"] > 0:
            zs.append((e["mean_diamonds"] - e["expected_diamonds_exact"]) / e["sem_diamonds"])
    rc.add("L2g' sampled means of N_1, N_2, N_3 and of the diamond count agree with the exact class averages of L2g",
           (max(abs(z) for z in zs) < 5.0) if zs else None, False,
           "%d comparisons with standard errors from the sample variance; largest |z| = %s (criterion 5)"
           % (len(zs), fmt(max([abs(z) for z in zs] or [0.0]))), kind="numerical", claims=["C3-N2", "C3-O4a"])
    # (iii) conditional evaluation
    cond_rows = []
    for r in sorted(conds, key=lambda x: x["N"]):
        for a in ("BD4", "BD2"):
            for x in r["actions"][a]:
                cond_rows.append({"N": r["N"], "shape": r["shape"], "n_samples": r["n_samples"], "action": a, **x})
    out["conditional"] = cond_rows
    # cross-validation of the conditional method against the exact class sums
    cvz = []
    for x in cond_rows:
        sh = tuple(x["shape"])
        if sh in exact_lookup and x["action"] in exact_lookup[sh]["actions"]:
            dos = exact_lookup[sh]["actions"][x["action"]]["dos"]
            ze = eval_dos(dos, x["theta"]) / sum(dos.values())
            dv = abs(complex(x["control_variate_Z/count_re"], x["control_variate_Z/count_im"]) - ze)
            cvz.append({"shape": list(sh), "action": x["action"], "phase_per_link": x["phase_per_link"],
                        "exact_|Z|/count": abs(ze), "control_variate_|Z|/count": x["control_variate_|Z|/count"],
                        "control_variate_err": x["control_variate_err"], "dev_in_err": dv / max(x["control_variate_err"], 1e-300),
                        "significant": x["control_variate_significant"]})
    rc.add("L2h' conditional (semi-analytic) estimator against the exact class sum where both exist",
           all(c["dev_in_err"] < 5.0 for c in cvz) if cvz else None, False,
           "%d comparisons (shape x action x coupling); largest deviation %s standard errors (criterion 5); %d of them are "
           "significant estimates (> 3 standard errors)" % (len(cvz), fmt(max([c["dev_in_err"] for c in cvz] or [0.0])),
                                                            sum(c["significant"] for c in cvz)),
           data={"rows": cvz}, kind="numerical", claims=["C3-N3"])
    sig = [x for x in cond_rows if x["control_variate_significant"]]
    pick = [x for x in cond_rows if abs(x["phase_per_link"] - 0.9) < 1e-9 or abs(x["phase_per_link"] - 2.3) < 1e-9]
    conv = {}
    for a in ("BD4", "BD2"):
        xs = sorted([x for x in cond_rows if x["action"] == a and abs(x["phase_per_link"] - 0.9) < 1e-9], key=lambda x: x["N"])
        conv[a] = {x["N"]: {"rate_gap": x["mean_ln|G|/n2"] - x["ln|cos(phi/2)|"], "rate_gap_sem": x["sem_ln|G|/n2"],
                            "rms_rel_dev_of_G^n1": x["rms_rel_dev_typical_G^n1_from_link"], "n_samples": x["n_samples"]} for x in xs}
    inside = {}
    for a in ("BD4", "BD2"):
        xs = sorted([x for x in cond_rows if x["action"] == a and abs(x["phase_per_link"] - 2.3) < 1e-9], key=lambda x: x["N"])
        inside[a] = {x["N"]: {"rate_gap": x["mean_ln|G|/n2"] - x["ln|cos(phi/2)|"], "rate_gap_sem": x["sem_ln|G|/n2"],
                              "log10_bound_mean|G|^n1": x["log10_bound_mean|G|^n1"], "log10_link_prediction": x["log10_link_prediction"]} for x in xs}
    out["conditional_summary"] = {"outside_window_phase_0.9": conv, "inside_window_phase_2.3": inside,
                                  "n_rows": len(cond_rows), "n_significant_control_variate": len(sig),
                                  "significant_rows": [{"N": x["N"], "action": x["action"], "phase_per_link": x["phase_per_link"]} for x in sig]}
    rms_min = min([v["rms_rel_dev_of_G^n1"] for a in conv for v in conv[a].values()] or [float("nan")])
    rms_txt = "; ".join("%s: %s" % (a, ", ".join("N=%d: %s" % (n, fmt(v["rms_rel_dev_of_G^n1"])) for n, v in conv[a].items())) for a in conv)
    gap_txt = "; ".join("%s: %s" % (a, ", ".join("N=%d: %s(%s)" % (n, fmt(v["rate_gap"]), fmt(v["rate_gap_sem"], 1)) for n, v in conv[a].items())) for a in conv)
    gap_in = "; ".join("%s: %s" % (a, ", ".join("N=%d: %s" % (n, fmt(v["rate_gap"])) for n, v in inside[a].items())) for a in inside)
    rc.add("L2h conditional evaluation (exact sum over E12 for sampled typical E23): table of the conditional rate "
           "ln|G|/n2, the link value ln|cos(phi/2)| and the control-variate estimate of |Z|/count", None, False,
           "GENERATED FROM THE DATA OF THIS RUN. Outside the window (phase 0.9): rate gap ln|G|/n2 - ln|cos| = %s; rms relative "
           "deviation of the conditional factor G^n1 from the link factor = %s (smallest value %s: a value >= 1 means NOT "
           "converged). Inside the window (phase 2.3) the rate gap is %s (positive = conditional factor larger than the "
           "link value). Control-variate estimates above 3 standard errors: %d of %d rows (%s). The sampled E23 are typical "
           "(dense); sparse E23 are not represented, so this is not the full class sum."
           % (gap_txt, rms_txt, fmt(rms_min), gap_in, len(sig), len(cond_rows),
              ", ".join("N=%d %s phase %s" % (x["N"], x["action"], fmt(x["phase_per_link"])) for x in sig[:12]) or "none"),
           data={"rows": [{k: x[k] for k in ("N", "action", "phase_per_link", "n_samples", "mean_ln|G|/n2", "sem_ln|G|/n2", "ln|cos(phi/2)|",
                                             "log10_bound_mean|G|^n1", "log10_link_prediction", "control_variate_|Z|/count",
                                             "control_variate_err", "control_variate_significant",
                                             "rms_rel_dev_typical_G^n1_from_link")} for x in pick]},
           kind="table", claims=["C3-N3", "C3-V2"])
    gaps = {a: [abs(v["rate_gap"]) for v in conv[a].values()] for a in conv}
    enough = all(len(g) >= 2 for g in gaps.values()) and len(gaps) > 0
    dec = all(g[-1] < g[0] for g in gaps.values()) if enough else None
    out["conditional_summary"]["rate_gap_decreases"] = dec
    out["conditional_summary"]["rms_min_outside"] = rms_min
    out["conditional_summary"]["converged_anywhere"] = bool(rms_min < 0.1) if rms_min == rms_min else None
    rc.add("L2i outside the window (phase 0.9) the |rate gap| between the typical conditional rate and the link value is "
           "smaller at the largest N than at the smallest N (BD4 and BD2)", dec, False,
           "criterion fixed by the builder before this audit. Rate gaps (standard error): %s. Whether the full conditional "
           "factor has converged is a separate question answered by the rms deviation in L2h: smallest value %s (converged "
           "would mean << 1)." % (gap_txt, fmt(rms_min)), data={"outside": conv}, kind="numerical", claims=["C3-N3"])
    # (iv) thin limit (proof P7); n2, n3 fixed, so the class entropy is LINEAR in N
    trows = [dict(x, n2=t["n2"], n3=t["n3"]) for t in thin for x in t["rows"]]
    inw = [x for x in trows if x["in_bilayer_window"]]
    obst = all(x["max|Phi|"] > 1.0 and x["leading_coefficient_abs"] > 1e-6 for x in inw) if inw else None
    conv_rows = []
    for x in trows:
        rel = [g for g in x["growth"] if g["reliable"]]
        if rel:
            g0, g = rel[0], rel[-1]
            cap_ = x["n2"] * x["n3"] * math.log(2.0)          # |Z| <= 2^(n2 n3) max|Phi|^n1 (sum of the multiplicities)
            conv_rows.append({"n2": x["n2"], "n3": x["n3"], "action": x["action"], "phase_per_link": x["phase_per_link"],
                              "n1_first": g0["n1"], "excess_first = ln|Z|/n1 - ln max|Phi|": g0["ln|Z|/n1"] - x["ln max|Phi|"],
                              "n1": g["n1"], "ln|Z|/n1": g["ln|Z|/n1"], "ln max|Phi|": x["ln max|Phi|"],
                              "excess = ln|Z|/n1 - ln max|Phi|": g["ln|Z|/n1"] - x["ln max|Phi|"],
                              "rigorous_upper_bound_on_excess = n2 n3 ln2 / n1": cap_ / g["n1"],
                              "bound_holds_at_every_n1": all(gg["ln|Z|/n1"] - x["ln max|Phi|"] <= cap_ / gg["n1"] + 1e-9 for gg in rel),
                              "max|Phi|/2^n2": x["max|Phi|/2^n2"]})
    out["thin_summary"] = {"rows": [{k: x[k] for k in ("n2", "n3", "action", "phase_per_link", "max|Phi|", "typical_link_value_|1+z|^n2",
                                                        "max|Phi|/2^n2", "leading_coefficient_abs", "in_bilayer_window")} for x in trows],
                           "convergence": conv_rows}
    ex_thin = [x for x in inw if x["action"] == "BD4" and abs(x["phase_per_link"] - 2.3) < 1e-9]
    rc.add("L2j thin limit of the complete 3-layer class (n1 -> infinity at fixed (n2, n3)): at every in-window coupling "
           "tested max|Phi| > 1 with a non-vanishing leading coefficient", obst, False,
           "%d in-window cases; BD4 at phase 2.3: max|Phi| = %s against the link value |1+z|^n2 = %s. Double-precision "
           "evaluation of exact integer histograms. NOTE: at fixed (n2, n3) the class has 2^(n1 n2 + n2 n3) members, entropy "
           "LINEAR in N; |Z|/count = O((max|Phi|/2^n2)^n1) with max|Phi|/2^n2 between %s and %s (decay unless the ratio is 1)."
           % (len(inw), ", ".join("%s (n2,n3)=(%d,%d)" % (fmt(x["max|Phi|"], 6), x["n2"], x["n3"]) for x in ex_thin),
              ", ".join(fmt(x["typical_link_value_|1+z|^n2"], 4) for x in ex_thin),
              fmt(min([x["max|Phi|/2^n2"] for x in inw] or [float("nan")])), fmt(max([x["max|Phi|/2^n2"] for x in inw] or [float("nan")]))),
           data={"rows": out["thin_summary"]["rows"]}, kind="numerical", claims=["C3-O3b"])
    ex_key = "excess = ln|Z|/n1 - ln max|Phi|"
    crit_thin = (all(c["bound_holds_at_every_n1"] for c in conv_rows)
                 and all(abs(c[ex_key]) <= abs(c["excess_first = ln|Z|/n1 - ln max|Phi|"]) + 1e-12 for c in conv_rows)) if conv_rows else None
    rc.add("L2j' approach to the limit of proof P7: ln|Z(n1)|/n1 - ln max|Phi| never exceeds the rigorous bound "
           "n2 n3 ln2 / n1 and is smaller in modulus at the largest reliably evaluated n1 than at the smallest",
           crit_thin, False,
           "%d cases (conditioning number < 1e8), largest n1 = %d, largest remaining excess %s (it decays like "
           "ln|C_lambda| / n1, so it is not small while n1 is small)"
           % (len(conv_rows), max([c["n1"] for c in conv_rows] or [0]), fmt(max([abs(c[ex_key]) for c in conv_rows] or [0.0]))),
           data={"rows": conv_rows}, kind="numerical", claims=["C3-O3b"])
    return out


# ----------------------------------------------------------------------------------------------
# L4  what interference does not do: dimension, stationary phase, real cost
# ----------------------------------------------------------------------------------------------
def sprinkle_order(rng, d: int, n: int) -> np.ndarray:
    """Causal order of n points drawn uniformly (fixed n, not Poisson) in the flat d-dimensional
    Alexandrov interval |t| + |x| <= 1, sorted by time.  Target geometry used as a TEST ENSEMBLE."""
    pts = np.zeros((0, d))
    while pts.shape[0] < n:
        cand = rng.uniform(-1.0, 1.0, size=(4 * n + 64, d))
        keep = np.abs(cand[:, 0]) + np.linalg.norm(cand[:, 1:], axis=1) <= 1.0
        pts = np.concatenate([pts, cand[keep]])
    pts = pts[:n]
    pts = pts[np.argsort(pts[:, 0])]
    t = pts[:, 0]
    dt = t[None, :] - t[:, None]
    dx2 = np.zeros((n, n))
    for k in range(1, d):
        dd = pts[None, :, k] - pts[:, None, k]
        np.multiply(dd, dd, out=dd)
        dx2 += dd
    tc = dt > 0
    np.multiply(dt, dt, out=dt)
    tc &= dt > dx2
    return tc


def sprinkle_task(args) -> dict:
    d, n, ns = args["d"], args["N"], args["n_samples"]
    rng = np.random.default_rng(args["seed"])
    acts = ("BD2", "BD3", "BD4")
    rec = {a: [] for a in acts}
    R, dia, deg, nj = [], [], [], []
    kernel_check = None
    for s in range(ns):
        tc = sprinkle_order(rng, d, n)
        ab, dd, dg = abund_diamonds_fast(tc)
        if s == 0 and args.get("check", False):
            kernel_check = (tuple(ab) == tuple(abundances(tc))) and ((dd, dg) == diamonds(tc))
        for a in acts:
            rec[a].append(s_int(a, n, ab))
        nj.append(list(ab[:4]))
        R.append(ab[4])
        dia.append(dd)
        deg.append(dg)
        del tc
    return {"kind": "sprinkle", "d": d, "N": n, "block": args.get("block", 0), "n_samples": ns, "s_int": rec, "R": R,
            "NJ": nj, "diamonds": dia, "max_link_degree": deg, "kernel_check": kernel_check}


def ordering_fraction_theory(d: int) -> float:
    """Myrheim-Meyer: probability that two points of a d-dimensional Minkowski interval are related
    (formula recalled, not sourced; d = 2 gives 1/2, d = 3 gives 8/35, d = 4 gives 1/10)."""
    return math.gamma(d + 1) * math.gamma(d / 2) / (2 * math.gamma(3 * d / 2))


def _stat(a: np.ndarray, which: str) -> float:
    return float(np.std(a, ddof=1)) if which == "std" else float(np.mean(a))


def boot_stat_se(a: np.ndarray, which: str, rng, B: int) -> float:
    n = len(a)
    return float(np.std([_stat(a[rng.integers(0, n, n)], which) for _ in range(B)], ddof=1))


def scaling_analysis(sizes: list, arrays: list, which: str, rng, B: int) -> dict:
    """Local log-log slopes between consecutive sizes and a least-squares 'effective exponent' over all sizes,
    each with a bootstrap standard error (independent resampling of every size, B resamples)."""
    vals = [_stat(a, which) for a in arrays]
    xs = np.log(np.array(sizes, dtype=np.float64))
    usable = all(v > 0 for v in vals) and len(sizes) >= 2
    out = {"statistic": which, "sizes": list(sizes), "values": vals, "n_samples": [int(len(a)) for a in arrays],
           "local_slopes": None, "effective_exponent": None, "bootstrap_resamples": B}
    if not usable:
        return out
    bs = np.empty((B, len(sizes)))
    for b in range(B):
        for i, a in enumerate(arrays):
            n = len(a)
            bs[b, i] = _stat(a[rng.integers(0, n, n)], which)
    good = (bs > 0).all(axis=1)
    lb = np.log(bs[good])
    lv = np.log(np.array(vals))
    loc = []
    for i in range(len(sizes) - 1):
        dx = xs[i + 1] - xs[i]
        sl = (lv[i + 1] - lv[i]) / dx
        se = float(np.std((lb[:, i + 1] - lb[:, i]) / dx, ddof=1)) if lb.shape[0] > 10 else None
        loc.append({"N_lo": sizes[i], "N_hi": sizes[i + 1], "slope": float(sl), "se": se})
    out["local_slopes"] = loc
    if len(sizes) >= 4:
        fit = float(np.polyfit(xs, lv, 1)[0])
        fse = float(np.std([np.polyfit(xs, row, 1)[0] for row in lb], ddof=1)) if lb.shape[0] > 10 else None
        ses = [l["se"] for l in loc]
        chi2 = None
        if all(s is not None and s > 0 for s in ses):
            w = np.array([1.0 / s ** 2 for s in ses])
            sl = np.array([l["slope"] for l in loc])
            wm = float((w * sl).sum() / w.sum())
            chi2 = float((w * (sl - wm) ** 2).sum())
        out["effective_exponent"] = {"fit": fit, "se": fse, "N_range": [sizes[0], sizes[-1]],
                                     "chi2_of_constant_local_slope": chi2, "dof": len(loc) - 1,
                                     "note": "least-squares slope of ln(statistic) against ln N over ALL sizes of this mode "
                                             "(no window selection); an effective exponent, not an asymptotic one"}
    return out


def slope_text(sc: dict) -> str:
    if not sc or not sc.get("local_slopes"):
        return "n/a"
    return ", ".join("%s(%s)" % (fmt(l["slope"], 3), fmt(l["se"], 1)) for l in sc["local_slopes"])


def l4_analyse(spr, krs, rc: Receipt) -> dict:
    print("\n[L4] dimension, stationary phase, real cost")
    out: dict = {}
    rng = np.random.default_rng([BASE_SEED, 5])
    B = 300
    acts = ("BD2", "BD3", "BD4")
    # merge the blocks of every (d, N)
    merged: dict = {}
    for r in sorted(spr, key=lambda r: (r["d"], r["N"], r["block"])):
        m = merged.setdefault((r["d"], r["N"]), {"s_int": {a: [] for a in acts}, "R": [], "NJ": [], "diamonds": [], "deg": [], "checks": []})
        for a in acts:
            m["s_int"][a].extend(r["s_int"][a])
        m["R"].extend(r["R"])
        m["NJ"].extend(r["NJ"])
        m["diamonds"].extend(r["diamonds"])
        m["deg"].extend(r["max_link_degree"])
        if r["kernel_check"] is not None:
            m["checks"].append(bool(r["kernel_check"]))
    dims = sorted({k[0] for k in merged})
    sizes = sorted({k[1] for k in merged})
    nbig = sizes[-1]
    kchecks = [c for m in merged.values() for c in m["checks"]]
    rc.add("L4-gate'' fast float32 interval / diamond kernel equals the float64 kernels on sprinklings",
           all(kchecks) and len(kchecks) > 0, True,
           "%d sprinklings (first sample of every (d, N) block with N <= 512): exact integer equality of (N0..N3, R), "
           "diamond count and maximal link degree" % len(kchecks), claims=["C3-N5", "C3-O4b"])
    caps = (4, 8, 16)
    table = []
    summ: dict = {}
    for (d, n), m in sorted(merged.items()):
        ns = len(m["R"])
        R = np.array(m["R"], dtype=np.float64)
        dia = np.array(m["diamonds"], dtype=np.float64)
        deg = np.array(m["deg"], dtype=np.float64)
        pairs = n * (n - 1) / 2
        row = {"d": d, "N": n, "n_samples": ns, "ordering_fraction_mean": float(R.mean() / pairs),
               "ordering_fraction_sem": float(R.std(ddof=1) / math.sqrt(ns) / pairs),
               "mean_NJ": np.array(m["NJ"], dtype=np.float64).mean(axis=0).tolist(),
               "diamonds_mean": float(dia.mean()), "diamonds_sem": float(dia.std(ddof=1) / math.sqrt(ns)),
               "max_link_degree_mean": float(deg.mean()), "max_link_degree_sem": float(deg.std(ddof=1) / math.sqrt(ns)),
               "max_link_degree_min": int(deg.min()),
               "fraction_with_max_link_degree_<=_kappa": {str(k): float((deg <= k).mean()) for k in caps}, "actions": {}}
        for a in acts:
            S = ACTIONS[a][1] * np.array(m["s_int"][a], dtype=np.float64)
            coh = {}
            for beta in (0.25, 1.0):
                mm = np.exp(1j * beta * S).mean()
                coh["beta=%g" % beta] = {"|mean|": float(abs(mm)), "floor": 1 / math.sqrt(ns), "above_3x_floor": bool(abs(mm) > 3 / math.sqrt(ns))}
            row["actions"][a] = {"S_mean": float(S.mean()), "S_mean_sem": float(S.std(ddof=1) / math.sqrt(ns)),
                                 "S_std": float(S.std(ddof=1)), "S_std_err_bootstrap": boot_stat_se(S, "std", rng, B),
                                 "S_mean/N": float(S.mean() / n), "coherence": coh}
        table.append(row)
        summ[(d, n)] = row
    out["sprinkling_table"] = table
    # gates on the sprinkling code
    of = []
    ok2 = True
    okmm = True
    for row in table:
        th = ordering_fraction_theory(row["d"])
        zsc = (row["ordering_fraction_mean"] - th) / max(row["ordering_fraction_sem"], 1e-12)
        of.append({"d": row["d"], "N": row["N"], "measured": row["ordering_fraction_mean"], "sem": row["ordering_fraction_sem"], "theory": th, "z": zsc})
        if row["d"] == 2:
            ok2 &= abs(zsc) < 5
        else:
            okmm &= abs(zsc) < 5
    of2 = [o for o in of if o["d"] == 2]
    rc.add("L4-gate sprinkling code: the ordering fraction of d = 2 sprinklings equals 1/2 at every N", ok2 and len(of2) > 0, True,
           "%d sizes, largest |z| = %.2f (gate 5 standard errors; statistical gate with false-alarm probability < 1e-5); "
           "at N = %d: %.4f +- %.4f" % (len(of2), max(abs(o["z"]) for o in of2), nbig,
                                        summ[(2, nbig)]["ordering_fraction_mean"], summ[(2, nbig)]["ordering_fraction_sem"]),
           data={"rows": of2}, kind="numerical", claims=["C3-N5"])
    ofo = [o for o in of if o["d"] != 2]
    rc.add("L4-gate' ordering fractions for d = 3, 4 agree with Gamma(d+1)Gamma(d/2)/(2 Gamma(3d/2)) = 8/35, 1/10",
           okmm if ofo else None, False, "%d (d, N) cases, largest |z| = %s (criterion 5); the formula is recalled, not sourced"
           % (len(ofo), fmt(max([abs(o["z"]) for o in ofo] or [0.0]))), data={"rows": ofo}, kind="numerical", claims=["C3-N5"])
    # independent construction for d = 2: in light-cone coordinates the Alexandrov interval is a square, so a d = 2
    # sprinkling is a random 2D order (intersection of two uniformly random linear orders)
    cand = [n for n in sizes if n <= 256 and (2, n) in merged]
    if cand:
        nref = cand[-1]
        m2 = merged[(2, nref)]
        nsr = len(m2["R"])
        rr = np.random.default_rng([BASE_SEED, 8, nref])
        ref = {k: [] for k in ("N0", "N1", "N2", "N3", "R", "diamonds", "max_link_degree")}
        idx = np.arange(nref)
        for _ in range(nsr):
            perm = rr.permutation(nref)
            tc2 = (idx[:, None] < idx[None, :]) & (perm[:, None] < perm[None, :])
            ab2, dd2, dg2 = abund_diamonds_fast(tc2)
            for k, v in zip(("N0", "N1", "N2", "N3", "R"), ab2):
                ref[k].append(v)
            ref["diamonds"].append(dd2)
            ref["max_link_degree"].append(dg2)
        nj2 = np.array(m2["NJ"], dtype=np.float64)
        mine = {"N0": nj2[:, 0], "N1": nj2[:, 1], "N2": nj2[:, 2], "N3": nj2[:, 3], "R": np.array(m2["R"], dtype=np.float64),
                "diamonds": np.array(m2["diamonds"], dtype=np.float64), "max_link_degree": np.array(m2["deg"], dtype=np.float64)}
        zrows = []
        for k in ref:
            a_, b_ = mine[k], np.array(ref[k], dtype=np.float64)
            se = math.hypot(a_.std(ddof=1) / math.sqrt(len(a_)), b_.std(ddof=1) / math.sqrt(len(b_)))
            zrows.append({"quantity": k, "sprinkling_mean": float(a_.mean()), "random_2D_order_mean": float(b_.mean()),
                          "z": float((a_.mean() - b_.mean()) / se) if se > 0 else 0.0})
        out["d2_sprinkling_vs_random_2D_orders"] = {"N": nref, "n_samples_each": nsr, "rows": zrows}
        rc.add("L4-gate-2D d = 2 sprinklings against an independent construction (random 2D orders = intersections of two "
               "random linear orders): means of N0..N3, relations, diamonds and maximal link degree agree",
               all(abs(z["z"]) < 5 for z in zrows), False,
               "N = %d, %d samples each; largest |z| = %s (criterion 5 standard errors)"
               % (nref, nsr, fmt(max(abs(z["z"]) for z in zrows))), data={"rows": zrows}, kind="numerical", claims=["C3-N5"])
    # spread of the actions: local slopes with bootstrap errors
    scal = {}
    for a in acts:
        for d in dims:
            arrs = [ACTIONS[a][1] * np.array(merged[(d, n)]["s_int"][a], dtype=np.float64) for n in sizes if (d, n) in merged]
            ss = [n for n in sizes if (d, n) in merged]
            scal["%s_on_d%d" % (a, d)] = scaling_analysis(ss, arrs, "std", rng, B)
    out["std_scaling"] = scal
    best = {}
    for a in acts:
        stds = {d: summ[(d, nbig)]["actions"][a]["S_std"] for d in dims}
        errs = {d: summ[(d, nbig)]["actions"][a]["S_std_err_bootstrap"] for d in dims}
        order = sorted(stds, key=stds.get)
        z = (stds[order[1]] - stds[order[0]]) / math.hypot(errs[order[0]], errs[order[1]]) if len(order) >= 2 else None
        best[a] = {"N": nbig, "S_std": stds, "S_std_err": errs, "dimension_with_smallest_std": order[0],
                   "z_smallest_vs_next": z, "own_dimension": ACTIONS[a][0],
                   "own_dimension_is_most_stationary": order[0] == ACTIONS[a][0]}
    out["stationarity"] = best
    min_bstd = min(0.25 * summ[(d, nbig)]["actions"][a]["S_std"] for a in acts for d in dims)
    rc.add("L4-i(a) spread of the unsmeared S^(d_action) over sprinklings of d = 2, 3, 4 (fixed N, flat Alexandrov "
           "interval): std(S), local log-log slopes with bootstrap errors (table)", None, False,
           "GENERATED FROM THE DATA OF THIS RUN. Local slopes of std(S) between consecutive sizes %s, value(standard error): "
           "BD4 on d=2: %s; on d=3: %s; on d=4: %s. Smallest beta*std(S) at beta = 0.25, N = %d over all actions and "
           "dimensions: %s. The slopes are effective finite-size values of a noisy unsmeared operator; they are not "
           "asymptotic exponents and no dimension-selection statement is drawn from them."
           % (sizes, slope_text(scal.get("BD4_on_d2")), slope_text(scal.get("BD4_on_d3")), slope_text(scal.get("BD4_on_d4")),
              nbig, fmt(min_bstd)),
           data={"std_scaling": scal}, kind="table", claims=["C3-N5"])
    sel = {a: best[a]["own_dimension_is_most_stationary"] for a in best}
    rc.add("L4-ii negative statement: the action S^(d) is NOT in every case most stationary (smallest std) on sprinklings "
           "of its own dimension d", not all(sel.values()), False,
           "criterion fixed by the builder: the check fails only if each of BD2, BD3, BD4 has its smallest std on its own "
           "dimension. N = %d: %s. This is absence of support for a stationary-phase selection of D; it is NOT a statement "
           "that some other dimension is selected (sprinkle-to-sprinkle noise of the unsmeared operator, sprinkling measure "
           "instead of the path-sum measure)."
           % (nbig, "; ".join("%s: std = %s, smallest on d=%d (z = %s against the next)"
                              % (a, ", ".join("d=%d %s(%s)" % (d, fmt(best[a]["S_std"][d], 4), fmt(best[a]["S_std_err"][d], 2)) for d in dims),
                                 best[a]["dimension_with_smallest_std"], fmt(best[a]["z_smallest_vs_next"])) for a in acts)),
           data={"stationarity": best}, kind="numerical", claims=["C3-N5"])
    coh = [{"action": a, "sprinkling_d": row["d"], "N": row["N"], "beta": bk, **row["actions"][a]["coherence"][bk]}
           for row in table for a in acts for bk in ("beta=0.25", "beta=1")]
    nabove = sum(c["above_3x_floor"] for c in coh)
    out["coherence"] = {"rows": coh, "n_above_3x_floor": nabove, "n_rows": len(coh)}
    rc.add("L4-i(b) |<exp(i beta S)>| over sprinklings at beta = 0.25 and 1 against the sampling floor (table)", None, False,
           "%d of %d (action, d, N, beta) entries exceed 3 n^(-1/2); nothing is claimed below that floor, i.e. the "
           "characteristic function of the sprinkled ensemble is only bounded by about 3 n^(-1/2) = %s at the largest N"
           % (nabove, len(coh), fmt(3 / math.sqrt(summ[(dims[0], nbig)]["n_samples"]))),
           data={"rows": [c for c in coh if c["N"] == nbig]}, kind="table", claims=["C3-N5", "C3-N6"])
    # spread on sprinklings against spread on 3-layer KR orders of the same N
    krstd = []
    for r in sorted(krs, key=lambda x: x["N"]):
        n = r["N"]
        if not r["kr_proportions"] or (4, n) not in summ:
            continue
        n1, n2, n3 = r["shape"]
        v = summ[(4, n)]["actions"]["BD4"]
        ks = ZETA4 * r["actions"]["BD4"]["s_std"]
        kse = ZETA4 * r["actions"]["BD4"]["s_std_err"]
        ratio = v["S_std"] / ks
        krstd.append({"N": n, "std_S_BD4_on_3-layer_KR_sampled": ks, "std_err": kse,
                      "std_link_part_exact = zeta4*sqrt(M)/2": ZETA4 * math.sqrt(n1 * n2 + n2 * n3) / 2,
                      "std_S_BD4_on_4D_sprinkling": v["S_std"], "std_err_sprinkling": v["S_std_err_bootstrap"],
                      "ratio_sprinkling/KR": ratio,
                      "ratio_err": ratio * math.hypot(v["S_std_err_bootstrap"] / v["S_std"], kse / ks),
                      "KR_class_characteristic_function_at_phase_2.3_log10 = M log10|cos(1.15)|":
                          (n1 * n2 + n2 * n3) * math.log10(abs(math.cos(1.15)))})
    out["spread_sprinkling_vs_KR"] = krstd
    rc.add("L4-ii(b) spread of the unsmeared S_BD^(4) across 4D flat sprinklings against the spread across 3-layer KR "
           "orders of the same N (table of standard deviations at beta = 1, l = l_p)", None, False,
           "ratio sprinkling/KR: %s. The standard deviation is the WRONG diagnostic in both directions: the KR link-action "
           "class has std = zeta4 sqrt(M)/2 of order N and nevertheless a characteristic function |cos(phi/2)|^M that is "
           "exponentially small in N^2; for the sprinklings only the second moment is measured, their characteristic "
           "function is below the sampling floor and unknown."
           % (", ".join("%s(%s) at N=%d" % (fmt(k["ratio_sprinkling/KR"]), fmt(k["ratio_err"], 1), k["N"]) for k in krstd) or "no common N"),
           data={"rows": krstd}, kind="table", claims=["C3-N6"])
    # real cost: M10 loop burden and capacity on sprinklings
    dsc = {}
    gsc = {}
    for d in dims:
        ss = [n for n in sizes if (d, n) in merged]
        dsc[d] = scaling_analysis(ss, [np.array(merged[(d, n)]["diamonds"], dtype=np.float64) for n in ss], "mean", rng, B)
        gsc[d] = scaling_analysis(ss, [np.array(merged[(d, n)]["deg"], dtype=np.float64) for n in ss], "mean", rng, B)
    dia_by_n = {n: {d: summ[(d, n)]["diamonds_mean"] for d in dims if (d, n) in summ} for n in sizes}
    order_by_n = {n: sorted(v, key=v.get) for n, v in dia_by_n.items()}
    n_4_gt_2 = [n for n in sizes if 4 in dia_by_n[n] and 2 in dia_by_n[n] and dia_by_n[n][4] > dia_by_n[n][2]]
    n_4_fewest = [n for n in sizes if order_by_n[n] and order_by_n[n][0] == 4]
    burden = []
    for r in sorted(krs, key=lambda x: x["N"]):
        if not r["kr_proportions"]:
            continue
        n = r["N"]
        n1, n2, n3 = r["shape"]
        burden.append({"class": "3-layer KR proportions", "N": n, "ln(count)": (n1 * n2 + n2 * n3) * math.log(2),
                       "mean_diamonds_sampled": r["mean_diamonds"], "mean_diamonds_exact": r["expected_diamonds_exact"],
                       "bilayer_equal_halves_ln(count)": (n // 2) * (n - n // 2) * math.log(2), "bilayer_diamonds": 0})
    out["burden"] = {"kr": burden, "sprinkling_diamonds_scaling": dsc, "sprinkling_max_link_degree_scaling": gsc,
                     "diamonds_mean_by_N_and_d": dia_by_n, "dimension_order_by_diamond_count (fewest first)": order_by_n,
                     "sizes_where_d4_exceeds_d2": n_4_gt_2, "sizes_where_d4_has_fewest": n_4_fewest}
    enough = len(sizes) >= 4
    if enough and 4 in dims and 2 in dims:
        a4, a2 = summ[(4, nbig)], summ[(2, nbig)]
        zz = (a4["diamonds_mean"] - a2["diamonds_mean"]) / math.hypot(a4["diamonds_sem"], a2["diamonds_sem"])
        crit = zz > 5
    else:
        zz = None
        crit = None
    rc.add("L4-iii(e) negative statement: at the largest N of this run the M10 diamond count of d = 4 flat sprinklings is "
           "not the smallest among d = 2, 3, 4 (it exceeds the d = 2 count by more than 5 standard errors)", crit, False,
           "GENERATED FROM THE DATA OF THIS RUN (pass criterion only with >= 4 sizes; this mode has %d). Mean diamond counts "
           "at N = %d: %s (z = %s for d=4 against d=2). d = 4 exceeds d = 2 at N in %s; d = 4 has the FEWEST diamonds at N in "
           "%s. Local slopes, value(standard error): d=2: %s; d=3: %s; d=4: %s. They drift with N, so no power law and no "
           "asymptotic statement is claimed. Diamonds are counted on the Hasse graph with the program's definition "
           "(sum over pairs of C(#2-link paths, 2)); with undirected cycles of the link graph a bilayer order would "
           "carry Theta(N^4) loops."
           % (len(sizes), nbig, ", ".join("d=%d: %s" % (d, fmt(dia_by_n[nbig][d], 4)) for d in dims), fmt(zz), n_4_gt_2, n_4_fewest,
              slope_text(dsc.get(2)), slope_text(dsc.get(3)), slope_text(dsc.get(4))),
           data={"scaling": dsc, "diamonds_mean_by_N_and_d": dia_by_n}, kind="numerical", claims=["C3-O4b"])
    if enough:
        zdeg = {}
        for d in dims:
            lo, hi = summ[(d, sizes[0])], summ[(d, nbig)]
            zdeg[d] = (hi["max_link_degree_mean"] - lo["max_link_degree_mean"]) / math.hypot(hi["max_link_degree_sem"], lo["max_link_degree_sem"])
        gcrit = all(z > 5 for z in zdeg.values())
    else:
        zdeg = None
        gcrit = None
    capx = {"d=%d" % d: {str(n): summ[(d, n)]["fraction_with_max_link_degree_<=_kappa"] for n in sizes if (d, n) in summ} for d in dims}
    out["cap_exclusion"] = capx
    rc.add("L4-iii(f) the maximal link degree of flat sprinklings is larger at the largest N than at the smallest N for "
           "d = 2, 3, 4 (more than 5 standard errors each)", gcrit, False,
           "GENERATED FROM THE DATA OF THIS RUN (pass criterion only with >= 4 sizes). Mean maximal link degree at N = %d: %s; "
           "fraction of the sampled sprinklings at N = %d that satisfy a cap of kappa = 8 links per element: %s. Local slopes, "
           "value(standard error): d=2: %s; d=3: %s; d=4: %s (effective values; the d = 2 slope is small and compatible with "
           "logarithmic growth)."
           % (nbig, ", ".join("d=%d: %s" % (d, fmt(summ[(d, nbig)]["max_link_degree_mean"], 4)) for d in dims), nbig,
              ", ".join("d=%d: %s" % (d, fmt(summ[(d, nbig)]["fraction_with_max_link_degree_<=_kappa"]["8"])) for d in dims),
              slope_text(gsc.get(2)), slope_text(gsc.get(3)), slope_text(gsc.get(4))),
           data={"scaling": gsc, "cap_exclusion": capx, "z_largest_vs_smallest_N": zdeg}, kind="numerical", claims=["C3-N7"])
    out["min_beta0.25_std_at_N_max"] = min_bstd
    out["sizes"] = sizes
    out["dims"] = dims
    out["N_max"] = nbig
    out["n_samples_at_N_max"] = {d: summ[(d, nbig)]["n_samples"] for d in dims}
    return out


# ----------------------------------------------------------------------------------------------
# claims registry (final wording; every number is taken from the results of THIS run)
# ----------------------------------------------------------------------------------------------
GRADES = ("THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN")

LITERATURE = {
    "how_read": "By the independent verifier: arXiv:1709.00064 (pp. 4-9) and arXiv:2009.07623 (pp. 7-13) as PDF page images; "
                "arXiv:2209.00327, 2405.14059, 1305.2588 and 1001.2725 through a summarising fetch tool; arXiv:2311.18238 and "
                "1504.05902 at abstract level. During the repair arXiv:2009.07623 pp. 7-13 were read again as page images "
                "(Sec. 3.1 with eqs (3.3), (3.6)-(3.8), Secs 3.3-3.4, conclusions) and the statements below were confirmed; "
                "the other papers were not re-read. Everything below is PARAPHRASE with equation numbers; the only verbatim "
                "phrase used in the claims is the five-word phrase of arXiv:2009.07623 Sec. 3.1 cited in C3-R1b.",
    "arXiv:1709.00064 (Loomis-Carlip)": {
        "eq (4.7)": "two-level orders: Z = e^{i mu n} int_0^{1/2} dp exp(i mu lambda0 p n^2/2 + h(2p) n^2/4 + o(n^2)); "
                    "beta' := -mu lambda0/2 > 0; the discrete linking fraction p is treated as continuous",
        "eq (4.14)": "SUFFICIENT condition for exponential suppression at large volume: tan(-mu lambda0/2) > 0 and "
                     "|cos(mu lambda0/2)| < 1/2",
        "eq (4.15)": "rigorous version: tan(-mu lambda0/2) > (27/4 e^{-1/2} - 1)^{1/2} = 1.759...; the appendix says it is not "
                     "known whether this bound is sharp",
        "tan < 0": "for tan(beta') < 0 the contour is deformed into the upper half plane and the remaining pieces are stated "
                   "not to be suppressed"},
    "arXiv:2009.07623 (Mathur-Singh-Surya)": {
        "sec 3.1 (review of the bilayer results)": "count (3.3): C(n^2/4, p n^2), the fixed equal-partition labelled class; (3.6): "
                                                   "continuum integral over the linking fraction; (3.7): for the BDG action "
                                                   "(mu lambda0 < 0) suppression when tan(mu lambda0/2) < -1.759; (3.8): for the "
                                                   "link action with mu lambda0 > 0 suppression when tan(mu lambda0/2) > 1.759; "
                                                   "then, with mu lambda0 = -(l/l_p)^(d-2) beta_d C_1^(d), the remark that d = 2 "
                                                   "has mu lambda0 = -4 and 'hence there is no suppression', and that d = 4 is "
                                                   "suppressed for l above about 1.452 l_p",
        "secs 3.2-3.3": "(3.11) |P*| = C(Nmax, N0) and (3.13) the corresponding integral; with the LINK action k-layer orders "
                        "including all KR orders are suppressed for mu lambda0 satisfying (3.7), (3.8), at leading order in n^2",
        "sec 3.4": "KR + dust orders (a typical KR order on chi n elements plus an antichain) with a FIXED number of links "
                   "(chi n)^2/8, so the link action is constant on each T_chi and ln|T_chi| = (chi n)^2 ln2/4 + ...; the "
                   "restricted sum (3.26) diverges with n for every value of the parameters, i.e. this subset is not suppressed",
        "conclusions": "no parameter range suppresses the KR + dust subset; numerical evidence that <N_j/N_0> -> 0 for typical "
                       "KR orders suggests that the BDG action can be replaced there by the link action; it remains to be "
                       "explained why causal sets that approximate spacetimes of other dimensions are suppressed"},
    "arXiv:2209.00327 (Carlip-Carlip-Surya)": "states that the suppression of KR orders holds for the full Benincasa-Dowker "
                                              "action; eq (3.3) writes the condition as tan(beta_d/2 (l/l_p)^(d-2)) > 1.759; "
                                              "the conclusion notes that the dimension 4 is assumed in the action and that a "
                                              "derivation of the action from first principles is what is needed",
    "arXiv:2311.18238 (Carlip-Carlip-Surya)": "abstract: for a typical K-layered causal set, in any dimension, the action reduces "
                                              "to the link action at leading order in n",
    "arXiv:2405.14059 (Carlip, review)": "the suppression is said to depend only weakly on the details of the action, including "
                                         "the dimension d; a first-principles derivation of the BDG action is stated to be "
                                         "unknown; eq (3.4): Z ~ e^{-b n^2}",
    "arXiv:1504.05902 (Henson-Rideout-Sorkin-Surya)": "abstract: the asymptotic (KR) regime sets in around n = 40 and is still "
                                                      "in progress at n = 85",
    "arXiv:1305.2588 (Dowker-Glaser)": "eq (41), Tables 1-2: the coefficients used here; the fluctuations of the unsmeared "
                                       "operator on sprinklings are described as very large (motivation for the smeared action)",
    "arXiv:1001.2725 (Benincasa-Dowker)": "eq (13): S/hbar = N - 2N_1 + 4N_2 - 2N_3 in d = 2, eq (14) for d = 4; the fluctuations "
                                          "are said to grow with N rather than die away",
}


def _g(d, *keys, default=None):
    for k in keys:
        if isinstance(d, dict) and k in d:
            d = d[k]
        elif isinstance(d, (list, tuple)) and isinstance(k, int) and -len(d) <= k < len(d):
            d = d[k]
        else:
            return default
    return d


def zstr(pair) -> str:
    """Exact Gaussian integer [re, im] (strings) as text."""
    re_, im_ = pair
    if im_ == "0":
        return re_
    if re_ == "0":
        return "%s i" % im_
    return "%s + (%s) i" % (re_, im_)


def build_claims(R: dict, mode: str) -> list:
    C: list = []

    def add(cid, grade, statement, scope, evidence, keys):
        require(grade in GRADES, "bad grade %s" % grade)
        C.append({"id": cid, "statement": " ".join(statement.split()), "grade": grade, "scope": " ".join(scope.split()),
                  "evidence": " ".join(evidence.split()), "receipt_keys": list(keys)})

    l1, all2, integ = R["l1"], R["l1_all_two_level"], R["l1_integral"]
    l2, l3, l4 = R["l2"], R["l3"], R["l4"]
    flat, blk, cap = R["flat_families"], R["block_families"], R["capacity"]
    win = {t["action"]: t for t in l1["windows"]}
    d2 = l1["d2"]
    big = l1["exact_large_N"][-1]
    nen = max(r["orders"] for r in l1["enumeration"])

    # ---------------- two-level orders ----------------
    add("C3-T1", "THEOREM",
        "Bilayer factorisation (proof P1). For a labelled bilayer class with fixed layers (n1, n2) every relation is a link "
        "and N_1 = N_2 = N_3 = 0, so the density of states in N_0 is C(n1 n2, N_0) and, for any action S = a N - b N_0 + "
        "(terms in N_{J>0}), sum_E exp(i beta S) = e^{i beta a N}(1 + e^{-i beta b})^{n1 n2}. Hence |Z| = |2 cos(beta b/2)|^{n1 n2} "
        "and |Z|/count = |cos(beta b/2)|^{n1 n2}; with the Boltzmann weight exp(-beta S): e^{-beta a N}(1 + e^{beta b})^{n1 n2}. "
        "The exp(c N^2) growth of this class is absent if and only if |cos(beta b/2)| <= 1/2; the criterion is even and "
        "2pi-periodic in the phase per link phi = beta b. Phase per link at beta = 1 (l = l_p): %s (d = 2, Dowker-Glaser "
        "normalisation), %s (d = 2, Benincasa-Dowker eq. (13) normalisation), %s (d = 3), %s (d = 4). Relative suppression "
        "is not absolute suppression: at z = (3-4i)/5 one has |Z|/count = (4/5)^{M/2} but |Z| = (16/5)^{M/2}, i.e. 10^%s "
        "against 10^+%s at N = %d."
        % (fmt(win["BD2"]["phase_per_link_at_beta_1"], 5), fmt(win["BD2n13"]["phase_per_link_at_beta_1"], 5),
           fmt(win["BD3"]["phase_per_link_at_beta_1"], 4), fmt(win["BD4"]["phase_per_link_at_beta_1"], 5),
           fmt(big["log10(|Z|/count)"], 4), fmt(big["log10|Z|"], 5), big["N"]),
        "exact, every n1, n2, every beta; fixed layer assignment (labelled class)",
        "Proof P1. Hard exact checks: exhaustive enumeration of %d shapes (up to %d orders) through the generic interval "
        "kernel (L1a); closed forms for BD2 (both normalisations), BD3, BD4, Lorentzian and Euclidean (L1a'); exact "
        "Gaussian-rational evaluation up to N = %d (L1b); window edges from the enumerated sums (L1c); enumeration of all "
        "labelled height <= 2 posets (L3b)." % (len(l1["enumeration"]), nen, big["N"]),
        ["checks: L1a", "checks: L1a'", "checks: L1b", "checks: L1c", "checks: L3b", "results.l1"])
    add("C3-T2", "THEOREM",
        "Sum over ALL labelled two-level orders (all bipartitions; proof P3): Z_N = e^{i a N} sum_k C(N,k) [(1+z)^{N-k} - 1]^k, "
        "z = e^{-i phi}. (i) If |1+z| <= 1 then |Z_N| <= 3^N. (ii) If |1+z| > 1 then Z_N / (C(N,[N/2]) (1+z)^{[N/2][(N+1)/2]}) "
        "tends to a non-zero theta constant, so ln|Z_N| = (N^2/4) ln|1+z| + O(N). Hence the exp(c N^2) growth of the sum over "
        "all labelled two-level orders is absent if and only if |cos(phi/2)| <= 1/2, i.e. tan^2(phi/2) >= 3: no stricter "
        "threshold and no sign condition.",
        "exact, every N; labelled posets of height <= 2",
        "Proof P3 (the 'only if' half, P3(ii), was added in the repair; the verifier had found it supported at one coupling "
        "only). Hard exact checks: the formula's integer density of states equals the exhaustive enumeration for N = 1..%d "
        "(L3b); the bound holds in every evaluation up to N = %d (L1e). Numerical support of P3(ii): the normalised sum "
        "approaches the theta constant with relative deviation %s (L1e')."
        % (l3["N_max"], max(r["N"] for r in all2["rows"]),
           ", ".join("%s at N=%d" % (fmt(t["rel_dev"], 2), t["N"]) for t in all2["theta_rows"][:4])),
        ["checks: L1e", "checks: L1e'", "checks: L3b", "results.l1_all_two_level"])
    add("C3-N0", "NUMERICAL",
        "Inside the window the sum over all labelled two-level orders is bounded by 3^N (C3-T2) but it is not small: at "
        "N = %d, ln|Z|/N = %s. So the literature estimate Z ~ e^{-b n^2} (arXiv:1709.00064, 2405.14059) is a statement at "
        "leading order in n^2, to be read as absence of e^{+c n^2} growth; the exact labelled sum grows exponentially in N at "
        "every size computed."
        % (all2["N_max"], "; ".join("%s (%s)" % (fmt(r["ln|Z|/N"], 4), r["case"]) for r in all2["inside_rows"])),
        "N <= %d, three in-window couplings; exact formula evaluated with adaptive multiprecision" % all2["N_max"],
        "L1e'' (soft check, computed); the dominant terms are thin orders such as two minimal elements below N-2 others.",
        ["checks: L1e''", "results.l1_all_two_level.inside_rows"])
    add("C3-R1a", "THEOREM",
        "No sign condition in the exact sum (proof P2). For every class of two-level orders |Z| is an even and 2pi-periodic "
        "function of the phase per link phi = beta b; in the variable beta' = phi/2 = -mu lambda_0/2 of arXiv:1709.00064 "
        "this reads |Z(beta')| = |Z(pi - beta')|, a map that reverses the sign of tan(beta') and keeps |cos(beta')|. A "
        "condition on the sign of tan(beta') therefore cannot be a property of the exact sum. Loomis and Carlip state "
        "(4.14) [tan(-mu lambda_0/2) > 0 and |cos| < 1/2] and (4.15) [tan > 1.759] as SUFFICIENT conditions for the "
        "suppression of two-level orders, and both remain true. What does not follow is the converse inference, from "
        "tan(beta') < 0 to absence of suppression.",
        "exact; any class of posets of height <= 2 with real multiplicities and integer N_0",
        "Proof P2. Hard check L1d-sym: |Z(phi)| = |Z(-phi)| = |Z(phi + 2pi)| = |Z(2pi - phi)| on the enumerated bilayer "
        "densities of states and on the exact density of states of all labelled two-level orders (max deviation %s of "
        "the class size)." % fmt(_g(l1, "sym_max_dev"), 2),
        ["checks: L1d-sym", "results.l1.d2"])
    add("C3-R1b", "REFUTED_OR_OBSTRUCTION",
        "The inference from tan(-mu lambda_0/2) < 0 to absence of suppression is false at the one place where it is drawn "
        "explicitly, and only in the normalisation used there. One sentence in the review subsection 3.1 of "
        "arXiv:2009.07623 (after their eq. (3.8)) notes that d = 2 has mu lambda_0 = -4 and concludes 'hence there is no "
        "suppression'; the class counted there, eq. (3.3), is the fixed equal-partition labelled class. With that value "
        "(Dowker-Glaser normalisation of the d = 2 action, phase per link 4) the exact sum of this class is "
        "|Z| = |2 cos 2|^{n1 n2} = %s^{n1 n2} (10^%s at n1 = n2 = 100): it is suppressed. The point beta' = 2 (tan = %s) is "
        "the mirror image of pi - 2, where tan = %s > 1.759, inside the published sufficient window; equivalently, the exact "
        "sum being 2pi-periodic in mu lambda_0, the coupling mu lambda_0 = -4 is the same as 2pi - 4 = %s, where the condition "
        "(3.8) of the same paper (stated for positive mu lambda_0) holds. The d = 2 answer depends on the normalisation of "
        "the dimensionless d = 2 action: with Benincasa-Dowker eq. (13), S/hbar = N - 2N_1 + 4N_2 - 2N_3 (phase per link 2), "
        "|2 cos 1| = %s > 1 and the class is genuinely NOT suppressed. This corrects one inference in a review remark; it "
        "does not affect the sufficient conditions of arXiv:1709.00064 nor the results of arXiv:2009.07623."
        % (fmt(d2["|2cos(2)| (Dowker-Glaser, mu*lambda0 = -4)"], 4), fmt(d2["log10|Z|_at_n1=n2=100_DG"], 4),
           fmt(d2["tan(2)"], 4), fmt(d2["tan(pi-2)"], 4), fmt(2 * math.pi - 4.0, 4), fmt(d2["|2cos(1)| (Benincasa-Dowker eq 13)"], 4)),
        "exact; labelled fixed-partition bilayer class, d = 2 action; refuted at mu lambda_0 = -4 (Dowker-Glaser "
        "normalisation) only",
        "C3-T1 and C3-R1a. Hard check L1d: for every enumerated shape |Z| equals |2cos2|^M < 1 (Dowker-Glaser) and "
        "|2cos1|^M > 1 (Benincasa-Dowker eq. (13)). The sentence, eqs (3.3), (3.7), (3.8) of arXiv:2009.07623 were read "
        "from the page images by the verifier and again in the repair.",
        ["checks: L1d", "results.l1.d2", "literature"])
    lap = integ.get("laplace_rel_dev_beta0.6") or []
    mir = integ.get("mirror_log10(M|I|/|S|)") or {}
    rmi = integ.get("in_window_M|I|_range") or [None, None]
    rsx = integ.get("in_window_log10|S|_range") or [None, None]
    add("C3-R1c", "NUMERICAL",
        "Where the sign condition comes from (computed, not inferred). The continuum integral I(beta') = int_0^1 "
        "exp(M(h(x) - 2 i beta' x)) dx of arXiv:1709.00064 eq. (4.7), which replaces the sum over the integer N_0, is not "
        "periodic in beta'. At beta' = 0.6 (tan > 0, |2cos| > 1) M I reproduces the exact sum up to the Laplace prefactor "
        "(relative deviation %s for M = %s). At the mirror point pi - 0.6, where the exact sum has the same modulus, M|I| is smaller "
        "than the sum by the factor 10^x with x = %s: for beta' in (pi/2, pi) the integral is not an approximation of the sum. Inside "
        "the window (beta' = 2, pi-2, 1.2, pi-1.2) the exact sum is exponentially small (10^%s to 10^%s) while M|I| stays "
        "between %s and %s for BOTH signs of tan(beta'): the integral is neither large for tan < 0 nor exponentially small "
        "for tan > 0. The published remark that the case tan < 0 is not suppressed concerns the pieces of a deformed "
        "contour, not the value of the integral. The dependence of I on M was not determined (M|I| stays below 1 but is not "
        "constant in M; the verifier reads the integral as end-point dominated, of order 1/M)."
        % (", ".join(fmt(v, 2) for v in lap), ", ".join(str(m) for m in integ.get("M_values") or []),
           ", ".join("%s (M = %s)" % (fmt(v, 3), m) for m, v in mir.items()),
           fmt(rsx[0], 3), fmt(rsx[1], 3), fmt(rmi[0], 2), fmt(rmi[1], 2)),
        "M in %s (M = n^2/4), six couplings; two independent quadratures agreeing to better than 1e-4" % (integ.get("M_values"),),
        "L1-int-a (hard: quadratures agree, direct sum equals the closed form), L1-int-b, L1-int-c, L1-int-d (soft, "
        "computed). Ported from the verifier's v_integral.py.",
        ["checks: L1-int-a", "checks: L1-int-b", "checks: L1-int-c", "checks: L1-int-d", "results.l1_integral"])

    # ---------------- three-layer orders ----------------
    summ = l2["exact_summary"]
    kr_bd4 = [s for s in summ if s["kr_proportions"] and "dhar" not in s["class"] and s["action"] == "BD4"]
    near = [s for s in summ if not s["kr_proportions"] and "dhar" not in s["class"]]
    dh = [s for s in summ if "dhar" in s["class"]]
    link_shapes = [k for k, v in l2["exact"].items() if "LINK4" in v]
    add("C3-T3", "THEOREM",
        "With the LINK action, a k-layer class with fixed layers and an arbitrary set E of relations between CONSECUTIVE "
        "layers (order = transitive closure) has density of states exactly C(M, N_0), M = sum_i n_i n_{i+1}: Z_link = "
        "e^{i theta N}(1+z)^M with no o(n^2) correction (proof P4). This is the exact form of the leading-order saddle "
        "result (3.11)-(3.13) of arXiv:2009.07623. It holds for the transitive-closure ensemble, not for the Dhar variant "
        "in which all bottom-top pairs are related.",
        "exact, every k and every layer sizes; link action only",
        "Proof P4. Hard exact checks: the type-composition density of states equals brute-force closure enumeration on "
        "small shapes, 4 actions, 2 variants (L2a); order-reversal symmetry (L2a''); the LINK4 density of states of the "
        "complete classes %s is exactly binomial (L2b)." % ", ".join(link_shapes),
        ["checks: L2a", "checks: L2a''", "checks: L2b"])
    if kr_bd4:
        s = kr_bd4[-1]
        n1_txt = ("For %s, BD4, over the %d couplings tested, log10(|Z|/count) lies between %s and %s, while the link-action "
                  "value falls from 10^%s to 10^%s (and to 0 at z = -1); inside the bilayer window |Z_BD|/|Z_link| is "
                  "between 10^%s and 10^%s and the largest |Z| there is 10^%s."
                  % (s["class"], len(PHI_GRID), fmt(s["log10(|Z|/count)_min_max_over_couplings"][0], 3),
                     fmt(s["log10(|Z|/count)_min_max_over_couplings"][1], 3),
                     fmt(s["log10(|Z_link|/count)_min_max_over_couplings_excl_3.1416"][1], 3),
                     fmt(s["log10(|Z_link|/count)_min_max_over_couplings_excl_3.1416"][0], 3),
                     fmt(_g(s, "inside_window_log10(|Z|/|Z_link|)_min_max", 0), 3), fmt(_g(s, "inside_window_log10(|Z|/|Z_link|)_min_max", 1), 3),
                     fmt(s["inside_window_max_log10|Z|"], 3)))
    else:
        n1_txt = ""
    seq = [s["log2|Z|/binary_choices_at_z=-1"] for s in kr_bd4]
    if len(seq) >= 2 and all(v is not None for v in seq):
        trend_txt = ("In KR proportions log2|Z|/M at z = -1 increases with N at these sizes."
                     if all(seq[i + 1] > seq[i] for i in range(len(seq) - 1)) else
                     "In KR proportions log2|Z|/M at z = -1 is not monotonic in N at these sizes.")
    else:
        trend_txt = ""
    add("C3-N1", "NUMERICAL",
        "Complete three-layer classes with the FULL Benincasa-Dowker actions, exact at finite size (KR proportions "
        "N = %s): the amplitude does not follow the link-action value. %s At z = -1 the link amplitude vanishes identically "
        "while Z_BD4 is the non-zero integer %s, i.e. log2|Z|/M = %s. %s %s%s Nothing is implied for large N."
        % (", ".join(str(s["N"]) for s in kr_bd4), n1_txt,
           ", ".join("%s (N = %d)" % (s["Z_at_z=-1_exact"][0], s["N"]) for s in kr_bd4),
           ", ".join(fmt(s["log2|Z|/binary_choices_at_z=-1"], 4) for s in kr_bd4), trend_txt,
           ("Near-KR classes that are not in KR proportions: %s. " % "; ".join(
               "%s %s: Z(z=-1) = %s, log2|Z|/M = %s" % (s["class"], s["action"], zstr(s["Z_at_z=-1_exact"]),
                                                     fmt(s["log2|Z|/binary_choices_at_z=-1"], 4)) for s in near)) if near else "",
           ("Dhar variant (all bottom-top pairs related): %s." % "; ".join(
               "%s %s: log2|Z|/M = %s" % (s["class"], s["action"], fmt(s["log2|Z|/binary_choices_at_z=-1"], 4)) for s in dh)) if dh else ""),
        "finite classes with fixed layers (largest: %s, 2^%d orders); transitive-closure ensemble unless stated"
        % (summ[-1]["class"] if summ else "n/a", max([s["binary_choices"] for s in summ] or [0])),
        "Exact integer density of states of the complete class (no sampling), multiprecision evaluation. Hard checks: "
        "L2a, L2a'' (algorithm against brute force and order reversal), L2b' (exact first moment of every density of "
        "states), L2c (integers at z = -1 equal the verifier's independent values), L2c' (precision gate), L2e (direct "
        "sampling agrees). Soft: L2d, L2e'.",
        ["checks: L2a", "checks: L2b'", "checks: L2c", "checks: L2c'", "checks: L2d", "checks: L2e", "results.l2.exact",
         "results.l2.exact_summary"])
    samp = [e for e in l2["sampling"] if e["kr_proportions"]]
    big_s = [e for e in samp if e["N"] >= 24]
    p0x = [e for e in l2["sampling"] if e.get("P(N1=N2=N3=0)_exact") is not None]
    p0s = [e for e in samp if e["N"] in (64, 96, 128)]
    add("C3-N2", "NUMERICAL",
        "Sampling noise floor. A mean of n unit phasors has modulus of order n^{-1/2}; for N >= 24 direct sampling of the "
        "uniform 3-layer ensemble is below 3 n^{-1/2} at %d of the %d (N, coupling) points for BD4, so the suppression "
        "cannot be measured by sampling, only bounded. The terms N_{J>0} are not negligible until N of order 100: "
        "P(N_1 = N_2 = N_3 = 0) = %s (exact)%s. E[N_J] = n1 n3 C(n2,J)(1/4)^J(3/4)^{n2-J} exactly."
        % (sum(len(PHI_GRID) - e["BD4_n_points_above_floor"] for e in big_s), len(PHI_GRID) * len(big_s),
           ", ".join("%s at %s" % (fmt(e["P(N1=N2=N3=0)_exact"], 4), tuple(e["shape"])) for e in p0x),
           ("; sampled: " + ", ".join("%s [%s, %s] at N = %d (%d events in %d)"
                                      % (fmt(e["P(N1=N2=N3=0)"], 3), fmt(e["P(N1=N2=N3=0)_poisson_95%_interval"][0], 3),
                                         fmt(e["P(N1=N2=N3=0)_poisson_95%_interval"][1], 3), e["N"], e["zero_NJ_events"], e["n_samples"])
                                      for e in p0s)) if p0s else ""),
        "uniform 3-layer ensemble with fixed layers, N = %s; i.i.d. samples (%s per size)"
        % ([e["N"] for e in samp], [e["n_samples"] for e in samp]),
        "L2f (table), L2f' (sampled event counts consistent with the exact probability), L2g (exact class averages, "
        "exhaustive on small shapes, proof P10), L2g' (sampled means agree within their standard errors).",
        ["checks: L2f", "checks: L2f'", "checks: L2g", "checks: L2g'", "results.l2.sampling"])
    cs = l2["conditional_summary"]
    co = cs["outside_window_phase_0.9"]
    ci = cs["inside_window_phase_2.3"]
    rmin = cs["rms_min_outside"]
    notconv = (rmin == rmin) and rmin >= 0.5
    gin = [v["rate_gap"] for a in ci for v in ci[a].values()]
    add("C3-N3", "NUMERICAL",
        "Conditional (semi-analytic) evaluation: exact sum over the bottom-middle incidence for sampled typical "
        "middle-top incidences. Outside the window (phase per link 0.9) the gap between the typical conditional rate "
        "ln|G|/n2 and the link value ln|cos(phi/2)| is %s. The rms relative deviation of the conditional factor G^{n1} "
        "from the link factor is %s (smallest value %s): %s. Inside the window (phase 2.3) the conditional rate minus the "
        "link value is %s (%s). %d of the %d control-variate estimates of |Z|/count exceed 3 standard errors%s; where the "
        "exact class sum exists the estimator is compared with it in L2h'. %s"
        % ("; ".join("%s: %s" % (a, ", ".join("%s (N=%s)" % (fmt(v["rate_gap"], 3), n) for n, v in co[a].items())) for a in co),
           "; ".join("%s: %s" % (a, ", ".join("%s (N=%s)" % (fmt(v["rms_rel_dev_of_G^n1"], 3), n) for n, v in co[a].items())) for a in co),
           fmt(rmin, 3),
           "the conditional factor has NOT converged to the link factor at any accessible N" if notconv
           else "at the best N the conditional factor is within that relative distance of the link factor",
           "; ".join("%s: %s" % (a, ", ".join("%s (N=%s)" % (fmt(v["rate_gap"], 3), n) for n, v in ci[a].items())) for a in ci),
           "positive throughout: the conditional factor is larger than the link value" if gin and min(gin) > 0 else "not of one sign",
           cs["n_significant_control_variate"], cs["n_rows"],
           (" (" + ", ".join("N=%d %s phase %s" % (x["N"], x["action"], fmt(x["phase_per_link"])) for x in cs["significant_rows"][:8]) + ")")
           if cs["significant_rows"] else "",
           "The asymptotic statement of arXiv:2209.00327 for typical KR orders is therefore quoted, not numerically confirmed, here."
           if notconv else ""),
        "N = %s in KR proportions; sampled E23 are typical (dense), sparse E23 are not represented; all 2^{n2} subsets "
        "summed exactly per sample" % sorted({x["N"] for x in l2["conditional"]}),
        "L2h (table with a note generated from the data), L2h' (estimator against exact class sums), L2i (rate-gap "
        "criterion fixed by the builder). Standard errors from i.i.d. samples.",
        ["checks: L2h", "checks: L2h'", "checks: L2i", "results.l2.conditional", "results.l2.conditional_summary"])

    # ---------------- structured families ----------------
    ex = flat["examples"]
    add("C3-O1", "THEOREM",
        "Tail families (proof P5). Take a free bilayer incidence E12 on (L1, L2) and let every element of L2 carry a "
        "private chain of L further elements. Then s_int = const + kappa_L |E12| with kappa_L = k_0 + ... + k_min(L,3): "
        "kappa = -1, 8, -8, 0, 0 for L = 0..4 in d = 4 and -2, 2, 0, 0 in d = 2 (the Dowker-Glaser coefficients sum to "
        "zero in even d); in d = 3 kappa = -8, 19, 1, 1 (no flat direction). For L = 3 (d = 4) or L = 2 (d = 2) the "
        "2^{n1 n2} distinct labelled orders all have the same action, so |sum exp(i beta S)| = 2^{n1 n2} at every coupling; "
        "the entropy is (ln2/16) N^2 in d = 4 and (ln2/12) N^2 in d = 2, and these orders carry zero M10 diamonds. "
        "Scope of the statement: that a Theta(N^2)-entropy set of constant action exists is in itself trivial (the "
        "N_0 = M/2 slice of the fixed-partition bilayer class has C(M, M/2) members, log2 = %s of M = %d at N = %d), and "
        "one such subset is already published for the link action (the KR + dust orders of arXiv:2009.07623 Sec. 3.4: a "
        "fixed number of links, hence constant link action, and a restricted sum that is not suppressed for any parameter "
        "value). What the tail families add is a constant-action family that is closed under the free bilayer "
        "incidence, the direction along which the bilayer / KR cancellation works. Whether it matters in the full sum "
        "is open (C3-OPEN3)."
        % (fmt(ex["trivial_slice_of_bilayer_class"]["log2(count) = log2 C(M, M/2)"], 6),
           ex["trivial_slice_of_bilayer_class"]["log2(2^M)"], ex["N"]),
        "exact, every n1, n2 and every incidence; unsmeared Dowker-Glaser actions d = 2, 3, 4",
        "Proof P5. Hard exact checks: L4-flat-a (identity, exhaustive over all incidences for small shapes and random "
        "incidences at larger sizes), L4-flat-b (all 2^{n1 n2} orders distinct), L4-flat-c (zero diamonds).",
        ["checks: L4-flat-a", "checks: L4-flat-b", "checks: L4-flat-c", "results.flat_families"])
    add("C3-O2a", "THEOREM",
        "Block families (proof P6). L2 = n3 disjoint blocks of j elements, each below one private top element, "
        "bottom-middle incidence free: sum = x^{k_N N + k_0 j n3} f_j(x)^{n1 n3}, f_j = sum_i C(j,i) x^{k_0 i + kappa(i)}. "
        "With n1 = N/2 this is |Z_family| = exp(r_j N^2), r_j = ln|f_j|/(4(j+1)), on 2^{n1 j n3} orders. For EVERY coupling "
        "there is an explicit Theta(N^2)-entropy family of height <= 3 (the bilayer class or a block family) with r > 0, "
        "and the infimum over couplings of the best rate is positive (BD4 and BD2). These are sums over sub-families, not "
        "over complete classes. The j = 1 block family is the tail-1 family of C3-O1, so the two families are not "
        "independent examples.",
        "exact identity for every n1, j, n3; positivity for every coupling by proof P6 (d = 2 and d = 4 actions)",
        "Proof P6. Hard checks: L2k (identity against brute-force closure enumeration, 3 actions), L2k' (closed form of "
        "f_j, tail-1 identification), L2l-nondeg (numerical counterpart of the non-degeneracy step of the proof).",
        ["checks: L2k", "checks: L2k'", "checks: L2l-nondeg"])
    sc4, sc2 = blk["scan"]["BD4"], blk["scan"]["BD2"]
    add("C3-O2b", "NUMERICAL",
        "Value of the smallest best rate on a grid of %d couplings per period (block size j <= %d): %s for BD4 (at phase "
        "per link %s, block j = %d) and %s for BD2 (at %s, block j = %d), against ln2/4 = %s for the unweighted KR class. "
        "On the builder's 399-point grid with j <= 60 the values are %s and %s; these are grid values, the infimum itself "
        "is not computed. So interference with S_BD lowers the growth exponent of the best explicit sub-family by at most "
        "about a factor two; it does not remove it."
        % (blk["grid_points"], blk["jmax"], fmt(sc4["min_rate"], 4), fmt(sc4["argmin_phase_per_link"], 5), sc4["best_block_j_at_argmin"],
           fmt(sc2["min_rate"], 4), fmt(sc2["argmin_phase_per_link"], 5), sc2["best_block_j_at_argmin"], fmt(blk["ln2/4"], 4),
           fmt(blk["coarse"]["BD4"]["min_rate"], 4), fmt(blk["coarse"]["BD2"]["min_rate"], 4)),
        "grid of %d couplings, j <= %d; sub-family sums" % (blk["grid_points"], blk["jmax"]),
        "L2l (soft, computed from the closed form of f_j).",
        ["checks: L2l", "results.block_families"])
    th_rows = l2["thin_summary"]["rows"]
    th_in = [x for x in th_rows if x["in_bilayer_window"]]
    th_ex = [x for x in th_in if x["action"] == "BD4" and abs(x["phase_per_link"] - 2.3) < 1e-9]
    add("C3-O3a", "THEOREM",
        "Thin limit of the complete 3-layer class (proof P7). At fixed (n2, n3), Z(n1) = x^{k_N N} sum over E23 of "
        "x^{k_0|E23|} Phi(E23)^{n1} is a finite exponential sum in n1, so limsup |Z(n1)|^{1/n1} = max{|lambda| : C_lambda != 0} "
        "over the distinct values lambda of Phi. This is a statement about a class whose entropy is LINEAR in N "
        "(2^{n1 n2 + n2 n3} members at fixed n2, n3); it is not an obstruction to the suppression of Theta(N^2)-entropy "
        "classes.",
        "exact; order of limits n1 -> infinity at fixed (n2, n3)",
        "Proof P7. Hard check L2j-rep: the exponential-sum representation equals brute-force enumeration of small "
        "complete classes.",
        ["checks: L2j-rep"])
    coh_thin = [x for x in th_in if x["max|Phi|/2^n2"] > 0.999]
    add("C3-O3b", "NUMERICAL",
        "Values in the thin limit: at every in-window coupling tested max|Phi| > 1 with a non-vanishing leading "
        "coefficient, e.g. BD4 at phase per link 2.3: max|Phi| = %s against the link value |1+z|^{n2} = %s. So in this limit "
        "the complete class sum grows exponentially in n1 where the link-action reduction predicts decay: the reduction "
        "fails for these atypical orders (N_{J>0} of the order of the number of bottom-top pairs). Nothing more follows. "
        "The ratio max|Phi|/2^{n2}, which controls |Z|/count ~ (max|Phi|/2^{n2})^{n1}, lies between %s and %s over the "
        "in-window cases: it is below 0.999 in %d of %d cases (|Z|/count still decays exponentially in n1 there)%s."
        % (", ".join("%s for (n2,n3) = (%d,%d)" % (fmt(x["max|Phi|"], 6), x["n2"], x["n3"]) for x in th_ex),
           ", ".join(fmt(x["typical_link_value_|1+z|^n2"], 4) for x in th_ex),
           fmt(min([x["max|Phi|/2^n2"] for x in th_in] or [float("nan")]), 3),
           fmt(max([x["max|Phi|/2^n2"] for x in th_in] or [float("nan")]), 4),
           len(th_in) - len(coh_thin), len(th_in),
           ("; in the remaining case(s) %s the ratio is 1 to three digits (an E23 structure on which all 2^{n2} "
            "up-sets carry the same phase at this coupling, e.g. disjoint blocks of two middle elements per top "
            "element at z = -1 for BD4), so |Z|/count does not decay exponentially in n1 there"
            % ", ".join("%s (n2,n3) = (%d,%d) at phase %s" % (x["action"], x["n2"], x["n3"], fmt(x["phase_per_link"], 5)) for x in coh_thin))
           if coh_thin else ""),
        "(n2, n3) in %s, couplings 0.9, 2.3, 2.6, 3.1416; double-precision evaluation of exact integer histograms with a "
        "conditioning number" % sorted({(x["n2"], x["n3"]) for x in th_rows}),
        "L2j, L2j' (soft, computed).",
        ["checks: L2j", "checks: L2j'", "results.l2.thin_summary"])

    # ---------------- exhaustive small N ----------------
    nm = l3["N_max"]
    lz = _g(l3, "trend", "BD4", "lorentz_|Z|/count") or {}
    lzv = [v[nm] for v in lz.values() if nm in v]
    bins = _g(l3, "trend", "BD4", "euclid_dominant_bin", "beta=1") or {}
    bin_txt = "; ".join("N=%d: bin %s (height %s%s), weight fraction %s, %s"
                        % (n, tuple(b["N0,N1,N2,N3"]), b["height(4 means >=4)"], "+" if b["height(4 means >=4)"] == 4 else "",
                           fmt(b["weight_fraction"], 4),
                           "hourglass K_{a,2,c} signature" if b["is_height3_K_{a,2,c}_signature"] else "NOT an hourglass bin")
                        for n, b in sorted(bins.items()))
    add("C3-N4", "NUMERICAL",
        "Exact path sum over ALL labelled posets, N = 4..%d (%s labelled posets at N = %d from %s naturally labelled ones "
        "with exact weights N!/e(P)). At N = %d: %s of the labelled posets are 2D orders; height fractions %s. Lorentzian "
        "|Z|/count for BD4 lies between %s and %s at N = %d over the six couplings tested. Euclidean sum with BD4 at "
        "beta = 1, dominant bin (N_0,N_1,N_2,N_3) by size: %s. So the Euclidean sum is carried by an hourglass bin "
        "K_{a,2,c} only at the sizes marked as such. Nothing about asymptotic dominance can be concluded at N <= %d "
        "(the Kleitman-Rothschild regime starts at n of about 40, arXiv:1504.05902)."
        % (nm, _g(l3, "counts", -1, "labelled"), nm, _g(l3, "counts", -1, "naturally_labelled"), nm,
           fmt(_g(l3, "labelled_2D_fraction", nm), 4),
           ", ".join("%s %s" % (k, fmt(v, 3)) for k, v in (_g(l3, "labelled_height_fractions", nm) or {}).items()),
           fmt(min(lzv or [float("nan")]), 3), fmt(max(lzv or [float("nan")]), 3), nm, bin_txt, nm),
        "all labelled posets with N <= %d; exact integer class multiplicities, double-precision evaluation" % nm,
        "Hard checks: L3a (counts equal the recalled OEIS values; every class multiplicity is an integer), L3a' (height "
        "classes at N = 7 and 2D-order counts at N = 4, 5, 6 equal the verifier's independent direct enumeration), L3a'' "
        "(the verifier's direct enumerator, ported, reproduces the full labelled histogram for N <= %d), L3b, "
        "L3c, L3e (two partitions give the same sums), L3-gate (2D-order test against a brute-force realiser search). "
        "L3d is a table. The verifier re-enumerated N <= 7 independently; larger N shares that code path."
        % l3["direct_enumeration_N_max"],
        ["checks: L3a", "checks: L3a'", "checks: L3a''", "checks: L3b", "checks: L3c", "checks: L3d", "checks: L3e", "checks: L3-gate", "results.l3"])
    hg = l3["hourglass"]
    add("C3-T4a", "THEOREM",
        "The Euclidean BD weight is unbounded on single orders (proof P8). For the hourglass K_{a,2,c}: (N_0,N_1,N_2,N_3) = "
        "(2(a+c), 0, ac, 0), so S_BD4 = zeta4 (N - 2(a+c) - 16ac) -> -4 zeta4 N^2 and S_BD2 = 2(N - 4(a+c) - 2ac) -> -N^2 "
        "for a = c: exp(-beta S), beta > 0, is exp(+c N^2) on a single order.",
        "exact, every a, c",
        "Proof P8. Hard exact check L3f (six sizes up to N = %d through the generic kernel; s_BD4/N^2 = %s there)."
        % (hg["rows"][-1]["N"], fmt(hg["rows"][-1]["s_int_BD4/N^2"], 4)),
        ["checks: L3f", "results.l3.hourglass"])
    add("C3-T4b", "NUMERICAL",
        "Leading-order comparison (not a theorem): the single hourglass weight exp(4 x N^2), x = beta zeta4, exceeds the "
        "LINK-ACTION value (1+e^x)^{N^2/4} of the Euclidean KR class weight once 16x > ln(1+e^x), i.e. x > %s (beta > %s). "
        "The link-action value is not a bound on the true Euclidean class sum with the full action (the class contains "
        "members with N_2 of order N^2/16), so this locates a scale, nothing more. The program's 'Benincasa-Dowker "
        "warning' (S/N = -29 on KR at N = 150) is consistent with it and understates the Euclidean problem."
        % (fmt(hg["x_star"], 4), fmt(hg["beta_star"], 4)),
        "leading order in N^2; link-action value of the KR class weight",
        "L3f' (table; root of 16x = ln(1+e^x) by bisection).",
        ["checks: L3f'", "results.l3.hourglass"])

    # ---------------- dimension ----------------
    add("C3-T5a", "THEOREM",
        "For the fixed-partition bilayer class (any BD-type action) and for k-layer classes under the link action the "
        "suppression factor is the same function |cos(beta b_d/2)| per link for the d = 2, 3, 4 actions; d enters only "
        "through the number b_d (phase per link %s, %s, %s at beta = 1, and 2 for d = 2 in the Benincasa-Dowker (13) "
        "normalisation). Every d has its own coupling window, so this suppression does not distinguish any dimension."
        % (fmt(win["BD2"]["phase_per_link_at_beta_1"], 5), fmt(win["BD3"]["phase_per_link_at_beta_1"], 4), fmt(win["BD4"]["phase_per_link_at_beta_1"], 5)),
        "exact; bilayer classes and link-action k-layer classes",
        "Proofs P1, P4. Hard checks L1a', L1c (windows from the enumerated sums for BD2 in both normalisations, BD3, "
        "BD4), L2b.",
        ["checks: L1a'", "checks: L1c", "checks: L2b", "results.l1.windows"])
    add("C3-T5b", "LITERATURE",
        "That the same factor per link governs typical KR / K-layered orders under the FULL Benincasa-Dowker-Glaser "
        "action, in any dimension, is quoted from arXiv:2209.00327 and arXiv:2311.18238 (abstract); it is not a result of "
        "this lab and is not reproduced by it (C3-N1, C3-N3). The review arXiv:2405.14059 states that the suppression "
        "depends only weakly on the details of the action, the dimension d included.",
        "as stated in the papers (large n, typical members); not recomputed",
        "Quotations confirmed by the verifier (four of the papers through a summarising tool, see literature.how_read).",
        ["literature"])
    sizes = l4["sizes"]
    nb = l4["N_max"]
    st = l4["stationarity"]
    scal = l4["std_scaling"]

    def eff(key):
        e = _g(scal, key, "effective_exponent")
        return "%s(%s)" % (fmt(e["fit"], 3), fmt(e["se"], 1)) if e else "n/a"

    def locrange(key):
        loc = _g(scal, key, "local_slopes")
        if not loc:
            return "n/a"
        v = [l["slope"] for l in loc]
        return "%s..%s" % (fmt(min(v), 2), fmt(max(v), 2))

    own = sum(1 for a in st if st[a]["own_dimension_is_most_stationary"])
    all_slopes = [l["slope"] for k in scal for l in (scal[k].get("local_slopes") or [])]
    grows = bool(all_slopes) and all(v > 0 for v in all_slopes)
    add("C3-N5", "NUMERICAL",
        "Stationary phase and dimension (negative statement only). On flat sprinklings (fixed N, Alexandrov interval, "
        "N = %s) the spread std(S) of the unsmeared actions %s. At N = %d: %s. S^(d) has its smallest spread on sprinklings "
        "of its own dimension for %d of the 3 actions%s. Effective exponents of std(S) over the whole N range (bootstrap "
        "standard error; range of the local slopes in brackets): BD4 on d = 2: %s [%s], d = 3: %s [%s], d = 4: %s [%s]. "
        "beta std(S) >> 1 throughout (smallest value at beta = 0.25 and N = %d: %s), and |<exp(i beta S)>| exceeds the "
        "sampling floor 3 n^{-1/2} in %d of %d cases. The spread reflects the known sprinkle-to-sprinkle noise of the "
        "unsmeared operator (arXiv:1001.2725, 1305.2588), the sprinkling measure is not the path-sum measure (each order "
        "counted once), and no selection of any dimension, low or high, is inferred."
        % (sizes, "grows with N in every case (all local slopes positive)" if grows else "does not grow monotonically in every case",
           nb, "; ".join("%s has its smallest std on d = %d (z = %s against the next)" % (a, st[a]["dimension_with_smallest_std"], fmt(st[a]["z_smallest_vs_next"], 3)) for a in st),
           own, ((" (all three have it on d = %d sprinklings, whatever the dimension of the action)"
                  % st["BD4"]["dimension_with_smallest_std"]) if len({st[a]["dimension_with_smallest_std"] for a in st}) == 1 else "")
           + (": the data give no support for a stationary-phase selection of the action's own dimension" if own < 3
              else " at this size (the criterion L4-ii fails in this mode)"),
           eff("BD4_on_d2"), locrange("BD4_on_d2"), eff("BD4_on_d3"), locrange("BD4_on_d3"), eff("BD4_on_d4"), locrange("BD4_on_d4"),
           nb, fmt(l4["min_beta0.25_std_at_N_max"], 3), l4["coherence"]["n_above_3x_floor"], l4["coherence"]["n_rows"]),
        "N = %s, samples per (d, N): %s at the largest N; unsmeared actions, l = l_p, flat intervals, no boundary terms"
        % (sizes, l4["n_samples_at_N_max"]),
        "L4-gate (hard: ordering fraction 1/2 in d = 2), L4-gate' (d = 3, 4), L4-gate'' (hard: fast kernel), L4-gate-2D "
        "(d = 2 sprinkler against random 2D orders), L4-i(a) (table with bootstrap errors), L4-ii (soft criterion fixed "
        "by the builder), L4-i(b) (table).",
        ["checks: L4-gate", "checks: L4-gate'", "checks: L4-gate''", "checks: L4-i(a)", "checks: L4-ii", "checks: L4-i(b)",
         "results.l4.sprinkling_table", "results.l4.std_scaling", "results.l4.stationarity"])
    kr = l4["spread_sprinkling_vs_KR"]
    add("C3-N6", "NUMERICAL",
        "The standard deviation of the action does not discriminate KR orders from manifold-like sprinklings. Ratio of "
        "the standard deviation of the unsmeared S_BD^(4) across 4D flat sprinklings to that across 3-layer KR orders of "
        "the same N: %s; it exceeds 1 at N in %s. But std is the wrong diagnostic in both directions: the KR class has std "
        "of order N and nevertheless a characteristic function |cos(phi/2)|^{N^2/4} (link action), exponentially small in "
        "N^2; for the sprinklings only the second moment is measured, their characteristic function lies below the "
        "sampling floor and a Gaussian extrapolation of it has not been tested. No conclusion on which ensemble is "
        "'more coherent' is drawn."
        % (", ".join("%s(%s) at N = %d" % (fmt(k["ratio_sprinkling/KR"], 3), fmt(k["ratio_err"], 1), k["N"]) for k in kr) or "n/a (no common size in this mode)",
           [k["N"] for k in kr if k["ratio_sprinkling/KR"] > 1]),
        "N = %s; unsmeared action at l = l_p, fixed N, flat intervals, sprinkling measure" % [k["N"] for k in kr],
        "L4-ii(b) (table; KR standard deviations from direct sampling, sprinkling standard deviations with bootstrap errors).",
        ["checks: L4-ii(b)", "results.l4.spread_sprinkling_vs_KR"])
    bur = l4["burden"]
    add("C3-O4a", "REFUTED_OR_OBSTRUCTION",
        "The program statement that any positive cost per M10 loop 'annihilates' the (ln2/4) N^2 Kleitman-Rothschild "
        "entropy (DERIVATION.md, critical-point bridge and Sub-Bridge 1) is false as stated. With the program's own "
        "definition (diamonds = sum over pairs of C(#2-link paths, 2) on the Hasse graph) the diamond count vanishes "
        "identically on every poset of height <= 2 and on the tail families (proof P10), and the fixed-partition bilayer "
        "class has 2^{floor(N/2) ceil(N/2)} members, the same leading exponent (ln2/4) N^2 as KR. Inside the complete "
        "3-layer class at least 2^{n1 n2} + 2^{n2 n3} - 1 members have zero diamonds, so sum exp(-eps #diamonds) >= "
        "2^{n1 n2} for every eps. The statement holds for typical 3-layer KR members only (E[#diamonds] = n1 n3 C(n2,2)/16); "
        "the loop burden needs a further ingredient (a hard capacity, or a requirement that loops exist) to remove the "
        "entropic classes. The result is specific to this diamond definition: with undirected cycles of the link graph a "
        "bilayer order would carry Theta(N^4) loops.",
        "exact; the program's diamond definition",
        "Proof P10. Hard exact checks: L4-flat-c (zero diamonds on all members of the tail families, tail 0 = bilayer), "
        "L2g (exact class averages, exhaustive on small shapes), L4-iii(b) (zero-diamond members counted exhaustively). "
        "Soft: L2g' (sampled means).",
        ["checks: L4-flat-c", "checks: L2g", "checks: L4-iii(b)", "checks: L2g'", "results.l4.burden.kr"])
    dsc = bur["sprinkling_diamonds_scaling"]
    fewest_at_max = nb in bur["sizes_where_d4_has_fewest"]
    add("C3-O4b", "NUMERICAL",
        "A real cost per diamond among manifold-like orders (negative statement only). On flat sprinklings the mean "
        "diamond count at N = %d is %s. d = 4 exceeds d = 2 at N in %s and d = 4 has the fewest diamonds at N in %s: %s. "
        "Local log-log slopes (value(standard error)): d = 2: %s; d = 3: %s; d = 4: %s; they are effective finite-size "
        "values that drift with N, no power law and no asymptotic statement is claimed."
        % (nb, ", ".join("%s (d = %s)" % (fmt(v, 4), d) for d, v in sorted(bur["diamonds_mean_by_N_and_d"][nb].items())),
           bur["sizes_where_d4_exceeds_d2"], bur["sizes_where_d4_has_fewest"],
           "at the sizes of this mode d = 4 sprinklings carry the fewest diamonds (small-N regime only; the larger tiers "
           "show the ordering reverse)" if fewest_at_max else
           "the ordering among dimensions depends on N and at the largest N d = 4 is not the cheapest, so the data give no "
           "evidence that a cost per diamond selects D = 4",
           slope_text(dsc.get(2)), slope_text(dsc.get(3)), slope_text(dsc.get(4))),
        "N = %s, flat Alexandrov intervals, fixed N; diamonds on the Hasse graph (program's definition)" % sizes,
        "L4-iii(e) (soft; pass criterion only with at least four sizes; local slopes with bootstrap errors).",
        ["checks: L4-iii(e)", "results.l4.burden"])
    caprow = [r for r in cap["rows"] if r["N"] == max(x["N"] for x in cap["rows"])]
    add("C3-T6", "THEOREM",
        "(a) Capacity bound (proof P9): labelled posets in which every element has at most kappa upper covers number at "
        "most (sum_{j<=kappa} C(N-1,j))^N = exp(O(kappa N ln N)); a hard finite-capacity constraint therefore removes "
        "every Theta(N^2)-entropy class, with no reference to signature or dimension. (b) In the opposite direction, a "
        "real Boltzmann weight exp(-eps N_0) at fixed eps never removes the bilayer class: sum_E exp(-eps|E|) = "
        "(1 + e^{-eps})^{n1 n2} grows like exp(c N^2) for every finite eps (proof P1). (An indicator weight such as "
        "N_0 <= kappa N is also a function of N_0 and does remove the class; the statement is about Boltzmann weights.)",
        "exact, every N and kappa",
        "Proofs P9, P1. Hard exact checks: L4-iii(d) (bound verified on ALL labelled posets with N <= %d: %s), L1a' "
        "(enumerated sums equal (1+e^{-eps})^M)."
        % (caprow[0]["N"], ", ".join("kappa=%d: %d <= %d" % (r["kappa"], r["labelled_posets_with_max_upper_covers<=kappa"], r["bound"]) for r in caprow)),
        ["checks: L4-iii(d)", "checks: L1a'", "results.capacity"])
    gsc = bur["sprinkling_max_link_degree_scaling"]
    tab = {(r["d"], r["N"]): r for r in l4["sprinkling_table"]}
    add("C3-N7", "NUMERICAL",
        "The same capacity cap excludes sprinklings. Mean maximal link degree of flat sprinklings: %s at N = %d (see "
        "L4-iii(f) for the comparison with the smallest N); the fraction of sampled sprinklings at N = %d that satisfy a cap of 8 links per "
        "element is %s. Local slopes (value(standard error)): d = 2: %s; d = 3: %s; d = 4: %s (effective values; the d = 2 "
        "slope is small and compatible with logarithmic growth). Where that fraction is 0, a capacity-bounded arena with "
        "this cap contains none of the sampled sprinklings."
        % (", ".join("%s (d = %d)" % (fmt(tab[(d, nb)]["max_link_degree_mean"], 4), d) for d in l4["dims"]), nb, nb,
           ", ".join("%s (d = %d)" % (fmt(tab[(d, nb)]["fraction_with_max_link_degree_<=_kappa"]["8"], 3), d) for d in l4["dims"]),
           slope_text(gsc.get(2)), slope_text(gsc.get(3)), slope_text(gsc.get(4))),
        "N = %s; flat Alexandrov intervals, fixed N; link degree = number of Hasse links at an element (in or out, maximum)" % sizes,
        "L4-iii(f) (soft; pass criterion only with at least four sizes).",
        ["checks: L4-iii(f)", "results.l4.cap_exclusion", "results.l4.burden"])

    # ---------------- literature ----------------
    lc = R["literature_arithmetic"]
    add("C3-L1", "LITERATURE",
        "What the literature states (paraphrased; equation numbers as in the papers). arXiv:1709.00064: two-level orders "
        "are suppressed provided tan(-mu lambda_0/2) > 0 and |cos(mu lambda_0/2)| < 1/2 (4.14), rigorously for "
        "tan(-mu lambda_0/2) > 1.759 (4.15); steepest descent on a continuum integral; sufficient conditions; sharpness "
        "stated as unknown. With mu = (l/l_p)^2 the rigorous condition is l > %s l_p. The form tan(beta_d/2 (l/l_p)^{d-2}) "
        "> 1.759 is that of arXiv:2209.00327 eq. (3.3) and of the review arXiv:2405.14059; in the Dowker-Glaser "
        "normalisation used in this lab (beta_4 = 4/sqrt6) it gives l > %s l_p for d = 4 (first window; the condition is "
        "periodic). arXiv:2009.07623: with the LINK action, k-layer orders including all KR orders are suppressed in the "
        "same range at leading order in n^2 (3.11)-(3.13), (3.17); the KR + dust subset of Sec. 3.4, which has a fixed "
        "number of links, is not suppressed for any parameter value; its conclusions leave open why causal sets "
        "approximating spacetimes of other dimensions should be suppressed, and its d = 4 threshold (l above about 1.452 "
        "l_p) equals the value that (4.15) gives with mu = (l/l_p)^2. arXiv:2209.00327 states the suppression of KR orders for the full Benincasa-Dowker action; "
        "arXiv:2311.18238 (abstract) extends it to typical K-layered sets in any dimension, the action reducing to the "
        "link action at leading order in n. (That these results concern typical members and are leading-order arguments "
        "is this lab's reading of the papers.) Stated limits (arXiv:2405.14059): the suppression depends only weakly on "
        "the details of the action, the dimension included, and no first-principles derivation of the BDG action is "
        "known. arXiv:1504.05902 (abstract): the KR regime sets in at n of about 40 and is still in progress at n = 85."
        % (fmt(lc["l_over_lp_threshold_Loomis_Carlip_mu=(l/lp)^2"], 4), fmt(lc["l_over_lp_threshold_Dowker_Glaser_beta4"], 4)),
        "quoted in paraphrase, not recomputed; arXiv:1709.00064 and 2009.07623 read as page images (the latter twice), "
        "four papers through a summarising tool, two at abstract level",
        "See literature.how_read. The two thresholds in units of l_p are arithmetic on the quoted formulas (results."
        "literature_arithmetic), not literature values.",
        ["literature", "results.literature_arithmetic"])

    # ---------------- verdicts ----------------
    add("C3-V1", "THEOREM",
        "Verdict 'sufficient', exact part: for the labelled fixed-partition bilayer class (any BD-type action) and for "
        "every fixed-layer k-layer class under the link action, the weight exp(i beta S) removes the exp(c N^2) growth if "
        "and only if |cos(beta b/2)| <= 1/2 (C3-T1, C3-T3); for all labelled two-level orders the same threshold holds "
        "(C3-T2), with |Z| <= 3^N but not exp(-b N^2) (C3-N0).",
        "exact; the classes named",
        "Corollary of C3-T1, C3-T2, C3-T3 (proofs P1, P3, P4; hard checks listed there).",
        ["claims: C3-T1", "claims: C3-T2", "claims: C3-T3"])
    add("C3-V2", "LITERATURE",
        "Verdict 'sufficient', literature part: for typical KR / layered orders with the full Benincasa-Dowker action the "
        "suppression is a published claim (arXiv:2209.00327, 2311.18238) that this lab does not reproduce: exact class "
        "sums at N <= %d and conditional sums at N <= %d are dominated by the N_{J>0} terms (C3-N1, C3-N3). It is "
        "neither confirmed nor contradicted here."
        % (max([s["N"] for s in summ] or [0]), max([x["N"] for x in l2["conditional"]] or [0])),
        "as stated in the papers; not recomputed",
        "C3-T5b, C3-N1, C3-N3.",
        ["literature", "claims: C3-N1", "claims: C3-N3"])
    add("C3-V3", "REFUTED_OR_OBSTRUCTION",
        "Verdict 'class by class': the statement 'interference with S_BD suppresses every Theta(N^2)-entropy class of "
        "non-manifold-like orders, class by class' is false. (i) Tail families have exactly constant S_BD in d = 2 and "
        "d = 4, so no coupling suppresses them (C3-O1). (ii) At every coupling an explicit bilayer or block family of "
        "height <= 3 has amplitude exp(r N^2) with r > 0, grid minimum %s (BD4) and %s (BD2) against ln2/4 = %s (C3-O2a, "
        "C3-O2b). Constant-action sets of Theta(N^2) entropy exist trivially and one was already published for the link "
        "action (the KR + dust orders, arXiv:2009.07623 Sec. 3.4). The thin-limit result (C3-O3) is NOT part of this list: its class has entropy "
        "linear in N. Honest conclusion: suppression class by class is not a valid route to the removal of the "
        "non-manifold-like orders; whether cancellations BETWEEN classes do the job in the full sum is open (C3-OPEN1, "
        "C3-OPEN3)."
        % (fmt(sc4["min_rate"], 4), fmt(sc2["min_rate"], 4), fmt(blk["ln2/4"], 4)),
        "exact families (sub-families of the classes of height <= 3 and the tail families); unsmeared actions d = 2, 4",
        "C3-O1, C3-O2a (theorems with hard checks), C3-O2b (grid values); arXiv:2009.07623 Sec. 3.4 (literature).",
        ["claims: C3-O1", "claims: C3-O2a", "claims: C3-O2b", "checks: L4-flat-a", "checks: L2k", "checks: L2l"])
    add("C3-V4", "THEOREM",
        "Verdict 'necessary', bare task: Lorentzian interference is NOT necessary for the bare task of removing the "
        "Theta(N^2)-entropy classes. A hard finite-capacity constraint (at most kappa upper covers per element) does it "
        "by counting (C3-T6a). Neither a real Boltzmann weight per link at fixed coupling (C3-T6b) nor the real M10 "
        "diamond burden (C3-O4a) does it. For the joint task (remove the entropic classes AND keep manifold-like, "
        "Lorentz-invariant orders) necessity is open, because the same cap excludes sprinklings (C3-N7, C3-OPEN4).",
        "exact for the bare task; the joint task is not decided",
        "Corollary of C3-T6 (proof P9, hard check L4-iii(d)) and C3-O4a.",
        ["claims: C3-T6", "claims: C3-O4a", "claims: C3-N7", "claims: C3-OPEN4"])

    # ---------------- open ----------------
    for o in OPEN_STATEMENTS:
        add(o["id"], "OPEN", o["statement"], o["scope"], o["status"], ["open_statements"])
    return C


OPEN_STATEMENTS = [
    {"id": "C3-OPEN1",
     "statement": "Dominance of manifold-like orders in the full sum: there exist an action S on finite posets and a coupling "
                  "range such that, as N -> infinity, |sum over non-manifold-like C of e^{i beta S(C)}| = o(|sum over "
                  "manifold-like C of e^{i beta S(C)}|).",
     "scope": "all finite posets, N -> infinity",
     "status": "Unproven. Not even the right-hand side is known to be non-negligible: for the unsmeared action the "
               "sprinkled ensembles have beta std(S) >> 1 and their characteristic function is below the sampling floor "
               "(C3-N5, C3-N6). Nothing in this lab decides it."},
    {"id": "C3-OPEN2",
     "statement": "Selection of one dimension: for a DIMENSION-AGNOSTIC action, the sum over orders faithfully embeddable "
                  "in a D-dimensional Lorentzian manifold dominates for exactly one D (= 4).",
     "scope": "all finite posets, N -> infinity",
     "status": "Unproven and unsupported by any computation here. Every Benincasa-Dowker-Glaser action contains d as an "
               "input and S^(d) suppresses bilayer / link-action classes for every d (C3-T5a); no first-principles action "
               "is known (arXiv:2405.14059)."},
    {"id": "C3-OPEN3",
     "statement": "Fate of the constant-action families in the full path sum: whether the coherent 2^{n1 n2} contribution of "
                  "the tail families (constant S_BD, d = 2 and d = 4), of the block families and of the published "
                  "KR + dust orders is cancelled by other classes in the sum over ALL posets.",
     "scope": "full sum over labelled posets, N -> infinity",
     "status": "Undecided. The exact sums over all labelled posets stop at N <= 9 (C3-N4), far below any asymptotic "
               "regime."},
    {"id": "C3-OPEN4",
     "statement": "Necessity for the joint task: whether some mechanism other than Lorentzian interference removes the "
                  "Theta(N^2)-entropy classes while keeping Lorentz-invariant manifold-like orders, or whether none does.",
     "scope": "all finite posets, N -> infinity",
     "status": "Open. The hard capacity cap removes the entropic classes (C3-T6) but also excludes sprinklings, whose "
               "maximal link degree grows with N (C3-N7); a capacity-bounded arena would have to be a non-sprinkled "
               "discretisation, and whether such orders prefer any dimension is the open part of Lemma C."},
]


DIMENSION_INPUTS = (
    "D is an explicit INPUT everywhere in this lab; nothing here selects a dimension. (1) The actions BD2, BD3, BD4 are the "
    "dimension-specific Dowker-Glaser actions (coefficients from arXiv:1305.2588 Tables 1-2); LINK4 is the link action with "
    "the d = 4 prefactor. (2) Sprinklings are drawn in flat d = 2, 3, 4 Alexandrov intervals (fixed N) as TEST ENSEMBLES: "
    "target geometries used as probes, never as something to be selected. (3) The three-layer proportions (n/4, n/2, n/4) "
    "are the Kleitman-Rothschild input; l = l_p (beta = 1) is the reference coupling. (4) Hidden convention, now flagged: "
    "the d = 2 action has no free scale, so its phase per link is fixed by the normalisation: 4 with Dowker-Glaser (used "
    "as 'BD2'), 2 with Benincasa-Dowker eq. (13) ('BD2n13'). The d = 2 bilayer conclusion flips between the two "
    "(|2cos2| = 0.832 < 1, |2cos1| = 1.081 > 1). (5) D = 4 enters only as the dimension of the BD4 / LINK4 actions and of "
    "one of the three sprinkling ensembles; no result is conditioned on it."
)

CHANGES_AFTER_VERIFICATION = [
    "Uniform contract: run(mode, workers, output); CLI --quick/--standard/--full, --workers, --output; one receipt per mode; "
    "receipt keys meta/claims/checks/dimension_inputs/caveats/not_done/open_statements/disputes; exit status non-zero iff a "
    "hard check fails.",
    "Claims and checks are separated: literature quotes, verdicts and open statements are claims, no longer 'checks'. "
    "Checks are computed records only; tables carry passed = null and are counted as informational.",
    "C3-R1 split and narrowed: R1a (THEOREM: no sign condition in the exact sum; the published sufficient conditions stay "
    "true), R1b (refuted at mu lambda_0 = -4, Dowker-Glaser normalisation only; not suppressed with Benincasa-Dowker (13)), "
    "R1c (NUMERICAL: the continuum integral, ported from the verifier's v_integral.py).",
    "C3-T2: proof P3(ii) of the 'only if' half added (theta-function limit) with a numerical check of the limit.",
    "C3-O1 regraded THEOREM (identity) with the narrow wording; relevance to the full sum is C3-OPEN3. Novelty statement removed; "
    "the trivial constant-action slice and the published KR + dust family are cited.",
    "C3-O2 split: O2a THEOREM (identity and positivity at every coupling, proof P6), O2b NUMERICAL (grid values; finer grid).",
    "C3-O3 regraded: O3a THEOREM (limsup identity), O3b NUMERICAL; removed from the list of Theta(N^2)-entropy counterexamples "
    "(entropy linear in N).",
    "C3-T4 split (T4a THEOREM, T4b leading-order comparison); C3-T5 split (T5a THEOREM, T5b LITERATURE); '#relations' -> links.",
    "C3-N4: the 'hourglass' statement is generated from the data per N. C3-N2: exact P(N1=N2=N3=0) from the type method, "
    "event counts with Poisson intervals. C3-N3 and the L2h note are generated from the computed fields.",
    "C3-N5, C3-N6, C3-O4b: negative statements only; 'favours low dimension' removed; local slopes with bootstrap errors; "
    "asymptotic clause dropped; pass criteria only with at least four sizes.",
    "C3-T6: 'Boltzmann weights exp(-eps N_0)'; joint-task necessity is OPEN (C3-OPEN4); sprinklings excluded by the cap (C3-N7).",
    "The seven literal passed=True records are now real checks (L1c, L3e, L2c, L4-iii(b), L4-iii(c) inside L1a', L4-iii(d)) "
    "or folded into real checks (L4-i(c) -> L1c, L2b).",
    "L1d is computed from the enumeration (both normalisations) and L1d-sym checks the symmetry; L2e counts its comparisons; "
    "the G0 import failure is a named soft failure; bare asserts replaced by explicit exceptions; statistical bands on "
    "theorem records replaced by exhaustive exact checks (L2g, L4-iii(b)) plus separate sampling checks.",
    "New exact checks: independent bit-mask kernel (G0'), order reversal (L2a''), first moment of every density of states "
    "(L2b'), verifier benchmarks (L2c, L3a'), the verifier's direct enumerator of all labelled posets ported (L3a''), "
    "exponential-sum representation (L2j-rep), distinctness of the tail-family orders (L4-flat-b), d = 2 sprinkler against "
    "random 2D orders (L4-gate-2D), script hash unchanged during the run (G5).",
    "Production tier: N = 9 exhaustive enumeration, direct (independent) enumeration of all labelled posets to N = 7, exact "
    "near-KR class (5,10,4), sprinklings to N = 4096, continuum integral to M = 240, block scan on a 39999-point grid.",
]


# ----------------------------------------------------------------------------------------------
# orchestration
# ----------------------------------------------------------------------------------------------
TASK_FUNCS = {"l3": l3_chunk_task, "l2_exact": l2_exact_task, "thin": thin_limit_task, "kr_sample": kr_sample_task,
              "conditional": conditional_task, "sprinkle": sprinkle_task, "integral": integral_task,
              "direct": direct_chunk_task, "bilayer_enum": bilayer_enum_task, "l1b": l1b_task, "all2": all2_task}


def dispatch(task):
    name, args = task
    t0 = time.time()
    try:
        res = TASK_FUNCS[name](args)
        res["_seconds"] = time.time() - t0
        res["_task"] = name
        return res
    except Exception:  # recorded and turned into a hard failure by the caller; never swallowed
        return {"kind": "error", "_task": name, "traceback": traceback.format_exc(),
                "args": {k: v for k, v in args.items() if k not in ("parents", "posets")}}


ALL3 = ["BD4", "BD2", "LINK4"]
INTEGRAL_BETAS = [("0.6", 0.6), ("pi-0.6", math.pi - 0.6), ("1.2", 1.2), ("pi-1.2", math.pi - 1.2), ("2", 2.0), ("pi-2", math.pi - 2.0)]

# exact: (shape, dhar, actions, KR proportions, want exact P0); kr: (shape or N, samples); spr: (N, samples, block size)
CONFIG = {
    "quick": dict(l3_levels=6, l3_pool=False, chunk=4000, n_direct=5, direct_pool=True,
                  exact=[((2, 4, 2), False, ALL3, True, True), ((3, 6, 3), False, ALL3, True, True)],
                  thin=[(8, 2)], thin_n1=[8, 16, 32],
                  kr=[(8, 20000), (12, 20000), (16, 20000), (24, 20000), (32, 5000), (64, 2000)],
                  cond=[((3, 6, 3), 60), ((4, 8, 4), 60), ((6, 12, 6), 40)],
                  spr=[(32, 40, 40), (64, 40, 40)], integral_M=[20]),
    "standard": dict(l3_levels=7, l3_pool=True, chunk=4000, n_direct=6, direct_pool=False,
                     exact=[((2, 4, 2), False, ALL3, True, True), ((3, 6, 3), False, ALL3, True, True),
                            ((4, 8, 4), False, ALL3, True, True), ((3, 6, 3), True, ["BD4"], True, False),
                            ((4, 8, 4), True, ["BD4"], True, False)],
                     thin=[(8, 2), (8, 4), (12, 3)], thin_n1=[8, 16, 32, 64],
                     kr=[(8, 400000), (12, 400000), (16, 400000), (24, 400000), (32, 200000), (48, 100000), (64, 50000),
                         (96, 20000), (128, 10000), (256, 3000), (512, 1000), (1024, 300)],
                     cond=[((4, 8, 4), 400), ((6, 12, 6), 400), ((8, 16, 8), 300), ((10, 20, 10), 100), ((12, 24, 12), 24)],
                     spr=[(64, 200, 200), (128, 200, 200), (256, 200, 200), (512, 200, 200), (1024, 200, 100)],
                     integral_M=[40, 120]),
    "full": dict(l3_levels=8, l3_pool=True, chunk=4000, n_direct=6, direct_pool=True,
                 exact=[((2, 4, 2), False, ALL3, True, True), ((3, 6, 3), False, ALL3, True, True),
                        ((4, 8, 4), False, ALL3, True, True), ((3, 6, 3), True, ["BD4"], True, False),
                        ((4, 8, 4), True, ["BD4"], True, False),
                        ((5, 10, 4), False, ["BD4"], False, True), ((5, 10, 4), False, ["BD2"], False, False),
                        ((5, 10, 4), False, ["LINK4"], False, False), ((5, 10, 4), True, ["BD4"], False, False)],
                 thin=[(8, 2), (8, 4), (12, 3), (14, 3)], thin_n1=[8, 16, 32, 64, 128],
                 kr=[(8, 4000000), (12, 4000000), (16, 4000000), ((5, 10, 4), 4000000), (24, 4000000), (32, 2000000),
                     (48, 1000000), (64, 500000), (96, 200000), (128, 100000), (256, 20000), (512, 5000), (1024, 1000),
                     (2048, 400), (4096, 200)],
                 cond=[((4, 8, 4), 2000), ((6, 12, 6), 2000), ((8, 16, 8), 1500), ((10, 20, 10), 600), ((12, 24, 12), 120)],
                 spr=[(64, 400, 400), (128, 400, 400), (256, 400, 400), (512, 400, 200), (1024, 400, 100), (2048, 400, 50),
                      (4096, 144, 12)],
                 integral_M=[40, 120, 240]),
}


def build_tasks(cfg: dict, levels: dict, direct_last: list, mode: str) -> list:
    tasks = []
    for shape in L1_SHAPES[mode]:
        tasks.append(("bilayer_enum", {"shape": shape}, 1e-4 * 2 ** (shape[0] * shape[1])))
    for n in L1B_SIZES[mode]:
        tasks.append(("l1b", {"N": n}, 1.6e-10 * ((n // 2) * (n - n // 2)) ** 2.5))
    for label, phi, n in all2_cases(mode):
        tasks.append(("all2", {"label": label, "phi": phi, "N": n},
                      1e-6 * n ** 3.2 if abs(2.0 * math.cos(phi / 2.0)) > 1.0 else 1e-5 * n ** 2))
    if cfg["direct_pool"]:
        for s in range(0, len(direct_last), 1500):
            tasks.append(("direct", {"n": cfg["n_direct"], "posets": direct_last[s:s + 1500]}, 3.0))
    for M in cfg["integral_M"]:
        for label, beta in INTEGRAL_BETAS:
            tasks.append(("integral", {"M": M, "beta": beta, "label": label}, 3e-4 * M ** 2))
    for (shape, dhar, acts, krp, want_p0) in cfg["exact"]:
        tasks.append(("l2_exact", {"shape": shape, "dhar": dhar, "actions": acts, "kr": krp, "want_p0": want_p0},
                      len(acts) * 1e-6 * math.comb(shape[1] + 2 ** shape[2] - 1, shape[1]) * 2 ** shape[1] / 30.0))
    for (n2, n3) in cfg["thin"]:
        tasks.append(("thin", {"n2": n2, "n3": n3, "actions": ["BD4", "BD2"], "phis": [0.9, 2.3, 2.6, 3.1416], "n1s": cfg["thin_n1"]},
                      5e-9 * math.comb(n2 + 2 ** n3 - 1, n2) * 2 ** n2 * n3))
    for (sh, nsamp) in cfg["kr"]:
        if isinstance(sh, tuple):
            shape, krp = sh, False
        else:
            shape, krp = (sh // 4, sh // 2, sh - sh // 4 - sh // 2), True
        n = sum(shape)
        tasks.append(("kr_sample", {"shape": shape, "n_samples": nsamp, "kr": krp, "seed": [BASE_SEED, 1, n, shape[0], shape[1]]},
                      nsamp * (1e-10 * shape[0] * shape[1] * shape[2] + 3e-8 * shape[0] * shape[1] + 2e-6)))
    for (shape, nsamp) in cfg["cond"]:
        tasks.append(("conditional", {"shape": shape, "n_samples": nsamp, "seed": [BASE_SEED, 2, sum(shape)]},
                      nsamp * 2.0 ** shape[1] * 1.7e-7))
    for d in (2, 3, 4):
        for (n, nsamp, blk) in cfg["spr"]:
            nb = 0
            for s in range(0, nsamp, blk):
                tasks.append(("sprinkle", {"d": d, "N": n, "n_samples": min(blk, nsamp - s), "block": nb, "check": n <= 512,
                                           "seed": [BASE_SEED, 3, d, n, nb]}, min(blk, nsamp - s) * 6e-11 * n ** 3))
                nb += 1
    if cfg["l3_pool"]:
        par = levels[cfg["l3_levels"]]
        for s in range(0, par.shape[0], cfg["chunk"]):
            tasks.append(("l3", {"parents": par[s:s + cfg["chunk"]]}, 0.0))
    # longest first (rough cost model, only used for the ordering); the many small enumeration chunks fill the gaps
    tasks.sort(key=lambda t: -t[2])
    return [(t[0], t[1]) for t in tasks]


def literature_arithmetic() -> dict:
    """Arithmetic on quoted formulas (not literature values): thresholds in units of l_p."""
    at = math.atan(TAN_LC_RIGOROUS)
    return {"tan_threshold_rigorous (27/4 e^{-1/2} - 1)^{1/2}": TAN_LC_RIGOROUS, "tan_threshold_saddle sqrt(3)": math.sqrt(3.0),
            "l_over_lp_threshold_Loomis_Carlip_mu=(l/lp)^2": math.sqrt(2 * at),
            "l_over_lp_threshold_Dowker_Glaser_beta4": math.sqrt(2 * at / ZETA4),
            "note": "tan(mu/2) > 1.759 with mu = (l/l_p)^2 (lambda_0 = -1), and tan(beta_4 (l/l_p)^2 / 2) > 1.759 with "
                    "beta_4 = 4/sqrt(6); first window only (the condition is periodic)"}


def run(mode: str = "standard", workers=None, output=None) -> dict:
    """Run the lab.  Returns the receipt (a JSON-able dict) and writes it to `output` or to the default path of the
    mode.  The process exit status is handled by main()."""
    import multiprocessing as mp
    require(mode in CONFIG, "unknown mode %r" % (mode,))
    workers = DEFAULT_WORKERS if workers is None else int(workers)
    require(1 <= workers <= 64, "workers must be between 1 and 64")
    cfg = CONFIG[mode]
    t0 = time.time()
    script_sha = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()    # taken before anything runs
    rc = Receipt()
    results: dict = {}
    timing: dict = {}
    print("=" * 100)
    print("LEMMA C3  Lorentzian phase interference vs entropic classes   mode = %s   workers = %d   seed = %d" % (mode, workers, BASE_SEED))
    print("=" * 100)
    try:
        ts = time.time()
        kernel_gates(rc)
        results["literature_arithmetic"] = literature_arithmetic()
        print("\n[L2-validate]")
        results["validate_small"] = l2_validate_small(rc, mode)
        thin_representation_check(rc, mode)
        results["flat_families"] = l4_flat_families(mode, rc)
        results["block_families"] = l2_block_families(mode, rc)
        print("\n[L3-prep] enumeration of naturally labelled posets up to N = %d in the main process" % cfg["l3_levels"])
        levels, hists = l3_build_levels(cfg["l3_levels"], cfg["l3_levels"])
        results["capacity"] = capacity_bound_check(levels, rc)
        # 2D-test reference gate on N <= 5 (all) and N = 6 (all flagged non-2D + random subset)
        ref_ok = True
        n_ref = 0
        for n in (4, 5, 6):
            D = levels[n]
            fl = ((poset_keys(D) >> 4) & 1)
            idx = list(range(D.shape[0])) if n < 6 else sorted(set(np.nonzero(fl == 0)[0].tolist())
                                                               | set(np.random.default_rng([BASE_SEED, 6]).choice(D.shape[0], 120, replace=False).tolist()))
            for i in idx:
                ref_ok &= two_dim_reference([int(x) for x in D[i]]) == bool(fl[i])
                n_ref += 1
        rc.add("L3-gate vectorised 2D-order test (Golumbic implication classes) equals the brute-force realiser search",
               ref_ok and n_ref > 0, True, "%d posets: all with N = 4, 5; at N = 6 all flagged non-2D plus 120 random ones" % n_ref,
               claims=["C3-N4"])
        timing["main_process_before_pool"] = time.time() - ts

        td = time.time()
        direct_h, direct_last = direct_labelled_histograms(cfg["n_direct"])
        timing["main_process_direct_enumeration"] = time.time() - td
        tasks = build_tasks(cfg, levels, direct_last, mode)
        print("\n[pool] %d tasks on %d worker processes" % (len(tasks), workers))
        sys.stdout.flush()
        collected = {k: [] for k in TASK_FUNCS}
        errors = []
        tp = time.time()
        done = 0
        last = time.time()
        with mp.Pool(workers) as pool:
            for res in pool.imap_unordered(dispatch, tasks, chunksize=1):
                done += 1
                if res["kind"] == "error":
                    errors.append(res)
                    print("  TASK FAILED: %s\n%s" % (res["_task"], res["traceback"]))
                    continue
                collected[res["_task"]].append(res)
                timing[res["_task"]] = timing.get(res["_task"], 0.0) + res["_seconds"]
                if time.time() - last > 60.0 or done == len(tasks):
                    print("  [pool] %d / %d tasks done, %.0f s" % (done, len(tasks), time.time() - tp))
                    sys.stdout.flush()
                    last = time.time()
        timing["pool_wall"] = time.time() - tp
        rc.add("G1 every worker task completed without an exception", len(errors) == 0 and len(tasks) > 0, True,
               "%d tasks, %d errors%s" % (len(tasks), len(errors), "" if not errors else ": " + "; ".join(
                   "%s %s: %s" % (e["_task"], e["args"], e["traceback"].strip().splitlines()[-1]) for e in errors[:5])),
               data={"n_tasks": len(tasks), "errors": errors})
        if not errors:
            ta = time.time()
            if cfg["l3_pool"]:
                nlast = cfg["l3_levels"] + 1
                hl: dict = {}
                nchild = 0
                for r in collected["l3"]:
                    nchild += r["children"]
                    for k, c in r["hist"].items():
                        hl[k] = hl.get(k, 0) + c
                require(nchild == sum(hl.values()), "pool enumeration: histogram total differs from the number of children")
                hists[nlast] = hl
            results["l1"] = l1_bilayer(mode, rc, collected["bilayer_enum"], collected["l1b"])
            results["l1_all_two_level"] = l1_all_two_level(mode, rc, collected["all2"])
            results["l1_integral"] = l1_integral_analyse(collected["integral"], rc)
            if cfg["direct_pool"]:
                hd: dict = {}
                for r in collected["direct"]:
                    for k, c in r["hist"].items():
                        hd[k] = hd.get(k, 0) + c
                direct_h[cfg["n_direct"] + 1] = hd
            results["l3"] = l3_analyse(hists, rc, direct_h, results["capacity"]["rows"])
            results["l2"] = l2_analyse(collected["l2_exact"], sorted(collected["thin"], key=lambda t: (t["n2"], t["n3"])),
                                       collected["kr_sample"], collected["conditional"], rc)
            results["l4"] = l4_analyse(collected["sprinkle"], collected["kr_sample"], rc)
            timing["main_process_analysis"] = time.time() - ta
    except Exception:
        tb = traceback.format_exc()
        print("\nINTERNAL EXCEPTION (recorded as a hard failure):\n" + tb)
        rc.add("G2 the run completed without an internal exception", False, True, tb.strip().splitlines()[-1],
               data={"traceback": tb})
    return finish(mode, workers, output, t0, rc, results, timing, cfg, script_sha)


def finish(mode, workers, output, t0, rc: Receipt, results, timing, cfg, script_sha) -> dict:
    import scipy
    import sympy
    import mpmath
    import networkx
    complete = all(k in results for k in ("l1", "l1_all_two_level", "l1_integral", "l2", "l3", "l4", "flat_families",
                                          "block_families", "capacity", "literature_arithmetic"))
    claims = []
    if complete:
        try:
            claims = build_claims(results, mode)
        except Exception:
            tb = traceback.format_exc()
            print("\nINTERNAL EXCEPTION while writing the claims (recorded as a hard failure):\n" + tb)
            rc.add("G3 the claims registry was generated from the results", False, True, tb.strip().splitlines()[-1],
                   data={"traceback": tb})
    elif not any(c["hard"] and c["passed"] is not True for c in rc.checks):
        rc.add("G3 the claims registry was generated from the results", False, True,
               "results are incomplete (%s); no claims are made" % sorted(results))
    # every check must point to existing claims and every claim's check keys must exist
    if claims:
        ids = {c["id"] for c in claims}
        names = [c["name"] for c in rc.checks]
        bad_refs = sorted({cid for c in rc.checks for cid in c["claims"] if cid not in ids})
        missing = sorted({k for c in claims for k in c["receipt_keys"] if k.startswith("checks: ")
                          and not any(n == k[8:] or n.startswith(k[8:] + " ") for n in names)})
        rc.add("G4 registry consistency: every check refers to existing claim ids and every 'checks:' key of a claim "
               "matches a check of this run", not bad_refs and not missing, True,
               "unknown claim ids referenced by checks: %s; claim keys without a check: %s" % (bad_refs or "none", missing or "none"))
    tally = rc.tally()
    sha = script_sha
    sha_end = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()
    rc.add("G5 the script file did not change during the run (sha256 at start equals sha256 at the end)", sha == sha_end, True,
           "sha256 at start %s; the receipt records the hash taken at the start" % sha[:16])
    tally = rc.tally()
    receipt_path = Path(output) if output else HERE / RECEIPT_BY_MODE[mode]
    runtime = time.time() - t0
    caveats = [
        "All path sums are over LABELLED posets; where layers are used the layer assignment is fixed. Unlabelled sums were not computed.",
        "Three-layer classes are the transitive-closure ensemble (bottom-top relations only through a common middle "
        "neighbour); the Dhar variant (all bottom-top pairs related) was computed for BD4 only.",
        "Exact complete-class sums in KR proportions stop at N = 16 (the (5,10,4) class of the full tier is near-KR, not in KR "
        "proportions); the terms N_{J>0} are large there. Nothing is implied for the asymptotic regime (N >> 100). The "
        "published asymptotic claim for typical KR orders with the full action is neither confirmed nor contradicted.",
        "Tail-family and block-family results are exact statements about SUB-FAMILIES. That their contributions are not "
        "cancelled inside a complete class or in the full path sum is not shown (C3-OPEN3).",
        "The thin-limit result concerns classes with entropy linear in N.",
        "Only unsmeared actions at l = l_p without boundary terms; the smeared (non-local) action used in Monte Carlo "
        "studies was not examined.",
        "Sprinklings are fixed-N flat Alexandrov intervals; the sprinkling measure is not the path-sum measure. Local "
        "slopes and effective exponents are finite-size numbers with bootstrap standard errors (i.i.d. samples, 300 "
        "resamples); no fit window was selected (all sizes of the mode are used). In quick mode there are two sizes and "
        "no pass criterion is attached.",
        "All statistical errors are standard errors over independent samples (no Markov chains are used in this lab).",
        "Recalled, not sourced: the OEIS A001035 / A006455 values, the Myrheim-Meyer ordering-fraction formula, "
        "Hiraguchi's inequality, Golumbic's criterion. Each is cross-checked by computation. Typed-in benchmarks from the "
        "verifier's report (class sums at z = -1, height classes at N = 7, 2D-order counts) are labelled as such and are "
        "never inputs.",
        "Reading 'finite per-horizon interface capacity kappa' as a bound on the number of covering relations per element "
        "is this lab's interpretation of the program's clause.",
        "Literature: two papers were read by the verifier as page images, four through a summarising tool, two at "
        "abstract level; in the repair only arXiv:2009.07623 pp. 7-13 were read again (page images). All literature "
        "statements are paraphrases. The sentence about height-3 fractions attributed by the builder to arXiv:1504.05902 "
        "was not located by the verifier and is no longer used as a benchmark.",
        "The continuum-integral computation (C3-R1c) covers M <= %s only and does not determine the M-dependence of the "
        "integral; the error estimate of Loomis-Carlip leading to 1.759 was not rederived." % (max(cfg["integral_M"]),),
        "The weighted enumeration at N >= 8 was not independently recomputed, neither by the verifier (who did N <= 7) nor "
        "here (the ported direct enumerator covers N <= 7 in the full tier, N <= 6 otherwise, check L3a''); it shares the "
        "verified code path and reproduces the recalled OEIS totals.",
        "The pass criteria of the soft checks L4-ii and L2i are the builder's, fixed before the audit; the criteria of "
        "L1-int-b/c/d, L4-iii(e), L4-iii(f), L2f', L2g', L2h', L2j' were written during the repair, after the builder's "
        "and the verifier's numbers were known, as loose descriptive bounds (they are not tuned selections). L2j' was "
        "first written as '|ln|Z|/n1 - ln max|Phi|| < 0.05'; the first quick run showed this to be mis-specified (the "
        "excess is ln|C|/n1, not small at n1 = 32) and it was replaced by the rigorous bound plus a decrease criterion.",
    ]
    not_done = [
        "No exact complete-class sum in KR proportions beyond N = 16 ((5,10,5) needs about 1e9 type compositions).",
        "No numerical confirmation of the asymptotic link-action reduction for typical KR orders: the conditional method "
        "stops at n2 = 24 (N = 48), short of the N of order 100 where N_{J>0} dies out.",
        "No proof or disproof that the constant-action families survive in the full path sum.",
        "No unlabelled path sums, no smeared actions, no curved or non-interval sprinklings, no boundary terms, no "
        "Poisson-distributed N.",
        "No estimate of the characteristic function of the sprinkled ensemble below the sampling floor; only its second moment.",
        "The infimum over couplings of the best block-family rate is evaluated on a grid only (positivity is proved, the "
        "value is not).",
        "The M-dependence of the continuum integral of arXiv:1709.00064 was not determined.",
        "arXiv:2311.18238 and 1504.05902 were read at abstract level only; Kleitman-Rothschild, Dhar and "
        "Promel-Steger-Taraz were not read. The internal equations of arXiv:2209.00327 Sec. 4 were not rederived.",
        "No independent recomputation of the N = 8, 9 enumerations and of the (5,10,4) class sum by a second code "
        "(internal exact gates only: integrality, OEIS totals, first moment, link-action binomial, sampling).",
    ]
    out = {
        "meta": {"script": SCRIPT_NAME, "script_sha256": sha, "script_sha256_taken": "at the start of the run (check G5)",
                 "part": "C3",
                 "assignment": "Lemma C, part C3: Lorentzian phase interference with Benincasa-Dowker-type actions versus the "
                               "entropic (Kleitman-Rothschild) classes",
                 "mode": mode, "workers": workers,
                 "seeds": {"base_seed": BASE_SEED, "default_seed": DEFAULT_SEED,
                           "scheme": "numpy default_rng([base_seed, tag, ...]) per task: tag 1 = KR sampling (N, n1, n2), "
                                     "2 = conditional (N), 3 = sprinkling (d, N, block), 5 = bootstrap, 6 = 2D-test subset, "
                                     "8 = random 2D orders, "
                                     "77 = tail families, 90 = kernel gates. Results do not depend on the number of workers."},
                 "versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
                              "sympy": sympy.__version__, "mpmath": mpmath.__version__, "networkx": networkx.__version__},
                 "platform": platform.platform(), "runtime_s": runtime,
                 "runtime_breakdown_s": {k: float(v) for k, v in timing.items()},
                 "receipt": receipt_path.name, "receipt_by_mode": RECEIPT_BY_MODE,
                 "complete_run": bool(complete), "config": cfg,
                 "grades": list(GRADES)},
        "claims": claims,
        "checks": rc.checks,
        "dimension_inputs": DIMENSION_INPUTS,
        "caveats": caveats,
        "not_done": not_done,
        "open_statements": OPEN_STATEMENTS,
        "disputes": build_disputes(results),
        "check_tally": tally,
        "literature": LITERATURE,
        "changes_after_verification": CHANGES_AFTER_VERIFICATION,
        "results": results,
    }
    out = jsonable(out)
    receipt_path.write_text(json.dumps(out, indent=1, ensure_ascii=True, allow_nan=False), encoding="ascii")
    print("\n" + "=" * 100)
    print("receipt: %s" % receipt_path)
    print("mode %s   workers %d   wall clock %.1f s   claims %d   checks %d" % (mode, workers, runtime, len(claims), len(rc.checks)))
    for name in tally["hard_failures"]:
        print("HARD FAILURE: %s" % name)
    for name in tally["soft_failures"]:
        print("soft failure: %s" % name)
    print("hard checks: %d passed, %d failed" % (tally["hard_passed"], tally["hard_failed"]))
    print("soft checks: %d passed, %d failed%s" % (tally["soft_passed"], tally["soft_failed"],
                                                   "" if not tally["soft_failures"] else " (named above)"))
    print("informational records (no pass criterion, not counted as passed): %d" % tally["informational"])
    sys.stdout.flush()
    return out


def build_disputes(results: dict) -> list:
    """Points on which the repair does not follow the verifier's report literally (with evidence)."""
    out = []
    rows = [r for r in _g(results, "l1_integral", "rows", default=[]) if r.get("label") == "2"]
    rows = sorted(rows, key=lambda r: r["M"])
    vals = ", ".join("%s (M = %d)" % (fmt(r["M|I|_tanh_sinh"], 3), r["M"]) for r in rows)
    if len(rows) >= 2:
        mi = [r["M|I|_tanh_sinh"] for r in rows]
        var_txt = ("; it varies by a factor %s over this range (I(beta') = e^{-i beta' M} times a real number by the "
                   "symmetry x -> 1-x, and that real number changes with M)" % fmt(max(mi) / min(mi), 3))
    else:
        var_txt = " (one value of M in this mode: no statement on the M-dependence)"
    out.append({
        "item": "Verifier, C3-R1 evidence and cross-part note 4: the continuum integral of arXiv:1709.00064 eq. (4.7) 'is "
                "endpoint dominated, O(1/M), for both signs of tan beta'.",
        "position": "No disagreement on any number (the verifier's values are reproduced). 'O(1/M)' is consistent with the "
                    "data as an upper bound (M|I| stays below 1 at every M computed), but M|I| is not constant, so the claims "
                    "state only what is computed: inside the window the integral is not exponentially small for either sign "
                    "of tan, with M|I| of order 1e-2 to 3e-1; no scaling law and no statement on its origin (end points) is "
                    "asserted (C3-R1c: the M-dependence was not determined).",
        "evidence": "M|I| at beta' = 2: %s%s. See results.l1_integral.rows." % (vals or "n/a", var_txt)})
    out.append({
        "item": "Verifier, grade change for C3-T2: 'THEOREM for the formula and the 3^N bound; NUMERICAL for sharpness of the "
                "threshold' (the alternative offered in the required change was to add the short proof).",
        "position": "The alternative was taken: proof P3(ii) (theta-function limit of the normalised sum) is in the docstring, "
                    "so C3-T2 stays THEOREM as a whole. The numerical check L1e' of the limit is supporting evidence only.",
        "evidence": "Docstring proof P3(ii); soft check L1e' (relative deviation from the theta constant below 5/N, decreasing "
                    "in N); hard checks L1e, L3b."})
    out.append({
        "item": "Verifier, code defect 7 (G0 cross-check skipped on ImportError): 'make the skip a hard failure or print it "
                "in the final summary line'.",
        "position": "Second option taken: an import failure of the existing program lab is recorded as a FAILED SOFT check and "
                    "named in the last lines of stdout. It is not hard because the independent bit-mask gate G0' validates "
                    "the same kernel without that file; by the uniform contract the exit status reflects hard checks only.",
        "evidence": "kernel_gates(): checks G0 and G0'."})
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Lemma C3: Lorentzian phase interference versus the entropic classes")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--quick", action="store_true", help="seconds; smoke test of every code path")
    g.add_argument("--standard", action="store_true", help="a few minutes (default)")
    g.add_argument("--full", action="store_true", help="production tier, about 20-25 minutes with 3 workers")
    ap.add_argument("--workers", type=int, default=DEFAULT_WORKERS, help="worker processes (default %d)" % DEFAULT_WORKERS)
    ap.add_argument("--output", type=str, default=None, help="receipt path (default: by mode, see the module docstring)")
    ap.add_argument("--seed", type=int, default=None, help="override the base seed; only together with --output")
    a = ap.parse_args()
    if a.seed is not None:
        if a.output is None:
            ap.error("--seed requires --output (a non-default seed must not overwrite a default receipt)")
        global BASE_SEED
        BASE_SEED = a.seed
    mode = "full" if a.full else ("quick" if a.quick else "standard")
    if a.output is not None:
        target = Path(a.output).resolve()
        for other, name in RECEIPT_BY_MODE.items():
            if other != mode and target == (HERE / name).resolve():
                ap.error("--output points to the default receipt of mode '%s'; no mode may overwrite another mode's receipt" % other)
    out = run(mode, a.workers, a.output)
    return 1 if out["check_tally"]["hard_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
