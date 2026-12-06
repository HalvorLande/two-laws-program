#!/usr/bin/env python3
"""Lemma B(3), part B1: reflection positivity of the (M10-dressed) causal-slice transfer matrix.

Run
---
  python lemma_b_transfer.py [--quick | --standard | --full] [--workers N] [--output PATH]
  API:  run(mode='standard', workers=None, output=None) -> dict   (the receipt; also written to disk)

Receipts (no mode ever overwrites another mode's receipt):
  --full      lemma_b_transfer_results.json            (canonical receipt)
  --standard  lemma_b_transfer_results_standard.json
  --quick     lemma_b_transfer_results_quick.json
Exit status is non-zero if and only if a HARD check fails (an unhandled exception in a section is recorded
as a failed hard check; the partial receipt is still written).  ASCII output only.  Deterministic seeds.

Receipt layout
--------------
  meta               script name, sha256 of this file, mode, workers, seeds, library versions, runtime_s
  claims             the graded registry: {id, statement, grade, scope, evidence, receipt_keys, declared_grade,
                     status}.  Every claim carries exactly one grade:
                       THEOREM                 proved below in this docstring and/or exactly verified
                                               (exact arithmetic, exhaustive enumeration)
                       NUMERICAL               reproducible numerics inside a stated truncation
                       LITERATURE              quoted from a named source, NOT recomputed
                       REFUTED_OR_OBSTRUCTION  a statement of the program / of the brief shown false, or a
                                               genuine obstruction
                       OPEN                    not established
                     A claim whose supporting checks were not executed in the chosen mode, or failed, is
                     regraded OPEN automatically in that receipt ('status' says why, 'declared_grade' keeps
                     the grade it has when its checks pass).  Statement texts take their numbers from the run.
  checks             {name, passed: true|false|null, hard, detail, kind, value, tolerance}.  Checks carry NO
                     grade.  kind = exact | numerical | gate | info.  passed = null means informational and is
                     never counted as passed.  hard = false marks a soft (platform-dependent) check.
  literature         what was quoted, from where, and how far it was verified (never counted as a check)
  open_statements    precise statements that remain unproven
  dimension_inputs   every place where a dimension, a topology or a target geometry enters as an input
  summary            numbers of hard / soft / informational checks, claims by grade, claims regraded OPEN
  corrections_to_first_version   statements of the builder's version that were withdrawn, reworded or regraded
  caveats, not_done, disputes, sections (the data)

Conventions
-----------
1+1 causal strip between circles of lengths l1 (below) and l2 (above): a cyclic word of l1
up-triangles (base below) and l2 down-triangles (base above).  K(l1,l2) = C(l1+l2,l1)/(l1+l2)
is the sum over unlabelled strips of 1/|Aut|;  the marked propagator is l1*K = C(l1+l2-1,l1-1).
g = exp(-lambda) is the weight per triangle.  States |l> of an unmarked loop have norm
<l|l'> = delta/l (symmetry factor), so the transfer operator in the orthonormal basis sqrt(l)|l>
is  T(l1,l2) = sqrt(l1 l2) g^(l1+l2) K(l1,l2).

PROOFS (the THEOREM claims of the registry; machine checks are named in brackets)
==================================================================================

[P1] Strip counting (claim B1.E1.enumeration).  Let W be the set of linear words with l1 letters u and l2
letters d, |W| = C(n,l1), n = l1+l2.  A fully labelled strip is an orbit of the rotation group Z_n on triples
(word, a, b), a in Z_l1, b in Z_l2 the labels of the first u and the first d; a rotation that fixes a triple
fixes the position of the triangle carrying lower label 0, hence is trivial: the action is free and there are
l1 l2 C(n,l1)/n labelled strips.  The same argument with one label gives l1 C(n,l1)/n = C(n-1,l1-1) marked
strips.  Without labels, orbit counting gives sum_{necklaces} 1/|Stab| = |W|/n = K(l1,l2).  [E1.enum.*]

[P2] Positivity in 1+1 (claim B1.E1.positivity).  (i) K(i,j) = (i+j-1)!/(i! j!) = int_0^inf (t^i/i!)(t^j/j!)
e^(-t) dt/t is the Gram matrix of the linearly independent functions t^i/i! in L^2((0,inf), e^(-t) dt/t), so
every finite section is positive definite, and so is diag(g^l) K diag(g^l) for real g != 0.  (ii) Since
C(l2-1,k-1)/k = C(l2,k)/l2, Vandermonde's identity gives sum_k C(l1-1,k-1) C(l2-1,k-1)/k = C(l1+l2-1,l1)/l2
= K(l1,l2): K = P diag(1/k) P^T with P(l,k) = C(l-1,k-1) unit lower triangular; the LDL^T pivots are 1/k and
det K_L = 1/L! for every L.  This rank-one decomposition is Ambjorn-Jurkiewicz-Loll, hep-th/0105267 App. 2
eq. (90)-(92) (k = number of runs); it is not new.  [E1.gram.gamma_integral, E1.ldl.*]

[P3] Marked kernel (claim B1.E1.marked_kernel).  M = diag(l) K_g, so <u, M v> in l^2(weight 1/l) equals
u^T K_g v, symmetric and positive by [P2].  [E1.marked.detailed_balance]

[P4] Spectrum in 1+1 (claim B1.E2.exact_spectrum), g < 1/2, F = (1-sqrt(1-4g^2))/(2g), i.e. g/(1-gF) = F.
With psi(l) <-> y chi(y) (generating function) the marked matrix acts as chi -> phi'(x) chi(phi(x)),
phi(x) = g/(1-gx) (Ambjorn-Loll eq. (18)); phi has the attracting fixed point F with phi'(F) = F^2 and
u = (x-F)/(x-1/F) linearises it: u(phi(x)) = F^2 u(x).  Hence chi_n = u' u^n is an eigenfunction with eigenvalue
F^(2(n+1)), analytic in |x| < 1/F (> 1), so the eigenvector is in l^2 [E2.exact.eigenfunctions].  Completeness:
T is positive ([P2]) and trace class with Tr T = sum_l g^(2l) C(2l-1,l-1) = F^2/(1-F^2) = sum_n F^(2(n+1))
[E2.exact.trace_completeness]; the trace of a positive trace-class operator is the sum of all its eigenvalues
with multiplicity, the eigenvalues found already exhaust it, so there are no others and each is simple.  T is
injective on l^2 (its quadratic form is the squared L^2((0,inf), e^(-t)dt/t)-norm of the entire function
sum_l c_l sqrt(l) (g t)^l/l!, see [P2]; it vanishes only for c = 0), so 0 is in the spectrum only as the
accumulation point of the eigenvalues and H = -log T is defined with the equidistant spectrum
E_n = 2(n+1) arccosh(1/(2g)).  Second-moment cross-check: Tr T^2 = F^4/(1-F^4), coefficient of g^(2n) equal to
C(2n-2,n-2) [E2.exact.second_moment].
g = 1/2 (Schur test).  For every l1 >= 1 and 0 < g <= 1/2:  sum_{l2>=1} l2 K(l1,l2) g^(l1+l2) F^(l2-1)
= g^(l1+1) sum_{m>=0} C(l1+m,l1) (gF)^m = (g/(1-gF))^(l1+1) = F^(l1+1), i.e. the positive vector
p_l = sqrt(l) F^(l-1) satisfies T p = F^2 p entrywise.  T has non-negative entries, so by the Schur test
||T|| <= F^2; at g = 1/2 (F = 1, p_l = sqrt(l) not in l^2) this gives ||T|| <= 1, and ||T(1/2)|| >=
sup_{g<1/2} ||T_L(g)|| = 1 by monotonicity of the entries in g.  [E2.exact.schur_test_identity]
g > 1/2: <e_l, T e_l> = g^(2l) C(2l,l)/2 >= (4g^2)^l/(2(2l+1)) -> infinity: unbounded.
[E2.exact.unbounded_above_one_half]
Continuum operators (claim B1.E2.continuum_hamiltonian).  With t = 2 sqrt(Lambda) L and psi = t e^(-t/2) y(t),
(-L d^2/dL^2 + Lambda L - 2 sqrt(Lambda)(n+1)) psi = -2 sqrt(Lambda) t e^(-t/2) [t y'' + (2 - t) y' + n y]: the
eigen-equation is the Laguerre equation with alpha = 1, whose polynomial solutions are L_n^(1)(t) (standard).
[E2.exact.continuum_hamiltonian: this identity for symbolic n and generic y, and the residuals for n <= 4]

[P5] Fixed-geometry gauge dressing (claims B1.E3a.*).  G compact, Haar probability measure, k a continuous
class function with k(U^-1) = conj k(U), k = sum_r d_r c_r chi_r, c_r = (1/d_r) int k conj(chi_r) real;
(Kf)(U') = int k(U' U^-1) f(U) dU.
(a) Kernel criterion.  chi_r(U'U^-1) = sum_ab D^r_ab(U') conj D^r_ab(U) and Schur orthogonality give
K D^s_mn = c_s D^s_mn for every matrix element.  By the Peter-Weyl theorem (standard, cited, not
machine-checked) the D^s_mn span L^2(G), so K is diagonal with eigenvalue c_s on the d_s^2-dimensional
isotypic block: K >= 0 on L^2(G) iff all c_s >= 0.  [exact check on the finite non-abelian group S_3:
E3a.kernel_criterion_S3]
(b) Product lattice (the SAME spatial graph on every time slice; this is an assumption), temporal gauge:
the one-slab kernel is exp(-V/2) [tensor product over spatial links of K] exp(-V/2), V a bounded real
gauge-invariant multiplication operator.  Sufficiency: all c_r >= 0 implies the kernel is >= 0 on the whole
link space, a fortiori on gauge-invariant states.  Necessity holds on the UNPROJECTED link space (if c_0 > 0).
(c) Gauge-invariant states.  The tensor product of the K commutes with gauge transformations and acts on the
summand of L^2(G^links) labelled by irreps r_l on the links as the scalar prod_l c_(r_l).  The gauge-invariant
subspace is the sum of the invariant parts of these summands, non-zero exactly for the admissible labellings
(spin networks: an invariant tensor exists at every site).  Conjugation with exp(-V/2) is a congruence inside
the invariant subspace.  Hence: the physical one-slab kernel is >= 0  iff  prod_l c_(r_l) >= 0 for every
admissible labelling.  [E3a.spin_network_product_S3_loops, E3a.spin_network_product_S3_theta,
E3a.spin_network_product_U1_loops]
(d) Bipartite exception.  G = U(1) or SU(2), Wilson weight exp(beta Re chi_fund): k_(-beta)(U) = k_beta(-U),
so c_r(-beta) = eps(r) c_r(beta), eps(r) = +-1 the value of the central element -1 in r.  A gauge
transformation by -1 at one site multiplies the r-summand by the product of eps over the links at that site,
so in an admissible labelling the links with eps = -1 have even degree at every site: they form an
edge-disjoint union of cycles.  On a bipartite spatial graph every cycle is even, hence
prod_l c_(r_l)(-beta) = prod_l c_(r_l)(|beta|) >= 0: link reflection positivity does NOT fail at beta < 0 on
gauge-invariant states of a bipartite lattice.  It does fail when an odd cycle exists (triangulated slices):
the fundamental loop on a cycle of odd length L has prod = c_fund^L < 0.
(e) Tensor powers.  For beta >= 0, exp(beta Re chi_rho) = sum_n (beta/2)^n/n! (chi_rho + conj chi_rho)^n has
non-negative character coefficients, because tensor products decompose with non-negative integer
multiplicities.  [closed forms against quadrature and tensor-power series: E3a.wilson_coefficients_U1_SU2,
E3a.wilson_coefficients_SU3]

[P6] Dynamical 1+1 geometry (claims B1.E3b.*).
Strip lemma: with links on all edges and a real class weight w = sum_r d_r c_r chi_r per triangle,
int chi_r(XU) chi_s(U^-1 Y) dU = delta_rs chi_r(XY)/d_r glues the l1+l2 triangles of a strip pairwise and the
last integration closes the annulus: the strip amplitude is sum_r c_r^(l1+l2) chi_r(H_lower) conj chi_r(H_upper)
[E3b.strip_integration_lemma: exact brute force for S_3].  Hence the dressed transfer matrix is the direct sum
over r of G_r K G_r, G_r = diag((g c_r)^l): a congruence of K for either sign of c_r, so it is positive
semidefinite for every real class weight ([P2]) and positive definite iff no c_r vanishes
[E3b.dressed_T_per_triangle].
Causal-link (diamond) model: transports on time-like links only, one class weight w_D = sum_r d_r b_r chi_r per
causal diamond (= per space-like edge).  DEFINITION: the dressed transfer matrix of sector r is the operator
M_r whose powers reproduce the time-periodic amplitudes, Z_T = sum_r Tr[M_r^T] for all T;
M_r = D K_g B_r, D = diag(l), B_r = diag(b_r^l) [E3b.diamond_model_factorisation: exact brute force].  M_r is not
symmetric; for b_r >= 0 it has the same non-zero spectrum as the manifestly positive semidefinite symmetrised
form S_r = (D B_r)^(1/2) K_g (D B_r)^(1/2); in general K_g (D B_r) K_g is congruent to D B_r = diag(l b_r^l)
(Sylvester), so for b_r < 0 every odd l gives a negative direction and no positive semidefinite operator can
reproduce the traces (odd slice lengths occur).  Hence: positive semidefinite iff all b_r >= 0
[E3b.diamond_model_positivity].

[P7] 2+1 (claims B1.E4.*; computer-assisted: exact GIVEN the exhaustive enumerations, whose correctness rests
on the gates E4.gate.*).  Model (Ambjorn-Jurkiewicz-Loll hep-th/0105267): states = unlabelled simplicial
triangulations g of S^2 with <g|g'> = delta/C(g); <g2|T|g1> = sum over simplicial manifolds with boundary
g1 u g2 built from (3,1), (2,2), (1,3) tetrahedra, weight exp(-dS)/C(T).  The action is linear in the
f-vector and the number of time-like links is 2 + (F1+F2)/2 + N22, so exp(-dS) = f(g1) f(g2) x^N22 with one
real parameter x > 0, the fugacity of (2,2)-tetrahedra.  Orbit counting gives sum_T x^N22/C(T) =
X(g1,g2;x)/(C(g1)C(g2)) with X the generating polynomial of LABELLED sandwiches between fixed labelled
representatives.  In the orthonormal basis sqrt(C(g))|g> the matrix of T is D X D with D diagonal and positive,
so T is positive semidefinite on the span of a finite set of states iff the matrix of polynomials X(x) is.
(a) Block of the states with <= 5 vertices: complete polynomials; det has only non-negative coefficients, so
the 2x2 block is positive definite for every x > 0 [E4.block_2x2_positive_all_x].
(b) Headline.  Let X(x) be the 4x4 block of the four triangulations with <= 6 vertices (the complete space
H^(8)), X_ij = sum_{k>=4} a_ij^(k) x^k, and d_S(x) the principal minor on a subset S of the states.  Treat every
coefficient a_ij^(k) with k >= 8 as an independent unknown.  The lowest-order coefficients of all 15 principal
minors are then free of the unknowns and have the signs: d_S > 0 for |S| = 1, 2, 3 and d_{1234} =
-25,878,528 x^23 (1 + O(x)) [E4.symbolic_minors_unknown_orders: exact integers, unknowns symbolic].  Each d_S is a
polynomial in x, so its sign for all sufficiently small x > 0 is the sign of its lowest coefficient; by
Jacobi's signature rule (nested leading minors +,+,+,-, in every one of the 24 orders) X(x) then has exactly
one negative eigenvalue.  X is a principal block of the matrix of T on H^(N) for every N >= 8, so T has a
negative direction there.  The argument gives NO explicit x_0: the threshold depends on the unknown higher
coefficients.  [also: explicit witness vector, series pivots with tracked truncation order, cap-7 rerun]
(c) States with 7 vertices and a second negative direction (only in --full).
Completeness of the 7-vertex state list.  A simplicial 2-sphere with n vertices has 3n - 6 edges, so the mean
degree is 6 - 12/n < 6 and some vertex v has degree d <= 5.  Its link is a d-cycle w_1..w_d; an edge w_i w_j
between non-consecutive link vertices (an 'outer chord') is drawn in the disc complementary to the star of v,
so outer chords do not cross.  d = 3: deleting v and adding the face w_1 w_2 w_3 gives a simplicial sphere
(for n >= 5).  d = 4: w_1 w_3 and w_2 w_4 cannot both be outer chords (they would cross); delete v and add a
diagonal that is not an outer chord.  d = 5: two diagonals of a pentagon either cross or share an endpoint,
so there are at most two outer chords and, after renumbering, they are among {w_1 w_3, w_1 w_4}; the fan from
w_2 (diagonals w_2 w_4, w_2 w_5) uses none of them; delete v and add that fan.
In every case the result is a simplicial sphere on n - 1 vertices from which the original is recovered by
inserting a vertex of degree 3 (into a face), 4 (into the quadrilateral around an edge) or 5 (into the
pentagon formed by three consecutive triangles at a vertex).  Hence every 7-vertex sphere is, up to
relabelling, an insertion into a labelled 6-vertex sphere, and the 6-vertex spheres are known by brute force.
[E4x.gate.seven_vertex_states_two_methods: all insertions, their isomorphism classes, and equality with the
independently computed flip closure]
Five-state block.  For the block on the four states of (b) and one 7-vertex state the nested leading minors
d_1..d_5, with every coefficient above the enumerated order kept symbolic, have unknown-free lowest
coefficients with signs (+,+,+,-,+): by Jacobi's rule exactly two negative eigenvalues for all sufficiently
small x > 0, and by Cauchy interlacing at least two negative directions of T on every H^(N), N >= 10.
[E4x.five_state_block_two_negative]
Nine-state table.  Symmetric elimination over truncated series with tracked precision and diagonal pivoting;
any sequence of non-vanishing diagonal pivots is an LDL^T factorisation over the field of Laurent series, so
the signs of the leading coefficients give the inertia, for small x > 0, of the principal block on the
eliminated states.  [E4x.nine_state_pivot_table]
(d) Explicit threshold.  A labelled sandwich between labelled spheres with n1 and n2 vertices is determined
by the apex of each of the 2 n1 - 4 lower triangles (n2 choices), the apex of each of the 2 n2 - 4 upper
triangles (n1 choices) and its set of (2,2)-tetrahedra, a subset of the (3 n1 - 6)(3 n2 - 6) pairs (lower
edge, upper edge).  Hence 0 <= a_ij^(k) <= B_ij(k) := n_j^(2 n_i - 4) n_i^(2 n_j - 4) C((3 n_i - 6)(3 n_j - 6), k),
and a_ij^(k) = 0 for k > (3 n_i - 6)(3 n_j - 6).  Let v(x) = a0 + x a1 be the witness and q_k the coefficients of
v^T X^(<=c) v, where X^(<=c) keeps the enumerated orders k <= c (c >= 7): q_4 = q_5 = q_6 = 0 > q_7.  Then for
0 < x <= x0:  v^T X v / x^7 <= q_7 + sum_{k>=8} max(q_k, 0) x0^(k-7) + sum_ij (|a0_i| + x0 |a1_i|)(|a0_j| + x0 |a1_j|)
sum_{k>c} B_ij(k) x0^(k-7), because every term after q_7 is a polynomial in x with non-negative coefficients.
If the right-hand side, evaluated exactly, is negative, X(x) has a negative direction for EVERY 0 < x <= x0.
[E4.certified_threshold]

Cited standard theorems used without proof: Peter-Weyl, Schur orthogonality, Jacobi's signature rule,
Sylvester's law of inertia, Cauchy interlacing, the Schur test, Lidskii's trace theorem, Descartes' rule of
signs (exact for real-rooted polynomials), the Laguerre equation.  Wagner's flip theorem is NOT needed (the
flip closure is only a cross-check of the insertion census).
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import math
import os
import platform
import shutil
import subprocess
import sys
import time
import traceback
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path

for _v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np
import scipy
import sympy as sp
import mpmath as mp
from scipy import linalg as sla
from scipy import special as ssp

HERE = Path(__file__).resolve().parent
STEM = "lemma_b_transfer"
RECEIPT_NAMES = {"full": STEM + "_results.json", "standard": STEM + "_results_standard.json",
                 "quick": STEM + "_results_quick.json"}
BUILD_DIR = HERE / "_build" / "b1_transfer"
SEED = 20261202
DEFAULT_WORKERS = 3

MODES = {
    "quick": dict(
        e1_lmax_enum=5, e1_L_exact=40, e1_L_gram=24, e1_float_L=(10, 20, 30, 40),
        e2_mp_L=40, e2_mp_dps=50, e2_mp_g=("1/4", "2/5"), e2_float_L=700,
        e2_a_list=(0.4, 0.2, 0.1), e2_conv_L=(50, 100, 200, 400), e2_half_L=(50, 100, 200, 400),
        e3_scan_step=1.0, e3_points=120, e3_block_L=10, e3_J2=6, e3_strip_nmax=5, e3_torus_emax=6,
        e4_nmax=6, e4_cap=7, e4_val_cap=5, e4_hi_cap=0, e4_pairs=("tet4-tet4",), e4_depth=2,
        e4_py_pairs=(("tet4", "tet4"), ("tet4", "bip5")), e4_py_cap={8: 7, 9: 6}, e4_py_full_tet=False,
        e4_relabel_pairs=(("bip5", "oct6"),), e4_alt_cap=7, e4_alt_plain_cap=6,
        e4_alt_full_pairs=("tet4-tet4",),
        e4_num_x=("1/1000000", "1/1000", "1/300", "1/100", "1/30", "1/10"),
        e4x_nmax=0, e4x_cap=0, e4x_val_cap=0, e4x_alt_cap=0, e4x_alt_hi_cap=0, e4x_depth=0, e4x_decisive=()),
    "standard": dict(
        e1_lmax_enum=6, e1_L_exact=60, e1_L_gram=40, e1_float_L=(10, 20, 30, 40, 50, 60),
        e2_mp_L=80, e2_mp_dps=80, e2_mp_g=("1/4", "2/5", "9/20"), e2_float_L=2000,
        e2_a_list=(0.4, 0.2, 0.1, 0.05), e2_conv_L=(50, 100, 200, 400, 800, 1600),
        e2_half_L=(50, 100, 200, 400, 800, 1600),
        e3_scan_step=0.5, e3_points=300, e3_block_L=14, e3_J2=8, e3_strip_nmax=6, e3_torus_emax=8,
        e4_nmax=6, e4_cap=8, e4_val_cap=6, e4_hi_cap=7,
        e4_pairs=("tet4-tet4", "tet4-bip5", "bip5-bip5"), e4_depth=2,
        e4_py_pairs=(("tet4", "tet4"), ("tet4", "bip5"), ("bip5", "bip5"), ("tet4", "oct6"),
                     ("oct6", "oct6"), ("sub6", "sub6")),
        e4_py_cap={8: 7, 9: 7, 10: 7, 11: 6, 12: 6}, e4_py_full_tet=True,
        e4_relabel_pairs=(("bip5", "oct6"), ("sub6", "sub6"), ("oct6", "sub6")),
        e4_alt_cap=8, e4_alt_plain_cap=7,
        e4_alt_full_pairs=("tet4-tet4", "tet4-bip5"),
        e4_num_x=("1/1000000", "1/1000", "1/300", "1/100", "1/30", "1/10"),
        e4x_nmax=0, e4x_cap=0, e4x_val_cap=0, e4x_alt_cap=0, e4x_alt_hi_cap=0, e4x_depth=0, e4x_decisive=()),
    # --full: tuned for about 70-75 core-minutes (roughly 25 min wall with 3 workers on an idle machine).
    # Measured CPU costs on the build machine (shared with other jobs): first enumerator on the 35 pairs with
    # a 7-vertex state to N22 <= 8 about 2000 s; second enumerator on 30 of them to N22 <= 7 about 750 s and
    # on the 5 pairs of the decisive five-state block to N22 <= 8 about 410 s; complete bip-bip polynomial by
    # the second enumerator about 450 s; base block to N22 <= 9 about 170 s; second enumerator on the ten base
    # pairs to N22 <= 8 (and plain mode to 7) about 150 s; complete <= 5-vertex polynomials, pruning gates and
    # the Python enumeration about 500 s; sections E1-E3 about 50 s.  The second enumerator on ALL 35 new
    # pairs to N22 <= 8 would cost a further 2500 s and is therefore not part of --full.
    "full": dict(
        e1_lmax_enum=7, e1_L_exact=120, e1_L_gram=60, e1_float_L=(10, 20, 30, 40, 50, 60, 80, 100),
        e2_mp_L=140, e2_mp_dps=120, e2_mp_g=("1/4", "2/5", "9/20", "12/25"), e2_float_L=3000,
        e2_a_list=(0.4, 0.2, 0.1, 0.05, 0.025), e2_conv_L=(50, 100, 200, 400, 800, 1600, 3000),
        e2_half_L=(50, 100, 200, 400, 800, 1600, 3000),
        e3_scan_step=0.25, e3_points=600, e3_block_L=20, e3_J2=12, e3_strip_nmax=6, e3_torus_emax=8,
        e4_nmax=6, e4_cap=9, e4_val_cap=6, e4_hi_cap=7,
        e4_pairs=("tet4-tet4", "tet4-bip5", "bip5-bip5"), e4_depth=3,
        e4_py_pairs=(("tet4", "tet4"), ("tet4", "bip5"), ("bip5", "bip5"), ("tet4", "oct6"), ("tet4", "sub6")),
        e4_py_cap={8: 7, 9: 7, 10: 7, 11: 6, 12: 6}, e4_py_full_tet=True,
        e4_relabel_pairs=(("bip5", "oct6"), ("sub6", "sub6"), ("oct6", "sub6"), ("oct6", "oct6")),
        e4_alt_cap=8, e4_alt_plain_cap=7,
        e4_alt_full_pairs=("tet4-tet4", "tet4-bip5", "bip5-bip5"),
        e4_num_x=("1/1000000", "1/1000", "1/300", "1/100", "1/30", "1/10"),
        e4x_nmax=7, e4x_cap=8, e4x_val_cap=6, e4x_alt_cap=7, e4x_alt_hi_cap=8, e4x_depth=3,
        e4x_decisive=("n7_3344466",)),
}


# ----------------------------------------------------------------------------------------------
# receipt plumbing
# ----------------------------------------------------------------------------------------------
def jsonable(o):
    if isinstance(o, (str, bool)) or o is None:
        return o
    if isinstance(o, Fraction):
        return str(o) if o.denominator != 1 else int(o.numerator)
    if isinstance(o, (int, np.integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        f = float(o)
        return f if math.isfinite(f) else repr(f)
    if isinstance(o, mp.mpf):
        return mp.nstr(o, 25)
    if isinstance(o, (sp.Basic,)):
        return str(o)
    if isinstance(o, dict):
        return {str(k): jsonable(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set, np.ndarray)):
        return [jsonable(v) for v in o]
    return str(o)


CHECK_KINDS = ("exact", "numerical", "gate", "info")


class Receipt:
    """Collects checks (ungraded), literature notes and open statements.  Grades live only in the claims
    registry (build_claims).  A sub-receipt created in a worker process is merged with absorb()."""

    def __init__(self, mode, echo=True):
        self.mode = mode
        self.echo = echo
        self.checks = []
        self.literature = {}
        self.open_statements = []
        self.log = []

    def _say(self, line):
        self.log.append(line)
        if self.echo:
            print(line, flush=True)

    def add(self, name, kind, value, tolerance, passed, hard=True, statement=None):
        """Record one check.  kind 'info' must have passed=None (never counted as passed); every other kind
        must carry a computed boolean."""
        assert kind in CHECK_KINDS, kind
        assert all(c["name"] != name for c in self.checks), "duplicate check name %s" % name
        if kind == "info":
            assert passed is None, "informational records carry no pass flag: %s" % name
            hard = False
        else:
            assert passed is not None, "a %s check needs a computed outcome: %s" % (kind, name)
            passed = bool(passed)
        rec = dict(name=name, passed=passed, hard=bool(hard), detail=statement or "", kind=kind,
                   value=jsonable(value), tolerance=jsonable(tolerance))
        self.checks.append(rec)
        tag = "info" if passed is None else ("ok  " if passed else ("FAIL" if hard else "SOFT-FAIL"))
        self._say("  [%s] %-9s %s" % (tag, kind, name))
        return passed

    def lit(self, name, data, statement):
        assert name not in self.literature, name
        self.literature[name] = dict(statement=statement, **jsonable(data))
        self._say("  [lit ] %-9s %s" % ("quoted", name))

    def open(self, name, statement):
        self.open_statements.append(dict(id=name, statement=statement))
        self._say("  [open] %-9s %s" % ("statement", name))

    def as_dict(self):
        return dict(checks=self.checks, literature=self.literature, open_statements=self.open_statements,
                    log=self.log)

    def absorb(self, other):
        """Merge the records of a sub-receipt (given as as_dict()) produced in a worker process."""
        for c in other["checks"]:
            assert all(d["name"] != c["name"] for d in self.checks), "duplicate check name %s" % c["name"]
            self.checks.append(c)
        for k, v in other["literature"].items():
            assert k not in self.literature, k
            self.literature[k] = v
        self.open_statements.extend(other["open_statements"])
        for line in other["log"]:
            self._say(line)

    def status(self, name):
        """True / False for an executed check, None for an informational record, 'missing' if not executed."""
        for c in self.checks:
            if c["name"] == name:
                return c["passed"]
        return "missing"

    @property
    def hard_failures(self):
        return [c["name"] for c in self.checks if c["hard"] and c["passed"] is False]

    @property
    def soft_failures(self):
        return [c["name"] for c in self.checks if (not c["hard"]) and c["passed"] is False]


# ----------------------------------------------------------------------------------------------
# E1  1+1 causal triangulations: enumeration, exact positivity
# ----------------------------------------------------------------------------------------------
def K_frac(i, j):
    return Fraction(comb(i + j, i), i + j)


def e1_enumerate_strips(lmax):
    """Brute-force enumeration of strip triangulations (cyclic words), three marking conventions.

    Definition.  A strip between a lower circle with l1 edges and an upper circle with l2 edges is
    a cyclic sequence of l1 up-triangles and l2 down-triangles glued along time-like edges.
      labelled : lower edges carry labels 0..l1-1 and upper edges 0..l2-1, cyclically increasing
                 along the strip; two labelled strips are equal iff the cyclic sequences of
                 (type,label) pairs agree.  Expected number  l1 l2 K(l1,l2).
      marked   : only the lower circle is labelled (= one marked entrance edge).
                 Expected number  l1 K(l1,l2) = C(l1+l2-1, l1-1)   (Ambjorn-Loll eq. (17)).
      unmarked : necklaces weighted by 1/|rotation stabiliser|.  Expected  K(l1,l2).
      runs     : unmarked weight restricted to necklaces with k runs of up-triangles.
                 Expected  C(l1-1,k-1) C(l2-1,k-1) / k   (Ambjorn-Jurkiewicz-Loll eq. (90)).
    """
    rows = []
    ok = dict(labelled=True, marked=True, unmarked=True, runs=True)
    for l1 in range(1, lmax + 1):
        for l2 in range(1, lmax + 1):
            n = l1 + l2
            labelled = set()
            marked = set()
            neck = {}
            for ups in combinations(range(n), l1):
                upset = set(ups)
                word = tuple(0 if i in upset else 1 for i in range(n))
                rots = [word[s:] + word[:s] for s in range(n)]
                canon = min(rots)
                if canon not in neck:
                    stab = sum(1 for r in rots if r == word)
                    runs = sum(1 for i in range(n) if word[i] == 0 and word[i - 1] == 1)
                    neck[canon] = (stab, runs)
                ucount = []
                dcount = []
                u = d = 0
                for t in word:
                    ucount.append(u)
                    dcount.append(d)
                    if t == 0:
                        u += 1
                    else:
                        d += 1
                for a in range(l1):
                    seq_m = tuple(((a + ucount[i]) % l1) if word[i] == 0 else l1 for i in range(n))
                    marked.add(min(seq_m[s:] + seq_m[:s] for s in range(n)))
                    for b in range(l2):
                        seq = tuple(((a + ucount[i]) % l1) if word[i] == 0 else l1 + ((b + dcount[i]) % l2)
                                    for i in range(n))
                        labelled.add(min(seq[s:] + seq[:s] for s in range(n)))
            unmarked = sum(Fraction(1, s) for s, _ in neck.values())
            byruns = defaultdict(Fraction)
            for s, k in neck.values():
                byruns[k] += Fraction(1, s)
            exp_lab = l1 * l2 * K_frac(l1, l2)
            exp_mark = comb(n - 1, l1 - 1)
            ok["labelled"] &= (len(labelled) == exp_lab)
            ok["marked"] &= (len(marked) == exp_mark)
            ok["unmarked"] &= (unmarked == K_frac(l1, l2))
            for k in range(1, min(l1, l2) + 1):
                ok["runs"] &= (byruns.get(k, Fraction(0)) == Fraction(comb(l1 - 1, k - 1) * comb(l2 - 1, k - 1), k))
            ok["runs"] &= (set(byruns) <= set(range(1, min(l1, l2) + 1)))
            rows.append(dict(l1=l1, l2=l2, labelled=len(labelled), marked=len(marked),
                             necklaces=len(neck), unmarked_weight=unmarked))
    return rows, ok


def ldl_exact(A):
    """Exact LDL^T (no pivoting) of a symmetric matrix of Fractions.  Raises on a zero pivot."""
    n = len(A)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        Lj = L[j]
        s = A[j][j] - sum(Lj[k] * Lj[k] * D[k] for k in range(j))
        if s == 0:
            raise ZeroDivisionError("zero pivot at %d" % j)
        D[j] = s
        Lj[j] = Fraction(1)
        LD = [Lj[k] * D[k] for k in range(j)]
        for i in range(j + 1, n):
            Li = L[i]
            Li[j] = (A[i][j] - sum(Li[k] * LD[k] for k in range(j))) / s
    return D, L


def e1_section(R, P):
    R._say("E1: 1+1 causal triangulations, exact positivity")
    out = {}
    t0 = time.time()

    # --- brute-force enumeration --------------------------------------------------------------
    rows, ok = e1_enumerate_strips(P["e1_lmax_enum"])
    out["enumeration"] = dict(lmax=P["e1_lmax_enum"], rows=rows)
    R.add("E1.enum.labelled_count", "exact", {"lmax": P["e1_lmax_enum"], "pairs": len(rows)}, "exact",
          ok["labelled"], statement="#labelled strips(l1,l2) = l1*l2*C(l1+l2,l1)/(l1+l2) for all l1,l2 <= lmax "
          "(brute force over cyclic (type,label) sequences)")
    R.add("E1.enum.marked_count", "exact", {"lmax": P["e1_lmax_enum"]}, "exact", ok["marked"],
          statement="#strips with labelled (=marked) lower circle = C(l1+l2-1,l1-1): coefficient of "
          "g^(l1+l2) x^l1 y^l2 in Ambjorn-Loll G(x,y;g;1)")
    R.add("E1.enum.unmarked_symmetry_weight", "exact", {"lmax": P["e1_lmax_enum"]}, "exact", ok["unmarked"],
          statement="sum over necklaces of 1/|Aut| = C(l1+l2,l1)/(l1+l2) =: K(l1,l2); K is NOT the number "
          "of necklaces but the 1/|Aut|-weighted count (e.g. K(2,2)=3/2 from 2 necklaces)")
    R.add("E1.enum.runs_refinement", "exact", {"lmax": P["e1_lmax_enum"]}, "exact", ok["runs"],
          statement="weight of necklaces with k runs = C(l1-1,k-1)C(l2-1,k-1)/k (AJL hep-th/0105267 eq. (90))")

    # --- generating function (Ambjorn-Loll eq. (17)) ------------------------------------------
    x, y, g = sp.symbols("x y g")
    G1 = g**2 * x * y / ((1 - g * x) * (1 - g * x - g * y))
    order = 9
    ser = sp.expand(sp.series(G1, g, 0, order + 1).removeO())
    poly = sp.Poly(ser, x, y, g)
    gf_ok = True
    nterms = 0
    for (i, j, k), c in poly.terms():
        nterms += 1
        gf_ok &= (k == i + j and i >= 1 and j >= 1 and c == comb(i + j - 1, i - 1))
    expected_terms = sum(1 for i in range(1, order) for j in range(1, order) if i + j <= order)
    gf_ok &= (nterms == expected_terms)
    R.add("E1.genfun.AL17", "exact", {"order_in_g": order, "terms": nterms}, "exact", gf_ok,
          statement="g^2 x y/((1-gx)(1-gx-gy)) = sum g^(l1+l2) C(l1+l2-1,l1-1) x^l1 y^l2 (series to stated order)")

    # --- two-step composition = weighted composition operator (Ambjorn-Loll eq. (18)) ----------
    G2 = (g * x / (1 - g * x)) * G1.subs(x, g / (1 - g * x))
    order2 = 10
    ser2 = sp.expand(sp.series(G2, g, 0, order2 + 1).removeO())
    poly2 = sp.Poly(ser2, x, y, g)
    comp_ok = True
    seen = 0
    for (i, j, k), c in poly2.terms():
        # explicit sum over the intermediate length l: k = i + 2l + j
        if (k - i - j) % 2 or k - i - j < 2 or i < 1 or j < 1:
            comp_ok = False
            continue
        l = (k - i - j) // 2
        comp_ok &= (c == comb(i + l - 1, i - 1) * comb(l + j - 1, l - 1))
        seen += 1
    R.add("E1.composition.AL18", "exact", {"order_in_g": order2, "terms": seen}, "exact", comp_ok and seen > 0,
          statement="sum_l G(l1,l;1) G(l,l2;1) (marked kernel, plain matrix product) has generating function "
          "(gx/(1-gx)) G(g/(1-gx), y; g; 1): the marked transfer matrix acts as a weighted composition operator")

    # --- exact identities behind positivity ---------------------------------------------------
    Lg = P["e1_L_gram"]
    gram_ok = vand_ok = True
    for i in range(1, Lg + 1):
        for j in range(1, Lg + 1):
            gram_ok &= (Fraction(factorial(i + j - 1), factorial(i) * factorial(j)) == K_frac(i, j))
            vand_ok &= (comb(i + j, i) == sum(comb(i, k) * comb(j, k) for k in range(0, min(i, j) + 1)))
    R.add("E1.gram.gamma_integral", "exact", {"L": Lg}, "exact", gram_ok,
          statement="exact identity K(i,j) = (i+j-1)!/(i! j!) for i,j <= L, i.e. K(i,j) = int_0^inf (t^i/i!)(t^j/j!) "
          "e^(-t) dt/t: K is the Gram matrix of the linearly independent functions t^i/i! in "
          "L^2((0,inf), e^(-t)dt/t), hence positive definite on finite-support sequences (proof [P2] in the "
          "docstring; with g: T_g(i,j) = int ((gt)^i/i!)((gt)^j/j!) e^(-t)dt/t)")
    R.add("E1.schur.vandermonde", "exact", {"L": Lg}, "exact", vand_ok,
          statement="exact identity C(i+j,i) = sum_k C(i,k)C(j,k) for i,j <= L.  Remark (proof sketch of a second "
          "route to positivity, NOT machine-checked beyond this identity and not used by any claim): Pascal Gram "
          "matrix x Hilbert-type Gram matrix 1/(i+j) = int_0^1 x^(i-1/2) x^(j-1/2) dx, Schur product theorem")

    L = P["e1_L_exact"]
    Kx = [[K_frac(i, j) for j in range(1, L + 1)] for i in range(1, L + 1)]
    D, Lfac = ldl_exact(Kx)
    piv_ok = all(D[k - 1] == Fraction(1, k) for k in range(1, L + 1))
    pascal_ok = all(Lfac[i - 1][k - 1] == comb(i - 1, k - 1) for i in range(1, L + 1) for k in range(1, i + 1))
    det = Fraction(1)
    for d in D:
        det *= d
    det_ok = (det == Fraction(1, factorial(L)))
    out["ldl"] = dict(L=L, pivots_first=[D[k] for k in range(min(8, L))], min_pivot=min(D),
                      det="1/%d!" % L)
    R.add("E1.ldl.exact_pivots", "exact", {"L": L, "min_pivot": min(D), "all_pivots_equal_1_over_k": piv_ok},
          "exact rational arithmetic", piv_ok and all(d > 0 for d in D),
          statement="exact LDL^T of K_L (generic Fraction elimination, nothing assumed): pivots d_k = 1/k > 0 "
          "for k = 1..L, so every leading principal minor is positive and K_L is positive definite")
    R.add("E1.ldl.pascal_factor", "exact", {"L": L}, "exact", pascal_ok,
          statement="K = P diag(1/k) P^T with P(l,k) = C(l-1,k-1) unit lower triangular, i.e. "
          "C(l1+l2,l1)/(l1+l2) = sum_k C(l1-1,k-1) C(l2-1,k-1)/k: this IS the AJL eq. (90) rank-one "
          "decomposition (k = number of runs = half-step state), so T = sum_k (1/k) v_k v_k^T")
    R.add("E1.ldl.det", "exact", {"L": L, "det": "1/%d!" % L}, "exact", det_ok,
          statement="det K_L = 1/L!  (so det of the truncated transfer matrix is g^(L(L+1)) > 0)")
    gq = Fraction(2, 5)
    Lq = min(L, 40)
    Tq = [[gq ** (i + j) * K_frac(i, j) for j in range(1, Lq + 1)] for i in range(1, Lq + 1)]
    Dq, _ = ldl_exact(Tq)
    R.add("E1.ldl.with_g", "exact", {"g": gq, "L": Lq}, "exact",
          all(Dq[k - 1] == gq ** (2 * k) / k for k in range(1, Lq + 1)),
          statement="multiplying by g^(l1+l2) is the congruence diag(g^l): pivots become g^(2k)/k > 0 for every "
          "real g != 0; T > 0 holds for all g (boundedness, not positivity, is what needs g < 1/2)")

    # --- marked (non-symmetric) kernel ---------------------------------------------------------
    Lm = min(L, 30)
    mk_ok = True
    nonsym = False
    for i in range(1, Lm + 1):
        for j in range(1, Lm + 1):
            Mij = i * K_frac(i, j)
            Mji = j * K_frac(j, i)
            mk_ok &= (Mij * j == Mji * i)
            nonsym |= (Mij != Mji)
    R.add("E1.marked.detailed_balance", "exact", {"L": Lm, "marked_kernel_nonsymmetric": nonsym}, "exact",
          mk_ok and nonsym,
          statement="marked kernel M = diag(l) K_g is not symmetric but M(l1,l2)/l1 = M(l2,l1)/l2: M is "
          "self-adjoint and positive on l^2(N, weight 1/l) (<u,Mv> = u^T K_g v); the self-adjoint transfer "
          "matrix on plain l^2 is S = diag(l)^(1/2) K_g diag(l)^(1/2) = D^(-1/2) M D^(1/2), same spectrum")

    # --- floating point fails, exact arithmetic does not ---------------------------------------
    flt = []
    first_neg = None
    for Lf in P["e1_float_L"]:
        Kf = np.array([[float(K_frac(i, j)) for j in range(1, Lf + 1)] for i in range(1, Lf + 1)])
        ev = np.linalg.eigvalsh(Kf)
        chol_ok = True
        try:
            np.linalg.cholesky(Kf)
        except np.linalg.LinAlgError:
            chol_ok = False
        mp.mp.dps = max(60, int(3.2 * Lf) + 40)
        Km = mp.matrix(Lf, Lf)
        for i in range(1, Lf + 1):
            for j in range(1, Lf + 1):
                Km[i - 1, j - 1] = mp.mpf(comb(i + j, i)) / (i + j)
        true_min = mp.eigsy(Km, eigvals_only=True)[0]
        flt.append(dict(L=Lf, float64_min_eig=float(ev[0]), float64_max_eig=float(ev[-1]),
                        float64_cholesky_succeeds=chol_ok, true_min_eig_mp=mp.nstr(true_min, 8),
                        exact_min_pivot=Fraction(1, Lf)))
        if first_neg is None and ev[0] < 0:
            first_neg = Lf
    mp.mp.dps = 30
    out["float_failure"] = flt
    R.add("E1.float.spurious_negative", "numerical",
          {"first_L_with_negative_float64_eigenvalue": first_neg, "table": flt},
          "demonstration", first_neg is not None and all(mp.mpf(r["true_min_eig_mp"]) > 0 for r in flt),
          hard=False,
          statement="naive float64 eigvalsh of K_L returns negative eigenvalues once L is moderately large, "
          "while the exact pivots are 1/k and the multiprecision smallest eigenvalue stays positive: "
          "positivity of this kernel cannot be audited in double precision")
    out["seconds"] = time.time() - t0
    return out


# ----------------------------------------------------------------------------------------------
# E2  spectrum of the 1+1 transfer matrix
# ----------------------------------------------------------------------------------------------
def F_of_g(g):
    return (1 - mp.sqrt(1 - 4 * g * g)) / (2 * g)


def T_sym_mp(L, g):
    A = mp.matrix(L, L)
    for i in range(1, L + 1):
        for j in range(i, L + 1):
            v = mp.sqrt(i * j) * g ** (i + j) * mp.mpf(factorial(i + j - 1)) / (factorial(i) * factorial(j))
            A[i - 1, j - 1] = v
            A[j - 1, i - 1] = v
    return A


def T_sym_float(L, g):
    """sqrt(l1 l2) g^(l1+l2) (l1+l2-1)!/(l1! l2!) in log space via cumulative sums (rel. error ~1e-14)."""
    i = np.arange(1, L + 1, dtype=np.float64)
    m = np.arange(1, L + 1, dtype=np.float64)
    # log K(i,j) = -log i + sum_{m=1..j} [log(i+m-1) - log m]
    terms = np.log(i[:, None] + m[None, :] - 1.0) - np.log(m)[None, :]
    logK = np.cumsum(terms, axis=1) - np.log(i)[:, None]
    logT = logK + 0.5 * (np.log(i)[:, None] + np.log(i)[None, :]) + (i[:, None] + i[None, :]) * math.log(g)
    T = np.exp(logT)
    return 0.5 * (T + T.T)


def top_eigs_float(L, g, k):
    T = T_sym_float(L, g)
    ev = sla.eigh(T, eigvals_only=True, subset_by_index=[L - k, L - 1])
    return ev[::-1]


def e2_section(R, P):
    R._say("E2: spectrum of the 1+1 transfer matrix")
    out = {}
    t0 = time.time()

    # --- exact eigenfunctions of the weighted composition operator -----------------------------
    x, F = sp.symbols("x F", positive=True)
    g = F / (1 + F**2)                 # <=> F + 1/F = 1/g
    phi = g / (1 - g * x)
    u = (x - F) / (x - 1 / F)
    sym_ok = True
    nmax_sym = 4
    for n in range(nmax_sym + 1):
        chi = sp.diff(u, x) * u**n
        resid = sp.diff(phi, x) * chi.subs(x, phi) - F ** (2 * (n + 1)) * chi
        sym_ok &= (sp.cancel(sp.together(resid)) == 0)
    fix_ok = (sp.cancel(sp.together(phi.subs(x, F) - F)) == 0
              and sp.cancel(sp.together(sp.diff(phi, x).subs(x, F) - F**2)) == 0)
    R.add("E2.exact.eigenfunctions", "exact", {"n_checked": list(range(nmax_sym + 1))}, "symbolic",
          sym_ok and fix_ok,
          statement="With psi(l) <-> y*chi(y) (generating function), the marked transfer matrix acts as "
          "chi -> phi'(x) chi(phi(x)), phi(x) = g/(1-gx) (Moebius, attracting fixed point F = (1-sqrt(1-4g^2))/(2g), "
          "phi'(F) = F^2).  chi_n = u' u^n with u = (x-F)/(x-1/F) satisfies u(phi(x)) = F^2 u(x), hence "
          "M chi_n = F^(2(n+1)) chi_n.  chi_n is analytic for |x| < 1/F (> 1), so the eigenvectors are in l^2 "
          "(symbolic residuals identically zero for the listed n; proof for all n: [P4] in the docstring)")
    # trace identity: sum_n F^(2(n+1)) = F^2/(1-F^2) must equal Tr T = sum_l g^(2l) C(2l-1,l-1)
    gs = sp.symbols("g", positive=True)
    closed = sp.Rational(1, 2) * (1 / sp.sqrt(1 - 4 * gs**2) - 1)
    tr_order = 40
    ser = sp.series(closed, gs, 0, tr_order + 1).removeO()
    tr_ok = all(ser.coeff(gs, 2 * l) == comb(2 * l - 1, l - 1) for l in range(1, tr_order // 2 + 1))
    # closed form in terms of F without branch ambiguity: 1-4g^2 = ((1-F^2)/(1+F^2))^2 and, for 0 < F < 1,
    # (1/2)((1+F^2)/(1-F^2) - 1) = F^2/(1-F^2)
    alg_ok = (sp.cancel(1 - 4 * g**2 - ((1 - F**2) / (1 + F**2))**2) == 0
              and sp.cancel(sp.Rational(1, 2) * ((1 + F**2) / (1 - F**2) - 1) - F**2 / (1 - F**2)) == 0)
    R.add("E2.exact.trace_completeness", "exact", {"series_order": tr_order}, "exact", tr_ok and alg_ok,
          statement="Tr T = sum_l g^(2l) C(2l-1,l-1) = (1/sqrt(1-4g^2) - 1)/2 = F^2/(1-F^2) = sum_{n>=0} F^(2(n+1)). "
          "T is positive (E1) and trace class for g < 1/2, so its trace is the sum of ALL eigenvalues; the "
          "eigenvalues F^(2(n+1)) already exhaust the trace, hence the non-zero spectrum is {F^(2(n+1))}, all "
          "simple (0 is only the accumulation point, T is injective), ||T|| = F^2 < 1, and H = -log T has "
          "spectrum E_n = 2(n+1) arccosh(1/(2g)) EXACTLY (equidistant).  Machine-checked here: the series "
          "identity to the stated order and the algebraic identity; the completeness argument is [P4]")
    # second moment: Tr T^2 = sum_{i,j} i j g^(2(i+j)) K(i,j)^2 must equal sum_n F^(4(n+1)) = F^4/(1-F^4).
    # F is obtained as an exact power series from its defining equation F = g (1 + F^2) (no closed form typed in).
    N2 = 2 * tr_order
    Fser = [0] * (N2 + 1)
    for _ in range(N2 + 1):                         # fixed-point iteration, one more exact order per pass
        sq = [0] * (N2 + 1)
        for i_, a_ in enumerate(Fser):
            if a_:
                for j_, b_ in enumerate(Fser):
                    if i_ + j_ > N2:
                        break
                    sq[i_ + j_] += a_ * b_
        new = [0] * (N2 + 1)
        new[1] = 1
        for k_ in range(N2):
            new[k_ + 1] += sq[k_]
        Fser = new

    def smul(a, b):
        o = [0] * (N2 + 1)
        for i_, a_ in enumerate(a):
            if a_:
                for j_, b_ in enumerate(b):
                    if i_ + j_ > N2:
                        break
                    o[i_ + j_] += a_ * b_
        return o

    F2s = smul(Fser, Fser)
    F4s = smul(F2s, F2s)
    geo2 = [0] * (N2 + 1)                           # F^2/(1-F^2)
    geo4 = [0] * (N2 + 1)                           # F^4/(1-F^4)
    pw = F2s
    while any(pw):
        geo2 = [u + v for u, v in zip(geo2, pw)]
        pw = smul(pw, F2s)
    pw = F4s
    while any(pw):
        geo4 = [u + v for u, v in zip(geo4, pw)]
        pw = smul(pw, F4s)
    m1_ok = all(geo2[2 * l] == comb(2 * l - 1, l - 1) for l in range(1, tr_order + 1)) \
        and all(geo2[k] == 0 for k in range(1, N2 + 1, 2))
    tr2 = [sum(i * (n - i) * K_frac(i, n - i) ** 2 for i in range(1, n)) for n in range(0, tr_order + 1)]
    m2_ok = all(geo4[2 * n] == tr2[n] for n in range(2, tr_order + 1)) and geo4[2] == 0 \
        and all(tr2[n] == comb(2 * n - 2, n - 2) for n in range(2, tr_order + 1))
    R.add("E2.exact.second_moment", "exact", {"order_in_g": N2, "first_coefficients_of_Tr_T2": tr2[2:8]},
          "exact integers", m1_ok and m2_ok,
          statement="independent completeness cross-check (ported from the verifier): with F the exact power "
          "series solving F = g(1 + F^2), the coefficients of F^2/(1-F^2) equal those of Tr T, and the "
          "coefficients of F^4/(1-F^4) = sum_n F^(4(n+1)) equal those of Tr T^2 = sum_(i,j) i j g^(2(i+j)) K(i,j)^2 "
          "(= C(2n-2,n-2) at order g^(2n)), to the stated order: first and second spectral moments agree")

    # --- multiprecision confirmation on truncations -------------------------------------------
    L = P["e2_mp_L"]
    mp.mp.dps = P["e2_mp_dps"]
    tab = []
    all_ok = True
    for gstr in P["e2_mp_g"]:
        gq = Fraction(gstr)
        gm = mp.mpf(gq.numerator) / gq.denominator
        Fm = F_of_g(gm)
        ev = mp.eigsy(T_sym_mp(L, gm), eigvals_only=True)
        top = [ev[L - 1 - n] for n in range(8)]
        exact = [Fm ** (2 * (n + 1)) for n in range(8)]
        dev = [exact[n] - top[n] for n in range(8)]
        # rigorous a-priori bounds (see statement)
        tail = mp.nsum(lambda l: gm ** (2 * l) * mp.binomial(2 * l - 1, l - 1), [L + 1, mp.inf])
        weyl = mp.sqrt(Fm**2 * tail) + tail
        # sharp bound for n = 0 from the explicit ground state c_l = sqrt(l) F^(l-1)
        norm2 = mp.nsum(lambda l: l * Fm ** (2 * l - 2), [1, mp.inf])
        t2 = mp.nsum(lambda l: l * Fm ** (2 * l - 2), [L + 1, mp.inf]) / norm2
        sharp0 = Fm**2 * t2 / (1 - t2)
        numtol = mp.mpf(10) ** (-(mp.mp.dps - 12))
        ok_n = all(-numtol <= dev[n] <= weyl + numtol for n in range(8)) and (dev[0] <= sharp0 + numtol)
        all_ok &= ok_n
        # ground state residual
        c = mp.matrix([mp.sqrt(l) * Fm ** (l - 1) for l in range(1, L + 1)])
        tab.append(dict(g=gstr, F=mp.nstr(Fm, 20), L=L, working_digits=mp.mp.dps,
                        rel_dev_first8=[mp.nstr(dev[n] / exact[n], 5) for n in range(8)],
                        rel_dev_top=(mp.nstr(dev[0] / exact[0], 5) if abs(dev[0]) > numtol else
                                     "unresolved (|deviation| < 1e-%d, below the working precision)"
                                     % (mp.mp.dps - 12)),
                        rigorous_weyl_bound=mp.nstr(weyl, 5), rigorous_sharp_bound_n0=mp.nstr(sharp0, 5),
                        E_n_over_E_0=[mp.nstr(mp.log(top[n]) / mp.log(top[0]), 12) for n in range(5)],
                        smallest_truncated_eig=(mp.nstr(ev[0], 5) if abs(ev[0]) > numtol else
                                                "unresolved: |computed value| < 1e-%d is below the working "
                                                "precision, its sign carries no information (T_L is positive "
                                                "definite by the exact pivots of E1)" % (mp.mp.dps - 12)),
                        smallest_truncated_eig_resolved=bool(abs(ev[0]) > numtol), passed=ok_n))
    mp.mp.dps = 30
    out["mp_spectrum"] = tab
    R.add("E2.numerical.mp_spectrum", "numerical", tab,
          "0 <= lambda_n(T) - lambda_n(T_L) <= sqrt(lambda_0 tau_L) + tau_L (Cauchy interlacing + Weyl, "
          "tau_L = sum_{l>L} T(l,l)); for n=0 also <= lambda_0 t^2/(1-t^2), t^2 = tail weight of the exact "
          "ground state", all_ok,
          statement="multiprecision eigenvalues of the truncated symmetric T_L agree with F^(2(n+1)) inside "
          "rigorous truncation bounds; observed deviations are far smaller than the bounds")

    # --- convergence in L, and behaviour as g -> 1/2 (float64, top of the spectrum only) --------
    conv = []
    conv_ok = True
    gcrit_demo = 0.49
    Fd = float(F_of_g(mp.mpf(gcrit_demo)))
    prev = None
    for Lc in P["e2_conv_L"]:
        ev = top_eigs_float(Lc, gcrit_demo, 4)
        row = dict(L=Lc, top4=[float(v) for v in ev],
                   exact_minus_trunc=[Fd ** (2 * (n + 1)) - float(ev[n]) for n in range(4)])
        conv.append(row)
        conv_ok &= all(d > -1e-12 for d in row["exact_minus_trunc"])
        if prev is not None:
            conv_ok &= all(ev[n] >= prev[n] - 1e-12 for n in range(4))
        prev = ev
    out["convergence_in_L"] = dict(g=gcrit_demo, rows=conv)
    R.add("E2.numerical.convergence_in_L", "numerical", out["convergence_in_L"], "monotone within 1e-12",
          conv_ok, statement="truncated eigenvalues increase monotonically with the cutoff L (interlacing) "
          "and converge to F^(2(n+1)) from below")

    Lam = 1.0
    Lf = P["e2_float_L"]
    sc = []
    sc_ok = True
    for a in P["e2_a_list"]:
        gg = 0.5 * (1.0 - 0.5 * Lam * a * a)
        Fm = F_of_g(mp.mpf(gg))
        need = int(45.0 / (-float(mp.log(Fm))))
        Luse = min(Lf, max(200, need))
        ev = top_eigs_float(Luse, gg, 4)
        E_num = [-math.log(float(v)) / a for v in ev]
        E_ex = [float(2 * (n + 1) * mp.acosh(1 / (2 * mp.mpf(gg))) / a) for n in range(4)]
        cont = [2.0 * math.sqrt(Lam) * (n + 1) for n in range(4)]
        tail_ok = need <= Lf
        row = dict(a=a, g=gg, L=Luse, truncation_resolved=tail_ok,
                   E_numeric=E_num, E_exact_discrete=E_ex, E_continuum=cont,
                   ratio_exact_to_continuum=[E_ex[n] / cont[n] for n in range(4)],
                   coeff_a2=(E_ex[0] / cont[0] - 1.0) / (a * a),
                   max_abs_num_minus_exact=max(abs(E_num[n] - E_ex[n]) for n in range(4)))
        sc.append(row)
        if tail_ok:
            sc_ok &= row["max_abs_num_minus_exact"] < 1e-7
    out["scaling"] = dict(Lambda=Lam, rows=sc, predicted_a2_coefficient=5.0 * Lam / 24.0)
    R.add("E2.numerical.scaling_to_continuum", "numerical", out["scaling"],
          "|E_num - E_exact| < 1e-7 where the truncation resolves the ground state", sc_ok,
          statement="with g = (1/2)(1 - Lambda a^2/2) (Ambjorn-Loll eq. (38)): E_n(a)/a -> 2 sqrt(Lambda)(n+1), "
          "leading correction (5 Lambda/24) a^2; top eigenvalue F^2 -> 1 and gap E_1-E_0 = 2 a sqrt(Lambda) -> 0 "
          "linearly in a = sqrt(2(1-2g)/Lambda) as g -> g_c = 1/2 (lambda_c = ln 2)")

    # --- boundedness: Schur test at g <= 1/2, divergence of the diagonal for g > 1/2 ------------------
    Ls = 40
    Ms = 80
    gf_schur = True
    for l1 in range(1, Ls + 1):
        # (1-z)^(l1+1) * sum_{m<=Ms} C(l1+m,l1) z^m == 1 (mod z^(Ms+1)), exact integers
        ser_ = [comb(l1 + m_, l1) for m_ in range(Ms + 1)]
        for _ in range(l1 + 1):
            ser_ = [ser_[0]] + [ser_[k] - ser_[k - 1] for k in range(1, Ms + 1)]
        gf_schur &= (ser_[0] == 1 and not any(ser_[1:]))
        gf_schur &= all(l2 * K_frac(l1, l2) == comb(l1 + l2 - 1, l1) for l2 in range(1, Ls + 1))
    # at g = 1/2 exactly: row sums of T p (p_l = sqrt(l), F = 1) truncated at L equal a binomial tail < 1
    half = Fraction(1, 2)
    row_ok = True
    worst = Fraction(0)
    for l1 in (1, 2, 3, 5, 8, 13, 21, 34):
        for Lt in (10, 50, 200):
            s_L = sum(l2 * K_frac(l1, l2) * half ** (l1 + l2) for l2 in range(1, Lt + 1))
            tail_form = Fraction(sum(comb(l1 + Lt, k) for k in range(l1 + 1, l1 + Lt + 1)), 2 ** (l1 + Lt))
            row_ok &= (s_L == tail_form and s_L < 1)
            worst = max(worst, s_L)
    R.add("E2.exact.schur_test_identity", "exact",
          {"l1_max": Ls, "series_order": Ms, "largest_truncated_row_sum_at_g_1/2": float(worst)},
          "exact integers / rationals", gf_schur and row_ok and fix_ok,
          statement="Schur test.  For 0 < g <= 1/2 the positive vector p_l = sqrt(l) F^(l-1) satisfies T p = F^2 p "
          "entrywise: sum_(l2>=1) l2 K(l1,l2) g^(l1+l2) F^(l2-1) = g^(l1+1) (1-gF)^(-(l1+1)) = F^(l1+1), using "
          "l2 K(l1,l2) = C(l1+l2-1,l1), the negative-binomial series (checked as an exact polynomial identity to "
          "the stated order) and g/(1-gF) = F.  At g = 1/2 (F = 1) the exactly computed truncated row sums equal "
          "the binomial tail P(Bin(l1+L,1/2) >= l1+1) < 1.  T has non-negative entries, so ||T|| <= F^2 for "
          "g <= 1/2; in particular T(1/2) is bounded with norm <= 1 (and = 1 by monotonicity in g, [P4])")
    gq_big = Fraction(11, 20)
    unb_ok = all(comb(2 * l, l) * (2 * l + 1) >= 4**l for l in range(1, 1500))
    diag_vals = {}
    for l in (10, 100, 1000):
        d_ = gq_big ** (2 * l) * comb(2 * l, l) / 2
        lowb = (4 * gq_big * gq_big) ** l / (2 * (2 * l + 1))
        unb_ok &= (d_ >= lowb)
        diag_vals[l] = float(mp.log10(mp.mpf(d_.numerator) / d_.denominator))
    unb_ok &= (gq_big ** 2000 * comb(2000, 1000) / 2 > 10**70) and diag_vals[10] < diag_vals[100] < diag_vals[1000]
    R.add("E2.exact.unbounded_above_one_half", "exact", {"g": gq_big, "log10_T(l,l)_for_l_10_100_1000": diag_vals},
          "exact rationals", unb_ok,
          statement="g > 1/2: <e_l, T e_l> = g^(2l) C(2l,l)/2 >= (4g^2)^l/(2(2l+1)) -> infinity (C(2l,l) is the "
          "largest of the 2l+1 binomial coefficients summing to 4^l; inequality checked exactly for l < 1500, "
          "and T(1000,1000) > 10^70 at g = 11/20 exactly): T is unbounded")
    half_rows = []
    half_ok = True
    prev_top = None
    for Lh in P["e2_half_L"]:
        top_ = float(top_eigs_float(Lh, 0.5, 1)[0])
        half_rows.append(dict(L=Lh, top_eigenvalue=top_))
        half_ok &= (top_ <= 1.0 + 1e-12) and (prev_top is None or top_ >= prev_top - 1e-12)
        prev_top = top_
    out["norm_at_g_one_half"] = half_rows
    R.add("E2.numerical.norm_at_critical_coupling", "numerical", half_rows, "float64, 1e-12", half_ok,
          statement="g = 1/2: the top eigenvalue of the truncated T_L stays below 1 and increases with L "
          "(consistent with ||T(1/2)|| = 1; the spectral type at g = 1/2 is not analysed)")

    # --- continuum Hamiltonian ------------------------------------------------------------------
    Lv, Lm_ = sp.symbols("L Lambda", positive=True)
    w = sp.sqrt(Lm_)
    ham_ok = True
    for n in range(5):
        psi = Lv * sp.exp(-w * Lv) * sp.assoc_laguerre(n, 1, 2 * w * Lv)
        Hm = -Lv * sp.diff(psi, Lv, 2) + Lm_ * Lv * psi
        ham_ok &= (sp.simplify(Hm - 2 * w * (n + 1) * psi) == 0)
        phi_u = psi / Lv
        Hu = -Lv * sp.diff(phi_u, Lv, 2) - 2 * sp.diff(phi_u, Lv) + Lm_ * Lv * phi_u
        ham_ok &= (sp.simplify(Hu - 2 * w * (n + 1) * phi_u) == 0)
    alt_ok = True
    for n in range(5):
        psi = sp.exp(-w * Lv) * sp.laguerre(n, 2 * w * Lv)
        Hs = -sp.diff(Lv * sp.diff(psi, Lv), Lv) + Lm_ * Lv * psi
        alt_ok &= (sp.simplify(Hs - w * (2 * n + 1) * psi) == 0)
    # Calogero forms: L = phi^2/2
    ph = sp.symbols("phi", positive=True)
    uf = sp.Function("u")
    f = sp.sqrt(ph) * uf(ph)                       # measure dL/L -> 2 dphi
    dL = lambda h: sp.diff(h, ph) / ph            # d/dL = (1/phi) d/dphi
    Hf = -(ph**2 / 2) * dL(dL(f)) + Lm_ * (ph**2 / 2) * f
    target = sp.sqrt(ph) * (-sp.diff(uf(ph), ph, 2) / 2 + sp.Rational(3, 8) * uf(ph) / ph**2
                            + Lm_ * ph**2 * uf(ph) / 2)
    cal_ok = sp.simplify(Hf - target) == 0
    f2 = uf(ph) / sp.sqrt(ph)                      # flat measure dL = phi dphi
    Hf2 = -dL((ph**2 / 2) * dL(f2)) + Lm_ * (ph**2 / 2) * f2
    target2 = (-sp.diff(uf(ph), ph, 2) / 2 - sp.Rational(1, 8) * uf(ph) / ph**2
               + Lm_ * ph**2 * uf(ph) / 2) / sp.sqrt(ph)
    cal2_ok = sp.simplify(Hf2 - target2) == 0
    # all n at once: with t = 2 w L and psi = t e^(-t/2) y(t) the eigen-equation is the Laguerre equation
    tt, nn = sp.symbols("t n", positive=True)
    yf = sp.Function("y")
    psi_t = tt * sp.exp(-tt / 2) * yf(tt)
    dLt = lambda h: 2 * w * sp.diff(h, tt)                       # d/dL = 2 w d/dt, L = t/(2w)
    lhs = -(tt / (2 * w)) * dLt(dLt(psi_t)) + Lm_ * (tt / (2 * w)) * psi_t - 2 * w * (nn + 1) * psi_t
    lag = tt * sp.diff(yf(tt), tt, 2) + (2 - tt) * sp.diff(yf(tt), tt) + nn * yf(tt)
    lag_ok = sp.simplify(lhs + 2 * w * tt * sp.exp(-tt / 2) * lag) == 0
    lagpoly_ok = all(sp.simplify((tt * sp.diff(pl, tt, 2) + (2 - tt) * sp.diff(pl, tt) + k_ * pl)) == 0
                     for k_, pl in ((k_, sp.assoc_laguerre(k_, 1, tt)) for k_ in range(9)))
    # unmarked operator = conjugate of the marked one: L^-1 H (L phi) = H_u phi for a generic function phi
    gf_ = sp.Function("phi")
    conj = (-Lv * sp.diff(Lv * gf_(Lv), Lv, 2) + Lm_ * Lv * (Lv * gf_(Lv))) / Lv \
        - (-Lv * sp.diff(gf_(Lv), Lv, 2) - 2 * sp.diff(gf_(Lv), Lv) + Lm_ * Lv * gf_(Lv))
    conj_ok = sp.simplify(conj) == 0
    R.add("E2.exact.continuum_hamiltonian", "exact",
          {"marked_and_unmarked_orderings_n_le_4": ham_ok, "symmetric_ordering_n_le_4": alt_ok,
           "calogero_3_8": cal_ok, "calogero_minus_1_8": cal2_ok,
           "reduction_to_laguerre_equation_symbolic_n": lag_ok, "laguerre_polynomials_solve_it_n_le_8": lagpoly_ok,
           "unmarked_operator_is_conjugate_of_marked": conj_ok},
          "symbolic",
          ham_ok and alt_ok and cal_ok and cal2_ok and lag_ok and lagpoly_ok and conj_ok,
          statement="H = -L d^2/dL^2 + Lambda L (marked loops, symmetric w.r.t. dL/L; follows from Ambjorn-Loll "
          "eq. (49); their eq. (54) is printed without the factors L) and "
          "H_u = -L d^2/dL^2 - 2 d/dL + Lambda L = L^-1 H L (unmarked, measure L dL; AL eq. (56)) have "
          "eigenfunctions "
          "L e^(-sqrt(Lambda) L) L_n^(1)(2 sqrt(Lambda) L) resp. the same divided by L, eigenvalues "
          "2 sqrt(Lambda)(n+1) (residuals for n <= 4; for symbolic n the eigen-equation is reduced to the Laguerre "
          "equation t y'' + (2 - t) y' + n y = 0 with a generic function y).  Substituting L = phi^2/2: H ~ -(1/2)d^2/dphi^2 + (Lambda/2)phi^2 + (3/8)/phi^2 "
          "(Calogero, nu = 1).  The other natural ordering -d/dL L d/dL + Lambda L gives the -1/8 Calogero "
          "potential and spectrum sqrt(Lambda)(2n+1).  The lattice spectrum E_n = (n+1) E_0 (ratio E_1/E_0 = 2 "
          "exactly, at every g) selects the first ordering.")
    R.lit("E2.literature.ambjorn_loll",
          {"arXiv": "hep-th/9805108",
           "verified": "PDF pages 6-13 re-read in the repair session (also read by the builder, pages 5-16, and by "
                       "the verifier, pages 6-13): eqs (17), (18), (21), (25), (38), (44), (47)-(49), (53)-(56)",
           "caveat": "eq. (38) defines Lambda through g = (1/2)exp(-Lambda a^2) 'redefined' to "
                     "(1/2)(1 - Lambda a^2/2); the second form is what gives F = 1 - a sqrt(Lambda) and is used here",
           "eq_54": "eq. (54) as printed reads H = -d^2/dL^2 + Lambda, WITHOUT factors L (clearly legible in the "
                    "arXiv PDF).  It satisfies their eq. (55) on the T-integrated doubly marked propagator of eq. "
                    "(48).  The generator of the T-evolution of the marked propagator that follows from their "
                    "eq. (49) (X^2 <-> d^2/dL^2, d/dX <-> -L under the Laplace transform) is -L d^2/dL^2 + Lambda L, "
                    "i.e. L times the printed operator, and its conjugate L^-1 H L is exactly their eq. (56) for "
                    "unmarked loops (identity machine-checked in E2.exact.continuum_hamiltonian).  The operator "
                    "-L d^2/dL^2 + Lambda L is therefore attributed to eq. (49) and eq. (56), not to eq. (54)"},
          "one-step propagator, composition law with weight l, g_c = 1/2, continuum Hamiltonians")
    R.lit("E2.literature.calogero_attribution",
          {"arXiv": "hep-th/9907084", "verified": "title/authors/abstract only (Di Francesco, Guitter, Kristjansen: "
           "commuting transfer matrices, random-walk picture)",
           "not_verified": "that the body states the Calogero form or the spectrum F^(2(n+1)); both are re-derived "
                           "here, so priority is not claimed"},
          "Calogero-type form of the 1+1 CDT Hamiltonian (attribution UNVERIFIED)")
    out["seconds"] = time.time() - t0
    return out


# ----------------------------------------------------------------------------------------------
# E3  M10 dressing: compact-group transport with class-function loop weights
# ----------------------------------------------------------------------------------------------
def su2_coeffs_quad(logw, twoj_max, nodes=400):
    """c_j = (1/d_j) int_SU(2) w chi_j dU for a class weight w(phi) = exp(logw(cos phi)),
    eigenvalues exp(+-i phi); Weyl measure (2/pi) sin^2(phi) dphi on [0, pi]."""
    xg, wg = np.polynomial.legendre.leggauss(nodes)
    ph = 0.5 * math.pi * (xg + 1.0)
    wt = 0.5 * math.pi * wg
    w = np.exp(logw(np.cos(ph)))
    out = []
    for twoj in range(twoj_max + 1):
        d = twoj + 1
        integrand = (2.0 / math.pi) * np.sin(ph) * np.sin(d * ph) * w
        out.append(float(np.sum(wt * integrand)) / d)
    return out


def su3_coeffs_quad(beta, pq_list, N=96):
    """c_(p,q) = (1/d) int_SU(3) exp(beta Re tr U) conj(chi_(p,q)) dU by the Weyl integration formula
    on the maximal torus (trapezoid rule: spectrally accurate for periodic analytic integrands)."""
    th = 2.0 * math.pi * np.arange(N) / N
    t1, t2 = np.meshgrid(th, th, indexing="ij")
    z = [np.exp(1j * t1), np.exp(1j * t2), np.exp(-1j * (t1 + t2))]

    def alternant(l):
        m = [[z[i] ** l[j] for j in range(3)] for i in range(3)]
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

    Arho = alternant((2, 1, 0))
    w = np.exp(beta * np.real(z[0] + z[1] + z[2]))
    res = {}
    for (p, q) in pq_list:
        d = (p + 1) * (q + 1) * (p + q + 2) // 2
        Al = alternant((p + q + 2, q + 1, 0))
        val = np.mean(w * np.conj(Al) * Arho) / 6.0
        res[(p, q)] = (float(val.real) / d, float(abs(val.imag)))
    norm = float(np.mean(np.abs(Arho) ** 2).real) / 6.0
    return res, norm


def su3_coeffs_series(beta, pq_list, nmax=90):
    """Same coefficients from exp(beta Re chi_3) = sum_n (beta/2)^n/n! (chi_3 + chi_3bar)^n and the
    Pieri rules 3 x (p,q) = (p+1,q)+(p-1,q+1)+(p,q-1), 3bar x (p,q) = (p,q+1)+(p+1,q-1)+(p-1,q):
    every multiplicity is a non-negative integer.  Returns exact-rational-in-beta partial sums as mpf."""
    mult = {(0, 0): 1}
    acc = {pq: mp.mpf(0) for pq in pq_list}
    b = mp.mpf(beta) / 2
    term = mp.mpf(1)
    for n in range(nmax + 1):
        for pq in pq_list:
            if pq in mult:
                acc[pq] += term * mult[pq]
        new = defaultdict(int)
        for (p, q), m in mult.items():
            for (pp, qq) in ((p + 1, q), (p - 1, q + 1), (p, q - 1), (p, q + 1), (p + 1, q - 1), (p - 1, q)):
                if pp >= 0 and qq >= 0:
                    new[(pp, qq)] += m
        mult = dict(new)
        term = term * b / (n + 1)
    return {pq: acc[pq] / ((pq[0] + 1) * (pq[1] + 1) * (pq[0] + pq[1] + 2) // 2) for pq in pq_list}


# --- S_3: the smallest non-abelian group, rational characters (exact brute force) ---------------
S3_ELEMS = list(permutations(range(3)))
S3_INDEX = {p: i for i, p in enumerate(S3_ELEMS)}
S3_MUL = np.array([[S3_INDEX[tuple(p[q[x]] for x in range(3))] for q in S3_ELEMS] for p in S3_ELEMS], dtype=np.int8)
S3_INV = np.array([S3_INDEX[tuple(sorted(range(3), key=lambda x: p[x]))] for p in S3_ELEMS], dtype=np.int8)
S3_CLASS = np.array([{3: 0, 1: 1, 0: 2}[sum(1 for x in range(3) if p[x] == x)] for p in S3_ELEMS], dtype=np.int64)
S3_CLASS_SIZE = (1, 3, 2)
S3_CHARS = {"trivial": (1, 1, 1), "sign": (1, -1, 1), "standard": (2, 0, -1)}
S3_DIMS = {"trivial": 1, "sign": 1, "standard": 2}


def s3_coeffs(wcls):
    """c_r = (1/(d_r |G|)) sum_g w(g) chi_r(g) for a class weight (w_e, w_transposition, w_3cycle)."""
    return {r: Fraction(sum(S3_CLASS_SIZE[c] * wcls[c] * S3_CHARS[r][c] for c in range(3)), 6 * S3_DIMS[r])
            for r in S3_CHARS}


S3_GENERATORS = [S3_INDEX[(0, 2, 1)], S3_INDEX[(1, 2, 0)]]        # a transposition and a 3-cycle


def s3_kernel_matrix(wcls):
    """6 x 6 integer matrix [k(a b^-1)] of a class weight (w_e, w_transposition, w_3cycle): 6 times the
    convolution operator (Kf)(a) = (1/6) sum_b k(a b^-1) f(b) on L^2(S_3)."""
    return [[int(wcls[int(S3_CLASS[int(S3_MUL[a, S3_INV[b]])])]) for b in range(6)] for a in range(6)]


def negative_root_count_real_rooted(coeffs_high_to_low):
    """Number of negative roots, with multiplicity, of a polynomial ALL of whose roots are real (e.g. the
    characteristic polynomial of a real symmetric matrix): by Descartes' rule of signs, which is exact for
    real-rooted polynomials, it is the number of sign changes in the coefficients of p(-lam)."""
    n = len(coeffs_high_to_low) - 1
    seq = [c * (-1) ** (n - i) for i, c in enumerate(coeffs_high_to_low)]
    seq = [c for c in seq if c != 0]
    return sum(1 for u, v in zip(seq, seq[1:]) if (u > 0) != (v > 0))


def s3_prod(seq):
    h = S3_INDEX[(0, 1, 2)]
    for a in seq:
        h = int(S3_MUL[h, a])
    return h


def strip_sum_bruteforce(word, A, B, wcls):
    """sum over all time-like link variables of prod_triangles w(holonomy); links on ALL edges.
    word[i] = 0: up-triangle with base A_p (lower) ; 1: down-triangle with base B_q (upper)."""
    N = len(word)
    grids = np.indices((6,) * N, dtype=np.int8).reshape(N, -1)
    welem = np.array([wcls[c] for c in S3_CLASS], dtype=np.int64)
    tot = np.ones(grids.shape[1], dtype=np.int64)
    p = q = 0
    for i, typ in enumerate(word):
        Ui = grids[i]
        Uj = grids[(i + 1) % N]
        if typ == 0:
            h = S3_MUL[S3_MUL[A[p], Uj], S3_INV[Ui]]
            p += 1
        else:
            h = S3_MUL[S3_MUL[Ui, B[q]], S3_INV[Uj]]
            q += 1
        tot = tot * welem[h]
    return int(tot.sum())


def torus_diamond_sum_bruteforce(lengths, words, shifts, wcls):
    """Causal-link model on a time-periodic stack of strips: link variables on time-like edges only,
    one weight per causal diamond (= per spatial edge).  Returns sum over links of prod w(W_diamond)."""
    Ts = len(lengths)
    nedges = [lengths[t] + lengths[(t + 1) % Ts] for t in range(Ts)]
    off = np.concatenate([[0], np.cumsum(nedges)])
    E = int(off[-1])
    grids = np.indices((6,) * E, dtype=np.int8).reshape(E, -1)
    welem = np.array([wcls[c] for c in S3_CLASS], dtype=np.int64)
    up_left = []      # per strip: base index p -> local index of the left edge of that up-triangle
    down_left = []
    for t in range(Ts):
        ul, dl = {}, {}
        p = q = 0
        for i, typ in enumerate(words[t]):
            if typ == 0:
                ul[p] = i
                p += 1
            else:
                dl[q] = i
                q += 1
        assert p == lengths[t] and q == lengths[(t + 1) % Ts], "word does not match slice lengths"
        up_left.append(ul)
        down_left.append(dl)
    tot = np.ones(grids.shape[1], dtype=np.int64)
    nd = 0
    for t in range(Ts):              # diamonds centred on slice t+1
        t1 = (t + 1) % Ts
        l = lengths[t1]
        for k in range(l):
            i = down_left[t][(k - shifts[t1]) % l]
            j = up_left[t1][k]
            Ui = grids[off[t] + i]
            Ui1 = grids[off[t] + (i + 1) % nedges[t]]
            Vj = grids[off[t1] + j]
            Vj1 = grids[off[t1] + (j + 1) % nedges[t1]]
            h = S3_MUL[S3_MUL[S3_MUL[Ui, Vj], S3_INV[Vj1]], S3_INV[Ui1]]
            tot = tot * welem[h]
            nd += 1
    return int(tot.sum()), E, nd


def e3_section(R, P):
    R._say("E3: M10 dressing (compact-group transport, class-function loop weights)")
    out = {}
    t0 = time.time()
    rng = np.random.default_rng(SEED)
    mp.mp.dps = 30

    # ------------------------------------------------------------------ (a) fixed geometry
    R.lit("E3a.literature",
          {"Osterwalder-Seiler": "Ann. Phys. 110 (1978) 440 (bibliographic data confirmed by the builder's web search; "
                                 "paper not read)",
           "Luescher": "'Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice "
                       "gauge theories' (1976/77; title confirmed, CMP 54 (1977) 283 recalled, not confirmed)",
           "Luescher-Weisz": "Nucl. Phys. B240 (1984) 349, improved actions lose a positive transfer matrix "
                             "(recalled from memory, NOT verified, NOT recomputed)",
           "Peter-Weyl": "standard theorem, cited, not machine-checked (see [P5] in the docstring)"},
          "positivity of the Wilson transfer matrix; failure for improved actions")

    # (a1) kernel criterion, exact on the finite non-abelian group S_3: the convolution operator with a class
    # function k has the eigenvalue c_r with multiplicity d_r^2, nothing else
    lam = sp.symbols("lam")
    s3_weights = {"positive_definite": (5, 2, 1), "negative_sign_irrep": (3, 2, 1),
                  "negative_standard_irrep": (1, 1, 3), "delta_function": (6, 0, 0), "zero_standard_irrep": (2, 1, 2)}
    kc_rows = []
    kc_ok = True
    for wname, wcls in s3_weights.items():
        cr = s3_coeffs(wcls)
        K6 = s3_kernel_matrix(wcls)                       # = 6 * (convolution operator on L^2(S_3))
        sym_ = all(K6[a][b] == K6[b][a] for a in range(6) for b in range(6))
        cp = sp.Poly(sp.Matrix(K6).charpoly(lam).as_expr(), lam)
        pred = sp.Poly(sp.prod([(lam - 6 * sp.Rational(cr[r].numerator, cr[r].denominator)) ** (S3_DIMS[r] ** 2)
                                for r in S3_CHARS]), lam)
        nneg = negative_root_count_real_rooted(cp.all_coeffs())             # with multiplicity, exact
        nneg_pred = sum(S3_DIMS[r] ** 2 for r in S3_CHARS if cr[r] < 0)
        psd = (nneg == 0)
        row_ok = sym_ and (cp == pred) and (nneg == nneg_pred) and (psd == all(v >= 0 for v in cr.values()))
        kc_ok &= row_ok
        kc_rows.append(dict(weight=wname, class_weights=list(wcls), coefficients=cr,
                            negative_eigenvalues=nneg, positive_semidefinite=psd, passed=row_ok))
    kc_ok &= any(not r_["positive_semidefinite"] for r_ in kc_rows) and any(r_["positive_semidefinite"] for r_ in kc_rows)
    out["kernel_criterion_S3"] = kc_rows
    R.add("E3a.kernel_criterion_S3", "exact", kc_rows, "exact (characteristic polynomial, exact root count)", kc_ok,
          statement="G = S_3, five class weights: the characteristic polynomial of the 6x6 convolution matrix "
          "[k(U'U^-1)] equals prod_r (lam - 6 c_r)^(d_r^2) exactly, and the exact number of negative eigenvalues is "
          "the sum of d_r^2 over the r with c_r < 0: the kernel is positive semidefinite on L^2(G) iff all c_r >= 0 "
          "(instance of [P5](a); the general statement uses the Peter-Weyl theorem, cited, not machine-checked)")

    # (a2) gauge-invariant states: closed loops (class functions of the holonomy) and the theta graph, S_3, exact
    loop_rows = []
    loop_ok = True
    for wname in ("positive_definite", "negative_sign_irrep", "negative_standard_irrep"):
        wcls = s3_weights[wname]
        cr = s3_coeffs(wcls)
        K6 = np.array(s3_kernel_matrix(wcls), dtype=np.int64)
        for Lloop in (2, 3, 4):
            idx = np.indices((6,) * Lloop).reshape(Lloop, -1)
            hol = idx[0].copy()
            for l in range(1, Lloop):
                hol = S3_MUL[hol, idx[l]]
            # gauge orbits on G^L (gauge group G^L acting by U_l -> g_l U_l g_(l+1)^-1), brute force
            orbit = -np.ones(6 ** Lloop, dtype=np.int64)
            norb = 0
            for start in range(6 ** Lloop):
                if orbit[start] >= 0:
                    continue
                orbit[start] = norb
                stack = [start]
                while stack:
                    c_ = stack.pop()
                    U = [(c_ // 6 ** (Lloop - 1 - l)) % 6 for l in range(Lloop)]
                    for site in range(Lloop):                 # site sits between link site-1 and link site
                        for gel in S3_GENERATORS:
                            V = list(U)
                            V[site] = int(S3_MUL[gel, U[site]])
                            V[site - 1] = int(S3_MUL[U[site - 1], S3_INV[gel]])
                            d_ = sum(V[l] * 6 ** (Lloop - 1 - l) for l in range(Lloop))
                            if orbit[d_] < 0:
                                orbit[d_] = norb
                                stack.append(d_)
                norb += 1
            for r in S3_CHARS:
                psi = np.array([S3_CHARS[r][c] for c in S3_CLASS], dtype=np.int64)[hol].reshape((6,) * Lloop)
                res = psi
                for ax in range(Lloop):
                    res = np.moveaxis(np.tensordot(K6, np.moveaxis(res, ax, 0), axes=(1, 0)), 0, ax)
                six_c = cr[r] * 6
                eig_ok = (six_c.denominator == 1) and bool(np.array_equal(res, int(six_c) ** Lloop * psi))
                # psi is constant on gauge orbits
                flat = psi.reshape(-1)
                inv_ok = all(len(set(flat[orbit == o].tolist())) == 1 for o in range(norb))
                val = cr[r] ** Lloop
                loop_ok &= eig_ok and inv_ok and (norb == 3)
                loop_rows.append(dict(weight=wname, links=Lloop, irrep=r, c_r=cr[r], eigenvalue_c_r_power_L=val,
                                      gauge_orbits=norb, negative_direction=bool(val < 0)))
    neg_loops = sorted({(r_["weight"], r_["links"]) for r_ in loop_rows if r_["negative_direction"]})
    loop_ok &= (neg_loops == [("negative_sign_irrep", 3), ("negative_standard_irrep", 3)])
    out["spin_network_S3_loops"] = loop_rows
    R.add("E3a.spin_network_product_S3_loops", "exact",
          {"rows": len(loop_rows), "negative_directions_only_for": [list(v) for v in neg_loops]},
          "exact (integers)", loop_ok,
          statement="G = S_3, closed spatial loop of L = 2, 3, 4 links (brute force over all 6^L link "
          "configurations): the gauge orbits are exactly the 3 conjugacy classes of the holonomy, so the "
          "gauge-invariant states are the class functions chi_r(holonomy), and the product kernel acts on them as "
          "c_r^L exactly.  With a negative coefficient the physical kernel has a negative direction for L = 3 (odd "
          "loop) and none for L = 2, 4 (even loops): on gauge-invariant states the sign of a single c_r is NOT the "
          "criterion; the product over the links of the spin network is ([P5](c))")

    th_rows = []
    th_ok = True
    idx3 = np.indices((6, 6, 6)).reshape(3, -1)
    P36 = np.zeros((216, 216), dtype=np.int64)            # 36 * projector onto gauge-invariant functions
    for g_ in range(6):
        for h_ in range(6):
            img = [S3_MUL[S3_MUL[g_, idx3[l]], S3_INV[h_]].astype(np.int64) for l in range(3)]
            tgt = img[0] * 36 + img[1] * 6 + img[2]
            P36[tgt, np.arange(216)] += 1
    th_ok &= bool(np.array_equal(P36 @ P36, 36 * P36)) and int(np.trace(P36)) == 36 * 11
    pi6 = {r: np.array([[S3_DIMS[r] * S3_CHARS[r][int(S3_CLASS[int(S3_MUL[a, S3_INV[b]])])] for b in range(6)]
                        for a in range(6)], dtype=np.int64) for r in S3_CHARS}       # 6 * isotypic projector
    tot_proj = np.zeros((216, 216), dtype=np.int64)
    triples = [(r1, r2, r3) for r1 in S3_CHARS for r2 in S3_CHARS for r3 in S3_CHARS]
    pi_tr = {}
    for tr_ in triples:
        Pi = np.kron(np.kron(pi6[tr_[0]], pi6[tr_[1]]), pi6[tr_[2]])                 # 216 * projector
        tot_proj += Pi
        pi_tr[tr_] = Pi
    th_ok &= bool(np.array_equal(tot_proj, 216 * np.eye(216, dtype=np.int64)))
    for wname in ("positive_definite", "negative_sign_irrep", "negative_standard_irrep"):
        wcls = s3_weights[wname]
        cr = s3_coeffs(wcls)
        K6 = np.array(s3_kernel_matrix(wcls), dtype=np.int64)
        K3 = np.kron(np.kron(K6, K6), K6)                                            # 216 * slab kernel
        adm = []
        pred_neg = 0
        for tr_ in triples:
            Q = P36 @ pi_tr[tr_]                                                     # 36*216 * (P Pi)
            commute = bool(np.array_equal(Q, pi_tr[tr_] @ P36))
            ninv = Fraction(sum(S3_CLASS_SIZE[c] * S3_CHARS[tr_[0]][c] * S3_CHARS[tr_[1]][c] * S3_CHARS[tr_[2]][c]
                                for c in range(3)), 6)                               # dim Inv(r1 x r2 x r3)
            rank = Fraction(int(np.trace(Q)), 36 * 216)
            prod6 = int(cr[tr_[0]] * 6) * int(cr[tr_[1]] * 6) * int(cr[tr_[2]] * 6)
            scalar = bool(np.array_equal(K3 @ Q, prod6 * Q))
            th_ok &= commute and scalar and (rank == ninv * ninv)
            if rank > 0:
                prod_c = cr[tr_[0]] * cr[tr_[1]] * cr[tr_[2]]
                adm.append(dict(labels=list(tr_), multiplicity=int(rank), product_of_c=prod_c))
                if prod_c < 0:
                    pred_neg += int(rank)
        # independent count of negative directions of the physical kernel P K P (float64; its eigenvalues are 0
        # or products of the rational c_r, of size >= 1e-3 here, so the sign is unambiguous)
        ev = np.linalg.eigvalsh((P36 @ K3 @ P36).astype(np.float64) / (36.0 * 36.0 * 216.0))
        nneg_float = int(np.sum(ev < -1e-9))
        th_ok &= (nneg_float == pred_neg) and (sum(a_["multiplicity"] for a_ in adm) == 11)
        th_rows.append(dict(weight=wname, coefficients=cr, admissible_labellings=adm,
                            negative_directions_predicted=pred_neg, negative_directions_float_check=nneg_float))
    th_ok &= [r_["negative_directions_predicted"] for r_ in th_rows] == [0, 3, 1]
    out["spin_network_S3_theta"] = th_rows
    R.add("E3a.spin_network_product_S3_theta", "exact",
          [{k: v for k, v in r_.items() if k != "admissible_labellings"} for r_ in th_rows],
          "exact (integer matrices); one float64 eigenvalue count as a cross-check", th_ok,
          statement="G = S_3, theta graph (two sites joined by three links; bipartite, all cycles even): the "
          "projector P onto gauge-invariant functions (brute-force average over the 36 gauge transformations, "
          "rank 11) commutes with the isotypic projectors Pi_(r1,r2,r3); rank(P Pi) = (dim Inv(r1 x r2 x r3))^2, "
          "non-zero exactly for the admissible labellings; and the product kernel acts on the range of P Pi as "
          "the scalar c_r1 c_r2 c_r3 (all exact).  With c_sign < 0 the three labellings (sign, standard, standard) "
          "give negative directions, with c_standard < 0 the labelling (standard)^3 does: for a group WITHOUT a "
          "central element acting as -1 a negative coefficient is physical even on a bipartite graph "
          "([P5](c),(d); the SU(3) analogue is three fundamental links meeting in the epsilon tensor)")

    # (a3) U(1) and SU(2) Wilson coefficients: closed forms vs quadrature vs tensor-power series
    rows = []
    ok = True
    for beta in (mp.mpf("0.5"), mp.mpf(1), mp.mpf(2), mp.mpf(5)):
        for n in range(0, 7):
            quad = mp.quad(lambda t: mp.exp(beta * mp.cos(t)) * mp.cos(n * t), [0, mp.pi]) / mp.pi
            closed = mp.besseli(n, beta)
            ok &= abs(quad - closed) < mp.mpf(10) ** (-22) and closed > 0
        for twoj in range(0, 7):
            d = twoj + 1
            quad = mp.quad(lambda t: (2 / mp.pi) * mp.sin(t) * mp.sin(d * t) * mp.exp(2 * beta * mp.cos(t)),
                           [0, mp.pi]) / d
            closed = mp.besseli(d, 2 * beta) / beta
            # tensor powers: multiplicity of spin j in (spin 1/2)^n
            mult = {0: 1}
            acc = mp.mpf(0)
            term = mp.mpf(1)
            for nn in range(0, 120):
                acc += term * mult.get(twoj, 0)
                new = defaultdict(int)
                for tj, m in mult.items():
                    new[tj + 1] += m
                    if tj >= 1:
                        new[tj - 1] += m
                mult = dict(new)
                term = term * beta / (nn + 1)
            ok &= abs(quad - closed) < mp.mpf(10) ** (-22) and abs(acc / d - closed) < mp.mpf(10) ** (-22)
            ok &= closed > 0
            if twoj <= 3:
                rows.append(dict(beta=float(beta), twoj=twoj, c_j=mp.nstr(closed, 15)))
    out["su2_wilson_coefficients"] = rows
    R.add("E3a.wilson_coefficients_U1_SU2", "numerical", {"sample": rows[:8]}, "1e-22 (30-digit quadrature)", ok,
          statement="U(1): exp(beta cos t) = sum_n I_n(beta) e^(int), I_n(beta) > 0 for beta > 0.  SU(2), weight "
          "exp(beta tr W): c_j = I_(2j+1)(2 beta)/beta > 0 for beta > 0 (normalisation w = sum_j d_j c_j chi_j). "
          "Closed forms checked against direct quadrature and against the manifestly non-negative tensor-power "
          "series c_j = (1/d_j) sum_n beta^n/n! mult(j in (1/2)^n), beta = 0.5, 1, 2, 5, n <= 6, 2j <= 6")
    pq = [(p, q) for p in range(4) for q in range(4)]
    su3 = []
    su3_ok = True
    for beta in (1.0, 3.0):
        quad, norm = su3_coeffs_quad(beta, pq)
        ser = su3_coeffs_series(beta, pq)
        for key in pq:
            dv = abs(quad[key][0] - float(ser[key]))
            su3_ok &= dv < 1e-11 and quad[key][1] < 1e-11 and float(ser[key]) > 0
        su3_ok &= abs(norm - 1.0) < 1e-12
        su3.append(dict(beta=beta, c_00=quad[(0, 0)][0], c_10=quad[(1, 0)][0], c_11=quad[(1, 1)][0],
                        c_30=quad[(3, 0)][0], min_over_p_q_le_3=min(v[0] for v in quad.values())))
    neg, _ = su3_coeffs_quad(-3.0, pq)
    neg_list = sorted([list(k) for k, v in neg.items() if v[0] < -1e-12])
    out["su3"] = dict(positive_beta=su3, negative_beta_minus3_negative_irreps=neg_list)
    R.add("E3a.wilson_coefficients_SU3", "numerical", out["su3"],
          "|quadrature - tensor series| < 1e-11", su3_ok and len(neg_list) > 0,
          statement="SU(3) Wilson weight exp(beta Re tr W): all c_(p,q), p,q <= 3, are positive for beta = 1, 3 "
          "(Weyl-formula quadrature agrees with the manifestly non-negative tensor-power series); for "
          "beta = -3 some coefficients are negative (listed in the receipt).  SU(3) has no central element "
          "acting as -1, and three fundamental links can meet in the epsilon tensor, so this negativity is "
          "physical even on bipartite lattices (compare the exact S_3 theta-graph check)")

    # (a4) beta < 0 for U(1), SU(2): one-link kernel indefinite, physical kernel positive on even loops
    b = sp.symbols("beta", negative=True)
    two_pt = sp.exp(2 * b) - sp.exp(-2 * b)          # k(1) - k(-1) for SU(2), weight exp(beta tr W)
    R.add("E3a.kernel_indefinite_beta_negative", "exact",
          {"SU(2)": "k(1) - k(-1) = exp(2 beta) - exp(-2 beta)", "at beta=-1": float(two_pt.subs(b, -1))},
          "exact", bool(two_pt.subs(b, -1) < 0) and bool(two_pt.subs(b, -sp.Rational(1, 3)) < 0)
          and bool(sp.simplify((two_pt - 2 * sp.sinh(2 * b)).rewrite(sp.exp)) == 0),
          statement="beta < 0: the 2x2 matrix [k(U_i U_j^-1)] on the points {1, -1} of SU(2) (resp. {0, pi} of "
          "U(1)) has the eigenvalue k(1) - k(-1) = exp(2 beta) - exp(-2 beta) = 2 sinh(2 beta) < 0: the ONE-LINK "
          "convolution kernel is not positive semidefinite on the unprojected space L^2(G).  This is NOT a "
          "statement about gauge-invariant states: see E3a.spin_network_product_U1_loops")
    fl = []
    fl_ok = True
    for beta in (-1.0, 1.0):
        # U(1): Q = (1/(2pi)^2) int int cos(t') exp(beta cos(t'-t)) cos(t) = I_1(beta)/2
        N = 128
        t = 2 * math.pi * np.arange(N) / N
        Q1 = float(np.mean(np.cos(t)[:, None] * np.exp(beta * np.cos(t[:, None] - t[None, :])) * np.cos(t)[None, :]))
        Q1_ref = float(mp.besseli(1, beta)) / 2
        # SU(2): Q = int int chi(U') k(U' U^-1) chi(U) with chi = tr, k = exp(beta tr); 4-dim quadrature
        ng = 40
        xg, wg = np.polynomial.legendre.leggauss(ng)
        ph = 0.5 * math.pi * (xg + 1.0)
        wph = 0.5 * math.pi * wg * (2.0 / math.pi) * np.sin(ph) ** 2          # class angle of V
        ps = ph
        wps = wph                                                           # angle psi of U
        ct, wct = xg, 0.5 * wg                                              # cos(theta) of the axis of U
        trVU = 2.0 * (np.cos(ph)[:, None, None] * np.cos(ps)[None, :, None]
                      - np.sin(ph)[:, None, None] * np.sin(ps)[None, :, None] * ct[None, None, :])
        trU = 2.0 * np.cos(ps)[None, :, None]
        inner = np.sum(trVU * trU * wps[None, :, None] * wct[None, None, :], axis=(1, 2))
        Q2 = float(np.sum(wph * np.exp(2.0 * beta * np.cos(ph)) * inner))
        Q2_ref = float(mp.besseli(2, 2 * beta) / beta)
        # random-point Gram matrices on SU(2) = S^3: A_ij = exp(beta tr(U_i U_j^-1)) = exp(2 beta <q_i,q_j>)
        qv = rng.normal(size=(P["e3_points"], 4))
        qv /= np.linalg.norm(qv, axis=1)[:, None]
        Agram = np.exp(2.0 * beta * (qv @ qv.T))
        ev = np.linalg.eigvalsh(Agram)
        row = dict(beta=beta, U1_form_cos=Q1, U1_ref_I1_over_2=Q1_ref, SU2_form_chi_half=Q2,
                   SU2_ref_I2_over_beta=Q2_ref, SU2_random_gram_min_eig=float(ev[0]),
                   SU2_random_gram_max_eig=float(ev[-1]), n_points=P["e3_points"])
        fl.append(row)
        fl_ok &= abs(Q1 - Q1_ref) < 1e-12 and abs(Q2 - Q2_ref) < 1e-10
        if beta < 0:
            fl_ok &= Q1 < 0 and Q2 < 0 and ev[0] < -1e-6
        else:
            fl_ok &= Q1 > 0 and Q2 > 0 and ev[0] > -1e-9 * ev[-1]
    out["negative_norm"] = fl
    R.add("E3a.kernel_negative_norm_one_link", "numerical", fl, "quadrature vs closed form 1e-10", fl_ok,
          statement="direct quadrature (no Peter-Weyl input) of the one-link form <f,Kf>: U(1) f = cos(theta) gives "
          "I_1(beta)/2, SU(2) f = chi_(1/2) gives I_2(2 beta)/beta; both are negative at beta = -1 and positive at "
          "beta = +1.  Gram matrices exp(beta tr(U_i U_j^-1)) on seeded Haar-random SU(2) points have negative "
          "eigenvalues at beta = -1 and none at beta = +1.  These are functions of ONE link variable: they are "
          "gauge invariant only if the link is a self-loop (a cycle of length 1), so on a lattice this is a "
          "statement about the unprojected link space")
    # U(1): gauge-invariant loop states exp(i n sum_l theta_l), full tensor computation (ported from the verifier)
    u1_rows = []
    u1_ok = True
    for beta in (-1.0, 1.0):
        for Lloop, Ngrid in ((3, 64), (4, 32)):
            tg = 2 * math.pi * np.arange(Ngrid) / Ngrid
            kmat = np.exp(beta * np.cos(tg[:, None] - tg[None, :])) / Ngrid       # Haar-normalised kernel
            for ncharge in (1, 2):
                e1 = np.exp(1j * ncharge * tg) / math.sqrt(Ngrid)
                psi = e1
                for _ in range(Lloop - 1):
                    psi = np.multiply.outer(psi, e1)
                res = psi
                for ax in range(Lloop):
                    res = np.moveaxis(np.tensordot(kmat, np.moveaxis(res, ax, 0), axes=(1, 0)), 0, ax)
                val = float(np.vdot(psi, res).real)
                ref = float(mp.besseli(ncharge, beta)) ** Lloop
                u1_ok &= abs(val - ref) < 1e-12
                u1_rows.append(dict(beta=beta, links=Lloop, charge=ncharge, form=val, I_n_power_L=ref,
                                    negative=bool(val < 0)))
    u1_neg = [(r_["beta"], r_["links"], r_["charge"]) for r_ in u1_rows if r_["negative"]]
    u1_ok &= (u1_neg == [(-1.0, 3, 1)])
    # central-parity relation c_j(-beta) = (-1)^(2j) c_j(beta) behind the bipartite exception, SU(2), 2j <= 6
    cpos = su2_coeffs_quad(lambda cc: 2.0 * cc, 6)
    cneg = su2_coeffs_quad(lambda cc: -2.0 * cc, 6)
    parity_ok = all(abs(cneg[tj] - (-1) ** tj * cpos[tj]) < 1e-12 for tj in range(7)) and all(v > 0 for v in cpos)
    su2_loops = {"c_half_at_beta_-1": cneg[1], "loop_of_3_links": cneg[1] ** 3, "loop_of_4_links": cneg[1] ** 4}
    u1_ok &= parity_ok and su2_loops["loop_of_3_links"] < 0 < su2_loops["loop_of_4_links"]
    out["gauge_invariant_loops_U1_SU2"] = dict(U1=u1_rows, SU2_fundamental_loop=su2_loops,
                                               SU2_central_parity_c_j_minus_beta=parity_ok)
    R.add("E3a.spin_network_product_U1_loops", "numerical", out["gauge_invariant_loops_U1_SU2"],
          "1e-12 (trapezoid rule on the full L-fold torus grid; float64)", u1_ok,
          statement="U(1), gauge-invariant loop states psi = exp(i n sum_l theta_l) on a closed spatial loop of L "
          "links, full L-dimensional quadrature of <psi, K^(xL) psi> = I_n(beta)^L: at beta = -1 the form is "
          "NEGATIVE for the odd loop (L = 3, n = 1) and POSITIVE for the even loop (L = 4) and for even charge.  "
          "SU(2): c_j(-beta) = (-1)^(2j) c_j(beta) (quadrature, 2j <= 6), so the fundamental loop gives c^3 < 0 on "
          "3 links and c^4 > 0 on 4 links.  Hence for U(1)/SU(2) Wilson weights with beta < 0 link reflection "
          "positivity does NOT fail on gauge-invariant states of a bipartite spatial lattice (all cycles even; "
          "proof [P5](d)); it fails when the spatial graph has an odd cycle, e.g. on triangulated slices")
    # weight maximal at the identity, positive, monotone in tr W, yet not positive definite
    cm = su2_coeffs_quad(lambda c: np.log(3.0 + 2.0 * c - 0.2 * (4.0 * c * c - 1.0)), 4)
    cgrid = np.linspace(-1, 1, 2001)
    wv = 3.0 + 2.0 * cgrid - 0.2 * (4.0 * cgrid**2 - 1.0)
    cs_ = sp.symbols("c", real=True)
    w_sym = 3 + 2 * cs_ - sp.Rational(1, 5) * (4 * cs_**2 - 1)
    # exact: dw/dc = 2 - (8/5) c is decreasing with value 2/5 > 0 at c = 1, and w(-1) = 2/5 > 0
    mono_exact = (sp.diff(w_sym, cs_).subs(cs_, 1) == sp.Rational(2, 5)
                  and sp.diff(w_sym, cs_, 2) == -sp.Rational(8, 5) and w_sym.subs(cs_, -1) == sp.Rational(2, 5))
    ph_ = sp.symbols("phi", real=True)
    inv111 = sp.integrate((2 / sp.pi) * sp.sin(ph_) ** 2 * (1 + 2 * sp.cos(2 * ph_)) ** 3, (ph_, 0, sp.pi))
    mono_ok = (abs(cm[0] - 3.0) < 1e-12 and abs(cm[1] - 0.5) < 1e-12 and abs(cm[2] + 1.0 / 15.0) < 1e-12
               and bool(np.all(np.diff(wv) > 0)) and wv.min() > 0 and bool(mono_exact) and inv111 == 1)
    R.add("E3a.fail.monotone_not_PD", "exact",
          {"weight": "w = 3 + chi_(1/2) - (1/5) chi_1", "c_0": cm[0], "c_1/2": cm[1], "c_1": cm[2],
           "min_w": float(wv.min()), "dim_Inv(1x1x1)": int(inv111)}, "exact polynomial facts; coefficients 1e-12",
          mono_ok,
          statement="'any positive weight that decreases with holonomy is reflection positive' is FALSE: "
          "w = 3 + chi_(1/2) - chi_1/5 on SU(2) is positive (minimum 2/5) and strictly increasing in tr W "
          "(dw/dc = 2 - 8c/5 >= 2/5 on [-1,1], c = tr W/2, exact), i.e. maximal at W = 1, yet c_1 = -1/15 < 0 "
          "(orthogonality of characters; confirmed by quadrature), so <chi_1, K chi_1> < 0 on L^2(G).  The "
          "negativity is physical: spin 1 has trivial central character and int chi_1^3 = 1 (exact), so three "
          "spin-1 lines can meet at a site; a theta network of three spin-1 paths with an odd total number of "
          "links (paths of lengths 1, 3, 3 between neighbouring sites of a square or cubic lattice) has "
          "prod c = c_1^7 < 0 even on a bipartite lattice.  The exact condition is positive-definiteness of the "
          "loop weight on the admissible spin networks, not merely a positive cost for non-trivial holonomy")
    # mixed fundamental-adjoint scan (whole scan reported)
    step = P["e3_scan_step"]
    bf_list = [round(v, 6) for v in np.arange(0.0, 4.0 + 1e-9, step)]
    ba_list = [round(v, 6) for v in np.arange(-4.0, 4.0 + 1e-9, step)]
    J2 = P["e3_J2"]
    scan = []
    quadrant_ok = True
    n_neg = 0
    n_neg_integer_spin = 0
    for bf in bf_list:
        for ba in ba_list:
            c = su2_coeffs_quad(lambda cc: bf * cc + ba * (4.0 * cc * cc - 1.0) / 3.0, J2)
            ct_ = [v / c[0] for v in c]
            mn = min(ct_)
            arg = int(np.argmin(ct_))
            status = "PD" if mn > 1e-11 else ("indefinite" if mn < -1e-11 else "zero_coefficient")
            int_neg = any(ct_[tj] < -1e-11 for tj in range(0, J2 + 1, 2))
            scan.append([bf, ba, mn, arg, status, bool(int_neg)])
            n_neg += status == "indefinite"
            n_neg_integer_spin += bool(int_neg)
            if ba >= 0:
                quadrant_ok &= mn > -1e-11
    out["mixed_action_scan"] = dict(columns=["beta_f", "beta_a", "min_j c_j/c_0", "2j at min", "status",
                                             "negative coefficient at integer spin"],
                                    twoj_max=J2, rows=scan)
    boundary = {}
    for bf in bf_list:
        negs = [r[1] for r in scan if r[0] == bf and r[4] == "indefinite"]
        boundary[str(bf)] = max(negs) if negs else None
    all_below = all(r[4] == "indefinite" for r in scan if r[1] <= -0.5 + 1e-9)
    R.add("E3a.mixed_action_scan", "numerical",
          {"grid_points": len(scan), "indefinite_points": n_neg,
           "indefinite_points_with_negative_integer_spin_coefficient": n_neg_integer_spin,
           "all_points_with_beta_a_le_minus_0.5_indefinite": all_below,
           "largest_indefinite_beta_a_for_each_beta_f": boundary, "full_scan_in_section": "E3.mixed_action_scan"},
          "sign resolved when |c_j/c_0| > 1e-11; 2j <= %d" % J2, quadrant_ok and n_neg > 0 and all_below,
          statement="SU(2) mixed action w = exp(beta_f chi_(1/2)/2 + beta_a chi_1/3), beta_f in [0,4], beta_a in "
          "[-4,4]: for beta_f, beta_a >= 0 no coefficient with 2j <= %d is negative (consistent with [P5](e); "
          "beta_f = 0 gives vanishing half-integer coefficients); every grid point with beta_a <= -0.5 has a "
          "negative coefficient, i.e. the ONE-LINK kernel is indefinite on L^2(G).  Where a negative coefficient "
          "sits at integer spin (count in the receipt) the failure is physical on every lattice carrying an odd "
          "theta network of that spin; in general the physical criterion is the product over admissible spin "
          "networks ([P5](c)), which is not evaluated for general lattices here.  The whole grid is in the "
          "receipt; the boundary between beta_a = -0.5 and 0 is only resolved to the grid step" % J2)

    # ------------------------------------------------------------------ (b) dynamical 1+1 geometry
    # (b1) exact strip integration, links on all edges, one weight per triangle (finite group S_3)
    wsets = {"positive_definite": (5, 2, 1), "negative_sign_irrep": (3, 2, 1), "negative_standard_irrep": (1, 1, 3)}
    cases = []
    strip_ok = True
    nmax = P["e3_strip_nmax"]
    for wname, wcls in wsets.items():
        cr = s3_coeffs(wcls)
        for l1 in range(1, nmax):
            for l2 in range(1, nmax - l1 + 1):
                n = l1 + l2
                ups_list = list(combinations(range(n), l1))
                picks = [ups_list[0], ups_list[-1], ups_list[len(ups_list) // 2]]
                for ups in sorted(set(picks)):
                    word = [0 if i in ups else 1 for i in range(n)]
                    A = [int(v) for v in rng.integers(0, 6, size=l1)]
                    B = [int(v) for v in rng.integers(0, 6, size=l2)]
                    brute = Fraction(strip_sum_bruteforce(word, A, B, wcls), 6**n)
                    ca, cb = int(S3_CLASS[s3_prod(A)]), int(S3_CLASS[s3_prod(B)])
                    formula = sum(cr[r] ** n * S3_CHARS[r][ca] * S3_CHARS[r][cb] for r in S3_CHARS)
                    strip_ok &= (brute == formula)
                    cases.append(1)
    out["strip_integration"] = dict(group="S_3", weights={k: list(v) for k, v in wsets.items()},
                                    coefficients={k: s3_coeffs(v) for k, v in wsets.items()},
                                    cases=len(cases), max_triangles=nmax)
    R.add("E3b.strip_integration_lemma", "exact", out["strip_integration"], "exact (integers)", strip_ok,
          statement="2D gauge theory on a triangulated strip, links on all edges, class weight "
          "w = sum_r d_r c_r chi_r per triangle (w real, w(W^-1) = w(W)): integrating the l1+l2 time-like links "
          "gives  sum_r c_r^(l1+l2) chi_r(H_lower) conj chi_r(H_upper)  -- only the number of triangles and the "
          "two boundary holonomies survive (the standard cylinder amplitude of 2D lattice gauge theory; the "
          "usual attribution to Migdal is recalled, not verified; proof [P6]: "
          "int chi_r(XU) chi_s(U^-1 Y) dU = delta_rs chi_r(XY)/d_r glues triangles pairwise, the last gluing "
          "closes the annulus).  Verified by exact brute force over all link configurations for G = S_3 "
          "(non-abelian), including weights with negative character coefficients")
    # SU(2): the gluing identity by 3-dim quadrature
    beta = 0.7
    ng = 28
    xg, wg = np.polynomial.legendre.leggauss(ng)
    ps = 0.5 * math.pi * (xg + 1.0)
    wps = 0.5 * math.pi * wg * (2.0 / math.pi) * np.sin(ps) ** 2
    ct, wct = xg, 0.5 * wg
    az = 2.0 * math.pi * (np.arange(2 * ng) + 0.5) / (2 * ng)
    waz = np.full(2 * ng, 1.0 / (2 * ng))
    PS_, CT_, AZ_ = np.meshgrid(ps, ct, az, indexing="ij")
    W3 = wps[:, None, None] * wct[None, :, None] * waz[None, None, :]
    st = np.sqrt(1.0 - CT_**2)
    Uq = np.stack([np.cos(PS_), np.sin(PS_) * st * np.cos(AZ_), np.sin(PS_) * st * np.sin(AZ_), np.sin(PS_) * CT_])

    def qmul(a, b_):
        return np.stack([a[0] * b_[0] - a[1] * b_[1] - a[2] * b_[2] - a[3] * b_[3],
                         a[0] * b_[1] + a[1] * b_[0] + a[2] * b_[3] - a[3] * b_[2],
                         a[0] * b_[2] - a[1] * b_[3] + a[2] * b_[0] + a[3] * b_[1],
                         a[0] * b_[3] + a[1] * b_[2] - a[2] * b_[1] + a[3] * b_[0]])

    cj = su2_coeffs_quad(lambda cc: 2.0 * beta * cc, 12)
    glue_ok = True
    glue_rows = []
    for _ in range(3):
        X = rng.normal(size=4)
        X /= np.linalg.norm(X)
        Y = rng.normal(size=4)
        Y /= np.linalg.norm(Y)
        Xb = X.reshape(4, 1, 1, 1) * np.ones_like(PS_)
        Yb = Y.reshape(4, 1, 1, 1) * np.ones_like(PS_)
        Uinv = Uq * np.array([1, -1, -1, -1]).reshape(4, 1, 1, 1)
        lhs = float(np.sum(W3 * np.exp(beta * 2.0 * qmul(Xb, Uq)[0]) * np.exp(beta * 2.0 * qmul(Uinv, Yb)[0])))
        XY = qmul(X.reshape(4, 1), Y.reshape(4, 1))[0, 0]
        phi = math.acos(max(-1.0, min(1.0, XY)))
        rhs = sum((tj + 1) * cj[tj] ** 2 * (math.sin((tj + 1) * phi) / math.sin(phi)) for tj in range(13))
        glue_rows.append(dict(lhs=lhs, rhs=rhs))
        glue_ok &= abs(lhs - rhs) < 1e-9 * abs(rhs)
    R.add("E3b.su2_gluing_identity", "numerical", glue_rows, "relative 1e-9", glue_ok,
          statement="SU(2), Wilson weight: int w(XU) w(U^-1 Y) dU = sum_j d_j c_j^2 chi_j(XY) (Gauss quadrature on "
          "S^3): integrating out the space-like link shared by an up- and a down-triangle produces a diamond "
          "weight w*w whose character coefficients are the squares c_j^2 >= 0")

    # dressed transfer matrix, per-triangle model: exact rational verification for S_3
    Lb = P["e3_block_L"]
    gq = Fraction(1, 5)
    blk = []
    blk_ok = True
    for wname, wcls in wsets.items():
        cr = s3_coeffs(wcls)
        # quadratic form in the basis (l, indicator of conjugacy class): rational, congruent to the
        # operator in an orthonormal basis; not block-diagonal in this basis
        idx = [(l, c) for l in range(1, Lb + 1) for c in range(3)]
        Q = [[gq ** (l1 + l2) * K_frac(l1, l2)
              * sum(cr[r] ** (l1 + l2) * Fraction(S3_CLASS_SIZE[c1] * S3_CHARS[r][c1], 6)
                    * Fraction(S3_CLASS_SIZE[c2] * S3_CHARS[r][c2], 6) for r in S3_CHARS)
              for (l2, c2) in idx] for (l1, c1) in idx]
        D, _ = ldl_exact(Q)
        pd = all(d > 0 for d in D)
        # sector pivots predicted: (g c_r)^(2k)/k
        sec_ok = True
        for r in S3_CHARS:
            Tr = [[(gq * cr[r]) ** (l1 + l2) * K_frac(l1, l2) for l2 in range(1, Lb + 1)] for l1 in range(1, Lb + 1)]
            Dr, _ = ldl_exact(Tr)
            sec_ok &= all(Dr[k - 1] == (gq * cr[r]) ** (2 * k) / k for k in range(1, Lb + 1))
        blk.append(dict(weight=wname, coefficients=cr, size=len(idx), positive_definite=pd,
                        min_pivot=min(D), sector_pivots_match=sec_ok))
        blk_ok &= pd and sec_ok
    out["dressed_blocks_S3"] = blk
    R.add("E3b.dressed_T_per_triangle", "exact", blk, "exact rational LDL^T", blk_ok,
          statement="Per-triangle model.  Hilbert space: H = (+)_r l^2(N, weight 1/l) (x) C chi_r = functions "
          "psi(l, [holonomy]) (gauge-invariant functions of l link variables are class functions of the "
          "holonomy; rotations of the loop act trivially on them).  The dressed transfer matrix is "
          "T = (+)_r T_r,  T_r(l1,l2) = (g c_r)^(l1+l2) K(l1,l2) = G_r K G_r with G_r = diag((g c_r)^l).  This is a "
          "congruence of the positive kernel K for EVERY real c_r != 0, so T >= 0 for every real symmetric class "
          "weight, T > 0 iff no c_r vanishes; spec(T_r) = {F(g|c_r|)^(2(n+1))}, sector r trace class iff "
          "g|c_r| < 1/2 and bounded iff g|c_r| <= 1/2 (for w >= 0: |c_r| <= c_0, so the critical point is g c_0 = 1/2 and sectors with |c_r| < c_0 are "
          "gapped by 2(n+1) arccosh(c_0/|c_r|) in lattice units).  Verified exactly on truncated blocks for "
          "S_3 including weights with negative coefficients")
    R.add("E3b.refuted_iff_positive_coefficients", "exact",
          {"counterexamples": [b_ for b_ in blk if any(v < 0 for v in b_["coefficients"].values())]},
          "exact", any(b_["positive_definite"] and any(v < 0 for v in b_["coefficients"].values()) for b_ in blk),
          statement="The expected criterion 'dressed 1+1 transfer matrix positive iff all character coefficients "
          "c_r > 0' is FALSE for the per-triangle model: (g c_r)^(l1+l2) = (g c_r)^l1 (g c_r)^l2 factorises for "
          "either sign, a negative c_r is removed by the slice-local unitary |l> -> (-1)^l |l> (each triangle "
          "contains exactly one space-like link, so flipping all space-like links by a centre-like sign is a "
          "change of variables inside each slice).  Positivity there is a property of the geometry kernel K, "
          "of unitarity (Peter-Weyl) and of reality of the weight, NOT of the sign of the loop burden")
    # SU(2) Wilson, multiprecision
    mp.mp.dps = 40
    beta_m = mp.mpf("1.3")
    gm = mp.mpf("0.35")
    c0 = mp.besseli(1, 2 * beta_m) / beta_m
    su2_ok = True
    su2_rows = []
    for twoj in range(0, P["e3_J2"] + 1):
        ct_ = (mp.besseli(twoj + 1, 2 * beta_m) / beta_m) / c0
        A = mp.matrix(Lb, Lb)
        for i in range(1, Lb + 1):
            for j in range(1, Lb + 1):
                A[i - 1, j - 1] = (gm * ct_) ** (i + j) * mp.mpf(comb(i + j, i)) / (i + j)
        # LDL^T in multiprecision
        Lm = mp.eye(Lb)
        Dm = []
        for j in range(Lb):
            s = A[j, j] - sum(Lm[j, k] ** 2 * Dm[k] for k in range(j))
            Dm.append(s)
            for i in range(j + 1, Lb):
                Lm[i, j] = (A[i, j] - sum(Lm[i, k] * Lm[j, k] * Dm[k] for k in range(j))) / s
        pred = [(gm * ct_) ** (2 * k) / k for k in range(1, Lb + 1)]
        rel = max(abs(Dm[k] / pred[k] - 1) for k in range(Lb))
        su2_ok &= rel < mp.mpf(10) ** (-15) and all(d > 0 for d in Dm)
        su2_rows.append(dict(twoj=twoj, c_tilde=mp.nstr(ct_, 12), max_rel_pivot_dev=mp.nstr(rel, 3),
                             E0_sector=mp.nstr(2 * mp.acosh(1 / (2 * gm * ct_)), 12)))
    mp.mp.dps = 30
    out["dressed_blocks_SU2"] = dict(beta=1.3, g=0.35, L=Lb, rows=su2_rows)
    R.add("E3b.dressed_T_SU2_wilson", "numerical", out["dressed_blocks_SU2"], "pivot rel. dev < 1e-15 (40 digits)",
          su2_ok, statement="SU(2) Wilson weight, sectors j <= J, l <= L: LDL^T pivots of each sector equal "
          "(g c~_j)^(2k)/k > 0 with c~_j = I_(2j+1)(2 beta)/I_1(2 beta); sector ground energies "
          "2 arccosh(1/(2 g c~_j)) increase with j")

    # (b2) causal-link ('diamond') model: transports on time-like links only
    tor = []
    tor_ok = True
    emax = P["e3_torus_emax"]
    geoms = [((1,), [[0, 1]], (0,)), ((2,), [[0, 1, 0, 1]], (0,)), ((2,), [[0, 0, 1, 1]], (1,)),
             ((1, 1), [[0, 1], [1, 0]], (0, 0)), ((1, 2), [[0, 1, 1], [0, 1, 0]], (0, 1)),
             ((3,), [[0, 1, 0, 0, 1, 1]], (2,)), ((2, 2), [[0, 1, 0, 1], [0, 0, 1, 1]], (1, 0)),
             ((1, 3), [[0, 1, 1, 1], [0, 1, 0, 0]], (0, 2)), ((1, 1, 2), [[0, 1], [0, 1, 1], [0, 1, 0]], (0, 0, 1)),
             ((2, 3), [[0, 1, 0, 1, 1], [0, 0, 1, 0, 1]], (1, 2))]
    for wname, wcls in wsets.items():
        br = s3_coeffs(wcls)
        for lengths, words, shifts in geoms:
            E = sum(lengths[t] + lengths[(t + 1) % len(lengths)] for t in range(len(lengths)))
            if E > emax:
                continue
            brute, E_, nd = torus_diamond_sum_bruteforce(lengths, words, shifts, wcls)
            formula = sum(br[r] ** nd for r in S3_CHARS)
            tor_ok &= (Fraction(brute, 6**E_) == formula) and nd == sum(lengths)
            tor.append(dict(weight=wname, slice_lengths=list(lengths), links=E_, diamonds=nd))
    out["diamond_torus"] = tor
    R.add("E3b.diamond_model_factorisation", "exact", {"cases": len(tor), "max_links": emax}, "exact (integers)",
          tor_ok and len(tor) > 0,
          statement="Causal-link model (the program's native reading: transports only on direct causal = "
          "time-like links, one weight w_D = sum_r d_r b_r chi_r per causal diamond = per space-like edge; a "
          "diamond spans the two strips adjacent to its space-like edge).  The diamonds form a cell decomposition "
          "of the surface, so on a time-periodic stack of strips the gauge sum is sum_r prod_t b_r^(l_t): each "
          "slice contributes b_r^(l_t).  Verified by exact brute force over all link configurations for S_3 "
          "(including weights with negative coefficients).  Together with the 1+1 geometry sum this gives the "
          "sector trace formula Z_T = sum_r Tr[(D K_g B_r)^T]")
    Ld = min(P["e3_block_L"], 12)
    inert = []
    inert_ok = True
    for bq in (Fraction(1, 2), Fraction(-1, 2), Fraction(-2, 3)):
        Kg = [[gq ** (i + j) * K_frac(i, j) for j in range(1, Ld + 1)] for i in range(1, Ld + 1)]
        # N = K_g (D B) K_g is congruent to D B = diag(l b^l) through the invertible K_g
        DB = [l * bq**l for l in range(1, Ld + 1)]
        Nm = [[sum(Kg[i][k] * DB[k] * Kg[k][j] for k in range(Ld)) for j in range(Ld)] for i in range(Ld)]
        try:
            Dn, _ = ldl_exact(Nm)
            neg = sum(1 for d in Dn if d < 0)
            inertia_method = "exact LDL^T"
        except ZeroDivisionError:
            # a vanishing leading minor: count negative roots of the exact characteristic polynomial
            cp = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in Nm]).charpoly(lam)
            neg = negative_root_count_real_rooted(sp.Poly(cp.as_expr(), lam).all_coeffs())
            inertia_method = "Descartes sign count on the exact characteristic polynomial (real-rooted)"
        expect = sum(1 for v in DB if v < 0)
        # spectrum of M = D K_g B: ((1-s)/(1+s))^(n+1), s = sqrt(1-4 g^2 b)
        mp.mp.dps = 40
        Lsp = 48
        Mm = mp.matrix(Lsp, Lsp)
        gmp, bmp = mp.mpf(gq.numerator) / gq.denominator, mp.mpf(bq.numerator) / bq.denominator
        for i in range(1, Lsp + 1):
            for j in range(1, Lsp + 1):
                Mm[i - 1, j - 1] = i * gmp ** (i + j) * bmp**j * mp.mpf(comb(i + j, i)) / (i + j)
        ev = mp.eig(Mm, left=False, right=False)
        ev = sorted([mp.re(v) for v in ev], key=lambda v: -abs(v))
        s = mp.sqrt(1 - 4 * gmp**2 * bmp)
        rho = (1 - s) / (1 + s)
        dev = max(abs(ev[n] / rho ** (n + 1) - 1) for n in range(5))
        mp.mp.dps = 30
        inert.append(dict(b=bq, L=Ld, negative_pivots=neg, expected_negative=expect, method=inertia_method,
                          leading_eigenvalues=[mp.nstr(ev[n], 12) for n in range(4)],
                          exact_rho=mp.nstr(rho, 12), max_rel_dev_top5=mp.nstr(dev, 3)))
        inert_ok &= (neg == expect) and dev < mp.mpf(10) ** (-12)
    out["diamond_inertia"] = inert
    inert_ok &= ([r_["negative_pivots"] for r_ in inert] == [0, (Ld + 1) // 2, (Ld + 1) // 2])
    R.add("E3b.diamond_model_positivity", "exact", inert, "exact inertia; spectrum to 1e-12 (40 digits)", inert_ok,
          statement="DEFINITION: the dressed transfer matrix of sector r in the causal-link model is the operator "
          "M_r = D K_g B_r, D = diag(l), B_r = diag(b_r^l), whose powers give the time-periodic amplitudes, "
          "Z_T = sum_r Tr[M_r^T] (sector trace formula, checked by E3b.diamond_model_factorisation).  M_r is not "
          "symmetric.  For b_r >= 0 it has the same non-zero spectrum as the symmetrised form "
          "S_r = (D B_r)^(1/2) K_g (D B_r)^(1/2), a congruence of K_g > 0, hence positive semidefinite (definite "
          "iff b_r > 0).  In general K_g (D B_r) K_g is congruent to D B_r = diag(l b_r^l) (Sylvester; exact "
          "inertia computed here: no negative pivot for b = 1/2, one for every odd l for b = -1/2, -2/3), and "
          "spec(M_r) = {((1-s)/(1+s))^(n+1)}, s = sqrt(1 - 4 g^2 b_r), which alternates in sign for b_r < 0 "
          "(multiprecision spectrum of the truncation against the closed form).  Odd slice lengths occur, so no "
          "positive semidefinite operator reproduces the traces when some b_r < 0.  Hence: the dressed transfer "
          "matrix of the causal-link model is positive semidefinite iff all b_r >= 0, i.e. iff the diamond weight "
          "is a positive-definite class function (Wilson family: beta >= 0).  The per-triangle model is the "
          "special case b_r = c_r^2")
    R.lit("E3b.literature_2d_cdt_gauge",
          {"arXiv": "1305.3148", "verified": "title/authors/abstract only (Ambjorn, Ipsen, '2d CDT with gauge fields')",
           "not_verified": "their formulas; the sector decomposition above is derived and checked here"},
          "2d CDT coupled to gauge fields is exactly solvable (title/abstract only)")
    out["seconds"] = time.time() - t0
    return out


# ----------------------------------------------------------------------------------------------
# E4  2+1 causal triangulations: exhaustive one-step sandwiches between small S^2 triangulations
# ----------------------------------------------------------------------------------------------
E4_C_SOURCE = r"""
/* lemma_b_transfer.py, section E4: exhaustive enumeration of one-step 2+1 causal sandwiches.
   Search: every spatial triangle needs exactly one tetrahedron, every time-like triangle zero or two.
   A forced face with the fewest remaining candidates is branched on (exact cover with pairs); every
   closed candidate complex is then tested for the simplicial-manifold property (every vertex link a
   triangulated disc).  prune = 0: plain search.  prune >= 1: a closed cycle in the link of a time-like
   edge (a completed arc in the link of a space-like edge) must contain the whole link, and then no
   further tetrahedron may contain that edge.  prune >= 2: a vertex without open faces must have link
   Euler characteristic 1, and then no further tetrahedron may contain that vertex.  All three settings
   must return identical counts.  n22max caps the number of (2,2)-tetrahedra. */
#include <string.h>

#define MAXT 512
#define MAXF 512
#define MAXV 16
#define MAXC 24
#define MAXEC 96

typedef struct {
    int nt, nf, nv;
    int tface[MAXT][4];
    int tvert[MAXT][4];
    int kind[MAXT];
    int fmax[MAXF];
    int ncand[MAXF];
    int cand[MAXF][MAXC];
    int cnt[MAXF];
    int avail[MAXF];
    signed char status[MAXT];
    int trail[MAXT * 8];
    int ntrail;
    int n22;
    int prune;                      /* 1 = incremental edge-link pruning */
    int n22max;
    int slice[MAXV];                /* 0 lower, 1 upper */
    int eid[MAXV][MAXV];
    int espatial[MAXV * MAXV];
    int te[MAXT][6], tp[MAXT][6], tq[MAXT][6];   /* per tet: edge id and its link edge (p,q) */
    int necand[MAXV * MAXV];
    int ecand[MAXV * MAXV][MAXEC];
    int lnb[MAXV * MAXV][MAXV][2];
    int ldeg[MAXV * MAXV][MAXV];
    int etn[MAXV * MAXV];
    int fvert[MAXF][3];             /* vertices of each face */
    int open_at[MAXV];              /* faces at v still requiring a tetrahedron */
    int nedge_at[MAXV], ntri_at[MAXV], ntet_at[MAXV];
    int sdeg[MAXV];                 /* degree of v inside its own slice */
    int nvcand[MAXV];
    int vcand[MAXV][MAXT];
    long long hist[MAXT];
    long long raw, nodes, valid;
} ctx_t;

static ctx_t C;

static void set_out(int t) {
    C.status[t] = -1;
    C.trail[C.ntrail++] = t;
    for (int k = 0; k < 4; k++) C.avail[C.tface[t][k]]--;
}

/* walk along the (degree <= 2) link graph of edge e from w; returns the far end, or -1 on a cycle */
static int link_far_end(int e, int w, int *len) {
    int prev = -1, cur = w, n = 0;
    for (;;) {
        int d = C.ldeg[e][cur], nxt = -1;
        for (int i = 0; i < d; i++) { int x = C.lnb[e][cur][i]; if (x != prev) { nxt = x; break; } }
        if (nxt < 0) break;
        prev = cur; cur = nxt; n++;
        if (cur == w) { *len = n; return -1; }
    }
    *len = n;
    return cur;
}

static int include_tet(int t) {
    int ok = 1;
    C.status[t] = 1;
    C.trail[C.ntrail++] = t;
    if (C.kind[t] == 1) { C.n22++; if (C.n22 > C.n22max) ok = 0; }
    for (int k = 0; k < 4; k++) {
        int f = C.tface[t][k];
        C.avail[f]--;
        C.cnt[f]++;
        if (C.cnt[f] > C.fmax[f]) ok = 0;
        /* open-face bookkeeping: spatial faces are open at 0, timelike faces at 1 */
        int d_open = 0, d_tri = 0;
        if (C.fmax[f] == 1) { if (C.cnt[f] == 1) d_open = -1; }
        else { if (C.cnt[f] == 1) { d_open = 1; d_tri = 1; } else if (C.cnt[f] == 2) d_open = -1; }
        for (int j = 0; j < 3; j++) { C.open_at[C.fvert[f][j]] += d_open; C.ntri_at[C.fvert[f][j]] += d_tri; }
    }
    for (int k = 0; k < 4; k++) C.ntet_at[C.tvert[t][k]]++;
    int closed[6]; int nclosed = 0;
    if (C.prune) {
        /* add the six link edges; detect closed cycles / completed arcs */
        for (int k = 0; k < 6; k++) {
            int e = C.te[t][k], p = C.tp[t][k], q = C.tq[t][k];
            int len = 0, far = -2;
            if (ok && C.ldeg[e][p] < 2 && C.ldeg[e][q] < 2) far = link_far_end(e, p, &len);
            if (C.ldeg[e][p] < 2) C.lnb[e][p][C.ldeg[e][p]] = q;
            C.ldeg[e][p]++;
            if (C.ldeg[e][q] < 2) C.lnb[e][q][C.ldeg[e][q]] = p;
            C.ldeg[e][q]++;
            C.etn[e]++;
            if (C.etn[e] == 1 && !C.espatial[e]) { C.nedge_at[e / MAXV]++; C.nedge_at[e % MAXV]++; }
            if (!ok) continue;
            if (C.ldeg[e][p] > 2 || C.ldeg[e][q] > 2) { ok = 0; continue; }
            if (far == q) {
                /* a cycle of length len+1 has closed in the link of e */
                if (C.espatial[e]) { ok = 0; continue; }
                if (C.etn[e] != len + 1) { ok = 0; continue; }
                closed[nclosed++] = e;
            } else if (C.espatial[e]) {
                /* arc complete iff both ends of the path through (p,q) are terminal (same-slice) vertices */
                int l1 = 0, l2 = 0;
                int end1 = link_far_end(e, p, &l1);
                if (end1 >= 0) {
                    /* path through p: find the other end by walking from end1 */
                    int end2 = link_far_end(e, end1, &l2);
                    int se = C.espatial[e] - 1;   /* slice of the edge */
                    if (end2 >= 0 && C.slice[end1] == se && C.slice[end2] == se && end1 != end2) {
                        if (C.etn[e] != l2) { ok = 0; continue; }
                        closed[nclosed++] = e;
                    }
                }
            }
        }
    }
    if (!ok) return 0;
    for (int k = 0; k < 4; k++) {
        int f = C.tface[t][k];
        if (C.cnt[f] == C.fmax[f]) {
            for (int i = 0; i < C.ncand[f]; i++) {
                int u = C.cand[f][i];
                if (C.status[u] == 0) set_out(u);
            }
        }
    }
    for (int j = 0; j < nclosed; j++) {
        int e = closed[j];
        for (int i = 0; i < C.necand[e]; i++) {
            int u = C.ecand[e][i];
            if (C.status[u] == 0) set_out(u);
        }
    }
    if (C.prune >= 2) {
        /* a vertex whose link has no open face left is complete: its link must have Euler
           characteristic 1 (necessary for a disc) and no further tetrahedron may touch it */
        for (int k = 0; k < 4; k++) {
            int v = C.tvert[t][k];
            if (C.open_at[v] != 0) continue;
            int chi = (C.nedge_at[v] + C.sdeg[v]) - (C.ntri_at[v] + C.sdeg[v]) + C.ntet_at[v];
            if (chi != 1) return 0;
            for (int i = 0; i < C.nvcand[v]; i++) {
                int u = C.vcand[v][i];
                if (C.status[u] == 0) set_out(u);
            }
        }
    }
    return 1;
}

static void undo_to(int mark) {
    while (C.ntrail > mark) {
        int t = C.trail[--C.ntrail];
        if (C.status[t] == 1) {
            if (C.kind[t] == 1) C.n22--;
            for (int k = 0; k < 4; k++) {
                int f = C.tface[t][k];
                int d_open = 0, d_tri = 0;
                if (C.fmax[f] == 1) { if (C.cnt[f] == 1) d_open = 1; }
                else { if (C.cnt[f] == 1) { d_open = -1; d_tri = -1; } else if (C.cnt[f] == 2) d_open = 1; }
                for (int j = 0; j < 3; j++) { C.open_at[C.fvert[f][j]] += d_open; C.ntri_at[C.fvert[f][j]] += d_tri; }
                C.cnt[f]--; C.avail[f]++;
            }
            for (int k = 0; k < 4; k++) C.ntet_at[C.tvert[t][k]]--;
            if (C.prune) for (int k = 5; k >= 0; k--) {
                int e = C.te[t][k];
                C.ldeg[e][C.tp[t][k]]--; C.ldeg[e][C.tq[t][k]]--; C.etn[e]--;
                if (C.etn[e] == 0 && !C.espatial[e]) { C.nedge_at[e / MAXV]--; C.nedge_at[e % MAXV]--; }
            }
        } else {
            for (int k = 0; k < 4; k++) C.avail[C.tface[t][k]]++;
        }
        C.status[t] = 0;
    }
}

static int uf_find(int *p, int a) { while (p[a] != a) { p[a] = p[p[a]]; a = p[a]; } return a; }

/* tri: n triangles on vertex labels < MAXV. Returns 1 iff a triangulated 2-disc. */
static int is_disc(int tri[][3], int n) {
    int ecnt[MAXV][MAXV];
    int efirst[MAXV][MAXV];
    int used[MAXV];
    int par[MAXT];
    if (n <= 0) return 0;
    memset(ecnt, 0, sizeof(ecnt));
    memset(efirst, 0, sizeof(efirst));
    memset(used, 0, sizeof(used));
    for (int i = 0; i < n; i++) par[i] = i;
    for (int i = 0; i < n; i++) {
        for (int k = 0; k < 3; k++) {
            int a = tri[i][k], b = tri[i][(k + 1) % 3];
            used[a] = 1;
            if (ecnt[a][b] == 0) { efirst[a][b] = i; efirst[b][a] = i; }
            else {
                int ra = uf_find(par, efirst[a][b]), rb = uf_find(par, i);
                if (ra != rb) par[ra] = rb;
            }
            ecnt[a][b]++; ecnt[b][a]++;
            if (ecnt[a][b] > 2) return 0;
        }
    }
    int V = 0, E = 0, nb = 0;
    for (int a = 0; a < MAXV; a++) {
        if (used[a]) V++;
        for (int b = a + 1; b < MAXV; b++) if (ecnt[a][b]) { E++; if (ecnt[a][b] == 1) nb++; }
    }
    if (V - E + n != 1) return 0;
    if (nb < 3) return 0;
    int root = uf_find(par, 0);
    for (int i = 1; i < n; i++) if (uf_find(par, i) != root) return 0;
    /* every vertex star is a single fan */
    for (int u = 0; u < MAXV; u++) {
        if (!used[u]) continue;
        int p2[MAXV];
        for (int a = 0; a < MAXV; a++) p2[a] = a;
        for (int i = 0; i < n; i++) {
            int k;
            for (k = 0; k < 3; k++) if (tri[i][k] == u) break;
            if (k == 3) continue;
            int a = tri[i][(k + 1) % 3], b = tri[i][(k + 2) % 3];
            int ra = uf_find(p2, a), rb = uf_find(p2, b);
            if (ra != rb) p2[ra] = rb;
        }
        int r = -1;
        for (int a = 0; a < MAXV; a++) {
            if (!ecnt[u][a]) continue;
            int ra = uf_find(p2, a);
            if (r < 0) r = ra; else if (ra != r) return 0;
        }
    }
    /* boundary edges form exactly one cycle */
    {
        int bdeg[MAXV]; int p3[MAXV]; int r = -1;
        memset(bdeg, 0, sizeof(bdeg));
        for (int a = 0; a < MAXV; a++) p3[a] = a;
        for (int a = 0; a < MAXV; a++) for (int b = a + 1; b < MAXV; b++) if (ecnt[a][b] == 1) {
            bdeg[a]++; bdeg[b]++;
            int ra = uf_find(p3, a), rb = uf_find(p3, b);
            if (ra != rb) p3[ra] = rb;
        }
        for (int a = 0; a < MAXV; a++) {
            if (bdeg[a] == 0) continue;
            if (bdeg[a] != 2) return 0;
            int ra = uf_find(p3, a);
            if (r < 0) r = ra; else if (ra != r) return 0;
        }
    }
    return 1;
}

static int is_manifold(void) {
    static int tri[MAXT][3];
    int inc[MAXT], ninc = 0;
    for (int i = 0; i < C.ntrail; i++) if (C.status[C.trail[i]] == 1) inc[ninc++] = C.trail[i];
    for (int v = 0; v < C.nv; v++) {
        int n = 0;
        for (int ii = 0; ii < ninc; ii++) {
            int t = inc[ii];
            int k, m = 0, has = 0;
            for (k = 0; k < 4; k++) if (C.tvert[t][k] == v) has = 1;
            if (!has) continue;
            for (k = 0; k < 4; k++) if (C.tvert[t][k] != v) tri[n][m++] = C.tvert[t][k];
            n++;
        }
        if (!is_disc(tri, n)) return 0;
    }
    return 1;
}

static void rec(void) {
    C.nodes++;
    int best = -1, bestn = 1 << 30;
    for (int f = 0; f < C.nf; f++) {
        int c = C.cnt[f];
        if ((C.fmax[f] == 1 && c == 0) || (C.fmax[f] == 2 && c == 1)) {
            int a = C.avail[f];
            if (a == 0) return;
            if (a < bestn) { bestn = a; best = f; if (a == 1) break; }
        }
    }
    if (best < 0) {
        C.raw++;
        if (is_manifold()) { C.valid++; C.hist[C.n22]++; }
        return;
    }
    int opts[MAXC], no = 0;
    for (int i = 0; i < C.ncand[best]; i++) { int u = C.cand[best][i]; if (C.status[u] == 0) opts[no++] = u; }
    int outer = C.ntrail;
    for (int i = 0; i < no; i++) {
        int mark = C.ntrail;
        if (include_tet(opts[i])) rec();
        undo_to(mark);
        set_out(opts[i]);
    }
    undo_to(outer);
}

/* returns 0 on success, negative on invalid input */
int sandwich_enumerate(int nt, int nf, int nv, const int *tface, const int *tvert, const int *kind,
                       const int *fmax, const int *fvert, int npre, const int *pre, int n_lower, int prune, int n22max,
                       long long *hist_out, long long *stats_out) {
    if (nt > MAXT || nf > MAXF || nv > MAXV) return -1;
    memset(&C, 0, sizeof(C));
    C.nt = nt; C.nf = nf; C.nv = nv; C.prune = prune; C.n22max = n22max;
    for (int v = 0; v < nv; v++) C.slice[v] = (v >= n_lower);
    for (int a = 0; a < MAXV; a++) for (int b = 0; b < MAXV; b++) {
        int lo = a < b ? a : b, hi = a < b ? b : a;
        C.eid[a][b] = lo * MAXV + hi;
    }
    for (int a = 0; a < nv; a++) for (int b = a + 1; b < nv; b++)
        C.espatial[C.eid[a][b]] = (C.slice[a] == C.slice[b]) ? 1 + C.slice[a] : 0;
    for (int t = 0; t < nt; t++) {
        C.kind[t] = kind[t];
        for (int k = 0; k < 4; k++) { C.tface[t][k] = tface[4 * t + k]; C.tvert[t][k] = tvert[4 * t + k]; }
    }
    for (int f = 0; f < nf; f++) {
        C.fmax[f] = fmax[f];
        for (int j = 0; j < 3; j++) C.fvert[f][j] = fvert[3 * f + j];
        if (fmax[f] == 1) for (int j = 0; j < 3; j++) { C.open_at[C.fvert[f][j]]++; C.sdeg[C.fvert[f][j]]++; }
    }
    for (int t = 0; t < nt; t++) for (int k = 0; k < 4; k++) {
        int v = C.tvert[t][k];
        C.vcand[v][C.nvcand[v]++] = t;
    }
    for (int t = 0; t < nt; t++) {
        int k = 0;
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            int e = C.eid[C.tvert[t][i]][C.tvert[t][j]];
            int o[2], m = 0;
            for (int x = 0; x < 4; x++) if (x != i && x != j) o[m++] = C.tvert[t][x];
            C.te[t][k] = e; C.tp[t][k] = o[0]; C.tq[t][k] = o[1]; k++;
            if (C.necand[e] >= MAXEC) return -5;
            C.ecand[e][C.necand[e]++] = t;
        }
    }
    for (int t = 0; t < nt; t++) for (int k = 0; k < 4; k++) {
        int f = C.tface[t][k];
        if (f < 0 || f >= nf) return -2;
        if (C.ncand[f] >= MAXC) return -3;
        C.cand[f][C.ncand[f]++] = t;
    }
    for (int f = 0; f < nf; f++) C.avail[f] = C.ncand[f];
    int ok = 1;
    for (int i = 0; i < npre && ok; i++) {
        if (pre[i] < 0 || pre[i] >= nt) return -4;
        if (C.status[pre[i]] != 0) { ok = 0; break; }
        ok = include_tet(pre[i]);
    }
    if (ok) rec();
    for (int i = 0; i < nt; i++) hist_out[i] = C.hist[i];
    stats_out[0] = C.raw; stats_out[1] = C.valid; stats_out[2] = C.nodes;
    return 0;
}
"""


E4_ALT_C_SOURCE = r"""
/* lemma_b_transfer.py, section E4: SECOND, independent enumerator of one-step 2+1 causal sandwiches
   (port of the verifier's enumerator; a different search from the exact-cover enumerator above).
   Definition used: a sandwich between a lower labelled simplicial 2-sphere T1 (vertices 0..n1-1) and an
   upper one T2 (vertices n1..n1+n2-1) is a set of tetrahedra of types (3,1) [lower triangle + upper vertex],
   (2,2) [lower edge + upper edge], (1,3) [lower vertex + upper triangle] such that the resulting pure
   3-complex is a simplicial manifold with boundary (every vertex link a triangulated 2-disc) whose boundary
   is exactly T1 u T2 (every spatial triangle in exactly one tetrahedron, every time-like triangle in two).
   Search: interleaved schedule  ASSIGN(f) -> ROW(e) -> VERT(a):
     ASSIGN(f): choose the apex alpha(f) of lower triangle f.
     ROW(e):   as soon as both lower triangles at lower edge e have apexes, choose the set S(e) of upper edges
               e2 with (e,e2) a (2,2)-tetrahedron.  mode 0: every subset satisfying the face-pairing parity of
               the time-like triangles (e,b); mode 1: only simple paths between the two apexes (uses the lemma
               that the link of a boundary edge is an arc).
     VERT(a):  as soon as all lower edges at lower vertex a have rows, the set U(a) of upper triangles with
               apex a must have mod-2 boundary {e2: #(2,2) tets containing (a,e2) is odd}: at most two
               candidates (two-colouring of the upper sphere).  early=1: test the link of a to be a disc now.
   END: all upper triangles must have an apex; then the complete definition is re-tested from scratch
        (face incidences recounted, every vertex link tested to be a disc).
   firstb >= 0 restricts the apex of the first lower triangle to that upper vertex (orbit decomposition).
   Returns 0, or a negative code on invalid input / capacity overflow (never a silent truncation). */
#include <stdlib.h>
#include <string.h>

#define MV 8
#define MT 12
#define ME 20
#define NV 16
#define MAXLT 128
#define MAXTET 160

static int n1, n2, nt1, nt2, ne1, ne2;
static int T1[MT][3], T2[MT][3];
static int E1[ME][2], E2[ME][2];
static int e1tri[ME][2], e2tri[ME][2];
static int e2id[MV][MV];
static int nopt[MV][MV];
static int *optm[MV][MV];
static int vdeg1[MV];
static int vedges1[MV][MV];
static int vtris1[MV][MT], nvtris1[MV];
static int t2edges[MT][3];
static int mode, early, cap, firstb, overflow;
enum { ASSIGN, ROW, VERT };
static int sched_type[64], sched_idx[64], nsched;
static int alpha_[MT], rowmask[ME], cnt[MV][ME], taken, beta_[MT], n22;
static long long hist[MAXTET], nodes, raw_end, valid;

static int popc(int x) { int c = 0; while (x) { c += x & 1; x >>= 1; } return c; }

/* disc test: connected surface with non-empty boundary and Euler characteristic 1 */
static int is_disc(int tri[][3], int n) {
    int ec[NV][NV]; int used[NV]; int V = 0, E = 0, nb = 0;
    if (n < 1) return 0;
    if (n > MAXLT) { overflow = 1; return 0; }
    memset(ec, 0, sizeof(ec)); memset(used, 0, sizeof(used));
    for (int i = 0; i < n; i++) {
        int a = tri[i][0], b = tri[i][1], c = tri[i][2];
        if (a == b || a == c || b == c) return 0;
        used[a] = used[b] = used[c] = 1;
        ec[a][b]++; ec[b][a]++; ec[a][c]++; ec[c][a]++; ec[b][c]++; ec[c][b]++;
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        int same = 0;
        for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) if (tri[i][k] == tri[j][l]) same++;
        if (same == 3) return 0;
    }
    for (int a = 0; a < NV; a++) {
        if (used[a]) V++;
        for (int b = a + 1; b < NV; b++) if (ec[a][b]) {
            if (ec[a][b] > 2) return 0;
            E++; if (ec[a][b] == 1) nb++;
        }
    }
    if (V - E + n != 1) return 0;
    if (nb < 3) return 0;
    {
        int comp[MAXLT]; int stack[MAXLT], sp = 0, seen = 1;
        memset(comp, 0, sizeof(comp)); comp[0] = 1; stack[sp++] = 0;
        while (sp) {
            int i = stack[--sp];
            for (int j = 0; j < n; j++) if (!comp[j]) {
                int same = 0;
                for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) if (tri[i][k] == tri[j][l]) same++;
                if (same == 2) { comp[j] = 1; stack[sp++] = j; seen++; }
            }
        }
        if (seen != n) return 0;
    }
    for (int u = 0; u < NV; u++) {
        if (!used[u]) continue;
        int adj[NV][2], deg[NV]; int nbv = 0, start = -1;
        memset(deg, 0, sizeof(deg));
        for (int i = 0; i < n; i++) {
            int k;
            for (k = 0; k < 3; k++) if (tri[i][k] == u) break;
            if (k == 3) continue;
            int x = tri[i][(k + 1) % 3], y = tri[i][(k + 2) % 3];
            if (deg[x] >= 2 || deg[y] >= 2) return 0;
            adj[x][deg[x]++] = y; adj[y][deg[y]++] = x;
        }
        for (int x = 0; x < NV; x++) if (deg[x]) { nbv++; if (start < 0) start = x; }
        {
            int seenv[NV]; int stack[NV], sp = 0, c = 1;
            memset(seenv, 0, sizeof(seenv)); seenv[start] = 1; stack[sp++] = start;
            while (sp) {
                int x = stack[--sp];
                for (int k = 0; k < deg[x]; k++) { int y = adj[x][k]; if (!seenv[y]) { seenv[y] = 1; stack[sp++] = y; c++; } }
            }
            if (c != nbv) return 0;
        }
    }
    return 1;
}

static int link_of_lower(int a, int U, int tri[][3]) {
    int n = 0;
    for (int i = 0; i < nvtris1[a]; i++) {
        int f = vtris1[a][i]; int m = 0;
        for (int k = 0; k < 3; k++) if (T1[f][k] != a) tri[n][m++] = T1[f][k];
        tri[n][2] = n1 + alpha_[f]; n++;
    }
    for (int i = 0; i < vdeg1[a]; i++) {
        int e = vedges1[a][i]; int c = (E1[e][0] == a) ? E1[e][1] : E1[e][0];
        for (int j = 0; j < ne2; j++) if (rowmask[e] >> j & 1) {
            if (n >= MAXTET) { overflow = 1; return n; }
            tri[n][0] = c; tri[n][1] = n1 + E2[j][0]; tri[n][2] = n1 + E2[j][1]; n++;
        }
    }
    for (int h = 0; h < nt2; h++) if (U >> h & 1) {
        if (n >= MAXTET) { overflow = 1; return n; }
        tri[n][0] = n1 + T2[h][0]; tri[n][1] = n1 + T2[h][1]; tri[n][2] = n1 + T2[h][2]; n++;
    }
    return n;
}

static void sort3(int *v) {
    if (v[0] > v[1]) { int s = v[0]; v[0] = v[1]; v[1] = s; }
    if (v[1] > v[2]) { int s = v[1]; v[1] = v[2]; v[2] = s; }
    if (v[0] > v[1]) { int s = v[0]; v[0] = v[1]; v[1] = s; }
}

/* full from-scratch test of the complete complex */
static int final_test(void) {
    static int tets[MAXTET][4]; int nt = 0;
    static unsigned char tc[NV][NV][NV];
    static int tri[MAXTET][3];
    if (nt1 + n22 + nt2 > MAXTET) { overflow = 1; return 0; }
    for (int f = 0; f < nt1; f++) { tets[nt][0] = T1[f][0]; tets[nt][1] = T1[f][1]; tets[nt][2] = T1[f][2]; tets[nt][3] = n1 + alpha_[f]; nt++; }
    for (int e = 0; e < ne1; e++) for (int j = 0; j < ne2; j++) if (rowmask[e] >> j & 1) {
        tets[nt][0] = E1[e][0]; tets[nt][1] = E1[e][1]; tets[nt][2] = n1 + E2[j][0]; tets[nt][3] = n1 + E2[j][1]; nt++;
    }
    for (int h = 0; h < nt2; h++) { tets[nt][0] = beta_[h]; tets[nt][1] = n1 + T2[h][0]; tets[nt][2] = n1 + T2[h][1]; tets[nt][3] = n1 + T2[h][2]; nt++; }
    memset(tc, 0, sizeof(tc));
    for (int t = 0; t < nt; t++) for (int o = 0; o < 4; o++) {
        int v[3], m = 0;
        for (int k = 0; k < 4; k++) if (k != o) v[m++] = tets[t][k];
        sort3(v);
        tc[v[0]][v[1]][v[2]]++;
    }
    int N = n1 + n2;
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) for (int c = b + 1; c < N; c++) {
        int k = tc[a][b][c];
        int spatial = (c < n1) || (a >= n1);
        if (spatial) { if (k > 1) return 0; }
        else if (k != 0 && k != 2) return 0;
    }
    for (int f = 0; f < nt1; f++) {
        int v[3] = { T1[f][0], T1[f][1], T1[f][2] };
        sort3(v);
        if (tc[v[0]][v[1]][v[2]] != 1) return 0;
    }
    for (int h = 0; h < nt2; h++) {
        int v[3] = { n1 + T2[h][0], n1 + T2[h][1], n1 + T2[h][2] };
        sort3(v);
        if (tc[v[0]][v[1]][v[2]] != 1) return 0;
    }
    for (int v = 0; v < N; v++) {
        int n = 0;
        for (int t = 0; t < nt; t++) {
            int has = 0;
            for (int k = 0; k < 4; k++) if (tets[t][k] == v) has = 1;
            if (!has) continue;
            int m = 0;
            for (int k = 0; k < 4; k++) if (tets[t][k] != v) tri[n][m++] = tets[t][k];
            n++;
        }
        if (!is_disc(tri, n)) return 0;
    }
    return 1;
}

static void step(int i) {
    nodes++;
    if (i == nsched) {
        if (taken != (1 << nt2) - 1) return;
        raw_end++;
        if (final_test()) { valid++; hist[n22]++; }
        return;
    }
    int ty = sched_type[i], ix = sched_idx[i];
    if (ty == ASSIGN) {
        for (int b = 0; b < n2; b++) {
            if (i == 0 && firstb >= 0 && b != firstb) continue;
            alpha_[ix] = b; step(i + 1);
        }
    } else if (ty == ROW) {
        int e = ix, b = alpha_[e1tri[e][0]], bb = alpha_[e1tri[e][1]];
        int a0 = E1[e][0], a1 = E1[e][1];
        for (int k = 0; k < nopt[b][bb]; k++) {
            int S = optm[b][bb][k]; int s = popc(S);
            if (n22 + s > cap) continue;
            int ok = 1;
            for (int j = 0; j < ne2; j++) if (S >> j & 1) { cnt[a0][j]++; cnt[a1][j]++; if (cnt[a0][j] > 2 || cnt[a1][j] > 2) ok = 0; }
            if (ok) { rowmask[e] = S; n22 += s; step(i + 1); n22 -= s; rowmask[e] = 0; }
            for (int j = 0; j < ne2; j++) if (S >> j & 1) { cnt[a0][j]--; cnt[a1][j]--; }
        }
    } else {
        int a = ix; int d = 0;
        for (int j = 0; j < ne2; j++) if (cnt[a][j] == 1) d |= 1 << j;
        int col[MT]; for (int h = 0; h < nt2; h++) col[h] = -1;
        int stack[MT], sp = 0; col[0] = 0; stack[sp++] = 0; int ok = 1;
        while (sp && ok) {
            int h = stack[--sp];
            for (int k = 0; k < 3; k++) {
                int j = t2edges[h][k]; int g = (e2tri[j][0] == h) ? e2tri[j][1] : e2tri[j][0];
                int c = col[h] ^ ((d >> j) & 1);
                if (col[g] < 0) { col[g] = c; stack[sp++] = g; }
                else if (col[g] != c) { ok = 0; break; }
            }
        }
        if (!ok) return;
        for (int side = 0; side < 2; side++) {
            int U = 0;
            for (int h = 0; h < nt2; h++) if (col[h] == side) U |= 1 << h;
            if (U & taken) continue;
            if (early) {
                static int tri[MAXTET][3];
                int n = link_of_lower(a, U, tri);
                if (!is_disc(tri, n)) continue;
            }
            int save = taken; taken |= U;
            for (int h = 0; h < nt2; h++) if (U >> h & 1) beta_[h] = a;
            step(i + 1);
            taken = save;
        }
    }
}

static int build_edges(int T[][3], int nt, int E[][2], int etri[][2]) {
    int ne = 0;
    for (int f = 0; f < nt; f++) for (int k = 0; k < 3; k++) {
        int a = T[f][k], b = T[f][(k + 1) % 3];
        if (a > b) { int s = a; a = b; b = s; }
        int j;
        for (j = 0; j < ne; j++) if (E[j][0] == a && E[j][1] == b) break;
        if (j == ne) { if (ne >= ME) return -1; E[ne][0] = a; E[ne][1] = b; etri[ne][0] = f; etri[ne][1] = -1; ne++; }
        else { if (etri[j][1] != -1) return -1; etri[j][1] = f; }
    }
    for (int j = 0; j < ne; j++) if (etri[j][1] < 0) return -1;
    return ne;
}

int alt_enumerate(int n1_, int nt1_, const int *t1, int n2_, int nt2_, const int *t2, int cap_, int mode_,
                  int early_, int firstb_, long long *hist_out, int nhist, long long *stats_out) {
    if (n1_ < 4 || n2_ < 4 || n1_ > MV || n2_ > MV || nt1_ > MT || nt2_ > MT) return -1;
    if (nt1_ != 2 * n1_ - 4 || nt2_ != 2 * n2_ - 4 || nhist < MAXTET) return -2;
    for (int b = 0; b < MV; b++) for (int bb = 0; bb < MV; bb++) if (optm[b][bb]) { free(optm[b][bb]); optm[b][bb] = 0; }
    memset(nopt, 0, sizeof(nopt)); memset(vdeg1, 0, sizeof(vdeg1)); memset(nvtris1, 0, sizeof(nvtris1));
    memset(alpha_, 0, sizeof(alpha_)); memset(rowmask, 0, sizeof(rowmask)); memset(cnt, 0, sizeof(cnt));
    memset(beta_, 0, sizeof(beta_)); memset(hist, 0, sizeof(hist));
    taken = 0; n22 = 0; nodes = 0; raw_end = 0; valid = 0; overflow = 0; nsched = 0;
    n1 = n1_; n2 = n2_; nt1 = nt1_; nt2 = nt2_; cap = cap_; mode = mode_; early = early_; firstb = firstb_;
    for (int f = 0; f < nt1; f++) for (int k = 0; k < 3; k++) { T1[f][k] = t1[3 * f + k]; if (T1[f][k] < 0 || T1[f][k] >= n1) return -3; }
    for (int f = 0; f < nt2; f++) for (int k = 0; k < 3; k++) { T2[f][k] = t2[3 * f + k]; if (T2[f][k] < 0 || T2[f][k] >= n2) return -3; }
    ne1 = build_edges(T1, nt1, E1, e1tri);
    ne2 = build_edges(T2, nt2, E2, e2tri);
    if (ne1 != 3 * n1 - 6 || ne2 != 3 * n2 - 6) return -4;
    memset(e2id, -1, sizeof(e2id));
    for (int j = 0; j < ne2; j++) { e2id[E2[j][0]][E2[j][1]] = j; e2id[E2[j][1]][E2[j][0]] = j; }
    for (int h = 0; h < nt2; h++) for (int k = 0; k < 3; k++) t2edges[h][k] = e2id[T2[h][k]][T2[h][(k + 1) % 3]];
    for (int e = 0; e < ne1; e++) for (int k = 0; k < 2; k++) vedges1[E1[e][k]][vdeg1[E1[e][k]]++] = e;
    for (int f = 0; f < nt1; f++) for (int k = 0; k < 3; k++) vtris1[T1[f][k]][nvtris1[T1[f][k]]++] = f;
    /* row options, sorted by size */
    {
        int nsub = 1 << ne2;
        unsigned char *pc = malloc(nsub);
        if (!pc) return -5;
        for (int S = 0; S < nsub; S++) pc[S] = (unsigned char)popc(S);
        for (int b = 0; b < n2; b++) for (int bb = 0; bb < n2; bb++) {
            int nbuf = 0, capbuf = 256;
            int *buf = malloc(sizeof(int) * capbuf);
            if (!buf) { free(pc); return -5; }
            for (int sz = 0; sz <= ne2; sz++)
            for (int S = 0; S < nsub; S++) {
                if (pc[S] != sz) continue;
                int deg[MV]; memset(deg, 0, sizeof(deg));
                for (int j = 0; j < ne2; j++) if (S >> j & 1) { deg[E2[j][0]]++; deg[E2[j][1]]++; }
                int ok = 1, touched = 0;
                for (int v = 0; v < n2; v++) {
                    if (deg[v]) touched++;
                    if (b != bb && (v == b || v == bb)) { if (deg[v] != 1) ok = 0; }
                    else if (b == bb && v == b) { if (deg[v] != 0) ok = 0; }
                    else if (deg[v] != 0 && deg[v] != 2) ok = 0;
                }
                if (!ok) continue;
                if (mode == 1) {
                    if (b == bb) { if (S != 0) continue; }
                    else if (touched != sz + 1) continue;       /* a single simple path: connected and acyclic */
                }
                if (nbuf == capbuf) { capbuf *= 2; buf = realloc(buf, sizeof(int) * capbuf); if (!buf) { free(pc); return -5; } }
                buf[nbuf++] = S;
            }
            optm[b][bb] = buf; nopt[b][bb] = nbuf;
        }
        free(pc);
    }
    /* schedule */
    {
        int tdone[MT] = {0}, edone[ME] = {0}, vdone[MV] = {0};
        for (int it = 0; it < nt1; it++) {
            int pick = -1;
            for (int f = 0; f < nt1 && pick < 0; f++) {
                if (tdone[f]) continue;
                if (it == 0) { pick = f; break; }
                for (int e = 0; e < ne1; e++) {
                    int g = -1;
                    if (e1tri[e][0] == f) g = e1tri[e][1]; else if (e1tri[e][1] == f) g = e1tri[e][0];
                    if (g >= 0 && tdone[g]) { pick = f; break; }
                }
            }
            if (pick < 0) return -6;
            tdone[pick] = 1; sched_type[nsched] = ASSIGN; sched_idx[nsched++] = pick;
            for (int e = 0; e < ne1; e++) if (!edone[e] && tdone[e1tri[e][0]] && tdone[e1tri[e][1]]) {
                edone[e] = 1; sched_type[nsched] = ROW; sched_idx[nsched++] = e;
                for (int k = 0; k < 2; k++) {
                    int a = E1[e][k]; if (vdone[a]) continue;
                    int all = 1;
                    for (int q = 0; q < vdeg1[a]; q++) if (!edone[vedges1[a][q]]) all = 0;
                    if (all) { vdone[a] = 1; sched_type[nsched] = VERT; sched_idx[nsched++] = a; }
                }
            }
        }
        int cA = 0, cR = 0, cV = 0;
        for (int i = 0; i < nsched; i++) { if (sched_type[i] == ASSIGN) cA++; else if (sched_type[i] == ROW) cR++; else cV++; }
        if (cA != nt1 || cR != ne1 || cV != n1) return -6;
    }
    step(0);
    if (overflow) return -7;
    for (int k = 0; k < MAXTET; k++) hist_out[k] = hist[k];
    stats_out[0] = nodes; stats_out[1] = raw_end; stats_out[2] = valid;
    return 0;
}
"""


def _find_gcc():
    gcc = shutil.which("gcc")
    if gcc is None:
        for cand in ("C:/Strawberry/c/bin/gcc.exe", "/c/Strawberry/c/bin/gcc"):
            if os.path.exists(cand):
                gcc = cand
                break
    if gcc is None:
        raise RuntimeError("E4: gcc not found; the C sandwich enumerators are required (no fallback)")
    return gcc


def e4_compile_one(name, source):
    """Compile one C enumerator into lemmas/_build/b1_transfer/ FRESHLY for this run (an older binary is
    never reused, so a stale or corrupted library cannot be picked up).  No fallback: raises on failure."""
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    tag = hashlib.sha256(source.encode()).hexdigest()[:12]
    ext = ".dll" if os.name == "nt" else ".so"
    src = BUILD_DIR / ("%s_%s.c" % (name, tag))
    lib = BUILD_DIR / ("%s_%s_run%d%s" % (name, tag, os.getpid(), ext))
    src.write_text(source)
    cmd = [_find_gcc(), "-O2", "-shared", "-o", str(lib), str(src)]
    if os.name != "nt":
        cmd.insert(1, "-fPIC")
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not lib.exists():
        raise RuntimeError("E4: compilation of the C enumerator '%s' failed (no fallback):\n%s\n%s"
                           % (name, res.stdout, res.stderr))
    return lib


def e4_compile():
    """Both enumerators.  Returns {'primary': path, 'alt': path}."""
    return {"primary": e4_compile_one("sandwich", E4_C_SOURCE), "alt": e4_compile_one("sandwich_alt", E4_ALT_C_SOURCE)}


def e4_cleanup(libs):
    """After all worker processes have exited: keep one copy of each freshly built library under its
    source-hash name (a build artefact, never loaded by a later run) and remove the per-run file."""
    for lib in (libs or {}).values():
        lib = Path(lib)
        final = lib.with_name(lib.name.split("_run")[0] + lib.suffix)
        try:
            os.replace(lib, final)
        except OSError:
            try:
                lib.unlink()
            except OSError:
                pass


def tri_edges(tris):
    e = set()
    for t in tris:
        for c in combinations(t, 2):
            e.add(c)
    return sorted(e)


def is_sphere_triangulation(tris, n):
    """Simplicial 2-sphere on exactly the vertex set {0..n-1}."""
    if len(tris) != 2 * n - 4:
        return False
    cnt = defaultdict(int)
    for t in tris:
        for c in combinations(t, 2):
            cnt[c] += 1
    if len(cnt) != 3 * n - 6 or any(v != 2 for v in cnt.values()):
        return False
    for v in range(n):
        adj = defaultdict(list)
        for t in tris:
            if v in t:
                a, b = [u for u in t if u != v]
                adj[a].append(b)
                adj[b].append(a)
        if len(adj) < 3 or any(len(x) != 2 for x in adj.values()):
            return False
        start = next(iter(adj))
        seen = {start}
        stack = [start]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
        if len(seen) != len(adj):
            return False
    # connected (then chi = 2 forces a sphere)
    seen = {0}
    stack = [0]
    nb = defaultdict(set)
    for a, b in cnt:
        nb[a].add(b)
        nb[b].add(a)
    while stack:
        a = stack.pop()
        for b in nb[a]:
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return len(seen) == n


def canonical_form(tris, n):
    best = None
    for p in permutations(range(n)):
        img = tuple(sorted(tuple(sorted(p[v] for v in t)) for t in tris))
        if best is None or img < best:
            best = img
    return best


def automorphisms(tris, n):
    S = set(tris)
    return [p for p in permutations(range(n)) if all(tuple(sorted(p[v] for v in t)) in S for t in tris)]


def has_orientation_reversing_automorphism(tris, n, auts):
    """Orient the sphere consistently, then test every automorphism."""
    orient = {tris[0]: tris[0]}
    stack = [tris[0]]
    edge_tris = defaultdict(list)
    for t in tris:
        for c in combinations(t, 2):
            edge_tris[c].append(t)
    while stack:
        t = stack.pop()
        o = orient[t]
        for k in range(3):
            a, b = o[k], o[(k + 1) % 3]
            for u in edge_tris[tuple(sorted((a, b)))]:
                if u not in orient:
                    c = [v for v in u if v not in (a, b)][0]
                    orient[u] = (b, a, c)          # neighbouring triangle traverses the shared edge backwards
                    stack.append(u)
    def cyc(o):
        i = o.index(min(o))
        return (o[i], o[(i + 1) % 3], o[(i + 2) % 3])
    oriented = {cyc(o) for o in orient.values()}
    for p in auts:
        o = orient[tris[0]]
        img = cyc((p[o[0]], p[o[1]], p[o[2]]))
        if img not in oriented:
            return True
    return False


NAMED_SPHERES = {
    "tet4": (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]),
    "bip5": (5, [(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 1, 4), (1, 2, 4), (0, 2, 4)]),
    "oct6": (6, [(0, 1, 4), (0, 1, 5), (1, 2, 4), (1, 2, 5), (2, 3, 4), (2, 3, 5), (0, 3, 4), (0, 3, 5)]),
    "sub6": (6, [(0, 1, 5), (1, 3, 5), (0, 3, 5), (1, 2, 3), (0, 2, 3), (0, 1, 4), (1, 2, 4), (0, 2, 4)]),
}


def e4_sphere_census(nmax):
    """Brute force over all (2n-4)-subsets of triangles on n labelled vertices, n <= nmax <= 6."""
    census = {}
    for n in range(4, nmax + 1):
        labelled = [sub for sub in combinations(list(combinations(range(n), 3)), 2 * n - 4)
                    if is_sphere_triangulation(sub, n)]
        classes = defaultdict(int)
        for sub in labelled:
            deg = tuple(sorted(sum(1 for t in sub if v in t) for v in range(n)))
            classes[deg] += 1
        census[n] = dict(labelled=len(labelled), by_degree_sequence={str(k): v for k, v in classes.items()},
                         labelled_list=labelled)
    return census


def e4_build_problem(n1, T1, n2, T2):
    """Candidate tetrahedra and faces for sandwiches with lower sphere T1 (vertices 0..n1-1) and upper
    sphere T2 (given on 0..n2-1, shifted to n1..n1+n2-1)."""
    T1 = [tuple(sorted(t)) for t in T1]
    T2s = [tuple(sorted(v + n1 for v in t)) for t in T2]
    E1 = tri_edges(T1)
    E2 = tri_edges(T2s)
    tets, tfaces, kinds, face_id, face_max = [], [], [], {}, []
    apex_tet = {}

    def fid(key, mx):
        if key not in face_id:
            face_id[key] = len(face_max)
            face_max.append(mx)
        return face_id[key]

    for fi, f in enumerate(T1):
        for b in range(n1, n1 + n2):
            apex_tet[(fi, b - n1)] = len(tets)
            tfaces.append([fid(f, 1)] + [fid(tuple(sorted(e + (b,))), 2) for e in combinations(f, 2)])
            tets.append(tuple(sorted(f + (b,))))
            kinds.append(0)
    for f in T2s:
        for a in range(n1):
            tfaces.append([fid(f, 1)] + [fid(tuple(sorted(e + (a,))), 2) for e in combinations(f, 2)])
            tets.append(tuple(sorted(f + (a,))))
            kinds.append(2)
    for e1 in E1:
        for e2 in E2:
            tfaces.append([fid(tuple(sorted(e1 + (b,))), 2) for b in e2]
                          + [fid(tuple(sorted((a,) + e2)), 2) for a in e1])
            tets.append(tuple(sorted(e1 + e2)))
            kinds.append(1)
    fverts = [None] * len(face_max)
    for key, i in face_id.items():
        fverts[i] = key
    return dict(tets=tets, tfaces=tfaces, kinds=kinds, face_max=face_max, fverts=fverts,
                nv=n1 + n2, n_lower=n1, apex_tet=apex_tet)


def e4_run_c(libpath, prob, pre, prune, cap):
    lib = ctypes.CDLL(str(libpath))
    nt = len(prob["tets"])
    nf = len(prob["face_max"])
    tf = np.ascontiguousarray(np.array(prob["tfaces"], dtype=np.int32).ravel())
    tv = np.ascontiguousarray(np.array(prob["tets"], dtype=np.int32).ravel())
    kd = np.ascontiguousarray(np.array(prob["kinds"], dtype=np.int32))
    fm = np.ascontiguousarray(np.array(prob["face_max"], dtype=np.int32))
    fv = np.ascontiguousarray(np.array(prob["fverts"], dtype=np.int32).ravel())
    pr = np.ascontiguousarray(np.array(list(pre) + [0], dtype=np.int32))
    hist = np.zeros(nt, dtype=np.int64)
    stats = np.zeros(3, dtype=np.int64)
    ip = ctypes.POINTER(ctypes.c_int)
    lp = ctypes.POINTER(ctypes.c_longlong)
    lib.sandwich_enumerate.restype = ctypes.c_int
    rc = lib.sandwich_enumerate(ctypes.c_int(nt), ctypes.c_int(nf), ctypes.c_int(prob["nv"]),
                                tf.ctypes.data_as(ip), tv.ctypes.data_as(ip), kd.ctypes.data_as(ip),
                                fm.ctypes.data_as(ip), fv.ctypes.data_as(ip), ctypes.c_int(len(pre)),
                                pr.ctypes.data_as(ip), ctypes.c_int(prob["n_lower"]), ctypes.c_int(prune),
                                ctypes.c_int(cap), hist.ctypes.data_as(lp), stats.ctypes.data_as(lp))
    if rc != 0:
        raise RuntimeError("E4: C enumerator rejected its input (code %d)" % rc)
    return {int(i): int(h) for i, h in enumerate(hist) if h}, [int(s) for s in stats]


def lower_triangle_order(T1):
    """Breadth-first order of the lower triangles (consecutive ones share edges with earlier ones)."""
    T1 = [tuple(sorted(t)) for t in T1]
    et = defaultdict(list)
    for i, f in enumerate(T1):
        for c in combinations(f, 2):
            et[c].append(i)
    order = [0]
    seen = {0}
    k = 0
    while k < len(order):
        f = T1[order[k]]
        k += 1
        for c in combinations(f, 2):
            for j in et[c]:
                if j not in seen:
                    seen.add(j)
                    order.append(j)
    return order


def e4_prefix_tasks(T1, n2, aut2, depth):
    """Apex prefixes (alpha(f_0), alpha(f_1), ...) up to the upper automorphism group (stabiliser chain).
    The number of sandwiches with a given apex tuple is constant on Aut(T2)-orbits of tuples."""
    order = lower_triangle_order(T1)[:depth]
    tasks = []

    def rec(level, group, prefix, mult):
        if level == len(order):
            tasks.append((tuple(prefix), mult))
            return
        left = set(range(n2))
        while left:
            b = min(left)
            orb = {g[b] for g in group}
            left -= orb
            stab = [g for g in group if g[b] == b]
            rec(level + 1, stab, prefix + [(order[level], b)], mult * len(orb))

    rec(0, list(aut2), [], 1)
    return tasks


def e4_run_alt(libpath, n1, T1, n2, T2, cap, mode=1, early=1, firstb=-1):
    """Second enumerator (E4_ALT_C_SOURCE).  mode 1: rows are simple paths (arc lemma); mode 0: every row
    subset allowed by face-pairing parity.  early 1: disc test of lower vertex links during the search.
    firstb >= 0: apex of the first lower triangle fixed to that upper vertex."""
    lib = ctypes.CDLL(str(libpath))
    t1 = np.ascontiguousarray(np.array(T1, dtype=np.int32).ravel())
    t2 = np.ascontiguousarray(np.array(T2, dtype=np.int32).ravel())
    nh = 160
    hist = np.zeros(nh, dtype=np.int64)
    stats = np.zeros(3, dtype=np.int64)
    ip = ctypes.POINTER(ctypes.c_int)
    lp = ctypes.POINTER(ctypes.c_longlong)
    lib.alt_enumerate.restype = ctypes.c_int
    rc = lib.alt_enumerate(ctypes.c_int(n1), ctypes.c_int(len(T1)), t1.ctypes.data_as(ip), ctypes.c_int(n2),
                           ctypes.c_int(len(T2)), t2.ctypes.data_as(ip), ctypes.c_int(cap), ctypes.c_int(mode),
                           ctypes.c_int(early), ctypes.c_int(firstb), hist.ctypes.data_as(lp), ctypes.c_int(nh),
                           stats.ctypes.data_as(lp))
    if rc != 0:
        raise RuntimeError("E4: second C enumerator rejected its input or overflowed (code %d)" % rc)
    return {int(i): int(h) for i, h in enumerate(hist) if h}, [int(s) for s in stats]


def e4_first_apex_orbits(n2, aut2):
    """Orbit representatives (with orbit sizes) of the upper automorphism group on the upper vertices."""
    left = set(range(n2))
    reps = []
    while left:
        b = min(left)
        orb = {g[b] for g in aut2}
        left -= orb
        reps.append((b, len(orb)))
    return reps


def _e4_worker(job):
    """Top-level (picklable) worker: one section of the 1+1 part, one C enumeration (either enumerator) or
    one independent Python enumeration."""
    kind = job["kind"]
    t0 = time.process_time()
    if kind == "section":
        sub = Receipt(job["mode"], echo=False)
        fn = {"E1": e1_section, "E2": e2_section, "E3": e3_section}[job["name"]]
        try:
            out = jsonable(fn(sub, job["P"]))
            err = None
        except Exception as exc:                     # reported by the parent as a failed hard check
            out = {}
            err = "%s: %s\n%s" % (type(exc).__name__, exc, traceback.format_exc())
        return dict(kind=kind, key=("section", job["name"]), out=out, receipt=sub.as_dict(), error=err,
                    seconds=time.process_time() - t0)
    if kind == "c":
        prob = e4_build_problem(job["n1"], job["T1"], job["n2"], job["T2"])
        pre = [prob["apex_tet"][(fi, b)] for fi, b in job["prefix"]]
        hist, stats = e4_run_c(job["lib"], prob, pre, job["prune"], job["cap"])
        return dict(kind=kind, key=job["key"], hist=hist, stats=stats, mult=job["mult"],
                    seconds=time.process_time() - t0)
    if kind == "alt":
        hist, stats = e4_run_alt(job["lib"], job["n1"], job["T1"], job["n2"], job["T2"], job["cap"],
                                 job["mode"], job["early"], job["firstb"])
        return dict(kind=kind, key=job["key"], hist=hist, stats=[stats[1], stats[2], stats[0]], mult=job["mult"],
                    seconds=time.process_time() - t0)
    if kind == "py":
        hist, stats = e4_path_method(job["n1"], job["T1"], job["n2"], job["T2"], job["cap"])
        return dict(kind=kind, key=job["key"], hist=hist, stats=stats, mult=1, seconds=time.process_time() - t0)
    raise ValueError(kind)


# --- independent pure-Python enumeration (different decomposition; used only as a cross-check) ---
def py_is_disc(tris):
    if not tris:
        return False
    edge_cnt = defaultdict(int)
    vert_tris = defaultdict(list)
    edge_tris = defaultdict(list)
    for t in tris:
        for c in combinations(t, 2):
            edge_cnt[c] += 1
            edge_tris[c].append(t)
        for v in t:
            vert_tris[v].append(t)
    if any(c > 2 for c in edge_cnt.values()):
        return False
    if len(vert_tris) - len(edge_cnt) + len(tris) != 1:
        return False
    seen = {tris[0]}
    stack = [tris[0]]
    while stack:
        t = stack.pop()
        for c in combinations(t, 2):
            for u in edge_tris[c]:
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
    if len(seen) != len(tris):
        return False
    for v, ts in vert_tris.items():
        adj = defaultdict(list)
        for t in ts:
            a, b = [u for u in t if u != v]
            adj[a].append(b)
            adj[b].append(a)
        start = next(iter(adj))
        seen2 = {start}
        st = [start]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b not in seen2:
                    seen2.add(b)
                    st.append(b)
        if len(seen2) != len(adj):
            return False
    bnd = [c for c, k in edge_cnt.items() if k == 1]
    if len(bnd) < 3:
        return False
    adj = defaultdict(list)
    for a, b in bnd:
        adj[a].append(b)
        adj[b].append(a)
    if any(len(x) != 2 for x in adj.values()):
        return False
    start = bnd[0][0]
    seen2 = {start}
    st = [start]
    while st:
        a = st.pop()
        for b in adj[a]:
            if b not in seen2:
                seen2.add(b)
                st.append(b)
    return len(seen2) == len(adj)


def e4_path_method(n1, T1, n2, T2, cap):
    """All sandwiches with at most `cap` (2,2)-tetrahedra, found WITHOUT the exact-cover search:
    (i) choose the apex of every lower triangle; (ii) for every lower edge whose two triangles have
    different apexes choose a simple path between the apexes in the upper graph (the link of a boundary
    edge of a manifold is an arc); (iii) close with (1,3)-tetrahedra by the face-pairing condition;
    (iv) accept iff every vertex link is a disc."""
    T1 = [tuple(sorted(t)) for t in T1]
    V1 = list(range(n1))
    V2 = list(range(n1, n1 + n2))
    T2s = [tuple(sorted(v + n1 for v in t)) for t in T2]
    E1 = tri_edges(T1)
    E2 = tri_edges(T2s)
    adj2 = defaultdict(set)
    for a, b in E2:
        adj2[a].add(b)
        adj2[b].add(a)
    paths = defaultdict(list)

    def grow(p):
        if len(p) > 1:
            paths[(p[0], p[-1])].append(tuple(p))
        if len(p) - 1 == cap:
            return
        for w in adj2[p[-1]]:
            if w not in p:
                p.append(w)
                grow(p)
                p.pop()

    for b in V2:
        grow([b])
    for k in paths:
        paths[k].sort(key=len)
    dist = {}
    for b in V2:
        seen = {b: 0}
        queue = [b]
        while queue:
            u = queue.pop(0)
            for w in adj2[u]:
                if w not in seen:
                    seen[w] = seen[u] + 1
                    queue.append(w)
        for w, d in seen.items():
            dist[(b, w)] = d
    edge_tris = defaultdict(list)
    for f in T1:
        for e in combinations(f, 2):
            edge_tris[e].append(f)
    order = [T1[i] for i in lower_triangle_order(T1)]
    up_edge_tris = defaultdict(list)
    for f in T2s:
        for e in combinations(f, 2):
            up_edge_tris[e].append(f)
    hist = defaultdict(int)
    stats = dict(apex_maps=0, path_sets=0, closed=0, valid=0, midsection_violations=0)
    alpha = {}

    def finish(B):
        cntB = defaultdict(int)
        for e1, e2 in B:
            for a in e1:
                cntB[(a, e2)] += 1
                if cntB[(a, e2)] > 2:
                    return
        beta = {}

        def rec(idx):
            if idx == len(T2s):
                stats["closed"] += 1
                tets = [tuple(sorted(f + (alpha[f],))) for f in T1]
                tets += [tuple(sorted(e1 + e2)) for e1, e2 in B]
                tets += [tuple(sorted((beta[f],) + f)) for f in T2s]
                for v in range(n1 + n2):
                    if not py_is_disc([tuple(u for u in t if u != v) for t in tets if v in t]):
                        return
                stats["valid"] += 1
                hist[len(B)] += 1
                # mid-section at half-integer time: vertices = time-like edges, edges = time-like triangles,
                # faces = tetrahedra; it must be a sphere, equivalently N_TL = n1 + n2 - 2 + N22
                tl = {(u, w) for t in tets for u in t for w in t if u < n1 <= w}
                ttri = {t[:a] + t[a + 1:] for t in tets for a in range(4)
                        if (t[:a] + t[a + 1:])[0] < n1 <= (t[:a] + t[a + 1:])[2]}
                if len(tl) - len(ttri) + len(tets) != 2 or len(tl) != n1 + n2 - 2 + len(B):
                    stats["midsection_violations"] += 1
                return
            f = T2s[idx]
            for a in V1:
                ok = True
                for e2 in combinations(f, 2):
                    g = [h for h in up_edge_tris[e2] if h != f][0]
                    if cntB.get((a, e2), 0) + 1 > 2:
                        ok = False
                        break
                    if g in beta:
                        for a2 in V1:
                            if cntB.get((a2, e2), 0) + (a2 == a) + (a2 == beta[g]) not in (0, 2):
                                ok = False
                                break
                        if not ok:
                            break
                if ok:
                    beta[f] = a
                    rec(idx + 1)
                    del beta[f]

        rec(0)

    def choose_paths(cut, k, budget, B):
        if k == len(cut):
            stats["path_sets"] += 1
            finish(B)
            return
        e1, b1, b2 = cut[k]
        rest = sum(dist[(c[1], c[2])] for c in cut[k + 1:])
        for p in paths[(b1, b2)]:
            Lp = len(p) - 1
            if Lp + rest > budget:
                break
            for i in range(Lp):
                B.append((e1, tuple(sorted((p[i], p[i + 1])))))
            choose_paths(cut, k + 1, budget - Lp, B)
            del B[len(B) - Lp:]

    def assign(idx, used):
        if idx == len(order):
            stats["apex_maps"] += 1
            cut = []
            for e1 in E1:
                f, g = edge_tris[e1]
                if alpha[f] != alpha[g]:
                    cut.append((e1, alpha[f], alpha[g]))
            choose_paths(cut, 0, cap, [])
            return
        f = order[idx]
        for b in V2:
            extra = 0
            for e in combinations(f, 2):
                for g in edge_tris[e]:
                    if g != f and g in alpha:
                        extra += dist[(b, alpha[g])]
            if used + extra <= cap:
                alpha[f] = b
                assign(idx + 1, used + extra)
                del alpha[f]

    assign(0, 0)
    return {int(k): int(v) for k, v in hist.items()}, stats


# --- exact truncated Laurent series with precision tracking ------------------------------------
class PS:
    """sum_{i<n} c[i] x^(lo+i) + O(x^(lo+n)) with exact rational coefficients."""
    __slots__ = ("lo", "c")

    def __init__(self, lo, c):
        self.lo = lo
        self.c = [Fraction(v) for v in c]

    @property
    def prec(self):
        return self.lo + len(self.c)

    def trimmed(self):
        for i, v in enumerate(self.c):
            if v != 0:
                return self.lo + i, self.c[i:]
        return self.prec, []

    def val(self):
        v, c = self.trimmed()
        return v if c else None

    def lead(self):
        v, c = self.trimmed()
        return c[0] if c else None

    def __add__(self, o):
        lo = min(self.lo, o.lo)
        n = max(min(self.prec, o.prec) - lo, 0)
        c = [Fraction(0)] * n
        for s in (self, o):
            for i, v in enumerate(s.c):
                k = s.lo + i - lo
                if 0 <= k < n:
                    c[k] += v
        return PS(lo, c)

    def __neg__(self):
        return PS(self.lo, [-v for v in self.c])

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        v1, c1 = self.trimmed()
        v2, c2 = o.trimmed()
        if not c1 or not c2:
            return PS(v1 + v2, [])
        n = min(len(c1), len(c2))
        c = [Fraction(0)] * n
        for i, a in enumerate(c1):
            if a == 0:
                continue
            for j, b in enumerate(c2):
                if i + j >= n:
                    break
                c[i + j] += a * b
        return PS(v1 + v2, c)

    def inv(self):
        v, s = self.trimmed()
        if not s:
            raise ArithmeticError("series vanishes to its known precision; cannot invert")
        n = len(s)
        r = [Fraction(0)] * n
        r[0] = 1 / s[0]
        for k in range(1, n):
            r[k] = -sum(s[j] * r[k - j] for j in range(1, k + 1)) / s[0]
        return PS(-v, r)


def series_ldl_pivots(A):
    """Pivots of the symmetric elimination of a matrix of PS in the given order (stops at an
    undetermined pivot)."""
    n = len(A)
    A = [row[:] for row in A]
    piv = []
    for k in range(n):
        d = A[k][k]
        piv.append(d)
        if d.val() is None:
            break
        dinv = d.inv()
        for i in range(k + 1, n):
            for j in range(i, n):
                A[i][j] = A[i][j] - A[i][k] * dinv * A[k][j]
                A[j][i] = A[i][j]
    return piv


def e4_series_analysis(names, X, cap):
    """X[(i,j)] = {N22: count} known exactly for N22 <= cap.  Small-x analysis of the block: leading
    structure, explicit witness vector, and the pivots of the symmetric elimination over exact truncated
    series (precision tracked) in EVERY elimination order (all N! orders for N <= 4)."""
    N = len(names)
    res = {}
    M = [[[X[(i, j)].get(4 + k, 0) for j in range(N)] for i in range(N)] for k in range(cap - 3)]
    m = [math.isqrt(M[0][i][i]) for i in range(N)]
    res["min_N22"] = min(min(X[(i, j)]) for i in range(N) for j in range(N))
    res["m"] = m
    res["rank_one_leading_order"] = all(M[0][i][j] == m[i] * m[j] for i in range(N) for j in range(N))
    nvec = [Fraction(M[1][i][i], 2 * m[i]) for i in range(N)]
    res["n"] = nvec
    res["first_order_form_m_n"] = all(M[1][i][j] == m[i] * nvec[j] + nvec[i] * m[j]
                                      for i in range(N) for j in range(N))
    if cap >= 6 and N >= 2:
        Y = [[M[2][i][j] - nvec[i] * nvec[j] for j in range(N)] for i in range(N)]
        # basis of m-perp: w_i = m_0 e_i - m_i e_0
        Wm = [[m[0] * m[0] * Y[i][j] - m[0] * m[j] * Y[i][0] - m[i] * m[0] * Y[0][j] + m[i] * m[j] * Y[0][0]
               for j in range(1, N)] for i in range(1, N)]
        res["W_second_order_on_m_perp"] = Wm
        res["W_leading_principal_minors"] = [sp.Matrix(Wm)[:k, :k].det() for k in range(1, N)]
        null = sp.Matrix(Wm).nullspace()
        if len(null) == 1 and cap >= 7:
            # explicit witness: v(x) = |m|^2 v0 - (n.v0) x m, with v0 the null direction of W (v0 . m = 0);
            # the admixture of m removes the positive x^6 term (n.v0)^2, leaving the x^7 term
            u = null[0] * sp.ilcm(*[sp.fraction(c)[1] for c in null[0]])
            v0 = [-sum(u[i - 1] * m[i] for i in range(1, N))] + [m[0] * u[i - 1] for i in range(1, N)]
            gcd = sp.igcd(*v0)
            v0 = [Fraction(int(c), int(gcd)) for c in v0]
            s_ = sum(nvec[i] * v0[i] for i in range(N))
            m2 = sum(c * c for c in m)
            scale = sp.ilcm(*[(m2 * v0[i]).denominator for i in range(N)] + [(s_ * m[i]).denominator for i in range(N)])
            a0 = [m2 * v0[i] * scale for i in range(N)]          # constant part of v(x)
            a1 = [-s_ * m[i] * scale for i in range(N)]          # coefficient of x in v(x)
            form = defaultdict(Fraction)
            for i in range(N):
                for j in range(N):
                    for k, c in X[(i, j)].items():
                        form[k] += c * a0[i] * a0[j]
                        form[k + 1] += c * (a0[i] * a1[j] + a1[i] * a0[j])
                        form[k + 2] += c * a1[i] * a1[j]
            res["explicit_vector"] = dict(
                v0=v0, constant_part=a0, linear_part=a1,
                quadratic_form_coefficients={k: form[k] for k in range(4, cap + 1)},
                exact_through_power=cap)
    orders = [list(o) for o in permutations(range(N))] if N <= 4 else [list(range(N))]
    piv_rows = []
    for order in orders:
        A = [[PS(4, [X[(i, j)].get(k, 0) for k in range(4, cap + 1)]) for j in order] for i in order]
        piv = series_ldl_pivots(A)
        piv_rows.append(dict(order=[names[i] for i in order],
                             pivots=[dict(valuation=p.val(), leading_coefficient=p.lead(),
                                          next_coefficients=p.trimmed()[1][1:3],
                                          known_through_x_power=p.prec - 1) for p in piv]))
    res["series_pivots"] = piv_rows
    first = piv_rows[0]["pivots"]
    if len(first) == N and all(p["valuation"] is not None for p in first):
        res["det_valuation"] = sum(p["valuation"] for p in first)
        lead = Fraction(1)
        for p in first:
            lead *= p["leading_coefficient"]
        res["det_leading_coefficient"] = lead
        A0 = [[PS(4, [X[(i, j)].get(k, 0) for k in range(4, cap + 1)]) for j in range(N)] for i in range(N)]
        piv0 = series_ldl_pivots(A0)
        dser = piv0[0]
        for p in piv0[1:]:
            dser = dser * p
        res["det_series_known_coefficients"] = dser.trimmed()[1]
        res["last_pivot_series_known_coefficients"] = piv0[-1].trimmed()[1]
        # every elimination order must give the same determinant and the same number of negative pivots
        complete = [r for r in piv_rows
                    if len(r["pivots"]) == N and all(p["valuation"] is not None for p in r["pivots"])]
        res["orders_tried"] = len(piv_rows)
        res["orders_fully_determined"] = len(complete)
        res["det_consistent_across_orders"] = (len(complete) == len(piv_rows)) and all(
            sum(p["valuation"] for p in r["pivots"]) == res["det_valuation"]
            and math.prod([p["leading_coefficient"] for p in r["pivots"]]) == lead for r in complete)
        res["pivot_sign_patterns"] = sorted({"".join("+" if p["leading_coefficient"] > 0 else "-"
                                                     for p in r["pivots"]) for r in complete})
    else:
        res["det_valuation"] = None
        res["det_leading_coefficient"] = None
    return res


# --- determinants with the unknown higher-order coefficients kept as symbols ------------------------
def _spoly_mul(a, b):
    """Product of sparse integer polynomials {sorted tuple of unknown ids: coefficient}."""
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            mon = tuple(sorted(ma + mb))
            v = out.get(mon, 0) + ca * cb
            if v:
                out[mon] = v
            else:
                out.pop(mon, None)
    return out


def _perm_sign(p):
    p = list(p)
    s = 1
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            s = -s
    return s


def symbolic_minor_series(idx, X, known_to, order):
    """Truncated Leibniz determinant of the principal block of X on the states idx, with the unknown
    higher-order coefficients kept SYMBOLIC.  Entry (i,j) is x^4 * sum_{e>=0} a_ij^(4+e) x^e with
    a_ij^(k) = X[(i,j)].get(k, 0) (exact count) for k <= known_to and an independent unknown u(i,j,k) = u(j,i,k)
    for every k > known_to.  Returns the coefficients of x^(4 s + e), e = 0..order (s = len(idx)), each a
    sparse polynomial {monomial: integer} in the unknowns ({} is zero, the key () is the constant term).  A
    coefficient of total order e only involves a^(k) with k <= 4 + e, so nothing is truncated away."""
    s = len(idx)

    def entry(i, j):
        lst = []
        for e in range(order + 1):
            k = 4 + e
            if k <= known_to:
                c = X[(i, j)].get(k, 0)
                lst.append({(): c} if c else {})
            else:
                lst.append({((min(i, j), max(i, j), k),): 1})
        return lst

    ent = {(i, j): entry(i, j) for i in idx for j in idx}
    tot = [dict() for _ in range(order + 1)]
    for perm in permutations(range(s)):
        sign = _perm_sign(perm)
        term = [{(): 1}] + [dict() for _ in range(order)]
        for r in range(s):
            fac = ent[(idx[r], idx[perm[r]])]
            new = [dict() for _ in range(order + 1)]
            for e1, p1 in enumerate(term):
                if not p1:
                    continue
                for e2 in range(order + 1 - e1):
                    p2 = fac[e2]
                    if not p2:
                        continue
                    prod_ = _spoly_mul(p1, p2)
                    tgt = new[e1 + e2]
                    for mon, c in prod_.items():
                        v = tgt.get(mon, 0) + c
                        if v:
                            tgt[mon] = v
                        else:
                            tgt.pop(mon, None)
            term = new
        for e in range(order + 1):
            tgt = tot[e]
            for mon, c in term[e].items():
                v = tgt.get(mon, 0) + sign * c
                if v:
                    tgt[mon] = v
                else:
                    tgt.pop(mon, None)
    return tot


def symbolic_minor_lowest(idx, X, known_to, order):
    """(power of x, coefficient, free_of_unknowns, number of unknowns in the NEXT coefficient) of the lowest
    non-vanishing coefficient of the principal minor on idx; coefficient is None if it involves unknowns or
    if nothing below x^(4 s + order + 1) is non-zero."""
    ser = symbolic_minor_series(idx, X, known_to, order)
    for e, pol in enumerate(ser):
        if pol:
            free = (set(pol) == {()})
            nxt = None
            if e + 1 <= order:
                nxt = dict(free_of_unknowns=(set(ser[e + 1]) <= {()}), value=ser[e + 1].get((), 0)
                           if set(ser[e + 1]) <= {()} else None)
            return dict(power=4 * len(idx) + e, coefficient=(pol[()] if free else None), free_of_unknowns=free,
                        next_coefficient=nxt)
    return dict(power=None, coefficient=None, free_of_unknowns=False, next_coefficient=None)


# --- a-priori bound on the unknown coefficients, certified threshold, explicit x ---------------------
def e4_count_bound(n1, n2, k):
    """Upper bound on the number of labelled sandwiches with exactly k (2,2)-tetrahedra between labelled
    spheres with n1 and n2 vertices: a sandwich is determined by the apex map of the 2 n1 - 4 lower triangles
    (n2 choices each), the apex map of the 2 n2 - 4 upper triangles (n1 choices each) and a k-subset of the
    (3 n1 - 6)(3 n2 - 6) pairs (lower edge, upper edge).  Zero for k > (3 n1 - 6)(3 n2 - 6)."""
    pairs = (3 * n1 - 6) * (3 * n2 - 6)
    if k > pairs:
        return 0
    return n2 ** (2 * n1 - 4) * n1 ** (2 * n2 - 4) * comb(pairs, k)


def e4_tail_bound(n1, n2, cap, x, shift=0):
    """sum_{k > cap} bound(n1, n2, k) x^(k - shift), exact for rational x."""
    pairs = (3 * n1 - 6) * (3 * n2 - 6)
    base = n2 ** (2 * n1 - 4) * n1 ** (2 * n2 - 4)
    tot = Fraction(0)
    xp = x ** (cap + 1 - shift)
    for k in range(cap + 1, pairs + 1):
        tot += comb(pairs, k) * xp
        xp *= x
    return base * tot


def e4_certified_threshold(sizes, X, cap, a0, a1, exponents=range(1, 61)):
    """Explicit threshold from the witness v(x) = a0 + x a1 and the a-priori bound (see [P7](d)).
    Returns the exact known part q_k of v^T X^(<=cap) v and, for every x0 = 10^-j scanned, the exact value of
    c(x0) = q_7 + sum_{k>=8} max(q_k,0) x0^(k-7) + U(x0)/x0^7  >=  sup_{0<x<=x0} v(x)^T X(x) v(x) / x^7."""
    N = len(sizes)
    q = defaultdict(Fraction)
    for i in range(N):
        for j in range(N):
            for k, c in X[(i, j)].items():
                if k <= cap:
                    q[k] += c * a0[i] * a0[j]
                    q[k + 1] += c * (a0[i] * a1[j] + a1[i] * a0[j])
                    q[k + 2] += c * a1[i] * a1[j]
    known = {k: q[k] for k in range(4, cap + 3)}
    rows = []
    best = None
    if all(known[k] == 0 for k in (4, 5, 6)) and known[7] < 0 and cap >= 7:
        for j in exponents:
            x0 = Fraction(1, 10 ** j)
            pos = sum(max(known[k], 0) * x0 ** (k - 7) for k in range(8, cap + 3))
            U = Fraction(0)
            for i in range(N):
                for l in range(N):
                    U += ((abs(a0[i]) + x0 * abs(a1[i])) * (abs(a0[l]) + x0 * abs(a1[l]))
                          * e4_tail_bound(sizes[i], sizes[l], cap, x0, shift=7))
            c_ = known[7] + pos + U
            rows.append(dict(x0_exponent=-j, bound_sign=(1 if c_ > 0 else (-1 if c_ < 0 else 0)),
                             bound_over_abs_q7=float(c_ / abs(known[7]))))
            if c_ < 0:
                best = j
                break
    return dict(known_quadratic_form_coefficients=known, scan=rows, certified_exponent=best)


def e4_explicit_x_table(names, sizes, X, cap, cap_cert, xlist, witness=None):
    """Truncated block at explicit rational x: exact inertia, multiprecision eigenvalues, and whether a
    negative direction of the TRUE block is certified by the a-priori bound on everything above cap_cert:
    certified iff an exact rational vector v (the rationalised eigenvector of the most negative eigenvalue of
    the cap_cert truncation, or the witness a0 + x a1) has v^T X_known v + sum_ij |v_i||v_j| B_ij(x) < 0, where
    B_ij(x) bounds the sum of all terms above x^cap_cert."""
    N = len(names)
    rows = []
    for xs_ in xlist:
        x = Fraction(xs_)

        def mat(c):
            return [[sum(Fraction(v) * x ** k for k, v in X[(i, j)].items() if k <= c) for j in range(N)]
                    for i in range(N)]
        A = mat(cap)
        try:
            D, _ = ldl_exact(A)
            nneg = sum(1 for d in D if d < 0)
            det_sign = (-1) ** nneg
            method = "exact rational LDL^T"
        except ZeroDivisionError:
            lam = sp.symbols("lam")
            Ms = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in A])
            nneg = negative_root_count_real_rooted(sp.Poly(Ms.charpoly(lam).as_expr(), lam).all_coeffs())
            det_sign = int(sp.sign(Ms.det()))
            method = "exact characteristic polynomial (Descartes count)"
        digits = 40 + 8 * int(math.ceil(-math.log10(float(x)))) if x < 1 else 40
        old = mp.mp.dps
        mp.mp.dps = digits
        try:
            def eig(Aq):
                Mm = mp.matrix(N, N)
                for i in range(N):
                    for j in range(N):
                        Mm[i, j] = mp.mpf(Aq[i][j].numerator) / Aq[i][j].denominator
                ev, vec = mp.eigsy(Mm)
                return [ev[i] for i in range(N)], [[vec[r, i] for r in range(N)] for i in range(N)]
            ev, vecs = eig(A)
            ev_prev = eig(mat(cap - 1))[0] if cap - 1 >= 7 else None
            nneg_mp = sum(1 for v in ev if v < 0)
            # rationalised eigenvector of the most negative eigenvalue of the cap_cert truncation
            evc, vecc = eig(mat(cap_cert))
            vmin = vecc[0]
            big = max(abs(c) for c in vmin)
            scale = 10 ** (digits - 10)
            cands = [[Fraction(int(mp.nint(c / big * scale)), scale) for c in vmin]]
            if witness is not None:
                cands.append([Fraction(a_) + x * Fraction(b_) for a_, b_ in zip(witness[0], witness[1])])
            Ac = mat(cap_cert)
            tails = [[e4_tail_bound(sizes[i], sizes[j], cap_cert, x) for j in range(N)] for i in range(N)]
            certified = False
            for vq in cands:
                known_val = sum(vq[i] * Ac[i][j] * vq[j] for i in range(N) for j in range(N))
                tail_val = sum(abs(vq[i]) * abs(vq[j]) * tails[i][j] for i in range(N) for j in range(N))
                certified = certified or (known_val + tail_val < 0)
            tail_max = max(max(row) for row in tails)
            rows.append(dict(
                x=str(x), truncation=cap, negative_eigenvalues_exact=nneg, det_sign=det_sign, inertia_method=method,
                negative_eigenvalues_multiprecision=nneg_mp,
                eigenvalues=[mp.nstr(v, 8) for v in ev],
                smallest_over_largest=mp.nstr(ev[0] / ev[-1], 6),
                smallest_over_largest_over_x3=mp.nstr(ev[0] / ev[-1] / (mp.mpf(x.numerator) / x.denominator) ** 3, 6),
                smallest_eigenvalue_one_order_lower=(mp.nstr(ev_prev[0], 8) if ev_prev is not None else None),
                relative_change_of_smallest_between_truncations=(
                    mp.nstr(abs(ev[0] - ev_prev[0]) / abs(ev[0]), 3) if ev_prev is not None else None),
                apriori_tail_bound_max_entry=mp.nstr(mp.mpf(tail_max.numerator) / tail_max.denominator, 4),
                largest_known_entry=mp.nstr(max(mp.mpf(A[i][j].numerator) / A[i][j].denominator
                                                for i in range(N) for j in range(N)), 4),
                certified_negative_direction_of_true_block=bool(certified)))
        finally:
            mp.mp.dps = old
    return rows


def sphere_flip_closure(start):
    """All labelled triangulations reachable from `start` by edge flips that keep the complex simplicial.
    By Wagner's theorem this is the set of ALL simplicial triangulations of S^2 on the same labelled
    vertex set (literature; reproduced here against brute force for n <= 6)."""
    first = frozenset(tuple(sorted(t)) for t in start)
    seen = {first}
    stack = [first]
    while stack:
        cur = stack.pop()
        edges = defaultdict(list)
        for t in cur:
            for c in combinations(t, 2):
                edges[c].append(t)
        for (a, b), ts in edges.items():
            c = [v for v in ts[0] if v not in (a, b)][0]
            d = [v for v in ts[1] if v not in (a, b)][0]
            if tuple(sorted((c, d))) in edges:
                continue
            new = frozenset((cur - set(ts)) | {tuple(sorted((a, c, d))), tuple(sorted((b, c, d)))})
            if new not in seen:
                seen.add(new)
                stack.append(new)
    return seen


def sphere_classes_by_flips(n, with_set=False):
    """One representative per isomorphism class of n-vertex sphere triangulations (n >= 5), obtained by
    stacking a vertex on the (n-1)-vertex representative and closing under flips.  Returns (representatives
    by degree sequence, number of labelled triangulations, whether every degree sequence is a single S_n
    orbit) and, with with_set, also the set of labelled triangulations."""
    cur = [tuple(sorted(t)) for t in NAMED_SPHERES["tet4"][1]]
    for k in range(4, n):
        f = sorted(cur)[0]
        cur = [t for t in cur if t != f] + [tuple(sorted((f[0], f[1], k))), tuple(sorted((f[0], f[2], k))),
                                            tuple(sorted((f[1], f[2], k)))]
        labelled = sphere_flip_closure(cur)
        cur = sorted(min(labelled, key=lambda t: sorted(t)))
    by_deg = defaultdict(list)
    for t in labelled:
        by_deg[tuple(sorted(sum(1 for f in t if v in f) for v in range(n)))].append(sorted(t))
    reps = {}
    single = True
    for deg, lst in sorted(by_deg.items()):
        rep_ = min(lst)
        aut = automorphisms(rep_, n)
        single &= (len(lst) * len(aut) == math.factorial(n))      # one orbit of S_n per degree sequence
        reps["n%d_%s" % (n, "".join(map(str, deg)))] = rep_
    if with_set:
        return reps, len(labelled), single, labelled
    return reps, len(labelled), single


def adaptive_series_pivots(names, X, cap, tie="first"):
    """Symmetric elimination over truncated series with diagonal pivoting by lowest valuation (ties broken
    by the first or the last state in the list).  Returns the determined pivots (state, valuation, leading
    coefficient), the states left undetermined, and whether the remaining block vanishes to the known order.
    Any order of non-vanishing diagonal pivots is a valid LDL^T over the field of Laurent series, so the
    number of negative leading coefficients is the number of negative eigenvalues, for all sufficiently small
    x > 0, of the principal block on the eliminated states."""
    N = len(names)
    A = [[PS(4, [X[(i, j)].get(k, 0) for k in range(4, cap + 1)]) for j in range(N)] for i in range(N)]
    left = list(range(N))
    piv = []
    while left:
        cand = [(A[i][i].val(), i) for i in left if A[i][i].val() is not None]
        if not cand:
            break
        vmin = min(c[0] for c in cand)
        ties = [c[1] for c in cand if c[0] == vmin]
        k = ties[0] if tie == "first" else ties[-1]
        v = vmin
        d = A[k][k]
        piv.append(dict(state=names[k], valuation=v, leading_coefficient=d.lead()))
        dinv = d.inv()
        left.remove(k)
        for i in left:
            for j in left:
                if j >= i:
                    A[i][j] = A[i][j] - A[i][k] * dinv * A[k][j]
                    A[j][i] = A[i][j]
    remaining_vanishes = all(A[i][j].val() is None for i in left for j in left)
    return piv, [names[i] for i in left], remaining_vanishes


def seven_vertex_spheres_by_insertion(labelled6):
    """All labelled simplicial 2-spheres on {0..6} in which vertex 6 has degree 3, 4 or 5, generated from the
    labelled 6-vertex spheres by inserting vertex 6 into a face, into the quadrilateral around an edge, or
    into the pentagon formed by three consecutive triangles at a vertex.  (Independent of the flip closure.)"""
    v = 6
    res = set()
    for T in labelled6:
        T = [tuple(sorted(t)) for t in T]
        Ts = set(T)
        edge_tris = defaultdict(list)
        for t in T:
            for c in combinations(t, 2):
                edge_tris[c].append(t)
        for f in T:                                               # degree 3
            new = (Ts - {f}) | {tuple(sorted((f[0], f[1], v))), tuple(sorted((f[0], f[2], v))),
                                tuple(sorted((f[1], f[2], v)))}
            res.add(frozenset(new))
        for (a, b), ts in edge_tris.items():                      # degree 4
            c = [u for u in ts[0] if u not in (a, b)][0]
            d = [u for u in ts[1] if u not in (a, b)][0]
            new = (Ts - set(ts)) | {tuple(sorted((v, a, c))), tuple(sorted((v, c, b))), tuple(sorted((v, b, d))),
                                    tuple(sorted((v, d, a)))}
            res.add(frozenset(new))
        for u in range(6):                                        # degree 5
            adj = defaultdict(list)
            for t in T:
                if u in t:
                    p, q = [w for w in t if w != u]
                    adj[p].append(q)
                    adj[q].append(p)
            start = min(adj)
            cyc = [start, adj[start][0]]
            while True:
                nxt = [w for w in adj[cyc[-1]] if w != cyc[-2]][0]
                if nxt == start:
                    break
                cyc.append(nxt)
            dg = len(cyc)
            if dg < 4:
                continue
            for s0 in range(dg):
                w = [cyc[(s0 + i) % dg] for i in range(4)]
                old = {tuple(sorted((u, w[i], w[i + 1]))) for i in range(3)}
                ring = [u] + w
                new = (Ts - old) | {tuple(sorted((v, ring[i], ring[(i + 1) % 5]))) for i in range(5)}
                res.add(frozenset(new))
    return res


def e4_plan(P):
    """State space and job list of section E4 (no enumeration is run here)."""
    libs = P["libs"]
    nmax = P["e4_nmax"]
    rng = np.random.default_rng(SEED + 4)
    census = e4_sphere_census(nmax)
    names = [nm for nm in ("tet4", "bip5", "oct6", "sub6") if NAMED_SPHERES[nm][0] <= nmax]
    states = {}
    census_ok = True
    for nm in names:
        n, tris = NAMED_SPHERES[nm]
        tris = [tuple(sorted(t)) for t in tris]
        census_ok &= is_sphere_triangulation(tris, n)
        auts = automorphisms(tris, n)
        states[nm] = dict(n=n, tris=tris, aut=auts, C=len(auts),
                          achiral=has_orientation_reversing_automorphism(tris, n, auts),
                          degrees=tuple(sorted(sum(1 for t in tris if v in t) for v in range(n))))
    for n in range(4, nmax + 1):
        mine = [nm for nm in names if states[nm]["n"] == n]
        tot = sum(math.factorial(n) // states[nm]["C"] for nm in mine)
        census_ok &= (tot == census[n]["labelled"])
        census_ok &= (len({states[nm]["degrees"] for nm in mine}) == len(mine) == len(census[n]["by_degree_sequence"]))
    census_ok &= all(states[nm]["achiral"] for nm in names)

    BIG = 10**6
    cap = P["e4_cap"]
    val_cap = P["e4_val_cap"]
    hi_cap = min(P["e4_hi_cap"], cap)
    alt_cap = min(P["e4_alt_cap"], cap)
    jobs = []

    def cjob(key, lo, up, cap_, prune, prefix=(), mult=1, st=None, w=1.0):
        st = st or states
        return dict(kind="c", key=key, lib=libs["primary"], n1=st[lo]["n"], T1=st[lo]["tris"],
                    n2=st[up]["n"], T2=st[up]["tris"], cap=cap_, prune=prune, prefix=list(prefix), mult=mult,
                    weight=w)

    def est(n1, n2, cap_):
        return 3.2 ** (n1 + n2) * 3.5 ** min(cap_, 11)

    def reduced_jobs(key, a, b, cap_, depth, st=None):
        # time-reversal symmetry (checked by a gate) lets the more symmetric sphere sit on top, where
        # its automorphism group reduces the number of apex prefixes
        st = st or states
        lo, up = (a, b) if st[b]["C"] >= st[a]["C"] else (b, a)
        tasks = e4_prefix_tasks(st[lo]["tris"], st[up]["n"], st[up]["aut"], depth)
        w = est(st[lo]["n"], st[up]["n"], cap_) / max(1, sum(m for _, m in tasks))
        return [cjob(key, lo, up, cap_, 2, prefix, mult, st=st, w=w * mult) for prefix, mult in tasks]

    def alt_jobs(key, a, b, cap_, st=None, mode=1, early=1, reduce=True):
        st = st or states
        lo, up = (a, b) if st[b]["C"] >= st[a]["C"] else (b, a)
        reps = e4_first_apex_orbits(st[up]["n"], st[up]["aut"]) if reduce else [(-1, 1)]
        w = 6.0 * est(st[lo]["n"], st[up]["n"], cap_) * (30.0 if mode == 0 else 1.0)
        tot = sum(m for _, m in reps)
        return [dict(kind="alt", key=key, lib=libs["alt"], n1=st[lo]["n"], T1=st[lo]["tris"], n2=st[up]["n"],
                     T2=st[up]["tris"], cap=cap_, mode=mode, early=early, firstb=b0, mult=mult,
                     weight=w * mult / tot) for b0, mult in reps]

    pair_keys = [(a, b) for i, a in enumerate(names) for b in names[i:]]
    # main data: capped enumeration of every pair, symmetry-reduced
    for a, b in pair_keys:
        jobs += reduced_jobs(("cap", a, b), a, b, cap, P["e4_depth"])
    # complete polynomials where feasible
    full_pairs = [tuple(s.split("-")) for s in P["e4_pairs"] if all(x in names for x in s.split("-"))]
    for a, b in full_pairs:
        jobs += reduced_jobs(("full", a, b), a, b, BIG, P["e4_depth"])
    # validation jobs of the first enumerator
    jobs.append(cjob(("lvl0", "tet4", "tet4", BIG), "tet4", "tet4", BIG, 0, w=1e9))
    jobs.append(cjob(("lvl1", "tet4", "tet4", BIG), "tet4", "tet4", BIG, 1, w=1e8))
    jobs.append(cjob(("lvl2", "tet4", "tet4", BIG), "tet4", "tet4", BIG, 2, w=1e8))
    if "bip5" in names:
        jobs.append(cjob(("lvl0", "tet4", "bip5", val_cap), "tet4", "bip5", val_cap, 0, w=30 * est(4, 5, val_cap)))
        jobs.append(cjob(("lvl2", "bip5", "tet4", BIG), "bip5", "tet4", BIG, 2, w=est(5, 4, 11)))
    for a in names:
        for b in names:                                                   # unreduced, both time orders
            jobs.append(cjob(("lvl1", a, b, val_cap), a, b, val_cap, 1,
                             w=3 * est(states[a]["n"], states[b]["n"], val_cap)))
    if hi_cap:
        for a, b in pair_keys:                                            # unreduced, at the decisive order
            jobs.append(cjob(("lvl1hi", a, b, hi_cap), a, b, hi_cap, 1,
                             w=3 * est(states[a]["n"], states[b]["n"], hi_cap)))
    py_keys = []
    for a, b in P["e4_py_pairs"]:
        if a in names and b in names:
            c_ = BIG if (a, b) == ("tet4", "tet4") and P["e4_py_full_tet"] else \
                P["e4_py_cap"].get(states[a]["n"] + states[b]["n"], 0)
            if c_:
                py_keys.append(("py", a, b, c_))
                jobs.append(dict(kind="py", key=("py", a, b, c_), n1=states[a]["n"], T1=states[a]["tris"],
                                 n2=states[b]["n"], T2=states[b]["tris"], cap=c_,
                                 weight=400 * est(states[a]["n"], states[b]["n"], min(c_, 8))))
    # relabelled copies (seeded random vertex permutations): the search order changes, the counts must not
    relab = []
    for a, b in P["e4_relabel_pairs"]:
        if a in names and b in names:
            pa = [int(v) for v in rng.permutation(states[a]["n"])]
            pb = [int(v) for v in rng.permutation(states[b]["n"])]
            Ta = [tuple(sorted(pa[v] for v in t)) for t in states[a]["tris"]]
            Tb = [tuple(sorted(pb[v] for v in t)) for t in states[b]["tris"]]
            relab.append((a, b))
            jobs.append(dict(kind="c", key=("relabel", a, b, val_cap), lib=libs["primary"], n1=states[a]["n"], T1=Ta,
                             n2=states[b]["n"], T2=Tb, cap=val_cap, prune=2, prefix=[], mult=1,
                             weight=est(states[a]["n"], states[b]["n"], val_cap)))
    # second, independent enumerator on every pair (orbit-reduced over the first apex), and in its plain mode
    for a, b in pair_keys:
        jobs += alt_jobs(("alt", a, b), a, b, alt_cap)
    alt_full = [tuple(s_.split("-")) for s_ in P["e4_alt_full_pairs"]
                if tuple(s_.split("-")) in full_pairs]
    for a, b in alt_full:
        jobs += alt_jobs(("altfull", a, b), a, b, BIG)
    alt_plain = [(a, b, min(P["e4_alt_plain_cap"], cap)) for a, b in pair_keys]
    for a, b, c in alt_plain:
        jobs += alt_jobs(("altplain", a, b, c), a, b, c, mode=0, early=0, reduce=False)

    ctx = dict(names=names, states=states, census=census, census_ok=census_ok, pair_keys=pair_keys,
               full_pairs=full_pairs, relab=relab, py_keys=py_keys, alt_plain=alt_plain, alt_full=alt_full,
               BIG=BIG, cap=cap,
               val_cap=val_cap, hi_cap=hi_cap, alt_cap=alt_cap, extended=None)

    # --- extended block: all triangulations with <= 7 vertices ---------------------------------------
    if P["e4x_nmax"] >= 7 and len(names) == 4:
        xcap = P["e4x_cap"]
        xval = P["e4x_val_cap"]
        reps6, nlab6, single6 = sphere_classes_by_flips(6)
        reps7, nlab7, single7, labelled7 = sphere_classes_by_flips(7, with_set=True)
        ins7 = seven_vertex_spheres_by_insertion(census[6]["labelled_list"])
        low7 = {T for T in labelled7 if sum(1 for t in T if 6 in t) <= 5}
        xstates = dict(states)
        for nm, tris in reps7.items():
            auts = automorphisms(tris, 7)
            xstates[nm] = dict(n=7, tris=tris, aut=auts, C=len(auts))
        flip_ok = (nlab6 == census[6]["labelled"] and single6 and single7 and len(reps6) == 2 and len(reps7) == 5
                   and nlab7 == len(labelled7) == sum(math.factorial(7) // xstates[nm]["C"] for nm in reps7)
                   and all(is_sphere_triangulation(sorted(T), 7) for T in ins7) and ins7 == low7
                   and all(any(tuple(sorted(sum(1 for f in T if v in f) for v in range(7)))
                               == tuple(int(ch) for ch in nm.split("_")[1]) for T in ins7) for nm in reps7))
        xnames = names + sorted(reps7)
        xpairs = [(a, b) for i, a in enumerate(xnames) for b in xnames[i:] if xstates[b]["n"] == 7]
        decisive = [nm for nm in P["e4x_decisive"] if nm in xstates]
        five = names + decisive
        hi_pairs = [(a, b) for (a, b) in xpairs if a in five and b in five]
        for a, b in xpairs:
            jobs += reduced_jobs(("xcap", a, b), a, b, xcap, P["e4x_depth"], st=xstates)
            c_ = min(P["e4x_alt_hi_cap"], xcap) if (a, b) in hi_pairs else min(P["e4x_alt_cap"], xcap)
            jobs += alt_jobs(("xalt", a, b), a, b, c_, st=xstates)
        vpairs = [(xnames[0], xnames[4]), (xnames[4], xnames[0]), (xnames[5], xnames[-1]), (xnames[-1], xnames[5])]
        for a, b in vpairs:                       # unreduced, edge-link pruning only, both time orders
            jobs.append(cjob(("xlvl1", a, b), a, b, xval, 1, st=xstates, w=3 * est(7, xstates[a]["n"], xval)))
        ctx["extended"] = dict(xnames=xnames, xstates=xstates, xpairs=xpairs, vpairs=vpairs, hi_pairs=hi_pairs,
                               decisive=decisive, five=five, flip_ok=flip_ok, nlab7=nlab7,
                               n_insertion=len(ins7), xcap=xcap, xval=xval,
                               alt_cap=min(P["e4x_alt_cap"], xcap), alt_hi_cap=min(P["e4x_alt_hi_cap"], xcap))
    jobs.sort(key=lambda j: -j["weight"])
    return ctx, jobs


def e4_new_results():
    return defaultdict(lambda: dict(hist=defaultdict(int), nodes=0, seconds=0.0, tasks=0, stats=None))


def e4_collect(results, r):
    agg = results[r["key"]]
    for k, v in r["hist"].items():
        agg["hist"][k] += v * r["mult"]
    agg["seconds"] += r["seconds"]
    agg["tasks"] += 1
    if isinstance(r["stats"], list):
        agg["nodes"] += r["stats"][2]
    else:
        agg["stats"] = r["stats"]


def e4_analyse(R, P, ctx, results):
    R._say("E4: 2+1 one-step sandwiches between the smallest S^2 triangulations (exact enumeration)")
    out = {}
    t0 = time.time()
    names, states, census = ctx["names"], ctx["states"], ctx["census"]
    pair_keys, full_pairs, BIG = ctx["pair_keys"], ctx["full_pairs"], ctx["BIG"]
    cap, val_cap, hi_cap, alt_cap = ctx["cap"], ctx["val_cap"], ctx["hi_cap"], ctx["alt_cap"]
    nmax = P["e4_nmax"]
    R.lit("E4.literature.AJL_transfer_matrix",
          {"arXiv": "hep-th/0105267",
           "verified": "PDF pages 14-20, 26-27 and 36-37 re-read in the repair session (also read by the builder, "
                       "pages 14-20 and 34-37, and by the verifier, pages 8-20, 23-27, 34-37)",
           "content": "eq. (43)-(45): measure 1/C(T), <g1|g2> = delta/C(g1), H^(N) spanned by the states with at "
                      "most N spatial triangles; T symmetric and bounded; SITE reflection positivity proven in "
                      "d = 3, 4 (eq. (50)), hence T^2 >= 0 and h = -(1/2a) log T^2 (eq. (55)); LINK reflection "
                      "positivity proven only in d = 2 (App. 2, eq. (90)-(92)); p. 19: 'It is perfectly possible "
                      "that T_N itself is not positive for d = 3, 4'; footnote 7 retracts an earlier claim of "
                      "positivity of the one-step T ('This corrects a claim in [15] where we stated that (b) holds "
                      "for the one-step transfer matrix'); p. 16: a sandwich has no non-trivial automorphism fixing "
                      "its boundary, so C(T) divides C(g1) and C(g2); eq. (63)-(64): S = k3 N3 - k1 N1 with "
                      "k1 = 2 pi k, k3 = 6 k arccos(1/3) + lambda/(6 sqrt 2)",
           "search_note": "builder and verifier each found no later proof or disproof of one-step positivity in "
                          "2+1 in a brief web search; absence of a hit is not evidence of absence or of novelty"},
          "what is proven about the CDT transfer matrix in d = 3, 4")
    R.lit("E4.literature.AJL_2plus1_phase_structure",
          {"arXiv": "hep-th/0011276",
           "verified": "PDF pages 5-10 and 13-16 read in the repair session (also read by the verifier, pages 5-9, "
                       "13-16)",
           "content": "eq. (4): S_E = -k0 N0 + k3 N3; eq. (5): k0 = a/(4G), k3 = a^3 Lambda/(48 sqrt(2) pi G) + "
                      "(a/4G)(3 kappa - 1), kappa pi = arccos(1/3); eq. (11): S_E = (k0/4) N22 + (k3 - k0/4) N3 - 2 k0 T, "
                      "so in this convention every (2,2)-tetrahedron carries x = exp(-k3) and every (3,1)- or "
                      "(1,3)-tetrahedron exp(-(k3 - k0/4)); order parameter tau = N22/N3 (eq. (10)); p. 14: rapid "
                      "drop of tau to zero around k0 = 6.64, a jump for larger volume with weak hysteresis, "
                      "'characteristic for a first-order phase transition' (6.42 for T = 1 with free boundaries); "
                      "p. 15: for k0 > k0c only a minimal number of (2,2)-tetrahedra is present and the model 'can "
                      "be viewed as a product of uncoupled 2d gravity models'; p. 16: a minimal set of "
                      "(2,2)-tetrahedra can basically interpolate between any pair of incoming and outgoing "
                      "configurations; Fig. 7: tau between about 0.1 and 0.3 in the extended phase",
           "consistency": "k3 of this paper = (k3 - k1) of hep-th/0105267 eq. (63)-(64) and k0 = k1 (N1 = N0 + N3 "
                          "for a closed 3-manifold), consistent with x = exp(k1 - k3) there",
           "not_verified": "the value of the critical k3 as a function of k0; the verifier's rough estimates x_c of "
                           "order 0.05-0.2 in the extended phase and k3c about k0/4 + 0.56 in the decoupled phase"},
          "where small (2,2)-fugacity sits in the phase diagram of 2+1 CDT")

    out["states"] = {nm: dict(vertices=s["n"], triangles=len(s["tris"]), automorphisms=s["C"],
                              achiral=s["achiral"], degree_sequence=list(s["degrees"]), triangles_list=s["tris"])
                     for nm, s in states.items()}
    out["census"] = {n: dict(labelled=c["labelled"], by_degree_sequence=c["by_degree_sequence"])
                     for n, c in census.items()}
    R.add("E4.state_space_complete", "exact", out["census"], "exact brute force", ctx["census_ok"],
          statement="brute force over all (2n-4)-subsets of triangles: the simplicial triangulations of S^2 with "
          "n <= %d vertices are exactly %s (orbit sizes n!/|Aut| add up to the number of labelled "
          "triangulations).  With these states the block below is the COMPLETE transfer matrix on the "
          "Ambjorn-Jurkiewicz-Loll space H^(N), N = %d triangles; every state has an orientation-reversing "
          "automorphism (achiral), so oriented and unoriented conventions agree up to an overall factor"
          % (nmax, ", ".join(names), 2 * nmax - 4))
    out["c_libraries"] = {k: Path(v).name for k, v in P["libs"].items()}
    out["enumeration_cpu_seconds"] = sum(v["seconds"] for v in results.values())
    out["enumeration_cpu_seconds_by_kind"] = {
        kind: sum(v["seconds"] for k, v in results.items() if k[0] == kind)
        for kind in sorted({k[0] for k in results})}

    def H(key):
        if key not in results:
            raise KeyError("E4: no enumeration result for %s" % (key,))
        return dict(results[key]["hist"])

    def trunc(h, c):
        return {k: v for k, v in h.items() if k <= c}

    def capkey(a, b, tag="cap"):
        return (tag, a, b) if (tag, a, b) in results else (tag, b, a)

    # --- validation gates ----------------------------------------------------------------------
    gates = {}
    ref44 = H(("lvl0", "tet4", "tet4", BIG))
    gates["prune_levels_0_1_2_agree_tet_tet_complete"] = (
        ref44 == H(("lvl1", "tet4", "tet4", BIG)) == H(("lvl2", "tet4", "tet4", BIG)) and len(ref44) > 0,
        {"total": sum(ref44.values())})
    gates["symmetry_reduced_equals_unreduced_tet_tet"] = (trunc(ref44, cap) == H(("cap", "tet4", "tet4")), {"cap": cap})
    if ("full", "tet4", "tet4") in results:
        gates["complete_reduced_equals_unreduced_tet_tet"] = (ref44 == H(("full", "tet4", "tet4")), {})
    if "bip5" in names:
        gates["plain_search_equals_pruned_tet_bip"] = (
            H(("lvl0", "tet4", "bip5", val_cap)) == trunc(H(("cap", "tet4", "bip5")), val_cap), {"cap": val_cap})
        if ("full", "tet4", "bip5") in results:
            gates["time_reversal_complete_tet_bip"] = (
                H(("full", "tet4", "bip5")) == H(("lvl2", "bip5", "tet4", BIG)), {})
    g_l1 = True
    g_sym = True
    for a in names:
        for b in names:
            g_l1 &= (H(("lvl1", a, b, val_cap)) == trunc(H(capkey(a, b)), val_cap))
            g_sym &= (H(("lvl1", a, b, val_cap)) == H(("lvl1", b, a, val_cap)))
    gates["edge_link_pruning_only_equals_full_pruning_all_ordered_pairs"] = (g_l1, {"cap": val_cap})
    gates["time_reversal_symmetry_all_pairs"] = (g_sym and len(names) > 1, {"cap": val_cap})
    if hi_cap:
        gates["unreduced_edge_link_pruning_equals_reduced_full_pruning"] = (
            all(H(("lvl1hi", a, b, hi_cap)) == trunc(H(("cap", a, b)), hi_cap) for a, b in pair_keys),
            {"cap": hi_cap})
    g_rel = True
    for a, b in ctx["relab"]:
        g_rel &= (H(("relabel", a, b, val_cap)) == trunc(H(("cap", a, b)), val_cap))
    gates["relabelling_invariance"] = (g_rel and len(ctx["relab"]) > 0, {"pairs": ctx["relab"], "cap": val_cap})
    g_py = True
    py_rows = []
    for key in ctx["py_keys"]:
        _, a, b, c_ = key
        refh = ref44 if c_ == BIG else trunc(H(capkey(a, b)), min(c_, cap))
        got = H(key) if c_ == BIG else trunc(H(key), min(c_, cap))
        same = (got == refh)
        g_py &= same
        py_rows.append(dict(pair=[a, b], cap=("complete" if c_ == BIG else min(c_, cap)), agrees=same,
                            seconds=results[key]["seconds"], stats=results[key]["stats"]))
    gates["independent_python_enumeration_agrees"] = (
        g_py and len(py_rows) > 0, {"pairs": [[r_["pair"], r_["cap"]] for r_ in py_rows]})
    gates["midsection_is_a_sphere_and_timelike_link_count_identity"] = (
        len(py_rows) > 0 and all(row["stats"]["midsection_violations"] == 0 and row["stats"]["valid"] > 0
                                 for row in py_rows),
        {"complexes_checked": sum(row["stats"]["valid"] for row in py_rows)})
    alt_rows = []
    g_alt = True
    for a, b in pair_keys:
        same = (H(("alt", a, b)) == trunc(H(("cap", a, b)), alt_cap))
        g_alt &= same
        alt_rows.append(dict(pair=[a, b], cap=alt_cap, agrees=same, seconds=results[("alt", a, b)]["seconds"]))
    gates["second_enumerator_agrees_all_pairs"] = (g_alt and len(alt_rows) == len(pair_keys), {"cap": alt_cap})
    if ctx["alt_full"]:
        gates["second_enumerator_agrees_complete_polynomials"] = (
            all(H(("altfull", a, b)) == H(("full", a, b)) for a, b in ctx["alt_full"]),
            {"pairs": [list(v) for v in ctx["alt_full"]],
             "totals": {"%s-%s" % (a, b): sum(H(("altfull", a, b)).values()) for a, b in ctx["alt_full"]}})
    g_plain = True
    for a, b, c in ctx["alt_plain"]:
        g_plain &= (H(("altplain", a, b, c)) == trunc(H(capkey(a, b)), c))
    gates["second_enumerator_plain_mode_agrees"] = (
        g_plain and len(ctx["alt_plain"]) == len(pair_keys),
        {"pairs": len(ctx["alt_plain"]), "cap": (ctx["alt_plain"][0][2] if ctx["alt_plain"] else None)})
    gate_statements = {
        "prune_levels_0_1_2_agree_tet_tet_complete": "first enumerator, complete tet-tet enumeration: plain "
            "exact-cover search, edge-link pruning and edge+vertex pruning return identical histograms",
        "symmetry_reduced_equals_unreduced_tet_tet": "stabiliser-chain symmetry reduction equals the unreduced "
            "plain search (tet-tet)",
        "complete_reduced_equals_unreduced_tet_tet": "complete tet-tet polynomial: reduced = unreduced plain search",
        "plain_search_equals_pruned_tet_bip": "tet-bip: plain search equals the pruned, reduced search",
        "time_reversal_complete_tet_bip": "complete tet-bip polynomial equals the complete bip-tet polynomial",
        "edge_link_pruning_only_equals_full_pruning_all_ordered_pairs": "all ordered pairs, unreduced search with "
            "edge-link pruning only, equals the reduced fully pruned search",
        "time_reversal_symmetry_all_pairs": "X(g1,g2) = X(g2,g1) for all ordered pairs (unreduced runs)",
        "unreduced_edge_link_pruning_equals_reduced_full_pruning": "all pairs at the decisive order: unreduced "
            "edge-link-pruned search equals the reduced fully pruned search",
        "relabelling_invariance": "seeded random relabelling of both spheres leaves the histograms unchanged",
        "independent_python_enumeration_agrees": "pure-Python enumeration by a different decomposition (apex map, "
            "link paths, closure) reproduces the C counts on the listed pairs",
        "midsection_is_a_sphere_and_timelike_link_count_identity": "every complex of the Python enumeration has "
            "a spherical mid-section and N_timelike_links = n1 + n2 - 2 + N22",
        "second_enumerator_agrees_all_pairs": "the SECOND C enumerator (port of the verifier's independent "
            "program: interleaved apex / edge-row / vertex-star search with a from-scratch manifold test) "
            "reproduces the histogram of every pair of states up to the stated N22",
        "second_enumerator_plain_mode_agrees": "second enumerator in plain mode (every row subset allowed by "
            "face-pairing parity instead of simple paths, i.e. no arc lemma; no early pruning; no symmetry "
            "reduction) reproduces the counts of every pair of states up to the stated N22",
        "second_enumerator_agrees_complete_polynomials": "the second enumerator reproduces the COMPLETE sandwich "
            "polynomial (all N22) of the listed pairs",
    }
    out["validation"] = dict(gates={k: v[0] for k, v in gates.items()}, python_cross_checks=py_rows,
                             second_enumerator=alt_rows, validation_cap=val_cap)
    for gname, (gval, ginfo) in gates.items():
        R.add("E4.gate." + gname, "gate", ginfo, "exact integer equality of histograms", gval,
              statement="enumeration cross-check: " + gate_statements[gname])

    # --- the data ---------------------------------------------------------------------------------
    N = len(names)
    sizes = [states[nm]["n"] for nm in names]
    X = {}
    for a, b in pair_keys:
        i, j = names.index(a), names.index(b)
        X[(i, j)] = X[(j, i)] = H(("cap", a, b))
    cap_cert = min(cap, alt_cap)               # highest N22 at which BOTH enumerators were run on every pair
    Xc = {k: trunc(v, cap_cert) for k, v in X.items()}
    out["counts_capped"] = {"cap": cap, "double_enumerated_up_to": cap_cert,
                            "pairs": {"%s-%s" % (a, b): H(("cap", a, b)) for a, b in pair_keys},
                            "search_nodes": {"%s-%s" % (a, b): results[("cap", a, b)]["nodes"] for a, b in pair_keys}}
    out["counts_complete"] = {"%s-%s" % (a, b): H(("full", a, b)) for a, b in full_pairs}
    old_dps = mp.mp.dps
    mp.mp.dps = 30
    out["conventions"] = dict(
        x="fugacity of (2,2)-tetrahedra; x = exp(k1 - k3) for S = k3 N3 - k1 N1 (AJL eq. (63)-(64))",
        k3_minus_k1_coefficient_of_k=mp.nstr(6 * mp.acos(mp.mpf(1) / 3) - 2 * mp.pi, 8),
        k3_minus_k1_coefficient_of_lambda=mp.nstr(1 / (6 * mp.sqrt(2)), 8),
        note="AJL hep-th/0105267 eq. (64): k1 = 2 pi k, k3 = 6 k arccos(1/3) + lambda/(6 sqrt 2); the two "
             "coefficients of k3 - k1 are recomputed here from that equation")
    mp.mp.dps = old_dps

    # complete block of the states with <= 5 vertices from complete polynomials
    xs = sp.symbols("x", positive=True)
    comp_names = [nm for nm in ("tet4", "bip5") if nm in names
                  and all(((nm, o) in full_pairs or (o, nm) in full_pairs) for o in ("tet4", "bip5") if o in names)]
    if len(comp_names) == 2:
        def poly(a, b):
            h = H(("full", a, b)) if ("full", a, b) in results else H(("full", b, a))
            return sum(c * xs**k for k, c in h.items())
        Mx = sp.Matrix(2, 2, lambda i, j: poly(comp_names[i], comp_names[j]))
        det = sp.Poly(sp.expand(Mx.det()), xs)
        coeffs = det.all_coeffs()[::-1]
        low = next(k for k, c in enumerate(coeffs) if c != 0)
        red = sp.Poly(sp.cancel(det.as_expr() / xs**low), xs)
        nroots = red.count_roots(0, sp.oo)
        nonneg = all(c >= 0 for c in coeffs)
        # the complete polynomials must reproduce the capped counts, and the second enumerator's counts
        cons = all(trunc(H(("full", a, b)), cap) == H(capkey(a, b)) for a, b in full_pairs)
        totals = {"%s-%s" % (a, b): sum(H(("full", a, b)).values()) for a, b in full_pairs}
        both = [list(v) for v in ctx["alt_full"]]
        out["block_2x2_complete"] = dict(states=comp_names, det_lowest_power=low,
                                         complete_polynomials_from_both_enumerators=both,
                                         det_lowest_coefficient=int(coeffs[low]),
                                         det_coefficients_low_to_high=[int(c) for c in coeffs],
                                         positive_real_roots=int(nroots), all_coefficients_nonnegative=nonneg,
                                         totals=totals, complete_equals_capped=cons)
        R.add("E4.block_2x2_positive_all_x", "exact", out["block_2x2_complete"],
              "exact integers (coefficient signs; Sturm count as a second test)",
              nroots == 0 and coeffs[low] > 0 and nonneg and cons
              and all(c > 0 for c in H(("full", comp_names[0], comp_names[0])).values()),
              statement="COMPLETE enumeration for the states with <= 5 vertices (tetrahedron boundary, "
              "triangular bipyramid): %s labelled sandwiches; det[X] is a polynomial with only non-negative "
              "coefficients and lowest term %d x^%d, and X(tet,tet) > 0, so this 2x2 block (the full T on H^(6)) "
              "is positive definite for every x > 0.  A positive block proves nothing beyond itself"
              % (", ".join("%s: %d" % kv for kv in totals.items()), int(coeffs[low]), low))

    # small-x analysis of the complete <= nmax-vertex block
    ana = e4_series_analysis(names, X, cap)
    out["series_analysis"] = ana
    three_cycles = {}
    for nm in names:
        ed = set(tri_edges(states[nm]["tris"]))
        three_cycles[nm] = sum(1 for t in combinations(range(states[nm]["n"]), 3)
                               if all(c in ed for c in combinations(t, 2)))
    out["three_cycles"] = three_cycles
    R.add("E4.leading_coefficient_counts_3_cycles", "exact",
          {"three_cycles_of_1_skeleton": three_cycles, "m": dict(zip(names, ana["m"]))}, "exact",
          all(ana["m"][i] == 6 * three_cycles[nm] for i, nm in enumerate(names)),
          statement="observation, exact for these states: the leading vector is m(g) = 6 * #(3-cycles of the "
          "1-skeleton of g) (faces and separating triangles).  Not a general theorem; whether a 'cycle "
          "expansion' of this kind organises all orders is not known")
    w_ok = True
    if N == 4:
        w_ok = (all(v > 0 for v in ana["W_leading_principal_minors"][:2]) and ana["W_leading_principal_minors"][2] == 0)
    R.add("E4.leading_order_structure", "exact",
          {"min_N22": ana["min_N22"], "m": dict(zip(names, ana["m"])), "n": dict(zip(names, ana["n"])),
           "rank_one": ana["rank_one_leading_order"], "first_order": ana["first_order_form_m_n"],
           "W": ana.get("W_second_order_on_m_perp"), "W_minors": ana.get("W_leading_principal_minors")},
          "exact integers",
          ana["rank_one_leading_order"] and ana["first_order_form_m_n"] and ana["min_N22"] == 4 and w_ok,
          statement="For these states every sandwich has N22 >= 4 and X(g,g';x) = x^4 [ (m + x n)(m + x n)^T + x^2 Y "
          "+ O(x^3) ]: the matrix is rank one through two orders (vectors m, n listed).  On the 4-state space the "
          "second-order form W = Y restricted to m-perp is positive semidefinite with an EXACT zero eigenvalue "
          "(leading minors > 0, > 0, = 0), so the sign of the last eigenvalue is decided at order x^7")

    if N == 4:
        # (i) principal minors with every coefficient of x^8 and higher kept as an independent unknown
        sym_rows = []
        sym_ok = True
        for size in range(1, 5):
            for S in combinations(range(4), size):
                low = symbolic_minor_lowest(list(S), X, 7, 8)
                expect_sign = -1 if size == 4 else 1
                ok_ = (low["free_of_unknowns"] and low["coefficient"] is not None
                       and (low["coefficient"] > 0) == (expect_sign > 0) and low["coefficient"] != 0)
                sym_ok &= ok_
                sym_rows.append(dict(states=[names[i] for i in S], lowest_power=low["power"],
                                     lowest_coefficient=low["coefficient"], free_of_unknown_orders=low["free_of_unknowns"],
                                     next_coefficient_free_of_unknowns=(low["next_coefficient"] or {}).get("free_of_unknowns"),
                                     passed=ok_))
        full_sym = sym_rows[-1]
        sym_ok &= (full_sym["lowest_power"] == 23)
        det_sym = full_sym["lowest_coefficient"]
        sym8 = None
        if cap_cert >= 8:
            sym8 = symbolic_minor_lowest([0, 1, 2, 3], Xc, 8, 8)
            sym_ok &= (sym8["power"] == 23 and sym8["coefficient"] == det_sym and sym8["next_coefficient"] is not None
                       and sym8["next_coefficient"]["free_of_unknowns"])
        out["symbolic_minors"] = dict(
            unknown_orders="every coefficient of x^8 .. x^12 of every entry is an independent symbol",
            rows=sym_rows, det_x23_coefficient=det_sym,
            det_x24_coefficient_with_N22_8_counts=(sym8["next_coefficient"]["value"] if sym8 and sym8["next_coefficient"] else None))
        R.add("E4.symbolic_minors_unknown_orders", "exact", out["symbolic_minors"],
              "exact integer arithmetic on sparse polynomials in the unknowns", sym_ok,
              statement="Proof structure of the verifier, in-script.  With the counts for N22 <= 7 inserted and "
              "EVERY coefficient of x^8, ..., x^12 of every matrix entry kept as an independent symbol (nothing "
              "else can contribute to the orders used), the lowest non-vanishing coefficient of each of the 15 "
              "principal minors of the 4x4 block is free of all unknowns; it is positive for the 14 minors of "
              "size 1, 2, 3 and equals %s x^23 for the full determinant%s.  Minors are polynomials in x, so these "
              "are their signs for all sufficiently small x > 0; by Jacobi's signature rule (nested minors "
              "+,+,+,- in each of the 24 orders) the block has exactly one negative eigenvalue there"
              % (det_sym, ("; with the N22 = 8 counts the x^24 coefficient is %s, also free of unknowns"
                           % out["symbolic_minors"]["det_x24_coefficient_with_N22_8_counts"]) if sym8 else ""))

        # (ii) the same result from truncated-series elimination with tracked precision, in all 24 orders
        full_det = ana.get("det_leading_coefficient")
        patt = ana.get("pivot_sign_patterns")
        piv_ok = (full_det is not None and ana["det_valuation"] == 23 and full_det == det_sym
                  and ana["orders_tried"] == 24 and ana["det_consistent_across_orders"] and patt == ["+++-"])
        R.add("E4.series_pivots_all_orders", "exact",
              {"orders": ana.get("orders_tried"), "sign_patterns": patt, "det_valuation": ana.get("det_valuation"),
               "det_leading_coefficient": full_det, "pivots_first_order": ana["series_pivots"][0]["pivots"]},
              "exact rational series arithmetic with tracked truncation order", piv_ok,
              statement="independent arithmetic: symmetric elimination over exact truncated series (truncation "
              "order tracked, an undetermined pivot stops the elimination) in all 24 state orders: every order is "
              "fully determined, has pivot signs (+,+,+,-) and the same determinant %s x^23, equal to the symbolic "
              "value.  Pivots in the order (tet4, bip5, oct6, sub6) are in the receipt" % full_det)

        # (iii) rerun with the counts truncated at N22 <= 7: nothing above the decisive order is used
        if cap >= 8:
            X7 = {k: trunc(v, 7) for k, v in X.items()}
            ana7 = e4_series_analysis(names, X7, 7)
            same7 = (ana7["det_valuation"] == ana["det_valuation"]
                     and ana7["det_leading_coefficient"] == ana["det_leading_coefficient"]
                     and ana7.get("pivot_sign_patterns") == patt
                     and all([(p["valuation"], p["leading_coefficient"]) for p in r7["pivots"]]
                             == [(p["valuation"], p["leading_coefficient"]) for p in r8["pivots"]]
                             for r7, r8 in zip(ana7["series_pivots"], ana["series_pivots"]))
                     and ana7["explicit_vector"]["constant_part"] == ana["explicit_vector"]["constant_part"]
                     and ana7["explicit_vector"]["quadratic_form_coefficients"][7]
                     == ana["explicit_vector"]["quadratic_form_coefficients"][7])
            R.add("E4.cap7_rerun_same_leading_data", "exact",
                  {"cap_of_this_run": cap, "det_leading_coefficient_from_N22_le_7": ana7["det_leading_coefficient"]},
                  "exact", same7,
                  statement="the whole series analysis repeated with every count for N22 >= 8 discarded gives the "
                  "same valuations and leading coefficients of all pivots in all 24 orders, the same determinant "
                  "and the same witness: the leading data depend only on the counts with N22 <= 7 (this replaces "
                  "the builder's random perturbation above the cap, which could not test that)")

        # (iv) explicit witness vector
        ev_ = ana.get("explicit_vector")
        witness_ok = (ev_ is not None and all(ev_["quadratic_form_coefficients"][k] == 0 for k in (4, 5, 6))
                      and ev_["quadratic_form_coefficients"][7] < 0
                      and all(c.denominator == 1 for c in ev_["constant_part"] + ev_["linear_part"]))
        R.add("E4.witness_vector", "exact", ev_, "exact integers", witness_ok,
              statement="explicit witness in the labelled-count form X, states ordered (tet4, bip5, oct6, sub6): "
              "v(x) = constant_part + x * linear_part (integer vectors, derived in-run from the null vector of W) "
              "has v^T X v = q_7 x^7 + O(x^8) with q_4 = q_5 = q_6 = 0 and q_7 < 0 exactly"
              + ("; q_7 = %s.  The next coefficient q_8 = %s is positive, so at this order this particular vector "
                 "is negative only for x below about %.1e" % (
                     ev_["quadratic_form_coefficients"][7], ev_["quadratic_form_coefficients"].get(8),
                     float(-ev_["quadratic_form_coefficients"][7] / ev_["quadratic_form_coefficients"][8]))
                 if ev_ is not None and ev_["quadratic_form_coefficients"].get(8, 0) > 0 else ""))

        # (v) three-state blocks (series elimination; compared with the symbolic minors)
        tri = {}
        tri_ok = True
        for drop in range(4):
            keep = [i for i in range(4) if i != drop]
            sub = {(a, b): X[(keep[a], keep[b])] for a in range(3) for b in range(3)}
            r3 = e4_series_analysis([names[i] for i in keep], sub, cap)
            symrow = [r_ for r_ in sym_rows if r_["states"] == [names[i] for i in keep]][0]
            tri["without_" + names[drop]] = dict(det_valuation=r3["det_valuation"],
                                                 det_leading_coefficient=r3["det_leading_coefficient"],
                                                 pivot_sign_patterns=r3.get("pivot_sign_patterns"))
            tri_ok &= (r3["det_leading_coefficient"] is not None and r3["det_leading_coefficient"] > 0
                       and r3.get("pivot_sign_patterns") == ["+++"]
                       and r3["det_leading_coefficient"] == symrow["lowest_coefficient"]
                       and r3["det_valuation"] == symrow["lowest_power"])
        out["three_state_blocks"] = tri
        R.add("E4.three_state_blocks_small_x", "exact", tri, "exact", tri_ok,
              statement="every 3-state principal block is positive definite for small x (all pivots positive in "
              "all 6 orders; determinants equal to the symbolic minors): the negative direction needs all four "
              "states")

        # (vi) the headline record
        last = ana["series_pivots"][0]["pivots"][3] if piv_ok else None
        lp = ana.get("last_pivot_series_known_coefficients")
        out["headline"] = dict(det_valuation=ana["det_valuation"], det_leading_coefficient=full_det,
                               det_series_known_coefficients=ana.get("det_series_known_coefficients"),
                               last_pivot_valuation=(last["valuation"] if last else None),
                               last_pivot_series_known_coefficients=lp,
                               last_pivot_known_coefficients_all_negative=(all(v < 0 for v in lp) if lp else None),
                               counts_used_up_to_N22=cap, counts_double_enumerated_up_to_N22=cap_cert,
                               decisive_counts_N22_le_7_double_enumerated=bool(gates["second_enumerator_agrees_all_pairs"][0]
                                                                              and alt_cap >= 7))
        head_ok = (sym_ok and piv_ok and witness_ok and full_det < 0 and alt_cap >= 7
                   and gates["second_enumerator_agrees_all_pairs"][0] and ctx["census_ok"])
        R.add("E4.link_reflection_positivity_fails_small_x", "exact", out["headline"],
              "exact (symbolic minors, series pivots, witness; counts for N22 <= 7 from two independent enumerators)",
              head_ok,
              statement="On the 4 states with <= 6 vertices (the complete space H^(8)): det X(x) = %s x^23 (1 + O(x)) "
              "while all principal minors of size <= 3 are positive at lowest order, independently of every "
              "coefficient of x^8 and higher.  Hence for every sufficiently small x > 0 the one-step transfer "
              "matrix of 2+1 causal dynamical triangulations has exactly one negative eigenvalue on H^(8), and a "
              "negative direction on every H^(N), N >= 8 (X is a principal block of D^-1 T D^-1, D diagonal and "
              "positive).  The series argument gives NO explicit x_0.  The decisive counts (N22 <= 7, all ten "
              "pairs) were produced by two independent C enumerators inside this run and agree.  Known further "
              "coefficients of the determinant and of the last pivot are in the receipt; they do not decide how "
              "far in x the negative direction persists" % full_det)

        # (vii) explicit x: certified threshold and truncated-block numerics
        if ev_ is not None and witness_ok:
            thr = e4_certified_threshold(sizes, Xc, cap_cert, ev_["constant_part"], ev_["linear_part"])
            jbest = thr["certified_exponent"]
            out["certified_threshold"] = dict(
                truncation_used=cap_cert, x0=("1e-%d" % jbest if jbest else None), scan=thr["scan"],
                known_quadratic_form_coefficients=thr["known_quadratic_form_coefficients"],
                bound="number of labelled sandwiches with k (2,2)-tetrahedra <= n2^(2 n1 - 4) n1^(2 n2 - 4) "
                      "C((3 n1 - 6)(3 n2 - 6), k)",
                selection="x0 is the largest power of ten in the fixed scan 1e-1, 1e-2, ... for which the exact "
                          "bound is negative; the scan stops at the first success")
            R.add("E4.certified_threshold", "exact", out["certified_threshold"], "exact rational arithmetic",
                  jbest is not None,
                  statement="Explicit (astronomically small) threshold.  Every unknown coefficient is a "
                  "non-negative count bounded by n2^(2 n1 - 4) n1^(2 n2 - 4) C((3 n1 - 6)(3 n2 - 6), k).  With the "
                  "witness v(x) and the counts for N22 <= %d (both enumerators) this gives, in exact rational "
                  "arithmetic, sup over 0 < x <= x0 of v^T X v / x^7 < 0 for x0 = %s ([P7](d)): the one-step "
                  "transfer matrix is not positive semidefinite on H^(N), N >= 8, for EVERY 0 < x <= %s.  The "
                  "bound is crude; this threshold is far below any coupling of physical interest and says "
                  "nothing about larger x" % (cap_cert, out["certified_threshold"]["x0"],
                                              out["certified_threshold"]["x0"]))
            xlist = list(P["e4_num_x"])
            if jbest:
                xlist = ["1/%d" % 10 ** (jbest + 2), "1/%d" % 10 ** jbest] + xlist
            tab = e4_explicit_x_table(names, sizes, X, cap, cap_cert, xlist,
                                      witness=(ev_["constant_part"], ev_["linear_part"]))
            out["explicit_x"] = dict(truncation=cap, certification_uses_counts_up_to=cap_cert, rows=tab)
            cons = all(r_["negative_eigenvalues_exact"] == r_["negative_eigenvalues_multiprecision"] for r_ in tab)
            cert_rows = [r_ for r_ in tab if r_["certified_negative_direction_of_true_block"]]
            cons &= all(r_["negative_eigenvalues_exact"] >= 1 for r_ in cert_rows)
            if jbest:
                cons &= all(r_["certified_negative_direction_of_true_block"] and r_["negative_eigenvalues_exact"] == 1
                            for r_ in tab[:2])
            R.add("E4.explicit_x_truncated_block", "numerical",
                  {"rows": [{k: r_[k] for k in ("x", "negative_eigenvalues_exact", "det_sign", "smallest_over_largest",
                                                "relative_change_of_smallest_between_truncations",
                                                "certified_negative_direction_of_true_block")} for r_ in tab],
                   "full_table_in_section": "E4.explicit_x"},
                  "inertia exact (rational LDL^T); eigenvalues multiprecision; certification exact", cons,
                  statement="Block truncated at N22 <= %d, evaluated at explicit x.  WHAT THIS CAN CERTIFY: only the "
                  "rows marked certified (an exact rational vector v with v^T X_known v + |v|^T B |v| < 0, B the "
                  "a-priori bound on everything above N22 = %d); with the crude bound that happens only at the "
                  "tiny x near the certified threshold.  WHAT IT CANNOT: at every other x the truncation error is "
                  "not controlled (the unknown coefficients are non-negative, which bounds entries from below but "
                  "says nothing about eigenvalues), so the listed inertia of the truncated block is NOT a statement "
                  "about the true block.  The column 'relative change between truncations' shows where the series "
                  "stops being informative even heuristically" % (cap, cap_cert))
    else:
        R._say("  (E4: state set has %d states; the 4-state analysis is not run in this configuration)" % N)

    # --- extended block: all triangulations with <= 7 vertices (full mode) ------------------------
    ext = ctx["extended"]
    if ext is not None:
        xnames, xstates, xpairs = ext["xnames"], ext["xstates"], ext["xpairs"]
        xcap, xval = ext["xcap"], ext["xval"]
        R.lit("E4x.literature.sphere_census",
              {"Wagner": "any two simplicial triangulations of S^2 with the same number of vertices are connected "
                         "by edge flips (K. Wagner 1936; cited from memory, not read).  NOT needed here: the flip "
                         "closure is only a cross-check of the insertion census ([P7](c))",
               "count": "5 combinatorial types with 7 vertices (standard census, recalled; reproduced here)"},
              "census of 7-vertex triangulations of the sphere (cross-reference only)")
        R.add("E4x.gate.seven_vertex_states_two_methods", "gate",
              {"labelled_7_vertex_spheres": ext["nlab7"], "classes": xnames[4:],
               "automorphisms": [xstates[nm]["C"] for nm in xnames[4:]],
               "labelled_with_last_vertex_of_degree_le_5_by_insertion": ext["n_insertion"]},
              "exact set equality", ext["flip_ok"],
              statement="7-vertex states.  (a) Insertion census (complete by [P7](c)): inserting a vertex of degree "
              "3, 4 or 5 in all possible ways into every labelled 6-vertex sphere of the brute-force census gives %d "
              "labelled spheres; every one is a simplicial sphere, and they fall into exactly 5 isomorphism "
              "classes, the states used here.  (b) Cross-check by an independent method: the flip closure of one "
              "triangulation has %d labelled spheres in the same 5 classes (one S_7-orbit per degree sequence, "
              "orbit sizes 7!/|Aut| adding up), and its members whose last vertex has degree <= 5 are exactly the "
              "set (a); the flip-closure method also reproduces the brute-force census for n = 6"
              % (ext["n_insertion"], ext["nlab7"]))

        def XH(a, b, c):
            if ("xcap", a, b) in results or ("xcap", b, a) in results:
                return trunc(H(capkey(a, b, "xcap")), c)
            return trunc(X[(names.index(a), names.index(b))], c)

        xg7 = True
        xg8 = True
        alt_x = []
        for a, b in xpairs:
            c_ = ext["alt_hi_cap"] if (a, b) in ext["hi_pairs"] else ext["alt_cap"]
            same = (H(("xalt", a, b)) == XH(a, b, c_))
            alt_x.append(dict(pair=[a, b], cap=c_, agrees=same))
            if (a, b) in ext["hi_pairs"]:
                xg8 &= same
            xg7 &= (trunc(H(("xalt", a, b)), ext["alt_cap"]) == XH(a, b, ext["alt_cap"]))
        xg_lvl = True
        for a, b in ext["vpairs"]:
            xg_lvl &= (H(("xlvl1", a, b)) == XH(a, b, xval))
        R.add("E4x.gate.second_enumerator_agrees_all_new_pairs", "gate",
              {"pairs": len(xpairs), "cap": ext["alt_cap"]}, "exact integer equality of histograms",
              xg7 and len(alt_x) == len(xpairs),
              statement="second enumerator reproduces the first on all %d pairs involving a 7-vertex state up to "
              "N22 <= %d" % (len(xpairs), ext["alt_cap"]))
        R.add("E4x.gate.second_enumerator_agrees_decisive_pairs", "gate",
              {"pairs": [list(p_) for p_ in ext["hi_pairs"]], "cap": ext["alt_hi_cap"]},
              "exact integer equality of histograms", xg8 and len(ext["hi_pairs"]) == len(ext["decisive"]) * 4 + 1,
              statement="second enumerator reproduces the first up to N22 <= %d on the pairs of the decisive "
              "five-state block (%s)" % (ext["alt_hi_cap"], ", ".join(ext["five"])))
        R.add("E4x.gate.unreduced_edge_link_pruning_both_time_orders", "gate",
              {"pairs": [list(p_) for p_ in ext["vpairs"]], "cap": xval}, "exact integer equality of histograms",
              xg_lvl,
              statement="first enumerator, unreduced with edge-link pruning only, in both time orders, equals the "
              "reduced fully pruned search on four pairs involving 7-vertex states")
        ucap = min(cap, xcap)
        XX = {}
        for i, a in enumerate(xnames):
            for j, b in enumerate(xnames):
                if j >= i:
                    XX[(i, j)] = XX[(j, i)] = XH(a, b, ucap)
        out["extended_block"] = dict(
            states=xnames, automorphisms=[xstates[nm]["C"] for nm in xnames], labelled_7_vertex=ext["nlab7"],
            cap=ucap, counts={"%s-%s" % (a, b): XH(a, b, xcap) for a, b in xpairs},
            second_enumerator=alt_x)
        # leading vector
        mx = [math.isqrt(XX[(i, i)][4]) for i in range(len(xnames))]
        c3 = []
        for nm in xnames:
            ed = set(tri_edges(xstates[nm]["tris"]))
            c3.append(sum(1 for t in combinations(range(xstates[nm]["n"]), 3)
                          if all(c in ed for c in combinations(t, 2))))
        rank1 = all(XX[(i, j)].get(4, 0) == mx[i] * mx[j] for i in range(len(xnames)) for j in range(len(xnames)))
        out["extended_block"].update(m=mx, three_cycles=c3)
        R.add("E4x.leading_vector_counts_3_cycles", "exact", {"states": xnames, "m": mx, "three_cycles": c3},
              "exact integers", mx == [6 * c for c in c3] and rank1,
              statement="for all nine states with <= 7 vertices the x^4 coefficient matrix is m m^T with "
              "m(g) = 6 * #(3-cycles of the 1-skeleton) (observation, exact for these states)")

        # the decisive five-state block: doubly enumerated to N22 <= cap5
        five = ext["five"]
        cap5 = min(cap_cert, ext["alt_hi_cap"], xcap)
        if len(five) == 5 and cap5 >= 8:
            i5 = [xnames.index(nm) for nm in five]
            X5 = {(a, b): trunc(XX[(i5[a], i5[b])], cap5) for a in range(5) for b in range(5)}
            A5 = [[PS(4, [X5[(i, j)].get(k, 0) for k in range(4, cap5 + 1)]) for j in range(5)] for i in range(5)]
            piv5 = series_ldl_pivots(A5)
            p5 = [dict(state=five[k], valuation=p.val(), leading_coefficient=p.lead()) for k, p in enumerate(piv5)]
            det5 = all(p["valuation"] is not None for p in p5) and len(p5) == 5
            signs5 = "".join("+" if p["leading_coefficient"] > 0 else "-" for p in p5) if det5 else None
            # nested minors with every coefficient above cap5 symbolic
            nested = []
            sym5_ok = det5
            if det5:
                order5 = sum(p["valuation"] for p in p5) - 20
                for k in range(1, 6):
                    low = symbolic_minor_lowest(list(range(k)), X5, cap5, order5)
                    pred_pow = sum(p["valuation"] for p in p5[:k])
                    pred_c = Fraction(1)
                    for p in p5[:k]:
                        pred_c *= p["leading_coefficient"]
                    ok_ = (low["free_of_unknowns"] and low["power"] == pred_pow and low["coefficient"] == pred_c)
                    sym5_ok &= ok_
                    nested.append(dict(states=five[:k], lowest_power=low["power"], lowest_coefficient=low["coefficient"],
                                       free_of_unknown_orders=low["free_of_unknowns"], passed=ok_))
            minor_signs = "".join("+" if (r_["lowest_coefficient"] or 0) > 0 else "-" for r_ in nested)
            out["five_state_block"] = dict(states=five, counts_up_to_N22=cap5, pivots=p5, pivot_signs=signs5,
                                           nested_minors_unknown_orders_symbolic=nested,
                                           nested_minor_signs=minor_signs,
                                           selection_note="the state %s was singled out after inspecting an "
                                           "offline run of the nine-state block (declared post-hoc choice of WHICH "
                                           "pairs get the second enumerator at N22 = 8; it affects cost, not the "
                                           "mathematics)" % ", ".join(ext["decisive"]))
            five_ok = (det5 and signs5 == "+++--" and sym5_ok and minor_signs == "+++-+" and xg8
                       and gates["second_enumerator_agrees_all_pairs"][0] and alt_cap >= cap5 and ext["flip_ok"])
            R.add("E4x.five_state_block_two_negative", "exact", out["five_state_block"],
                  "exact (series pivots and symbolic nested minors; all 15 pairs from two independent enumerators)",
                  five_ok,
                  statement="Principal block on (%s), all 15 pairs enumerated to N22 <= %d by BOTH enumerators: "
                  "series pivots %s; the lowest coefficients of the nested leading minors, with every coefficient "
                  "above x^%d kept as an independent symbol, are free of the unknowns with signs (+,+,+,-,+).  By "
                  "Jacobi's rule the block has exactly TWO negative eigenvalues for all sufficiently small x > 0; "
                  "by Cauchy interlacing the one-step transfer matrix has at least two negative directions on "
                  "every H^(N), N >= 10 (no explicit x_0)"
                  % (", ".join(five), cap5,
                     ", ".join("%s x^%s" % (p["leading_coefficient"], p["valuation"]) for p in p5), cap5))

        # the full nine-state pivot table
        piv, undetermined, vanishes = adaptive_series_pivots(xnames, XX, ucap, tie="first")
        piv_b, und_b, _ = adaptive_series_pivots(xnames, XX, ucap, tie="last")
        npos = sum(1 for p in piv if p["leading_coefficient"] > 0)
        nneg = sum(1 for p in piv if p["leading_coefficient"] < 0)
        npos_b = sum(1 for p in piv_b if p["leading_coefficient"] > 0)
        nneg_b = sum(1 for p in piv_b if p["leading_coefficient"] < 0)
        # with N22 <= alt_cap only (both enumerators on every pair)
        XXl = {k: trunc(v, ext["alt_cap"]) for k, v in XX.items()}
        piv_l, und_l, _ = adaptive_series_pivots(xnames, XXl, ext["alt_cap"], tie="first")
        out["extended_block"].update(
            pivots=piv, undetermined_states=undetermined, remaining_block_vanishes_to_known_order=vanishes,
            pivots_other_tie_break=piv_b, undetermined_other_tie_break=und_b,
            pivots_from_double_enumerated_orders_only=piv_l, undetermined_from_double_enumerated_orders_only=und_l,
            validation_scope="N22 <= %d: both enumerators on all %d new pairs; N22 = %d: both enumerators on the "
                             "%d pairs of the five-state block and on the ten base pairs, FIRST ENUMERATOR ONLY on "
                             "the remaining %d pairs" % (ext["alt_cap"], len(xpairs), ucap, len(ext["hi_pairs"]),
                                                         len(xpairs) - len(ext["hi_pairs"])))
        vals_a = sorted(p["valuation"] for p in piv)
        vals_b = sorted(p["valuation"] for p in piv_b)
        nine_ok = (ext["flip_ok"] and xg7 and xg_lvl and nneg >= 2 and (npos, nneg) == (npos_b, nneg_b)
                   and vals_a == vals_b and len(undetermined) == len(und_b))
        R.add("E4x.nine_state_pivot_table", "exact",
              {"states": xnames, "counts_up_to_N22": ucap, "pivots": piv, "positive": npos, "negative": nneg,
               "undetermined": undetermined, "pivot_valuations": vals_a,
               "other_tie_break": {"positive": npos_b, "negative": nneg_b, "undetermined": und_b,
                                   "pivot_valuations": vals_b},
               "validation_scope": out["extended_block"]["validation_scope"]},
              "exact series arithmetic GIVEN the counts (see validation_scope)", nine_ok,
              statement="all 9 triangulations of S^2 with <= 7 vertices (H^(10)), counts to N22 <= %d: symmetric "
              "elimination with diagonal pivoting by lowest valuation determines %d pivots, %d positive and %d "
              "negative; %d state(s) remain undetermined at this order (pivot of order x^%d or higher).  The "
              "opposite tie-break eliminates a different set of states and gives the same numbers of positive and "
              "negative pivots and the same pivot valuations.  The principal block on the eliminated states "
              "therefore has exactly %d negative eigenvalues for small x, given the counts.  The N22 = %d counts of "
              "%d of the %d new pairs come from the first enumerator alone"
              % (ucap, len(piv), npos, nneg, len(undetermined), ucap + 1, nneg, ucap,
                 len(xpairs) - len(ext["hi_pairs"]), len(xpairs)))
    out["seconds"] = time.time() - t0
    return out


def e4_section(R, P):
    """Stand-alone driver of section E4 (own pool); run() shares one pool between all sections instead."""
    import multiprocessing as mpc
    libs = e4_compile()
    try:
        P = dict(P, libs={k: str(v) for k, v in libs.items()})
        ctx, jobs = e4_plan(P)
        results = e4_new_results()
        with mpc.get_context("spawn").Pool(processes=P["workers"]) as pool:
            for r in pool.imap_unordered(_e4_worker, jobs, chunksize=1):
                e4_collect(results, r)
        return e4_analyse(R, P, ctx, results)
    finally:
        e4_cleanup(libs)


# ----------------------------------------------------------------------------------------------
# E5  the remaining gap (statements and literature only; nothing is computed)
# ----------------------------------------------------------------------------------------------
def e5_section(R, P):
    R._say("E5: remaining analytic gap (open statements and literature; nothing is computed)")
    R.open("E5.open.scaling_limit_of_T_powers",
           "(i) For d+1 >= 2+1: let T_N(k,lambda) be the one-step transfer matrix on H^(N).  Unproven: "
           "existence of couplings (k(a), lambda(a)) -> critical surface and a rescaling Z(a) such that the "
           "semigroups (Z(a) T_N^2)^{[t/2a]} converge (strongly, on a dense domain, uniformly in N) to exp(-tH) "
           "with H self-adjoint, bounded below and non-trivial.  Known rigorously: only d = 2 (E2: explicit "
           "spectrum).  In d = 3, 4 even the location and order of the critical surface are numerical.  Because "
           "one-step positivity fails at sufficiently small x in 2+1 (E4), any such statement must be formulated "
           "for T^2 (site reflection), exactly as Ambjorn-Jurkiewicz-Loll do")
    R.open("E5.open.gromov_hausdorff_tightness",
           "(ii) Tightness of the laws of rescaled sample geometries (V(T), a d_graph, a^D counting measure) in "
           "the Gromov-Hausdorff-Prokhorov topology and identification of the limit.  Nothing of this kind is "
           "proven for causal triangulations in 2+1 or 3+1")
    R.open("E5.open.one_step_positivity_beyond_small_x",
           "(iii) Is T_N >= 0 in d = 3, 4 for couplings in the extended phase or on the critical line?  In 2+1 "
           "it is false for all sufficiently small (2,2)-fugacity x (E4), but small x on the critical surface "
           "corresponds to the large-k0 phase of decoupled slices (hep-th/0011276, Sec. 4.1 and eq. (11)), so "
           "the question in the extended phase is untouched.  Nothing is known in 3+1")
    R.open("E5.open.manifold_limit_in_2plus1_and_3plus1",
           "(iv) Whether sample geometries of 2+1 or 3+1 causal triangulations have a manifold-like scaling "
           "limit is open.  That they do NOT (as in 1+1, where the limit is a half-line) is an inference by "
           "analogy only; no theorem is known in either direction")
    R.lit("E5.literature.1plus1_geometry",
          {"Durhuus-Jonsson-Wheater": {"arXiv": "0908.3643", "verified": "abstract only (builder and verifier)",
                                       "content": "uniform infinite causal triangulation; Hausdorff dimension 2 "
                                       "almost surely; recurrent, hence spectral dimension <= 2 almost surely "
                                       "(= 2 for reduced versions)"},
           "Curien-Hutchcroft-Nachmias": {"arXiv": "1710.03137",
                                          "verified": "PDF pages 1-3 re-read in the repair session (also read "
                                                      "by the builder, pages 1-4, and by the verifier, pages "
                                                      "1-3); Sec. 5.1 (extension to causal triangulations) NOT "
                                                      "read",
                                          "content": "causal maps of critical finite-variance Galton-Watson "
                                          "trees: Theorem 1: log Girth_r / log r -> 1 almost surely and "
                                          "Girth_r / r -> 0 IN PROBABILITY; spectral dimension 2 almost surely; "
                                          "p. 3: the local Gromov-Hausdorff scaling limit of r^-1 C_infinity is "
                                          "the half-line (R_+,|.|) (isotropic rescaling)"},
           "correction_to_brief": "d_S = 2 almost surely is due to Curien-Hutchcroft-Nachmias, not "
                                  "Durhuus-Jonsson-Wheater (who prove d_S <= 2)"},
          "In the only solvable case the Gromov-Hausdorff scaling limit is DEGENERATE: a half-line, not a "
          "two-dimensional manifold")
    R.lit("E5.literature.brownian_map",
          {"Le Gall": "arXiv:1105.4842 (uniqueness/universality of the Brownian map), math/0607567 (GH limit has "
                      "Hausdorff dimension 4)",
           "Miermont": "arXiv:1104.1606", "Le Gall-Paulin": "arXiv:math/0612315 (limit homeomorphic to S^2)",
           "verified": "titles and main claims confirmed by the builder through a web search of the arXiv "
                       "listings; papers NOT read (neither by the builder nor by the verifier)"},
          "Euclidean random planar maps: GH limit is a topological sphere of Hausdorff dimension 4, nowhere a "
          "smooth surface (citations not read)")
    R.open("E5.open.precise_gap",
           "Precise remaining gap between 'reflection-positive transfer matrix at finite cutoff' and Lemma B: "
           "(a) [proved here] 1+1: T > 0, explicit spectrum, M10 dressing positive semidefinite iff the diamond "
           "weight is positive definite.  (b) [proved by AJL, LITERATURE] d = 3, 4: T = T^*, T^2 >= 0 at finite "
           "cutoff.  (c) [refuted here] d = 3: T >= 0 for all couplings (false for all sufficiently small x).  "
           "(d) [open] d = 3, 4: T_N >= 0 in the extended phase / on the critical line.  (e) [open] uniform-in-N "
           "bounds ||T_N|| <= exp(-a E_0) and tightness of the two-step semigroup.  (f) [open] identification of "
           "the limit generator with a local Hamiltonian whose expectation-value geometry is 3+1 de Sitter.  "
           "(g) [open] the M10 dressing in d >= 3 on a FIXED product lattice is covered by the classical "
           "Osterwalder-Seiler theorem (LITERATURE), but its interplay with the geometry sum, where already the "
           "undressed one-step matrix is not positive at small x, is open.  (h) nothing is computed in 3+1")
    return {}


# ----------------------------------------------------------------------------------------------
# claims registry (the only place where grades are assigned)
# ----------------------------------------------------------------------------------------------
DIMENSION_INPUTS = (
    "D = 4 does not enter anywhere in this part and no target manifold is assumed; nothing is computed in 3+1.  "
    "Everything that IS put in by hand: (1) the dimension of each model: 1+1 for E1-E3 (circles as slices), "
    "2+1 for E4 (2-spheres as slices); (2) the spatial topology S^1 resp. S^2, and with it the sandwich topology "
    "S^2 x I (forced by the manifold condition on vertex links); (3) the preferred foliation of causal dynamical "
    "triangulations (every vertex lies in a slice; tetrahedra of type (3,1), (2,2), (1,3) only); (4) the "
    "Ambjorn-Jurkiewicz-Loll building blocks, the 1/C(T) measure and an action linear in the f-vector; (5) the "
    "gauge group and class weight of the M10 dressing (U(1), SU(2), SU(3), S_3 are examples chosen by hand); "
    "(6) in E3a the product structure of the fixed lattice (same spatial graph on every slice).  This part "
    "selects nothing: it tests reflection positivity inside models whose dimension is an input.")

CAVEATS = [
    "The 2+1 results are computer-assisted: exact GIVEN the exhaustive enumerations, whose correctness rests on "
    "the gates E4.gate.* / E4x.gate.* (two independent C enumerators and a Python enumeration), not on a "
    "human-readable proof.",
    "The 2+1 failure of one-step positivity is asymptotic (x -> 0+).  The series argument gives no x_0; the only "
    "explicit threshold certified here comes from a crude a-priori bound and is astronomically small.  The "
    "negative eigenvalue is tiny (of relative order x^3 against the top eigenvalue).  On the critical surface "
    "small x is the large-k0 phase of decoupled slices (hep-th/0011276), NOT the extended "
    "phase where a continuum limit is sought: nothing here addresses the extended phase or the critical line.",
    "Truncated polynomials evaluated at finite x certify nothing by themselves; see E4.explicit_x_truncated_block.",
    "The ensemble is the Ambjorn-Jurkiewicz-Loll one (S^2 slices, simplicial-manifold sandwiches, measure 1/C(T), "
    "action linear in the f-vector).  Other topologies or relaxed regularity conditions were not examined.  The "
    "relation of x to (k, lambda) is AJL eq. (63)-(64) (Euclidean sector, alpha = -1).",
    "E1 positivity in d = 2 is not new (AJL App. 2).  The exact spectrum F^(2(n+1)) is probably in the literature "
    "(Di Francesco-Guitter-Kristjansen); only that paper's abstract was verified, so no priority is claimed.",
    "Cited standard theorems used without proof: Peter-Weyl, Schur orthogonality, Jacobi's signature rule, "
    "Sylvester's law of inertia, Cauchy interlacing, the Schur test, Descartes' rule for real-rooted polynomials, "
    "Lidskii's trace theorem for positive trace-class operators, the Laguerre differential equation.",
    "Unverified citations (recalled or title/abstract only): Luescher-Weisz 1984, Luescher 1977 journal reference, "
    "Osterwalder-Seiler (bibliographic data only), Calogero attribution to hep-th/9907084, Ambjorn-Ipsen "
    "1305.3148, the Brownian-map papers, Durhuus-Jonsson-Wheater beyond the abstract, Sec. 5.1 of "
    "Curien-Hutchcroft-Nachmias, Wagner's flip theorem.  Re-read in the repair session: hep-th/9805108 "
    "(pages 6-13), hep-th/0105267 (pages 14-20, 26-27, 36-37), hep-th/0011276 (pages 5-10, 13-16), arXiv:1710.03137 "
    "(pages 1-3); nothing else.",
    "Mixed-action scan: grid of fixed step, spins 2j <= J, sign threshold 1e-11; the positivity boundary lies "
    "between beta_a = -0.5 and 0 and is not located.  SU(3) coefficients and the SU(2) gluing identity are "
    "double-precision quadrature results.",
    "Gauge-invariant criterion: proved in the docstring ([P5]) and checked exactly only for S_3 on loops and on "
    "the theta graph and numerically for U(1) loops; it is not evaluated for general lattices or groups.",
    "Wall-clock times depend on machine load; CPU seconds per enumeration kind are in sections.E4.",
]

NOT_DONE_COMMON = [
    "No usable (physically relevant) x_0 for the 2+1 failure and no statement at or near the critical line or in "
    "the extended phase.",
    "No complete sandwich polynomials for pairs involving 6-vertex states (order 1e10-1e11 sandwiches each); no "
    "8-vertex states; the ninth pivot of the nine-state block is undetermined at N22 <= 8.",
    "Nothing computed in 3+1.",
    "M10 (gauge) dressing with dynamical geometry in 2+1 was not analysed; only fixed geometry and dynamical 1+1.",
    "No general proof of m(g) = 6 x #3-cycles or of a cycle expansion of the 2+1 kernel.",
    "Heat-kernel coefficients were not computed (positivity is immediate); SU(3) was checked only numerically for "
    "p, q <= 3.",
    "The spectral type of the 1+1 transfer matrix at g = 1/2 was not analysed (only boundedness, norm 1).",
    "Literature not read by anyone in this audit beyond title/abstract: the Brownian-map papers, "
    "Durhuus-Jonsson-Wheater, Di Francesco-Guitter-Kristjansen, Ambjorn-Ipsen, Osterwalder-Seiler, Luescher, "
    "Luescher-Weisz, Wagner.",
    "No reruns with other seeds inside the lab (seeds only affect the random SU(2) points, the random strips "
    "and holonomies of the S_3 brute force, and the relabelling permutations); the builder's offline synthetic "
    "test of the series arithmetic is not part of the lab (superseded by the symbolic-unknown checks).",
]

NOT_DONE_BY_MODE = {
    "full": [
        "The second enumerator was run at N22 = 8 only on the ten base pairs and on the five pairs of the "
        "decisive five-state block, not on the other 30 pairs involving 7-vertex states (cost: about 2500 further "
        "CPU-seconds); the N22 = 9 counts of the base block come from the first enumerator only.",
    ],
    "standard": [
        "STANDARD-mode receipt: the 7-vertex states, the five-state block (second negative direction) and the "
        "nine-state table were not run; the corresponding claims are graded OPEN here.  See the canonical --full "
        "receipt.",
    ],
    "quick": [
        "QUICK-mode receipt (smoke test): counts only to N22 <= 7; the complete <= 5-vertex polynomials, the "
        "7-vertex states, the five-state block and the nine-state table were not run; the corresponding claims "
        "are graded OPEN here.  See the canonical --full receipt.",
    ],
}

WORDING_NOTE = (
    "Headline wording.  The sentence 'not positive semidefinite for all sufficiently small (2,2)-fugacity x; no "
    "explicit x_0; ...' is kept as prescribed.  'No explicit x_0' is to be read as 'no usable x_0': the series "
    "argument gives none.  This lab additionally certifies one explicit threshold (claim "
    "B1.E4.certified_threshold) from a crude a-priori bound on the unknown coefficients; it is of order 1e-13 or "
    "smaller and has no physical relevance.")

CORRECTIONS = [
    dict(item="E3a: 'link reflection positivity <=> c_r >= 0' and 'link reflection positivity fails for beta < 0'",
         status="WITHDRAWN as stated; replaced",
         replacement="necessity holds on the unprojected link space only; on gauge-invariant states the criterion "
                     "is the product of c_(r_l) over admissible spin networks; for U(1)/SU(2) Wilson weights with "
                     "beta < 0 positivity does NOT fail on bipartite lattices (claim B1.E3a.fixed_geometry_criterion "
                     "(c),(d); checks E3a.spin_network_product_*)"),
    dict(item="E4: 'fails in 2+1 for small x = exp(k1 - k3) (large cosmological constant)'",
         status="reworded",
         replacement="'not positive semidefinite for all sufficiently small (2,2)-fugacity x; no explicit x_0'; "
                     "small x = large k3 - k1 = 1.103 k + 0.118 lambda; on the critical surface this is the "
                     "large-k0 decoupled phase; extended phase and critical line open; T^2 >= 0 unaffected"),
    dict(item="E4: nine-state block (two negative directions), builder grade REFUTED_OR_OBSTRUCTION, unreceipted",
         status="reproduced inside --full, regraded",
         replacement="'at least two negative directions on H^(10)' is now a hard exact check on a doubly "
                     "enumerated five-state block (claim B1.E4.two_negative_directions, full mode only); the "
                     "nine-state pivot table is graded NUMERICAL because 30 of its 45 pairs are enumerated by one "
                     "program only at N22 = 8 (claim B1.E4.nine_state_block); OPEN in quick/standard receipts"),
    dict(item="E4: 'x^23 coefficient independent of N22 = 8 counts, verified by random perturbation'",
         status="check replaced",
         replacement="the perturbation was appended above the cap and could not test the statement; replaced by "
                     "symbolic unknowns for all higher orders (E4.symbolic_minors_unknown_orders) and a rerun "
                     "with the counts truncated at N22 <= 7 (E4.cap7_rerun_same_leading_data)"),
    dict(item="E2: 'H = -L d^2/dL^2 + Lambda L is Ambjorn-Loll eq. (54)'", status="citation corrected",
         replacement="attributed to eq. (49), consistent with eq. (56); eq. (54) is not legible in the arXiv "
                     "page image and appears to lack the factors L"),
    dict(item="E2.exact.boundedness (a test that could not fail)", status="check replaced",
         replacement="E2.exact.schur_test_identity (exact), E2.exact.unbounded_above_one_half (exact), "
                     "E2.numerical.norm_at_critical_coupling"),
    dict(item="THEOREM grades on cross-check gates and on records without a machine check", status="removed",
         replacement="checks carry no grade; gates have kind 'gate'; grades live only in the claims registry; "
                     "proofs are in the module docstring"),
    dict(item="E5.obstruction.c2_manifold_limit (REFUTED_OR_OBSTRUCTION, unscoped)", status="scoped",
         replacement="obstruction claimed only for 1+1 causal maps (Curien-Hutchcroft-Nachmias) and Euclidean 2D "
                     "(Brownian map, citations not read); 2+1 and 3+1 moved to open statements"),
    dict(item="one receipt file for all modes; static summary text", status="fixed",
         replacement="one receipt per mode; claims are regraded OPEN automatically when their checks are missing "
                     "or failed; statement texts take their numbers from the run"),
]


# Points on which the repair disagrees with the verifier's report (item, position, evidence).
DISPUTES = []


def _get(d, path, default=None):
    for k in path:
        if isinstance(d, dict) and k in d:
            d = d[k]
        elif isinstance(d, dict) and str(k) in d:
            d = d[str(k)]
        else:
            return default
    return d


def build_claims(R, S, mode):
    """The graded registry.  S = jsonable sections.  A claim keeps its declared grade only if every check
    it rests on was executed in this run and passed; otherwise it is regraded OPEN with the reason."""
    na = "(not computed in this run)"
    claims = []

    def claim(cid, grade, statement, scope, evidence, checks=(), lit=(), optional=()):
        missing = [c for c in checks if R.status(c) == "missing"]
        failed = [c for c in checks if R.status(c) is False]
        missing_lit = [k for k in lit if k not in R.literature]
        opt_failed = [c for c in optional if R.status(c) is False]
        if failed or opt_failed:
            final, status = "OPEN", "NOT ESTABLISHED: check(s) failed in this run: %s" % ", ".join(failed + opt_failed)
        elif missing or missing_lit:
            final, status = "OPEN", ("not established in this run (mode %s): not executed: %s"
                                     % (mode, ", ".join(missing + missing_lit)))
        elif grade == "OPEN":
            final, status = "OPEN", "open"
        elif grade == "LITERATURE":
            final, status = grade, "quoted from the named sources, not recomputed"
        elif not checks:
            final, status = grade, "rests on the quoted literature only; nothing computed"
        else:
            final, status = grade, "all listed checks executed and passed in this run"
        keys = list(checks) + [c for c in optional if R.status(c) != "missing"] + ["literature." + k for k in lit]
        claims.append(dict(id=cid, statement=statement, grade=final, scope=scope, evidence=evidence,
                           receipt_keys=keys, declared_grade=grade, status=status))

    # ------------------------------------------------------------------ E1
    lmax = _get(S, ["E1", "enumeration", "lmax"], na)
    Lx = _get(S, ["E1", "ldl", "L"], na)
    claim("B1.E1.enumeration", "THEOREM",
          "1+1 strip between circles of lengths l1, l2 = cyclic word of l1 up- and l2 down-triangles.  Labelled "
          "strips number l1*l2*C(l1+l2,l1)/(l1+l2); strips with a marked entrance number C(l1+l2-1,l1-1) "
          "(coefficients of the Ambjorn-Loll generating function g^2xy/((1-gx)(1-gx-gy))); K(l1,l2) = "
          "C(l1+l2,l1)/(l1+l2) is the 1/|Aut|-weighted count of necklaces, NOT a number of necklaces (K(2,2) = 3/2 "
          "from 2 necklaces).  The marked matrix composes as a plain matrix product and acts as a weighted "
          "composition operator.",
          "1+1 dimensions, circle slices (inputs).  Proof [P1] for all l1, l2 >= 1; brute force for l1, l2 <= %s." % lmax,
          "Proof [P1] (free cyclic action, orbit counting).  Exhaustive enumeration over all cyclic (type,label) "
          "sequences with exact integer/Fraction equality; exact series of the generating function (order g^9) "
          "and of the two-step kernel (order g^10).",
          checks=["E1.enum.labelled_count", "E1.enum.marked_count", "E1.enum.unmarked_symmetry_weight",
                  "E1.enum.runs_refinement", "E1.genfun.AL17", "E1.composition.AL18"])
    claim("B1.E1.positivity", "THEOREM",
          "K = P diag(1/k) P^T with P(l,k) = C(l-1,k-1) unit lower triangular: the exact LDL^T pivots are 1/k and "
          "det K_L = 1/L!.  Equivalently K(i,j) = (i+j-1)!/(i! j!) = int_0^inf (t^i/i!)(t^j/j!) e^-t dt/t is a Gram "
          "matrix.  Hence the one-step 1+1 transfer matrix T = diag(g^l) K diag(g^l) is strictly positive on "
          "finite-support sequences for every real g != 0 (link reflection positivity; H = -log T exists, not only "
          "T^2 >= 0).  Positivity needs no condition on g; g < 1/2 is needed only for boundedness.  NOT new as a "
          "statement: Ambjorn-Jurkiewicz-Loll hep-th/0105267 App. 2 eq. (90)-(92) prove link reflection positivity "
          "in d = 2 by this rank-one decomposition; the exact pivots/determinant and the Gamma-integral form are "
          "the additions here.",
          "1+1 dimensions (input).  Proof [P2] for every truncation L; machine check for L = %s." % Lx,
          "Proof [P2] (Gram representation; Vandermonde identity).  Generic exact Fraction elimination (nothing "
          "assumed) gives pivots exactly 1/k, the Pascal factor and det = 1/L!; with g = 2/5 pivots g^(2k)/k.",
          checks=["E1.gram.gamma_integral", "E1.ldl.exact_pivots", "E1.ldl.pascal_factor", "E1.ldl.det",
                  "E1.ldl.with_g", "E1.schur.vandermonde"])
    claim("B1.E1.marked_kernel", "THEOREM",
          "The marked kernel M = diag(l) K_g is not symmetric; it satisfies M(l1,l2)/l1 = M(l2,l1)/l2, i.e. it is "
          "self-adjoint and positive on l^2(N, weight 1/l), the space of unmarked loop states with <l|l'> = "
          "delta/l.  The self-adjoint transfer matrix on plain l^2 is S = D^(1/2) K_g D^(1/2), same spectrum.",
          "1+1 dimensions (input).", "Proof [P3]; exact rational check for l <= 30.",
          checks=["E1.marked.detailed_balance"])
    ff = _get(S, ["E1", "float_failure"], [])
    first_neg = next((r["L"] for r in ff if r["float64_min_eig"] < 0), None)
    claim("B1.E1.float_failure", "NUMERICAL",
          "Double precision cannot audit this positivity: float64 eigvalsh of K_L returns a negative smallest "
          "eigenvalue from L = %s on (table for L = %s in the receipt, with the true smallest eigenvalue from "
          "multiprecision), while the exact pivots are 1/k." % (first_neg, [r["L"] for r in ff]),
          "LAPACK- and platform-dependent demonstration; soft check.",
          "Table sections.E1.float_failure; true smallest eigenvalue from mpmath at 3.2 L + 40 digits.",
          checks=["E1.float.spurious_negative"])
    # ------------------------------------------------------------------ E2
    claim("B1.E2.exact_spectrum", "THEOREM",
          "For g < 1/2 the non-zero spectrum of T is { F^(2(n+1)) : n >= 0 }, F = (1 - sqrt(1-4g^2))/(2g), all "
          "simple, 0 only as accumulation point (T is injective); ||T|| = F^2 < 1; H = -log T has the exactly "
          "equidistant spectrum E_n = 2(n+1) arccosh(1/(2g)) at every g; Tr T = (1/sqrt(1-4g^2) - 1)/2 and "
          "Tr T^2 = F^4/(1-F^4).  At g = 1/2 T is bounded with norm exactly 1 (Schur test with the positive vector "
          "sqrt(l)); for g > 1/2 it is unbounded.  Critical point g_c = 1/2 (lambda_c = ln 2); F^2 -> 1 and the gap "
          "-> 0 like 2 sqrt(2(1-2g)).",
          "1+1 dimensions (input).  All g in (0, 1/2), g = 1/2, g > 1/2 as stated.  The spectral type at g = 1/2 is "
          "not analysed.",
          "Proof [P4] (weighted composition operator, Koenigs linearisation at the attracting fixed point; "
          "completeness from positivity + trace exhaustion; Schur test at g = 1/2).  Machine checks: symbolic "
          "eigenfunction residuals n <= 4, exact trace series to g^40 and the algebraic identity, exact second "
          "moment to g^80, exact Schur-test identities, exact divergence of the diagonal.  Probably known "
          "(Di Francesco-Guitter-Kristjansen hep-th/9907084, abstract only verified); derived independently.",
          checks=["E2.exact.eigenfunctions", "E2.exact.trace_completeness", "E2.exact.second_moment",
                  "E2.exact.schur_test_identity", "E2.exact.unbounded_above_one_half"])
    mpt = _get(S, ["E2", "mp_spectrum"], [])
    sc = _get(S, ["E2", "scaling", "rows"], [])
    claim("B1.E2.numerics", "NUMERICAL",
          "Truncated transfer matrices reproduce the exact spectrum inside rigorous truncation bounds: relative "
          "deviation of the top eigenvalue %s (L = %s, multiprecision); truncated eigenvalues increase monotonically "
          "in L (interlacing).  With g = (1/2)(1 - Lambda a^2/2): E_n/a -> 2 sqrt(Lambda)(n+1) with leading "
          "correction (5 Lambda/24) a^2 = 0.2083 a^2 (measured coefficient %s at a = %s).  At g = 1/2 the top "
          "eigenvalue of T_L stays below 1 and increases with L."
          % ("; ".join("g = %s: %s" % (r["g"], r.get("rel_dev_top")) for r in mpt) or na,
             (mpt[0]["L"] if mpt else na),
             ", ".join("%.4f" % r["coeff_a2"] for r in sc) or na, ", ".join(str(r["a"]) for r in sc) or na),
          "1+1 dimensions (input).  Truncation L and working precision stated per row in sections.E2; float64 for "
          "the scaling rows.",
          "Error control: Cauchy interlacing + Weyl bound with the exact tail of the trace, and a sharp bound for "
          "n = 0 from the explicit ground state sqrt(l) F^(l-1).  A smallest truncated eigenvalue below the working "
          "precision is reported as unresolved (its sign carries no information).",
          checks=["E2.numerical.mp_spectrum", "E2.numerical.convergence_in_L", "E2.numerical.scaling_to_continuum",
                  "E2.numerical.norm_at_critical_coupling"])
    claim("B1.E2.continuum_hamiltonian", "THEOREM",
          "H = -L d^2/dL^2 + Lambda L (marked loops, symmetric w.r.t. dL/L) has the eigenfunctions "
          "L e^(-sqrt(Lambda) L) L_n^(1)(2 sqrt(Lambda) L) with eigenvalues 2 sqrt(Lambda)(n+1); "
          "H_u = -L d^2/dL^2 - 2 d/dL + Lambda L (unmarked, measure L dL) has the same eigenvalues.  With "
          "L = phi^2/2 this is the Calogero form -(1/2)d^2/dphi^2 + (Lambda/2)phi^2 + (3/8)/phi^2.  The other natural "
          "ordering -d/dL L d/dL + Lambda L gives -1/8 and spectrum sqrt(Lambda)(2n+1).  The exact lattice ratio "
          "E_1/E_0 = 2 (claim B1.E2.exact_spectrum) matches the first ordering and not the second.",
          "1+1 dimensions (input).  Statement about the listed differential operators; the identification with the "
          "lattice is through the spectrum E_n/a -> 2 sqrt(Lambda)(n+1) only.",
          "sympy: eigen-equation reduced to the Laguerre equation t y'' + (2 - t) y' + n y = 0 for symbolic n and a "
          "generic function y; explicit residuals for n <= 4; both Calogero transformations symbolically.",
          checks=["E2.exact.continuum_hamiltonian"])
    claim("B1.E2.literature", "LITERATURE",
          "Ambjorn-Loll hep-th/9805108: one-step propagator (eq. (17)), composition law with weight l (eq. (18)), "
          "g = (1/2) exp(-Lambda a^2) redefined to (1/2)(1 - Lambda a^2/2) (eq. (38)), g_c = 1/2, continuum "
          "Hamiltonian from eq. (49), consistent with eq. (56).  The builder's attribution to 'eq. (54)' is "
          "corrected: eq. (54) is printed as -d^2/dL^2 + Lambda, without the factors L.  The attribution of the Calogero form to Di Francesco-Guitter-Kristjansen hep-th/9907084 is "
          "UNVERIFIED (abstract only).",
          "Quotations; not recomputed (the operators themselves are re-derived in B1.E2.continuum_hamiltonian).",
          "Read by the builder (PDF pages 5-16), by the verifier (pages 6-13) and again in the repair session "
          "(pages 6-13).",
          lit=["E2.literature.ambjorn_loll", "E2.literature.calogero_attribution"])
    # ------------------------------------------------------------------ E3a
    claim("B1.E3a.fixed_geometry_criterion", "THEOREM",
          "G compact, k a real class function with k(U^-1) = conj k(U), c_r = (1/d_r) int k conj(chi_r).  "
          "(a) Kernel: the convolution operator K is positive semidefinite on L^2(G) iff all c_r >= 0.  "
          "(b) Fixed PRODUCT lattice (same spatial graph on every slice), temporal gauge: all c_r >= 0 is "
          "SUFFICIENT for link reflection positivity of the one-slab kernel; it is necessary on the unprojected "
          "link space only.  (c) On gauge-invariant states the exact criterion is: prod over the links of c_(r_l) "
          ">= 0 for every admissible spin-network labelling.  (d) U(1)/SU(2) Wilson weight with beta < 0: "
          "c_r(-beta) = eps(r) c_r(beta) with eps the central character, admissible labellings carry an "
          "edge-disjoint union of cycles of eps = -1 links, so on a BIPARTITE spatial lattice link reflection "
          "positivity does NOT fail on gauge-invariant states; it fails iff the spatial graph has an odd cycle "
          "(e.g. triangulated slices).  (e) Wilson weights exp(beta Re chi_rho) with beta >= 0 and heat-kernel "
          "weights have c_r >= 0 (tensor powers; exp(-t C_2)).  Necessary for (a): |k(U)| <= k(1).",
          "Fixed geometry (input: product lattice; gauge group and weight chosen by hand).  (a)-(e) for all compact "
          "G as stated; machine checks only for S_3 (exact) and U(1), SU(2) (numerical).",
          "Proof [P5], using the Peter-Weyl theorem and Schur orthogonality (cited standard theorems, not "
          "machine-checked).  Exact checks for S_3: spectrum of the convolution operator; closed loops of 2, 3, 4 "
          "links; theta graph (projector onto gauge-invariant states by brute force).  Numerical: U(1) loop states "
          "by full quadrature, SU(2) central parity of the coefficients.",
          checks=["E3a.kernel_criterion_S3", "E3a.spin_network_product_S3_loops", "E3a.spin_network_product_S3_theta",
                  "E3a.spin_network_product_U1_loops"])
    claim("B1.E3a.wilson_closed_forms", "NUMERICAL",
          "U(1): c_n = I_n(beta) > 0; SU(2), weight exp(beta tr W): c_j = I_(2j+1)(2 beta)/beta > 0, for "
          "beta = 0.5, 1, 2, 5 and n, 2j <= 6: closed forms agree with direct quadrature and with the manifestly "
          "non-negative tensor-power series to 1e-22.",
          "beta in {0.5, 1, 2, 5}; n, 2j <= 6; 30-digit arithmetic.", "mpmath quadrature at 30 digits.",
          checks=["E3a.wilson_coefficients_U1_SU2"])
    su3neg = _get(S, ["E3", "su3", "negative_beta_minus3_negative_irreps"], na)
    claim("B1.E3a.su3", "NUMERICAL",
          "SU(3) Wilson weight: all c_(p,q), p, q <= 3, are positive at beta = 1 and 3; at beta = -3 the "
          "coefficients of (p,q) in %s are negative.  SU(3) has no central element acting as -1, so this negativity "
          "is physical even on bipartite lattices (three fundamental links meeting in the epsilon tensor; compare "
          "the exact S_3 theta-graph check)." % (su3neg,),
          "beta in {1, 3, -3}; p, q <= 3; double precision.",
          "Weyl-integration-formula quadrature on a 96 x 96 torus grid against the tensor-power (Pieri) series, "
          "agreement < 1e-11; normalisation to 1e-12.",
          checks=["E3a.wilson_coefficients_SU3"])
    claim("B1.E3a.failures", "REFUTED_OR_OBSTRUCTION",
          "(i) 'Any positive loop weight that decreases with holonomy is reflection positive' is FALSE: "
          "w = 3 + chi_1/2 - chi_1/5 on SU(2) is positive and strictly monotone in tr W, yet c_1 = -1/15 < 0; the "
          "negative direction is physical (spin-1 theta networks with an odd number of links exist on square and "
          "cubic lattices).  (ii) For beta < 0 the one-link Wilson kernel of U(1) and SU(2) is not positive "
          "semidefinite on L^2(G) (exact witness k(1) - k(-1) = 2 sinh(2 beta) < 0; one-link forms I_1(beta)/2 and "
          "I_2(2 beta)/beta negative at beta = -1), and link reflection positivity then fails on gauge-invariant "
          "states exactly when the spatial graph has an odd cycle.  WITHDRAWN from the first version of this lab: "
          "'link reflection positivity fails for beta < 0' on an arbitrary fixed lattice; for bipartite "
          "(hypercubic) lattices that statement is false on gauge-invariant states.",
          "Fixed geometry (input); SU(2), U(1); statement (ii) is about the unprojected link space except where "
          "stated.",
          "Exact polynomial facts and quadrature for the counterexample; exact symbolic witness; direct quadrature "
          "without Peter-Weyl input; seeded Haar-random Gram matrices; U(1) loop states of 3 and 4 links.",
          checks=["E3a.fail.monotone_not_PD", "E3a.kernel_indefinite_beta_negative",
                  "E3a.kernel_negative_norm_one_link", "E3a.spin_network_product_U1_loops"])
    ms = _get(S, ["E3", "mixed_action_scan"], {})
    claim("B1.E3a.mixed_action_scan", "NUMERICAL",
          "SU(2) mixed fundamental-adjoint action, beta_f in [0,4], beta_a in [-4,4] on a grid of %s points "
          "(2j <= %s): no negative coefficient for beta_a >= 0; every grid point with beta_a <= -0.5 has a negative "
          "character coefficient, i.e. the one-link kernel is indefinite there.  Whether that is a failure on "
          "gauge-invariant states depends on the lattice (product criterion); it is where the negative coefficient "
          "sits at integer spin and the lattice carries an odd theta network of that spin."
          % (len(ms.get("rows", [])) or na, ms.get("twoj_max", na)),
          "Grid step and spin cutoff as stated; sign resolved above 1e-11; boundary between beta_a = -0.5 and 0 not "
          "located.", "Gauss-Legendre quadrature (400 nodes), whole scan in sections.E3.mixed_action_scan.",
          checks=["E3a.mixed_action_scan"])
    claim("B1.E3a.literature", "LITERATURE",
          "Positivity of the Wilson transfer matrix on a fixed lattice: Osterwalder-Seiler, Ann. Phys. 110 (1978) "
          "440; Luescher 1977.  Improved actions lose a positive transfer matrix: Luescher-Weisz 1984 (recalled, NOT "
          "verified).", "Citations only; none of these papers was read.",
          "Bibliographic data of Osterwalder-Seiler and the title of Luescher's paper confirmed by the builder's web "
          "search.", lit=["E3a.literature"])
    # ------------------------------------------------------------------ E3b
    si = _get(S, ["E3", "strip_integration"], {})
    claim("B1.E3b.per_triangle_model", "THEOREM",
          "Dynamical 1+1 geometry, links on all edges, real class weight w = sum d_r c_r chi_r per triangle: "
          "integrating the time-like links of a strip gives sum_r c_r^(l1+l2) chi_r(H_lower) conj chi_r(H_upper).  On "
          "H = (+)_r l^2(N,1/l) (x) C chi_r the dressed transfer matrix is T = (+)_r (g c_r)^(l1+l2) K(l1,l2); it is "
          "positive semidefinite for EVERY real class weight and strictly positive iff no c_r vanishes; sector "
          "spectra F(g|c_r|)^(2(n+1)); for w >= 0 the critical point is g c_0 = 1/2.",
          "1+1 dimensions (input); compact gauge group (input).  Proof [P6] for any compact G; exact machine check "
          "for G = S_3 (%s strips with up to %s triangles)." % (si.get("cases", na), si.get("max_triangles", na)),
          "Proof [P6] (gluing by character orthogonality; congruence of the positive kernel K).  Exact brute force "
          "over all link configurations for S_3 including weights with negative coefficients; exact LDL^T of the "
          "dressed blocks in a non-diagonal (conjugacy-class) basis.",
          checks=["E3b.strip_integration_lemma", "E3b.dressed_T_per_triangle"])
    claim("B1.E3b.su2_numerics", "NUMERICAL",
          "SU(2), Wilson weight: the gluing identity int w(XU) w(U^-1 Y) dU = sum_j d_j c_j^2 chi_j(XY) holds to "
          "relative 1e-9 (Gauss quadrature on S^3), and the LDL^T pivots of the dressed sectors equal "
          "(g c~_j)^(2k)/k > 0 to 1e-15 (40-digit arithmetic).",
          "beta = 0.7 resp. 1.3, g = 0.35; 2j <= J, l <= L as in sections.E3.", "Quadrature / multiprecision.",
          checks=["E3b.su2_gluing_identity", "E3b.dressed_T_SU2_wilson"])
    claim("B1.E3b.brief_criterion_refuted", "REFUTED_OR_OBSTRUCTION",
          "The brief's expected criterion 'dressed 1+1 transfer matrix positive iff all c_r > 0' is false for the "
          "per-triangle model: (g c_r)^(l1+l2) factorises for either sign; a negative c_r is removed by the "
          "slice-local unitary |l> -> (-1)^l |l> (each triangle has exactly one space-like link).  There positivity "
          "comes from the geometry kernel K, Peter-Weyl and reality of the weight, not from the sign of the loop "
          "burden.",
          "1+1 dimensions, per-triangle model (inputs).",
          "Exact counterexamples: the S_3 weights %s have a negative character coefficient and exactly positive "
          "definite dressed blocks."
          % ("; ".join("%s (coefficients %s)" % (b_["weight"], b_["coefficients"])
                       for b_ in _get(S, ["E3", "dressed_blocks_S3"], [])
                       if any(str(v).startswith("-") for v in b_["coefficients"].values())) or na),
          checks=["E3b.refuted_iff_positive_coefficients", "E3b.dressed_T_per_triangle"])
    claim("B1.E3b.causal_link_model", "THEOREM",
          "Program-native reading (transports only on causal = time-like links, one weight w_D = sum d_r b_r chi_r "
          "per causal diamond = per space-like edge).  DEFINITION: the dressed transfer matrix of sector r is "
          "M_r = D K_g B_r (D = diag(l), B_r = diag(b_r^l)), fixed by the sector trace formula Z_T = sum_r Tr[M_r^T]; "
          "for b_r >= 0 its symmetrised form is (D B_r)^(1/2) K_g (D B_r)^(1/2).  The dressed transfer matrix is "
          "positive semidefinite iff all b_r >= 0, i.e. iff the diamond weight is a positive-definite class "
          "function (Wilson family: beta >= 0).  For b_r < 0 the spectrum ((1-s)/(1+s))^(n+1), s = sqrt(1-4 g^2 b_r), "
          "alternates in sign.  The per-triangle model is the special case b_r = c_r^2.",
          "1+1 dimensions (input); the transfer matrix is defined only through the sector trace formula; a diamond "
          "spans two strips.",
          "Proof [P6].  Exact brute force (S_3) of the diamond model on time-periodic stacks; exact inertia of "
          "K (D B) K; multiprecision spectrum of the non-symmetric truncation against the closed form.",
          checks=["E3b.diamond_model_factorisation", "E3b.diamond_model_positivity"])
    claim("B1.E3b.literature", "LITERATURE",
          "2d CDT coupled to gauge fields is exactly solvable: Ambjorn-Ipsen arXiv:1305.3148 (title and abstract "
          "only; their formulas were not compared).", "Citation only.", "Title/abstract confirmed by the builder.",
          lit=["E3b.literature_2d_cdt_gauge"])
    # ------------------------------------------------------------------ E4
    claim("B1.E4.literature", "LITERATURE",
          "Ambjorn-Jurkiewicz-Loll hep-th/0105267: in d = 3, 4 T is symmetric and bounded and SITE reflection "
          "positivity is proven (so T^2 >= 0 and h = -(1/2a) log T^2); LINK reflection positivity is proven only in "
          "d = 2 (App. 2); they write that it is 'perfectly possible' that T_N itself is not positive for d = 3, 4 "
          "and retract (footnote 7) an earlier claim of one-step positivity.  Ambjorn-Jurkiewicz-Loll "
          "hep-th/0011276: S_E = (k0/4) N22 + (k3 - k0/4) N3 - 2 k0 T, i.e. x = exp(-k3) in the (k0, k3) convention; "
          "first-order transition at k0 about 6.64, beyond which only a minimal number of (2,2)-tetrahedra is "
          "present and the model 'can be viewed as a product of uncoupled 2d gravity models'.",
          "Quotations; not recomputed.  No literature search result is claimed as evidence of novelty.",
          "hep-th/0105267 read by the builder, by the verifier and again in the repair session (pages 14-20, "
          "26-27, 36-37); hep-th/0011276 by the verifier and in the repair session (pages 5-10, 13-16).",
          lit=["E4.literature.AJL_transfer_matrix", "E4.literature.AJL_2plus1_phase_structure"])
    b2 = _get(S, ["E4", "block_2x2_complete"], {})
    val = _get(S, ["E4", "validation", "gates"], {})
    acap = _get(S, ["E4", "counts_capped", "double_enumerated_up_to"], na)
    claim("B1.E4.five_vertex_block_positive", "THEOREM",
          "2+1, S^2 slices, simplicial-manifold sandwiches, weight x^N22: complete enumeration for the states with "
          "<= 5 vertices gives %s labelled sandwiches; the determinant of the 2x2 block is a polynomial with only "
          "non-negative coefficients and lowest term %s x^%s, so this block (the full T on H^(6)) is positive "
          "definite for every x > 0.  This proves nothing beyond that block."
          % (", ".join("%s: %s" % kv for kv in b2.get("totals", {}).items()) or na,
             b2.get("det_lowest_coefficient", na), b2.get("det_lowest_power", na)),
          "2+1 dimensions, S^2 slices, AJL ensemble (inputs).  Computer-assisted: exact given the exhaustive "
          "enumeration.  Complete polynomials reproduced by BOTH C enumerators in this run: %s; the remaining "
          "ones come from the first enumerator, with the second covering them up to N22 <= %s.  The Python "
          "enumeration covers tet-tet completely."
          % (["-".join(v) for v in b2.get("complete_polynomials_from_both_enumerators", [])] or "(none)", acap),
          "Exact integer polynomials; coefficient signs and a Sturm count.  State space completeness by brute force "
          "over all triangle subsets.  (The verifier's own enumerator reproduced all three complete polynomials; "
          "that run is in the verifier's report, not in this receipt.)",
          checks=["E4.state_space_complete", "E4.block_2x2_positive_all_x",
                  "E4.gate.prune_levels_0_1_2_agree_tet_tet_complete", "E4.gate.complete_reduced_equals_unreduced_tet_tet",
                  "E4.gate.time_reversal_complete_tet_bip", "E4.gate.second_enumerator_agrees_all_pairs"],
          optional=["E4.gate.second_enumerator_agrees_complete_polynomials"])
    sa = _get(S, ["E4", "series_analysis"], {})
    claim("B1.E4.leading_structure", "THEOREM",
          "For the four triangulations with <= 6 vertices every sandwich has N22 >= 4 and X(g,g';x) = "
          "x^4[(m + x n)(m + x n)^T + x^2 Y + O(x^3)] with m = %s = 6 x (number of 3-cycles of the 1-skeleton), "
          "n = %s; the second-order form on m-perp is positive semidefinite of rank 2 with an exact zero eigenvalue "
          "(leading minors %s).  Every 3-state sub-block is positive definite for small x."
          % (sa.get("m", na), sa.get("n", na), sa.get("W_leading_principal_minors", na)),
          "2+1, AJL ensemble (inputs); these four states only.  The '6 x #3-cycles' rule is an observation for the "
          "states examined, not a general theorem.",
          "Exact integer identities on the enumerated counts (two independent enumerators up to N22 <= %s)." % acap,
          checks=["E4.leading_order_structure", "E4.leading_coefficient_counts_3_cycles",
                  "E4.three_state_blocks_small_x", "E4.gate.second_enumerator_agrees_all_pairs"])
    hd = _get(S, ["E4", "headline"], {})
    ev = _get(S, ["E4", "series_analysis", "explicit_vector"], {})
    conv = _get(S, ["E4", "conventions"], {})
    thr = _get(S, ["E4", "certified_threshold"], {})
    dser = hd.get("det_series_known_coefficients") or []
    lpiv = hd.get("last_pivot_series_known_coefficients") or []
    claim("B1.E4.link_RP_fails_small_x", "REFUTED_OR_OBSTRUCTION",
          "The one-step transfer matrix of 2+1 CDT is not positive semidefinite for all sufficiently small "
          "(2,2)-fugacity x; no explicit x_0; the status in the extended phase and on the critical line is open; "
          "two-step (site) reflection positivity T^2 >= 0 is unaffected.  DETAILS: on the complete space H^(8) "
          "(4 states: tetrahedron boundary, triangular bipyramid, octahedron, stacked bipyramid) "
          "det X(x) = %s x^23 %s+ ..., the lowest coefficients of all 15 principal minors are independent of every "
          "coefficient of x^8 and higher (kept symbolic) and have the signs + (size <= 3), - (size 4): exactly one "
          "negative eigenvalue for all sufficiently small x > 0; last pivot %s.  X is a principal block of the "
          "matrix of T on every H^(N), N >= 8.  Witness: v(x) = %s + x %s has v^T X v = %s x^7 + O(x^8).  "
          "'No explicit x_0' means: the series argument yields none and none of physical relevance is known; the "
          "only explicit threshold certified here is the astronomically small one of claim "
          "B1.E4.certified_threshold.  x = exp(k1 - k3); small x means large k3 - k1 = %s k + %s lambda "
          "(equilateral Euclidean action); on the critical surface that is the large-k0 phase of decoupled slices, "
          "not the extended phase."
          % (hd.get("det_leading_coefficient", na),
             ("%s x^24 " % ("%+d" % dser[1] if isinstance(dser[1], int) else dser[1])) if len(dser) > 1 else "",
             (" ".join("%s x^%d" % (c, 7 + i) for i, c in enumerate(lpiv)) + " + ...") if lpiv else na,
             ev.get("constant_part", na), ev.get("linear_part", na),
             _get(ev, ["quadratic_form_coefficients", "7"], na),
             conv.get("k3_minus_k1_coefficient_of_k", na), conv.get("k3_minus_k1_coefficient_of_lambda", na)),
          "2+1 dimensions, S^2 slices, AJL ensemble and measure (inputs).  Asymptotic statement x -> 0+.  "
          "Computer-assisted exact: rests on the exhaustive enumeration of all sandwiches with N22 <= 7 between "
          "the four states (two independent C enumerators agree in this run on all ten pairs up to N22 <= %s)." % acap,
          "Proof [P7](b).  Hard exact checks: symbolic principal minors with unknown higher orders; truncated-series "
          "pivots in all 24 orders; rerun with counts truncated at N22 <= 7 (when more are available); explicit "
          "integer witness.  Enumeration gates: three pruning levels, time reversal, relabelling, symmetry reduction, "
          "second C enumerator (verifier's algorithm, ported) on all pairs, pure-Python enumeration on a subset.  "
          "Independently reproduced by the verifier before this repair (own code, all ten pairs to N22 <= 8).",
          checks=["E4.state_space_complete", "E4.symbolic_minors_unknown_orders", "E4.series_pivots_all_orders",
                  "E4.witness_vector", "E4.link_reflection_positivity_fails_small_x",
                  "E4.gate.second_enumerator_agrees_all_pairs", "E4.gate.second_enumerator_plain_mode_agrees",
                  "E4.gate.prune_levels_0_1_2_agree_tet_tet_complete",
                  "E4.gate.edge_link_pruning_only_equals_full_pruning_all_ordered_pairs",
                  "E4.gate.time_reversal_symmetry_all_pairs", "E4.gate.relabelling_invariance",
                  "E4.gate.independent_python_enumeration_agrees",
                  "E4.gate.midsection_is_a_sphere_and_timelike_link_count_identity"],
          optional=["E4.cap7_rerun_same_leading_data", "E4.gate.unreduced_edge_link_pruning_equals_reduced_full_pruning"])
    claim("B1.E4.certified_threshold", "REFUTED_OR_OBSTRUCTION",
          "Explicit but physically irrelevant threshold: for EVERY 0 < x <= x0 = %s the one-step transfer matrix of "
          "2+1 CDT is not positive semidefinite on H^(N), N >= 8.  Obtained from the witness vector and the crude "
          "a-priori bound #sandwiches(k) <= n2^(2 n1 - 4) n1^(2 n2 - 4) C((3 n1 - 6)(3 n2 - 6), k) on every unknown "
          "coefficient; x0 is the largest power of ten in a fixed scan for which the exact bound is negative.  It "
          "says nothing about larger x." % thr.get("x0", na),
          "2+1, AJL ensemble (inputs).  Uses only the counts with N22 <= %s (two independent enumerators)."
          % thr.get("truncation_used", na),
          "Proof [P7](d); exact rational arithmetic.",
          checks=["E4.certified_threshold", "E4.witness_vector", "E4.gate.second_enumerator_agrees_all_pairs",
                  "E4.state_space_complete"])
    ex = _get(S, ["E4", "explicit_x", "rows"], [])
    claim("B1.E4.truncated_numerics", "NUMERICAL",
          "Block truncated at N22 <= %s, evaluated at explicit x (number of negative eigenvalues of the TRUNCATED "
          "block, exact): %s.  Certified statements about the TRUE block exist only at x = %s.  Elsewhere the "
          "truncation error is not controlled: the unknown coefficients are non-negative counts, which bounds the "
          "entries from below but not the eigenvalues.  Relative change of the most negative eigenvalue between "
          "the last two truncation orders: %s; where this is of order one, or where the inertia changes with x or "
          "with the truncation order, the series has stopped being informative and the numbers are NOT evidence "
          "about the true matrix.  Relative size of the negative eigenvalue at the smallest x: "
          "lambda_min/lambda_max = %s x^3 (labelled-count form X; in an orthonormal basis the ratio changes by "
          "factors of order one)."
          % (_get(S, ["E4", "explicit_x", "truncation"], na),
             "; ".join("x = %s: %s" % (r["x"], r["negative_eigenvalues_exact"]) for r in ex) or na,
             ", ".join(r["x"] for r in ex if r["certified_negative_direction_of_true_block"]) or "(none)",
             "; ".join("x = %s: %s" % (r["x"], r["relative_change_of_smallest_between_truncations"]) for r in ex
                       if r["relative_change_of_smallest_between_truncations"] is not None) or "(only one order available)",
             (ex[0]["smallest_over_largest_over_x3"] if ex else na)),
          "2+1, AJL ensemble (inputs).  Truncation order and x values as listed; any counts above N22 = %s come "
          "from the first enumerator only." % acap,
          "Exact rational inertia; multiprecision eigenvalues; exact certification test against the a-priori bound.",
          checks=["E4.explicit_x_truncated_block"])
    fb = _get(S, ["E4", "five_state_block"], {})
    claim("B1.E4.two_negative_directions", "REFUTED_OR_OBSTRUCTION",
          "For all sufficiently small x > 0 (no explicit x_0) the one-step transfer matrix of 2+1 CDT has at least "
          "TWO negative directions on every H^(N), N >= 10: the principal block on the five states (%s) has series "
          "pivots %s, and the lowest coefficients of its nested leading minors are independent of all higher-order "
          "coefficients (kept symbolic) with signs (+,+,+,-,+).  The failure of one-step positivity is not confined "
          "to a single direction."
          % (", ".join(fb.get("states", [])) or na,
             ", ".join("%s x^%s" % (p["leading_coefficient"], p["valuation"]) for p in fb.get("pivots", [])) or na),
          "2+1, AJL ensemble (inputs).  Asymptotic x -> 0+.  Computer-assisted exact: all 15 pairs of the block "
          "enumerated to N22 <= %s by two independent C enumerators.  Full mode only.  Which 7-vertex state to "
          "include was chosen after inspecting an offline run (declared; it affects cost, not validity)."
          % fb.get("counts_up_to_N22", na),
          "Proof [P7](c).  Jacobi's signature rule on the block, Cauchy interlacing for the larger spaces.  "
          "Completeness of the 7-vertex state list by vertex insertion from the brute-force 6-vertex census, "
          "cross-checked against the flip closure.",
          checks=["E4x.five_state_block_two_negative", "E4x.gate.seven_vertex_states_two_methods",
                  "E4x.gate.second_enumerator_agrees_decisive_pairs", "E4.gate.second_enumerator_agrees_all_pairs",
                  "E4.state_space_complete"])
    xb = _get(S, ["E4", "extended_block"], {})
    claim("B1.E4.nine_state_block", "NUMERICAL",
          "All 9 triangulations of S^2 with <= 7 vertices (H^(10)), counts to N22 <= %s: diagonal-pivoted series "
          "elimination gives the pivots %s; undetermined at this order: %s.  Given the counts, the principal block "
          "on the eliminated states has exactly %s negative eigenvalues for small x.  m(g) = 6 x #3-cycles holds "
          "for all nine states.  (Formerly 'B1.E4.nine_state_block_offline': unreceipted in the first version, "
          "graded OPEN by the verifier; now reproduced inside --full.)"
          % (xb.get("cap", na),
             ", ".join("%s x^%s [%s]" % (p["leading_coefficient"], p["valuation"], p["state"])
                       for p in xb.get("pivots", [])) or na,
             xb.get("undetermined_states", na),
             sum(1 for p in xb.get("pivots", []) if str(p["leading_coefficient"]).startswith("-")) if xb.get("pivots") else na),
          "2+1, AJL ensemble (inputs).  Full mode only.  Graded NUMERICAL, not THEOREM, because of the validation "
          "scope: %s.  The count 'at least two' is established independently of this table by claim "
          "B1.E4.two_negative_directions." % xb.get("validation_scope", na),
          "Exact series arithmetic with tracked truncation order; identical inertia with the opposite tie-break; "
          "second enumerator on all 35 new pairs to N22 <= 7; unreduced runs in both time orders on four pairs.  "
          "OFFLINE, NOT IN THIS RECEIPT and not used for the grade: during the repair the second enumerator was "
          "run once on all 35 new pairs to N22 <= 8 (about 3400 CPU-seconds) and agreed with the first enumerator "
          "on every pair (log: _build/repair/B1/alt_red_cap8.log).",
          checks=["E4x.nine_state_pivot_table", "E4x.gate.second_enumerator_agrees_all_new_pairs",
                  "E4x.gate.unreduced_edge_link_pruning_both_time_orders", "E4x.gate.seven_vertex_states_two_methods",
                  "E4x.leading_vector_counts_3_cycles"])
    # ------------------------------------------------------------------ E5
    claim("B1.E5.open_gap", "OPEN",
          "Open between 'reflection-positive transfer matrix at finite cutoff' and Lemma B: (i) existence of the "
          "scaling limit of the two-step semigroup (Z(a) T_N^2)^[t/2a] uniformly in N in d = 3, 4; "
          "(ii) Gromov-Hausdorff-Prokhorov tightness and identification of the limit of rescaled triangulations in "
          "2+1 and 3+1; (iii) whether T_N >= 0 in the extended phase or on the critical line in d = 3, 4 (in 2+1 it "
          "is false for sufficiently small x, but small x on the critical surface corresponds to the decoupled "
          "large-k0 phase, so the open question is explicitly the extended phase); (iv) whether sample geometries "
          "in 2+1, 3+1 have a manifold-like limit (the 1+1 degeneration is an analogy only); (v) uniform bounds "
          "||T_N|| <= exp(-a E_0); (vi) identification of the limit generator with a local Hamiltonian whose "
          "expectation-value geometry is de Sitter; (vii) M10 dressing with dynamical geometry in d >= 3.  Nothing "
          "in this part addresses 3+1.",
          "Statements of open problems; no computation.", "Precise statements under open_statements.")
    claim("B1.E5.literature", "LITERATURE",
          "Curien-Hutchcroft-Nachmias arXiv:1710.03137 (causal maps of critical finite-variance Galton-Watson "
          "trees): log Girth_r / log r -> 1 almost surely, Girth_r / r -> 0 in probability, spectral dimension 2 "
          "almost surely, and the local Gromov-Hausdorff limit of r^-1 C_infinity is the half-line (R_+,|.|).  "
          "Durhuus-Jonsson-Wheater arXiv:0908.3643: Hausdorff dimension 2 almost surely and spectral dimension <= 2 "
          "almost surely (= 2 for reduced versions).  Euclidean planar maps converge to the Brownian map (sphere, "
          "Hausdorff dimension 4): Le Gall, Miermont, Le Gall-Paulin (titles and abstracts only, NOT read).  "
          "Correction to the brief: d_S = 2 almost surely is due to Curien-Hutchcroft-Nachmias.",
          "Quotations; the extension of CHN to causal triangulations (their Sec. 5.1) was not read.",
          "CHN pages 1-4 read by the builder, 1-3 by the verifier and again in the repair session; DJW abstract "
          "only; Brownian-map papers not read.",
          lit=["E5.literature.1plus1_geometry", "E5.literature.brownian_map"])
    claim("B1.E5.obstruction_sample_geometry", "REFUTED_OR_OBSTRUCTION",
          "'The sum over causal triangulations converges to a smooth C^2 Lorentzian manifold' cannot hold as a "
          "statement about sample geometries in the only rigorously solved cases: for 1+1 causal maps the local "
          "Gromov-Hausdorff scaling limit is a half-line (Curien-Hutchcroft-Nachmias), and Euclidean 2D maps "
          "converge to the Brownian map (not a smooth surface; citations not read).  There Lemma B can only be a "
          "statement about expectation values / an effective action.  For 2+1 and 3+1 this is an inference by "
          "analogy and is listed as OPEN, not as an obstruction.",
          "1+1 causal maps (isotropic rescaling) and 2D Euclidean maps ONLY.  Literature-based; nothing computed.",
          "Rests entirely on the quoted theorems of claim B1.E5.literature.",
          lit=["E5.literature.1plus1_geometry", "E5.literature.brownian_map"])
    return claims


# ----------------------------------------------------------------------------------------------
# driver
# ----------------------------------------------------------------------------------------------
def script_sha256():
    h = hashlib.sha256()
    with open(__file__, "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def default_receipt_path(mode):
    return HERE / RECEIPT_NAMES[mode]


def run(mode="standard", workers=None, output=None):
    """Run the lab.  Returns the receipt (a dict) and writes it to `output` (default: the receipt of the
    mode, see the module docstring).  An exception inside a stage is recorded as a failed hard check and the
    partial receipt is still written; claims whose checks are missing are then graded OPEN."""
    import multiprocessing as mpc
    if mode not in MODES:
        raise ValueError("mode must be one of %s" % list(MODES))
    workers = DEFAULT_WORKERS if workers is None else int(workers)
    if workers < 1:
        raise ValueError("workers must be >= 1")
    out_path = Path(output) if output else default_receipt_path(mode)
    for other in MODES:
        if other != mode and out_path.resolve() == default_receipt_path(other).resolve():
            raise ValueError("refusing to write a %s-mode receipt to %s, the receipt of mode %s"
                             % (mode, out_path, other))
    sha_start = script_sha256()
    P = dict(MODES[mode])
    P["workers"] = workers
    R = Receipt(mode)
    t0 = time.time()
    sections = {}
    errors = {}
    stage_seconds = {}
    R._say("lemma_b_transfer: mode = %s, workers = %d" % (mode, workers))

    def fail(stage, exc):
        errors[stage] = "%s: %s\n%s" % (type(exc).__name__, exc, traceback.format_exc())
        R.add("driver.unhandled_exception." + stage, "exact", errors[stage], None, False,
              statement="stage %s raised an exception; the receipt is partial and the claims that depend on the "
                        "missing checks are graded OPEN" % stage)

    libs = None
    ctx4 = None
    jobs = [dict(kind="section", name=nm, mode=mode, P=P, weight=float("inf")) for nm in ("E1", "E2", "E3")]
    try:
        libs = e4_compile()
        P4 = dict(P, libs={k: str(v) for k, v in libs.items()})
        ctx4, jobs4 = e4_plan(P4)
        jobs += jobs4
    except Exception as exc:
        fail("E4.plan", exc)
    sec_results = {}
    results4 = e4_new_results()
    try:
        try:
            done = 0
            step = max(1, len(jobs) // 20)
            R._say("pool: %d jobs on %d worker processes" % (len(jobs), workers))
            with mpc.get_context("spawn").Pool(processes=workers) as pool:
                for r in pool.imap_unordered(_e4_worker, jobs, chunksize=1):
                    done += 1
                    if r["kind"] == "section":
                        sec_results[r["key"][1]] = r
                    else:
                        e4_collect(results4, r)
                    if done % step == 0 or done == len(jobs):
                        R._say("  [jobs] %d/%d done, %.0f s elapsed" % (done, len(jobs), time.time() - t0))
        except Exception as exc:
            fail("pool", exc)
        stage_seconds["pool"] = time.time() - t0
        for nm in ("E1", "E2", "E3"):
            r = sec_results.get(nm)
            if r is None:
                if "pool" not in errors:
                    fail(nm, RuntimeError("section %s returned no result" % nm))
                continue
            R.absorb(r["receipt"])
            sections[nm] = r["out"]
            stage_seconds[nm + "_cpu"] = r["seconds"]
            if r["error"]:
                errors[nm] = r["error"]
                R.add("driver.unhandled_exception." + nm, "exact", r["error"], None, False,
                      statement="section %s raised an exception; its remaining checks were not executed" % nm)
        if ctx4 is not None and "pool" not in errors:
            t4 = time.time()
            try:
                sections["E4"] = e4_analyse(R, P4, ctx4, results4)
            except Exception as exc:
                fail("E4.analysis", exc)
            stage_seconds["E4_analysis"] = time.time() - t4
        try:
            sections["E5"] = e5_section(R, P)
        except Exception as exc:
            fail("E5", exc)
    finally:
        e4_cleanup(libs)

    S = jsonable(sections)
    try:
        claims = build_claims(R, S, mode)
    except Exception as exc:
        fail("claims", exc)
        claims = []
    runtime = time.time() - t0
    sha_end = script_sha256()
    if sha_end != sha_start:
        R.add("driver.script_unchanged_during_run", "exact", {"start": sha_start, "end": sha_end}, None, False,
              statement="the script file changed while it was running; the receipt cannot be attributed to one "
                        "version of the script")
    hard_pass = [c["name"] for c in R.checks if c["hard"] and c["passed"] is True]
    soft_pass = [c["name"] for c in R.checks if (not c["hard"]) and c["passed"] is True]
    info = [c["name"] for c in R.checks if c["passed"] is None]
    grade_counts = defaultdict(int)
    for c in claims:
        grade_counts[c["grade"]] += 1
    receipt = dict(
        meta=dict(part="B1", script=Path(__file__).name, script_sha256=sha_start, mode=mode, workers=workers,
                  seeds=dict(base=SEED, E3_random_points=SEED, E4_relabelling=SEED + 4),
                  versions=dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__,
                                sympy=sp.__version__, mpmath=mp.__version__),
                  platform=platform.platform(), cpu_count=os.cpu_count(), runtime_s=round(runtime, 1),
                  stage_seconds={k: round(v, 1) for k, v in stage_seconds.items()},
                  receipt=out_path.name, canonical=(mode == "full"),
                  parameters=jsonable({k: v for k, v in P.items()}),
                  errors=errors or None),
        summary=dict(hard_checks_passed=len(hard_pass), hard_checks_failed=R.hard_failures,
                     soft_checks_passed=len(soft_pass), soft_checks_failed=R.soft_failures,
                     informational_records=len(info), claims_by_grade=dict(grade_counts),
                     claims_regraded_open_in_this_run=[c["id"] for c in claims
                                                       if c["grade"] == "OPEN" and c["declared_grade"] != "OPEN"]),
        claims=claims,
        checks=R.checks,
        literature=R.literature,
        open_statements=R.open_statements,
        dimension_inputs=DIMENSION_INPUTS,
        caveats=CAVEATS,
        not_done=NOT_DONE_COMMON + NOT_DONE_BY_MODE[mode],
        wording_note=WORDING_NOTE,
        disputes=DISPUTES,
        corrections_to_first_version=CORRECTIONS,
        sections=S)
    with open(out_path, "w", encoding="ascii") as fh:
        json.dump(jsonable(receipt), fh, indent=1, ensure_ascii=True)
    print("receipt: %s" % out_path)
    print("mode %s, runtime %.1f s, claims by grade: %s" % (mode, runtime, dict(grade_counts)))
    print("hard checks: %d passed, %d failed" % (len(hard_pass), len(R.hard_failures)))
    for name in R.hard_failures:
        print("  HARD FAILURE: %s" % name)
    print("soft checks: %d passed, %d failed" % (len(soft_pass), len(R.soft_failures)))
    for name in R.soft_failures:
        print("  soft failure: %s" % name)
    print("informational records (not counted as passed): %d" % len(info))
    sys.stdout.flush()
    return receipt


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    grp = ap.add_mutually_exclusive_group()
    grp.add_argument("--quick", action="store_true", help="smoke test (about a minute)")
    grp.add_argument("--standard", action="store_true", help="default")
    grp.add_argument("--full", action="store_true", help="production run (canonical receipt)")
    ap.add_argument("--workers", type=int, default=DEFAULT_WORKERS, help="worker processes (default %d)" % DEFAULT_WORKERS)
    ap.add_argument("--output", type=str, default=None, help="receipt path (default: the receipt of the mode)")
    args = ap.parse_args(argv)
    mode = "quick" if args.quick else ("full" if args.full else "standard")
    receipt = run(mode, workers=args.workers, output=args.output)
    return 1 if receipt["summary"]["hard_checks_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
