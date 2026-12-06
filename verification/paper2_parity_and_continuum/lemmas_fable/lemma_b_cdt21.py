#!/usr/bin/env python3
# -*- coding: ascii -*-
"""lemma_b_cdt21.py -- Lemma B beyond mini-superspace (lab part B3)
====================================================================

A local-move Monte Carlo of 2+1 dimensional causal dynamical triangulations
(CDT) with full spatial triangulations and dynamical curvature, the exact
validation of its engine, and four finite-volume measurements.

This is the repaired version of the lab: an independent verifier confirmed
the numerical core of the first version and listed corrections (wrong grades,
a mislabelled "exhaustive" enumeration, a cap artefact, weak literature
gates, underestimated errors).  Every correction is implemented below; the
receipt lists the disputes.

WHAT A READER MAY AND MAY NOT CONCLUDE
  May:     the engine samples the uniform labelled measure of 2+1 CDT as far
           as that can be tested exactly on small systems; the coupling
           convention of the public 3d-cdt code is identified (ln 2) and
           confirmed; an extended lump-plus-stalk phase exists at N3 <= 4k.
  May not: an S^3 (cos^2) profile, d_H = 3, a large-scale spectral dimension
           of 3, the order of the transition, the origin of the offset to
           the AJL coupling, ergodicity of the moves -- all OPEN.  Nothing
           here concerns 3+1 dimensions, D = 4, reflection positivity or a
           transfer matrix.

MODEL (Ambjorn-Jurkiewicz-Loll hep-th/0011276, hep-th/0105267; review
arXiv:1203.3591; implementation guide Brunekreef-Goerlich-Loll arXiv:2310.16744)
  * simplicial 3-manifolds of topology S^2 x S^1 with T >= 3 labelled spatial
    slices and periodic time; every slice is a simplicial 2-sphere;
  * COMBINATORIAL ("simplicial manifold") ENSEMBLE, enforced: two vertices span
    at most one edge, three vertices at most one triangle, four vertices at
    most one tetrahedron; every vertex link is a 2-sphere; every slice has at
    least 4 vertices.  No degenerate triangulations.
  * tetrahedra of types (3,1), (1,3), (2,2);  N3 = N31 + N13 + N22, N31 = N13
    = sum_t N2(t), N2(t) = 2 N0(t) - 4, hence N31 = 2 N0 - 4T;
  * weight of a triangulation
        w(T) = exp(k0 N0 - k3 N3 - eps (N3 - N3_target)^2) / |Aut(T)| ,
    i.e. the UNIFORM measure on vertex-labelled triangulations times the
    Boltzmann factor of S = -k0 N0 + k3 N3 + volume fixing.

MOVES (proposal scheme of the C core)
  Each attempt draws a move kind m with probability p_m (the "mix"), then
    add   (2,6): a uniformly random (3,1) tetrahedron; a vertex is inserted in
                 its base triangle.                       selection 1/N31
    del   (6,2): a uniformly random vertex; allowed iff it lies in exactly six
                 tetrahedra and its slice has more than 4 vertices.
                                                          selection 1/N0
    flip  (4,4): a uniformly random (3,1) tetrahedron and one of its 3 base
                 vertices (the edge opposite to it in the base); allowed iff
                 the two (3,1) above and the two (1,3) below the edge are
                 face neighbours (edge of order 4) and the new diagonal is
                 not yet an edge.                         selection 1/(3 N31)
    shift (2,3): "up" or "down" with probability 1/2; a uniformly random (3,1)
                 [down: (1,3)] tetrahedron and one of its 3 time-like faces;
                 allowed iff the neighbour across the face is a (2,2) and the
                 new time-like edge is not yet present.   selection 1/(6 N31)
    ishift(3,2): "up"/"down"; a uniformly random (3,1) [(1,3)] tetrahedron and
                 one of its 3 time-like edges; allowed iff the edge has order
                 3 with two (2,2) neighbours and the new time-like triangle is
                 not yet present.                         selection 1/(6 N31)
  Metropolis-Hastings acceptance (N0, N31, N3 evaluated BEFORE the move,
  dS_fix(d) = eps [ (N3 + d - N3_target)^2 - (N3 - N3_target)^2 ]):
    A_add    = min(1, (p_del/p_add) * N31/(N0+1)   * exp( k0 - 4 k3 - dS_fix(+4)))
    A_del    = min(1, (p_add/p_del) * N0/(N31-2)   * exp(-k0 + 4 k3 - dS_fix(-4)))
    A_flip   = 1
    A_shift  = min(1, (p_ishift/p_shift) * exp(-k3 - dS_fix(+1)))
    A_ishift = min(1, (p_shift/p_ishift) * exp(+k3 - dS_fix(-1)))

DETAILED BALANCE (THEOREM, claim B3-1a)
  Statement.  The scheme above satisfies pi(L) P(L->L') = pi(L') P(L'->L) for
  pi(L) = exp(-S(L))/N0(L)! on vertex-labelled triangulations L (labels
  1..N0, the new vertex of an add move receiving one of the N0+1 possible
  labels uniformly, the remaining labels keeping their order).  Summing pi
  over the N0!/|Aut(T)| labellings of an unlabelled triangulation T gives
  w(T).  The chain run by the core is the image of this labelled chain under
  forgetting labels (its moves do not depend on labels), so it is stationary
  for w on the move-connected component of its start.
  Proof.  For every pair L != L' connected by a move we exhibit the proposal
  probabilities q in both directions.  The pair determines the move kind
  (the changes of N0 and N3 differ: add +1,+4; del -1,-4; flip 0,0; shift
  0,+1; ishift 0,-1) and the set of removed and created tetrahedra.
  (a) flip.  A location is (t, i): a (3,1) tetrahedron t and a base vertex
      i; it selects the base edge e opposite to i.  The edge e lies in
      exactly two (3,1) tetrahedra, so exactly 2 of the 3 N31 locations
      select it: q(L->L') = 2 p_flip/(3 N31).  In L' the new edge e' is
      again selected by exactly 2 locations and N31 is unchanged, the flip
      of e' is allowed (the old diagonal e is absent because it was just
      removed and edges are unique) and restores L: q(L'->L) = q(L->L').
      pi(L') = pi(L).  Ratio 1 = A_flip.
  (b) shift / ishift, "up".  A (2,3) move removes a (3,1) tetrahedron
      t = (a,b,c|u) and the (2,2) tetrahedron (b,c|u,x) across its face
      opposite a, and creates (a,b,c|x), (a,b|u,x), (a,c|u,x).  The removed
      pair contains exactly one (3,1), and a is its vertex opposite the
      shared face: exactly one location (t, a) of the 6 N31 equally likely
      ones (direction, tetrahedron, face) produces L': q(L->L') =
      p_shift/(6 N31).  In L' the new edge (a,x) has order 3; the three
      tetrahedra around it contain exactly one (3,1), t'' = (a,b,c|x), and a
      is its base vertex on that edge: exactly one ishift location (t'', a)
      restores L, and it is allowed (the triangle (b,c,u) is absent in L'
      because it was just removed): q(L'->L) = p_ishift/(6 N31), N31
      unchanged.  pi(L')/pi(L) = exp(-k3 - dS_fix(+1)).  The Metropolis-
      Hastings ratio pi(L') q(L'->L) / (pi(L) q(L->L')) is the argument of
      A_shift, and its inverse that of A_ishift.  "down" is the mirror image
      under time reversal with (1,3) in place of (3,1) and N13 = N31.
  (c) add / del.  An add move at the (3,1) tetrahedron t over the spatial
      triangle D = (a,b,c) replaces t and the (1,3) below D by six
      tetrahedra around a new vertex v.  Given L' the triangle D, hence t,
      and the label of v are determined: q(L->L') = p_add/(N31 (N0+1)).
      In L' the vertex v has order six and its slice has at least 5
      vertices, so the del move at v is allowed; it is the only del location
      leading to L: q(L'->L) = p_del/(N0+1).  Conversely a del move is
      allowed exactly when the result is a simplicial manifold: removing an
      order-six vertex v with spatial neighbours a, b, c creates the
      triangle (a,b,c), which is already present iff the slice is the
      boundary of the tetrahedron {v,a,b,c}, i.e. has 4 vertices.
      pi(L')/pi(L) = exp(k0 - 4 k3 - dS_fix(+4)) N0!/(N0+1)!.  Hence the
      ratio (p_del/p_add) N31/(N0+1) exp(k0 - 4k3 - dS_fix(+4)) = argument
      of A_add; A_del is its inverse written with the counts N0+1 -> N0,
      N31+2 -> N31 of the larger state.
  (d) Hard walls (N0 <= n0_hard_max, N3 <= n3_hard_max; used only in the
      small-system tests) reject symmetric pairs of moves and therefore
      preserve detailed balance on the restricted state space.         QED
  The allowed-move rules used in (a)-(c) ("the new minimal simplex is
  absent") are compared with a full manifold audit for every candidate move
  of the enumerated small states (NUMERICAL, claim B3-1c).  Ergodicity is NOT
  part of the theorem and is OPEN (claim B3-1d).

EXACT CENSUS (THEOREM by exhaustive enumeration, claim B3-1b)
  Definition.  Let L and U be labelled simplicial 2-spheres.  A filling of
  the sandwich (L, U) is a set of tetrahedra, each the join of a simplex of L
  with a simplex of U ((3,1): triangle * vertex, (2,2): edge * edge, (1,3):
  vertex * triangle), such that the link of every vertex is a triangulated
  disc bounded by the link circle of that vertex in its own slice.  Then the
  union is a 3-manifold with boundary L u U; the part below (above) the
  mid-height section is a regular neighbourhood of L (U), i.e. a collar, so
  the manifold is S^2 x [0,1] and the mid-section is a 2-sphere.
  Bound on m.  The mid-section is a cell decomposition of S^2 whose vertices
  are the time-like edges, whose edges are the time-like triangles and whose
  faces are the tetrahedra (triangles for (3,1), (1,3); quadrilaterals for
  the m (2,2)-tetrahedra).  With F = N2(L) + N2(U) + m, E = (3 (N2(L) +
  N2(U)) + 4m)/2 and Euler's formula, the number of time-like edges is
  V = nL + nU - 2 + m.  Distinct time-like edges have distinct end points,
  so V <= nL nU and  m <= (nL - 1)(nU - 1) + 1  (= 10 for two tetrahedron
  boundaries).  The enumeration of F(4,4;m), m <= 10, is therefore complete.
  Search (mf_enumerate_fillings; ported from the verifier's independent
  program, no move is ever applied).  The (3,1) over the first triangle of L
  gets each possible apex in turn; then the smallest time-like triangle
  that lies in only one chosen tetrahedron is closed by every candidate
  tetrahedron that contains it and is admissible (no time-like triangle in
  three tetrahedra, no spatial triangle covered twice, m within the cap);
  a set without open triangle that covers all spatial triangles is kept if
  it passes the vertex-link test.  Completeness: the tetrahedra of a filling
  are connected through time-like triangles (the interior of S^2 x [0,1] is
  connected), so the filling is reached from its (3,1) over the first
  triangle; uniqueness: at every step the tetrahedron that closes the
  selected open triangle inside a given filling is unique (a time-like
  triangle lies in exactly two of its tetrahedra, one already chosen), so
  each filling is produced exactly once.
  Results recomputed in every run (hard checks): F(4,4;m) = 576, 2304, 5208,
  9216, 12096, 9984, 3888 for m = 4..10 (43272 fillings); under bistellar
  (2,3)/(3,2) flips, defined set-theoretically on the list, exactly two
  components of 21636 fillings each; they are the two relative-orientation
  sectors (orientation computed explicitly) and are exchanged by a
  transposition of two upper labels.  The breadth-first search BY THE
  REFERENCE MOVES of this lab from the product filling reaches exactly one
  component.  With the search capped at m <= 6 the list splits into 26
  components (2 x 4032 plus 24 isolated fillings): the per-sector count at
  m = 6 is 2604, and the value 2592 of the first version of this lab was an
  artefact of that cap.

CONVENTIONS (claims B3-3, B3-4, B3-5)
  The numerical value of k0 depends on the measure convention.  All k0 values
  in this file and its receipt are in the uniform-labelled-measure convention
  unless explicitly labelled otherwise.
  Public 3d-cdt code (THEOREM for the rule, LITERATURE for the code).  The
  code accompanying arXiv:2208.12718 / 2310.16744 draws the vertex of the
  (6,2) move uniformly from all vertices but uses the factors
  rg = n31/(n31+2) and n31/(n31-2) in the acceptance of (2,6) and (6,2).
  Compared with A_add above the ratio of forward to backward acceptance
  arguments is multiplied by [N31/(N31+2)] / [N31/(N0+1)] = (N0+1)/(N31+2)
  = j/(2j - 4T) with j = N0+1 (N31 = 2 N0 - 4T).  The same detailed-balance
  computation as in (c) shows that this rule is in detailed balance with
      pi_code(T) = w(T) * prod_{j=4T+1}^{N0} j/(2j - 4T) ,
  i.e. every vertex beyond the minimal 4T carries an extra factor
  (1/2)/(1 - 2T/j):  k0(code) = k0(uniform) + ln 2 + ln(1 - 2T/N0)
                              = k0(uniform) + ln 2 - 2T/N0 - O((T/N0)^2).
  The rule is built into the C core as an option (cdt_set_vertex_rule(1),
  used only by the convention checks); the derived measure is tested against
  exact enumeration, and the published T = 3 curve is compared both ways.
  AJL.  The curve tau(k0) of Fig. 7 of hep-th/0011276 matches the curve of
  this engine in shape after a constant shift of about 1.16 in k0.  This is
  a FITTED number of unknown origin (plausibly a measure convention; not
  shown; not ln 3).
  Consequently the published k0c = 6.64 (AJL, T = 64) and 6.24 (BL, T = 3)
  are not reproduced at face value; the transition location also depends on
  the time extent T and on the estimator (receipt: summary.transition,
  summary.BL_bracket).

THERMALISATION AND ERRORS
  The slowest mode is the shape of the extended universe (integrated
  autocorrelation time of its rms width: of order 1e3 sweeps at N3 = 1k-2k
  and several 1e3 at 4k in pilot runs; one sweep = N3 attempted moves; the
  values measured in each run are in its receipt).  Production uses 8
  INDEPENDENT chains per volume, started from single-lump seeds that are
  narrower (T/8) and wider (T/2.5) than the equilibrium lump, plus chains
  grown without any seed.  The T = 3 points are approached from above and
  from below (pre-equilibration at k0 -+ 1); the bracket of the T = 3
  transition uses starts in either phase.
  ERROR RULE: an error is quoted only from at least 8 independent blocks
  (chains or chain segments), each at least 20 integrated autocorrelation
  times long; otherwise it is written as null ("not determined").  Starts or
  seeds that disagree are reported separately and their pooled error is
  "not determined".  Undersampled points are flagged per volume / per
  coupling, never dropped.  N3 >= 8k is not attempted (it cannot be
  equilibrated within the budget).

ENGINE
  The C core (cdt21_core.c, embedded below as C_SOURCE, written to
  lemmas/_build/cdt21/ and compiled with gcc at run time, loaded via ctypes;
  no fallback: a missing compiler or failed compile raises CoreError) stores
  vertex lists and adjacency of every tetrahedron.  All moves go through one
  generic local re-gluing routine that rebuilds adjacency by matching vertex
  triples.  The Python side runs every validation gate through the same core.

CHECKS (receipt key "checks"; a failed HARD check => exit status 1)
  hard, exact or exact-law:
    gate_i     topological invariants of every audited state (core audit +
               independent pure-Python audit from vertex lists only);
    gate_ii    move followed by inverse restores the labelled complex;
    gate_iii   C core = set-based reference at every selection; exact integer
               detailed-balance identity (reachable classes, chain-sampled
               states, states with non-trivial automorphisms); visit
               statistics against exact laws (uncapped shift chain against
               the complete census; ALL FIVE moves against the move-free law
               at N0 <= 13/14; class ensemble on the move-reachable set);
               proposal-mix independence;
    gate_census  the exact census above;
    gate_iv    (hard) extended / decoupled phases, monotone k3c(k0), the BL
               curve with the ln 2 shift (3 sigma + 1 per cent), the public
               rule sampling its derived measure;
  soft (reported, named when failed): thermalisation checks (narrow/wide
    seeds, unseeded start, T), cos^2 ranking, flat-plus-stalk null, fixed-d
    fits, walk dependence of d_S, AJL shift, BL bracket, face-value finding;
  informational (passed = null): data records m1 .. m4.

MEASUREMENTS  (1) aligned volume profile with cos^2 / cos^3 / Gaussian /
  flat-plus-stalk fits (indicative AIC ranking, block-by-block votes); (2)
  finite-size scaling of the lump width with FIXED d = 2, 3, 4 side by side
  (no value of d_H is attached) and dual-graph ball growth; (3) spectral
  dimension d_S(sigma) from return probabilities of a lazy and of a simple
  walk on the dual graph; (4) transition scan in k0 with independent up and
  down chains (susceptibility exponent with bootstrap error; no boolean
  first-order flags).

DIMENSION AND TARGET-GEOMETRY INPUTS  The model is 2+1 dimensional CDT by
  construction (tetrahedra, S^2 x S^1, imposed foliation); D = 4 enters
  nowhere and nothing here selects a dimension.  The Monte Carlo weight
  contains no target geometry, but the driver does: T = smallest even
  integer >= N3^(1/3) (a box that scales as for d_H = 3), cos^2-shaped seeds
  of width proportional to T, measurement ranges proportional to N3^(1/3)
  and N3^(2/3), and cos^2 as one of the candidate fit shapes.  They are
  listed in the receipt key "dimension_inputs" together with the checks that
  probe them.

CONTRACT
  CLI   python lemma_b_cdt21.py [--quick | --standard | --full]
                                [--workers N] [--output PATH]
  API   run(mode='standard', workers=None, output=None) -> dict (the receipt)
  Receipts: full -> lemma_b_cdt21_results.json (canonical), standard ->
  lemma_b_cdt21_results_standard.json, quick -> ..._results_quick.json.
  Receipt keys: meta, claims, checks, check_counts, dimension_inputs,
  caveats, not_done, open_statements, disputes, summary, literature,
  check_data.  Exit status is non-zero iff a hard check failed.  Seeds are
  deterministic (meta.seeds).
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import itertools
import json
import math
import os
import platform
import subprocess
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD_DIR = os.path.join(HERE, "_build", "cdt21")
C_SOURCE_PATH = os.path.join(BUILD_DIR, "cdt21_core.c")
GCC_FLAGS = ["-O2", "-ffp-contract=off", "-static-libgcc", "-shared"]

T31, T13, T22 = 1, 2, 3
MOVE_NAMES = ["add26", "del62", "flip44", "shift23", "ishift32"]
DEFAULT_MIX = (0.10, 0.10, 0.20, 0.30, 0.30)


class CoreError(RuntimeError):
    pass


class AuditError(AssertionError):
    pass


# ----------------------------------------------------------------------------
# C core: build and load
# ----------------------------------------------------------------------------
# >>> C_SOURCE (embedded copy of the C core; written to _build/cdt21/ at run time)
C_SOURCE = r"""/* cdt21_core.c -- local-move Monte Carlo core for 2+1 dimensional causal
 * dynamical triangulations (S^2 x S^1, periodic time), combinatorial
 * (simplicial-manifold) ensemble.
 *
 * Tetrahedron vertex ordering convention (tn[i] is the neighbour opposite tv[i]):
 *   type 1 = (3,1): v0,v1,v2 in slice t, v3 in slice t+1;  tn[3] = (1,3) below.
 *   type 2 = (1,3): v0 in slice t, v1,v2,v3 in slice t+1;  tn[0] = (3,1) above.
 *   type 3 = (2,2): v0,v1 in slice t, v2,v3 in slice t+1.
 * ttime = t (lower slice of the sandwich [t,t+1]).
 *
 * All moves go through one generic local re-gluing routine (replace()), which
 * removes the old tetrahedra, creates the new ones from their vertex lists
 * and re-derives every adjacency by matching vertex triples.  No adjacency is
 * hand-wired per move.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif

#define T31 1
#define T13 2
#define T22 3

enum { MV_ADD = 0, MV_DEL = 1, MV_FLIP = 2, MV_SHIFT = 3, MV_ISHIFT = 4, NMV = 5 };

#define ERR_CAP      -101
#define ERR_INTERNAL -102
#define ERR_GLUE     -103
#define ERR_ARG      -104

typedef struct CDT {
    int T, cap_t, cap_v;
    int *tv, *tn;
    signed char *ttype;
    int *ttime, *tpos;
    int *list[4];
    int nlist[4];
    int *tfree; int ntfree; int t_hi;
    int *vtime, *vtet, *vord, *vsc, *vpos;
    signed char *valive;
    int *vlist; int n0;
    int *vfree; int nvfree; int v_hi;
    int *s_n0;
    int *s_cnt[4];
    unsigned *tstamp; unsigned stamp;
    unsigned *vstamp; unsigned vstampc;
    int *stack;
    double k0, k3, eps;
    int target, fixmode, n3_hard_max, n0_hard_max;
    int vrule;   /* 0: uniform labelled measure (this lab); 1: acceptance rule of the public 3d-cdt code */
    double p[NMV], pc[NMV];
    uint64_t rs[4];
    int64_t nprop[NMV], nacc[NMV], ngeom[NMV];
    int last_info[2];
    int errcode;
} CDT;

/* ------------------------------------------------------------------ RNG */
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(CDT *c) {
    uint64_t *s = c->rs;
    uint64_t result = rotl64(s[0] + s[3], 23) + s[0];
    uint64_t t = s[1] << 17;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
    s[2] ^= t; s[3] = rotl64(s[3], 45);
    return result;
}
static inline double rng_u(CDT *c) { return (double)(rng_next(c) >> 11) * (1.0 / 9007199254740992.0); }
static inline int rng_int(CDT *c, int n) {
    return (int)(((unsigned __int128)rng_next(c) * (uint64_t)n) >> 64);
}
static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

/* ------------------------------------------------------------ lifecycle */
EXPORT void cdt_free(CDT *c) {
    if (!c) return;
    free(c->tv); free(c->tn); free(c->ttype); free(c->ttime); free(c->tpos);
    for (int k = 1; k < 4; k++) { free(c->list[k]); free(c->s_cnt[k]); }
    free(c->tfree); free(c->vtime); free(c->vtet); free(c->vord); free(c->vsc);
    free(c->vpos); free(c->valive); free(c->vlist); free(c->vfree); free(c->s_n0);
    free(c->tstamp); free(c->vstamp); free(c->stack);
    free(c);
}

EXPORT void cdt_seed(CDT *c, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) c->rs[i] = splitmix64(&x);
}

EXPORT CDT *cdt_create(int T, int cap_t, int cap_v, uint64_t seed) {
    if (T < 3 || cap_t < 16 || cap_v < 8) return NULL;
    CDT *c = (CDT *)calloc(1, sizeof(CDT));
    if (!c) return NULL;
    c->T = T; c->cap_t = cap_t; c->cap_v = cap_v;
    c->tv = (int *)malloc(sizeof(int) * 4 * (size_t)cap_t);
    c->tn = (int *)malloc(sizeof(int) * 4 * (size_t)cap_t);
    c->ttype = (signed char *)calloc((size_t)cap_t, 1);
    c->ttime = (int *)calloc((size_t)cap_t, sizeof(int));
    c->tpos = (int *)calloc((size_t)cap_t, sizeof(int));
    c->list[0] = NULL; c->s_cnt[0] = NULL;
    for (int k = 1; k < 4; k++) {
        c->list[k] = (int *)malloc(sizeof(int) * (size_t)cap_t);
        c->s_cnt[k] = (int *)calloc((size_t)T, sizeof(int));
    }
    c->tfree = (int *)malloc(sizeof(int) * (size_t)cap_t);
    c->vtime = (int *)calloc((size_t)cap_v, sizeof(int));
    c->vtet = (int *)calloc((size_t)cap_v, sizeof(int));
    c->vord = (int *)calloc((size_t)cap_v, sizeof(int));
    c->vsc = (int *)calloc((size_t)cap_v, sizeof(int));
    c->vpos = (int *)calloc((size_t)cap_v, sizeof(int));
    c->valive = (signed char *)calloc((size_t)cap_v, 1);
    c->vlist = (int *)malloc(sizeof(int) * (size_t)cap_v);
    c->vfree = (int *)malloc(sizeof(int) * (size_t)cap_v);
    c->s_n0 = (int *)calloc((size_t)T, sizeof(int));
    c->tstamp = (unsigned *)calloc((size_t)cap_t, sizeof(unsigned));
    c->vstamp = (unsigned *)calloc((size_t)cap_v, sizeof(unsigned));
    c->stack = (int *)malloc(sizeof(int) * (size_t)cap_t);
    if (!c->tv || !c->tn || !c->ttype || !c->ttime || !c->tpos || !c->list[1] || !c->list[2] ||
        !c->list[3] || !c->s_cnt[1] || !c->s_cnt[2] || !c->s_cnt[3] || !c->tfree || !c->vtime ||
        !c->vtet || !c->vord || !c->vsc || !c->vpos || !c->valive || !c->vlist || !c->vfree ||
        !c->s_n0 || !c->tstamp || !c->vstamp || !c->stack) {
        cdt_free(c);
        return NULL;
    }
    cdt_seed(c, seed);
    c->k0 = 0; c->k3 = 0; c->eps = 0; c->target = 0; c->fixmode = 0;
    c->n3_hard_max = 0; c->n0_hard_max = 0; c->vrule = 0;
    for (int m = 0; m < NMV; m++) { c->p[m] = 0.2; c->pc[m] = 0.2 * (m + 1); }
    return c;
}

/* Acceptance rule of the vertex moves (2,6)/(6,2).
 *   rule 0 (default, the ensemble of this lab): selection ratio N31/(N0+1) resp. N0/(N31-2),
 *           i.e. detailed balance with respect to the uniform measure on labelled triangulations;
 *   rule 1: selection ratio N31/(N31+2) resp. N31/(N31-2) with the vertex still drawn uniformly
 *           from all N0 vertices.  This is the rule of the public 3d-cdt code (simulation.cpp,
 *           "double rg = n31 / (n31 + 2.0);" and "double rg = n31/(n31-2.0);").  Its stationary
 *           measure is NOT the uniform one: see the docstring of the Python file.  Used only by
 *           the convention checks. */
EXPORT int cdt_set_vertex_rule(CDT *c, int rule) {
    if (rule != 0 && rule != 1) return ERR_ARG;
    c->vrule = rule;
    return 0;
}

EXPORT int cdt_set_params(CDT *c, double k0, double k3, double eps, int target, int fixmode,
                          int n3_hard_max, int n0_hard_max, const double *p) {
    double s = 0;
    for (int m = 0; m < NMV; m++) { if (p[m] < 0) return ERR_ARG; s += p[m]; }
    if (s <= 0) return ERR_ARG;
    double acc = 0;
    for (int m = 0; m < NMV; m++) { c->p[m] = p[m] / s; acc += c->p[m]; c->pc[m] = acc; }
    c->pc[NMV - 1] = 2.0;
    c->k0 = k0; c->k3 = k3; c->eps = eps; c->target = target; c->fixmode = fixmode;
    c->n3_hard_max = n3_hard_max; c->n0_hard_max = n0_hard_max;
    return 0;
}

/* ---------------------------------------------------------- primitives */
static inline int n3_of(const CDT *c) { return c->nlist[T31] + c->nlist[T13] + c->nlist[T22]; }

static inline int idx_of(const int *v4, int x) {
    for (int i = 0; i < 4; i++) if (v4[i] == x) return i;
    return -1;
}

static inline void sort3(int *f) {
    int t;
    if (f[0] > f[1]) { t = f[0]; f[0] = f[1]; f[1] = t; }
    if (f[1] > f[2]) { t = f[1]; f[1] = f[2]; f[2] = t; }
    if (f[0] > f[1]) { t = f[0]; f[0] = f[1]; f[1] = t; }
}

static int alloc_vertex(CDT *c, int time) {
    int v;
    if (c->nvfree > 0) v = c->vfree[--c->nvfree];
    else {
        if (c->v_hi >= c->cap_v) { c->errcode = ERR_CAP; return -1; }
        v = c->v_hi++;
    }
    c->valive[v] = 1; c->vtime[v] = time; c->vord[v] = 0; c->vsc[v] = 0; c->vtet[v] = -1;
    c->vpos[v] = c->n0; c->vlist[c->n0++] = v;
    c->s_n0[time]++;
    return v;
}

static void free_vertex(CDT *c, int v) {
    int pos = c->vpos[v];
    int last = c->vlist[--c->n0];
    c->vlist[pos] = last; c->vpos[last] = pos;
    c->valive[v] = 0;
    c->s_n0[c->vtime[v]]--;
    c->vfree[c->nvfree++] = v;
}

static int add_tet(CDT *c, const int *v, int type, int time) {
    int id;
    if (c->ntfree > 0) id = c->tfree[--c->ntfree];
    else {
        if (c->t_hi >= c->cap_t) { c->errcode = ERR_CAP; return -1; }
        id = c->t_hi++;
    }
    int *tv = c->tv + 4 * id, *tn = c->tn + 4 * id;
    for (int i = 0; i < 4; i++) {
        tv[i] = v[i]; tn[i] = -1;
        c->vord[v[i]]++;
        c->vtet[v[i]] = id;
    }
    c->ttype[id] = (signed char)type; c->ttime[id] = time;
    c->tpos[id] = c->nlist[type];
    c->list[type][c->nlist[type]++] = id;
    c->s_cnt[type][time]++;
    return id;
}

static void remove_tet(CDT *c, int id) {
    int type = c->ttype[id];
    int pos = c->tpos[id];
    int last = c->list[type][--c->nlist[type]];
    c->list[type][pos] = last; c->tpos[last] = pos;
    c->s_cnt[type][c->ttime[id]]--;
    const int *tv = c->tv + 4 * id;
    for (int i = 0; i < 4; i++) c->vord[tv[i]]--;
    c->ttype[id] = 0;
    c->tfree[c->ntfree++] = id;
}

typedef struct { int ext, extface, f[3], used; } Outer;

/* Generic local re-gluing.  old[0..nold) are removed, nnew new tetrahedra are
 * created with the given vertex lists / types / times, and all adjacencies of
 * the new tetrahedra are derived by matching sorted vertex triples, either
 * against the recorded outer boundary faces or against each other. */
static int replace(CDT *c, const int *old, int nold, int nv[][4], const int *ntype,
                   const int *ntime, int nnew, int *ids) {
    Outer out[24];
    int nout = 0;
    for (int o = 0; o < nold; o++) {
        const int *tv = c->tv + 4 * old[o];
        for (int i = 0; i < 4; i++) {
            int nb = c->tn[4 * old[o] + i];
            int inold = 0;
            for (int k = 0; k < nold; k++) if (old[k] == nb) inold = 1;
            if (inold) continue;
            if (nout >= 24) { c->errcode = ERR_GLUE; return ERR_GLUE; }
            Outer *q = &out[nout++];
            int m = 0;
            for (int j = 0; j < 4; j++) if (j != i) q->f[m++] = tv[j];
            sort3(q->f);
            const int *nbv = c->tv + 4 * nb;
            int jj = -1, cnt = 0;
            for (int j = 0; j < 4; j++) {
                if (nbv[j] != q->f[0] && nbv[j] != q->f[1] && nbv[j] != q->f[2]) { jj = j; cnt++; }
            }
            if (cnt != 1 || c->tn[4 * nb + jj] != old[o]) { c->errcode = ERR_GLUE; return ERR_GLUE; }
            q->ext = nb; q->extface = jj; q->used = 0;
        }
    }
    for (int o = 0; o < nold; o++) remove_tet(c, old[o]);
    for (int n = 0; n < nnew; n++) {
        ids[n] = add_tet(c, nv[n], ntype[n], ntime[n]);
        if (ids[n] < 0) return ERR_CAP;
    }
    for (int n = 0; n < nnew; n++) {
        for (int i = 0; i < 4; i++) {
            int f[3], m = 0;
            for (int j = 0; j < 4; j++) if (j != i) f[m++] = nv[n][j];
            sort3(f);
            int found = 0;
            for (int q = 0; q < nout && !found; q++) {
                Outer *o = &out[q];
                if (!o->used && o->f[0] == f[0] && o->f[1] == f[1] && o->f[2] == f[2]) {
                    c->tn[4 * ids[n] + i] = o->ext;
                    c->tn[4 * o->ext + o->extface] = ids[n];
                    o->used = 1; found = 1;
                }
            }
            for (int n2 = 0; n2 < nnew && !found; n2++) {
                if (n2 == n) continue;
                for (int i2 = 0; i2 < 4 && !found; i2++) {
                    int g[3], m2 = 0;
                    for (int j = 0; j < 4; j++) if (j != i2) g[m2++] = nv[n2][j];
                    sort3(g);
                    if (g[0] == f[0] && g[1] == f[1] && g[2] == f[2]) {
                        c->tn[4 * ids[n] + i] = ids[n2];
                        found = 1;
                    }
                }
            }
            if (!found) { c->errcode = ERR_GLUE; return ERR_GLUE; }
        }
    }
    for (int q = 0; q < nout; q++) if (!out[q].used) { c->errcode = ERR_GLUE; return ERR_GLUE; }
    return 0;
}

/* Is there a tetrahedron containing v, a (and b if b >= 0)?  Walks the star
 * of v through faces containing v. */
static int star_has(CDT *c, int v, int a, int b) {
    unsigned st = ++c->stamp;
    if (st == 0) { memset(c->tstamp, 0, sizeof(unsigned) * (size_t)c->cap_t); st = ++c->stamp; }
    int sp = 0;
    int t0 = c->vtet[v];
    c->stack[sp++] = t0; c->tstamp[t0] = st;
    while (sp) {
        int t = c->stack[--sp];
        const int *tv = c->tv + 4 * t;
        int ha = 0, hb = (b < 0);
        for (int j = 0; j < 4; j++) { if (tv[j] == a) ha = 1; else if (tv[j] == b) hb = 1; }
        if (ha && hb) return 1;
        for (int j = 0; j < 4; j++) {
            if (tv[j] != v) {
                int nb = c->tn[4 * t + j];
                if (c->tstamp[nb] != st) { c->tstamp[nb] = st; c->stack[sp++] = nb; }
            }
        }
    }
    return 0;
}

static int edge_exists(CDT *c, int a, int b) {
    if (c->vord[a] <= c->vord[b]) return star_has(c, a, b, -1);
    return star_has(c, b, a, -1);
}

static int tri_exists(CDT *c, int a, int b, int d) {
    int oa = c->vord[a], ob = c->vord[b], od = c->vord[d];
    if (oa <= ob && oa <= od) return star_has(c, a, b, d);
    if (ob <= oa && ob <= od) return star_has(c, b, a, d);
    return star_has(c, d, a, b);
}

static inline double dfix(const CDT *c, int dn3, int dn31) {
    if (c->eps == 0.0) return 0.0;
    double n, d;
    if (c->fixmode == 0) { n = (double)n3_of(c); d = (double)dn3; }
    else { n = (double)c->nlist[T31]; d = (double)dn31; }
    return c->eps * d * (2.0 * (n - (double)c->target) + d);
}

static inline int metropolis(CDT *c, double r) {
    if (r >= 1.0) return 1;
    return rng_u(c) < r;
}

/* ---------------------------------------------------------------- moves */
/* (2,6): insert a vertex in the spatial triangle that is the base of (3,1) t */
static int mv_add(CDT *c, int t, int metro) {
    if (c->ttype[t] != T31) return 0;
    const int *tv = c->tv + 4 * t;
    int a = tv[0], b = tv[1], cc = tv[2], u = tv[3];
    int tb = c->tn[4 * t + 3];
    if (c->ttype[tb] != T13) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    int d = c->tv[4 * tb];
    int tt = c->ttime[t], tm = c->ttime[tb];
    if (c->n3_hard_max > 0 && n3_of(c) + 4 > c->n3_hard_max) return 0;
    if (c->n0_hard_max > 0 && c->n0 + 1 > c->n0_hard_max) return 0;
    if (metro) {
        double sel = (c->vrule == 1) ? (double)c->nlist[T31] / (double)(c->nlist[T31] + 2)
                                     : (double)c->nlist[T31] / (double)(c->n0 + 1);
        double r = (c->p[MV_DEL] / c->p[MV_ADD]) * sel * exp(c->k0 - 4.0 * c->k3 - dfix(c, 4, 2));
        if (!metropolis(c, r)) return 0;
    }
    int v = alloc_vertex(c, tt);
    if (v < 0) return ERR_CAP;
    int old[2] = { t, tb };
    int nv[6][4] = { { v, b, cc, u }, { a, v, cc, u }, { a, b, v, u },
                     { d, v, b, cc }, { d, a, v, cc }, { d, a, b, v } };
    int nty[6] = { T31, T31, T31, T13, T13, T13 };
    int nti[6] = { tt, tt, tt, tm, tm, tm };
    int ids[6];
    int rc = replace(c, old, 2, nv, nty, nti, 6, ids);
    if (rc < 0) return rc;
    c->vsc[v] = 3; c->vsc[a]++; c->vsc[b]++; c->vsc[cc]++;
    c->last_info[0] = v; c->last_info[1] = 0;
    return 1;
}

/* (6,2): remove a vertex of order six */
static int mv_del(CDT *c, int v, int metro) {
    if (v < 0 || v >= c->v_hi || !c->valive[v]) return 0;
    if (c->vord[v] != 6) return 0;
    int tt = c->vtime[v];
    if (c->s_n0[tt] <= 4) { c->ngeom[MV_DEL]++; return 0; }
    if (metro) {
        double sel = (c->vrule == 1) ? (double)c->nlist[T31] / (double)(c->nlist[T31] - 2)
                                     : (double)c->n0 / (double)(c->nlist[T31] - 2);
        double r = (c->p[MV_ADD] / c->p[MV_DEL]) * sel * exp(-c->k0 + 4.0 * c->k3 - dfix(c, -4, -2));
        if (!metropolis(c, r)) return 0;
    }
    int t1 = c->vtet[v];
    if (c->ttype[t1] == T13) t1 = c->tn[4 * t1];
    if (c->ttype[t1] != T31) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    const int *tv1 = c->tv + 4 * t1;
    int iv = idx_of(tv1, v);
    if (iv < 0 || iv > 2) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    int ip = (iv + 1) % 3, iq = (iv + 2) % 3;
    int p = tv1[ip], q = tv1[iq], u = tv1[3];
    int t2 = c->tn[4 * t1 + ip];
    int t3 = c->tn[4 * t1 + iq];
    if (c->ttype[t2] != T31 || c->ttype[t3] != T31) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    const int *tv2 = c->tv + 4 * t2, *tv3 = c->tv + 4 * t3;
    int r = -1;
    for (int j = 0; j < 3; j++) if (tv2[j] != v && tv2[j] != q) r = tv2[j];
    int ok = (r >= 0 && r != p && tv2[3] == u && tv3[3] == u);
    int cnt = 0;
    for (int j = 0; j < 3; j++) if (tv3[j] == v || tv3[j] == p || tv3[j] == r) cnt++;
    if (!ok || cnt != 3) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    int b1 = c->tn[4 * t1 + 3], b2 = c->tn[4 * t2 + 3], b3 = c->tn[4 * t3 + 3];
    if (c->ttype[b1] != T13 || c->ttype[b2] != T13 || c->ttype[b3] != T13) {
        c->errcode = ERR_INTERNAL; return ERR_INTERNAL;
    }
    int d = c->tv[4 * b1];
    if (c->tv[4 * b2] != d || c->tv[4 * b3] != d) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    int tm = c->ttime[b1];
    int old[6] = { t1, t2, t3, b1, b2, b3 };
    int nv[2][4] = { { p, q, r, u }, { d, p, q, r } };
    int nty[2] = { T31, T13 };
    int nti[2] = { tt, tm };
    int ids[2];
    int rc = replace(c, old, 6, nv, nty, nti, 2, ids);
    if (rc < 0) return rc;
    c->vsc[p]--; c->vsc[q]--; c->vsc[r]--;
    if (c->vord[v] != 0) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    free_vertex(c, v);
    c->last_info[0] = ids[0]; c->last_info[1] = 0;
    return 1;
}

/* (4,4): flip the spatial edge opposite base vertex i of (3,1) tetrahedron t1 */
static int mv_flip(CDT *c, int t1, int i, int metro) {
    (void)metro;
    if (c->ttype[t1] != T31 || i < 0 || i > 2) return 0;
    int t2 = c->tn[4 * t1 + i];
    if (c->ttype[t2] != T31) return 0;
    const int *tv1 = c->tv + 4 * t1, *tv2 = c->tv + 4 * t2;
    int b = tv1[i], a = tv1[(i + 1) % 3], cc = tv1[(i + 2) % 3], u = tv1[3];
    int d = -1;
    for (int j = 0; j < 3; j++) if (tv2[j] != a && tv2[j] != cc) d = tv2[j];
    if (d < 0 || tv2[3] != u) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    int tb1 = c->tn[4 * t1 + 3], tb2 = c->tn[4 * t2 + 3];
    int ib = idx_of(c->tv + 4 * tb1, b);
    if (ib < 1) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    if (c->tn[4 * tb1 + ib] != tb2) return 0;
    int w = c->tv[4 * tb1];
    if (c->vsc[a] < 4 || c->vsc[cc] < 4) { c->ngeom[MV_FLIP]++; return 0; }
    if (edge_exists(c, b, d)) { c->ngeom[MV_FLIP]++; return 0; }
    int tt = c->ttime[t1], tm = c->ttime[tb1];
    int old[4] = { t1, t2, tb1, tb2 };
    int nv[4][4] = { { b, d, a, u }, { b, d, cc, u }, { w, b, d, a }, { w, b, d, cc } };
    int nty[4] = { T31, T31, T13, T13 };
    int nti[4] = { tt, tt, tm, tm };
    int ids[4];
    int rc = replace(c, old, 4, nv, nty, nti, 4, ids);
    if (rc < 0) return rc;
    c->vsc[a]--; c->vsc[cc]--; c->vsc[b]++; c->vsc[d]++;
    c->last_info[0] = ids[0]; c->last_info[1] = 2;
    return 1;
}

/* (2,3) on a (3,1): t = (a,b,c|u), neighbour across the face opposite a is (b,c|u,x) */
static int mv_shift_up(CDT *c, int t, int i, int metro) {
    if (c->ttype[t] != T31 || i < 0 || i > 2) return 0;
    int ta = c->tn[4 * t + i];
    if (c->ttype[ta] != T22) return 0;
    const int *tv = c->tv + 4 * t, *tva = c->tv + 4 * ta;
    int a = tv[i], b = tv[(i + 1) % 3], cc = tv[(i + 2) % 3], u = tv[3];
    int x;
    if (tva[2] == u) x = tva[3];
    else if (tva[3] == u) x = tva[2];
    else { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    if (c->n3_hard_max > 0 && n3_of(c) + 1 > c->n3_hard_max) return 0;
    if (metro) {
        double r = (c->p[MV_ISHIFT] / c->p[MV_SHIFT]) * exp(-c->k3 - dfix(c, 1, 0));
        if (!metropolis(c, r)) return 0;
    }
    if (edge_exists(c, a, x)) { c->ngeom[MV_SHIFT]++; return 0; }
    int tt = c->ttime[t];
    int old[2] = { t, ta };
    int nv[3][4] = { { a, b, cc, x }, { a, b, u, x }, { a, cc, u, x } };
    int nty[3] = { T31, T22, T22 };
    int nti[3] = { tt, tt, tt };
    int ids[3];
    int rc = replace(c, old, 2, nv, nty, nti, 3, ids);
    if (rc < 0) return rc;
    c->last_info[0] = ids[0]; c->last_info[1] = 0;
    return 1;
}

/* (2,3) on a (1,3): t = (d|a,b,c), neighbour across the face opposite a is (d,y|b,c) */
static int mv_shift_down(CDT *c, int t, int i, int metro) {
    if (c->ttype[t] != T13 || i < 1 || i > 3) return 0;
    int ta = c->tn[4 * t + i];
    if (c->ttype[ta] != T22) return 0;
    const int *tv = c->tv + 4 * t, *tva = c->tv + 4 * ta;
    int a = tv[i], b = tv[1 + (i % 3)], cc = tv[1 + ((i + 1) % 3)], d = tv[0];
    int y;
    if (tva[0] == d) y = tva[1];
    else if (tva[1] == d) y = tva[0];
    else { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    if (c->n3_hard_max > 0 && n3_of(c) + 1 > c->n3_hard_max) return 0;
    if (metro) {
        double r = (c->p[MV_ISHIFT] / c->p[MV_SHIFT]) * exp(-c->k3 - dfix(c, 1, 0));
        if (!metropolis(c, r)) return 0;
    }
    if (edge_exists(c, a, y)) { c->ngeom[MV_SHIFT]++; return 0; }
    int tt = c->ttime[t];
    int old[2] = { t, ta };
    int nv[3][4] = { { y, a, b, cc }, { d, y, a, b }, { d, y, a, cc } };
    int nty[3] = { T13, T22, T22 };
    int nti[3] = { tt, tt, tt };
    int ids[3];
    int rc = replace(c, old, 2, nv, nty, nti, 3, ids);
    if (rc < 0) return rc;
    c->last_info[0] = ids[0]; c->last_info[1] = 1;
    return 1;
}

/* (3,2) on a (3,1): t = (a,b,c|x); the timelike edge (a,x) must have order 3 */
static int mv_ishift_up(CDT *c, int t, int i, int metro) {
    if (c->ttype[t] != T31 || i < 0 || i > 2) return 0;
    const int *tv = c->tv + 4 * t;
    int ib = (i + 1) % 3, ic = (i + 2) % 3;
    int b = tv[ib], cc = tv[ic], x = tv[3];
    int n1 = c->tn[4 * t + ib];
    int n2 = c->tn[4 * t + ic];
    if (c->ttype[n1] != T22 || c->ttype[n2] != T22) return 0;
    const int *tv1 = c->tv + 4 * n1;
    int j = idx_of(tv1, cc);
    if (j < 0) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    if (c->tn[4 * n1 + j] != n2) return 0;
    int u;
    if (tv1[2] == x) u = tv1[3];
    else if (tv1[3] == x) u = tv1[2];
    else { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    int a = tv[i];
    if (metro) {
        double r = (c->p[MV_SHIFT] / c->p[MV_ISHIFT]) * exp(c->k3 - dfix(c, -1, 0));
        if (!metropolis(c, r)) return 0;
    }
    if (tri_exists(c, b, cc, u)) { c->ngeom[MV_ISHIFT]++; return 0; }
    int tt = c->ttime[t];
    int old[3] = { t, n1, n2 };
    int nv[2][4] = { { a, b, cc, u }, { b, cc, u, x } };
    int nty[2] = { T31, T22 };
    int nti[2] = { tt, tt };
    int ids[2];
    int rc = replace(c, old, 3, nv, nty, nti, 2, ids);
    if (rc < 0) return rc;
    c->last_info[0] = ids[0]; c->last_info[1] = 0;
    return 1;
}

/* (3,2) on a (1,3): t = (y|a,b,c); the timelike edge (y,a) must have order 3 */
static int mv_ishift_down(CDT *c, int t, int i, int metro) {
    if (c->ttype[t] != T13 || i < 1 || i > 3) return 0;
    const int *tv = c->tv + 4 * t;
    int ib = 1 + (i % 3), ic = 1 + ((i + 1) % 3);
    int a = tv[i], b = tv[ib], cc = tv[ic], y = tv[0];
    int n1 = c->tn[4 * t + ib];
    int n2 = c->tn[4 * t + ic];
    if (c->ttype[n1] != T22 || c->ttype[n2] != T22) return 0;
    const int *tv1 = c->tv + 4 * n1;
    int j = idx_of(tv1, cc);
    if (j < 0) { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    if (c->tn[4 * n1 + j] != n2) return 0;
    int d;
    if (tv1[0] == y) d = tv1[1];
    else if (tv1[1] == y) d = tv1[0];
    else { c->errcode = ERR_INTERNAL; return ERR_INTERNAL; }
    if (metro) {
        double r = (c->p[MV_SHIFT] / c->p[MV_ISHIFT]) * exp(c->k3 - dfix(c, -1, 0));
        if (!metropolis(c, r)) return 0;
    }
    if (tri_exists(c, d, b, cc)) { c->ngeom[MV_ISHIFT]++; return 0; }
    int tt = c->ttime[t];
    int old[3] = { t, n1, n2 };
    int nv[2][4] = { { d, a, b, cc }, { d, y, b, cc } };
    int nty[2] = { T13, T22 };
    int nti[2] = { tt, tt };
    int ids[2];
    int rc = replace(c, old, 3, nv, nty, nti, 2, ids);
    if (rc < 0) return rc;
    c->last_info[0] = ids[0]; c->last_info[1] = 1;
    return 1;
}

/* Deterministic move at a specified location, no Metropolis test.
 * kind: 0 add(t) 1 del(v) 2 flip(t,i) 3 shift_up(t,i) 4 shift_down(t,i)
 *       5 ishift_up(t,i) 6 ishift_down(t,i).
 * Returns 1 if performed, 0 if not applicable / not allowed, <0 on error.
 * info[0..1] receives the location of the inverse move. */
EXPORT int cdt_force_move(CDT *c, int kind, int loc, int i, int *info) {
    int rc;
    if (n3_of(c) + 8 > c->cap_t || c->n0 + 2 > c->cap_v) return ERR_CAP;
    if (kind != 1) {
        if (loc < 0 || loc >= c->t_hi || c->ttype[loc] == 0) return 0;
    }
    switch (kind) {
    case 0: rc = mv_add(c, loc, 0); break;
    case 1: rc = mv_del(c, loc, 0); break;
    case 2: rc = mv_flip(c, loc, i, 0); break;
    case 3: rc = mv_shift_up(c, loc, i, 0); break;
    case 4: rc = mv_shift_down(c, loc, i, 0); break;
    case 5: rc = mv_ishift_up(c, loc, i, 0); break;
    case 6: rc = mv_ishift_down(c, loc, i, 0); break;
    default: return ERR_ARG;
    }
    if (rc == 1 && info) { info[0] = c->last_info[0]; info[1] = c->last_info[1]; }
    return rc;
}

/* Initial-condition helper (NOT a Monte Carlo move): perform n_adds forced
 * (2,6) insertions at uniformly random spatial triangles of slice t.
 * Returns the number performed, or <0 on error. */
EXPORT int cdt_seed_slice(CDT *c, int t, int n_adds) {
    if (t < 0 || t >= c->T) return ERR_ARG;
    int done = 0;
    while (done < n_adds) {
        if (n3_of(c) + 8 > c->cap_t || c->n0 + 2 > c->cap_v) { c->errcode = ERR_CAP; return ERR_CAP; }
        int tet = c->list[T31][rng_int(c, c->nlist[T31])];
        if (c->ttime[tet] != t) continue;
        int rc = mv_add(c, tet, 0);
        if (rc < 0) return rc;
        if (rc == 0) return ERR_ARG;
        done += rc;
    }
    return done;
}

EXPORT int cdt_sweep(CDT *c, int64_t nattempts) {
    for (int64_t k = 0; k < nattempts; k++) {
        if (n3_of(c) + 8 > c->cap_t || c->n0 + 2 > c->cap_v) { c->errcode = ERR_CAP; return ERR_CAP; }
        double r = rng_u(c);
        int m = 0;
        while (m < NMV - 1 && r >= c->pc[m]) m++;
        c->nprop[m]++;
        int res = 0;
        switch (m) {
        case MV_ADD:
            res = mv_add(c, c->list[T31][rng_int(c, c->nlist[T31])], 1);
            break;
        case MV_DEL:
            res = mv_del(c, c->vlist[rng_int(c, c->n0)], 1);
            break;
        case MV_FLIP: {
            int t = c->list[T31][rng_int(c, c->nlist[T31])];
            int i = rng_int(c, 3);
            res = mv_flip(c, t, i, 1);
        } break;
        case MV_SHIFT: {
            int up = (int)(rng_next(c) >> 63);
            int i = rng_int(c, 3);
            if (up) res = mv_shift_up(c, c->list[T31][rng_int(c, c->nlist[T31])], i, 1);
            else res = mv_shift_down(c, c->list[T13][rng_int(c, c->nlist[T13])], 1 + i, 1);
        } break;
        case MV_ISHIFT: {
            int up = (int)(rng_next(c) >> 63);
            int i = rng_int(c, 3);
            if (up) res = mv_ishift_up(c, c->list[T31][rng_int(c, c->nlist[T31])], i, 1);
            else res = mv_ishift_down(c, c->list[T13][rng_int(c, c->nlist[T13])], 1 + i, 1);
        } break;
        }
        if (res < 0) return res;
        c->nacc[m] += res;
    }
    return 0;
}

/* Sampling helper for the exact small-system tests: nsamp times { 'stride' attempted moves;
 * record N0(t) and N22(t) for every slice / sandwich }.  out has nsamp * 2T ints. */
EXPORT int cdt_sample_macro(CDT *c, int nsamp, int64_t stride, int *out) {
    int T = c->T;
    for (int s = 0; s < nsamp; s++) {
        int rc = cdt_sweep(c, stride);
        if (rc != 0) return rc;
        int *o = out + (size_t)2 * (size_t)T * (size_t)s;
        for (int t = 0; t < T; t++) { o[t] = c->s_n0[t]; o[T + t] = c->s_cnt[T22][t]; }
    }
    return 0;
}

/* -------------------------------------------------------------- queries */
EXPORT void cdt_counts(const CDT *c, int64_t *out) {
    out[0] = c->n0; out[1] = c->nlist[T31]; out[2] = c->nlist[T13]; out[3] = c->nlist[T22];
    out[4] = c->t_hi; out[5] = c->v_hi; out[6] = c->errcode; out[7] = c->T;
}

EXPORT void cdt_stats(const CDT *c, int64_t *out) {
    for (int m = 0; m < NMV; m++) {
        out[m] = c->nprop[m]; out[NMV + m] = c->nacc[m]; out[2 * NMV + m] = c->ngeom[m];
    }
}

EXPORT void cdt_reset_stats(CDT *c) {
    for (int m = 0; m < NMV; m++) { c->nprop[m] = 0; c->nacc[m] = 0; c->ngeom[m] = 0; }
}

/* out[0..T) = N0(t), out[T..2T) = N31(t), out[2T..3T) = N13(t), out[3T..4T) = N22(t) */
EXPORT void cdt_profile(const CDT *c, int *out) {
    int T = c->T;
    for (int t = 0; t < T; t++) {
        out[t] = c->s_n0[t];
        out[T + t] = c->s_cnt[T31][t];
        out[2 * T + t] = c->s_cnt[T13][t];
        out[3 * T + t] = c->s_cnt[T22][t];
    }
}

/* dump live tetrahedra (slot order). arrays sized N3. returns N3 */
EXPORT int cdt_dump(const CDT *c, int *ids, int *tv, int *tn, int *type, int *time) {
    int n = 0;
    for (int t = 0; t < c->t_hi; t++) {
        if (c->ttype[t] == 0) continue;
        ids[n] = t;
        for (int i = 0; i < 4; i++) { tv[4 * n + i] = c->tv[4 * t + i]; tn[4 * n + i] = c->tn[4 * t + i]; }
        type[n] = c->ttype[t]; time[n] = c->ttime[t];
        n++;
    }
    return n;
}

EXPORT int cdt_dump_vertices(const CDT *c, int *ids, int *vtime, int *vord, int *vsc) {
    int n = 0;
    for (int v = 0; v < c->v_hi; v++) {
        if (!c->valive[v]) continue;
        ids[n] = v; vtime[n] = c->vtime[v]; vord[n] = c->vord[v]; vsc[n] = c->vsc[v];
        n++;
    }
    return n;
}

/* ----------------------------------------------------------------- load */
typedef struct { int f[3]; int t, i; } FaceRec;
static int facerec_cmp(const void *pa, const void *pb) {
    const FaceRec *a = (const FaceRec *)pa, *b = (const FaceRec *)pb;
    for (int k = 0; k < 3; k++) { if (a->f[k] < b->f[k]) return -1; if (a->f[k] > b->f[k]) return 1; }
    return 0;
}

/* Load a triangulation given as vertex lists (vertex ids 0..nvert-1, vertex
 * order per the type convention).  Adjacency is built by sorting faces. */
EXPORT int cdt_load(CDT *c, int ntet, const int *tv, const int *type, const int *time,
                    int nvert, const int *vtime) {
    if (ntet + 8 > c->cap_t || nvert + 2 > c->cap_v) return ERR_CAP;
    for (int k = 1; k < 4; k++) { c->nlist[k] = 0; memset(c->s_cnt[k], 0, sizeof(int) * (size_t)c->T); }
    memset(c->s_n0, 0, sizeof(int) * (size_t)c->T);
    memset(c->ttype, 0, (size_t)c->cap_t);
    memset(c->valive, 0, (size_t)c->cap_v);
    c->ntfree = 0; c->t_hi = 0; c->nvfree = 0; c->v_hi = 0; c->n0 = 0; c->errcode = 0;
    for (int v = 0; v < nvert; v++) {
        if (vtime[v] < 0 || vtime[v] >= c->T) return ERR_ARG;
        int id = alloc_vertex(c, vtime[v]);
        if (id != v) return ERR_INTERNAL;
    }
    for (int t = 0; t < ntet; t++) {
        if (type[t] < 1 || type[t] > 3 || time[t] < 0 || time[t] >= c->T) return ERR_ARG;
        for (int i = 0; i < 4; i++) if (tv[4 * t + i] < 0 || tv[4 * t + i] >= nvert) return ERR_ARG;
        int id = add_tet(c, tv + 4 * t, type[t], time[t]);
        if (id != t) return ERR_INTERNAL;
    }
    FaceRec *fr = (FaceRec *)malloc(sizeof(FaceRec) * 4 * (size_t)ntet);
    if (!fr) return ERR_CAP;
    for (int t = 0; t < ntet; t++) for (int i = 0; i < 4; i++) {
        FaceRec *q = &fr[4 * t + i];
        int m = 0;
        for (int j = 0; j < 4; j++) if (j != i) q->f[m++] = tv[4 * t + j];
        sort3(q->f);
        q->t = t; q->i = i;
    }
    qsort(fr, 4 * (size_t)ntet, sizeof(FaceRec), facerec_cmp);
    int rc = 0;
    for (int k = 0; k < 4 * ntet; k += 2) {
        if (k + 1 >= 4 * ntet || facerec_cmp(&fr[k], &fr[k + 1]) != 0) { rc = ERR_GLUE; break; }
        if (k + 2 < 4 * ntet && facerec_cmp(&fr[k], &fr[k + 2]) == 0) { rc = ERR_GLUE; break; }
        c->tn[4 * fr[k].t + fr[k].i] = fr[k + 1].t;
        c->tn[4 * fr[k + 1].t + fr[k + 1].i] = fr[k].t;
    }
    free(fr);
    if (rc < 0) return rc;
    /* spatial coordination number = number of (3,1) tetrahedra with v in the base */
    for (int t = 0; t < ntet; t++) if (type[t] == T31) for (int i = 0; i < 3; i++) c->vsc[tv[4 * t + i]]++;
    return 0;
}

/* ---------------------------------------------------------------- audit */
/* Full internal audit.  Returns 0 if every invariant holds, else a positive
 * code identifying the first failed check. */
EXPORT int cdt_audit(CDT *c) {
    int T = c->T;
    int cnt[4] = { 0, 0, 0, 0 };
    int *scnt = (int *)calloc(4 * (size_t)T, sizeof(int));
    int *vord2 = (int *)calloc((size_t)c->cap_v, sizeof(int));
    int *vsc2 = (int *)calloc((size_t)c->cap_v, sizeof(int));
    int *vsc3 = (int *)calloc((size_t)c->cap_v, sizeof(int));
    int *sn0 = (int *)calloc((size_t)T, sizeof(int));
    int rc = 0;
    if (!scnt || !vord2 || !vsc2 || !vsc3 || !sn0) { rc = 99; goto done; }
    for (int t = 0; t < c->t_hi && !rc; t++) {
        int ty = c->ttype[t];
        if (ty == 0) continue;
        if (ty < 1 || ty > 3) { rc = 1; break; }
        int tt = c->ttime[t];
        if (tt < 0 || tt >= T) { rc = 2; break; }
        cnt[ty]++; scnt[ty * T + tt]++;
        if (c->tpos[t] < 0 || c->tpos[t] >= c->nlist[ty] || c->list[ty][c->tpos[t]] != t) { rc = 3; break; }
        const int *tv = c->tv + 4 * t;
        int nlow = (ty == T31) ? 3 : (ty == T13 ? 1 : 2);
        for (int i = 0; i < 4 && !rc; i++) {
            int v = tv[i];
            if (v < 0 || v >= c->v_hi || !c->valive[v]) { rc = 4; break; }
            for (int j = 0; j < i; j++) if (tv[j] == v) rc = 5;
            int want = (i < nlow) ? tt : (tt + 1) % T;
            if (c->vtime[v] != want) rc = 6;
            vord2[v]++;
        }
        if (rc) break;
        if (ty == T31) for (int i = 0; i < 3; i++) vsc2[tv[i]]++;
        if (ty == T13) for (int i = 1; i < 4; i++) vsc3[tv[i]]++;
        for (int i = 0; i < 4 && !rc; i++) {
            int nb = c->tn[4 * t + i];
            if (nb < 0 || nb >= c->t_hi || c->ttype[nb] == 0 || nb == t) { rc = 7; break; }
            const int *nv = c->tv + 4 * nb;
            int jj = -1, nshared = 0;
            for (int j = 0; j < 4; j++) {
                int in = 0;
                for (int k = 0; k < 4; k++) if (k != i && tv[k] == nv[j]) in = 1;
                if (in) nshared++; else jj = j;
            }
            if (nshared != 3 || jj < 0) { rc = 8; break; }
            if (c->tn[4 * nb + jj] != t) { rc = 9; break; }
            if (nv[jj] == tv[i]) { rc = 10; break; }
            /* causal adjacency rules */
            int spatial_face = (ty == T31 && i == 3) || (ty == T13 && i == 0);
            if (spatial_face) {
                if (ty == T31 && !(c->ttype[nb] == T13 && c->ttime[nb] == (tt + T - 1) % T)) { rc = 11; break; }
                if (ty == T13 && !(c->ttype[nb] == T31 && c->ttime[nb] == (tt + 1) % T)) { rc = 11; break; }
            } else {
                if (c->ttime[nb] != tt) { rc = 12; break; }
            }
        }
    }
    if (rc) goto done;
    for (int k = 1; k < 4; k++) {
        if (cnt[k] != c->nlist[k]) { rc = 20; goto done; }
        for (int t = 0; t < T; t++) if (scnt[k * T + t] != c->s_cnt[k][t]) { rc = 21; goto done; }
    }
    if (cnt[T31] != cnt[T13]) { rc = 22; goto done; }
    {
        int nalive = 0;
        for (int v = 0; v < c->v_hi; v++) {
            if (!c->valive[v]) { if (vord2[v] != 0) { rc = 30; goto done; } continue; }
            nalive++;
            sn0[c->vtime[v]]++;
            if (vord2[v] != c->vord[v]) { rc = 31; goto done; }
            if (vsc2[v] != c->vsc[v] || vsc3[v] != c->vsc[v]) { rc = 32; goto done; }
            if (c->vsc[v] < 3) { rc = 33; goto done; }
            int vt = c->vtet[v];
            if (vt < 0 || vt >= c->t_hi || c->ttype[vt] == 0 || idx_of(c->tv + 4 * vt, v) < 0) { rc = 34; goto done; }
            if (c->vpos[v] < 0 || c->vpos[v] >= c->n0 || c->vlist[c->vpos[v]] != v) { rc = 35; goto done; }
        }
        if (nalive != c->n0) { rc = 36; goto done; }
    }
    for (int t = 0; t < T; t++) {
        if (sn0[t] != c->s_n0[t]) { rc = 40; goto done; }
        if (c->s_n0[t] < 4) { rc = 41; goto done; }
        if (c->s_cnt[T31][t] != 2 * c->s_n0[t] - 4) { rc = 42; goto done; }
        if (c->s_cnt[T13][(t + T - 1) % T] != c->s_cnt[T31][t]) { rc = 43; goto done; }
    }
    /* vertex stars: face-connected, link Euler characteristic 2 with distinct labels */
    for (int v = 0; v < c->v_hi; v++) {
        if (!c->valive[v]) continue;
        unsigned st = ++c->stamp;
        if (st == 0) { memset(c->tstamp, 0, sizeof(unsigned) * (size_t)c->cap_t); st = ++c->stamp; }
        unsigned vs = ++c->vstampc;
        if (vs == 0) { memset(c->vstamp, 0, sizeof(unsigned) * (size_t)c->cap_v); vs = ++c->vstampc; }
        int sp = 0, reached = 0, nnb = 0;
        int t0 = c->vtet[v];
        c->stack[sp++] = t0; c->tstamp[t0] = st;
        while (sp) {
            int t = c->stack[--sp];
            reached++;
            const int *tv = c->tv + 4 * t;
            for (int j = 0; j < 4; j++) {
                if (tv[j] == v) continue;
                if (c->vstamp[tv[j]] != vs) { c->vstamp[tv[j]] = vs; nnb++; }
                int nb = c->tn[4 * t + j];
                if (c->tstamp[nb] != st) { c->tstamp[nb] = st; c->stack[sp++] = nb; }
            }
        }
        if (reached != c->vord[v]) { rc = 50; goto done; }
        if (c->vord[v] % 2 != 0 || nnb != 2 + c->vord[v] / 2) { rc = 51; goto done; }
    }
    /* edge rings: closed, length >= 3, distinct ring vertices */
    for (int t = 0; t < c->t_hi; t++) {
        if (c->ttype[t] == 0) continue;
        const int *tv = c->tv + 4 * t;
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            int x = tv[i], y = tv[j];
            int p = -1, q = -1;
            for (int k = 0; k < 4; k++) if (k != i && k != j) { if (p < 0) p = tv[k]; else q = tv[k]; }
            unsigned vs = ++c->vstampc;
            if (vs == 0) { memset(c->vstamp, 0, sizeof(unsigned) * (size_t)c->cap_v); vs = ++c->vstampc; }
            int cur = t, from = p, to = q, len = 0;
            for (;;) {
                if (c->vstamp[from] == vs) { rc = 60; goto done; }
                c->vstamp[from] = vs;
                len++;
                if (len > c->cap_t) { rc = 61; goto done; }
                int k = idx_of(c->tv + 4 * cur, from);
                if (k < 0) { rc = 62; goto done; }
                int nb = c->tn[4 * cur + k];
                const int *nv = c->tv + 4 * nb;
                int r = -1;
                for (int m = 0; m < 4; m++) if (nv[m] != x && nv[m] != y && nv[m] != to) r = nv[m];
                if (r < 0 || idx_of(nv, x) < 0 || idx_of(nv, y) < 0 || idx_of(nv, to) < 0) { rc = 63; goto done; }
                cur = nb; from = to; to = r;
                if (cur == t) break;
            }
            if (len < 3) { rc = 64; goto done; }
        }
    }
done:
    free(scnt); free(vord2); free(vsc2); free(vsc3); free(sn0);
    return rc;
}

/* ------------------------------------------------- dual-graph observables */
/* BFS shells on the dual graph (tetrahedron adjacency) from each origin.
 * out[k*(rmax+1)+r] = number of tetrahedra at dual distance r from origin k. */
EXPORT int cdt_balls(CDT *c, const int *origins, int norig, int rmax, int64_t *out) {
    int *dist = (int *)malloc(sizeof(int) * (size_t)c->t_hi);
    if (!dist) return ERR_CAP;
    for (int k = 0; k < norig; k++) {
        int o = origins[k];
        if (o < 0 || o >= c->t_hi || c->ttype[o] == 0) { free(dist); return ERR_ARG; }
        int64_t *sh = out + (size_t)k * (size_t)(rmax + 1);
        for (int r = 0; r <= rmax; r++) sh[r] = 0;
        unsigned st = ++c->stamp;
        if (st == 0) { memset(c->tstamp, 0, sizeof(unsigned) * (size_t)c->cap_t); st = ++c->stamp; }
        int head = 0, tail = 0;
        c->stack[tail++] = o; c->tstamp[o] = st; dist[o] = 0;
        while (head < tail) {
            int t = c->stack[head++];
            int d = dist[t];
            if (d <= rmax) sh[d]++;
            if (d >= rmax) continue;
            for (int j = 0; j < 4; j++) {
                int nb = c->tn[4 * t + j];
                if (c->tstamp[nb] != st) { c->tstamp[nb] = st; dist[nb] = d + 1; c->stack[tail++] = nb; }
            }
        }
    }
    free(dist);
    return 0;
}

/* Return probability of the (lazy) simple random walk on the dual graph.
 * p_{s+1}(j) = lazy*p_s(j) + (1-lazy)/4 * sum_{nb} p_s(nb).
 * out[k*(smax+1)+s] = p_s(origin_k | start at origin_k). */
EXPORT int cdt_diffuse(CDT *c, const int *origins, int norig, int smax, double lazy, double *out) {
    int n = n3_of(c);
    int *map = (int *)malloc(sizeof(int) * (size_t)c->t_hi);
    int *nbr = (int *)malloc(sizeof(int) * 4 * (size_t)n);
    double *p = (double *)malloc(sizeof(double) * (size_t)n);
    double *q = (double *)malloc(sizeof(double) * (size_t)n);
    if (!map || !nbr || !p || !q) { free(map); free(nbr); free(p); free(q); return ERR_CAP; }
    int m = 0;
    for (int t = 0; t < c->t_hi; t++) map[t] = (c->ttype[t] != 0) ? m++ : -1;
    for (int t = 0; t < c->t_hi; t++) {
        if (map[t] < 0) continue;
        for (int j = 0; j < 4; j++) nbr[4 * map[t] + j] = map[c->tn[4 * t + j]];
    }
    double w = (1.0 - lazy) * 0.25;
    int rc = 0;
    for (int k = 0; k < norig; k++) {
        int o = origins[k];
        if (o < 0 || o >= c->t_hi || map[o] < 0) { rc = ERR_ARG; break; }
        int oi = map[o];
        double *res = out + (size_t)k * (size_t)(smax + 1);
        for (int i = 0; i < n; i++) p[i] = 0.0;
        p[oi] = 1.0; res[0] = 1.0;
        for (int s = 1; s <= smax; s++) {
            for (int i = 0; i < n; i++) {
                const int *nb = nbr + 4 * i;
                q[i] = lazy * p[i] + w * (p[nb[0]] + p[nb[1]] + p[nb[2]] + p[nb[3]]);
            }
            double *tmp = p; p = q; q = tmp;
            res[s] = p[oi];
        }
    }
    free(map); free(nbr); free(p); free(q);
    return rc;
}

EXPORT int cdt_version(void) { return 2; }
"""
# <<< C_SOURCE

_LIB = None
_LIB_INFO = {}


def _read_c_source():
    """The embedded C_SOURCE is the single source of truth; it is written to
    lemmas/_build/cdt21/cdt21_core.c whenever the file is missing or differs."""
    src = C_SOURCE.encode("ascii")
    os.makedirs(BUILD_DIR, exist_ok=True)
    cur = None
    if os.path.isfile(C_SOURCE_PATH):
        with open(C_SOURCE_PATH, "rb") as fh:
            cur = fh.read().replace(b"\r\n", b"\n")
    if cur != src:
        tmp = C_SOURCE_PATH + ".tmp%d" % os.getpid()
        with open(tmp, "wb") as fh:
            fh.write(src)
        os.replace(tmp, C_SOURCE_PATH)
    return src


def build_core(allow_compile=True):
    """Compile (if needed) and load the C core.  No fallback: a missing compiler
    or a failed compile raises CoreError."""
    global _LIB, _LIB_INFO
    if _LIB is not None:
        return _LIB
    src = _read_c_source()
    sha = hashlib.sha256(src + " ".join(GCC_FLAGS).encode()).hexdigest()
    ext = ".dll" if os.name == "nt" else ".so"
    dll = os.path.join(BUILD_DIR, "cdt21_core_%s%s" % (sha[:12], ext))
    if not os.path.isfile(dll):
        if not allow_compile:
            raise CoreError("compiled core %s missing in worker process" % dll)
        tmp = dll + ".tmp%d" % os.getpid()
        cmd = ["gcc"] + GCC_FLAGS + ["-o", tmp, C_SOURCE_PATH]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
        except FileNotFoundError as exc:
            raise CoreError("gcc not found on PATH; the compiled core is required") from exc
        if proc.returncode != 0 or not os.path.isfile(tmp):
            raise CoreError("gcc failed (rc=%d): %s" % (proc.returncode, proc.stderr[-2000:]))
        try:
            os.replace(tmp, dll)
        except OSError as exc:
            # another process built and loaded the identical (hash-named) library first
            if not os.path.isfile(dll):
                raise CoreError("could not install compiled core: %s" % exc) from exc
            try:
                os.remove(tmp)
            except OSError as exc2:
                print("note: could not remove temporary build file %s (%s)" % (tmp, exc2))
    try:
        lib = ctypes.CDLL(dll)
    except OSError as exc:
        raise CoreError("could not load compiled core %s: %s" % (dll, exc)) from exc
    I, D, P = ctypes.c_int, ctypes.c_double, ctypes.c_void_p
    I64 = ctypes.c_int64
    PI, PD, PI64 = ctypes.POINTER(I), ctypes.POINTER(D), ctypes.POINTER(I64)
    lib.cdt_create.restype = P
    lib.cdt_create.argtypes = [I, I, I, ctypes.c_uint64]
    lib.cdt_free.restype = None
    lib.cdt_free.argtypes = [P]
    lib.cdt_seed.restype = None
    lib.cdt_seed.argtypes = [P, ctypes.c_uint64]
    lib.cdt_set_params.restype = I
    lib.cdt_set_params.argtypes = [P, D, D, D, I, I, I, I, PD]
    lib.cdt_set_vertex_rule.restype = I
    lib.cdt_set_vertex_rule.argtypes = [P, I]
    lib.cdt_sample_macro.restype = I
    lib.cdt_sample_macro.argtypes = [P, I, I64, PI]
    lib.cdt_force_move.restype = I
    lib.cdt_force_move.argtypes = [P, I, I, I, PI]
    lib.cdt_sweep.restype = I
    lib.cdt_sweep.argtypes = [P, I64]
    lib.cdt_seed_slice.restype = I
    lib.cdt_seed_slice.argtypes = [P, I, I]
    lib.cdt_counts.restype = None
    lib.cdt_counts.argtypes = [P, PI64]
    lib.cdt_stats.restype = None
    lib.cdt_stats.argtypes = [P, PI64]
    lib.cdt_reset_stats.restype = None
    lib.cdt_reset_stats.argtypes = [P]
    lib.cdt_profile.restype = None
    lib.cdt_profile.argtypes = [P, PI]
    lib.cdt_dump.restype = I
    lib.cdt_dump.argtypes = [P, PI, PI, PI, PI, PI]
    lib.cdt_dump_vertices.restype = I
    lib.cdt_dump_vertices.argtypes = [P, PI, PI, PI, PI]
    lib.cdt_load.restype = I
    lib.cdt_load.argtypes = [P, I, PI, PI, PI, I, PI]
    lib.cdt_audit.restype = I
    lib.cdt_audit.argtypes = [P]
    lib.cdt_balls.restype = I
    lib.cdt_balls.argtypes = [P, PI, I, I, PI64]
    lib.cdt_diffuse.restype = I
    lib.cdt_diffuse.argtypes = [P, PI, I, I, D, PD]
    lib.cdt_version.restype = I
    lib.cdt_version.argtypes = []
    if lib.cdt_version() != 2:
        raise CoreError("unexpected core version")
    _LIB = lib
    _LIB_INFO = {"dll": os.path.basename(dll), "c_source_sha256": hashlib.sha256(src).hexdigest(),
                 "gcc_flags": GCC_FLAGS}
    return lib


def _ip(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


class Core:
    """Thin ctypes wrapper around one triangulation held by the C core."""

    def __init__(self, T, cap_t, cap_v, seed):
        self.lib = build_core(allow_compile=False) if _LIB is None else _LIB
        self.T = int(T)
        self.cap_t = int(cap_t)
        self.cap_v = int(cap_v)
        self.h = self.lib.cdt_create(self.T, self.cap_t, self.cap_v, ctypes.c_uint64(int(seed)))
        if not self.h:
            raise CoreError("cdt_create failed (T=%d cap_t=%d cap_v=%d)" % (T, cap_t, cap_v))
        self.params = None
        self.vertex_rule = 0

    def close(self):
        if self.h:
            self.lib.cdt_free(self.h)
            self.h = None

    def __del__(self):
        h = getattr(self, "h", None)
        lib = getattr(self, "lib", None)
        if h and lib is not None:
            lib.cdt_free(h)
            self.h = None

    def load(self, tv, types, times, vtimes):
        tv = np.ascontiguousarray(tv, dtype=np.int32).reshape(-1, 4)
        types = np.ascontiguousarray(types, dtype=np.int32)
        times = np.ascontiguousarray(times, dtype=np.int32)
        vtimes = np.ascontiguousarray(vtimes, dtype=np.int32)
        rc = self.lib.cdt_load(self.h, len(types), _ip(tv), _ip(types), _ip(times), len(vtimes), _ip(vtimes))
        if rc != 0:
            raise CoreError("cdt_load failed rc=%d" % rc)

    def set_params(self, k0, k3, eps=0.0, target=0, fixmode=0, n3_hard_max=0, n0_hard_max=0, mix=DEFAULT_MIX):
        p = (ctypes.c_double * 5)(*[float(x) for x in mix])
        rc = self.lib.cdt_set_params(self.h, float(k0), float(k3), float(eps), int(target), int(fixmode),
                                     int(n3_hard_max), int(n0_hard_max), p)
        if rc != 0:
            raise CoreError("cdt_set_params failed rc=%d" % rc)
        self.params = dict(k0=float(k0), k3=float(k3), eps=float(eps), target=int(target), fixmode=int(fixmode),
                           n3_hard_max=int(n3_hard_max), n0_hard_max=int(n0_hard_max), mix=tuple(float(x) for x in mix))

    def set_k3(self, k3):
        q = dict(self.params)
        q["k3"] = float(k3)
        self.set_params(**q)

    def set_vertex_rule(self, rule):
        """0: uniform labelled measure (default); 1: acceptance rule of the public
        3d-cdt code (convention checks only)."""
        rc = self.lib.cdt_set_vertex_rule(self.h, int(rule))
        if rc != 0:
            raise CoreError("cdt_set_vertex_rule failed rc=%d" % rc)
        self.vertex_rule = int(rule)

    def sample_macro(self, nsamp, stride):
        """nsamp samples of (N0(t), N22(t)), 'stride' attempted moves apart."""
        out = np.zeros((int(nsamp), 2 * self.T), dtype=np.int32)
        rc = self.lib.cdt_sample_macro(self.h, int(nsamp), ctypes.c_int64(int(stride)), _ip(out))
        if rc != 0:
            raise CoreError("cdt_sample_macro failed rc=%d" % rc)
        return out

    def sweep(self, nattempts):
        rc = self.lib.cdt_sweep(self.h, ctypes.c_int64(int(nattempts)))
        if rc != 0:
            raise CoreError("cdt_sweep failed rc=%d (capacity or internal error)" % rc)

    def seed_slice(self, t, n_adds):
        rc = self.lib.cdt_seed_slice(self.h, int(t), int(n_adds))
        if rc != n_adds:
            raise CoreError("cdt_seed_slice failed rc=%d" % rc)

    def counts(self):
        out = (ctypes.c_int64 * 8)()
        self.lib.cdt_counts(self.h, out)
        n0, n31, n13, n22 = int(out[0]), int(out[1]), int(out[2]), int(out[3])
        return {"N0": n0, "N31": n31, "N13": n13, "N22": n22, "N3": n31 + n13 + n22,
                "t_hi": int(out[4]), "v_hi": int(out[5]), "err": int(out[6])}

    def stats(self):
        out = (ctypes.c_int64 * 15)()
        self.lib.cdt_stats(self.h, out)
        return {"proposed": [int(out[i]) for i in range(5)], "accepted": [int(out[5 + i]) for i in range(5)],
                "geom_rejected": [int(out[10 + i]) for i in range(5)]}

    def reset_stats(self):
        self.lib.cdt_reset_stats(self.h)

    def profile(self):
        out = np.zeros(4 * self.T, dtype=np.int32)
        self.lib.cdt_profile(self.h, _ip(out))
        out = out.reshape(4, self.T)
        return {"N0": out[0].copy(), "N31": out[1].copy(), "N13": out[2].copy(), "N22": out[3].copy()}

    def dump(self):
        c = self.counts()
        n = c["N3"]
        ids = np.zeros(n, dtype=np.int32)
        tv = np.zeros((n, 4), dtype=np.int32)
        tn = np.zeros((n, 4), dtype=np.int32)
        ty = np.zeros(n, dtype=np.int32)
        tm = np.zeros(n, dtype=np.int32)
        m = self.lib.cdt_dump(self.h, _ip(ids), _ip(tv), _ip(tn), _ip(ty), _ip(tm))
        if m != n:
            raise CoreError("cdt_dump count mismatch %d != %d" % (m, n))
        nv = c["N0"]
        vid = np.zeros(nv, dtype=np.int32)
        vt = np.zeros(nv, dtype=np.int32)
        vo = np.zeros(nv, dtype=np.int32)
        vs = np.zeros(nv, dtype=np.int32)
        mv = self.lib.cdt_dump_vertices(self.h, _ip(vid), _ip(vt), _ip(vo), _ip(vs))
        if mv != nv:
            raise CoreError("cdt_dump_vertices count mismatch %d != %d" % (mv, nv))
        return {"T": self.T, "ids": ids, "tv": tv, "tn": tn, "type": ty, "time": tm,
                "vid": vid, "vtime": vt, "vord": vo, "vsc": vs}

    def audit(self):
        return int(self.lib.cdt_audit(self.h))

    def force_move(self, kind, loc, i=0):
        info = (ctypes.c_int * 2)(-1, -1)
        rc = self.lib.cdt_force_move(self.h, int(kind), int(loc), int(i), info)
        if rc < 0:
            raise CoreError("cdt_force_move failed rc=%d" % rc)
        return rc, (int(info[0]), int(info[1]))

    def balls(self, origins, rmax):
        origins = np.ascontiguousarray(origins, dtype=np.int32)
        out = np.zeros((len(origins), rmax + 1), dtype=np.int64)
        rc = self.lib.cdt_balls(self.h, _ip(origins), len(origins), int(rmax),
                                out.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)))
        if rc != 0:
            raise CoreError("cdt_balls failed rc=%d" % rc)
        return out

    def diffuse(self, origins, smax, lazy=0.0):
        origins = np.ascontiguousarray(origins, dtype=np.int32)
        out = np.zeros((len(origins), smax + 1), dtype=np.float64)
        rc = self.lib.cdt_diffuse(self.h, _ip(origins), len(origins), int(smax), float(lazy),
                                  out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        if rc != 0:
            raise CoreError("cdt_diffuse failed rc=%d" % rc)
        return out


# ----------------------------------------------------------------------------
# Initial configuration: T tetrahedron-boundary slices, staircase prism filling
# ----------------------------------------------------------------------------
def minimal_configuration(T):
    """Minimal S^2 x S^1 causal triangulation in the combinatorial ensemble:
    every slice is the boundary of a tetrahedron (4 vertices, 4 triangles) and
    every sandwich is the product triangulation (staircase decomposition of
    triangle x interval): 12 tetrahedra per sandwich (4+4+4)."""
    if T < 3:
        raise ValueError("T >= 3 is required for a simplicial complex with periodic time")
    tv, ty, tm = [], [], []
    for t in range(T):
        lo = [4 * t + i for i in range(4)]
        hi = [4 * ((t + 1) % T) + i for i in range(4)]
        for (i, j, k) in itertools.combinations(range(4), 3):
            tv.append((lo[i], lo[j], lo[k], hi[k])); ty.append(T31); tm.append(t)
            tv.append((lo[i], lo[j], hi[j], hi[k])); ty.append(T22); tm.append(t)
            tv.append((lo[i], hi[i], hi[j], hi[k])); ty.append(T13); tm.append(t)
    vt = [v // 4 for v in range(4 * T)]
    return np.array(tv, dtype=np.int32), np.array(ty, dtype=np.int32), np.array(tm, dtype=np.int32), \
        np.array(vt, dtype=np.int32)


def new_core(T, target, seed, cap_factor=2.0):
    cap_t = int(max(4096, cap_factor * target + 4096))
    core = Core(T, cap_t, cap_t // 2 + 64, seed)
    tv, ty, tm, vt = minimal_configuration(T)
    core.load(tv, ty, tm, vt)
    rc = core.audit()
    if rc != 0:
        raise CoreError("initial configuration fails the core audit rc=%d" % rc)
    return core


# ----------------------------------------------------------------------------
# Independent audit (pure Python, uses only the vertex lists of a dump)
# ----------------------------------------------------------------------------
class _UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        p = self.p
        if x not in p:
            p[x] = x
            return x
        r = x
        while p[r] != r:
            r = p[r]
        while p[x] != r:
            p[x], x = r, p[x]
        return r

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[ra] = rb

    def ncomp(self):
        return len({self.find(x) for x in list(self.p)})


def _closed_surface_check(tris, what):
    """tris: list of sorted vertex triples.  Checks: no duplicate triangles,
    every edge in exactly two triangles, connected, every vertex link a single
    cycle; returns (V, E, F, chi)."""
    if len(set(tris)) != len(tris):
        raise AuditError("%s: duplicate triangles" % what)
    ecount = Counter()
    vtri = defaultdict(list)
    uf = _UF()
    for tr in tris:
        a, b, c = tr
        ecount[(a, b)] += 1; ecount[(a, c)] += 1; ecount[(b, c)] += 1
        vtri[a].append(tr); vtri[b].append(tr); vtri[c].append(tr)
        uf.union(a, b); uf.union(b, c)
    if any(n != 2 for n in ecount.values()):
        raise AuditError("%s: an edge is not in exactly two triangles" % what)
    if uf.ncomp() != 1:
        raise AuditError("%s: surface not connected" % what)
    for v, lst in vtri.items():
        # link of v: edges (the two other vertices of each triangle) must form one cycle
        deg = Counter()
        luf = _UF()
        for tr in lst:
            o = [x for x in tr if x != v]
            deg[o[0]] += 1; deg[o[1]] += 1
            luf.union(o[0], o[1])
        if any(d != 2 for d in deg.values()) or luf.ncomp() != 1 or len(deg) != len(lst) or len(lst) < 3:
            raise AuditError("%s: link of vertex %d is not a single cycle" % (what, v))
    V, E, F = len(vtri), len(ecount), len(tris)
    return V, E, F, V - E + F


def py_audit(dump, check_adjacency=True):
    """Independent audit of a dumped triangulation.  Uses only vertex lists,
    vertex times and (optionally, for comparison) the core's adjacency table.
    Raises AuditError on the first violation; returns the counts."""
    T = int(dump["T"])
    tv = [tuple(int(x) for x in row) for row in dump["tv"]]
    ty = [int(x) for x in dump["type"]]
    tm = [int(x) for x in dump["time"]]
    vtime = {int(v): int(t) for v, t in zip(dump["vid"], dump["vtime"])}
    N3 = len(tv)
    if T < 3:
        raise AuditError("T < 3")
    # 1. causal typing and ordering convention
    n_by = Counter()
    for k in range(N3):
        vs = tv[k]
        if len(set(vs)) != 4:
            raise AuditError("tet %d has repeated vertices" % k)
        for v in vs:
            if v not in vtime:
                raise AuditError("tet %d references dead vertex %d" % (k, v))
        nlow = {T31: 3, T13: 1, T22: 2}.get(ty[k])
        if nlow is None:
            raise AuditError("bad type")
        for i, v in enumerate(vs):
            want = tm[k] if i < nlow else (tm[k] + 1) % T
            if vtime[v] != want:
                raise AuditError("tet %d: vertex time inconsistent with type" % k)
        n_by[ty[k]] += 1
    if len({tuple(sorted(vs)) for vs in tv}) != N3:
        raise AuditError("duplicate tetrahedra")
    # 2. triangles: each in exactly two tetrahedra
    faces = defaultdict(list)
    for k, vs in enumerate(tv):
        for i in range(4):
            faces[tuple(sorted(vs[:i] + vs[i + 1:]))].append((k, i))
    if any(len(lst) != 2 for lst in faces.values()):
        raise AuditError("a triangle is not shared by exactly two tetrahedra")
    # 3. f-vector and Euler / Dehn-Sommerville relations
    edges = defaultdict(list)
    star = defaultdict(list)
    for k, vs in enumerate(tv):
        s = sorted(vs)
        for i in range(4):
            star[s[i]].append(k)
            for j in range(i + 1, 4):
                edges[(s[i], s[j])].append(k)
    N0, N1, N2 = len(star), len(edges), len(faces)
    if N0 != len(vtime):
        raise AuditError("live vertex not used by any tetrahedron")
    chi = N0 - N1 + N2 - N3
    if chi != 0:
        raise AuditError("Euler characteristic %d != 0" % chi)
    if N2 != 2 * N3:
        raise AuditError("N2 != 2 N3")
    if N1 != N0 + N3:
        raise AuditError("N1 != N0 + N3")
    # 4. vertex links are 2-spheres
    for v, lst in star.items():
        link = [tuple(sorted(x for x in tv[k] if x != v)) for k in lst]
        V, E, F, lchi = _closed_surface_check(link, "link of vertex %d" % v)
        if lchi != 2:
            raise AuditError("link of vertex %d has Euler characteristic %d" % (v, lchi))
    # 5. edge links are circles
    for e, lst in edges.items():
        deg = Counter()
        uf = _UF()
        for k in lst:
            o = [x for x in tv[k] if x != e[0] and x != e[1]]
            deg[o[0]] += 1; deg[o[1]] += 1
            uf.union(o[0], o[1])
        if len(lst) < 3 or any(d != 2 for d in deg.values()) or uf.ncomp() != 1 or len(deg) != len(lst):
            raise AuditError("link of edge %s is not a circle" % (e,))
    # 6. slices are 2-spheres; N31(t) = N13(t-1) = N2s(t) = 2 N0s(t) - 4
    n0s = Counter(vtime.values())
    up = defaultdict(list)
    dn = defaultdict(list)
    for k, vs in enumerate(tv):
        if ty[k] == T31:
            up[tm[k]].append(tuple(sorted(vs[:3])))
        elif ty[k] == T13:
            dn[(tm[k] + 1) % T].append(tuple(sorted(vs[1:])))
    slice_n2 = []
    for t in range(T):
        if sorted(up[t]) != sorted(dn[t]):
            raise AuditError("slice %d: (3,1) bases and (1,3) tops differ" % t)
        V, E, F, schi = _closed_surface_check(up[t], "slice %d" % t)
        if schi != 2:
            raise AuditError("slice %d: Euler characteristic %d != 2" % (t, schi))
        if V != n0s[t]:
            raise AuditError("slice %d: vertex count mismatch" % t)
        if F != 2 * V - 4:
            raise AuditError("slice %d: N2 != 2 N0 - 4" % t)
        slice_n2.append(F)
    if n_by[T31] != n_by[T13] or n_by[T31] != sum(slice_n2):
        raise AuditError("N31 != N13 or != sum of slice areas")
    # 7. the core's adjacency table agrees with the adjacency derived here
    if check_adjacency:
        idmap = {int(s): k for k, s in enumerate(dump["ids"])}
        tn = dump["tn"]
        for f, lst in faces.items():
            (k1, i1), (k2, i2) = lst
            if idmap.get(int(tn[k1][i1])) != k2 or idmap.get(int(tn[k2][i2])) != k1:
                raise AuditError("core adjacency disagrees with vertex-derived adjacency")
        # vertex order and spatial coordination number
        vord = {int(v): int(o) for v, o in zip(dump["vid"], dump["vord"])}
        vsc = {int(v): int(o) for v, o in zip(dump["vid"], dump["vsc"])}
        sdeg = Counter()
        for t in range(T):
            for tr in up[t]:
                for x in tr:
                    sdeg[x] += 1
        for v, lst in star.items():
            if vord[v] != len(lst) or vsc[v] != sdeg[v]:
                raise AuditError("core vertex order / spatial coordination disagrees")
    return {"N0": N0, "N1": N1, "N2": N2, "N3": N3, "N31": n_by[T31], "N13": n_by[T13], "N22": n_by[T22],
            "chi": chi, "slice_N2": slice_n2}


def labelled_complex(dump):
    """Vertex-labelled abstract complex of a dump: (frozenset of sorted vertex
    4-tuples, tuple of (vertex, time)).  Independent of tetrahedron slot ids
    and of the internal vertex ordering."""
    tets = frozenset(tuple(sorted(int(x) for x in row)) for row in dump["tv"])
    vt = tuple(sorted((int(v), int(t)) for v, t in zip(dump["vid"], dump["vtime"])))
    return tets, vt


# ----------------------------------------------------------------------------
# Independent reference engine (pure Python, set based) for exhaustive checks
# ----------------------------------------------------------------------------
class RefState:
    """Abstract simplicial complex: frozenset of frozensets of vertex labels,
    plus the time label of every vertex.  No adjacency, no ordering."""
    __slots__ = ("T", "tets", "vt")

    def __init__(self, T, tets, vt):
        self.T = T
        self.tets = frozenset(tets)
        self.vt = dict(vt)

    @staticmethod
    def from_dump(dump):
        return RefState(int(dump["T"]), [frozenset(int(x) for x in row) for row in dump["tv"]],
                        {int(v): int(t) for v, t in zip(dump["vid"], dump["vtime"])})

    def split(self, tet):
        """(lower vertices, upper vertices, lower time)"""
        T, vt = self.T, self.vt
        times = {vt[v] for v in tet}
        if len(times) != 2:
            return None
        t1, t2 = sorted(times)
        if (t1 + 1) % T == t2:
            lo_t = t1
        elif (t2 + 1) % T == t1:
            lo_t = t2
        else:
            return None
        lo = tuple(sorted(v for v in tet if vt[v] == lo_t))
        hi = tuple(sorted(v for v in tet if vt[v] != lo_t))
        return lo, hi, lo_t

    def to_dump(self):
        tv, ty, tm = [], [], []
        for tet in sorted(tuple(sorted(x)) for x in self.tets):
            sp = self.split(frozenset(tet))
            if sp is None:
                return None
            lo, hi, lo_t = sp
            tv.append(lo + hi)
            ty.append({3: T31, 1: T13, 2: T22}[len(lo)])
            tm.append(lo_t)
        vid = sorted(self.vt)
        n = len(tv)
        return {"T": self.T, "ids": np.arange(n), "tv": np.array(tv, dtype=np.int64).reshape(n, 4),
                "tn": None, "type": np.array(ty), "time": np.array(tm), "vid": np.array(vid),
                "vtime": np.array([self.vt[v] for v in vid]), "vord": None, "vsc": None}

    def counts(self):
        n = Counter()
        for tet in self.tets:
            lo, hi, _ = self.split(tet)
            n[len(lo)] += 1
        return {"N0": len(self.vt), "N3": len(self.tets), "N31": n[3], "N13": n[1], "N22": n[2]}


def ref_is_valid(S):
    """Full, rule-independent validity: simplicial 3-manifold with S^2 slices
    and consistent causal structure (via py_audit on the vertex lists)."""
    used = set()
    for tet in S.tets:
        used |= tet
    if used != set(S.vt):
        return False
    d = S.to_dump()
    if d is None:
        return False
    try:
        py_audit(d, check_adjacency=False)
    except AuditError:
        return False
    return True


def ref_outcomes(S, verify_rules=False, kinds=None):
    """Enumerate every selection outcome of the Monte Carlo proposal scheme on
    state S and return a list of (kind, selection, new RefState) for the
    outcomes that are geometrically allowed.  kind in MOVE_NAMES; selection is
    (frozenset(tetrahedron), selected vertex) or ("v", vertex) for del62.
    Selection outcomes (all equally likely within a kind):
      add26   : one per (3,1) tetrahedron
      del62   : one per vertex
      flip44  : one per ((3,1) tetrahedron, base vertex)
      shift23 : one per ((3,1), base vertex) and one per ((1,3), top vertex)
      ishift32: one per ((3,1), base vertex) and one per ((1,3), top vertex)
    The allowed-move rules are stated here in bistellar form ("the new minimal
    simplex is not yet in the complex"), coded independently of the C core.
    With verify_rules=True every structurally possible candidate is ALSO
    checked by the full manifold audit, and the verdicts must agree."""
    vt = S.vt
    out = []
    want = set(MOVE_NAMES) if kinds is None else set(kinds)
    edges = set()
    vstar = defaultdict(list)
    for tet in S.tets:
        for pair in itertools.combinations(sorted(tet), 2):
            edges.add(pair)
        for v in tet:
            vstar[v].append(tet)
    info = {tet: S.split(tet) for tet in S.tets}
    n0s = Counter(vt.values())
    fresh = max(vt) + 1

    def tets_with(sub):
        sub = frozenset(sub)
        first = next(iter(sub))
        return [tet for tet in vstar[first] if sub <= tet]

    def emit(kind, sel, rule_ok, removed, added, newvt=None):
        if not rule_ok and not verify_rules:
            return
        tets = (set(S.tets) - set(removed)) | {frozenset(a) for a in added}
        S2 = RefState(S.T, tets, newvt if newvt is not None else vt)
        if verify_rules:
            valid = (len(tets) == len(S.tets) - len(removed) + len(added)) and ref_is_valid(S2)
            if valid != rule_ok:
                raise AuditError("allowed-move rule disagrees with the full manifold audit for %s" % kind)
        if rule_ok:
            out.append((kind, sel, S2))

    for tet in S.tets:
        lo, hi, lo_t = info[tet]
        if len(lo) == 3:
            (u,) = hi
            if "add26" in want:
                below = [x for x in tets_with(lo) if x != tet]
                assert len(below) == 1
                (d,) = tuple(below[0] - frozenset(lo))
                a, b, c = lo
                nvt = dict(vt)
                nvt[fresh] = lo_t
                added = [(fresh, b, c, u), (a, fresh, c, u), (a, b, fresh, u),
                         (fresh, b, c, d), (a, fresh, c, d), (a, b, fresh, d)]
                emit("add26", (tet, None), True, [tet, below[0]], added, nvt)
            for bsel in lo:
                e = tuple(x for x in lo if x != bsel)
                if "flip44" in want:
                    around = tets_with(e)
                    if len(around) == 4:
                        others = set()
                        for x in around:
                            others |= x
                        others -= set(e)
                        same = [x for x in others if vt[x] == lo_t]
                        if len(same) == 2 and len(others) == 4:
                            dsel = [x for x in same if x != bsel][0]
                            rest = [x for x in others if x not in same]
                            rule = tuple(sorted((bsel, dsel))) not in edges
                            added = [(bsel, dsel, e[0], rest[0]), (bsel, dsel, e[1], rest[0]),
                                     (bsel, dsel, e[0], rest[1]), (bsel, dsel, e[1], rest[1])]
                            emit("flip44", (tet, bsel), rule, around, added)
                if "shift23" in want:
                    face = frozenset(e) | {u}
                    nb = [x for x in tets_with(face) if x != tet]
                    assert len(nb) == 1
                    if len(info[nb[0]][0]) == 2:
                        (x,) = tuple(nb[0] - face)
                        rule = tuple(sorted((bsel, x))) not in edges
                        added = [(bsel, x) + pr for pr in itertools.combinations(sorted(face), 2)]
                        emit("shift23", (tet, bsel), rule, [tet, nb[0]], added)
                if "ishift32" in want:
                    around = tets_with((bsel, u))
                    if len(around) == 3 and sorted(len(info[x][0]) for x in around) == [2, 2, 3]:
                        tri = set()
                        for x in around:
                            tri |= x
                        tri -= {bsel, u}
                        assert len(tri) == 3
                        rule = len(tets_with(tri)) == 0
                        added = [tuple(tri) + (bsel,), tuple(tri) + (u,)]
                        emit("ishift32", (tet, bsel), rule, around, added)
        elif len(lo) == 1:
            (y,) = lo
            for asel in hi:
                e = tuple(x for x in hi if x != asel)
                if "shift23" in want:
                    face = frozenset(e) | {y}
                    nb = [x for x in tets_with(face) if x != tet]
                    assert len(nb) == 1
                    if len(info[nb[0]][0]) == 2:
                        (x,) = tuple(nb[0] - face)
                        rule = tuple(sorted((asel, x))) not in edges
                        added = [(asel, x) + pr for pr in itertools.combinations(sorted(face), 2)]
                        emit("shift23", (tet, asel), rule, [tet, nb[0]], added)
                if "ishift32" in want:
                    around = tets_with((y, asel))
                    if len(around) == 3 and sorted(len(info[x][0]) for x in around) == [1, 2, 2]:
                        tri = set()
                        for x in around:
                            tri |= x
                        tri -= {y, asel}
                        assert len(tri) == 3
                        rule = len(tets_with(tri)) == 0
                        added = [tuple(tri) + (y,), tuple(tri) + (asel,)]
                        emit("ishift32", (tet, asel), rule, around, added)
    if "del62" in want:
        for v in vt:
            around = vstar[v]
            if len(around) != 6:
                continue
            others = set()
            for x in around:
                others |= x
            others.discard(v)
            same = [x for x in others if vt[x] == vt[v]]
            rest = [x for x in others if vt[x] != vt[v]]
            assert len(same) == 3 and len(rest) == 2
            rule = n0s[vt[v]] > 4
            nvt = dict(vt)
            del nvt[v]
            added = [tuple(same) + (rest[0],), tuple(same) + (rest[1],)]
            emit("del62", ("v", v), rule, around, added, nvt)
    return out


def ref_selection_denominators(cnt):
    """Number of equally likely selection outcomes per move kind."""
    return {"add26": cnt["N31"], "del62": cnt["N0"], "flip44": 3 * cnt["N31"],
            "shift23": 6 * cnt["N31"], "ishift32": 6 * cnt["N31"]}


def ref_canon(S):
    """Canonical form under relabellings that preserve the time label of every
    vertex, and the order of the automorphism group (number of root flags that
    reproduce the canonical form)."""
    vt = S.vt
    face_map = defaultdict(list)
    roots = []
    for tet in S.tets:
        for v in tet:
            face_map[tet - {v}].append(tet)
        base = [v for v in tet if vt[v] == 0]
        if len(base) == 3:
            (apex,) = tuple(tet - frozenset(base))
            if vt[apex] == 1 % S.T:
                roots.append((tet, base, apex))
    best, count = None, 0
    ntet = len(S.tets)
    for tet, base, apex in roots:
        for perm in itertools.permutations(base):
            lab = {perm[0]: 0, perm[1]: 1, perm[2]: 2, apex: 3}
            nxt = 4
            seen = {tet}
            queue = [tet]
            qi = 0
            while qi < len(queue):
                cur = queue[qi]; qi += 1
                for v in sorted(cur, key=lab.__getitem__):
                    f = cur - {v}
                    pair = face_map[f]
                    nb = pair[0] if pair[1] is cur or pair[1] == cur else pair[1]
                    if nb in seen:
                        continue
                    (w,) = tuple(nb - f)
                    if w not in lab:
                        lab[w] = nxt; nxt += 1
                    seen.add(nb)
                    queue.append(nb)
            if len(seen) != ntet:
                raise AuditError("dual graph not connected in canonical labelling")
            form = (tuple(sorted(tuple(sorted(lab[v] for v in t)) for t in S.tets)),
                    tuple(t for _, t in sorted((lab[v], vt[v]) for v in vt)))
            if best is None or form < best:
                best, count = form, 1
            elif form == best:
                count += 1
    return best, count


def ref_minimal(T):
    tv, ty, tm, vt = minimal_configuration(T)
    return RefState(T, [frozenset(int(x) for x in row) for row in tv], {i: int(t) for i, t in enumerate(vt)})


def ref_enumerate(T, n3_max, n0_max, verify_rules=True, max_states=20000, kinds=None):
    """Breadth-first enumeration of all isomorphism classes reachable from the
    minimal configuration under the hard caps N3 <= n3_max, N0 <= n0_max."""
    S0 = ref_minimal(T)
    c0, a0 = ref_canon(S0)
    states = {c0: {"rep": S0, "aut": a0, "cnt": S0.counts()}}
    order = [c0]
    trans = defaultdict(Counter)
    qi = 0
    while qi < len(order):
        cA = order[qi]; qi += 1
        SA = states[cA]["rep"]
        for kind, _sel, SB in ref_outcomes(SA, verify_rules=verify_rules, kinds=kinds):
            if len(SB.tets) > n3_max or len(SB.vt) > n0_max:
                continue
            cB, aB = ref_canon(SB)
            if cB not in states:
                states[cB] = {"rep": SB, "aut": aB, "cnt": SB.counts()}
                order.append(cB)
                if len(order) > max_states:
                    raise CoreError("state space larger than max_states")
            trans[(cA, kind)][cB] += 1
    return states, order, trans


# ----------------------------------------------------------------------------
# Move-free enumeration of sandwich fillings (independent of every move routine)
# ----------------------------------------------------------------------------
# Ported from the verifier's sandwich_enum.py / shift_components.py (written by
# the independent verifier from the DEFINITION of the ensemble, see docstring
# section EXACT CENSUS).  Nothing below calls ref_outcomes or the C core.
def mf_sphere(kind):
    """Triangulated 2-spheres with 4 and 5 vertices (unique up to isomorphism)
    and the two combinatorial types with 6 vertices."""
    if kind == 4:
        return [tuple(c) for c in itertools.combinations(range(4), 3)]
    if kind == 5:      # triangular bipyramid: equator 0,1,2, apexes 3,4
        return [(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 1, 4), (1, 2, 4), (0, 2, 4)]
    if kind == "6oct":  # octahedron: antipodal pairs (0,1), (2,3), (4,5)
        return [(a, b, c) for a in (0, 1) for b in (2, 3) for c in (4, 5)]
    if kind == "6b":    # a vertex 5 stacked on face (0,1,3) of the bipyramid
        tr = [t for t in mf_sphere(5) if t != (0, 1, 3)]
        return tr + [(0, 1, 5), (1, 3, 5), (0, 3, 5)]
    raise ValueError(kind)


def mf_nvert(kind):
    return kind if isinstance(kind, int) else 6


def mf_sphere_automorphisms(kind):
    """All vertex permutations preserving the triangle set, each with its
    orientation character (+1 / -1): the sign with which it maps a coherent
    orientation of the sphere to itself."""
    n = mf_nvert(kind)
    tris = mf_sphere(kind)
    tset = {frozenset(t) for t in tris}
    # coherent orientation: propagate over shared edges
    orient = {frozenset(tris[0]): tuple(tris[0])}
    stack = [tuple(tris[0])]
    while stack:
        a, b, c = stack.pop()
        for (x, y) in ((a, b), (b, c), (c, a)):
            # the neighbour across the edge {x,y} must traverse it as (y,x)
            for t in tris:
                ft = frozenset(t)
                if x in ft and y in ft and ft != frozenset((a, b, c)):
                    (z,) = tuple(ft - {x, y})
                    if ft not in orient:
                        orient[ft] = (y, x, z)
                        stack.append((y, x, z))

    def cyc(t):
        i = t.index(min(t))
        return t[i:] + t[:i]

    oset = {cyc(t) for t in orient.values()}
    if len(oset) != len(tris):
        raise AuditError("sphere %s is not coherently orientable" % (kind,))
    out = []
    for p in itertools.permutations(range(n)):
        if {frozenset(p[x] for x in t) for t in tset} != tset:
            continue
        img = {cyc(tuple(p[x] for x in t)) for t in oset}
        if img == oset:
            out.append((p, 1))
        elif {cyc((t[0], t[2], t[1])) for t in img} == oset:
            out.append((p, -1))
        else:
            raise AuditError("automorphism neither preserves nor reverses the orientation")
    return out


def mf_is_disc_with_boundary(link_tris, bnd_edges):
    """link_tris: list of frozensets (triangles); bnd_edges: set of frozenset
    pairs.  True iff the triangles form a triangulated disc (strongly
    connected, Euler characteristic 1, every vertex star a single fan or a
    single cycle) whose boundary is exactly bnd_edges."""
    if not link_tris:
        return False
    if len(set(link_tris)) != len(link_tris):
        return False
    ecount = Counter()
    vstar = defaultdict(list)
    emap = defaultdict(list)
    for i, tr in enumerate(link_tris):
        for pr in itertools.combinations(sorted(tr), 2):
            e = frozenset(pr)
            ecount[e] += 1
            emap[e].append(i)
        for w in tr:
            vstar[w].append(tr)
    if any(c > 2 for c in ecount.values()):
        return False
    if {e for e, c in ecount.items() if c == 1} != bnd_edges:
        return False
    if len(vstar) - len(ecount) + len(link_tris) != 1:
        return False
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for pr in itertools.combinations(sorted(link_tris[i]), 2):
            for j in emap[frozenset(pr)]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
    if len(seen) != len(link_tris):
        return False
    for w, trs in vstar.items():
        adj = defaultdict(list)
        for tr in trs:
            a, b = tuple(tr - {w})
            adj[a].append(b)
            adj[b].append(a)
        if any(len(adj[x]) > 2 for x in adj):
            return False
        deg1 = [x for x in adj if len(adj[x]) == 1]
        if len(deg1) not in (0, 2):
            return False
        start = deg1[0] if deg1 else next(iter(adj))
        seen2 = {start}
        st = [start]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen2:
                    seen2.add(y)
                    st.append(y)
        if len(seen2) != len(adj):
            return False
    return True


def mf_is_manifold_filling(tets, Ltris, Utris, nL):
    """tets: frozensets over lower labels 0..nL-1 and upper labels nL.. ;
    Ltris / Utris: the slice triangles as frozensets in those labels.  True
    iff the link of every vertex is a disc bounded by the link circle of the
    vertex in its own slice."""
    tets = list(tets)
    verts = set()
    for t in tets:
        verts |= t
    for v in verts:
        own = Ltris if v < nL else Utris
        bnd = {frozenset(tr - {v}) for tr in own if v in tr}
        link = [t - {v} for t in tets if v in t]
        if not mf_is_disc_with_boundary(link, bnd):
            return False
    return True


def mf_enumerate_fillings(Lkind, Ukind, mmax, keep=False, apexes=None):
    """All fillings with at most mmax (2,2)-tetrahedra of the sandwich between
    the FIXED labelled spheres L = mf_sphere(Lkind) (labels 0..nL-1) and U =
    mf_sphere(Ukind) (labels nL..nL+nU-1).  A filling is a set of tetrahedra,
    each the join of a simplex of L with a simplex of U, such that every
    triangle of L (U) is the base of exactly one (3,1) ((1,3)), every
    time-like triangle lies in exactly two tetrahedra and every vertex link
    is a disc (mf_is_manifold_filling).
    Search: the (3,1) over the first triangle of L is given each possible
    apex in turn; then the smallest open time-like face is closed by every
    admissible candidate tetrahedron (depth first).  Each filling is produced
    exactly once (docstring, EXACT CENSUS).  apexes: optional subset of upper
    labels for the first apex (used with the automorphism group of U).
    Returns {"by_apex": {apex: {m: count}}, "pseudo_closures": int,
             "fillings": [frozenset of frozensets] (if keep)}."""
    nL, nU = mf_nvert(Lkind), mf_nvert(Ukind)
    Lt, Ut = mf_sphere(Lkind), mf_sphere(Ukind)
    Ltris = [frozenset(t) for t in Lt]
    Utris = [frozenset(x + nL for x in t) for t in Ut]
    Ledges = sorted({pr for t in Lt for pr in itertools.combinations(sorted(t), 2)})
    Uedges = sorted({(a + nL, b + nL) for t in Ut for (a, b) in itertools.combinations(sorted(t), 2)})
    Lset, Uset = set(Ltris), set(Utris)
    upper = list(range(nL, nL + nU))
    lower = list(range(nL))
    kind = {}
    for tr in Ltris:
        for u in upper:
            kind[tr | {u}] = 1
    for tr in Utris:
        for d in lower:
            kind[tr | {d}] = 2
    for e in Ledges:
        for f in Uedges:
            kind[frozenset(e) | frozenset(f)] = 3
    faces_of = {}
    by_face = defaultdict(list)
    spatial = {}
    for t, k in kind.items():
        fs = []
        for v in t:
            f = t - {v}
            if f in Lset or f in Uset:
                spatial[t] = f
                continue
            fs.append(tuple(sorted(f)))
        faces_of[t] = fs
        for f in fs:
            by_face[f].append(t)
    chosen = set()
    fcount = defaultdict(int)
    covered = set()
    open_faces = set()
    state = {"n22": 0, "pseudo": 0, "res": Counter()}
    kept = []
    n_spatial = len(Ltris) + len(Utris)

    def add(t):
        chosen.add(t)
        if kind[t] == 3:
            state["n22"] += 1
        else:
            covered.add(spatial[t])
        for f in faces_of[t]:
            fcount[f] += 1
            if fcount[f] == 1:
                open_faces.add(f)
            else:
                open_faces.discard(f)

    def remove(t):
        chosen.discard(t)
        if kind[t] == 3:
            state["n22"] -= 1
        else:
            covered.discard(spatial[t])
        for f in faces_of[t]:
            fcount[f] -= 1
            if fcount[f] == 1:
                open_faces.add(f)
            else:
                open_faces.discard(f)

    def ok_to_add(t):
        if t in chosen:
            return False
        if kind[t] == 3:
            if state["n22"] >= mmax:
                return False
        elif spatial[t] in covered:
            return False
        for f in faces_of[t]:
            if fcount[f] >= 2:
                return False
        return True

    def search():
        if not open_faces:
            if len(covered) == n_spatial:
                state["pseudo"] += 1
                if mf_is_manifold_filling(chosen, Ltris, Utris, nL):
                    state["res"][state["n22"]] += 1
                    if keep:
                        kept.append(frozenset(chosen))
            return
        f = min(open_faces)
        for t in by_face[f]:
            if ok_to_add(t):
                add(t)
                search()
                remove(t)

    old_limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(old_limit, 10000))
    by_apex = {}
    try:
        for u in (upper if apexes is None else apexes):
            state["res"] = Counter()
            t = Ltris[0] | {u}
            add(t)
            search()
            remove(t)
            by_apex[u] = dict(sorted(state["res"].items()))
    finally:
        sys.setrecursionlimit(old_limit)
    out = {"by_apex": by_apex, "pseudo_closures": state["pseudo"], "nL": nL, "nU": nU}
    if keep:
        out["fillings"] = kept
    return out


def mf_count_table(Lkind, Ukind, mmax, use_symmetry):
    """F(L,U;m), m <= mmax.  With use_symmetry the first apex runs over one
    representative per orbit of Aut(U) on the vertices of U and the counts
    are multiplied by the orbit sizes (relabelling U by an automorphism is a
    bijection on fillings that preserves m)."""
    nL, nU = mf_nvert(Lkind), mf_nvert(Ukind)
    if not use_symmetry:
        r = mf_enumerate_fillings(Lkind, Ukind, mmax)
        F = Counter()
        for u, c in r["by_apex"].items():
            for m, v in c.items():
                F[m] += v
        return dict(sorted(F.items())), {"by_apex": {str(u): c for u, c in r["by_apex"].items()},
                                         "pseudo_closures": r["pseudo_closures"], "symmetry_used": False}
    auts = [p for p, _ in mf_sphere_automorphisms(Ukind)]
    orbit = {}
    for v in range(nU):
        orb = frozenset(p[v] for p in auts)
        orbit[min(orb)] = orb
    reps = sorted(orbit)
    r = mf_enumerate_fillings(Lkind, Ukind, mmax, apexes=[nL + v for v in reps])
    F = Counter()
    for v in reps:
        for m, c in r["by_apex"][nL + v].items():
            F[m] += c * len(orbit[v])
    return dict(sorted(F.items())), {"by_apex": {str(u): c for u, c in r["by_apex"].items()},
                                     "orbit_sizes": {str(nL + v): len(orbit[v]) for v in reps},
                                     "aut_order_U": len(auts), "pseudo_closures": r["pseudo_closures"],
                                     "symmetry_used": True}


def mf_n22(filling, nL):
    return sum(1 for t in filling if sum(1 for v in t if v < nL) == 2)


def mf_flip_components(fills, nL, cap):
    """Connected components of the fillings with at most 'cap' (2,2)-tetrahedra
    under bistellar (2,3)/(3,2) flips, where a flip is DEFINED set-theoretically:
    two tetrahedra a, b of a filling sharing a triangle are replaced by the
    three tetrahedra spanned by the new edge (the two opposite vertices) and
    one edge of the shared triangle; the result counts only if it is again a
    member of the move-free list.  Returns ({root: [indices]}, m list, number
    of flip pairs found)."""
    idx = {f: i for i, f in enumerate(fills)}
    m = [mf_n22(f, nL) for f in fills]
    parent = list(range(len(fills)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    nedges = 0
    for f, i in idx.items():
        if m[i] >= cap:
            continue
        for a, b in itertools.combinations(list(f), 2):
            sh = a & b
            if len(sh) != 3:
                continue
            (x,) = tuple(a - sh)
            (y,) = tuple(b - sh)
            g = (f - {a, b}) | {frozenset((x, y) + pr) for pr in itertools.combinations(sorted(sh), 2)}
            j = idx.get(g)
            if j is not None and m[j] <= cap:
                ra, rb = find(i), find(j)
                if ra != rb:
                    parent[ra] = rb
                nedges += 1
    comp = defaultdict(list)
    for f, i in idx.items():
        if m[i] <= cap:
            comp[find(i)].append(i)
    return dict(comp), m, nedges


def mf_orientation_sector(filling, nL):
    """Relative orientation sign (+1 / -1) induced by a filling between the
    reference orientations of its two boundary spheres L = boundary of the
    simplex [0..3] and U = boundary of the simplex [4..7] (tetrahedron
    boundaries only).  The tetrahedra are oriented coherently by propagation
    across shared time-like triangles; the sign is o_L * o_U, where o_L (o_U)
    compares the induced boundary orientation with the standard orientation
    of the boundary of the simplex."""
    tets = [tuple(sorted(t)) for t in filling]
    face_map = defaultdict(list)
    for k, t in enumerate(tets):
        for i in range(4):
            face_map[t[:i] + t[i + 1:]].append((k, i))
    sign = {0: 1}
    stack = [0]
    while stack:
        k = stack.pop()
        t = tets[k]
        for i in range(4):
            lst = face_map[t[:i] + t[i + 1:]]
            if len(lst) != 2:
                continue
            (k2, i2) = lst[0] if lst[1][0] == k else lst[1]
            s2 = -sign[k] * (-1) ** (i + i2)
            if k2 in sign:
                if sign[k2] != s2:
                    raise AuditError("filling is not orientable")
            else:
                sign[k2] = s2
                stack.append(k2)
    if len(sign) != len(tets):
        raise AuditError("filling is not connected through time-like faces")
    oL, oU = set(), set()
    for k, t in enumerate(tets):
        nlow = sum(1 for v in t if v < nL)
        if nlow == 3:      # (3,1): spatial face opposite index 3; it misses the lower vertex j
            (j,) = tuple(set(range(nL)) - set(t[:3]))
            oL.add(sign[k] * (-1) ** 3 * (-1) ** j)
        elif nlow == 1:    # (1,3): spatial face opposite index 0; it misses the upper vertex j
            (j,) = tuple(set(range(nL, 2 * nL)) - set(t[1:]))
            oU.add(sign[k] * (-1) ** (j - nL))
    if len(oL) != 1 or len(oU) != 1:
        raise AuditError("induced boundary orientation is not coherent")
    return oL.pop() * oU.pop()


def ref_sandwich_bfs(mcap, T=3):
    """Breadth-first search BY THE REFERENCE MOVES of this lab (ref_outcomes,
    kinds shift23 / ishift32) from the product filling, restricted to
    sandwich 0 and to at most mcap (2,2)-tetrahedra in it.  Returns the set
    of reached fillings of sandwich 0 as frozensets of tetrahedra (labels
    0..3 lower, 4..7 upper: the labels of mf_enumerate_fillings(4, 4, .))."""
    S0 = ref_minimal(T)

    def key(S):
        return frozenset(t for t in S.tets if S.split(t)[2] == 0)

    k0 = key(S0)
    seen = {k0: S0}
    order = [k0]
    qi = 0
    while qi < len(order):
        S = seen[order[qi]]; qi += 1
        for _kind, _sel, S2 in ref_outcomes(S, kinds=("shift23", "ishift32")):
            changed = S2.tets - S.tets
            if any(S2.split(t)[2] != 0 for t in changed):
                continue
            k2 = key(S2)
            if mf_n22(k2, 4) > mcap:
                continue
            if k2 not in seen:
                seen[k2] = S2
                order.append(k2)
    return set(seen)


# ----------------------------------------------------------------------------
# Statistics helpers
# ----------------------------------------------------------------------------
def tau_int(x, c=6.0):
    """Integrated autocorrelation time (units: samples) with Sokal's automatic
    window: tau = 1/2 + sum_{t=1}^{W} rho(t), W = min{t : t >= c*tau(t)}."""
    x = np.asarray(x, dtype=float)
    n = len(x)
    if n < 8:
        return 0.5, 0
    xm = x - x.mean()
    v = float(np.dot(xm, xm)) / n
    if v <= 0.0:
        return 0.5, 0
    f = np.fft.rfft(xm, n=2 * n)
    acf = np.fft.irfft(f * np.conj(f))[:n]
    acf = acf / (n - np.arange(n)) / v
    tau = 0.5
    W = 0
    for t in range(1, n // 2):
        tau += acf[t]
        if t >= c * tau:
            W = t
            break
    else:
        W = n // 2
    return max(float(tau), 0.5), int(W)


def tau_int_robust(x):
    """max(Sokal estimate, batch-means estimates at bin lengths n/64, n/32,
    n/16), in samples.  The batch-means values k Var(bin means) / (2 Var(x))
    catch slow modes of small amplitude that the automatic window misses; the
    maximum over noisy estimates errs on the long side on purpose (it only
    decides how a chain may be cut into blocks)."""
    x = np.asarray(x, dtype=float)
    n = len(x)
    tau = tau_int(x)[0]
    v = float(x.var(ddof=1)) if n > 1 else 0.0
    if v <= 0.0:
        return tau
    for div in (64, 32, 16):
        k = n // div
        if k < 2:
            continue
        b = x[:k * div].reshape(div, k).mean(axis=1)
        tau = max(tau, 0.5 * k * float(b.var(ddof=1)) / v)
    return float(tau)


def mean_err(x):
    """mean, error (autocorrelation corrected), tau_int (samples)"""
    x = np.asarray(x, dtype=float)
    n = len(x)
    tau, _ = tau_int(x)
    var = float(np.var(x, ddof=1)) if n > 1 else 0.0
    return float(x.mean()), math.sqrt(max(var, 0.0) * 2.0 * tau / max(n, 1)), tau


def series_diagnostics(x, meas_every_sweeps):
    """Mean, error, tau_int (in sweeps), effective sample size, drift z-score
    between the two halves, and a 'not thermalised' flag (single series)."""
    x = np.asarray(x, dtype=float)
    n = len(x)
    m, e, tau = mean_err(x)
    eb = 0.0
    if n >= 40:
        bm = np.array([b.mean() for b in np.array_split(x, 20)])
        eb = float(bm.std(ddof=1) / math.sqrt(20.0))
    h = n // 2
    m1, e1, _ = mean_err(x[:h])
    m2, e2, _ = mean_err(x[h:])
    den = math.sqrt(e1 * e1 + e2 * e2)
    drift = (m2 - m1) / den if den > 0 else 0.0
    neff = n / (2.0 * tau)
    flag = bool(neff < 25.0 or abs(drift) > 4.0)
    return {"mean": m, "err": max(e, eb), "err_sokal": e, "err_20_blocks": eb,
            "tau_int_sweeps": tau * meas_every_sweeps, "n_meas": n, "n_eff": neff,
            "drift_z_halves": drift, "not_thermalised": flag}


MIN_BLOCKS = 8          # minimum number of independent blocks for a quoted error
BLOCK_TAU = 20.0        # a block must be at least this many tau_int long


def split_blocks(n_rows, sweeps_per_row, tau_sweeps, max_split=4):
    """Number of equal blocks into which ONE chain may be cut such that every
    block is at least BLOCK_TAU integrated autocorrelation times long."""
    length = n_rows * sweeps_per_row
    k = int(length // (BLOCK_TAU * max(tau_sweeps, 1e-9)))
    return int(max(1, min(max_split, k))), bool(length >= BLOCK_TAU * tau_sweeps)


def block_stat(values):
    """Mean and standard error from independent block values; the error is
    None (not determined) with fewer than MIN_BLOCKS blocks."""
    v = np.asarray(values, dtype=float)
    n = len(v)
    m = float(v.mean()) if n else float("nan")
    if n < MIN_BLOCKS:
        return {"mean": m, "err": None, "n_blocks": n, "error_determined": False,
                "err_indicative": (float(v.std(ddof=1) / math.sqrt(n)) if n > 1 else None)}
    return {"mean": m, "err": float(v.std(ddof=1) / math.sqrt(n)), "n_blocks": n, "error_determined": True}


def jackknife_blocks(block_values, estimator):
    """Delete-one-block jackknife of estimator(mean over blocks).  block_values:
    array[n_blocks, ...].  Returns (estimate on all blocks, jackknife error or
    None with fewer than MIN_BLOCKS blocks, array of leave-one-out values)."""
    b = np.asarray(block_values, dtype=float)
    n = b.shape[0]
    tot = b.sum(axis=0)
    full = estimator(tot / n)
    if n < 2:
        return full, None, np.array([full])
    loo = np.array([estimator((tot - b[i]) / (n - 1)) for i in range(n)], dtype=float)
    err = np.sqrt((n - 1) / n * ((loo - loo.mean(axis=0)) ** 2).sum(axis=0))
    return full, (err if n >= MIN_BLOCKS else None), loo


def chi2_sf(chi2, dof):
    from scipy.stats import chi2 as _chi2
    return float(_chi2.sf(chi2, dof))


def rec(name, passed, detail, data=None, hard=False, grade="NUMERICAL"):
    """One check record.  passed: True / False / None (None = informational,
    never counted as passed).  detail: one plain-text line.  data: the numbers
    behind it (stored under receipt['check_data'][name])."""
    return {"name": name, "passed": (None if passed is None else bool(passed)), "hard": bool(hard),
            "grade": grade, "detail": str(detail), "data": data}


def _jsonable(o):
    if isinstance(o, dict):
        return {str(k): _jsonable(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_jsonable(v) for v in o]
    if isinstance(o, (set, frozenset)):
        return [_jsonable(v) for v in sorted(o, key=str)]
    if isinstance(o, np.ndarray):
        return _jsonable(o.tolist())
    if isinstance(o, (np.bool_,)):
        return bool(o)
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, (np.floating,)):
        o = float(o)
    if isinstance(o, float):
        if math.isnan(o) or math.isinf(o):
            return None
        return o
    if isinstance(o, Fraction):
        return str(o)
    return o


# ----------------------------------------------------------------------------
# Validation gates
# ----------------------------------------------------------------------------
INVERSE_KIND = {0: 1, 1: 0, 2: 2, 3: 5, 4: 6, 5: 3, 6: 4}
FORCE_NAMES = ["add26", "del62", "flip44", "shift23_up", "shift23_down", "ishift32_up", "ishift32_down"]

# Counts obtained INDEPENDENTLY by the verifier of this lab (own runs of the
# move-free enumeration, files _build/verify/B3/F_*.json and report).  They are
# typed in here as reference values; the lab recomputes every one it uses and a
# hard check compares.
VERIFIER_F = {
    ("4", "4"): {4: 576, 5: 2304, 6: 5208, 7: 9216, 8: 12096, 9: 9984, 10: 3888},
    ("4", "5"): {4: 1008, 5: 4968, 6: 15216, 7: 38232, 8: 80496},
    ("5", "4"): {4: 1008, 5: 4968, 6: 15216, 7: 38232, 8: 80496},
    ("5", "5"): {4: 1764, 5: 10332, 6: 39072, 7: 123552},
    ("4", "6oct"): {4: 1152, 5: 6336, 6: 24480, 7: 81792},
    ("4", "6b"): {4: 1440, 5: 7872, 6: 28344, 7: 86304},
}
VERIFIER_COMPONENT_HIST = {4: 288, 5: 1152, 6: 2604, 7: 4608, 8: 6048, 9: 4992, 10: 1944}


def _small_thermal_core(T, target, k0, k3, seed, sweeps=300, eps=0.02, mix=DEFAULT_MIX):
    core = new_core(T, target, seed)
    core.set_params(k0=k0, k3=k3, eps=eps, target=target, mix=mix)
    core.sweep(sweeps * target)
    rc = core.audit()
    if rc != 0:
        raise AuditError("core audit failed rc=%d after thermalisation" % rc)
    return core


def gate_move_inverse(seed, T=5, target=500, trials_per_kind=150):
    """Gate (ii): every move followed by its inverse restores the identical
    vertex-labelled complex (set of vertex 4-tuples plus vertex times)."""
    rng = np.random.default_rng(seed)
    counts = {n: 0 for n in FORCE_NAMES}
    fails = 0
    audits = 0
    for k0, k3 in ((1.0, 1.15), (4.0, 1.65)):
        core = _small_thermal_core(T, target, k0, k3, seed + int(10 * k0))
        for kind in range(7):
            done = 0
            tries = 0
            while done < trials_per_kind and tries < 60 * trials_per_kind:
                tries += 1
                d = core.dump()
                before = labelled_complex(d)
                if kind == 1:
                    loc = int(rng.choice(d["vid"]))
                    i = 0
                else:
                    want = T13 if kind in (4, 6) else T31
                    cand = d["ids"][d["type"] == want]
                    loc = int(rng.choice(cand))
                    i = int(rng.integers(0, 3)) + (1 if kind in (4, 6) else 0)
                rc, info = core.force_move(kind, loc, i)
                if rc != 1:
                    continue
                mid = labelled_complex(core.dump())
                if mid == before:
                    fails += 1
                rc2, _ = core.force_move(INVERSE_KIND[kind], info[0], info[1])
                after = labelled_complex(core.dump())
                if rc2 != 1 or after != before:
                    fails += 1
                done += 1
                counts[FORCE_NAMES[kind]] += 1
                if done % 50 == 0:
                    audits += 1
                    if core.audit() != 0:
                        fails += 1
        py_audit(core.dump())
        core.close()
    ok = fails == 0 and all(v >= 20 for v in counts.values())
    n = sum(counts.values())
    return [rec("gate_ii_move_then_inverse_restores_labelled_complex", ok,
                "%d forced move/inverse round trips on thermalised T=%d, N3~%d states: %d failures "
                "(exact equality of vertex-labelled complexes; finite sample, not a proof)" % (n, T, target, fails),
                {"round_trips": counts, "failures": fails, "core_audits": audits}, hard=True, grade="NUMERICAL")]


def _compact_state(dump):
    """Relabel a dump to compact vertex ids 0..n-1 (order of vid)."""
    vmap = {int(v): k for k, v in enumerate(dump["vid"])}
    tv = np.array([[vmap[int(x)] for x in row] for row in dump["tv"]], dtype=np.int32)
    return tv, dump["type"].astype(np.int32), dump["time"].astype(np.int32), dump["vtime"].astype(np.int32)


def _norm_complex(S, newv=None):
    tets = frozenset(tuple(sorted((-1 if x == newv else x) for x in t)) for t in S.tets)
    vt = tuple(sorted(((-1 if v == newv else v), t) for v, t in S.vt.items()))
    return tets, vt


def gate_kernel_vs_reference(seed, n_states=6, T=3, target=64):
    """The C core's geometric move at EVERY selection (kind, tetrahedron/vertex,
    index) is compared with the independent set-based reference: same set of
    allowed selections, same resulting vertex-labelled complex.  The reference
    itself checks its allowed-move rule against the full manifold audit."""
    n_sel = 0
    n_allowed = Counter()
    mism = 0
    for s in range(n_states):
        k0 = [0.5, 2.0, 3.5][s % 3]
        core = _small_thermal_core(T, target + 8 * (s % 3), k0, 0.9 + 0.2 * k0, seed + 17 * s, sweeps=200, eps=0.05)
        base = _compact_state(core.dump())
        core.close()
        tv, ty, tm, vt = base
        S = RefState(T, [frozenset(int(x) for x in row) for row in tv], {i: int(t) for i, t in enumerate(vt)})
        ref = {}
        fresh = max(S.vt) + 1
        for kind, sel, S2 in ref_outcomes(S, verify_rules=True):
            ref[(kind, sel)] = _norm_complex(S2, fresh if kind == "add26" else None)
        scratch = Core(T, 4096, 2048, 1)
        seen = set()
        ntet = len(ty)
        sels = [(1, v, 0) for v in range(len(vt))]
        for slot in range(ntet):
            if ty[slot] == T31:
                sels.append((0, slot, 0))
                sels += [(k, slot, i) for k in (2, 3, 5) for i in range(3)]
            elif ty[slot] == T13:
                sels += [(k, slot, i) for k in (4, 6) for i in (1, 2, 3)]
        for kind, loc, i in sels:
            scratch.load(tv, ty, tm, vt)
            rc, info = scratch.force_move(kind, loc, i)
            n_sel += 1
            name = FORCE_NAMES[kind].split("_")[0]
            if kind == 1:
                key = (name, ("v", loc))
            elif kind == 0:
                key = (name, (frozenset(int(x) for x in tv[loc]), None))
            else:
                key = (name, (frozenset(int(x) for x in tv[loc]), int(tv[loc][i])))
            if rc == 1:
                if scratch.audit() != 0:
                    mism += 1
                S2 = RefState.from_dump(scratch.dump())
                got = _norm_complex(S2, info[0] if kind == 0 else None)
                n_allowed[name] += 1
                seen.add(key)
                if ref.get(key) != got:
                    mism += 1
            else:
                if key in ref:
                    mism += 1
        if seen != set(ref):
            mism += 1
        scratch.close()
    ok = mism == 0 and all(n_allowed[k] > 0 for k in MOVE_NAMES)
    return [rec("gate_iii_kernel_C_core_equals_independent_reference_at_every_selection", ok,
                "%d selections on %d thermalised states (T=%d, N3~%d), all five move kinds: %d mismatches between "
                "the C core and the set-based reference; reference rules checked against the full manifold audit "
                "(finite sample, not a proof)" % (n_sel, n_states, T, target, mism),
                {"states": n_states, "selections_tested": n_sel, "allowed_by_kind": dict(n_allowed),
                 "mismatches": mism}, hard=True, grade="NUMERICAL")]


INV_MOVE = {"add26": "del62", "del62": "add26", "flip44": "flip44", "shift23": "ishift32", "ishift32": "shift23"}


def _identity_on_state(S, rng=None, max_neighbours=None, verify_rules=False):
    """Exact integer detailed-balance identity n(A->B)|Aut B| = n(B->A)|Aut A|
    for state A = S and (a subset of) its neighbour classes B, per move kind.
    Returns (aut_A, pairs checked by kind, violations, Counter of |Aut B|)."""
    cA, aA = ref_canon(S)
    groups = defaultdict(list)
    for kind, _sel, S2 in ref_outcomes(S, verify_rules=verify_rules):
        groups[kind].append(S2)
    checked = Counter()
    bad = 0
    autB = Counter()
    for kind, lst in groups.items():
        canon = [ref_canon(x) for x in lst]
        nAB = Counter(c for c, _ in canon)
        reps = {}
        for (c, a), x in zip(canon, lst):
            reps[c] = (x, a)
        keys = list(reps)
        if max_neighbours is not None and rng is not None:
            keys = [keys[j] for j in rng.permutation(len(keys))[:max_neighbours]]
        for cB in keys:
            SB, aB = reps[cB]
            nBA = sum(1 for _k2, _s, S3 in ref_outcomes(SB, kinds=(INV_MOVE[kind],)) if ref_canon(S3)[0] == cA)
            checked[kind] += 1
            autB[aB] += 1
            if nAB[cB] * aB != nBA * aA:
                bad += 1
    return aA, checked, bad, autB


def gate_db_identity_random_states(seed, n_states=2, T=3, target=48, max_neighbours=10):
    """Exact integer detailed-balance identity of the proposal scheme,
        n(A->B) * |Aut(B)| == n(B->A) * |Aut(A)|,
    for states A sampled by the chain and a random subset of their neighbours
    (n = number of equally likely selection outcomes of the move kind /
    inverse kind that lead to the isomorphism class)."""
    rng = np.random.default_rng(seed)
    checked = Counter()
    bad = 0
    auts = Counter()
    for s in range(n_states):
        core = _small_thermal_core(T, target, 1.5, 1.2, seed + 31 * s, sweeps=200, eps=0.05)
        S = RefState.from_dump(core.dump())
        core.close()
        aA, chk, b, _ = _identity_on_state(S, rng, max_neighbours)
        auts[aA] += 1
        checked.update(chk)
        bad += b
    ok = bad == 0 and sum(checked.values()) > 0
    return [rec("gate_iii_detailed_balance_integer_identity_chain_sampled_states", ok,
                "n(A->B)|Aut B| = n(B->A)|Aut A| on %d neighbour pairs of %d chain-sampled states: %d violations "
                "(automorphism orders of the sampled states: %s)" % (sum(checked.values()), n_states, bad, dict(auts)),
                {"pairs_checked_by_kind": dict(checked), "violations": bad, "aut_orders_of_sampled_states": dict(auts)},
                hard=True, grade="NUMERICAL")]


def _triple_state(f):
    """T=3 triangulation that uses the same (4,4) filling f in every sandwich
    (sandwich t: lower labels 4t+i, upper labels 4((t+1) mod 3)+i)."""
    tets = []
    for t in range(3):
        mp = {v: 4 * t + v for v in range(4)}
        mp.update({4 + v: 4 * ((t + 1) % 3) + v for v in range(4)})
        tets += [frozenset(mp[v] for v in tet) for tet in f]
    return RefState(3, tets, {v: v // 4 for v in range(12)})


def gate_exact_census(mmax=10, bfs_cap=10, n_sym_states=4):
    """EXACT CENSUS of the minimal sandwich (two labelled tetrahedron
    boundaries) by the move-free enumeration, its decomposition under
    bistellar flips, the comparison with the breadth-first search by the
    reference moves of this lab, and the detailed-balance integer identity on
    states with a non-trivial automorphism group."""
    out = []
    t0 = time.time()
    r = mf_enumerate_fillings(4, 4, mmax, keep=True)
    fills = r["fillings"]
    F = Counter(mf_n22(f, 4) for f in fills)
    F = dict(sorted(F.items()))
    by_apex = r["by_apex"]
    ref = {m: v for m, v in VERIFIER_F[("4", "4")].items() if m <= mmax}
    apex_equal = len({tuple(sorted(c.items())) for c in by_apex.values()}) == 1
    # identity used in the proof of the bound m <= nL*nU - 6: #time-like edges = 6 + m
    tl_ok = True
    for f in fills:
        tl = set()
        for tet in f:
            lo = [v for v in tet if v < 4]
            hi = [v for v in tet if v >= 4]
            for a in lo:
                for b in hi:
                    tl.add((a, b))
        if len(tl) != 6 + mf_n22(f, 4):
            tl_ok = False
            break
    complete = mmax >= 10
    out.append(rec("gate_census_F44_move_free_enumeration", F == ref and apex_equal and tl_ok,
                   "fillings of the sandwich between two labelled tetrahedron boundaries with m (2,2)-tetrahedra, "
                   "m = 4..%d: %s (total %d%s); equals the verifier's independent values: %s; the four choices of "
                   "the first apex give equal counts: %s; #time-like edges = 6 + m on every filling: %s"
                   % (mmax, list(F.values()), len(fills),
                      ", complete because m <= (nL-1)(nU-1)+1 = 10" if complete else ", NOT complete (m capped)",
                      F == ref, apex_equal, tl_ok),
                   {"F": F, "total": len(fills), "complete": complete, "by_first_apex": by_apex,
                    "pseudo_manifold_closures": r["pseudo_closures"], "verifier_values": ref,
                    "seconds": time.time() - t0}, hard=True, grade="THEOREM"))
    # ---- components under set-theoretic bistellar flips
    idx = {f: i for i, f in enumerate(fills)}
    S0 = ref_minimal(3)
    prod = frozenset(t for t in S0.tets if S0.split(t)[2] == 0)
    comp_by_cap = {}
    comps_full = None
    for cap in range(6, mmax + 1):
        comp, mlist, nedges = mf_flip_components(fills, 4, cap)
        sizes = sorted((len(v) for v in comp.values()), reverse=True)
        hists = sorted((tuple(sorted(Counter(mlist[i] for i in members).items())) for members in comp.values()),
                       key=lambda h: -sum(c for _, c in h))
        comp_by_cap[cap] = {"n_fillings": int(sum(sizes)), "n_components": len(sizes), "largest_sizes": sizes[:4],
                            "n_isolated": int(sum(1 for s in sizes if s == 1)),
                            "m_histogram_of_largest": {m: c for m, c in hists[0]}, "flip_pairs": nedges}
        if cap == mmax:
            comps_full = comp
    roots = sorted(comps_full, key=lambda k: -len(comps_full[k]))
    sectors = [Counter(mf_orientation_sector(fills[i], 4) for i in comps_full[k]) for k in roots]
    two_equal = (len(roots) == 2 and len(comps_full[roots[0]]) == len(comps_full[roots[1]]))
    sector_ok = (two_equal and all(len(s) == 1 for s in sectors) and
                 set(sectors[0]) != set(sectors[1]))
    # explicit mirror map: a transposition of two upper labels swaps the two components
    swap = {v: v for v in range(8)}
    swap[4], swap[5] = 5, 4
    root_of = {}
    for k in roots:
        for i in comps_full[k]:
            root_of[i] = k
    mirror_ok = two_equal and all(
        root_of[idx[frozenset(frozenset(swap[v] for v in t) for t in fills[i])]] != root_of[i]
        for i in comps_full[roots[0]])
    hist_full = comp_by_cap[mmax]["m_histogram_of_largest"]
    ref_hist = {m: v for m, v in VERIFIER_COMPONENT_HIST.items() if m <= mmax}
    cap6 = comp_by_cap[6]
    cap6_ok = (cap6["n_components"] == 26 and cap6["largest_sizes"][:2] == [4032, 4032] and cap6["n_isolated"] == 24)
    out.append(rec("gate_census_two_mirror_components_under_23_32_flips",
                   two_equal and sector_ok and mirror_ok and hist_full == ref_hist and cap6_ok,
                   "under (2,3)/(3,2) flips the %d fillings (m <= %d) form %d components of sizes %s with "
                   "m-histogram %s each; every filling of one component has relative orientation sign %s, of the "
                   "other %s; swapping two upper labels maps one component onto the other: %s.  With the cap "
                   "m <= 6: %d components = 2 x 4032 (m-histogram 288, 1152, 2592) + %d isolated m = 6 fillings, so "
                   "the per-sector count at m = 6 is 2604, and 2592 is an artefact of capping at m <= 6"
                   % (len(fills), mmax, len(roots), [len(comps_full[k]) for k in roots], list(hist_full.values()),
                      list(sectors[0]) if sectors else None, list(sectors[1]) if len(sectors) > 1 else None,
                      mirror_ok, cap6["n_components"], cap6["n_isolated"]),
                   {"components_by_cap": comp_by_cap, "orientation_sign_by_component": [dict(s) for s in sectors],
                    "mirror_map_swaps_components": mirror_ok, "verifier_m_histogram": ref_hist},
                   hard=True, grade="THEOREM"))
    # ---- BFS by the lab's reference moves versus the move-free component
    bfs_rows = {}
    bfs_ok = True
    fset = set(fills)
    for cap in sorted({6, 7, bfs_cap}):
        if cap > mmax:
            continue
        tb = time.time()
        bfs = ref_sandwich_bfs(cap)
        comp, mlist, _ = mf_flip_components(fills, 4, cap)
        pc = None
        for members in comp.values():
            if idx[prod] in members:
                pc = {fills[i] for i in members}
        same = (pc is not None and bfs == pc)
        inside = bfs <= fset
        hist = dict(sorted(Counter(mf_n22(f, 4) for f in bfs).items()))
        bfs_rows[cap] = {"bfs_states": len(bfs), "bfs_m_histogram": hist, "all_inside_move_free_set": inside,
                         "equals_flip_component_of_product_filling": same, "seconds": time.time() - tb}
        bfs_ok &= same and inside
    m6 = {cap: row["bfs_m_histogram"].get(6) for cap, row in bfs_rows.items()}
    out.append(rec("gate_census_reference_move_BFS_equals_move_free_component", bfs_ok and m6.get(6) == 2592 and
                   all(v == 2604 for c, v in m6.items() if c >= 7),
                   "breadth-first search by the lab's reference (2,3)/(3,2) moves from the product filling, caps "
                   "m <= %s: reached sets equal the flip component of the product filling in the move-free list: "
                   "%s; number of m = 6 fillings reached per cap: %s (2592 only under the cap m <= 6)"
                   % (sorted(bfs_rows), bfs_ok, m6),
                   {"by_cap": bfs_rows}, hard=True, grade="THEOREM"))
    # ---- integer identity with non-trivial automorphism groups
    perms = [p for p in itertools.permutations(range(4)) if p != (0, 1, 2, 3)]
    sym = []
    prodset = [fills[i] for i in comps_full[root_of[idx[prod]]]]
    for f in prodset:
        m = mf_n22(f, 4)
        if m > 7:
            continue
        st = 1
        for p in perms:
            mp = {v: p[v] for v in range(4)}
            mp.update({v + 4: p[v] + 4 for v in range(4)})
            if frozenset(frozenset(mp[v] for v in t) for t in f) == f:
                st += 1
        if st > 1:
            sym.append((-st, m, tuple(sorted(tuple(sorted(t)) for t in f)), f))
    sym.sort(key=lambda x: x[:3])
    # choose states: largest stabiliser first, then smallest m; distinct (stabiliser, m) classes
    chosen, seen_cls = [], set()
    for st, m, _key, f in sym:
        if (st, m) in seen_cls:
            continue
        seen_cls.add((st, m))
        chosen.append((-st, m, f))
        if len(chosen) >= n_sym_states:
            break
    rows = []
    bad_total = 0
    pairs_total = 0
    for st, m, f in chosen:
        S = _triple_state(f)
        valid = ref_is_valid(S)
        aA, chk, bad, autB = _identity_on_state(S, verify_rules=True)
        rows.append({"diagonal_stabiliser_order": st, "m_per_sandwich": m, "valid_manifold": valid,
                     "aut_order_A": aA, "pairs_by_kind": dict(chk), "violations": bad,
                     "aut_orders_of_neighbour_classes": dict(autB)})
        bad_total += bad + (0 if valid else 1)
        pairs_total += sum(chk.values())
    nontrivial = [r_["aut_order_A"] for r_ in rows if r_["aut_order_A"] > 1]
    out.append(rec("gate_iii_detailed_balance_integer_identity_states_with_nontrivial_automorphisms",
                   bad_total == 0 and len(nontrivial) > 0 and pairs_total > 0,
                   "%d symmetric T=3 states built from fillings of the product component that are invariant under "
                   "a diagonal relabelling (of %d such fillings with m <= 7): |Aut A| = %s; identity "
                   "n(A->B)|Aut B| = n(B->A)|Aut A| on all %d neighbour classes: %d violations"
                   % (len(rows), len(sym), [r_["aut_order_A"] for r_ in rows], pairs_total, bad_total),
                   {"symmetric_fillings_found_m_le_7": len(sym), "states": rows}, hard=True, grade="NUMERICAL"))
    return out, {"F44": F, "complete": complete}


def gate_count_table(Lkind, Ukind, mmax):
    """F(L,U;m) for m <= mmax by the move-free enumeration (first apex over
    orbit representatives of Aut(U))."""
    t0 = time.time()
    F, info = mf_count_table(Lkind, Ukind, mmax, use_symmetry=True)
    key = (str(Lkind), str(Ukind))
    ref = VERIFIER_F.get(key)
    ok = None
    txt = "no independent reference value"
    if ref is not None:
        refm = {m: v for m, v in ref.items() if m <= mmax}
        ok = (F == refm)
        txt = "equals the verifier's independent values: %s" % ok
    info["seconds"] = time.time() - t0
    info["F"] = F
    return [rec("gate_census_F_%s_%s_move_free_enumeration" % key, ok,
                "F(%s,%s;m), m = 4..%d: %s; %s (first apex over %d orbit representatives of Aut(U), order %d)"
                % (Lkind, Ukind, mmax, list(F.values()), txt, len(info["by_apex"]), info["aut_order_U"]),
                info, hard=True, grade="THEOREM")], {"F_%s_%s" % key: F, "mmax_%s_%s" % key: mmax}


SLICE_TYPES = {4: [4], 5: [5], 6: ["6oct", "6b"]}


def exact_macro_law(Ftab, k0, k3, n0cap, mcut, eps=0.0, target=0, measure="uniform", T=3):
    """Exact stationary probabilities of the macrostates (n_0,n_1,n_2; m_0,m_1,m_2)
    (slice sizes and per-sandwich (2,2) counts) of the T=3 system with N0 <= n0cap,
    conditional on all m_t <= mcut:
        W = exp(k0 N0 - k3 N3 - eps (N3-target)^2) * prod_t sum_{types} 1/|Aut(tau_t)|
            * prod_t F(tau_t, tau_{t+1}; m_t)            [uniform labelled measure]
    (sum over labelled triangulations of exp(-S)/N0!; F counts both orientation
    sectors, the orientable ensemble is exactly half of prod F for every
    macrostate because every slice type used has an orientation-reversing
    automorphism, so the factor cancels).  measure='public': extra factor
    prod_{j=4T+1}^{N0} j/(2j-4T), the stationary measure of the acceptance rule
    of the public 3d-cdt code relative to the uniform one (docstring)."""
    aut = {kind: len(mf_sphere_automorphisms(kind)) for kinds in SLICE_TYPES.values() for kind in kinds}

    def Fpair(a, b):
        na, nb = mf_nvert(a), mf_nvert(b)
        key = "F_%s_%s" % ((a, b) if na <= nb else (b, a))    # time reflection: F(a,b;m) = F(b,a;m)
        if key not in Ftab:
            raise KeyError("count table %s missing" % key)
        return {int(m): v for m, v in Ftab[key].items() if int(m) <= mcut}

    w = {}
    for pat in itertools.product(sorted(SLICE_TYPES), repeat=T):
        n0 = sum(pat)
        if n0 > n0cap:
            continue
        n31 = sum(2 * n - 4 for n in pat)
        for tsel in itertools.product(*[SLICE_TYPES[n] for n in pat]):
            pref = 1.0
            for x in tsel:
                pref /= aut[x]
            Fs = [Fpair(tsel[t], tsel[(t + 1) % T]) for t in range(T)]
            for ms in itertools.product(*[sorted(F) for F in Fs]):
                n3 = 2 * n31 + sum(ms)
                x = pref * math.exp(k0 * n0 - k3 * n3 - eps * (n3 - target) ** 2)
                for F, m in zip(Fs, ms):
                    x *= F[m]
                if measure == "public":
                    for j in range(4 * T + 1, n0 + 1):
                        x *= j / (2.0 * j - 4.0 * T)
                key = tuple(pat) + tuple(ms)
                w[key] = w.get(key, 0.0) + x
    Z = sum(w.values())
    return {k: v / Z for k, v in w.items()}


def sample_macrostates(seed, k0, k3, n0cap, n_samples, stride, mix=DEFAULT_MIX, eps=0.0, target=0, rule=0,
                       n_batches=50, burn=2000000):
    """Run the C core at T=3 from the product configuration with the hard wall
    N0 <= n0cap (no cap on N3) and return per-batch counts of the macrostates
    (N0(t); N22(t))."""
    T = 3
    core = new_core(T, 64, seed)
    core.set_params(k0=k0, k3=k3, eps=eps, target=target, n3_hard_max=0, n0_hard_max=n0cap, mix=mix)
    core.set_vertex_rule(rule)
    core.sweep(burn)
    per = n_samples // n_batches
    keys = {}
    rows = []
    for _b in range(n_batches):
        a = core.sample_macro(per, stride)
        u, c = np.unique(a, axis=0, return_counts=True)
        row = {}
        for k, n in zip(u, c):
            kk = tuple(int(x) for x in k)
            j = keys.setdefault(kk, len(keys))
            row[j] = int(n)
        rows.append(row)
    rc = core.audit()
    pa = py_audit(core.dump())
    st = core.stats()
    cnt = core.counts()
    core.close()
    klist = sorted(keys, key=keys.get)
    mat = np.zeros((n_batches, len(klist)), dtype=np.int64)
    for b, row in enumerate(rows):
        for j, n in row.items():
            mat[b, j] = n
    return {"keys": klist, "counts": mat, "audit_rc": rc, "py_audit_chi": pa["chi"], "final_counts": cnt,
            "acceptance": [a / max(1, p) for a, p in zip(st["accepted"], st["proposed"])],
            "params": {"k0": k0, "k3": k3, "eps": eps, "target": target, "n0cap": n0cap, "mix": list(mix),
                       "rule": rule, "n_samples": per * n_batches, "stride_attempted_moves": stride,
                       "n_batches": n_batches, "burn_attempted_moves": burn, "seed": seed}}


def compare_with_exact_law(sample, exact, min_expected=50.0):
    """Compare per-batch macrostate counts with an exact law (conditional on
    the enumerated macrostates).  Pearson chi2 over cells with expected count
    >= min_expected (the rest pooled), divided by the measured variance
    inflation factor R = <batch variance / binomial variance> (R = 1 for
    independent samples); marginal P(N0) with batch-mean errors."""
    keys = sample["keys"]
    mat = np.asarray(sample["counts"], dtype=float)
    nb = mat.shape[0]
    inside = np.array([k in exact for k in keys], dtype=bool)
    n_tot = float(mat.sum())
    n_in_b = mat[:, inside].sum(axis=1)
    n_in = float(n_in_b.sum())
    col = {k: j for j, k in enumerate(keys)}
    ekeys = sorted(exact, key=lambda k: -exact[k])
    O = np.array([mat[:, col[k]].sum() if k in col else 0.0 for k in ekeys])
    P = np.array([exact[k] for k in ekeys])
    E = n_in * P
    big = E >= min_expected
    Oc = list(O[big]); Ec = list(E[big])
    if (~big).any():
        o_r, e_r = float(O[~big].sum()), float(E[~big].sum())
        if e_r >= min_expected or not Oc:
            Oc.append(o_r); Ec.append(e_r)
        else:
            Oc[-1] += o_r; Ec[-1] += e_r
    Oc, Ec = np.array(Oc), np.array(Ec)
    chi2 = float(np.sum((Oc - Ec) ** 2 / Ec))
    dof = len(Oc) - 1
    # variance inflation from batches, on well-populated cells
    ratios = []
    for j, k in enumerate(ekeys):
        if E[j] < 400.0 or k not in col:
            continue
        f = mat[:, col[k]] / n_in_b
        vb = float(f.var(ddof=1))
        vbin = P[j] * (1 - P[j]) / float(n_in_b.mean())
        ratios.append(vb / vbin)
    R = float(np.mean(ratios)) if ratios else 1.0
    Reff = max(1.0, R)
    pval = chi2_sf(chi2 / Reff, dof) if dof > 0 else None
    zmax = float(np.max(np.abs(Oc - Ec) / np.sqrt(Ec * Reff))) if len(Oc) else 0.0
    lev = defaultdict(float)
    for k, p in exact.items():
        lev[sum(k[:3])] += p
    rows = []
    for n0v in sorted(lev):
        cols = [col[k] for k in ekeys if sum(k[:3]) == n0v and k in col]
        f = mat[:, cols].sum(axis=1) / n_in_b
        m_, e_ = float(f.mean()), float(f.std(ddof=1) / math.sqrt(nb))
        rows.append({"N0": n0v, "exact": lev[n0v], "mc": m_, "err": e_,
                     "z": ((m_ - lev[n0v]) / e_ if e_ > 0 else 0.0)})
    # marginal of m in sandwich 0 for the all-tetrahedron-boundary slices
    sub = {k: p for k, p in exact.items() if k[:3] == (4, 4, 4)}
    zs = sum(sub.values())
    mrows = []
    den = np.array([sum(mat[b, col[k]] for k in sub if k in col) for b in range(nb)])
    for mval in sorted({k[3] for k in sub}):
        pe = sum(p for k, p in sub.items() if k[3] == mval) / zs
        num = np.array([sum(mat[b, col[k]] for k in sub if k in col and k[3] == mval) for b in range(nb)])
        f = num / np.maximum(den, 1.0)
        m_, e_ = float(f.mean()), float(f.std(ddof=1) / math.sqrt(nb))
        mrows.append({"m": mval, "exact": pe, "mc": m_, "err": e_, "z": ((m_ - pe) / e_ if e_ > 0 else 0.0)})
    return {"n_samples": n_tot, "n_inside_enumerated_macrostates": n_in, "fraction_inside": n_in / n_tot,
            "n_macrostates_exact": len(exact), "n_macrostates_visited_inside": int(sum(1 for k in keys if k in exact)),
            "cells": len(Oc), "chi2_pearson": chi2, "dof": dof, "variance_inflation_R": R,
            "n_cells_used_for_R": len(ratios), "chi2_over_R": chi2 / Reff, "p_value": pval,
            "max_abs_z_cell": zmax, "P_N0": rows, "P_m0_given_444": mrows,
            "max_abs_z_P_N0": float(max((abs(r["z"]) for r in rows if r["err"] > 0), default=0.0))}


def gate_exact_class_ensemble(seed, n_samples, n0_max=14):
    """Exact reference for the (2,6)/(6,2)/(4,4) moves at the level of
    isomorphism classes.  T=3, shift moves switched off, hard wall N0 <= n0_max.
    The classes are those REACHABLE from the minimal configuration by
    add/del/flip under the caps (breadth-first search by the reference moves:
    this is not an exhaustive census, see gate_census_* and
    gate_iii_exact_all_moves_* for the move-free tests); for them |Aut| and
    the transition counts are exact, and the stationary law of the capped chain
    on this set is pi(class) ~ exp(k0*N0 - k3*N3) / |Aut|."""
    out = []
    kinds = ("add26", "del62", "flip44")
    n3_max = 36 + 4 * (n0_max - 12)
    states, order, trans = ref_enumerate(3, n3_max, n0_max, verify_rules=True, kinds=kinds)
    inv = {"add26": "del62", "del62": "add26", "flip44": "flip44"}
    npairs, bad = 0, 0
    kcount = Counter()
    for (cA, kind), ctr in trans.items():
        for cB, n in ctr.items():
            nba = trans.get((cB, inv[kind]), {}).get(cA, 0)
            npairs += 1
            kcount[kind] += n
            if n * states[cB]["aut"] != nba * states[cA]["aut"]:
                bad += 1
    levels = Counter(s["cnt"]["N0"] for s in states.values())
    auts = dict(Counter(s["aut"] for s in states.values()))
    out.append(rec("gate_iii_detailed_balance_integer_identity_move_reachable_classes",
                   bad == 0 and all(kcount[k] > 0 for k in kinds),
                   "n(A->B)|Aut B| = n(B->A)|Aut A| on %d class pairs of the %d isomorphism classes reachable by "
                   "add/del/flip with N0 <= %d at T=3 (breadth-first search by the reference moves under the caps, "
                   "not an exhaustive census): %d violations; automorphism orders %s (all trivial: the symmetry "
                   "factor is exercised by the separate non-trivial-automorphism and labelled-count tests)"
                   % (npairs, len(states), n0_max, bad, auts),
                   {"classes": len(states), "classes_by_N0": dict(levels), "class_pairs": npairs,
                    "selection_outcomes_by_kind": dict(kcount), "violations": bad, "aut_orders": auts},
                   hard=True, grade="NUMERICAL"))
    k3 = 0.83
    k0 = 4 * k3 + math.log(0.1)
    for ridx, mix in enumerate(((0.3, 0.3, 0.4, 0.0, 0.0), (0.45, 0.15, 0.4, 0.0, 0.0),
                                (0.15, 0.45, 0.4, 0.0, 0.0))):
        w = {c: Fraction(1, s["aut"]) for c, s in states.items()}
        exact = {c: float(w[c]) * math.exp(k0 * states[c]["cnt"]["N0"] - k3 * states[c]["cnt"]["N3"]) for c in states}
        Z = sum(exact.values())
        exact = {c: v / Z for c, v in exact.items()}
        core = new_core(3, 64, seed + 100 + ridx)
        core.set_params(k0=k0, k3=k3, eps=0.0, target=0, n3_hard_max=n3_max, n0_hard_max=n0_max, mix=mix)
        core.sweep(20000)
        cache = {}
        samples = []
        n0_series = []
        for _ in range(n_samples):
            core.sweep(200)
            d = core.dump()
            key = labelled_complex(d)
            c = cache.get(key)
            if c is None:
                c = ref_canon(RefState.from_dump(d))[0]
                cache[key] = c
            samples.append(c)
            n0_series.append(len(d["vid"]))
        rc = core.audit()
        st = core.stats()
        core.close()
        n = len(samples)
        emp = Counter(samples)
        outside = sum(v for c, v in emp.items() if c not in exact)
        tau_n0, _ = tau_int(np.array(n0_series, dtype=float))
        index = {c: j for j, c in enumerate(exact)}
        sidx = np.array([index.get(c, -1) for c in samples])
        chi2 = 0.0
        zmax = 0.0
        tau_cls = []
        for c, p in exact.items():
            ind = (sidx == index[c]).astype(float)
            tau_c, _ = tau_int(ind)
            tau_cls.append(tau_c)
            z = (emp[c] / n - p) / math.sqrt(p * (1 - p) * 2.0 * tau_c / n)
            chi2 += z * z
            zmax = max(zmax, abs(z))
        dof = len(exact) - 1
        pval = chi2_sf(chi2, dof)
        lev_exact = Counter()
        for c, p in exact.items():
            lev_exact[states[c]["cnt"]["N0"]] += p
        lev_rows = []
        n0a = np.array(n0_series)
        for n0v in sorted(lev_exact):
            ind = (n0a == n0v).astype(float)
            tau_l, _ = tau_int(ind)
            p = lev_exact[n0v]
            sig = math.sqrt(max(p * (1 - p), 1e-300) * 2.0 * tau_l / n)
            lev_rows.append({"N0": n0v, "exact": p, "mc": float(ind.mean()), "sigma": sig,
                             "z": (float(ind.mean()) - p) / sig, "tau_int": tau_l})
        zlev = max(abs(r_["z"]) for r_ in lev_rows)
        ok = (rc == 0 and outside == 0 and len(emp) == len(exact) and pval > 1e-3 and zlev < 4.5)
        out.append(rec("gate_iii_exact_class_ensemble_run%d" % ridx, ok,
                       "add/del/flip only (add:del proposal ratio %.2f), %d samples: class frequencies vs "
                       "exp(k0 N0 - k3 N3)/|Aut| on the %d move-reachable classes: chi2 = %.1f / %d dof (p = %.3f), "
                       "max |z| of P(N0) = %.2f, samples outside the reachable set: %d (cannot be non-zero by "
                       "construction; listed for completeness)"
                       % (mix[0] / mix[1], n, len(exact), chi2, dof, pval, zlev, outside),
                       {"k0": k0, "k3": k3, "mix": mix, "n_samples": n, "classes_exact": len(exact),
                        "classes_visited": len(emp), "tau_int_N0_samples": tau_n0,
                        "tau_int_class_indicator_mean": float(np.mean(tau_cls)),
                        "chi2": chi2, "dof": dof, "p_value": pval, "max_abs_z_class": zmax, "P_N0_rows": lev_rows,
                        "acceptance": [a / max(1, p) for a, p in zip(st["accepted"], st["proposed"])]},
                       hard=True, grade="NUMERICAL"))
    return out


def gate_mix_independence(seed, T=6, target=800, k0=3.0, sweeps=12000):
    """Gate (iii): <N0>, <N22>, <N3> at fixed (k0, k3, eps) must not depend on
    the proposal mix, including asymmetric forward/inverse proposal ratios."""
    mixes = [DEFAULT_MIX, (0.20, 0.05, 0.25, 0.15, 0.35), (0.05, 0.20, 0.10, 0.45, 0.20)]
    eps = 0.005
    core = new_core(T, target, seed)
    k3 = 0.8 + 0.2 * k0
    core.set_params(k0=k0, k3=k3, eps=eps, target=target)
    core.sweep(400 * target)
    for _ in range(6):
        acc = []
        for _i in range(60):
            core.sweep(5 * target)
            acc.append(core.counts()["N3"])
        k3 += 2 * eps * (float(np.mean(acc)) - target)
        core.set_k3(k3)
    core.close()
    res = []
    every = 4
    nblk = 16
    for m, mix in enumerate(mixes):
        core = new_core(T, target, seed + 1 + m)
        core.set_params(k0=k0, k3=k3, eps=eps, target=target, mix=mix)
        core.sweep(max(5000, sweeps // 3) * target)
        ser = {"N0": [], "N22": [], "N3": []}
        for _ in range(sweeps // every):
            core.sweep(every * target)
            c = core.counts()
            for k in ser:
                ser[k].append(c[k])
        rc = core.audit()
        py_audit(core.dump())
        st = core.stats()
        core.close()
        if rc != 0:
            raise AuditError("core audit failed in mix-independence run")
        obs = {}
        for k, v in ser.items():
            d = series_diagnostics(v, every)
            bm = [float(b.mean()) for b in np.array_split(np.asarray(v, dtype=float), nblk)]
            d["block_means_16"] = block_stat(bm)
            d["block_length_over_tau_int"] = (sweeps / nblk) / max(d["tau_int_sweeps"], 1e-9)
            obs[k] = d
        res.append({"mix": mix, "obs": obs,
                    "acceptance": [a / max(1, p) for a, p in zip(st["accepted"], st["proposed"])]})
    zmax = 0.0
    pairs = []
    for a, b in itertools.combinations(range(len(mixes)), 2):
        for k in ("N0", "N22", "N3"):
            da, db = res[a]["obs"][k]["block_means_16"], res[b]["obs"][k]["block_means_16"]
            z = (da["mean"] - db["mean"]) / math.sqrt(da["err"] ** 2 + db["err"] ** 2)
            pairs.append({"mixes": [a, b], "obs": k, "z": z})
            zmax = max(zmax, abs(z))
    short = min(r["obs"][k]["block_length_over_tau_int"] for r in res for k in ("N0", "N22", "N3"))
    flagged = short < BLOCK_TAU
    return [rec("gate_iii_proposal_mix_independence", zmax < 4.0 and not flagged,
                "N3 = %d, T = %d, k0 = %.1f, three proposal mixes incl. 4:1 and 1:4 add:del: max pairwise |z| of "
                "<N0>, <N22>, <N3> = %.2f (errors from 16 blocks per run, shortest block = %.0f tau_int)"
                % (target, T, k0, zmax, short),
                {"T": T, "target_N3": target, "k0": k0, "k3": k3, "eps": eps, "runs": res, "pairwise_z": pairs,
                 "max_abs_z": zmax, "blocks_shorter_than_20_tau_int": flagged}, hard=True, grade="NUMERICAL")]


# ----------------------------------------------------------------------------
# Simulation driver
# ----------------------------------------------------------------------------
PROD_MIX = (0.06, 0.06, 0.08, 0.40, 0.40)
LN2 = math.log(2.0)
LN3 = math.log(3.0)


def k3_guess(k0):
    return 1.03 + 0.16 * k0 + (0.08 * (k0 - 5.0) if k0 > 5.0 else 0.0)


def T_for_volume(n3):
    """Number of slices used at volume N3: the smallest even integer >=
    N3^(1/3) (at least 8).  DECLARED DIMENSION-LIKE INPUT: the box grows as if
    the time extent of the universe scaled like N3^(1/3), i.e. as for d_H = 3.
    A check compares runs at a larger T."""
    return int(max(8, 2 * math.ceil(round(n3 ** (1.0 / 3.0), 6) / 2.0)))


def tune_k3(core, target, eps, rounds, sweeps_per_round, every=4):
    """Pseudo-critical tuning: with the volume term eps*(N3-target)^2 the
    stationary <N3> sits at target + (k3c-k3)/(2 eps); iterate
    k3 <- k3 + 2 eps (<N3> - target)."""
    k3 = core.params["k3"]
    hist = []
    for _ in range(rounds):
        vals = []
        for _i in range(max(2, sweeps_per_round // every)):
            core.sweep(every * target)
            vals.append(core.counts()["N3"])
        m = float(np.mean(vals[len(vals) // 4:]))
        k3 += 2.0 * eps * (m - target)
        core.set_k3(k3)
        hist.append((k3, m))
    return k3, hist


def prepare_core(seed, T, target, k0, eps, stages=None, grow_sweeps=150, tune_rounds=5, tune_sweeps=100,
                 mix=PROD_MIX):
    """Grow from the minimal configuration and tune k3.  'stages' is the list
    of k0 values visited (default: pre-thermalise at min(k0, 2.0), then k0).
    No lump is put in by hand ('unseeded' start)."""
    core = new_core(T, target, seed)
    if stages is None:
        stages = [min(k0, 2.0), k0] if k0 > 2.0 else [k0]
    k3 = k3_guess(stages[0])
    for st, kk in enumerate(stages):
        if st > 0:
            k3 += k3_guess(kk) - k3_guess(stages[st - 1])
        core.set_params(k0=kk, k3=k3, eps=eps, target=target, mix=mix)
        core.sweep(grow_sweeps * target)
        k3, _ = tune_k3(core, target, eps, tune_rounds, tune_sweeps)
    rc = core.audit()
    if rc != 0:
        raise AuditError("core audit failed rc=%d after preparation" % rc)
    return core


def tau_guess(k0):
    """Rough N22/N3 used only to size the seeded initial slices."""
    return float(np.clip(0.47 - 0.048 * k0, 0.02, 0.6))


def prepare_seeded(seed, T, target, k0, eps, seed_B, mix=PROD_MIX, shift_sweeps=300, tune_rounds=5,
                   tune_sweeps=100):
    """Initial condition with a single lump: slice areas are grown by forced
    (2,6) insertions to N2(t) = 4 + A cos^2((t - T/2)/seed_B) (support
    |t - T/2| < pi seed_B/2), with A fixed by the target volume.  Then the
    (2,2) sector is equilibrated with the slices frozen (shift moves only,
    no volume term), and finally k3 is tuned with all moves on.
    DECLARED TARGET-GEOMETRY INPUT: the seed has the cos^2 (S^3) shape; seed_B
    is an initial-condition parameter only.  Checks compare narrow seeds, wide
    seeds and unseeded starts."""
    core = new_core(T, target, seed)
    n31_tot = 0.5 * target * (1.0 - tau_guess(k0))
    t = np.arange(T)
    u = np.clip((t - T // 2) / seed_B, -np.pi / 2, np.pi / 2)
    shape = np.cos(u) ** 2
    A = max(0.0, (n31_tot - 4 * T) / shape.sum())
    for tt in range(T):
        n_add = int(round(A * shape[tt] / 2.0))
        if n_add > 0:
            core.seed_slice(tt, n_add)
    rc = core.audit()
    if rc != 0:
        raise AuditError("core audit failed rc=%d after seeding" % rc)
    k3 = k3_guess(k0)
    core.set_params(k0=k0, k3=k3, eps=0.0, target=target, mix=(0.0, 0.0, 0.0, 0.5, 0.5))
    core.sweep(shift_sweeps * target)
    core.set_params(k0=k0, k3=k3, eps=eps, target=target, mix=mix)
    core.sweep(20 * target)
    k3, _ = tune_k3(core, target, eps, tune_rounds, tune_sweeps)
    rc = core.audit()
    if rc != 0:
        raise AuditError("core audit failed rc=%d after seeded preparation" % rc)
    return core


def prepare_t3(seed, target, k0, eps, start, rule=0, mix=DEFAULT_MIX):
    """T = 3 system at engine coupling k0 (vertex rule 'rule').  The system is
    first equilibrated at another coupling and then switched to k0, so that
    O2 = N22/N31 approaches its value from a known side:
      'above' : pre-equilibrated at uniform-measure k0 - 1 (O2 starts higher);
      'below' : pre-equilibrated at min(k0 + 1, 4.9) (O2 starts lower, still in
                the extended phase);
      'low'   : pre-equilibrated deep in the (2,2)-rich region (uniform-measure
                k0 = -1.7);
      'high'  : pre-equilibrated in the degenerate phase (uniform-measure
                k0 = 6.6).
    'above'/'below' are the two-sided thermalisation control of the curve
    points; 'low'/'high' are used for the bracket of the transition, where
    the stability of each phase is the question."""
    core = new_core(3, target, seed)
    core.set_vertex_rule(rule)
    conv = LN2 if rule == 1 else 0.0      # engine k0 that corresponds to a uniform-measure k0
    k0u = k0 - conv
    if start in ("low", "above", "below"):
        kpre = {"low": -1.7, "above": k0u - 1.0, "below": min(k0u + 1.0, 4.9)}[start]
        core.set_params(k0=kpre + conv, k3=k3_guess(kpre), eps=eps, target=target, mix=mix)
        core.sweep(150 * target)
        tune_k3(core, target, eps, 4, 100)
        core.sweep(300 * target)
    elif start == "high":
        core.set_params(k0=6.6 + conv, k3=2.21, eps=eps, target=target, mix=mix)
        core.sweep(300 * target)
        tune_k3(core, target, eps, 4, 100)
        core.sweep(1000 * target)
    else:
        raise ValueError(start)
    core.set_params(k0=k0, k3=k3_guess(k0u), eps=eps, target=target, mix=mix)
    core.sweep(150 * target)
    tune_k3(core, target, eps, 6, 100)
    rc = core.audit()
    if rc != 0:
        raise AuditError("core audit failed rc=%d after T=3 preparation" % rc)
    return core


def bulk_origins(core, rng, n_orig):
    """Random tetrahedra in the bulk of the universe: sandwiches whose volume
    is at least half of the largest sandwich volume."""
    d = core.dump()
    vol = np.bincount(d["time"], minlength=core.T)
    good = vol >= 0.5 * vol.max()
    cand = d["ids"][good[d["time"]]]
    return rng.choice(cand, size=min(n_orig, len(cand)), replace=False)


def produce(core, target, n_sweeps, every, audit_every_sweeps, geom=None, rng=None):
    """Production run.  Returns time series (one entry per 'every' sweeps) and
    optional dual-graph measurements (ball shells, return probabilities)."""
    T = core.T
    n = n_sweeps // every
    ser = {k: np.zeros(n, dtype=np.int64) for k in ("N0", "N3", "N31", "N22")}
    prof31 = np.zeros((n, T), dtype=np.int32)
    prof3 = np.zeros((n, T), dtype=np.int32)
    audits, audit_fail = 0, 0
    balls, walks, lazy_walks = [], [], []
    core.reset_stats()
    for i in range(n):
        core.sweep(every * target)
        c = core.counts()
        p = core.profile()
        for k in ser:
            ser[k][i] = c[k]
        prof31[i] = p["N31"]
        prof3[i] = p["N31"] + p["N13"] + p["N22"]
        if (i + 1) % max(1, audit_every_sweeps // every) == 0:
            audits += 1
            if core.audit() != 0:
                audit_fail += 1
        if geom is not None and (i + 1) % geom["every_meas"] == 0:
            org = bulk_origins(core, rng, geom["n_orig"])
            balls.append(core.balls(org, geom["rmax"]).mean(axis=0))
            walks.append(core.diffuse(org, geom["smax"], 0.0).mean(axis=0))
            lazy_walks.append(core.diffuse(org, geom["smax"], 0.5).mean(axis=0))
    audits += 1
    if core.audit() != 0:
        audit_fail += 1
    st = core.stats()
    out = {"series": ser, "prof31": prof31, "prof3": prof3, "every": every, "core_audits": audits,
           "core_audit_failures": audit_fail,
           "acceptance": [a / max(1, p) for a, p in zip(st["accepted"], st["proposed"])],
           "geom_reject_fraction": [g / max(1, p) for g, p in zip(st["geom_rejected"], st["proposed"])]}
    if geom is not None:
        out["balls"] = np.array(balls)
        out["walks"] = np.array(walks)
        out["lazy_walks"] = np.array(lazy_walks)
    return out


def roughness(prof):
    """R = sum_t |V(t+1)-V(t)| / (2 sum_t V(t)) per configuration: small for a
    smooth extended universe, O(1) for uncorrelated neighbouring slices."""
    prof = np.asarray(prof, dtype=float)
    return np.abs(np.roll(prof, -1, axis=1) - prof).sum(axis=1) / (2.0 * prof.sum(axis=1))


# ----------------------------------------------------------------------------
# Worker jobs (top-level, picklable)
# ----------------------------------------------------------------------------
def job_validation(cfg):
    build_core(allow_compile=False)
    t0 = time.time()
    part = cfg["part"]
    extra = {}
    if part == "inverse":
        recs = gate_move_inverse(cfg["seed"], trials_per_kind=cfg["trials"])
    elif part == "kernel":
        recs = gate_kernel_vs_reference(cfg["seed"], n_states=cfg["n_states"])
        recs += gate_db_identity_random_states(cfg["seed"] + 1, n_states=cfg["n_db_states"])
    elif part == "census":
        recs, tab = gate_exact_census(mmax=cfg["mmax"], bfs_cap=cfg["bfs_cap"], n_sym_states=cfg["n_sym_states"])
        extra["tables"] = {"F_4_4": tab["F44"], "mmax_4_4": cfg["mmax"]}
    elif part == "table":
        recs, tab = gate_count_table(cfg["L"], cfg["U"], cfg["mmax"])
        extra["tables"] = tab
    elif part == "exact":
        recs = []
        extra["sample"] = sample_macrostates(cfg["seed"], cfg["k0"], cfg["k3"], cfg["n0cap"], cfg["n_samples"],
                                             cfg["stride"], mix=cfg["mix"], eps=cfg["eps"], target=cfg["target"],
                                             rule=cfg["rule"])
        extra["name"] = cfg["name"]
        extra["mcut"] = cfg["mcut"]
    elif part == "class":
        recs = gate_exact_class_ensemble(cfg["seed"], cfg["n_samples"], n0_max=cfg["n0_max"])
    elif part == "mix":
        recs = gate_mix_independence(cfg["seed"], target=cfg["target"], sweeps=cfg["sweeps"])
    else:
        raise ValueError(part)
    out = {"kind": "validation", "part": part, "records": recs, "seed": cfg["seed"], "wall_s": time.time() - t0}
    out.update(extra)
    return out


def job_profile(cfg):
    """Extended-phase run (one independent chain) at fixed (k0, N3, T): volume
    profile, dual-graph ball growth and return probabilities."""
    build_core(allow_compile=False)
    t0 = time.time()
    target, k0, eps, T = cfg["target"], cfg["k0"], cfg["eps"], cfg["T"]
    rng = np.random.default_rng(cfg["seed"] + 7)
    if cfg["seed_kind"] == "unseeded":
        core = prepare_core(cfg["seed"], T, target, k0, eps, stages=[k0])
    else:
        core = prepare_seeded(cfg["seed"], T, target, k0, eps, cfg["seed_B"])
    py_audit(core.dump())
    core.sweep(cfg["therm_sweeps"] // 2 * target)
    k3, _ = tune_k3(core, target, eps, 3, 100)
    core.sweep(cfg["therm_sweeps"] // 2 * target)
    geom = None
    if cfg.get("geom"):
        n_meas = cfg["sweeps"] // cfg["every"]
        geom = {"every_meas": max(1, n_meas // cfg["geom"]["n_configs"]), "n_orig": cfg["geom"]["n_orig"],
                "rmax": int(6 * target ** (1 / 3) + 3 * T), "smax": int(min(4000, 2.5 * target ** (2 / 3)))}
    res = produce(core, target, cfg["sweeps"], cfg["every"], cfg["audit_every"], geom=geom, rng=rng)
    pa = py_audit(core.dump())
    core.close()
    res.update({"kind": "profile", "tag": cfg["tag"], "target": target, "k0": k0, "k3": k3, "eps": eps, "T": T,
                "seed": cfg["seed"], "seed_B": cfg["seed_B"], "seed_kind": cfg["seed_kind"],
                "therm_sweeps": cfg["therm_sweeps"],
                "py_audit_final": {k: pa[k] for k in ("N0", "N1", "N2", "N3", "chi")}, "py_audits": 2,
                "geom_cfg": geom, "wall_s": time.time() - t0})
    return res


def job_scan(cfg):
    """One chain of runs across the transition, stepping k0 in one direction
    and re-using the configuration (hysteresis protocol).  'up' chains start
    from a seeded extended universe, 'down' chains from a configuration grown
    directly at the largest k0 (decoupled phase)."""
    build_core(allow_compile=False)
    t0 = time.time()
    target, eps, T = cfg["target"], cfg["eps"], cfg["T"]
    k0s = list(cfg["k0s"])
    if cfg["start"] == "extended":
        core = prepare_seeded(cfg["seed"], T, target, k0s[0], eps, cfg["seed_B"])
    else:
        core = prepare_core(cfg["seed"], T, target, k0s[0], eps, stages=[k0s[0]])
    core.sweep(3 * cfg["therm_sweeps"] * target)
    points = []
    audits = fails = 0
    k3 = core.params["k3"]
    prev = k0s[0]
    for k0 in k0s:
        k3 += k3_guess(k0) - k3_guess(prev)
        prev = k0
        core.set_params(k0=k0, k3=k3, eps=eps, target=target, mix=PROD_MIX)
        k3, _ = tune_k3(core, target, eps, 3, cfg["tune_sweeps"])
        core.sweep(cfg["therm_sweeps"] * target)
        res = produce(core, target, cfg["sweeps"], cfg["every"], cfg["audit_every"])
        audits += res["core_audits"]
        fails += res["core_audit_failures"]
        s = res["series"]
        tau = s["N22"] / s["N3"]
        points.append({"k0": k0, "k3": k3, "k3c_est": k3 + 2 * eps * (float(s["N3"].mean()) - target),
                       "tau": tau, "n0_over_n3": s["N0"] / s["N3"], "rough": roughness(res["prof31"]),
                       "vmax_frac": res["prof31"].max(axis=1) / res["prof31"].sum(axis=1),
                       "mean_N3": float(s["N3"].mean()), "acceptance": res["acceptance"], "every": res["every"]})
    pa = py_audit(core.dump())
    core.close()
    return {"kind": "scan", "target": target, "T": T, "direction": cfg["direction"], "points": points,
            "core_audits": audits, "core_audit_failures": fails, "py_audits": 1, "seed": cfg["seed"],
            "sweeps_per_point": cfg["sweeps"], "therm_sweeps_per_point": cfg["therm_sweeps"],
            "py_audit_final": {k: pa[k] for k in ("N0", "N1", "N2", "N3", "chi")}, "wall_s": time.time() - t0}


def job_point(cfg):
    """Single (k0, N3, T) chain for the comparison with the AJL curve:
    tau = N22/N3 time series."""
    build_core(allow_compile=False)
    t0 = time.time()
    target, eps, T, k0 = cfg["target"], cfg["eps"], cfg["T"], cfg["k0"]
    core = prepare_seeded(cfg["seed"], T, target, k0, eps, cfg["seed_B"])
    core.sweep(cfg["therm_sweeps"] * target)
    k3, _ = tune_k3(core, target, eps, 3, 100)
    core.sweep(cfg["therm_sweeps"] // 2 * target)
    res = produce(core, target, cfg["sweeps"], cfg["every"], cfg["audit_every"])
    pa = py_audit(core.dump())
    core.close()
    s = res["series"]
    return {"kind": "point", "label": cfg["label"], "target": target, "T": T, "k0": k0, "k3": k3,
            "k3c_est": k3 + 2 * eps * (float(s["N3"].mean()) - target), "seed_kind": cfg["seed_kind"],
            "tau": s["N22"] / s["N3"], "every": res["every"],
            "core_audits": res["core_audits"], "core_audit_failures": res["core_audit_failures"], "py_audits": 1,
            "py_audit_final": {k: pa[k] for k in ("N0", "N1", "N2", "N3", "chi")}, "seed": cfg["seed"],
            "wall_s": time.time() - t0}


def job_t3(cfg):
    """T = 3 chain (comparison with Brunekreef-Loll arXiv:2208.12718): time
    series of O2 = N22/N31 at engine coupling cfg['k0'] with vertex rule
    cfg['rule'], from a 'low' or 'high' start."""
    build_core(allow_compile=False)
    t0 = time.time()
    target, eps, k0 = cfg["target"], cfg["eps"], cfg["k0"]
    core = prepare_t3(cfg["seed"], target, k0, eps, cfg["start"], rule=cfg["rule"])
    every = cfg["every"]
    relax = []
    nrel = max(1, cfg["therm_sweeps"] // 20 // every)
    for _ in range(20):
        acc = 0.0
        for _j in range(nrel):
            core.sweep(every * target)
            c = core.counts()
            acc += c["N22"] / c["N31"]
        relax.append(acc / nrel)
    k3 = core.params["k3"]
    n = cfg["sweeps"] // every
    o2 = np.zeros(n)
    n0 = np.zeros(n)
    n3 = np.zeros(n)
    audits = fails = 0
    for i in range(n):
        core.sweep(every * target)
        c = core.counts()
        o2[i] = c["N22"] / c["N31"]
        n0[i] = c["N0"]
        n3[i] = c["N3"]
        if (i + 1) % max(1, cfg["audit_every"] // every) == 0:
            audits += 1
            if core.audit() != 0:
                fails += 1
    audits += 1
    if core.audit() != 0:
        fails += 1
    pa = py_audit(core.dump())
    core.close()
    return {"kind": "t3", "label": cfg["label"], "target": target, "T": 3, "k0": k0, "k0_BL": cfg["k0_BL"],
            "rule": cfg["rule"], "start": cfg["start"], "k3": k3, "o2": o2, "n0": n0, "n3": n3, "every": every,
            "relaxation_O2_during_thermalisation": relax, "therm_sweeps": 20 * nrel * every,
            "k3c_est": k3 + 2 * eps * (float(n3.mean()) - target),
            "core_audits": audits, "core_audit_failures": fails, "py_audits": 1,
            "py_audit_final": {k: pa[k] for k in ("N0", "N1", "N2", "N3", "chi")}, "seed": cfg["seed"],
            "wall_s": time.time() - t0}


def run_job(job):
    kind = job["job"]
    if kind == "validation":
        return job_validation(job)
    if kind == "profile":
        return job_profile(job)
    if kind == "scan":
        return job_scan(job)
    if kind == "point":
        return job_point(job)
    if kind == "t3":
        return job_t3(job)
    raise ValueError(kind)


def run_job_recorded(job):
    """Worker entry point.  Any exception (failed audit, core error, failed
    assertion) is turned into a 'failed' record so that it is written to the
    receipt; the parent then exits non-zero.  Nothing is swallowed."""
    import traceback
    t0 = time.time()
    try:
        return run_job(job)
    except Exception as exc:  # recorded and re-reported by the parent, never ignored
        return {"kind": "failed", "job": {k: v for k, v in job.items() if k not in ("geom",)},
                "error": "%s: %s" % (type(exc).__name__, exc), "traceback": traceback.format_exc(),
                "seed": job.get("seed"), "wall_s": time.time() - t0}


# ----------------------------------------------------------------------------
# Analysis: volume profile
# ----------------------------------------------------------------------------
def align_profiles(prof):
    """Centre-of-volume alignment on the periodic time circle: the centre is
    the circular mean t_c = (T/2pi) arg sum_t V(t) exp(2 pi i t/T); every
    configuration is rolled by an integer so that round(t_c) -> T//2."""
    prof = np.asarray(prof)
    n, T = prof.shape
    z = prof @ np.exp(2j * np.pi * np.arange(T) / T)
    tc = np.angle(z) * T / (2.0 * np.pi)
    shift = (T // 2 - np.rint(tc).astype(int)) % T
    idx = (np.arange(T)[None, :] - shift[:, None]) % T
    return np.take_along_axis(prof, idx, axis=1), tc


_SMEAR = np.array([-0.4, -0.2, 0.0, 0.2, 0.4])


def _smeared(f, t):
    """Average of f over the uniform +-1/2 slice jitter left by integer alignment."""
    return np.mean([f(t + d) for d in _SMEAR], axis=0)


def model_cosp(t, s, A, t0, B, p):
    def f(x):
        u = np.clip((x - t0) / B, -np.pi / 2, np.pi / 2)
        return s + A * np.cos(u) ** p
    return _smeared(f, t)


def model_gauss(t, s, A, t0, w):
    return _smeared(lambda x: s + A * np.exp(-0.5 * ((x - t0) / w) ** 2), t)


def _lsq(fun, p0, lo, hi, t, y, err):
    """Bounded least squares.  Returns (parameters, chi2, list of booleans:
    parameter ended on one of its bounds)."""
    from scipy.optimize import least_squares
    lo = np.asarray(lo, dtype=float)
    hi = np.asarray(hi, dtype=float)
    p0 = np.clip(np.asarray(p0, dtype=float), lo + 1e-9, hi - 1e-9)
    r = least_squares(lambda p: (fun(t, *p) - y) / err, p0, bounds=(lo, hi), x_scale="jac", max_nfev=2000)
    tol = 1e-6 * (1.0 + np.abs(hi - lo))
    at = [bool(abs(x - l) < e or abs(x - h) < e) for x, l, h, e in zip(r.x, lo, hi, tol)]
    return r.x, float(np.sum(r.fun ** 2)), at


def fit_profile_models(t, y, err, fixed_s=None, with_box=True):
    """Fit cos^2, cos^3, cos^p (free p), Gaussian and the flat-plus-stalk box
    to a profile.  With fixed_s the stalk level is not a parameter (bulk
    window fits).  Returns {model: {params, chi2, k, dof, aic, r2,
    params_at_bound}}.  A fit with a parameter on a bound is flagged and its
    parameter errors are meaningless."""
    y = np.asarray(y, dtype=float)
    t = np.asarray(t, dtype=float)
    err = np.asarray(err, dtype=float)
    n = len(y)
    s0 = float(np.min(y)) if fixed_s is None else float(fixed_s)
    A0 = float(np.max(y) - s0)
    wgt = np.clip(y - s0, 0, None)
    t00 = float(np.sum(t * wgt) / np.sum(wgt))
    sig = math.sqrt(max(float(np.sum(wgt * (t - t00) ** 2) / np.sum(wgt)), 0.25))
    span = float(t.max() - t.min()) + 2.0
    sst = float(np.sum(((y - np.average(y, weights=1 / err ** 2)) / err) ** 2))
    out = {}

    def finish(name, pars, chi2, k, names, at):
        dof = n - k
        out[name] = {"params": {a: float(b) for a, b in zip(names, pars)}, "chi2": chi2, "k": k, "dof": dof,
                     "chi2_dof": chi2 / max(dof, 1), "aic": chi2 + 2 * k, "r2_weighted": 1.0 - chi2 / sst,
                     "params_at_bound": [a for a, f in zip(names, at) if f]}

    free_s = fixed_s is None
    for name, p in (("cos2", 2.0), ("cos3", 3.0)):
        B0 = sig / math.sqrt(max(np.pi ** 2 / 12 - 0.5, 1e-9)) if p == 2.0 else sig / 0.4755
        if free_s:
            x, c2, at = _lsq(lambda tt, s, A, t0, B: model_cosp(tt, s, A, t0, B, p), [s0, A0, t00, B0],
                             [0, 0, t.min() - 1, 0.3], [np.max(y), 10 * A0 + 1, t.max() + 1, span], t, y, err)
            finish(name, x, c2, 4, ["s", "A", "t0", "B"], at)
        else:
            x, c2, at = _lsq(lambda tt, A, t0, B: model_cosp(tt, s0, A, t0, B, p), [A0, t00, B0],
                             [0, t.min() - 1, 0.3], [10 * A0 + 1, t.max() + 1, span], t, y, err)
            finish(name, x, c2, 3, ["A", "t0", "B"], at)
    best = None
    for pstart in (1.5, 2.0, 3.0):
        B0 = sig / 0.568 * math.sqrt(pstart / 2.0)
        if free_s:
            x, c2, at = _lsq(model_cosp, [s0, A0, t00, B0, pstart], [0, 0, t.min() - 1, 0.3, 0.3],
                             [np.max(y), 10 * A0 + 1, t.max() + 1, 3 * span, P_MAX], t, y, err)
        else:
            x, c2, at = _lsq(lambda tt, A, t0, B, p: model_cosp(tt, s0, A, t0, B, p), [A0, t00, B0, pstart],
                             [0, t.min() - 1, 0.3, 0.3], [10 * A0 + 1, t.max() + 1, 3 * span, P_MAX], t, y, err)
        if best is None or c2 < best[1]:
            best = (x, c2, at)
    finish("cosp", best[0], best[1], 5 if free_s else 4, (["s"] if free_s else []) + ["A", "t0", "B", "p"], best[2])
    if free_s:
        x, c2, at = _lsq(model_gauss, [s0, A0, t00, sig], [0, 0, t.min() - 1, 0.2],
                         [np.max(y), 10 * A0 + 1, t.max() + 1, span], t, y, err)
        finish("gauss", x, c2, 4, ["s", "A", "t0", "w"], at)
    else:
        x, c2, at = _lsq(lambda tt, A, t0, w: model_gauss(tt, s0, A, t0, w), [A0, t00, sig],
                         [0, t.min() - 1, 0.2], [10 * A0 + 1, t.max() + 1, span], t, y, err)
        finish("gauss", x, c2, 3, ["A", "t0", "w"], at)
    if with_box:
        # flat-plus-stalk null: grid over the two edges, linear solve for (s, A)
        best = None
        grid = np.arange(t.min() - 0.5, t.max() + 0.75, 0.25)
        w2 = 1.0 / err ** 2
        for i, lo in enumerate(grid):
            for hi in grid[i + 2:]:
                g = _smeared(lambda x: ((x > lo) & (x < hi)).astype(float), t)
                if free_s:
                    M = np.array([[np.sum(w2), np.sum(w2 * g)], [np.sum(w2 * g), np.sum(w2 * g * g)]])
                    rhs = np.array([np.sum(w2 * y), np.sum(w2 * g * y)])
                    det = M[0, 0] * M[1, 1] - M[0, 1] ** 2
                    if abs(det) < 1e-12 * M[0, 0] * M[1, 1] + 1e-300:
                        continue
                    s_, A_ = np.linalg.solve(M, rhs)
                else:
                    den = np.sum(w2 * g * g)
                    if den <= 0:
                        continue
                    s_, A_ = s0, np.sum(w2 * g * (y - s0)) / den
                c2 = float(np.sum(w2 * (s_ + A_ * g - y) ** 2))
                if best is None or c2 < best[1]:
                    best = ((s_, A_, lo, hi), c2)
        if free_s:
            finish("box", best[0], best[1], 4, ["s", "A", "lo", "hi"], [False] * 4)
        else:
            finish("box", best[0][1:], best[1], 3, ["A", "lo", "hi"], [False] * 3)
    amin = min(v["aic"] for k, v in out.items() if k != "cosp")
    for v in out.values():
        v["delta_aic_vs_best_fixed_shape"] = v["aic"] - amin
    return out


P_MAX = 12.0     # upper bound of the free exponent p in cos^p fits (a fit ending there is flagged)
FIXED_SHAPES = ("cos2", "cos3", "gauss", "box")


def blob_summary(mean):
    """Stalk level, stalk share of the volume, blob volume, centroid and rms
    width of a mean profile."""
    mean = np.asarray(mean, dtype=float)
    T = len(mean)
    s = float(np.median(np.sort(mean)[:max(2, T // 4)]))
    w = np.clip(mean - s, 0, None)
    w[w < 0.02 * w.max()] = 0.0
    t = np.arange(T)
    nb = float(w.sum())
    t0 = float(np.sum(t * w) / nb)
    width = math.sqrt(float(np.sum(w * (t - t0) ** 2) / nb))
    return {"stalk": s, "stalk_volume_share": float(s * T / mean.sum()), "blob_volume": nb, "t0": t0,
            "rms_width": width, "peak": float(mean.max()), "peak_over_stalk": float(mean.max() / s)}


def _chain_shape_series(run, key):
    al, _ = align_profiles(run[key])
    T = al.shape[1]
    bs = blob_summary(al.mean(axis=0))
    w0 = np.clip(al - bs["stalk"], 0, None).astype(float)
    t = np.arange(T)
    cw = np.sqrt((w0 * (t - T // 2) ** 2).sum(axis=1) / np.maximum(w0.sum(axis=1), 1.0))
    return al, cw, al.max(axis=1).astype(float)


def analyse_group(runs, key="prof31", with_fits=True):
    """Analysis of a group of INDEPENDENT chains at the same (k0, N3, T).
    Errors: every chain is cut into n_split equal blocks, each at least
    BLOCK_TAU integrated autocorrelation times of the slowest shape observable
    long (n_split = 1 if the chain is shorter than 2*BLOCK_TAU tau_int); all
    errors are the scatter of block values (linear quantities) or a
    delete-one-block jackknife (fit parameters) over all blocks of all chains.
    With fewer than MIN_BLOCKS blocks, or chains shorter than BLOCK_TAU
    tau_int, the error is reported as not determined."""
    runs = sorted(runs, key=lambda r: r["seed"])
    every = runs[0]["every"]
    T = runs[0]["T"]
    t = np.arange(T, dtype=float)
    als, cws, vms = [], [], []
    for r in runs:
        al, cw, vm = _chain_shape_series(r, key)
        als.append(al); cws.append(cw); vms.append(vm)
    obs_series = {"rms_width": cws, "v_max": vms,
                  "tau_N22_over_N3": [r["series"]["N22"] / r["series"]["N3"] for r in runs],
                  "N0_over_N3": [r["series"]["N0"] / r["series"]["N3"] for r in runs]}
    ac = {}
    for name, lst in obs_series.items():
        taus = [tau_int_robust(x) * every for x in lst]
        ac[name] = {"tau_int_sweeps_per_chain": taus, "tau_int_sweeps_mean": float(np.mean(taus)),
                    "tau_int_sweeps_max": float(np.max(taus))}
    tau_star = max(ac["rms_width"]["tau_int_sweeps_mean"], ac["v_max"]["tau_int_sweeps_mean"])
    n_rows = min(len(a) for a in als)
    chain_sweeps = n_rows * every
    n_split, long_enough = split_blocks(n_rows, every, tau_star)
    blocks, half_diff = [], []
    obs_blocks = defaultdict(list)
    for ci, al in enumerate(als):
        for seg in np.array_split(np.arange(len(al)), n_split):
            blocks.append(al[seg].mean(axis=0))
            for name, lst in obs_series.items():
                obs_blocks[name].append(float(np.mean(lst[ci][seg])))
        h = len(al) // 2
        half_diff.append(float(cws[ci][h:].mean() - cws[ci][:h].mean()))
    B = np.array(blocks)
    nb = B.shape[0]
    determined = bool(nb >= MIN_BLOCKS and long_enough)
    mean = B.mean(axis=0)
    err_raw = B.std(axis=0, ddof=1) / math.sqrt(nb) if nb > 1 else np.full(T, np.nan)
    err = np.maximum(np.nan_to_num(err_raw, nan=1.0), 1e-6)
    bs = blob_summary(mean)

    def jk(fun):
        full, e, _ = jackknife_blocks(B, fun)
        return [float(full), (float(e) if (e is not None and determined) else None)]

    quant = {"rms_width": jk(lambda m: blob_summary(m)["rms_width"]),
             "blob_volume": jk(lambda m: blob_summary(m)["blob_volume"]),
             "stalk": jk(lambda m: blob_summary(m)["stalk"]),
             "stalk_volume_share": jk(lambda m: blob_summary(m)["stalk_volume_share"]),
             "peak": jk(lambda m: float(np.max(m))),
             "peak_over_stalk": jk(lambda m: blob_summary(m)["peak_over_stalk"])}
    for d in (2.0, 3.0, 4.0):
        quant["rms_width_over_blob_volume_pow_1_over_%g" % d] = jk(
            lambda m, d=d: blob_summary(m)["rms_width"] / blob_summary(m)["blob_volume"] ** (1.0 / d))
    scal = {name: block_stat(v) for name, v in obs_blocks.items()}
    if not long_enough:
        for v in scal.values():
            v["error_determined"] = False
    # drift between the first and second half of every chain (paired over chains)
    hd = np.array(half_diff)
    drift_t = float(hd.mean() / (hd.std(ddof=1) / math.sqrt(len(hd)))) if len(hd) > 1 and hd.std() > 0 else 0.0
    reasons = []
    if nb < MIN_BLOCKS:
        reasons.append("fewer than %d independent blocks" % MIN_BLOCKS)
    if not long_enough:
        reasons.append("chains shorter than %g tau_int of the slowest shape observable" % BLOCK_TAU)
    if chain_sweeps < 40.0 * tau_star:
        reasons.append("chains shorter than 40 tau_int (chain-averaged robust estimate, slowest shape observable)")
    if abs(drift_t) > 4.0:
        reasons.append("first-half/second-half drift of the rms width: paired t = %.1f over chains" % drift_t)
    out = {"T": T, "n_chains": len(runs), "sweeps_per_chain": int(chain_sweeps), "blocks_per_chain": n_split,
           "n_blocks": nb, "block_length_sweeps": chain_sweeps / n_split,
           "block_length_over_tau_int": chain_sweeps / n_split / tau_star,
           "tau_int_shape_sweeps_used_for_blocking": tau_star, "autocorrelation": ac,
           "chain_length_over_tau_int": chain_sweeps / tau_star,
           "chain_length_over_largest_single_chain_tau_int": chain_sweeps / max(
               ac["rms_width"]["tau_int_sweeps_max"], ac["v_max"]["tau_int_sweeps_max"]),
           "tau_int_estimator": "per chain: max of the Sokal automatic-window estimate and batch-means estimates "
                                "at bin lengths n/64, n/32, n/16; averaged over chains",
           "errors_determined": determined, "mean": mean, "err": (err_raw if determined else None),
           "err_indicative": err_raw, "blocks": B, "blob": bs, "quantities": quant, "scalars": scal,
           "drift_paired_t_rms_width": drift_t, "not_thermalised": bool(reasons), "flag_reasons": reasons,
           "seeds": [r["seed"] for r in runs], "seed_kinds": [r.get("seed_kind") for r in runs]}
    if not with_fits:
        return out
    full = fit_profile_models(t, mean, err)
    win = (mean - bs["stalk"]) > 0.15 * (mean.max() - bs["stalk"])
    bulk = fit_profile_models(t[win], mean[win], err[win], fixed_s=bs["stalk"])
    out["fits_full_circle"] = full
    out["fits_bulk_window"] = bulk
    out["bulk_window_points"] = int(win.sum())
    out["aic_ranking_full_circle"] = [k for _, k in sorted((full[k]["aic"], k) for k in FIXED_SHAPES)]
    out["aic_ranking_bulk_window"] = [k for _, k in sorted((bulk[k]["aic"], k) for k in FIXED_SHAPES)]
    # block-by-block fits: which of the three lump shapes has the lowest AIC in each independent
    # block (the flat-plus-stalk box is tested on the pooled profile only), and the free exponent p
    # of each block (blocks whose fit ends on a bound are counted separately)
    eb = err * math.sqrt(nb)
    votes = Counter()
    pvals, p_bound, Bvals = [], 0, []
    for b in range(nb):
        fb = fit_profile_models(t, B[b], eb, with_box=False)
        votes[min(("cos2", "cos3", "gauss"), key=lambda k: fb[k]["aic"])] += 1
        if fb["cosp"]["params_at_bound"]:
            p_bound += 1
        else:
            pvals.append(fb["cosp"]["params"]["p"])
        Bvals.append(fb["cos2"]["params"]["B"])
    out["per_block_best_fixed_shape_votes"] = dict(votes)
    out["per_block_free_exponent_p"] = dict(block_stat(pvals) if pvals else {"mean": None, "err": None, "n_blocks": 0},
                                            n_fits_at_a_parameter_bound=p_bound,
                                            values=[float(x) for x in pvals])
    if not determined:
        out["per_block_free_exponent_p"]["err"] = None
    cb = block_stat(Bvals)
    out["cos2_width_B_full_circle"] = [full["cos2"]["params"]["B"], (cb["err"] if determined else None)]
    return out


def _fit_table(fits):
    return {m: {"chi2": v["chi2"], "dof": v["dof"], "chi2_dof": v["chi2_dof"], "aic": v["aic"],
                "delta_aic": v["delta_aic_vs_best_fixed_shape"], "r2_weighted": v["r2_weighted"],
                "params": v["params"], "params_at_bound": v["params_at_bound"]} for m, v in fits.items()}


def _zdiff(a, b):
    """z of the difference of two [value, err] pairs; None if an error is not determined."""
    if a[1] is None or b[1] is None:
        return None
    den = math.sqrt(a[1] ** 2 + b[1] ** 2)
    return float((a[0] - b[0]) / den) if den > 0 else None


# ----------------------------------------------------------------------------
# Analysis: Hausdorff dimension
# ----------------------------------------------------------------------------
def _collapse_cost(curves, d, thresh=0.1):
    """curves: list of (x0, y, N) with x0 = centred coordinate, y = stalk-subtracted
    profile (or shell volume), N = volume.  Rescale x = x0/N^(1/d),
    Y = y/N^(1-1/d); compare every smaller volume with the largest one."""
    order = np.argsort([c[2] for c in curves])
    ref = curves[order[-1]]
    xr = ref[0] / ref[2] ** (1.0 / d)
    yr = ref[1] / ref[2] ** (1.0 - 1.0 / d)
    o = np.argsort(xr)
    xr, yr = xr[o], yr[o]
    peak = yr.max()
    cost, npts = 0.0, 0
    for j in order[:-1]:
        x0, y, N = curves[j]
        x = x0 / N ** (1.0 / d)
        Y = y / N ** (1.0 - 1.0 / d)
        yi = np.interp(x, xr, yr, left=np.nan, right=np.nan)
        m = np.isfinite(yi) & ((Y > thresh * peak) | (yi > thresh * peak))
        if m.sum() < 3:
            return np.inf
        cost += float(np.sum((Y[m] - yi[m]) ** 2)) / peak ** 2
        npts += int(m.sum())
    return cost / max(npts, 1)


D_GRID = np.arange(1.5, 6.0001, 0.01)


def best_collapse_dimension(curves):
    costs = np.array([_collapse_cost(curves, d) for d in D_GRID])
    if not np.isfinite(costs).any():
        return None, None, costs
    i = int(np.nanargmin(np.where(np.isfinite(costs), costs, np.nan)))
    return float(D_GRID[i]), float(costs[i]), costs


def hausdorff_from_profiles(groups):
    """groups: {N3: analyse_group output}.  Scaling of the rms width of the
    aligned mean profile with the stalk-subtracted blob volume:
    (a) fits w = a V^(1/d) + b for FIXED d = 2, 3, 4 (additive offset allowed),
    (b) pure power law w = a V^(1/d) (d free), (c) profile collapse scanned
    over d.  No value of d_H is attached to any of them unless the fixed-d
    fits discriminate (see the check that uses this)."""
    from scipy.stats import chi2 as _chi2
    vols = sorted(groups)
    V = np.array([groups[N]["quantities"]["blob_volume"][0] for N in vols])
    w = np.array([groups[N]["quantities"]["rms_width"][0] for N in vols])
    we_raw = [groups[N]["quantities"]["rms_width"][1] for N in vols]
    determined = all(e is not None for e in we_raw)
    out = {"volumes": vols, "blob_volume": V.tolist(), "rms_width": w.tolist(), "rms_width_err": we_raw,
           "errors_determined": determined,
           "pairwise_local_exponent": [
               {"volumes": [a, b], "d_local": float(math.log(Vb / Va) / math.log(wb / wa)) if wb != wa else None}
               for a, b, Va, Vb, wa, wb in zip(vols[:-1], vols[1:], V[:-1], V[1:], w[:-1], w[1:])]}
    d0, c0, costs = best_collapse_dimension(
        [(np.arange(len(groups[N]["mean"])) - groups[N]["blob"]["t0"],
          np.clip(groups[N]["mean"] - groups[N]["blob"]["stalk"], 0, None), groups[N]["blob"]["blob_volume"])
         for N in vols])
    out["profile_collapse"] = {"d_best": d0, "min_cost": c0, "scan_d": D_GRID[::10].tolist(),
                               "scan_cost": [float(x) if np.isfinite(x) else None for x in costs[::10]],
                               "at_scan_boundary": bool(d0 is None or d0 <= D_GRID[0] + 1e-9 or
                                                        d0 >= D_GRID[-1] - 1e-9),
                               "note": "no error is quoted: the cost function has no statistical normalisation"}
    if not determined or len(vols) < 3:
        out["fixed_d_fits_with_offset"] = None
        out["pure_power_law"] = None
        return out
    we = np.maximum(np.array(we_raw, dtype=float), 1e-9)
    fixed = {}
    for dd in (2.0, 3.0, 4.0):
        X = np.vstack([V ** (1.0 / dd), np.ones(len(V))]).T / we[:, None]
        coef, _res, _rk, _sv = np.linalg.lstsq(X, w / we, rcond=None)
        chi2 = float(np.sum(((coef[0] * V ** (1.0 / dd) + coef[1] - w) / we) ** 2))
        dof = len(V) - 2
        fixed["d=%g" % dd] = {"a": float(coef[0]), "b_offset_in_slices": float(coef[1]), "chi2": chi2, "dof": dof,
                              "p_value": float(_chi2.sf(chi2, dof)) if dof > 0 else None}
    out["fixed_d_fits_with_offset"] = fixed
    # pure power law, weighted fit in log space, error from the covariance and from resampling
    lw, lv = np.log(w), np.log(V)
    sw = we / w
    cpl, cov = np.polyfit(lv, lw, 1, w=1.0 / sw, cov="unscaled")
    chi2_pl = float(np.sum(((np.polyval(cpl, lv) - lw) / sw) ** 2))
    dof = len(V) - 2
    out["pure_power_law"] = {"exponent_1_over_d": float(cpl[0]), "exponent_err": float(math.sqrt(cov[0, 0])),
                             "d": float(1.0 / cpl[0]), "d_err": float(math.sqrt(cov[0, 0]) / cpl[0] ** 2),
                             "chi2": chi2_pl, "dof": dof,
                             "p_value": float(_chi2.sf(chi2_pl, dof)) if dof > 0 else None}
    return out


def hausdorff_from_balls(ball_chain_means):
    """ball_chain_means: {N3: array[n_chains, rmax+1] of chain-averaged shell
    volumes}.  (a) finite-size collapse of the shell profile n(r) scanned over
    d with a delete-one-chain jackknife; (b) maximal local growth exponent of
    the cumulative ball volume."""
    vols = sorted(ball_chain_means)

    def curves_from(means):
        cs = []
        for N in vols:
            m = np.asarray(means[N], dtype=float)
            r = np.arange(len(m), dtype=float)
            keep = r >= 3
            cs.append((r[keep], m[keep], float(N)))
        return cs

    means = {N: ball_chain_means[N].mean(axis=0) for N in vols}
    d0, c0, costs = best_collapse_dimension(curves_from(means))
    nch = min(len(ball_chain_means[N]) for N in vols)
    dj = []
    for b in range(nch):
        loo = {N: np.delete(ball_chain_means[N], b, axis=0).mean(axis=0) for N in vols}
        dj.append(best_collapse_dimension(curves_from(loo))[0])
    derr = None
    if nch >= MIN_BLOCKS and all(x is not None for x in dj):
        dj = np.array(dj, dtype=float)
        derr = float(math.sqrt((nch - 1) / nch * np.sum((dj - dj.mean()) ** 2)))
    local = {}
    for N in vols:
        cum = np.cumsum(means[N])
        r = np.arange(1, len(cum))
        with np.errstate(divide="ignore", invalid="ignore"):
            g = np.gradient(np.log(cum[1:]), np.log(r))
        i = int(np.argmax(g[2:])) + 2
        local[str(N)] = {"max_local_exponent": float(g[i]), "at_r": int(r[i]),
                         "shell_peak_r": int(np.argmax(means[N])), "shell_peak": float(means[N].max())}
    return {"collapse": {"d_best": d0, "err_jackknife_over_chains": derr, "n_chains": nch, "min_cost": c0,
                         "at_scan_boundary": bool(d0 is None or d0 <= D_GRID[0] + 1e-9 or d0 >= D_GRID[-1] - 1e-9)},
            "local_growth": local}


# ----------------------------------------------------------------------------
# Analysis: spectral dimension
# ----------------------------------------------------------------------------
def spectral_dimension_curve(P, sigmas):
    """d_S(sigma) = -2 dlnP/dln(sigma) by finite differences on the given grid."""
    return -2.0 * np.gradient(np.log(P), np.log(sigmas))


def analyse_spectral(chain_walks, lazy):
    """chain_walks: array[n_chains, smax+1] of chain-averaged return
    probabilities (average over configurations and origins within a chain).
    lazy=True: all sigma >= 1 of the lazy walk (stay probability 1/2);
    lazy=False: even sigma only (simple walk; the dual graph is bipartite-like
    at short scales, odd-sigma return probabilities are not used).
    Errors: delete-one-chain jackknife (None with fewer than MIN_BLOCKS chains)."""
    from scipy.optimize import curve_fit
    W = np.asarray(chain_walks, dtype=float)
    nch = W.shape[0]
    smax = W.shape[1] - 1
    sig = np.arange(1, smax + 1) if lazy else np.arange(2, smax + 1, 2)
    Ws = W[:, sig]
    mean = Ws.mean(axis=0)
    ds = spectral_dimension_curve(mean, sig)
    have_err = nch >= MIN_BLOCKS
    if nch > 1:
        loo = np.array([np.delete(Ws, b, axis=0).mean(axis=0) for b in range(nch)])
        dsj = np.array([spectral_dimension_curve(j, sig) for j in loo])
        err = np.sqrt((nch - 1) / nch * ((dsj - dsj.mean(axis=0)) ** 2).sum(axis=0))
    else:
        dsj = np.array([ds])
        err = np.full(len(sig), np.nan)
    lo_cut = int(np.searchsorted(sig, 8))
    imax = lo_cut + int(np.argmax(ds[lo_cut:]))
    table = []
    for s in (4, 6, 10, 20, 30, 50, 100, 200, 400, 800):
        if s <= sig[-1]:
            i = int(np.argmin(np.abs(sig - s)))
            table.append({"sigma": int(sig[i]), "d_S": float(ds[i]), "err": float(err[i]) if have_err else None})
    lower, upper = [0.0, -10.0, 1e-5], [10.0, 10.0, 10.0]

    def expfit(y, lo, hi):
        m = (sig >= lo) & (sig <= hi)
        if m.sum() < 8 or hi < 3.0 * lo:
            return None, "window too short (%d points, sigma %g..%g)" % (int(m.sum()), lo, hi)
        try:
            p, _ = curve_fit(lambda s, a, b, c: a + b * np.exp(-c * s), sig[m], y[m],
                             p0=[y[m][-1], y[m][0] - y[m][-1], 3.0 / max(hi, 1)],
                             bounds=(lower, upper), maxfev=20000)
        except (RuntimeError, ValueError) as exc:
            return None, "%s: %s" % (type(exc).__name__, exc)
        return p, None

    fits = {}
    smx = float(sig[imax])
    for label, lo, hi in (("20_to_0.7max", 20, 0.7 * smx), ("20_to_0.5max", 20, 0.5 * smx),
                          ("20_to_0.9max", 20, 0.9 * smx), ("10_to_0.7max", 10, 0.7 * smx)):
        p, why = expfit(ds, lo, hi)
        if p is None:
            fits[label] = {"window": [lo, hi], "fit_failed": True, "reason": why}
            continue
        at = [bool(abs(x - l) < 1e-6 * (1 + abs(h - l)) or abs(x - h) < 1e-6 * (1 + abs(h - l)))
              for x, l, h in zip(p, lower, upper)]
        row = {"window": [lo, hi], "fit_failed": False, "D_inf": float(p[0]), "D_0": float(p[0] + p[1]),
               "c": float(p[2]), "at_bound": bool(any(at)),
               "params_at_bound": [n for n, f in zip(("a", "b", "c"), at) if f],
               "D_inf_err": None, "D_0_err": None}
        if have_err and not any(at):
            pj = [expfit(j, lo, hi) for j in dsj]
            if all(q[0] is not None for q in pj):
                pj = np.array([q[0] for q in pj])
                row["D_inf_err"] = float(math.sqrt((nch - 1) / nch * np.sum((pj[:, 0] - pj[:, 0].mean()) ** 2)))
                s0 = pj[:, 0] + pj[:, 1]
                row["D_0_err"] = float(math.sqrt((nch - 1) / nch * np.sum((s0 - s0.mean()) ** 2)))
            else:
                row["jackknife_failed"] = [q[1] for q in pj if q[0] is None][:3]
        fits[label] = row
    return {"sigma": sig, "d_S": ds, "err": (err if have_err else None), "n_chains": nch,
            "max": {"sigma": int(sig[imax]), "d_S": float(ds[imax]),
                    "err": float(err[imax]) if have_err else None,
                    "at_end_of_range": bool(imax >= len(sig) - 2)},
            "table": table, "exp_fits_a_plus_b_exp": fits}


# ----------------------------------------------------------------------------
# Analysis: transition scan
# ----------------------------------------------------------------------------
def analyse_scan_chain_point(pt, target):
    """One (chain, k0) dwell: mean of tau = N22/N3 over the two halves,
    susceptibility N3*var(tau), Binder cumulant, histogram, tau_int."""
    tau = np.asarray(pt["tau"], dtype=float)
    every = pt["every"]
    ti = tau_int_robust(tau) * every
    h = len(tau) // 2
    hist, be = np.histogram(tau, bins=24)
    hs = np.convolve(hist.astype(float), [0.25, 0.5, 0.25], mode="same")
    peaks = [i for i in range(1, len(hs) - 1) if hs[i] > hs[i - 1] and hs[i] >= hs[i + 1] and hs[i] > 0.15 * hs.max()]
    double = False
    for a in range(len(peaks)):
        for b in range(a + 1, len(peaks)):
            dip = hs[peaks[a]:peaks[b] + 1].min()
            if dip < 0.6 * min(hs[peaks[a]], hs[peaks[b]]) and peaks[b] - peaks[a] >= 4:
                double = True
    return {"k0": pt["k0"], "k3c_est": pt["k3c_est"], "tau_mean": float(tau.mean()),
            "tau_halves": [float(tau[:h].mean()), float(tau[h:].mean())],
            "chi": target * float(np.var(tau)),
            "binder": 1.0 - float(np.mean(tau ** 4)) / (3.0 * float(np.mean(tau ** 2)) ** 2),
            "tau_int_sweeps": ti, "dwell_sweeps": len(tau) * every,
            "roughness": float(np.mean(pt["rough"])), "N0_over_N3": float(np.mean(pt["n0_over_n3"])),
            "vmax_fraction": float(np.mean(pt["vmax_frac"])),
            "histogram_double_peak": bool(double)}


def interp_crossing(x, y, level):
    """First x at which the piecewise-linear y(x) crosses 'level' going down."""
    x = np.asarray(x, dtype=float)
    y = np.asarray(y, dtype=float)
    for i in range(len(x) - 1):
        if y[i] >= level > y[i + 1]:
            return float(x[i] + (y[i] - level) * (x[i + 1] - x[i]) / (y[i] - y[i + 1]))
    return None


def analyse_scan_volume(chains, target):
    """chains: list of scan job results (independent chains, 'up' and 'down')
    at one volume.  Per (direction, k0): tau from the half-dwell blocks of all
    chains of that direction; per chain: susceptibility maximum and the k0 at
    which tau falls to half of its value at the smallest k0."""
    per_dir = {}
    chain_rows = []
    for direction in ("up", "down"):
        chs = sorted((c for c in chains if c["direction"] == direction), key=lambda c: c["seed"])
        if not chs:
            continue
        pts = [sorted((analyse_scan_chain_point(p, target) for p in c["points"]), key=lambda q: q["k0"]) for c in chs]
        k0s = [p["k0"] for p in pts[0]]
        rows = []
        for j, k0 in enumerate(k0s):
            halves = [h for ch in pts for h in ch[j]["tau_halves"]]
            tis = [ch[j]["tau_int_sweeps"] for ch in pts]
            dwell = pts[0][j]["dwell_sweeps"]
            st = block_stat(halves)
            long_enough = bool(0.5 * dwell >= BLOCK_TAU * float(np.mean(tis)))
            if not long_enough:
                st["error_determined"] = False
                st["err_indicative"] = st.get("err") if st.get("err") is not None else st.get("err_indicative")
                st["err"] = None
            chis = [ch[j]["chi"] for ch in pts]
            rows.append({"k0": k0, "tau": st, "tau_per_chain": [ch[j]["tau_mean"] for ch in pts],
                         "tau_int_sweeps_mean": float(np.mean(tis)), "tau_int_sweeps_max": float(np.max(tis)),
                         "half_dwell_over_tau_int": 0.5 * dwell / float(np.mean(tis)),
                         "chi_per_chain": chis, "chi_mean": float(np.mean(chis)),
                         "binder_mean": float(np.mean([ch[j]["binder"] for ch in pts])),
                         "roughness_mean": float(np.mean([ch[j]["roughness"] for ch in pts])),
                         "N0_over_N3_mean": float(np.mean([ch[j]["N0_over_N3"] for ch in pts])),
                         "k3c_est_mean": float(np.mean([ch[j]["k3c_est"] for ch in pts])),
                         "chains_with_double_peak_histogram": int(sum(ch[j]["histogram_double_peak"] for ch in pts))})
        for c, ch in zip(chs, pts):
            taus = [p["tau_mean"] for p in ch]
            chi = [p["chi"] for p in ch]
            i = int(np.argmax(chi))
            chain_rows.append({"direction": direction, "seed": c["seed"],
                               "k0_half_tau": interp_crossing(k0s, taus, 0.5 * taus[0]),
                               "chi_max": float(chi[i]), "k0_at_chi_max": float(k0s[i]),
                               "chi_max_at_edge_of_scan": bool(i == 0 or i == len(k0s) - 1)})
        per_dir[direction] = {"n_chains": len(chs), "dwell_sweeps_per_point": pts[0][0]["dwell_sweeps"],
                              "points": rows}
    hyst = []
    if "up" in per_dir and "down" in per_dir:
        for pu, pd in zip(per_dir["up"]["points"], per_dir["down"]["points"]):
            du = float(np.std(pu["tau_per_chain"], ddof=1)) if len(pu["tau_per_chain"]) > 1 else None
            dd = float(np.std(pd["tau_per_chain"], ddof=1)) if len(pd["tau_per_chain"]) > 1 else None
            hyst.append({"k0": pu["k0"], "tau_up": pu["tau"]["mean"], "tau_down": pd["tau"]["mean"],
                         "difference": pu["tau"]["mean"] - pd["tau"]["mean"],
                         "chain_to_chain_sd_up": du, "chain_to_chain_sd_down": dd})
    halves = {d: [r["k0_half_tau"] for r in chain_rows if r["direction"] == d and r["k0_half_tau"] is not None]
              for d in ("up", "down")}
    allh = halves["up"] + halves["down"]
    cm = [r["chi_max"] for r in chain_rows]
    return {"per_direction": per_dir, "per_chain": chain_rows, "hysteresis_up_minus_down": hyst,
            "k0_half_tau": {"up_chains": halves["up"], "down_chains": halves["down"],
                            "window_all_chains": ([float(min(allh)), float(max(allh))] if allh else None),
                            "mean_up": (float(np.mean(halves["up"])) if halves["up"] else None),
                            "mean_down": (float(np.mean(halves["down"])) if halves["down"] else None)},
            "chi_max": dict(block_stat(cm), per_chain=cm,
                            k0_at_chi_max_per_chain=[r["k0_at_chi_max"] for r in chain_rows])}


def chi_max_exponent(per_volume, rng, n_boot=2000):
    """Exponent b of chi_max ~ N3^b from the per-chain susceptibility maxima,
    with a bootstrap over chains (resampling the independent chains of every
    volume).  per_volume: {N3: [chi_max of each chain]}."""
    vols = sorted(per_volume)
    if len(vols) < 2 or any(len(per_volume[v]) < 2 for v in vols):
        return None
    lv = np.log(np.array(vols, dtype=float))
    b0 = float(np.polyfit(lv, np.log([np.mean(per_volume[v]) for v in vols]), 1)[0])
    bs = []
    for _ in range(n_boot):
        m = [np.mean(rng.choice(per_volume[v], size=len(per_volume[v]), replace=True)) for v in vols]
        bs.append(np.polyfit(lv, np.log(m), 1)[0])
    bs = np.array(bs)
    enough = all(len(per_volume[v]) >= MIN_BLOCKS for v in vols)
    return {"exponent": b0, "bootstrap_err": (float(bs.std(ddof=1)) if enough else None),
            "bootstrap_err_indicative": float(bs.std(ddof=1)),
            "bootstrap_68_interval": [float(np.percentile(bs, 16)), float(np.percentile(bs, 84))],
            "bootstrap_95_interval": [float(np.percentile(bs, 2.5)), float(np.percentile(bs, 97.5))],
            "chains_per_volume": {str(v): len(per_volume[v]) for v in vols}, "n_bootstrap": n_boot,
            "n_volumes": len(vols),
            "note": "first order would give b = 1 asymptotically; with %d volumes the fit has %d degree(s) of "
                    "freedom and no test of the power law itself" % (len(vols), len(vols) - 2)}


# ----------------------------------------------------------------------------
# Analysis: T = 3 runs and literature curves
# ----------------------------------------------------------------------------
START_Z_MAX = 4.0     # two-sided starts that differ by more block-scatter sigma are not pooled


def t3_point(chains):
    """Chains (two-sided starts) at one (k0, rule, N3): O2 from blocks of every
    chain; agreement between the two kinds of start.  If the starts disagree
    by more than START_Z_MAX the point is reported per start, its pooled error
    is 'not determined' and every check that needs it is not evaluated."""
    every = chains[0]["every"]
    taus = [tau_int_robust(c["o2"]) * every for c in chains]
    tau_m = float(np.mean(taus))
    n_rows = min(len(c["o2"]) for c in chains)
    n_split, long_enough = split_blocks(n_rows, every, tau_m)
    blocks, by_start = [], defaultdict(list)
    for c in chains:
        for seg in np.array_split(np.asarray(c["o2"], dtype=float), n_split):
            blocks.append(float(seg.mean()))
            by_start[c["start"]].append(float(seg.mean()))
    st = block_stat(blocks)
    if not long_enough:
        st["err_indicative"] = st.get("err") if st.get("err") is not None else st.get("err_indicative")
        st["err"] = None
        st["error_determined"] = False
    names = sorted(by_start)
    z = None
    if len(names) == 2 and all(len(by_start[n]) > 1 for n in names):
        a, b = by_start[names[0]], by_start[names[1]]
        den = math.sqrt(np.var(a, ddof=1) / len(a) + np.var(b, ddof=1) / len(b))
        z = float((np.mean(a) - np.mean(b)) / den) if den > 0 else None
    # drift: second half minus first half of every chain, in units of the block-scatter error
    halves = [(float(np.mean(c["o2"][len(c["o2"]) // 2:])) - float(np.mean(c["o2"][:len(c["o2"]) // 2])))
              for c in chains]
    drift = float(np.mean(halves))
    drift_z = None
    if st.get("err"):
        drift_z = drift / (2.0 * st["err"])     # each half has twice the variance of the full mean
    converged = not (z is not None and abs(z) > START_Z_MAX) and not (drift_z is not None and
                                                                      abs(drift_z) > START_Z_MAX)
    if not converged:
        # the two starts disagree or the chains still drift: no pooled number is quoted
        st["err_indicative"] = st.get("err") if st.get("err") is not None else st.get("err_indicative")
        st["err"] = None
        st["error_determined"] = False
        st["not_converged"] = ("starts %s differ by %s block-scatter sigma; second-half minus first-half drift "
                               "%+.4f (%s sigma)" % (names, _f(z, 1), drift, _f(drift_z, 1)))
    return {"O2": st, "tau_int_sweeps_per_chain": taus, "blocks_per_chain": n_split,
            "drift_second_minus_first_half": drift, "drift_z": drift_z,
            "block_length_over_tau_int": n_rows * every / n_split / tau_m, "starts_agree": converged,
            "O2_by_start": {n: float(np.mean(by_start[n])) for n in names},
            "z_between_starts_indicative": z, "starts": names,
            "mean_N0": float(np.mean([c["n0"].mean() for c in chains])),
            "mean_N3": float(np.mean([c["n3"].mean() for c in chains])),
            "k3c_est": float(np.mean([c["k3c_est"] for c in chains])),
            "sweeps_per_chain": n_rows * every, "therm_sweeps": chains[0]["therm_sweeps"],
            "seeds": [c["seed"] for c in chains],
            "thermalisation_first_quarter_minus_production_mean_by_start": {
                n: float(np.mean([np.mean(c["relaxation_O2_during_thermalisation"][:5]) - np.mean(c["o2"])
                                  for c in chains if c["start"] == n])) for n in names},
            "O2_quarters_by_chain": [{"start": c["start"], "seed": c["seed"],
                                      "quarters": [float(x.mean()) for x in np.array_split(
                                          np.asarray(c["o2"], dtype=float), 4)]} for c in chains]}


def bl_published(k0):
    """Published <O2>(k0) of Fig. 3 of arXiv:2208.12718, linear interpolation
    of the data polyline of the vector graphic (LIT['BL_arXiv:2208.12718'])."""
    xs = [p[0] for p in BL_PUBLISHED_CURVE]
    ys = [p[1] for p in BL_PUBLISHED_CURVE]
    return float(np.interp(k0, xs, ys))


def bl_published_inverse(o2):
    """k0 at which the published curve takes the value o2 (curve is monotone
    decreasing below the jump); None outside its range."""
    pts = [p for p in BL_PUBLISHED_CURVE if p[0] < 6.2445]
    xs = np.array([p[0] for p in pts])
    ys = np.array([p[1] for p in pts])
    if not (ys.min() <= o2 <= ys.max()):
        return None
    return float(np.interp(o2, ys[::-1], xs[::-1]))


# ----------------------------------------------------------------------------
# Run configuration
# ----------------------------------------------------------------------------
K0_MAIN = 4.0      # extended phase, uniform-measure convention (see docstring)
BASE_SEED = 20261202

# Data polyline of Fig. 3 of arXiv:2208.12718 as it stands in the vector
# graphic of the ar5iv rendering (assets/phase-diagram.svg), extracted by the
# verifier of this lab, with the axis calibration read from the tick marks:
#   k0 = (x - 22.145)/21.746 ,  O2 = (165.348 - y)/57.352 .
# LITERATURE data, typed in; nothing here is computed by this lab.
BL_SVG_POINTS = [(.398, 38.578), (22.145, 52.738), (43.891, 66.125), (65.637, 79.25), (87.383, 92.621),
                 (109.125, 106.766), (130.871, 122.539), (152.617, 143.102), (153.707, 144.59),
                 (154.793, 146.105), (155.879, 147.93), (156.969, 150.348), (157.402, 151.676),
                 (157.73, 153.055), (157.836, 153.645), (157.945, 165.309)]
BL_PUBLISHED_CURVE = [((x - 22.145) / 21.746, (165.348 - y) / 57.352) for x, y in BL_SVG_POINTS]
BL_ALLOWANCE = 0.01      # relative allowance of the hard BL gate on top of 3 sigma (see the check's data)
O2_PHASE_THRESHOLD = 0.1  # T=3 bracket: O2 above = extended, below = degenerate

# Published numbers used for comparison (LITERATURE; none recomputed here).
LIT = {
    "AJL_hep-th/0011276": {
        "k0c": 6.64, "T": 64, "N3": [16000, 64000],
        "tau_points": [[5.0, 0.2951], [5.5, 0.2571], [6.0, 0.2076], [6.25, 0.1735]], "tau_read_err": 0.003,
        "tau_points_source": "pixel-level digitisation of Fig. 7 (N3 = 16k curve) by the verifier of this lab "
                             "(axis ticks located); the builder's independent read-offs 0.295, 0.255, 0.208, 0.170 "
                             "agree within 0.004; the read error 0.003 is the verifier's estimate",
        "alpha_exponent_of_fitted_S3_radius": [0.34, 0.02],
        "alpha_note": "eq. (17) of the paper: exponent of the fitted S^3 radius (time extent), N3 = 8k-64k",
        "ensemble": "simplicial manifolds; no acceptance formula is given in the paper; code not public"},
    "BL_arXiv:2208.12718": {
        "k0c": 6.24, "jump_of_polyline_at": 6.245, "T": 3, "N3": 64000,
        "volume_fixing": "their text: quadratic volume fixing on N31 with eps of order 1e-5; Fig. 3 'in a system "
                         "with N3 = 64.000 and t_tot = 3'",
        "fig3_svg_polyline": BL_SVG_POINTS,
        "fig3_axis_calibration": "k0 = (x - 22.145)/21.746, O2 = (165.348 - y)/57.352",
        "fig3_curve_k0_O2": BL_PUBLISHED_CURVE,
        "public_code_lines": {"moveAdd": "double rg = n31 / (n31 + 2.0);", "moveDelete": "double rg = n31/(n31-2.0);",
                              "vertex_selection": "uniform over all vertices (Universe::verticesAll.pick())",
                              "source": "github JorenB/3d-cdt, simulation.cpp; read byte-exact by the verifier of "
                                        "this lab; the two rg lines were returned verbatim again by a summarising "
                                        "fetch during the repair of this lab"}},
    "BH_arXiv:0911.0401": {"D_inf": {"70k": [2.98, 0.02], "200k": [3.05, 0.04]},
                           "D_0": {"70k": [2.12, 0.04], "200k": [2.04, 0.10]},
                           "fit": "a + b exp(-c sigma), sigma in [20, 300], kappa0 = 5 in the AJL convention, T = 96, "
                                  "walk with stay probability 0.2 (not the walks used here)"},
}


def mode_config(mode):
    """Sizes per mode.  Every production point consists of INDEPENDENT chains
    (own seed, own initial condition); 'profile' chains alternate between a
    narrow (T/8) and a wide (T/2.5) seeded lump."""
    if mode == "quick":
        return {"eps": 0.002,
                "profile": [{"target": 600, "chains": 4, "sweeps": 6000, "therm": 1500},
                            {"target": 1000, "chains": 4, "sweeps": 6000, "therm": 1500}],
                "unseeded": [{"target": 600, "chains": 2, "sweeps": 6000, "therm": 4000}],
                "geom": {"n_configs": 6, "n_orig": 6},
                "T_test": {"target": 600, "chains": 2, "sweeps": 6000, "therm": 1500, "T_extra": 4},
                "scan": {"targets": [600, 1000], "k0s": [4.6, 5.2, 5.6, 6.0, 6.6], "chains_per_direction": 1,
                         "sweeps": 1200, "therm": 300, "tune": 60},
                "ajl": {"target": 600, "k0s": [3.8, 4.4, 5.0], "chains": 2, "sweeps": 2000, "therm": 600},
                "bl": {"target": 1000, "k0s_bl": [0.0, 3.0, 5.0], "k0s_bl_public": [3.0], "chains_per_start_slow": 1,
                       "sweeps": 2000,
                       "therm": 600, "bracket_target": 1000, "bracket_k0s_bl": [5.8, 6.6], "bracket_sweeps": 1200,
                       "bracket_therm": 600, "fss_k0_bl": 3.0,
                       "fss": [{"target": 600, "sweeps": 2000, "therm": 600},
                               {"target": 2000, "sweeps": 1000, "therm": 600}]},
                "validation": {"trials": 25, "n_states": 2, "n_db_states": 1, "census_mmax": 10, "bfs_cap": 7,
                               "n_sym_states": 2, "tables": [[4, 5, 5]], "n0cap": 13, "mcut": 5,
                               "exact_samples": 2000000, "exact_stride": 100, "shift_samples": 200000,
                               "class_samples": 4000, "n0_max": 13, "mix_target": 400, "mix_sweeps": 24000}}
    if mode == "standard":
        return {"eps": 0.002,
                "profile": [{"target": 1000, "chains": 8, "sweeps": 50000, "therm": 8000},
                            {"target": 1600, "chains": 8, "sweeps": 50000, "therm": 8000},
                            {"target": 2500, "chains": 8, "sweeps": 60000, "therm": 10000}],
                "unseeded": [{"target": 1000, "chains": 4, "sweeps": 50000, "therm": 25000}],
                "geom": {"n_configs": 16, "n_orig": 8},
                "T_test": {"target": 1600, "chains": 4, "sweeps": 50000, "therm": 8000, "T_extra": 6},
                "scan": {"targets": [1000, 2000], "k0s": [4.6, 5.0, 5.2, 5.3, 5.4, 5.5, 5.6, 5.8, 6.2, 6.6],
                         "chains_per_direction": 2, "sweeps": 5000, "therm": 800, "tune": 100},
                "ajl": {"target": 2500, "k0s": [3.6, 3.8, 4.2, 4.6, 4.8, 5.0, 5.2], "chains": 2, "sweeps": 10000,
                        "therm": 3000},
                "bl": {"target": 8000, "k0s_bl": [0.0, 3.0, 5.0], "k0s_bl_public": [3.0], "chains_per_start_slow": 2,
                       "sweeps": 10000, "therm": 8000, "bracket_target": 8000,
                       "bracket_k0s_bl": [5.8, 6.0, 6.2, 6.4], "bracket_sweeps": 8000, "bracket_therm": 2000,
                       "fss_k0_bl": 3.0,
                       "fss": [{"target": 2000, "sweeps": 24000, "therm": 5000},
                               {"target": 4000, "sweeps": 16000, "therm": 6000}]},
                "validation": {"trials": 100, "n_states": 6, "n_db_states": 2, "census_mmax": 10, "bfs_cap": 10,
                               "n_sym_states": 3, "tables": [[4, 5, 7], [5, 4, 6]], "n0cap": 13, "mcut": 7,
                               "exact_samples": 1000000, "exact_stride": 100, "shift_samples": 1000000,
                               "class_samples": 20000, "n0_max": 14, "mix_target": 800, "mix_sweeps": 48000}}
    if mode == "full":
        # Production.  Tuned for about 70 core-minutes (3 workers, 20-25 min wall on an idle
        # 6-core machine; measured speed 6-10 million attempted moves per second and process).
        # The budget goes into independent chains at volumes whose blob shape can be
        # equilibrated (pilot tau_int of the rms width: about 1e3 sweeps at N3 = 1k-2k,
        # about 5e3 at 4k); N3 = 8k (tau_int of several 1e3-1e4 sweeps) is NOT attempted.
        # T = 3 runs discard 1e4 sweeps: pilots showed a transient of several 1e3 sweeps
        # after preparation during which O2 is too low.
        return {"eps": 0.002,
                "profile": [{"target": 1000, "chains": 8, "sweeps": 100000, "therm": 10000},
                            {"target": 1600, "chains": 8, "sweeps": 100000, "therm": 10000},
                            {"target": 2500, "chains": 8, "sweeps": 140000, "therm": 15000},
                            {"target": 4000, "chains": 8, "sweeps": 240000, "therm": 20000}],
                "unseeded": [{"target": 1000, "chains": 8, "sweeps": 100000, "therm": 30000},
                             {"target": 1600, "chains": 8, "sweeps": 100000, "therm": 40000}],
                "geom": {"n_configs": 30, "n_orig": 8},
                "T_test": {"target": 1600, "chains": 8, "sweeps": 100000, "therm": 10000, "T_extra": 6},
                "scan": {"targets": [1000, 2000, 4000],
                         "k0s": [4.6, 5.0, 5.2, 5.3, 5.4, 5.5, 5.6, 5.8, 6.2, 6.6],
                         "chains_per_direction": 4, "sweeps": 6000, "therm": 1000, "tune": 100},
                "ajl": {"target": 4000, "k0s": [3.6, 3.8, 4.2, 4.4, 4.6, 4.8, 5.0, 5.15, 5.25], "chains": 2,
                        "sweeps": 16000, "therm": 4000},
                "bl": {"target": 8000, "k0s_bl": [0.0, 1.0, 2.0, 3.0, 4.0, 5.0], "k0s_bl_public": [0.0, 3.0],
                       "chains_per_start_slow": 2, "sweeps": 16000, "therm": 10000, "bracket_target": 8000,
                       "bracket_k0s_bl": [5.6, 5.8, 6.0, 6.2, 6.4], "bracket_sweeps": 12000, "bracket_therm": 3000,
                       "fss_k0_bl": 3.0,
                       "fss": [{"target": 2000, "sweeps": 40000, "therm": 5000},
                               {"target": 4000, "sweeps": 30000, "therm": 8000},
                               {"target": 16000, "sweeps": 12000, "therm": 12000}]},
                "validation": {"trials": 200, "n_states": 8, "n_db_states": 3, "census_mmax": 10, "bfs_cap": 10,
                               "n_sym_states": 4,
                               "tables": [[4, 5, 7], [5, 4, 6], [5, 5, 7], [4, "6oct", 7], [4, "6b", 7]],
                               "n0cap": 14, "mcut": 7, "exact_samples": 3000000, "exact_stride": 100,
                               "shift_samples": 2000000, "class_samples": 30000, "n0_max": 14, "mix_target": 800,
                               "mix_sweeps": 64000}}
    raise ValueError(mode)


# moves per second and process assumed by the cost model (ordering of jobs and the printed estimate only)
_MOVES_PER_S = 9.0e6


def build_jobs(mode, base_seed=BASE_SEED):
    cfg = mode_config(mode)
    eps = cfg["eps"]
    jobs = []
    sid = [0]

    def seed():
        sid[0] += 1
        return base_seed + 1000 * sid[0]

    def mc_cost(target, sweeps):
        return target * sweeps / _MOVES_PER_S

    v = cfg["validation"]
    jobs.append({"job": "validation", "part": "inverse", "seed": seed(), "trials": v["trials"], "cost": 10})
    jobs.append({"job": "validation", "part": "kernel", "seed": seed(), "n_states": v["n_states"],
                 "n_db_states": v["n_db_states"], "cost": 10})
    jobs.append({"job": "validation", "part": "census", "seed": seed(), "mmax": v["census_mmax"],
                 "bfs_cap": v["bfs_cap"], "n_sym_states": v["n_sym_states"], "cost": 90})
    for (L_, U_, mm) in v["tables"]:
        jobs.append({"job": "validation", "part": "table", "seed": seed(), "L": L_, "U": U_, "mmax": mm,
                     "cost": {5: 1, 6: 3, 7: 10}.get(mm, 40) * (4 if mf_nvert(L_) + mf_nvert(U_) > 9 else 1)})
    # exact small-system tests (T = 3, product start).  k0 is chosen such that the N0 levels
    # are comparably populated (values found by the verifier; any value gives a valid test).
    shift_runs = [dict(k3=1.0, eps=0.0, target=0, mix=(0.1, 0.1, 0.2, 0.3, 0.3)),
                  dict(k3=0.7, eps=0.05, target=40, mix=(0.05, 0.05, 0.1, 0.5, 0.3)),
                  dict(k3=1.0, eps=0.0, target=0, mix=(0.1, 0.1, 0.2, 0.2, 0.4))]
    for i, r in enumerate(shift_runs):
        jobs.append({"job": "validation", "part": "exact", "name": "shift_run%d" % i, "seed": seed(), "k0": 3.0,
                     "k3": r["k3"], "eps": r["eps"], "target": r["target"], "mix": r["mix"], "n0cap": 12,
                     "mcut": 10, "rule": 0, "n_samples": v["shift_samples"], "stride": v["exact_stride"],
                     "cost": 5 + v["shift_samples"] * v["exact_stride"] / _MOVES_PER_S * 1.5})
    k0_exact = {13: 2.972, 14: 2.824}[v["n0cap"]]
    for name, rule in (("all_moves_uniform_rule", 0), ("all_moves_public_rule", 1)):
        jobs.append({"job": "validation", "part": "exact", "name": name, "seed": seed(), "k0": k0_exact, "k3": 1.5,
                     "eps": 0.0, "target": 0, "mix": DEFAULT_MIX, "n0cap": v["n0cap"], "mcut": v["mcut"],
                     "rule": rule, "n_samples": v["exact_samples"], "stride": v["exact_stride"],
                     "cost": 5 + v["exact_samples"] * v["exact_stride"] / _MOVES_PER_S * 1.5})
    jobs.append({"job": "validation", "part": "class", "seed": seed(), "n_samples": v["class_samples"],
                 "n0_max": v["n0_max"], "cost": 20 + v["class_samples"] / 500.0})
    jobs.append({"job": "validation", "part": "mix", "seed": seed(), "target": v["mix_target"],
                 "sweeps": v["mix_sweeps"], "cost": mc_cost(v["mix_target"], 4.5 * v["mix_sweeps"])})

    def profile_job(tag, target, T, kind, sweeps, therm, replica, geom):
        seed_B = {"narrow": T / 8.0, "wide": T / 2.5, "unseeded": None}[kind]
        return {"job": "profile", "tag": tag, "target": target, "k0": K0_MAIN, "eps": eps, "T": T, "seed": seed(),
                "seed_B": seed_B, "seed_kind": kind, "therm_sweeps": therm, "sweeps": sweeps, "every": 4,
                "audit_every": 4000, "geom": geom, "replica": replica,
                "cost": mc_cost(target, sweeps + therm + 1000) * (1.15 if geom else 1.0)}

    for p in cfg["profile"]:
        T = T_for_volume(p["target"])
        for r in range(p["chains"]):
            jobs.append(profile_job("main", p["target"], T, "narrow" if r % 2 == 0 else "wide", p["sweeps"],
                                    p["therm"], r, cfg["geom"]))
    for p in cfg["unseeded"]:
        T = T_for_volume(p["target"])
        for r in range(p["chains"]):
            jobs.append(profile_job("unseeded", p["target"], T, "unseeded", p["sweeps"], p["therm"], r, None))
    if cfg["T_test"]:
        s = cfg["T_test"]
        T = T_for_volume(s["target"]) + s["T_extra"]
        for r in range(s["chains"]):
            jobs.append(profile_job("T_test", s["target"], T, "narrow" if r % 2 == 0 else "wide", s["sweeps"],
                                    s["therm"], r, None))
            # the seed widths of the T test are those of the reference T, not of the enlarged box
            Tref = T_for_volume(s["target"])
            jobs[-1]["seed_B"] = Tref / 8.0 if r % 2 == 0 else Tref / 2.5
    sc = cfg["scan"]
    for target in sc["targets"]:
        T = T_for_volume(target)
        nsw = len(sc["k0s"]) * (sc["sweeps"] + sc["therm"] + 3 * sc["tune"]) + 3 * sc["therm"] + 1000
        for r in range(sc["chains_per_direction"]):
            jobs.append({"job": "scan", "target": target, "eps": eps, "T": T, "direction": "up", "k0s": sc["k0s"],
                         "seed": seed(), "seed_B": T / 6.0, "start": "extended", "therm_sweeps": sc["therm"],
                         "tune_sweeps": sc["tune"], "sweeps": sc["sweeps"], "every": 2, "audit_every": 2000,
                         "cost": mc_cost(target, nsw)})
            jobs.append({"job": "scan", "target": target, "eps": eps, "T": T, "direction": "down",
                         "k0s": sc["k0s"][::-1], "seed": seed(), "seed_B": T / 6.0, "start": "decoupled",
                         "therm_sweeps": sc["therm"], "tune_sweeps": sc["tune"], "sweeps": sc["sweeps"], "every": 2,
                         "audit_every": 2000, "cost": mc_cost(target, nsw)})
    if cfg["ajl"]:
        a = cfg["ajl"]
        T = T_for_volume(a["target"])
        for k0 in a["k0s"]:
            for r in range(a["chains"]):
                kind = "narrow" if r % 2 == 0 else "wide"
                jobs.append({"job": "point", "label": "ajl", "target": a["target"], "eps": eps, "T": T, "k0": k0,
                             "seed": seed(), "seed_B": T / (8.0 if kind == "narrow" else 2.5), "seed_kind": kind,
                             "therm_sweeps": a["therm"], "sweeps": a["sweeps"], "every": 2, "audit_every": 4000,
                             "cost": mc_cost(a["target"], a["sweeps"] + 1.5 * a["therm"] + 1000)})
    if cfg["bl"]:
        b = cfg["bl"]

        def t3_job(label, target, k0bl, rule, start, sweeps, therm):
            return {"job": "t3", "label": label, "target": target, "eps": eps, "k0_BL": k0bl,
                    "k0": (k0bl if rule == 1 else k0bl - LN2), "rule": rule, "start": start, "seed": seed(),
                    "therm_sweeps": therm, "sweeps": sweeps, "every": 2, "audit_every": 4000,
                    "cost": mc_cost(target, sweeps + therm + (2200 if start == "high" else 1700)) * 1.45}

        # couplings close to the transition relax slowly: more chains per start there
        for k0bl in b["k0s_bl"]:
            for _rep in range(b["chains_per_start_slow"] if k0bl >= 4.0 else 1):
                for start in ("above", "below"):
                    jobs.append(t3_job("bl_curve", b["target"], k0bl, 0, start, b["sweeps"], b["therm"]))
        for k0bl in b["k0s_bl_public"]:
            for _rep in range(b["chains_per_start_slow"] if k0bl >= 4.0 else 1):
                for start in ("above", "below"):
                    jobs.append(t3_job("bl_public", b["target"], k0bl, 1, start, b["sweeps"], b["therm"]))
        for k0bl in b["bracket_k0s_bl"]:
            for start in ("low", "high"):
                jobs.append(t3_job("bl_bracket", b["bracket_target"], k0bl, 0, start, b["bracket_sweeps"],
                                   b["bracket_therm"]))
        for q in b.get("fss", []):
            for start in ("above", "below"):
                jobs.append(t3_job("bl_fss", q["target"], b["fss_k0_bl"], 0, start, q["sweeps"], q["therm"]))
    for i, j in enumerate(jobs):
        j["index"] = i
    return cfg, jobs


# ----------------------------------------------------------------------------
# Assembly of the receipt
# ----------------------------------------------------------------------------
def _f(x, nd=3):
    """Number formatting for generated statements (None -> 'n/a')."""
    if x is None:
        return "n/a"
    if isinstance(x, (list, tuple)):
        return "[" + ", ".join(_f(v, nd) for v in x) + "]"
    if isinstance(x, (bool, np.bool_)):
        return str(bool(x))
    if isinstance(x, (int, np.integer)):
        return str(int(x))
    return "%.*f" % (nd, float(x))


def _pm(pair, nd=3):
    """'value +- error' for a [value, error] pair; says so if the error is not determined."""
    if pair is None or pair[0] is None:
        return "n/a"
    if pair[1] is None:
        return "%.*f (error not determined)" % (nd, pair[0])
    return "%.*f +- %.*f" % (nd, pair[0], nd, pair[1])


def _group_record(g):
    """JSON part of an analyse_group result (no big arrays)."""
    keep = ("T", "n_chains", "sweeps_per_chain", "blocks_per_chain", "n_blocks", "block_length_sweeps",
            "block_length_over_tau_int", "tau_int_shape_sweeps_used_for_blocking", "autocorrelation",
            "chain_length_over_tau_int", "chain_length_over_largest_single_chain_tau_int", "tau_int_estimator",
            "errors_determined", "blob", "quantities", "scalars", "drift_paired_t_rms_width", "not_thermalised",
            "flag_reasons", "seeds", "seed_kinds", "bulk_window_points", "aic_ranking_full_circle",
            "aic_ranking_bulk_window", "per_block_best_fixed_shape_votes", "per_block_free_exponent_p",
            "cos2_width_B_full_circle")
    out = {k: g[k] for k in keep if k in g}
    out["aligned_mean_N2_of_t"] = g["mean"]
    out["err_of_mean_from_block_scatter"] = g["err"]
    out["err_indicative_if_not_determined"] = (None if g["errors_determined"] else g["err_indicative"])
    if "fits_full_circle" in g:
        out["fits_full_circle_stalk_free"] = _fit_table(g["fits_full_circle"])
        out["fits_bulk_window_stalk_fixed"] = _fit_table(g["fits_bulk_window"])
    return out


def assemble(mode, cfg, results, base_seed):
    """Turn the job results into checks (list of rec()), a summary dict, and
    the generated material for the claims."""
    checks = []
    S = {}     # summary: the numbers the claims quote
    rng = np.random.default_rng(base_seed + 99)
    # ------------------------------------------------------------ validation
    tables = {}
    exact_samples = {}
    for r in results:
        if r["kind"] != "validation":
            continue
        checks.extend(r["records"])
        tables.update(r.get("tables", {}))
        if "sample" in r:
            exact_samples[r["name"]] = r
    # time reflection F(5,4) = F(4,5)
    if "F_5_4" in tables and "F_4_5" in tables:
        mm = min(tables["mmax_5_4"], tables["mmax_4_5"])
        a = {m: c for m, c in tables["F_5_4"].items() if m <= mm}
        b = {m: c for m, c in tables["F_4_5"].items() if m <= mm}
        checks.append(rec("gate_census_time_reflection_F54_equals_F45", a == b,
                          "F(5,4;m) = F(4,5;m) for m = 4..%d (the enumeration starts from the lower slice, so this "
                          "tests the search in both orientations): %s vs %s" % (mm, list(a.values()), list(b.values())),
                          {"F_5_4": a, "F_4_5": b}, hard=True, grade="THEOREM"))
    S["count_tables"] = {k: v for k, v in tables.items() if k.startswith("F_")}
    S["slice_automorphism_orders"] = {str(k): len(mf_sphere_automorphisms(k)) for k in (4, 5, "6oct", "6b")}
    S["slice_orientation_reversing_automorphisms"] = {
        str(k): sum(1 for _p, s in mf_sphere_automorphisms(k) if s < 0) for k in (4, 5, "6oct", "6b")}
    # ---- exact-law tests
    v = cfg["validation"]
    ex = {}
    for name, r in sorted(exact_samples.items()):
        smp = r["sample"]
        p = smp["params"]
        if name.startswith("shift_run"):
            if "F_4_4" not in tables or tables["mmax_4_4"] < 10:
                checks.append(rec("gate_iii_exact_shift_ensemble_uncapped_" + name[6:], None,
                                  "not evaluated: the complete (4,4) census is missing", None, hard=True))
                continue
            law = exact_macro_law(tables, p["k0"], p["k3"], 12, 10, eps=p["eps"], target=p["target"])
            cmpr = compare_with_exact_law(smp, law)
            outside = cmpr["n_samples"] - cmpr["n_inside_enumerated_macrostates"]
            ok = (smp["audit_rc"] == 0 and outside == 0 and smp["final_counts"]["N0"] == 12 and
                  cmpr["p_value"] is not None and cmpr["p_value"] > 1e-3)
            ex[name] = cmpr
            checks.append(rec("gate_iii_exact_shift_ensemble_uncapped_" + name[6:], ok,
                              "T=3, slices frozen at tetrahedron boundaries, NO cap on N3, proposal mix %s, k3 = %g, "
                              "eps = %g: %d samples of (m_0,m_1,m_2) against the exact law prod_t F(4,4;m_t) "
                              "exp(-k3 N3 - S_fix) on all %d macrostates (complete census, per-sector count 2604 "
                              "at m = 6): Pearson chi2 = %.1f / %d dof, variance inflation R = %.2f, p = %.3g; "
                              "samples outside the census: %d"
                              % (list(p["mix"]), p["k3"], p["eps"], int(cmpr["n_samples"]),
                                 cmpr["n_macrostates_exact"], cmpr["chi2_pearson"], cmpr["dof"],
                                 cmpr["variance_inflation_R"], cmpr["p_value"], int(outside)),
                              {"params": p, "comparison": cmpr, "acceptance": smp["acceptance"]},
                              hard=True, grade="NUMERICAL"))
    need = ["F_4_4", "F_4_5"] + (["F_5_5", "F_4_6oct", "F_4_6b"] if v["n0cap"] >= 14 else [])
    have_tabs = all(k in tables for k in need)
    for name, own, other in (("all_moves_uniform_rule", "uniform", "public"),
                             ("all_moves_public_rule", "public", "uniform")):
        if name not in exact_samples:
            continue
        smp = exact_samples[name]["sample"]
        p = smp["params"]
        cname = ("gate_iii_exact_all_moves_N0_le_%d_uniform_measure" % p["n0cap"] if own == "uniform" else
                 "gate_iv_public_code_rule_samples_derived_measure_N0_le_%d" % p["n0cap"])
        if not have_tabs:
            checks.append(rec(cname, None, "not evaluated: count tables missing (%s)" % need, None, hard=True))
            continue
        law_own = exact_macro_law(tables, p["k0"], p["k3"], p["n0cap"], exact_samples[name]["mcut"], measure=own)
        law_oth = exact_macro_law(tables, p["k0"], p["k3"], p["n0cap"], exact_samples[name]["mcut"], measure=other)
        c_own = compare_with_exact_law(smp, law_own)
        c_oth = compare_with_exact_law(smp, law_oth)
        z_oth = c_oth["max_abs_z_P_N0"]
        ok = (smp["audit_rc"] == 0 and c_own["p_value"] is not None and c_own["p_value"] > 1e-3 and
              c_own["max_abs_z_P_N0"] < 4.5 and z_oth > 10.0)
        ex[name] = {"own": c_own, "other": c_oth}
        pn0 = ", ".join("P(N0=%d) = %.6f +- %.6f vs %.6f" % (q["N0"], q["mc"], q["err"], q["exact"])
                        for q in c_own["P_N0"])
        if own == "uniform":
            det = ("T=3, ALL FIVE MOVES active, hard wall N0 <= %d, no cap on N3: %d samples, %.1f%% inside the "
                   "enumerated macrostates (all m_t <= %d); against the exact law of the uniform labelled measure "
                   "built from the move-free census: Pearson chi2 = %.1f / %d dof (R = %.2f, p = %.3g); %s; the "
                   "law of the public-code rule is rejected by max |z| of P(N0) = %.1f"
                   % (p["n0cap"], int(c_own["n_samples"]), 100 * c_own["fraction_inside"], exact_samples[name]["mcut"],
                      c_own["chi2_pearson"], c_own["dof"], c_own["variance_inflation_R"], c_own["p_value"], pn0, z_oth))
        else:
            det = ("same system with the acceptance rule of the public 3d-cdt code built into the core (vertex rule "
                   "1): %d samples against the DERIVED stationary law uniform x prod_j j/(2j-4T): Pearson chi2 = "
                   "%.1f / %d dof (R = %.2f, p = %.3g); %s; the uniform law is rejected by max |z| of P(N0) = %.1f"
                   % (int(c_own["n_samples"]), c_own["chi2_pearson"], c_own["dof"], c_own["variance_inflation_R"],
                      c_own["p_value"], pn0, z_oth))
        checks.append(rec(cname, ok, det, {"params": p, "mcut": exact_samples[name]["mcut"],
                                           "against_own_law": c_own, "against_other_law": c_oth,
                                           "acceptance": smp["acceptance"]}, hard=True, grade="NUMERICAL"))
    S["exact_tests"] = ex
    # ------------------------------------------------- gate (i): topology
    n_core = sum(r.get("core_audits", 0) for r in results)
    n_fail = sum(r.get("core_audit_failures", 0) for r in results)
    n_py = sum(r.get("py_audits", 0) for r in results)
    chi_all = [r["py_audit_final"]["chi"] for r in results if "py_audit_final" in r]
    ds_ok = all(r["py_audit_final"]["N2"] == 2 * r["py_audit_final"]["N3"] and
                r["py_audit_final"]["N1"] == r["py_audit_final"]["N0"] + r["py_audit_final"]["N3"]
                for r in results if "py_audit_final" in r)
    checks.append(rec("gate_i_topological_invariants_all_runs",
                      n_fail == 0 and n_core > 0 and n_py > 0 and set(chi_all) <= {0} and ds_ok,
                      "%d audits by the core and %d independent pure-Python audits (vertex lists only) over all "
                      "production chains: %d failures; Euler characteristics seen: %s; N2 = 2 N3 and N1 = N0 + N3: %s "
                      "(a failing Python audit raises and fails the job)"
                      % (n_core, n_py, n_fail, sorted(set(chi_all)), ds_ok),
                      {"core_audits": n_core, "core_audit_failures": n_fail, "independent_python_audits": n_py,
                       "audit_content": "core: adjacency symmetry, causal typing, N31=N13, per-slice N2=2N0-4, "
                                        "vertex links connected with chi=2 and distinct labels, edge rings closed "
                                        "with distinct vertices; python (vertex lists only): every triangle in "
                                        "exactly 2 tetrahedra, chi=0, N2=2N3, N1=N0+N3, vertex links 2-spheres, "
                                        "edge links circles, every slice a connected closed surface with chi=2, "
                                        "core adjacency table reproduced"}, hard=True, grade="NUMERICAL"))
    # ------------------------------------------------------------- profiles
    by_tag = defaultdict(list)
    for r in results:
        if r["kind"] == "profile":
            by_tag[(r["tag"], r["target"])].append(r)
    G = {}
    k3c_rows = []
    for (tag, target), runs in sorted(by_tag.items()):
        G[(tag, target)] = analyse_group(runs, with_fits=(tag == "main"))
        if tag == "main":
            for kd in ("narrow", "wide"):
                sub = [r for r in runs if r["seed_kind"] == kd]
                if len(sub) >= 2:
                    G[(tag + "_" + kd, target)] = analyse_group(sub, with_fits=False)
        for r in runs:
            k3c_rows.append({"k0": r["k0"], "N3": target, "T": r["T"], "line": "profile_" + tag,
                             "k3c_est": r["k3"] + 2 * r["eps"] * (float(r["series"]["N3"].mean()) - target)})
    main_vols = sorted(t for (tag, t) in G if tag == "main")
    prof_summary = {}
    for target in main_vols:
        g = G[("main", target)]
        g3 = analyse_group(by_tag[("main", target)], key="prof3")
        recd = _group_record(g)
        recd["k0"] = K0_MAIN
        recd["sandwich_volume_variant"] = {"aic_ranking_full_circle": g3["aic_ranking_full_circle"],
                                           "per_block_best_fixed_shape_votes": g3["per_block_best_fixed_shape_votes"],
                                           "per_block_free_exponent_p": g3["per_block_free_exponent_p"]}
        recd["acceptance_first_chain"] = by_tag[("main", target)][0]["acceptance"]
        # error calibration: is the jackknife error of ONE chain (as used before the repair: number of
        # blocks = clip(n_eff/3, 6, 20), n_eff from tau_int of the same chain) a fair estimate of the
        # chain-to-chain scatter of the profile peak?
        peaks, jk2 = [], []
        for r in sorted(by_tag[("main", target)], key=lambda q: q["seed"]):
            al, cw, vm = _chain_shape_series(r, "prof31")
            peaks.append(float(al.mean(axis=0).max()))
            n_eff = len(al) / (2.0 * max(tau_int(cw)[0], tau_int(vm)[0]))
            nbl = int(np.clip(n_eff / 3.0, 6, 20))
            segs = np.array([seg.mean(axis=0) for seg in np.array_split(al, nbl)])
            _full, _e, loo = jackknife_blocks(segs, lambda m: float(np.max(m)))
            jk2.append(float((nbl - 1) / nbl * np.sum((loo - loo.mean()) ** 2)))
        sd_peak = float(np.std(peaks, ddof=1)) if len(peaks) > 1 else None
        recd["error_calibration"] = {
            "peak_per_chain": peaks, "chain_to_chain_sd_of_peak": sd_peak,
            "rms_single_chain_jackknife_error_of_peak": float(math.sqrt(np.mean(jk2))),
            "ratio_sd_over_single_chain_jackknife_error": (None if sd_peak is None else
                                                           sd_peak / math.sqrt(np.mean(jk2))),
            "note": "a ratio above 1 means that the single-chain jackknife error used before the repair "
                    "underestimates the true run-to-run scatter (the verifier found about a factor 2); the "
                    "errors quoted in this receipt come from the scatter of independent blocks instead"}
        q = g["quantities"]
        cos2 = g["fits_full_circle"]["cos2"]
        best = g["aic_ranking_full_circle"][0]
        prof_summary[target] = {
            "T": g["T"], "n_blocks": g["n_blocks"], "errors_determined": g["errors_determined"],
            "not_thermalised": g["not_thermalised"], "flag_reasons": g["flag_reasons"],
            "tau_int_rms_width_sweeps": g["autocorrelation"]["rms_width"]["tau_int_sweeps_mean"],
            "tau_int_v_max_sweeps": g["autocorrelation"]["v_max"]["tau_int_sweeps_mean"],
            "tau_int_N22_over_N3_sweeps": g["autocorrelation"]["tau_N22_over_N3"]["tau_int_sweeps_mean"],
            "ratio_run_to_run_scatter_over_single_chain_jackknife_error_of_peak":
                recd["error_calibration"]["ratio_sd_over_single_chain_jackknife_error"],
            "chain_length_over_tau_int": g["sweeps_per_chain"] / g["tau_int_shape_sweeps_used_for_blocking"],
            "stalk": q["stalk"], "stalk_volume_share": q["stalk_volume_share"], "peak": q["peak"],
            "peak_over_stalk": q["peak_over_stalk"], "blob_volume": q["blob_volume"], "rms_width": q["rms_width"],
            "tau_N22_over_N3": [g["scalars"]["tau_N22_over_N3"]["mean"], g["scalars"]["tau_N22_over_N3"]["err"]],
            "N0_over_N3": [g["scalars"]["N0_over_N3"]["mean"], g["scalars"]["N0_over_N3"]["err"]],
            "best_fixed_shape_full_circle": best, "best_fixed_shape_bulk_window": g["aic_ranking_bulk_window"][0],
            "deltaAIC_cos2_minus_best_full_circle": cos2["delta_aic_vs_best_fixed_shape"],
            "deltaAIC_cos2_minus_best_bulk_window": g["fits_bulk_window"]["cos2"]["delta_aic_vs_best_fixed_shape"],
            "deltaAIC_flat_plus_stalk_minus_best": g["fits_full_circle"]["box"]["delta_aic_vs_best_fixed_shape"],
            "cos2_chi2_dof_full_circle": cos2["chi2_dof"],
            "free_exponent_p_pooled_fit": g["fits_full_circle"]["cosp"]["params"]["p"],
            "free_exponent_p_pooled_fit_at_bound": bool(g["fits_full_circle"]["cosp"]["params_at_bound"]),
            "per_block_votes": g["per_block_best_fixed_shape_votes"],
            "per_block_p": {k: g["per_block_free_exponent_p"].get(k) for k in
                            ("mean", "err", "n_blocks", "n_fits_at_a_parameter_bound")}}
        checks.append(rec("m1_volume_profile_N3_%d" % target, None,
                          "k0 = %.1f, T = %d, %d chains x %d sweeps (%d blocks of %.0f tau_int): stalk %s triangles "
                          "per slice (%s of N31), peak %s, rms width %s slices; lowest AIC: %s (full circle), %s "
                          "(bulk window); flagged: %s"
                          % (K0_MAIN, g["T"], g["n_chains"], g["sweeps_per_chain"], g["n_blocks"],
                             g["block_length_over_tau_int"], _pm(q["stalk"], 2), _pm(q["stalk_volume_share"], 3),
                             _pm(q["peak"], 1), _pm(q["rms_width"], 3), best, g["aic_ranking_bulk_window"][0],
                             g["flag_reasons"] or "no"), recd, hard=False, grade="NUMERICAL"))
    S["profiles"] = prof_summary
    # ---- thermalisation: narrow versus wide seeds
    nw = {}
    for target in main_vols:
        a, b = G.get(("main_narrow", target)), G.get(("main_wide", target))
        if a is None or b is None:
            continue
        row = {"seed_B_narrow": by_tag[("main", target)][0]["T"] / 8.0, "seed_B_wide": by_tag[("main", target)][0]["T"] / 2.5,
               "equilibrium_rms_width": G[("main", target)]["quantities"]["rms_width"][0],
               "n_blocks_narrow": a["n_blocks"], "n_blocks_wide": b["n_blocks"]}
        for qn in ("rms_width", "peak", "blob_volume", "stalk"):
            row[qn + "_narrow"] = a["quantities"][qn]
            row[qn + "_wide"] = b["quantities"][qn]
            row["z_" + qn] = _zdiff(a["quantities"][qn], b["quantities"][qn])
        nw[str(target)] = row
        zz = [abs(row["z_" + qn]) for qn in ("rms_width", "peak") if row["z_" + qn] is not None]
        if zz and max(zz) >= 3.0:
            G[("main", target)]["not_thermalised"] = True
            G[("main", target)]["flag_reasons"].append("narrow- and wide-seeded chains disagree (|z| = %.1f)" % max(zz))
            prof_summary[target]["not_thermalised"] = True
            prof_summary[target]["flag_reasons"] = G[("main", target)]["flag_reasons"]
            prof_summary[target]["seeds_disagree"] = {"rms_width_narrow": row["rms_width_narrow"],
                                                      "rms_width_wide": row["rms_width_wide"],
                                                      "peak_narrow": row["peak_narrow"], "peak_wide": row["peak_wide"]}
    if nw:
        zs = [abs(r_["z_" + qn]) for r_ in nw.values() for qn in ("rms_width", "peak") if r_["z_" + qn] is not None]
        undetermined = [t for t, r_ in nw.items() if r_["z_rms_width"] is None]
        ok = None if (undetermined or not zs) else bool(max(zs) < 3.0)
        checks.append(rec("gate_thermalisation_narrow_vs_wide_seed", ok,
                          "chains seeded with a lump narrower (cos^2 width B = T/8) and wider (T/2.5) than "
                          "equilibrium: z of the difference of the rms width per volume %s, of the peak %s "
                          "(criterion |z| < 3; volumes with undetermined errors: %s)"
                          % ({t: (None if r_["z_rms_width"] is None else round(r_["z_rms_width"], 2))
                              for t, r_ in nw.items()},
                             {t: (None if r_["z_peak"] is None else round(r_["z_peak"], 2)) for t, r_ in nw.items()},
                             undetermined or "none"), nw, hard=False, grade="NUMERICAL"))
    S["narrow_vs_wide"] = nw
    # ---- thermalisation: unseeded start
    un = {}
    for (tag, target) in sorted(G):
        if tag != "unseeded" or ("main", target) not in G:
            continue
        u, m = G[(tag, target)], G[("main", target)]
        row = {"unseeded": _group_record(u), "therm_sweeps_unseeded": by_tag[(tag, target)][0]["therm_sweeps"]}
        for qn in ("rms_width", "peak", "blob_volume", "stalk"):
            row[qn + "_unseeded"] = u["quantities"][qn]
            row[qn + "_seeded"] = m["quantities"][qn]
            row["z_" + qn] = _zdiff(u["quantities"][qn], m["quantities"][qn])
        for sn in ("tau_N22_over_N3", "N0_over_N3"):
            pa = [u["scalars"][sn]["mean"], u["scalars"][sn]["err"]]
            pb = [m["scalars"][sn]["mean"], m["scalars"][sn]["err"]]
            row[sn + "_unseeded"], row[sn + "_seeded"], row["z_" + sn] = pa, pb, _zdiff(pa, pb)
        un[str(target)] = row
    if un:
        zs = [abs(r_["z_" + qn]) for r_ in un.values() for qn in ("rms_width", "peak", "tau_N22_over_N3", "N0_over_N3")
              if r_["z_" + qn] is not None]
        undetermined = [t for t, r_ in un.items() if r_["z_rms_width"] is None]
        ok = None if (undetermined or not zs) else bool(max(zs) < 3.0)
        checks.append(rec("gate_thermalisation_unseeded_start_agrees_with_seeded", ok,
                          "chains grown from the minimal configuration with no lump put in by hand: z (unseeded - "
                          "seeded) of rms width %s, peak %s, N22/N3 %s, N0/N3 %s (criterion |z| < 3; undetermined: %s)"
                          % tuple([{t: (None if r_["z_" + qn] is None else round(r_["z_" + qn], 2))
                                    for t, r_ in un.items()}
                                   for qn in ("rms_width", "peak", "tau_N22_over_N3", "N0_over_N3")] +
                                  [undetermined or "none"]), un, hard=False, grade="NUMERICAL"))
    S["unseeded"] = {t: {k: v for k, v in r_.items() if k != "unseeded"} for t, r_ in un.items()}
    # ---- T independence
    for (tag, target) in sorted(G):
        if tag != "T_test" or ("main", target) not in G:
            continue
        a, b = G[("main", target)], G[(tag, target)]
        row = {"T_reference": a["T"], "T_enlarged": b["T"], "enlarged": _group_record(b)}
        for qn in ("rms_width", "blob_volume", "stalk", "peak", "rms_width_over_blob_volume_pow_1_over_2",
                   "rms_width_over_blob_volume_pow_1_over_3", "rms_width_over_blob_volume_pow_1_over_4"):
            row[qn + "_reference"] = a["quantities"][qn]
            row[qn + "_enlarged"] = b["quantities"][qn]
            row["z_" + qn] = _zdiff(a["quantities"][qn], b["quantities"][qn])
        zn = [row["z_rms_width_over_blob_volume_pow_1_over_%d" % d] for d in (2, 3, 4)]
        # dimension-free comparison: the lump at enlarged T against the reference sequence w(V_blob)
        # of the main volumes (log-log interpolation between the two neighbouring blob volumes)
        seq = sorted((G[("main", t)]["quantities"]["blob_volume"][0], G[("main", t)]["quantities"]["rms_width"], t)
                     for t in main_vols)
        Vp, Vpe = b["quantities"]["blob_volume"]
        wp, wpe = b["quantities"]["rms_width"]
        z_seq, w_seq, nb_ = None, None, None
        if len(seq) >= 2:
            i = int(np.clip(np.searchsorted([q[0] for q in seq], Vp) - 1, 0, len(seq) - 2))
            (V1, w1, t1), (V2, w2, t2) = seq[i], seq[i + 1]
            sl = (math.log(w2[0]) - math.log(w1[0])) / (math.log(V2) - math.log(V1))
            u = (math.log(Vp) - math.log(V1)) / (math.log(V2) - math.log(V1))
            w_seq = math.exp(math.log(w1[0]) + u * (math.log(w2[0]) - math.log(w1[0])))
            nb_ = [t1, t2]
            if None not in (w1[1], w2[1], wpe, Vpe):
                var = ((1 - u) * w1[1] / w1[0]) ** 2 + (u * w2[1] / w2[0]) ** 2 + (wpe / wp) ** 2 + \
                    (sl * Vpe / Vp) ** 2
                z_seq = (math.log(wp) - math.log(w_seq)) / math.sqrt(var)
        row["reference_sequence_width_at_equal_blob_volume"] = w_seq
        row["reference_sequence_neighbours_N3"] = nb_
        row["extrapolated_outside_sequence"] = bool(len(seq) >= 2 and not (seq[0][0] <= Vp <= seq[-1][0]))
        row["z_width_vs_reference_sequence_at_equal_blob_volume"] = z_seq
        ok = None if (z_seq is None or row["z_stalk"] is None) else bool(abs(z_seq) < 3.0 and abs(row["z_stalk"]) < 3.0)
        checks.append(rec("gate_thermalisation_T_independence_N3_%d" % target, ok,
                          "T = %d versus T = %d at N3 = %d: blob volume %s vs %s (the longer stalk takes volume from "
                          "the lump), rms width %s vs %s.  Like-for-like test: the lump at enlarged T against the "
                          "reference-T sequence w(V_blob) of the main volumes N3 = %s at EQUAL blob volume: "
                          "interpolated %s, z = %s; stalk level z = %s (criterion: both |z| < 3).  For "
                          "information, rms width / blob_volume^(1/d) compared directly: z = %s, %s, %s for d = 2, 3, "
                          "4 (these assume a pure power law without offset)"
                          % (a["T"], b["T"], target, _pm(a["quantities"]["blob_volume"], 1),
                             _pm(b["quantities"]["blob_volume"], 1), _pm(a["quantities"]["rms_width"]),
                             _pm(b["quantities"]["rms_width"]), nb_, _f(w_seq, 3), _f(z_seq, 2),
                             _f(row["z_stalk"], 2), _f(zn[0], 2), _f(zn[1], 2), _f(zn[2], 2)),
                          row, hard=False, grade="NUMERICAL"))
        S["T_test"] = {k: v for k, v in row.items() if k != "enlarged"}
        S["T_test"]["N3"] = target
    # ---- shape statements
    if main_vols:
        wins = [t for t in main_vols if prof_summary[t]["best_fixed_shape_full_circle"] == "cos2"]
        checks.append(rec("m1_cos2_is_lowest_AIC_shape_at_every_volume", len(wins) == len(main_vols),
                          "lowest-AIC fixed shape of the aligned mean profile (full circle, stalk level free) per "
                          "volume: %s; deltaAIC(cos^2 - best): %s; block-by-block votes: %s.  INDICATIVE ranking: "
                          "diagonal errors on correlated slices, %s time slices, no likelihood calibration"
                          % ({t: prof_summary[t]["best_fixed_shape_full_circle"] for t in main_vols},
                             {t: round(prof_summary[t]["deltaAIC_cos2_minus_best_full_circle"], 1) for t in main_vols},
                             {t: prof_summary[t]["per_block_votes"] for t in main_vols},
                             [prof_summary[t]["T"] for t in main_vols]),
                          {"volumes": main_vols, "cos2_wins_at": wins,
                           "per_volume": {str(t): {k: prof_summary[t][k] for k in (
                               "best_fixed_shape_full_circle", "best_fixed_shape_bulk_window",
                               "deltaAIC_cos2_minus_best_full_circle", "deltaAIC_cos2_minus_best_bulk_window",
                               "cos2_chi2_dof_full_circle", "free_exponent_p_pooled_fit",
                               "free_exponent_p_pooled_fit_at_bound", "per_block_votes", "per_block_p")}
                               for t in main_vols}}, hard=False, grade="NUMERICAL"))
        box = {t: prof_summary[t]["deltaAIC_flat_plus_stalk_minus_best"] for t in main_vols}
        checks.append(rec("m1_flat_plus_stalk_null_is_rejected", all(x > 10.0 for x in box.values()),
                          "deltaAIC(flat-plus-stalk box - best fixed shape) per volume: %s (criterion > 10 at every "
                          "volume)" % {t: round(x, 1) for t, x in box.items()}, box, hard=False, grade="NUMERICAL"))
    # ------------------------------------------------ (2) Hausdorff dimension
    if len(main_vols) >= 2:
        hv = {"all_volumes": hausdorff_from_profiles({t: G[("main", t)] for t in main_vols})}
        if len(main_vols) >= 4:
            hv["without_smallest"] = hausdorff_from_profiles({t: G[("main", t)] for t in main_vols[1:]})
            hv["without_largest"] = hausdorff_from_profiles({t: G[("main", t)] for t in main_vols[:-1]})
        for kd in ("narrow", "wide"):
            if all(("main_" + kd, t) in G for t in main_vols):
                hv[kd + "_seeds_only"] = hausdorff_from_profiles({t: G[("main_" + kd, t)] for t in main_vols})
        h0 = hv["all_volumes"]
        fx = h0["fixed_d_fits_with_offset"]
        acceptable = None if fx is None else [d for d in (2, 3, 4) if fx["d=%d" % d]["p_value"] is not None and
                                              fx["d=%d" % d]["p_value"] > 0.05]
        pl_vals = [x["pure_power_law"]["d"] for x in hv.values() if x.get("pure_power_law")]
        col_vals = [x["profile_collapse"]["d_best"] for x in hv.values() if x["profile_collapse"]["d_best"] is not None]
        S["d_H"] = {"fixed_d_fits": fx, "acceptable_fixed_d_at_p_gt_0.05": acceptable,
                    "pure_power_law": h0["pure_power_law"],
                    "pure_power_law_d_spread_over_variants": ([min(pl_vals), max(pl_vals)] if pl_vals else None),
                    "collapse_d_best": h0["profile_collapse"]["d_best"],
                    "collapse_d_spread_over_variants": ([min(col_vals), max(col_vals)] if col_vals else None),
                    "rms_widths": {str(t): G[("main", t)]["quantities"]["rms_width"] for t in main_vols},
                    "errors_determined": h0["errors_determined"]}
        checks.append(rec("m2_width_scaling_data_and_fixed_dimension_fits", None,
                          "rms width (slices) of the mean profile per volume: %s; fits w = a V_blob^(1/d) + b with "
                          "fixed d = 2, 3, 4: chi2/dof and p = %s; pure power law d = %s (variants %s); collapse "
                          "optimum d = %s (variants %s).  No value of d_H is attached"
                          % ({t: _pm(G[("main", t)]["quantities"]["rms_width"]) for t in main_vols},
                             None if fx is None else {k: "%.2f/%d, p=%.2f" % (x["chi2"], x["dof"], x["p_value"])
                                                      for k, x in fx.items()},
                             _pm([h0["pure_power_law"]["d"], h0["pure_power_law"]["d_err"]], 2)
                             if h0["pure_power_law"] else "n/a",
                             _f(S["d_H"]["pure_power_law_d_spread_over_variants"], 2),
                             _f(h0["profile_collapse"]["d_best"], 2),
                             _f(S["d_H"]["collapse_d_spread_over_variants"], 2)),
                          {"k0": K0_MAIN, "variants": hv,
                           "method": "w = rms width of the stalk-subtracted aligned mean N2(t); V_blob = its volume; "
                                     "errors: delete-one-block jackknife over independent blocks; collapse: "
                                     "x=(t-t0)/V^(1/d), y=(N2-stalk)/V^(1-1/d), mean squared deviation from the "
                                     "largest volume, d scanned on [1.5, 6]"}, hard=False, grade="NUMERICAL"))
        if acceptable is not None:
            checks.append(rec("m2_fixed_dimension_fits_single_out_one_dimension", len(acceptable) == 1,
                              "fixed-d fits (with offset) acceptable at p > 0.05: d in %s; a Hausdorff dimension "
                              "would be selected only if exactly one of d = 2, 3, 4 were acceptable; blob rms widths "
                              "are only %s slices" % (acceptable, _f([G[("main", t)]["quantities"]["rms_width"][0]
                                                                     for t in main_vols], 2)),
                              {"acceptable": acceptable, "fits": fx}, hard=False, grade="NUMERICAL"))
        balls = {}
        for t in main_vols:
            runs = sorted(by_tag[("main", t)], key=lambda q: q["seed"])
            if all("balls" in r and len(r["balls"]) for r in runs):
                balls[t] = np.array([r["balls"].mean(axis=0) for r in runs])
        if len(balls) >= 2:
            hb = hausdorff_from_balls(balls)
            S["d_H_balls"] = {"collapse_d_best": hb["collapse"]["d_best"],
                              "collapse_err": hb["collapse"]["err_jackknife_over_chains"],
                              "max_local_exponent": {t: x["max_local_exponent"] for t, x in hb["local_growth"].items()}}
            checks.append(rec("m2_dual_graph_ball_growth", None,
                              "dual-graph balls from bulk origins: collapse optimum d = %s; maximal local growth "
                              "exponent dlnB/dlnr per volume %s (still rising with volume: not converged)"
                              % (_pm([hb["collapse"]["d_best"], hb["collapse"]["err_jackknife_over_chains"]], 2),
                                 {t: round(x["max_local_exponent"], 2) for t, x in hb["local_growth"].items()}),
                              {"volumes": sorted(balls), "result": hb,
                               "mean_shells": {str(t): balls[t].mean(axis=0)[:60] for t in sorted(balls)},
                               "origins": "uniform over tetrahedra in sandwiches with >= 50% of the peak volume"},
                              hard=False, grade="NUMERICAL"))
    # ------------------------------------------------ (3) spectral dimension
    ds_sum = {}
    for t in main_vols:
        runs = sorted(by_tag[("main", t)], key=lambda q: q["seed"])
        if not all("lazy_walks" in r and len(r["lazy_walks"]) for r in runs):
            continue
        sl = analyse_spectral(np.array([r["lazy_walks"].mean(axis=0) for r in runs]), True)
        sn = analyse_spectral(np.array([r["walks"].mean(axis=0) for r in runs]), False)

        def at(tab, s):
            for row in tab:
                if row["sigma"] == s:
                    return [row["d_S"], row["err"]]
            return None

        sub = np.unique(np.round(np.geomspace(1, len(sl["sigma"]), 60)).astype(int)) - 1
        subn = np.unique(np.round(np.geomspace(1, len(sn["sigma"]), 40)).astype(int)) - 1
        ds_sum[str(t)] = {"lazy_at_10": at(sl["table"], 10), "lazy_at_20": at(sl["table"], 20),
                          "simple_at_10": at(sn["table"], 10), "simple_at_20": at(sn["table"], 20),
                          "lazy_max": sl["max"], "simple_max": sn["max"],
                          "lazy_rise_from_sigma_10_to_max": sl["max"]["d_S"] - at(sl["table"], 10)[0],
                          "simple_rise_from_sigma_10_to_max": sn["max"]["d_S"] - at(sn["table"], 10)[0],
                          "lazy_fit_20_to_0.7max": sl["exp_fits_a_plus_b_exp"]["20_to_0.7max"]}
        checks.append(rec("m3_spectral_dimension_N3_%d" % t, None,
                          "d_S(sigma) on the dual graph, %d chains: lazy walk (stay 1/2) %s at sigma = 10, %s at 20, "
                          "maximum %s at sigma = %d; simple walk (even sigma) %s at 10, %s at 20, maximum %s at "
                          "sigma = %d" % (sl["n_chains"], _pm(at(sl["table"], 10), 2), _pm(at(sl["table"], 20), 2),
                                          _pm([sl["max"]["d_S"], sl["max"]["err"]], 2), sl["max"]["sigma"],
                                          _pm(at(sn["table"], 10), 2), _pm(at(sn["table"], 20), 2),
                                          _pm([sn["max"]["d_S"], sn["max"]["err"]], 2), sn["max"]["sigma"]),
                          {"k0": K0_MAIN, "n_chains": sl["n_chains"],
                           "configurations_per_chain": int(len(runs[0]["lazy_walks"])),
                           "smax": int(runs[0]["lazy_walks"].shape[1] - 1),
                           "lazy_walk_p_stay_0.5": {"curve": {"sigma": sl["sigma"][sub], "d_S": sl["d_S"][sub],
                                                               "err": (sl["err"][sub] if sl["err"] is not None else None)},
                                                    "table": sl["table"], "maximum": sl["max"],
                                                    "fits_a_plus_b_exp_minus_c_sigma": sl["exp_fits_a_plus_b_exp"]},
                           "simple_walk_even_sigma": {"curve": {"sigma": sn["sigma"][subn], "d_S": sn["d_S"][subn],
                                                                 "err": (sn["err"][subn] if sn["err"] is not None else None)},
                                                      "table": sn["table"], "maximum": sn["max"],
                                                      "fits_a_plus_b_exp_minus_c_sigma": sn["exp_fits_a_plus_b_exp"]},
                           "origins": "uniform over tetrahedra in sandwiches with >= 50% of the peak volume",
                           "not_thermalised": G[("main", t)]["not_thermalised"]}, hard=False, grade="NUMERICAL"))
    if ds_sum:
        S["d_S"] = ds_sum
        diff20 = {t: (x["simple_at_20"][0] - x["lazy_at_20"][0]) for t, x in ds_sum.items()}
        checks.append(rec("m3_short_scale_spectral_dimension_is_independent_of_the_walk", all(
            abs(d) < 0.1 for d in diff20.values()),
            "d_S at sigma = 20, simple walk minus lazy walk, per volume: %s (criterion |difference| < 0.1); rise "
            "from sigma = 10 to the maximum: lazy %s, simple %s"
            % ({t: round(d, 2) for t, d in diff20.items()},
               {t: round(x["lazy_rise_from_sigma_10_to_max"], 2) for t, x in ds_sum.items()},
               {t: round(x["simple_rise_from_sigma_10_to_max"], 2) for t, x in ds_sum.items()}),
            {"difference_simple_minus_lazy_at_sigma_20": diff20, "per_volume": ds_sum}, hard=False,
            grade="NUMERICAL"))
        big = str(main_vols[-1])
        mx = ds_sum[big]["lazy_max"]
        reach = None if mx["err"] is None else bool(mx["d_S"] + 2.0 * mx["err"] >= 3.0)
        checks.append(rec("m3_maximum_of_spectral_dimension_reaches_3", reach,
                          "maximum of d_S(sigma) per volume, lazy walk: %s; simple walk: %s; criterion: within 2 "
                          "sigma of 3 at the largest volume (N3 = %s)"
                          % ({t: _pm([x["lazy_max"]["d_S"], x["lazy_max"]["err"]], 2) for t, x in ds_sum.items()},
                             {t: _pm([x["simple_max"]["d_S"], x["simple_max"]["err"]], 2) for t, x in ds_sum.items()},
                             big), {"per_volume": ds_sum, "literature": LIT["BH_arXiv:0911.0401"]},
                          hard=False, grade="NUMERICAL"))
    # ------------------------------------------------ (4) transition scan
    scans = defaultdict(list)
    for r in results:
        if r["kind"] == "scan":
            scans[r["target"]].append(r)
    trans = {}
    for target in sorted(scans):
        tv = analyse_scan_volume(scans[target], target)
        tv["T"] = scans[target][0]["T"]
        trans[target] = tv
        for d, pd_ in tv["per_direction"].items():
            for p in pd_["points"]:
                k3c_rows.append({"k0": p["k0"], "N3": target, "T": tv["T"], "line": "scan_" + d,
                                 "k3c_est": p["k3c_est_mean"]})
        kh = tv["k0_half_tau"]
        checks.append(rec("m4_transition_scan_N3_%d" % target, None,
                          "T = %d, %s chains per direction, %d sweeps per point: k0 at which N22/N3 falls to half "
                          "its value at k0 = %.1f: up chains %s, down chains %s; susceptibility maximum %s"
                          % (tv["T"], {d: x["n_chains"] for d, x in tv["per_direction"].items()},
                             next(iter(tv["per_direction"].values()))["dwell_sweeps_per_point"],
                             next(iter(tv["per_direction"].values()))["points"][0]["k0"],
                             _f(kh["up_chains"], 3), _f(kh["down_chains"], 3),
                             _pm([tv["chi_max"]["mean"], tv["chi_max"]["err"]], 2)), tv, hard=False,
                          grade="NUMERICAL"))
    if trans:
        vols = sorted(trans)
        expo = chi_max_exponent({t: trans[t]["chi_max"]["per_chain"] for t in vols}, rng)
        expo_dir = {}
        for d in ("up", "down"):
            pv = {t: [r_["chi_max"] for r_ in trans[t]["per_chain"] if r_["direction"] == d] for t in vols}
            e = chi_max_exponent(pv, rng)
            expo_dir[d] = None if e is None else {"exponent": e["exponent"],
                                                  "bootstrap_err_indicative": e["bootstrap_err_indicative"]}
        loc = [{"T": trans[t]["T"], "N3": t, "estimator": "k0 at which <N22/N3> falls to half of its value at the "
                                                           "smallest scanned k0",
                "window_over_all_chains": trans[t]["k0_half_tau"]["window_all_chains"],
                "mean_up_chains": trans[t]["k0_half_tau"]["mean_up"],
                "mean_down_chains": trans[t]["k0_half_tau"]["mean_down"]} for t in vols]
        hyst = {}
        for t in vols:
            rows = trans[t]["hysteresis_up_minus_down"]
            if rows:
                j = int(np.argmax([abs(r_["difference"]) for r_ in rows]))
                hyst[str(t)] = rows[j]
        S["transition"] = {"volumes": vols, "location_per_T": loc, "chi_max_exponent": expo,
                           "chi_max_exponent_by_direction": expo_dir,
                           "chi_max_by_volume": {str(t): [trans[t]["chi_max"]["mean"], trans[t]["chi_max"]["err"]]
                                                 for t in vols},
                           "largest_up_minus_down_difference_by_volume": hyst,
                           "dwell_sweeps_per_point": next(iter(trans[vols[0]]["per_direction"].values()))[
                               "dwell_sweeps_per_point"]}
        checks.append(rec("m4_transition_order_summary", None,
                          "susceptibility maximum chi_max = N3 var(N22/N3) per volume %s; exponent of chi_max ~ N3^b: "
                          "b = %s (bootstrap over chains; up chains only %s, down chains only %s); largest up-down "
                          "difference of <N22/N3> per volume: %s after %d sweeps per point (dwell-time hysteresis: "
                          "it measures metastability over the dwell time, not an equilibrium discontinuity)"
                          % ({t: _pm(x, 2) for t, x in S["transition"]["chi_max_by_volume"].items()},
                             "n/a" if expo is None else _pm([expo["exponent"], expo["bootstrap_err"]], 2),
                             "n/a" if not expo_dir.get("up") else _f(expo_dir["up"]["exponent"], 2),
                             "n/a" if not expo_dir.get("down") else _f(expo_dir["down"]["exponent"], 2),
                             {t: "%.3f at k0 = %.2f" % (x["difference"], x["k0"]) for t, x in hyst.items()},
                             S["transition"]["dwell_sweeps_per_point"]), S["transition"], hard=False,
                          grade="NUMERICAL"))
        # gate (iv): phases
        ext_ok, dec_ok = True, True
        phase_rows = []
        for t in vols:
            up = trans[t]["per_direction"].get("up")
            dn = trans[t]["per_direction"].get("down")
            lo = (up or dn)["points"][0]
            hi = (dn or up)["points"][-1]
            Tt = trans[t]["T"]
            phase_rows.append({"N3": t, "T": Tt, "k0_low": lo["k0"], "tau_low": lo["tau"]["mean"],
                               "roughness_low": lo["roughness_mean"], "k0_high": hi["k0"],
                               "tau_high": hi["tau"]["mean"], "roughness_high": hi["roughness_mean"]})
            ext_ok &= lo["tau"]["mean"] > 0.15 and lo["roughness_mean"] < 0.85 * hi["roughness_mean"]
            dec_ok &= hi["tau"]["mean"] < 0.5 * lo["tau"]["mean"] and hi["tau"]["mean"] < 0.05 + 4.0 * Tt / t
        pos = {str(t): G[("main", t)]["blob"]["peak_over_stalk"] for t in main_vols}
        prof_ok = all(x > 3.0 for x in pos.values())
        checks.append(rec("gate_iv_extended_phase_below_and_decoupled_phase_above", ext_ok and dec_ok and prof_ok,
                          "N22/N3 at the lowest / highest scanned k0 per volume: %s; slice-to-slice roughness low / "
                          "high: %s; profile peak / stalk at k0 = %.1f: %s (criteria: tau_low > 0.15; tau_high < "
                          "tau_low/2 and < 0.05 + 4T/N3; roughness_low < 0.85 roughness_high; peak > 3 stalk)"
                          % ({r_["N3"]: "%.3f / %.3f" % (r_["tau_low"], r_["tau_high"]) for r_ in phase_rows},
                             {r_["N3"]: "%.2f / %.2f" % (r_["roughness_low"], r_["roughness_high"]) for r_ in phase_rows},
                             K0_MAIN, {t: round(x, 1) for t, x in pos.items()}),
                          {"rows": phase_rows, "main_profile_peak_over_stalk": pos}, hard=True, grade="NUMERICAL"))
        S["phases"] = phase_rows
    # ------------------------------------------------ literature: AJL
    ajl = defaultdict(list)
    for r in results:
        if r["kind"] == "point" and r["label"] == "ajl":
            ajl[r["k0"]].append(r)
    if len(ajl) >= 3:
        from scipy.interpolate import PchipInterpolator
        tgt = next(iter(ajl.values()))[0]["target"]
        Ta = next(iter(ajl.values()))[0]["T"]
        rows = []
        for k0 in sorted(ajl):
            chs = sorted(ajl[k0], key=lambda q: q["seed"])
            every = chs[0]["every"]
            taus = [tau_int_robust(c["tau"]) * every for c in chs]
            n_rows = min(len(c["tau"]) for c in chs)
            nsp, long_enough = split_blocks(n_rows, every, float(np.mean(taus)))
            blocks = [float(seg.mean()) for c in chs for seg in np.array_split(np.asarray(c["tau"], dtype=float), nsp)]
            st = block_stat(blocks)
            if not long_enough:
                st["err_indicative"] = st.get("err") if st.get("err") is not None else st.get("err_indicative")
                st["err"] = None
                st["error_determined"] = False
            by_kind = {c["seed_kind"]: float(np.mean(c["tau"])) for c in chs}
            rows.append({"k0": k0, "tau": st, "tau_int_sweeps": taus, "by_seed_kind": by_kind,
                         "source": "%d dedicated chains" % len(chs)})
            for c in chs:
                k3c_rows.append({"k0": k0, "N3": tgt, "T": Ta, "line": "ajl_points", "k3c_est": c["k3c_est"]})
        if ("main", tgt) in G and G[("main", tgt)]["T"] == Ta:
            sc = G[("main", tgt)]["scalars"]["tau_N22_over_N3"]
            rows.append({"k0": K0_MAIN, "tau": dict(sc), "source": "main profile chains"})
        rows.sort(key=lambda q: q["k0"])
        ks = np.array([q["k0"] for q in rows])
        tm = np.array([q["tau"]["mean"] for q in rows])
        te = [q["tau"]["err"] for q in rows]
        lit = LIT["AJL_hep-th/0011276"]
        lk = np.array([p[0] for p in lit["tau_points"]])
        lt = np.array([p[1] for p in lit["tau_points"]])
        mono = bool(np.all(np.diff(tm) < 0))
        point_rows, ok_ajl, sm, sd = [], None, None, None
        if mono:
            f = PchipInterpolator(ks, tm)
            finv = PchipInterpolator(tm[::-1], ks[::-1])
            for k, tval in zip(lk, lt):
                inside = bool(tm.min() <= tval <= tm.max())
                kl = float(finv(tval)) if inside else None
                slope = float(f.derivative()(kl)) if inside else None
                e_lab = None
                if inside:
                    j = int(np.argmin(np.abs(ks - kl)))
                    e_lab = te[j]
                e_shift = None
                if inside and e_lab is not None and slope:
                    e_shift = math.sqrt(lit["tau_read_err"] ** 2 + e_lab ** 2) / abs(slope)
                point_rows.append({"k0_AJL": float(k), "tau_AJL": float(tval), "inside_lab_range": inside,
                                   "k0_here_at_same_tau": kl, "shift": (float(k - kl) if inside else None),
                                   "shift_err": e_shift})
            sh = [q["shift"] for q in point_rows if q["shift"] is not None]
            if sh:
                sm = float(np.mean(sh))
                sd = float(np.std(sh, ddof=1)) if len(sh) > 1 else None
            all_in = all(q["inside_lab_range"] for q in point_rows)
            ok_ajl = bool(all_in and sd is not None and max(abs(x - sm) for x in sh) < 0.04)
        # offset between the two PUBLISHED curves at equal tau: tau = O2/(2 + O2) because N3 = 2 N31 + N22
        pub_pub = []
        for k, tval in zip(lk, lt):
            kb = bl_published_inverse(2.0 * tval / (1.0 - tval))
            pub_pub.append(None if kb is None else float(k - kb))
        S["AJL"] = {"N3": tgt, "T": Ta, "lab_curve": [{"k0": q["k0"], "tau": [q["tau"]["mean"], q["tau"]["err"]]}
                                                       for q in rows],
                    "k0_AJL_minus_k0_BL_at_equal_tau_from_the_two_published_curves": pub_pub,
                    "pointwise": point_rows, "mean_shift": sm, "sd_of_pointwise_shifts": sd,
                    "ln3": LN3, "mean_shift_minus_ln3": (None if sm is None else sm - LN3),
                    "lab_curve_monotone": mono}
        checks.append(rec("gate_iv_AJL_tau_curve_matches_after_one_constant_shift", ok_ajl,
                          "k0 shift that maps each digitised AJL point (Fig. 7, T = 64, N3 = 16k) onto the lab curve "
                          "tau(k0) at T = %d, N3 = %d: %s for k0(AJL) = %s; mean %s, sample sd %s; ln 3 = %.3f lies "
                          "%s away.  Criterion: every point inside the lab's tau range and within 0.04 of the mean "
                          "(a one-parameter comparison on four points: weak by construction, hence soft)"
                          % (Ta, tgt, _f([q["shift"] for q in point_rows], 3), _f(list(lk), 2), _f(sm, 3), _f(sd, 3),
                             LN3, _f(None if sm is None else abs(sm - LN3), 3)),
                          {"lab_points": rows, "published_points": lit["tau_points"],
                           "published_points_source": lit["tau_points_source"], "read_err": lit["tau_read_err"],
                           "pointwise": point_rows, "mean_shift": sm, "sd_of_pointwise_shifts": sd, "ln3": LN3,
                           "k0_AJL_minus_k0_BL_at_equal_tau_from_the_two_published_curves": pub_pub,
                           "systematics_not_controlled": "T and N3 differ (theirs: T = 64, N3 = 16k); the verifier "
                                                         "estimates T, N systematics of order 0.05 in k0"},
                          hard=False, grade="NUMERICAL"))
    # ------------------------------------------------ literature: BL (T = 3)
    t3 = defaultdict(list)
    for r in results:
        if r["kind"] == "t3":
            t3[(r["label"], r["k0_BL"])].append(r)
    bl_curve = {}
    for (label, k0bl), chs in sorted(t3.items()):
        if label != "bl_curve":
            continue
        pt = t3_point(chs)
        pub = bl_published(k0bl)
        slope = (bl_published(k0bl + 0.05) - bl_published(k0bl - 0.05)) / 0.1
        o2, err = pt["O2"]["mean"], pt["O2"]["err"]
        k0e = chs[0]["k0"]
        kinv = bl_published_inverse(o2)
        pt.update({"k0_BL": k0bl, "k0_engine": k0e, "published_O2": pub, "residual": o2 - pub,
                   "relative_residual": (o2 - pub) / pub,
                   "residual_in_sigma": (None if not err else (o2 - pub) / err),
                   "published_slope_dO2_dk0": slope, "equivalent_k0_offset": (o2 - pub) / slope,
                   "implied_shift_k0_published_minus_k0_engine": (None if kinv is None else kinv - k0e),
                   "finite_size_term_2T_over_N0": 6.0 / pt["mean_N0"],
                   "published_O2_at_unshifted_k0": bl_published(k0e),
                   "unshifted_residual": o2 - bl_published(k0e),
                   "unshifted_residual_in_sigma": (None if not err else (o2 - bl_published(k0e)) / err),
                   "within_3_sigma_plus_allowance": (None if err is None else
                                                     bool(abs(o2 - pub) <= 3.0 * err + BL_ALLOWANCE * pub))})
        bl_curve[k0bl] = pt
        k3c_rows.append({"k0": k0e, "N3": chs[0]["target"], "T": 3, "line": "bl_curve", "k3c_est": pt["k3c_est"]})
    tgt3_curve = next((c["target"] for (lb, _k), cc in t3.items() if lb == "bl_curve" for c in cc), None)
    if bl_curve:
        tgt3 = tgt3_curve
        gate_pts = [k for k in sorted(bl_curve) if k <= 5.0]
        flags = [bl_curve[k]["within_3_sigma_plus_allowance"] for k in gate_pts]
        ok_bl = None if any(x is None for x in flags) else bool(all(flags))
        implied = [bl_curve[k]["implied_shift_k0_published_minus_k0_engine"] for k in gate_pts
                   if bl_curve[k]["implied_shift_k0_published_minus_k0_engine"] is not None]
        S["BL"] = {"N3": tgt3, "T": 3, "k0_BL": gate_pts,
                   "sweeps_per_chain": bl_curve[gate_pts[0]]["sweeps_per_chain"],
                   "therm_sweeps": bl_curve[gate_pts[0]]["therm_sweeps"],
                   "chains_per_coupling": {str(k): len(bl_curve[k]["seeds"]) for k in sorted(bl_curve)},
                   "O2": {str(k): [bl_curve[k]["O2"]["mean"], bl_curve[k]["O2"]["err"]] for k in sorted(bl_curve)},
                   "published": {str(k): bl_curve[k]["published_O2"] for k in sorted(bl_curve)},
                   "relative_residual": {str(k): bl_curve[k]["relative_residual"] for k in sorted(bl_curve)},
                   "residual_in_sigma": {str(k): bl_curve[k]["residual_in_sigma"] for k in sorted(bl_curve)},
                   "equivalent_k0_offset": {str(k): bl_curve[k]["equivalent_k0_offset"] for k in sorted(bl_curve)},
                   "implied_shift_mean": (float(np.mean(implied)) if implied else None),
                   "implied_shift_range": ([float(min(implied)), float(max(implied))] if implied else None),
                   "ln2": LN2,
                   "z_between_starts": {str(k): bl_curve[k]["z_between_starts_indicative"] for k in sorted(bl_curve)},
                   "drift_z": {str(k): bl_curve[k]["drift_z"] for k in sorted(bl_curve)},
                   "thermalisation_first_quarter_minus_production_mean_by_start": {
                       str(k): bl_curve[k]["thermalisation_first_quarter_minus_production_mean_by_start"]
                       for k in sorted(bl_curve)},
                   "starts_agree": {str(k): bl_curve[k]["starts_agree"] for k in sorted(bl_curve)},
                   "tau_int_sweeps": {str(k): float(np.mean(bl_curve[k]["tau_int_sweeps_per_chain"]))
                                      for k in sorted(bl_curve)}}
        checks.append(rec("gate_iv_BL_T3_order_parameter_curve_with_ln2_shift", ok_bl,
                          "T = 3, N3 = %d, uniform-measure engine at k0 = k0(BL) - ln 2 (parameter-free), chains "
                          "approaching from above and from below: O2 = N22/N31 at k0(BL) = %s: %s; published (vector "
                          "data of Fig. 3, N3 = 64k): %s; relative residuals %s; in sigma %s.  Criterion (k0(BL) <= 5): |O2 - published| <= 3 sigma + %.0f%% "
                          "of the published value (allowance for N3, volume-fixing and the missing error bars of "
                          "the published curve; fixed after seeing pilot residuals of 0.1-0.3%% and the verifier's "
                          "0.2-1.5%%).  Implied shift from inverting the published curve: %s (ln 2 = %.4f)"
                          % (tgt3, _f(gate_pts, 1), _f([bl_curve[k]["O2"]["mean"] for k in gate_pts], 4),
                             _f([bl_curve[k]["published_O2"] for k in gate_pts], 4),
                             ["%+.2f%%" % (100 * bl_curve[k]["relative_residual"]) for k in gate_pts],
                             _f([bl_curve[k]["residual_in_sigma"] for k in gate_pts], 1), 100 * BL_ALLOWANCE,
                             _f(S["BL"]["implied_shift_mean"], 3), LN2),
                          {"points": {str(k): bl_curve[k] for k in sorted(bl_curve)}, "allowance": BL_ALLOWANCE,
                           "published_curve": BL_PUBLISHED_CURVE}, hard=True, grade="NUMERICAL"))
        us = [bl_curve[k]["unshifted_residual_in_sigma"] for k in gate_pts]
        ua = [bl_curve[k]["unshifted_residual"] for k in gate_pts]
        ok_us = None if any(x is None for x in us) else bool(all(abs(x) > 10.0 for x in us))
        checks.append(rec("gate_iv_BL_comparison_without_shift_is_rejected", ok_us,
                          "sensitivity of the comparison: the same lab values against the published curve read at "
                          "the UNSHIFTED coupling: O2 differences %s, in sigma %s (criterion: more than 10 sigma at "
                          "every point; shows that the comparison discriminates the shift)"
                          % (_f(ua, 3), _f(us, 0)), {"unshifted_residual": dict(zip(map(str, gate_pts), ua)),
                                                     "in_sigma": dict(zip(map(str, gate_pts), us))},
                          hard=False, grade="NUMERICAL"))
    bl_pub = {}
    for (label, k0bl), chs in sorted(t3.items()):
        if label != "bl_public":
            continue
        pt = t3_point(chs)
        pub = bl_published(k0bl)
        o2, err = pt["O2"]["mean"], pt["O2"]["err"]
        row = dict(pt, k0_BL=k0bl, published_O2=pub, residual=o2 - pub, relative_residual=(o2 - pub) / pub,
                   residual_in_sigma=(None if not err else (o2 - pub) / err))
        if k0bl in bl_curve:
            c = bl_curve[k0bl]
            pred = c["O2"]["mean"] + c["published_slope_dO2_dk0"] * 6.0 / pt["mean_N0"]
            row["uniform_engine_O2_at_k0_minus_ln2"] = [c["O2"]["mean"], c["O2"]["err"]]
            row["predicted_from_uniform_engine_incl_2T_over_N0_term"] = pred
            row["z_public_rule_minus_prediction"] = _zdiff([o2, err], [pred, c["O2"]["err"]])
        bl_pub[k0bl] = row
    if bl_pub:
        zz = [r_.get("z_public_rule_minus_prediction") for r_ in bl_pub.values()]
        ok_pub = None if any(z is None for z in zz) else bool(max(abs(z) for z in zz) < 4.0)
        S["BL_public_rule"] = {str(k): {"O2": [r_["O2"]["mean"], r_["O2"]["err"]], "published": r_["published_O2"],
                                        "relative_residual": r_["relative_residual"],
                                        "z_vs_shifted_uniform_engine": r_.get("z_public_rule_minus_prediction")}
                               for k, r_ in bl_pub.items()}
        checks.append(rec("gate_iv_BL_public_rule_engine_equals_shifted_uniform_engine", ok_pub,
                          "core with the public-code acceptance rule run directly at k0(BL) = %s: O2 = %s; published "
                          "%s; against the uniform-measure engine at k0(BL) - ln 2 corrected by the derived "
                          "finite-size term (+2T/N0 in k0): z = %s (criterion |z| < 4)"
                          % (_f(sorted(bl_pub), 1), [_pm([bl_pub[k]["O2"]["mean"], bl_pub[k]["O2"]["err"]], 4)
                                                     for k in sorted(bl_pub)],
                             _f([bl_pub[k]["published_O2"] for k in sorted(bl_pub)], 4),
                             _f([bl_pub[k].get("z_public_rule_minus_prediction") for k in sorted(bl_pub)], 2)),
                          {"points": {str(k): r_ for k, r_ in bl_pub.items()}}, hard=False, grade="NUMERICAL"))
    fss_groups = defaultdict(list)
    for (label, k0bl), chs in sorted(t3.items()):
        if label == "bl_fss":
            for c in chs:
                fss_groups[(k0bl, c["target"])].append(c)
    if fss_groups:
        k0f = sorted(fss_groups)[0][0]
        rows = []
        for (k0bl, tgt), chs in sorted(fss_groups.items()):
            pt = t3_point(chs)
            rows.append({"N3": tgt, "O2": [pt["O2"]["mean"], pt["O2"]["err"]], "starts_agree": pt["starts_agree"],
                         "thermalisation_first_quarter_minus_production_mean_by_start":
                             pt["thermalisation_first_quarter_minus_production_mean_by_start"],
                         "O2_by_start": pt["O2_by_start"], "drift_z": pt["drift_z"],
                         "sweeps_per_chain": pt["sweeps_per_chain"], "therm_sweeps": pt["therm_sweeps"],
                         "tau_int_sweeps": pt["tau_int_sweeps_per_chain"], "source": "finite-size chains"})
        if k0f in bl_curve:
            c = bl_curve[k0f]
            rows.append({"N3": tgt3_curve, "O2": [c["O2"]["mean"], c["O2"]["err"]], "starts_agree": c["starts_agree"],
                         "thermalisation_first_quarter_minus_production_mean_by_start":
                             c["thermalisation_first_quarter_minus_production_mean_by_start"],
                         "O2_by_start": c["O2_by_start"], "drift_z": c["drift_z"],
                         "sweeps_per_chain": c["sweeps_per_chain"], "therm_sweeps": c["therm_sweeps"],
                         "tau_int_sweeps": c["tau_int_sweeps_per_chain"], "source": "curve chains"})
        rows.sort(key=lambda q: q["N3"])
        pub = bl_published(k0f)
        Npub = LIT["BL_arXiv:2208.12718"]["N3"]
        fit = None
        ok_rows = [q for q in rows if q["O2"][1] is not None]
        if len(ok_rows) >= 3 and len(ok_rows) == len(rows):
            x = np.array([1.0 / q["N3"] for q in ok_rows])
            y = np.array([q["O2"][0] for q in ok_rows])
            e = np.array([q["O2"][1] for q in ok_rows])
            A = np.vstack([np.ones(len(x)), x]).T / e[:, None]
            cov = np.linalg.inv(A.T @ A)
            coef = cov @ (A.T @ (y / e))
            chi2 = float(np.sum(((coef[0] + coef[1] * x - y) / e) ** 2))
            g = np.array([1.0, 1.0 / Npub])
            val = float(g @ coef)
            verr = float(math.sqrt(g @ cov @ g))
            dof = len(x) - 2
            fit = {"model": "O2(N3) = a + c / N3", "a_infinite_volume": float(coef[0]),
                   "a_err": float(math.sqrt(cov[0, 0])), "c": float(coef[1]), "c_err": float(math.sqrt(cov[1, 1])),
                   "chi2": chi2, "dof": dof, "p_value": (chi2_sf(chi2, dof) if dof > 0 else None),
                   "O2_extrapolated_to_published_volume": [val, verr], "published_volume": Npub,
                   "published_O2": pub, "z_extrapolated_minus_published": (val - pub) / verr,
                   "relative_difference": (val - pub) / pub}
        S["BL_fss"] = {"k0_BL": k0f, "rows": rows, "fit": fit, "published_O2": pub}
        ok_fss = None if fit is None else bool(abs(fit["z_extrapolated_minus_published"]) < 3.0 and
                                                (fit["p_value"] is None or fit["p_value"] > 0.01))
        checks.append(rec("gate_iv_BL_finite_size_extrapolation_agrees_with_published_curve", ok_fss,
                          "T = 3, k0(BL) = %.1f: O2 at N3 = %s is %s; fit O2 = a + c/N3: %s; extrapolated to the "
                          "published volume N3 = %d: %s against the published %.4f (criterion: |z| < 3 and fit "
                          "p > 0.01; not evaluated if an error is undetermined or a point is not converged)"
                          % (k0f, [q["N3"] for q in rows], [_pm(q["O2"], 4) for q in rows],
                             "not fitted" if fit is None else "a = %s, c = %s, chi2 = %.2f / %d dof"
                             % (_pm([fit["a_infinite_volume"], fit["a_err"]], 4), _pm([fit["c"], fit["c_err"]], 1),
                                fit["chi2"], fit["dof"]), Npub,
                             "n/a" if fit is None else "%s (z = %+.1f)" % (
                                 _pm(fit["O2_extrapolated_to_published_volume"], 4),
                                 fit["z_extrapolated_minus_published"]), pub),
                          S["BL_fss"], hard=False, grade="NUMERICAL"))
    brk = {}
    for (label, k0bl), chs in sorted(t3.items()):
        if label != "bl_bracket":
            continue
        row = {"k0_BL": k0bl, "k0_uniform": chs[0]["k0"], "N3": chs[0]["target"],
               "sweeps": int(len(chs[0]["o2"]) * chs[0]["every"]), "therm_sweeps": chs[0]["therm_sweeps"]}
        for c in chs:
            o = np.asarray(c["o2"], dtype=float)
            q4 = [float(x.mean()) for x in np.array_split(o, 4)]
            row[c["start"]] = {"O2_quarters": q4, "O2_last_quarter": q4[-1], "seed": c["seed"],
                               "relaxation_during_thermalisation": c["relaxation_O2_during_thermalisation"],
                               "phase_at_end": "extended" if q4[-1] > O2_PHASE_THRESHOLD else "degenerate"}
        brk[k0bl] = row
    if brk:
        ks_b = sorted(brk)
        both = [k for k in ks_b if "low" in brk[k] and "high" in brk[k]]
        ext = [k for k in both if brk[k]["low"]["phase_at_end"] == "extended" and
               brk[k]["high"]["phase_at_end"] == "extended"]
        deg = [k for k in both if brk[k]["low"]["phase_at_end"] == "degenerate" and
               brk[k]["high"]["phase_at_end"] == "degenerate"]
        coex = [k for k in both if brk[k]["low"]["phase_at_end"] == "extended" and
                brk[k]["high"]["phase_at_end"] == "degenerate"]
        lo_b = max(ext) if ext else None
        hi_b = min(deg) if deg else None
        pubk = LIT["BL_arXiv:2208.12718"]["jump_of_polyline_at"]
        ok_br = None if (lo_b is None or hi_b is None) else bool(lo_b < pubk < hi_b)
        S["BL_bracket"] = {"N3": brk[ks_b[0]]["N3"], "T": 3, "k0_BL_scanned": ks_b, "extended_from_both_starts": ext,
                           "degenerate_from_both_starts": deg, "two_phases_survive_the_run": coex,
                           "bracket_k0_BL_convention": [lo_b, hi_b],
                           "bracket_k0_uniform_measure": [None if lo_b is None else lo_b - LN2,
                                                          None if hi_b is None else hi_b - LN2],
                           "published_jump_k0_BL": pubk, "published_jump_minus_ln2": pubk - LN2,
                           "sweeps_per_chain": brk[ks_b[0]]["sweeps"]}
        checks.append(rec("gate_iv_BL_T3_transition_bracket_contains_shifted_published_value", ok_br,
                          "T = 3, N3 = %d, two-sided starts, %d sweeps per chain; phase at the end of the run (O2 "
                          "above / below %.1f): extended from both starts at k0(BL) = %s, degenerate from both at %s, "
                          "both phases survive at %s; bracket of the transition (%s, %s) in the BL convention = "
                          "(%s, %s) in the uniform measure; published jump at %.3f (uniform: %.3f)"
                          % (brk[ks_b[0]]["N3"], brk[ks_b[0]]["sweeps"], O2_PHASE_THRESHOLD, ext, deg, coex,
                             _f(lo_b, 2), _f(hi_b, 2), _f(None if lo_b is None else lo_b - LN2, 3),
                             _f(None if hi_b is None else hi_b - LN2, 3), pubk, pubk - LN2),
                          {"per_k0": {str(k): brk[k] for k in ks_b}, "summary": S["BL_bracket"]},
                          hard=False, grade="NUMERICAL"))
    # ---- face-value finding
    if trans or brk:
        lab_windows = [{"T": x["T"], "N3": x["N3"], "window": x["window_over_all_chains"]}
                       for x in S.get("transition", {}).get("location_per_T", [])]
        if "BL_bracket" in S:
            lab_windows.append({"T": 3, "N3": S["BL_bracket"]["N3"],
                                "window": S["BL_bracket"]["bracket_k0_uniform_measure"]})
        pubs = {"AJL_T64": LIT["AJL_hep-th/0011276"]["k0c"], "BL_T3": LIT["BL_arXiv:2208.12718"]["k0c"]}
        hit = any(w["window"] and None not in w["window"] and w["window"][0] <= p <= w["window"][1]
                  for w in lab_windows for p in pubs.values())
        S["face_value"] = {"lab_windows_uniform_measure": lab_windows, "published_k0c": pubs}
        checks.append(rec("finding_published_k0c_values_reproduced_at_face_value", hit,
                          "transition windows of this lab in the uniform measure: %s; published k0c: 6.64 (AJL, "
                          "T = 64), 6.24 (BL, T = 3).  passed = a published value lies inside a lab window WITHOUT "
                          "any convention shift" % ["T=%d, N3=%d: %s" % (w["T"], w["N3"], _f(w["window"], 3))
                                                    for w in lab_windows], S["face_value"], hard=False,
                          grade="REFUTED_OR_OBSTRUCTION"))
    # ------------------------------------------------ pseudo-critical line
    line = defaultdict(lambda: defaultdict(list))
    for row in k3c_rows:
        line[(row["line"], row["N3"], row["T"])][round(row["k0"], 6)].append(row["k3c_est"])
    line_out, mono, n_lines = {}, True, 0
    for key, by in sorted(line.items()):
        pts = sorted((k0, float(np.mean(vv))) for k0, vv in by.items())
        line_out["%s,N3=%d,T=%d" % key] = pts
        if len(pts) >= 3:
            n_lines += 1
            mono &= all(b[1] > a[1] for a, b in zip(pts[:-1], pts[1:]))
    checks.append(rec("gate_iv_pseudo_critical_line_k3c_of_k0", (mono if n_lines else None),
                      "k3c(k0) = k3 + 2 eps (<N3> - N3_target) is strictly increasing in k0 on every line with at "
                      "least 3 couplings (%d lines: scan directions, AJL points, T = 3 curve; chain averages): %s"
                      % (n_lines, mono), {"k3c_estimates": line_out}, hard=True, grade="NUMERICAL"))
    S["k3c_lines"] = line_out
    return checks, S


# ----------------------------------------------------------------------------
# Claims registry (generated from the numbers of THIS run)
# ----------------------------------------------------------------------------
DIMENSION_INPUTS = [
    "D = 4 enters nowhere.  The model is 2+1 dimensional CDT BY CONSTRUCTION: tetrahedral building blocks, topology "
    "S^2 x S^1, an imposed foliation into T labelled spatial slices with periodic time.  These three items are "
    "inputs, not outputs; nothing in this part selects a dimension, and nothing here bears on 3+1 dimensions.",
    "The Monte Carlo weight exp(k0 N0 - k3 N3 - eps (N3 - N3_target)^2)/|Aut| contains no dimension and no target "
    "geometry.  The following choices of the DRIVER do:",
    "(1) number of slices T = smallest even integer >= N3^(1/3) (at least 8): the box grows as if the time extent "
    "scaled like N3^(1/3), i.e. as for Hausdorff dimension 3.  Tested at one volume only (check "
    "gate_thermalisation_T_independence_*; its outcome is stated in the last entry of this list).",
    "(2) production chains start from a single lump with the cos^2 (S^3) profile, width T/8 (narrow) or T/2.5 "
    "(wide); the scan 'up' chains and the AJL chains use the same kind of seed (width T/6, T/8, T/2.5).  Tested "
    "against chains grown from the minimal configuration with no lump put in (check "
    "gate_thermalisation_unseeded_start_agrees_with_seeded) and narrow against wide.",
    "(3) measurement ranges: dual-graph ball radius up to 6 N3^(1/3) + 3T, diffusion time up to 2.5 N3^(2/3) "
    "(ranges only; they do not enter any fit model).",
    "(4) analysis models: cos^2 (the S^3 profile) and cos^3 are two of the four candidate shapes, next to a "
    "Gaussian and a flat-plus-stalk box; the finite-size fits use the fixed exponents d = 2, 3, 4 side by side and "
    "a collapse scan over d in [1.5, 6]; the T test compares lumps at equal blob volume (no dimension assumed) and "
    "lists widths normalised by blob_volume^(1/d) for d = 2, 3, 4 side by side for information.  No analysis step "
    "prefers one of them.",
    "(5) the T = 3 runs copy the time extent of arXiv:2208.12718; the comparison with hep-th/0011276 is made at "
    "the T given by rule (1) (T = 16 at N3 = 4000 in production) instead of their T = 64.",
]


def t_control_sentence(S):
    """Outcome of the enlarged-T control in words, from the numbers of the run."""
    tt = S.get("T_test")
    if not tt:
        return "the enlarged-T control was not run in this mode"
    z = tt.get("z_width_vs_reference_sequence_at_equal_blob_volume")
    if z is None:
        return ("the enlarged-T control (N3 = %d, T = %d against T = %d) could not be judged because an error is "
                "not determined" % (tt["N3"], tt["T_enlarged"], tt["T_reference"]))
    txt = ("at N3 = %d the lump measured at T = %d instead of T = %d has rms width %s against %s interpolated at "
           "equal blob volume between the main volumes N3 = %s, z = %+.1f"
           % (tt["N3"], tt["T_enlarged"], tt["T_reference"], _pm(tt["rms_width_enlarged"], 3),
              _f(tt["reference_sequence_width_at_equal_blob_volume"], 3),
              tt["reference_sequence_neighbours_N3"], z))
    if abs(z) < 3.0:
        return txt + ": no T dependence is resolved at that one volume"
    return txt + ": the measured lump DEPENDS on T (peak %s against %s at the reference T)" % (
        _pm(tt["peak_enlarged"], 1), _pm(tt["peak_reference"], 1))


def build_dimension_inputs(S, checks):
    ck = {c["name"]: c for c in checks}
    out = list(DIMENSION_INPUTS)
    res = ["RESULTS OF THE CONTROLS IN THIS RUN.  For (1): " + t_control_sentence(S) + "."]
    for name, label in (("gate_thermalisation_narrow_vs_wide_seed", "narrow against wide seeds"),
                        ("gate_thermalisation_unseeded_start_agrees_with_seeded", "unseeded against seeded chains")):
        if name in ck:
            res.append("For (2), %s: %s." % (label, {True: "agree within 3 sigma", False: "DISAGREE",
                                                     None: "not judged (an error is not determined)"}[
                ck[name]["passed"]]))
    out.append("  ".join(res))
    return out


def build_claims(S, checks, cfg, mode):
    ck = {c["name"]: c for c in checks}

    def det(name):
        return ck[name]["detail"] if name in ck else "(check %s not present in this mode)" % name

    def names(prefix):
        return [c["name"] for c in checks if c["name"].startswith(prefix)]

    def dat(name):
        return ck[name]["data"] if name in ck and ck[name].get("data") is not None else None

    def verdict(name):
        if name not in ck:
            return "not run in this mode"
        return {True: "agree (check passed)", False: "DISAGREE (check failed)",
                None: "could not be judged (errors not determined at some volume)"}[ck[name]["passed"]]

    claims = []
    ajl_shift = S.get("AJL", {}).get("mean_shift")

    def add(cid, statement, grade, scope, evidence, keys):
        claims.append({"id": cid, "statement": statement, "grade": grade, "scope": scope, "evidence": evidence,
                       "receipt_keys": [k for k in keys if k in ck]})

    # ------------------------------------------------------------- B3-1
    add("B3-1a",
        "Detailed balance.  The proposal scheme of the engine (move kinds (2,6)/(6,2), (4,4), (2,3)/(3,2) with the "
        "selection rules and Metropolis-Hastings ratios stated in the docstring) satisfies detailed balance with "
        "respect to w(T) = exp(k0 N0 - k3 N3 - eps (N3 - N3_target)^2)/|Aut(T)| on combinatorial causal "
        "triangulations of S^2 x S^1.  Hence the chain is stationary for w restricted to the move-connected "
        "component of the product triangulation it starts from.  This says nothing about ergodicity (B3-1d) nor "
        "about the C implementation (B3-1c).",
        "THEOREM",
        "abstract proposal scheme; any T >= 3 and any volume; proof in the docstring section DETAILED BALANCE, "
        "including the bijections between move locations and inverse-move locations",
        "Proof in the docstring.  Its exact integer form n(A->B)|Aut B| = n(B->A)|Aut A| was additionally checked "
        "on finite sets: %s class pairs of %s move-reachable classes (all with trivial automorphism group), %s "
        "neighbour pairs of chain-sampled states, and all %s neighbour classes of %s constructed states with "
        "|Aut| = %s; violations: %s."
        % ((lambda d: (d["class_pairs"], d["classes"]) if d else ("n/a", "n/a"))(
            dat("gate_iii_detailed_balance_integer_identity_move_reachable_classes")) +
           ((lambda d: sum(d["pairs_checked_by_kind"].values()) if d else "n/a")(
               dat("gate_iii_detailed_balance_integer_identity_chain_sampled_states")),) +
           (lambda d: (sum(sum(x["pairs_by_kind"].values()) for x in d["states"]), len(d["states"]),
                       [x["aut_order_A"] for x in d["states"]]) if d else ("n/a", "n/a", "n/a"))(
               dat("gate_iii_detailed_balance_integer_identity_states_with_nontrivial_automorphisms")) +
           (sum((dat(n) or {}).get("violations", 0) for n in (
               "gate_iii_detailed_balance_integer_identity_move_reachable_classes",
               "gate_iii_detailed_balance_integer_identity_chain_sampled_states")) +
            sum(x["violations"] for x in (dat(
                "gate_iii_detailed_balance_integer_identity_states_with_nontrivial_automorphisms") or
                {"states": []})["states"]),)),
        names("gate_iii_detailed_balance_integer_identity"))
    tabs = S.get("count_tables", {})
    add("B3-1b",
        "Exact census of small sandwiches (move-free enumeration from the definition of the ensemble).  The number "
        "of simplicial-manifold fillings between two FIXED labelled tetrahedron boundaries with m (2,2)-tetrahedra "
        "is F(4,4;m) = 576, 2304, 5208, 9216, 12096, 9984, 3888 for m = 4..10 and zero otherwise (43272 in total; "
        "in general m <= (nL-1)(nU-1)+1).  Under (2,3)/(3,2) flips they form exactly two components of 21636 fillings "
        "each, which are the two relative-orientation sectors and are exchanged by a reflection; so the shift moves "
        "are ergodic on the complete minimal sandwich within a sector, and the per-sector counts are 288, 1152, "
        "2604, 4608, 6048, 4992, 1944.  The value 2592 at m = 6 quoted by the first version of this lab is an "
        "artefact of capping the search at m <= 6 (12 fillings per sector are reachable only through m = 7).  "
        "Further tables computed in this run: " +
        "; ".join("%s(m=4..%d) = %s" % (k.replace("F_", "F(").replace("_", ",") + ")", max(v), list(v.values()))
                  for k, v in sorted(tabs.items()) if k != "F_4_4") + ".",
        "THEOREM",
        "one sandwich between two fixed labelled slices with 4 to 6 vertices; exhaustive computer enumeration, "
        "exact integers; completeness of the search and the bound on m are proved in the docstring section EXACT "
        "CENSUS; F(4,4) is complete, the other tables are complete up to the stated m only",
        "All numbers are recomputed in every run (hard checks; verdicts in this run: %s).  The tables equal the "
        "values obtained independently by the verifier of this lab; the four choices of the first apex give equal "
        "counts; the identity #time-like edges = nL + nU - 2 + m holds on every filling; the orientation sign is "
        "constant on each flip component and opposite between them; the breadth-first search by the reference "
        "moves of this lab reaches exactly the flip component of the product filling (caps m <= %s; number of "
        "m = 6 fillings reached per cap: %s)."
        % ({n.replace("gate_census_", ""): ck[n]["passed"] for n in names("gate_census_")},
           (lambda d: sorted(int(k) for k in d["by_cap"]) if d else "n/a")(
               dat("gate_census_reference_move_BFS_equals_move_free_component")),
           (lambda d: {int(k): v["bfs_m_histogram"].get(6) for k, v in d["by_cap"].items()} if d else "n/a")(
               dat("gate_census_reference_move_BFS_equals_move_free_component"))),
        names("gate_census_"))
    add("B3-1c",
        "The C core implements the proposal scheme of B3-1a: at every selection tested its move equals an "
        "independently coded set-based reference whose legality rules agree with a full manifold audit; every "
        "forced move followed by its inverse restores the labelled complex; every audited production state is a "
        "simplicial manifold with the right invariants.",
        "NUMERICAL",
        "finite samples of states at T = 3 and T = 5 (N3 about 50-500) for the kernel and round-trip tests; all "
        "audited states of all production chains for the invariants; exact checks on finite sets, not a proof for "
        "all triangulations",
        "%s selections on %s states: %s mismatches between the C core and the reference (the reference rules "
        "agreed with the full manifold audit on every candidate); %s move/inverse round trips: %s failures; %s "
        "core audits and %s independent Python audits of production states: %s failures."
        % ((lambda d: (d["selections_tested"], d["states"], d["mismatches"]) if d else ("n/a",) * 3)(
            dat("gate_iii_kernel_C_core_equals_independent_reference_at_every_selection")) +
           (lambda d: (sum(d["round_trips"].values()), d["failures"]) if d else ("n/a",) * 2)(
               dat("gate_ii_move_then_inverse_restores_labelled_complex")) +
           (lambda d: (d["core_audits"], d["independent_python_audits"], d["core_audit_failures"])
            if d else ("n/a",) * 3)(dat("gate_i_topological_invariants_all_runs"))),
        ["gate_iii_kernel_C_core_equals_independent_reference_at_every_selection",
         "gate_ii_move_then_inverse_restores_labelled_complex", "gate_i_topological_invariants_all_runs"])
    add("B3-1d",
        "OPEN: ergodicity of the five moves on the full ensemble of combinatorial causal triangulations of "
        "S^2 x S^1 (for every T and volume).  It is neither proved here nor, to our knowledge, in the literature "
        "(AJL state that they are 'confident' of it).  What IS established is finite: ergodicity of the shift "
        "moves on the complete minimal sandwich (B3-1b), and agreement of the all-moves chain with exact laws "
        "built without any move for T = 3, N0 <= %d, m <= %d (B3-2), which would fail if a macrostate in that "
        "range were unreachable." % (cfg["validation"]["n0cap"], cfg["validation"]["mcut"]),
        "OPEN", "all T >= 3, all volumes", "no proof; finite evidence only, see B3-1b and B3-2", [])
    # ------------------------------------------------------------- B3-2
    ex_names = names("gate_iii_exact_shift_ensemble_uncapped") + names("gate_iii_exact_all_moves") + \
        names("gate_iii_exact_class_ensemble") + ["gate_iii_proposal_mix_independence"]
    add("B3-2",
        "The C core's visit statistics agree with exact stationary laws of the uniform labelled measure "
        "exp(k0 N0 - k3 N3)/|Aut|: (a) with frozen slices and NO cap on N3, the joint law of the three "
        "per-sandwich (2,2) counts against the complete census; (b) with ALL FIVE moves active at T = 3, "
        "N0 <= %d, the law of (slice sizes, per-sandwich (2,2) counts) built from the move-free census and the "
        "automorphism orders 24, 12, 48, 4 of the slice triangulations, conditional on m_t <= %d; (c) with "
        "add/del/flip only, the law over the isomorphism classes that are move-reachable under the caps; (d) "
        "expectation values do not depend on the proposal mix.  In (b) the measure of the public 3d-cdt rule is "
        "rejected." % (cfg["validation"]["n0cap"], cfg["validation"]["mcut"]),
        "NUMERICAL",
        "T = 3, N3 <= about 60 for (a)-(c); N3 = %d, T = 6 for (d); finite Monte Carlo samples with stated "
        "p-values; laws (a), (b) come from the move-free enumeration, law (c) from a breadth-first search by the "
        "reference moves (reachable set only)" % cfg["validation"]["mix_target"],
        "(a) Pearson chi2 p-values %s for three proposal mixes (%s samples each, complete census of 343 "
        "macrostates, no sample outside it); (b) %s; (c) chi2 p-values %s over the move-reachable classes; (d) %s."
        % ([round(dat(n)["comparison"]["p_value"], 3) for n in names("gate_iii_exact_shift_ensemble_uncapped")
            if dat(n)],
           cfg["validation"]["shift_samples"],
           " ".join(det(n) for n in names("gate_iii_exact_all_moves")) or "not evaluated",
           [round(dat(n)["p_value"], 3) for n in names("gate_iii_exact_class_ensemble") if dat(n)],
           det("gate_iii_proposal_mix_independence")), ex_names)
    # ------------------------------------------------------------- B3-3 / B3-4 (conventions)
    br = S.get("BL_bracket")
    loc = S.get("transition", {}).get("location_per_T", [])
    loc_txt = "; ".join("T = %d, N3 = %d: k0 in %s (up-chain mean %s, down-chain mean %s)"
                        % (x["T"], x["N3"], _f(x["window_over_all_chains"], 2), _f(x["mean_up_chains"], 2),
                           _f(x["mean_down_chains"], 2)) for x in loc) or "not evaluated in this mode"
    if br:
        add("B3-3a",
            "At T = 3 the transition of this engine (uniform labelled measure) is bracketed in k0 in (%s, %s) at "
            "N3 = %d: below the bracket chains started in the degenerate phase relax to the extended phase, above "
            "it chains started in the extended phase decay, inside it both phases survive runs of %d sweeps "
            "(k0 = %s).  Converted with the derived shift ln 2 this is k0(BL) in (%s, %s); the published jump of "
            "Brunekreef-Loll (arXiv:2208.12718, T = 3, N3 = 64k) at 6.245 %s."
            % (_f(br["bracket_k0_uniform_measure"][0], 3), _f(br["bracket_k0_uniform_measure"][1], 3), br["N3"],
               br["sweeps_per_chain"], _f([k - LN2 for k in br["two_phases_survive_the_run"]], 3),
               _f(br["bracket_k0_BL_convention"][0], 2), _f(br["bracket_k0_BL_convention"][1], 2),
               {True: "lies inside", False: "lies OUTSIDE", None: "could not be bracketed"}[
                   ck["gate_iv_BL_T3_transition_bracket_contains_shifted_published_value"]["passed"]]),
            "NUMERICAL",
            "T = 3, N3 = %d, one chain per start and coupling, k0(BL) grid %s; a bracket from the end state of "
            "finite runs, not an equilibrium determination of k0c; N3 differs from the published 64k"
            % (br["N3"], br["k0_BL_scanned"]),
            det("gate_iv_BL_T3_transition_bracket_contains_shifted_published_value"),
            ["gate_iv_BL_T3_transition_bracket_contains_shifted_published_value"])
    add("B3-3b",
        "The published transition couplings k0c = 6.64 (AJL hep-th/0011276, T = 64) and 6.24 (Brunekreef-Loll "
        "arXiv:2208.12718, T = 3) are NOT reproduced at face value by an engine that samples the uniform labelled "
        "measure.  The bare value of k0c depends on the measure convention AND on the time extent T.  Here, with "
        "the estimator 'k0 at which <N22/N3> falls to half of its value at k0 = 4.6': %s%s.  For BL the mismatch "
        "is explained by the acceptance rule of their public code (B3-4); for AJL the cause is not known (B3-5, "
        "B3-12)." % (loc_txt, ("; T = 3 bracket (end state of two-sided runs): k0 in (%s, %s)"
                               % (_f(br["bracket_k0_uniform_measure"][0], 3), _f(br["bracket_k0_uniform_measure"][1], 3))
                               if br else "")),
        "REFUTED_OR_OBSTRUCTION",
        "refuted: 'the published numbers 6.64 / 6.24 are properties of the model that any correct engine reproduces "
        "without stating the measure convention'.  Lab windows hold only for the stated T, N3 and estimator; they "
        "are not infinite-volume critical couplings",
        det("finding_published_k0c_values_reproduced_at_face_value"),
        ["finding_published_k0c_values_reproduced_at_face_value"] + names("m4_transition_scan"))
    add("B3-4a",
        "Stationary measure of the public-code vertex rule.  A chain that proposes the (2,6) move at a uniformly "
        "chosen (3,1)-tetrahedron and the (6,2) move at a uniformly chosen vertex, and accepts them with "
        "N31/(N31+2) exp(k0 - 4 k3) and N31/(N31-2) exp(-k0 + 4 k3), is in detailed balance with "
        "w(T) x prod_{j=4T+1}^{N0} j/(2j - 4T), not with the uniform labelled weight w.  In terms of couplings: "
        "k0(that rule) = k0(uniform) + ln 2 + ln(1 - 2T/N0) = k0(uniform) + ln 2 - 2T/N0 - O((T/N0)^2).",
        "THEOREM",
        "the stated rule, any T >= 3 (N31 = 2 N0 - 4T); derivation in the docstring section CONVENTIONS.  That the "
        "public 3d-cdt code uses this rule is LITERATURE (B3-4c), not part of the theorem",
        "Derivation in the docstring; verified numerically with the rule built into the C core: " +
        det("gate_iv_public_code_rule_samples_derived_measure_N0_le_%d" % cfg["validation"]["n0cap"]),
        names("gate_iv_public_code_rule_samples_derived_measure"))
    bl = S.get("BL")
    if bl:
        rr = [abs(bl["relative_residual"][str(k)]) for k in bl["k0_BL"]]
        add("B3-4b",
            "With the parameter-free shift k0(here) = k0(BL) - ln 2 the uniform-measure engine reproduces the "
            "published T = 3 order-parameter curve <N22/N31>(k0) of arXiv:2208.12718 (vector data of their Fig. 3) "
            "at k0(BL) = %s to within %.2f%% (largest relative residual; residuals in units of the Monte Carlo "
            "error: %s).  Inverting the published curve gives an implied shift of %s on average (range %s), "
            "against ln 2 = 0.693.  Without the shift the same comparison fails by %s in O2.%s"
            % (_f(bl["k0_BL"], 0), 100 * max(rr), _f([bl["residual_in_sigma"][str(k)] for k in bl["k0_BL"]], 1),
               _f(bl["implied_shift_mean"], 3), _f(bl["implied_shift_range"], 3),
               (_f([abs(x) for x in ck["gate_iv_BL_comparison_without_shift_is_rejected"]["data"][
                   "unshifted_residual"].values()], 2)
                if "gate_iv_BL_comparison_without_shift_is_rejected" in ck else "n/a"),
               (("  The core with the public-code rule built in, run directly at k0(BL), agrees with the shifted "
                 "uniform engine (z = %s)." % _f([x["z_vs_shifted_uniform_engine"]
                                                for x in S["BL_public_rule"].values()], 1))
                if S.get("BL_public_rule") else "") +
               (("  The residual is volume dependent: at k0(BL) = %.1f, O2 = %s at N3 = %s; a fit a + c/N3 "
                 "extrapolates to %s at the published volume N3 = %d (published %.4f, z = %+.1f)."
                 % (S["BL_fss"]["k0_BL"], [_pm(q["O2"], 4) for q in S["BL_fss"]["rows"]],
                    [q["N3"] for q in S["BL_fss"]["rows"]],
                    _pm(S["BL_fss"]["fit"]["O2_extrapolated_to_published_volume"], 4),
                    S["BL_fss"]["fit"]["published_volume"], S["BL_fss"]["fit"]["published_O2"],
                    S["BL_fss"]["fit"]["z_extrapolated_minus_published"]))
                if (S.get("BL_fss") and S["BL_fss"]["fit"]) else "")),
            "NUMERICAL",
            "T = 3, N3 = %d (published: N3 = 64k, volume fixing on N31, no error bars), %s chains per coupling, "
            "half approaching from above and half from below; tau_int of O2 between %.0f and %.0f sweeps; the "
            "transition region k0(BL) > 5 is covered only by the bracket of B3-3a; the comparison is not made at "
            "the published volume" % (bl["N3"], sorted(set(bl["chains_per_coupling"].values())),
                                      min(bl["tau_int_sweeps"].values()), max(bl["tau_int_sweeps"].values())),
            "O2 of this lab %s against published %s at k0(BL) = %s; the two approach directions agree at every "
            "coupling: %s (z between them: %s); hard check (3 sigma + 1 per cent): %s; public-rule engine: %s."
            % ({k: _pm(v, 4) for k, v in bl["O2"].items()}, {k: round(v, 4) for k, v in bl["published"].items()},
               _f(bl["k0_BL"], 0), all(bl["starts_agree"].values()),
               {k: (None if v is None else round(v, 1)) for k, v in bl["z_between_starts"].items()},
               ck["gate_iv_BL_T3_order_parameter_curve_with_ln2_shift"]["passed"],
               ({k: _pm(x["O2"], 4) for k, x in S["BL_public_rule"].items()} if S.get("BL_public_rule")
                else "not run")),
            ["gate_iv_BL_T3_order_parameter_curve_with_ln2_shift", "gate_iv_BL_comparison_without_shift_is_rejected",
             "gate_iv_BL_public_rule_engine_equals_shifted_uniform_engine",
             "gate_iv_BL_finite_size_extrapolation_agrees_with_published_curve"])
    add("B3-4c",
        "The public 3d-cdt code that accompanies arXiv:2208.12718 / 2310.16744 (github JorenB/3d-cdt, "
        "simulation.cpp) uses 'double rg = n31 / (n31 + 2.0);' in moveAdd and 'double rg = n31/(n31-2.0);' in "
        "moveDelete, with the vertex drawn uniformly from all vertices; the file is unchanged since June 2022.  "
        "Fig. 3 of arXiv:2208.12718 is a vector graphic whose data polyline gives <O2> = 2.2104, 1.9635, 1.7301, "
        "1.5012, 1.2681, 1.0214, 0.7464, 0.3879 at k0 = -1..6, 0.2615 at 6.2 and a jump at 6.245; the text quotes "
        "k0c about 6.24 at t_tot = 3, N3 = 64,000, simplicial manifolds, volume fixing on N31.",
        "LITERATURE",
        "quoted, not recomputed: source lines read byte-exact by the verifier of this lab (the two rg lines were "
        "returned verbatim again during the repair); polyline and axis calibration extracted by the verifier from "
        "the ar5iv rendering; embedded in this file as BL_SVG_POINTS",
        "LIT['BL_arXiv:2208.12718'] in the receipt", [])
    aj = S.get("AJL")
    if aj:
        add("B3-5",
            "The AJL order-parameter curve tau(k0) = <N22/N3> (Fig. 7 of hep-th/0011276, T = 64, N3 = 16k, four "
            "digitised points at k0 = 5.0, 5.5, 6.0, 6.25) coincides in shape with the curve of this engine at "
            "T = %d, N3 = %d after ONE constant shift: pointwise shifts %s, mean %s, sample sd %s.  The shift is an "
            "unexplained fitted number: a measure-convention origin is plausible (the two PUBLISHED curves, AJL at "
            "T = 64 and Brunekreef-Loll at T = 3, are themselves offset from each other by %s in k0 at equal "
            "N22/N3, i.e. published couplings are not on one common scale) but is not shown; nothing in the AJL "
            "paper fixes it, their code is not public.  ln 3 = 1.099 is %s away and is not supported."
            % (aj["T"], aj["N3"], _f([q["shift"] for q in aj["pointwise"]], 3), _f(aj["mean_shift"], 3),
               _f(aj["sd_of_pointwise_shifts"], 3),
               _f(aj["k0_AJL_minus_k0_BL_at_equal_tau_from_the_two_published_curves"], 2),
               _f(None if aj["mean_shift"] is None else abs(aj["mean_shift_minus_ln3"]), 3)),
            "NUMERICAL",
            "four digitised points (read error about 0.003 in tau) against the lab curve at a different T and N3; "
            "T, N systematics of order 0.05 in k0 are not controlled; a one-parameter match of four points",
            det("gate_iv_AJL_tau_curve_matches_after_one_constant_shift"),
            ["gate_iv_AJL_tau_curve_matches_after_one_constant_shift"])
    # ------------------------------------------------------------- B3-6 .. B3-10 (physics)
    pr = S.get("profiles", {})
    vols = sorted(pr)
    if vols:
        flagged = [t for t in vols if pr[t]["not_thermalised"]]
        add("B3-6",
            "Below the transition (k0 = %.1f, uniform measure) the engine has an extended phase: one lump plus a "
            "stalk.  Per volume N3 = %s (T = %s): stalk level %s triangles per slice (NOT at the cutoff of 4), "
            "holding %s of N31; peak/stalk = %s; rms width of the lump %s slices.  A flat-plus-stalk profile is "
            "rejected (deltaAIC %s).  Above the transition N22/N3 collapses and neighbouring slices decouple "
            "(B3-10 data).  Controls: narrow- versus wide-seeded chains %s; chains grown without any seed %s; "
            "enlarged T: %s.  k3c(k0) increases monotonically.  Integrated "
            "autocorrelation time of the rms width: %s sweeps; chains are %s tau_int long.  Volumes flagged as "
            "undersampled or not thermalised (reasons in the receipt): %s%s."
            % (K0_MAIN, vols, [pr[t]["T"] for t in vols], [_pm(pr[t]["stalk"], 1) for t in vols],
               [_pm(pr[t]["stalk_volume_share"], 2) for t in vols], [_pm(pr[t]["peak_over_stalk"], 1) for t in vols],
               [_pm(pr[t]["rms_width"], 2) for t in vols],
               _f([pr[t]["deltaAIC_flat_plus_stalk_minus_best"] for t in vols], 0),
               verdict("gate_thermalisation_narrow_vs_wide_seed"),
               verdict("gate_thermalisation_unseeded_start_agrees_with_seeded"),
               t_control_sentence(S),
               _f([pr[t]["tau_int_rms_width_sweeps"] for t in vols], 0),
               _f([pr[t]["chain_length_over_tau_int"] for t in vols], 0), flagged or "none",
               "".join("; at N3 = %d narrow and wide seeds disagree and must be read separately: rms width %s / %s, "
                       "peak %s / %s" % (t, _pm(pr[t]["seeds_disagree"]["rms_width_narrow"], 2),
                                         _pm(pr[t]["seeds_disagree"]["rms_width_wide"], 2),
                                         _pm(pr[t]["seeds_disagree"]["peak_narrow"], 1),
                                         _pm(pr[t]["seeds_disagree"]["peak_wide"], 1))
                       for t in vols if pr[t].get("seeds_disagree"))),
            "NUMERICAL",
            "k0 = %.1f only, N3 = %s, T = %s, 8 independent chains per volume in production mode; errors from "
            "independent blocks of at least 20 tau_int; N3 >= 8k is not attempted (cannot be equilibrated in the "
            "budget)" % (K0_MAIN, vols, [pr[t]["T"] for t in vols]),
            "Phase criteria (hard check): %s.  z-values of the controls: narrow-wide rms width %s; unseeded-seeded "
            "rms width %s; enlarged T against the reference sequence at equal blob volume: %s.  Ratio of the "
            "chain-to-chain scatter of the profile peak to the single-chain jackknife error (the kind of error used "
            "before the repair): %s per volume; a ratio near or below 1 means that for chains of this length that "
            "error is not too small (the verifier's factor of about 2 was found on 60k-sweep runs of the first "
            "version); the errors quoted here come from independent blocks in any case."
            % (ck["gate_iv_extended_phase_below_and_decoupled_phase_above"]["passed"]
               if "gate_iv_extended_phase_below_and_decoupled_phase_above" in ck else "not run",
               {t: (None if x["z_rms_width"] is None else round(x["z_rms_width"], 2))
                for t, x in S.get("narrow_vs_wide", {}).items()},
               {t: (None if x["z_rms_width"] is None else round(x["z_rms_width"], 2))
                for t, x in S.get("unseeded", {}).items()},
               (_f(S["T_test"]["z_width_vs_reference_sequence_at_equal_blob_volume"], 2)
                if S.get("T_test") else "not run"),
               {t: (None if pr[t]["ratio_run_to_run_scatter_over_single_chain_jackknife_error_of_peak"] is None
                    else round(pr[t]["ratio_run_to_run_scatter_over_single_chain_jackknife_error_of_peak"], 2))
                for t in vols}),
            ["gate_iv_extended_phase_below_and_decoupled_phase_above", "gate_thermalisation_narrow_vs_wide_seed",
             "gate_thermalisation_unseeded_start_agrees_with_seeded", "gate_iv_pseudo_critical_line_k3c_of_k0",
             "m1_flat_plus_stalk_null_is_rejected"] + names("gate_thermalisation_T_independence") +
            names("m1_volume_profile"))
        add("B3-7",
            "An S^3 (cos^2) volume profile is NOT established at N3 <= %d.  Lowest-AIC fixed shape of the aligned "
            "mean profile per volume: %s (full circle), %s (bulk window); deltaAIC(cos^2 - best) = %s; "
            "block-by-block votes for the best shape: %s; free exponent p of cos^p from independent blocks: %s.  "
            "This is an INDICATIVE ranking, not a refutation of the S^3 profile: errors are diagonal on correlated "
            "slices, there are only %s time slices with a lump of rms width %s slices, and the mean profile is "
            "smeared by fluctuations of the lump width.  Whether cos^2 emerges at large volume is OPEN (B3-12)."
            % (vols[-1], {t: pr[t]["best_fixed_shape_full_circle"] for t in vols},
               {t: pr[t]["best_fixed_shape_bulk_window"] for t in vols},
               {t: round(pr[t]["deltaAIC_cos2_minus_best_full_circle"], 1) for t in vols},
               {t: pr[t]["per_block_votes"] for t in vols},
               {t: "%s (%d blocks, %d fits at a bound)" % (_pm([pr[t]["per_block_p"]["mean"], pr[t]["per_block_p"]["err"]], 1),
                                                           pr[t]["per_block_p"]["n_blocks"] or 0,
                                                           pr[t]["per_block_p"]["n_fits_at_a_parameter_bound"] or 0)
                for t in vols}, [pr[t]["T"] for t in vols], _f([pr[t]["rms_width"][0] for t in vols], 2)),
            "NUMERICAL",
            "negative finding inside N3 = %s at k0 = %.1f; uncalibrated model ranking" % (vols, K0_MAIN),
            det("m1_cos2_is_lowest_AIC_shape_at_every_volume"),
            ["m1_cos2_is_lowest_AIC_shape_at_every_volume"] + names("m1_volume_profile"))
    dh = S.get("d_H")
    if dh:
        fx = dh["fixed_d_fits"]
        add("B3-8a",
            "Finite-size scaling data of the lump: rms width %s slices at N3 = %s.  Fits w = a V_blob^(1/d) + b "
            "with FIXED d: %s; acceptable at p > 0.05: d in %s.  A pure power law gives d = %s (spread over "
            "volume/seed subsets %s); the profile collapse has its optimum at d = %s (subsets %s); dual-graph ball "
            "growth: local exponent %s, still rising with volume.  All widths are measured in boxes with T tied to "
            "N3^(1/3) (a declared input), and %s; so this is a scaling along one line T(N3), not a T-independent "
            "scaling law."
            % ({t: _pm(x, 3) for t, x in dh["rms_widths"].items()}, vols,
               ("not evaluated (errors not determined)" if fx is None else
                {k: "chi2 = %.2f / %d dof, p = %.2f, offset b = %.2f slices" % (x["chi2"], x["dof"], x["p_value"],
                                                                                x["b_offset_in_slices"])
                 for k, x in fx.items()}), dh["acceptable_fixed_d_at_p_gt_0.05"],
               ("n/a" if not dh["pure_power_law"] else _pm([dh["pure_power_law"]["d"], dh["pure_power_law"]["d_err"]], 2)),
               _f(dh["pure_power_law_d_spread_over_variants"], 2), _f(dh["collapse_d_best"], 2),
               _f(dh["collapse_d_spread_over_variants"], 2),
               (_f(list(S["d_H_balls"]["max_local_exponent"].values()), 2) if S.get("d_H_balls") else "n/a"),
               t_control_sentence(S)),
            "NUMERICAL",
            "raw scaling data at k0 = %.1f, N3 = %s; lump rms widths of only %.2f-%.2f slices, so lattice offsets "
            "of a fraction of a slice matter as much as the exponent"
            % (K0_MAIN, vols, min(x[0] for x in dh["rms_widths"].values()),
               max(x[0] for x in dh["rms_widths"].values())),
            det("m2_width_scaling_data_and_fixed_dimension_fits"),
            ["m2_width_scaling_data_and_fixed_dimension_fits", "m2_fixed_dimension_fits_single_out_one_dimension",
             "m2_dual_graph_ball_growth"])
        add("B3-8b",
            "OPEN: the Hausdorff dimension of the extended phase.  No value is attached to d_H here: %s; the lump "
            "is only %.1f-%.1f slices wide, and the widths are measured along one line T(N3) with T tied to "
            "N3^(1/3) (%s).  AJL quote 0.34 +- 0.02 for the exponent of the fitted S^3 radius on N3 = 8k-64k "
            "(LITERATURE, B3-11)."
            % (("with an additive offset below one lattice unit the fixed-dimension fits accept d in %s%s"
                % (dh["acceptable_fixed_d_at_p_gt_0.05"],
                   "".join("; d = %s is disfavoured in this run (chi2 = %.1f / %d dof, p = %.4f)"
                           % (k[2:], x["chi2"], x["dof"], x["p_value"]) for k, x in fx.items()
                           if x["p_value"] is not None and x["p_value"] <= 0.05)))
               if fx is not None else "errors are not determined in this mode",
               min(x[0] for x in dh["rms_widths"].values()), max(x[0] for x in dh["rms_widths"].values()),
               t_control_sentence(S)),
            "OPEN", "N3 <= %d cannot decide it" % vols[-1], det("m2_fixed_dimension_fits_single_out_one_dimension"),
            ["m2_fixed_dimension_fits_single_out_one_dimension"])
    ds = S.get("d_S")
    if ds:
        add("B3-9",
            "Spectral dimension on the dual graph (bulk origins).  The maximum of d_S(sigma) rises with volume: "
            "lazy walk %s, simple walk %s (N3 = %s); a value of 3 %s.  The scale dependence at short scales is "
            "discretisation dependent: at sigma = 20 the lazy walk (stay probability 1/2) gives %s and the simple "
            "walk %s; the rise from sigma = 10 to the maximum is %s for the lazy and %s for the simple walk.  So a "
            "'flow from about 2 at short scales' is visible only for the lazy walk; it is not a "
            "discretisation-independent result at these volumes.  Benedetti-Henson use stay probability 0.2 on "
            "N = 70k-200k; their numbers are not like for like."
            % ({t: _pm([x["lazy_max"]["d_S"], x["lazy_max"]["err"]], 2) for t, x in ds.items()},
               {t: _pm([x["simple_max"]["d_S"], x["simple_max"]["err"]], 2) for t, x in ds.items()},
               ", ".join(ds),
               {True: "is reached within 2 sigma at the largest volume", False: "is not reached",
                None: "cannot be judged (error not determined)"}[
                   ck["m3_maximum_of_spectral_dimension_reaches_3"]["passed"]],
               {t: _pm(x["lazy_at_20"], 2) for t, x in ds.items()},
               {t: _pm(x["simple_at_20"], 2) for t, x in ds.items()},
               {t: round(x["lazy_rise_from_sigma_10_to_max"], 2) for t, x in ds.items()},
               {t: round(x["simple_rise_from_sigma_10_to_max"], 2) for t, x in ds.items()}),
            "NUMERICAL",
            "k0 = %.1f, N3 = %s, return probabilities of two walk types from origins in the bulk; errors: "
            "delete-one-chain jackknife; the maximum is a finite-volume feature followed by the roll-off, not an "
            "estimate of the large-scale dimension" % (K0_MAIN, ", ".join(ds)),
            det("m3_short_scale_spectral_dimension_is_independent_of_the_walk") + " || " +
            det("m3_maximum_of_spectral_dimension_reaches_3"),
            ["m3_short_scale_spectral_dimension_is_independent_of_the_walk",
             "m3_maximum_of_spectral_dimension_reaches_3"] + names("m3_spectral_dimension_N3"))
    tr = S.get("transition")
    if tr:
        ex = tr["chi_max_exponent"]
        add("B3-10",
            "The order of the transition is NOT established at N3 <= %d.  Susceptibility maxima chi_max = N3 "
            "var(N22/N3): %s; exponent of chi_max ~ N3^b: b = %s (bootstrap over independent chains, %s volumes; "
            "up chains alone %s, down chains alone %s; first order would give b = 1 asymptotically).  Up and down "
            "scans differ near the transition (largest difference of <N22/N3>: %s) after %d sweeps per coupling: "
            "this is dwell-time hysteresis, i.e. metastability on the time scale of the scan, with autocorrelation "
            "times there comparable to the dwell time; it is not a calibrated many-sigma discontinuity.  No "
            "boolean 'first-order signal' is recorded."
            % (tr["volumes"][-1], {t: _pm(x, 2) for t, x in tr["chi_max_by_volume"].items()},
               "n/a" if ex is None else _pm([ex["exponent"], ex["bootstrap_err"]], 2), len(tr["volumes"]),
               "n/a" if not tr["chi_max_exponent_by_direction"].get("up") else
               _f(tr["chi_max_exponent_by_direction"]["up"]["exponent"], 2),
               "n/a" if not tr["chi_max_exponent_by_direction"].get("down") else
               _f(tr["chi_max_exponent_by_direction"]["down"]["exponent"], 2),
               {t: "%.3f at k0 = %.2f" % (x["difference"], x["k0"])
                for t, x in tr["largest_up_minus_down_difference_by_volume"].items()}, tr["dwell_sweeps_per_point"]),
            "NUMERICAL",
            "N3 = %s (T = %s), k0 grid of the scan, independent up and down chains; latent heat not measured"
            % (tr["volumes"], [x["T"] for x in tr["location_per_T"]]),
            det("m4_transition_order_summary"), ["m4_transition_order_summary"] + names("m4_transition_scan"))
    add("B3-11",
        "Published 2+1 CDT results quoted but not recomputed: AJL (hep-th/0011276): 'rapid drop to zero of "
        "tau(k0) around k0 = 6.64' at T = 64 (N3 = 16k, 64k), first-order transition, exponent 0.34 +- 0.02 of the "
        "fitted S^3 radius on N3 = 8k-64k (their eq. 17), a Gaussian 'gives a fit of comparable quality', ensemble "
        "of simplicial manifolds.  Brunekreef-Loll (arXiv:2208.12718): k0c about 6.24 at t_tot = 3, N3 = 64k "
        "(B3-4c).  Benedetti-Henson (arXiv:0911.0401, eqs. 5.5-5.8): spectral dimension D(inf) = 2.98 +- 0.02 and "
        "D(0) = 2.12 +- 0.04 at N = 70k, 3.05 +- 0.04 and 2.04 +- 0.10 at 200k, from fits a + b exp(-c sigma) on "
        "sigma = 20-300, kappa0 = 5 in the AJL convention (about %s in the uniform measure if the fitted offset "
        "of B3-5 applies), T = 96, walk with stay probability 0.2."
        % ("n/a" if ajl_shift is None else "%.2f" % (5.0 - ajl_shift)),
        "LITERATURE", "quoted from the named sources (text checked against the ar5iv renderings by the verifier of "
                      "this lab; figure data digitised by the verifier)",
        "LIT in the receipt", [])
    add("B3-12",
        "OPEN: (a) that the ensemble-averaged volume profile of 2+1 CDT converges to cos^2 as N3 grows; (b) that "
        "d_H = 3 and that d_S tends to 3 at large scales, independently of the walk; (c) the order of the "
        "transition in the uniform-measure convention; (d) existence and nature of a continuum limit; (e) "
        "ergodicity of the move set on the combinatorial ensemble (B3-1d); (f) the origin of the constant offset "
        "(%s here) between the AJL coupling and the uniform-measure coupling (B3-5); (g) a direct comparison "
        "with the published BL curve at its own volume N3 = 64k and volume-fixing convention (B3-4b rests on "
        "N3 <= 16k and a finite-size extrapolation).  None of this bears on 3+1 dimensions, on D = 4, on reflection positivity or on a "
        "transfer matrix." % ("not evaluated" if ajl_shift is None else "%.2f" % ajl_shift),
        "OPEN", "beyond N3 = %s, T <= 18 reachable here" % (vols[-1] if vols else "n/a"),
        "see B3-5 to B3-10 for the finite data", [])
    return claims


def build_open_statements(S):
    sh = S.get("AJL", {}).get("mean_shift")
    return [x.replace("@SHIFT@", "not evaluated in this mode" if sh is None else "%.2f in this run" % sh)
            for x in OPEN_STATEMENTS]


OPEN_STATEMENTS = [
    "Ergodicity of the moves (2,6)/(6,2), (4,4), (2,3)/(3,2) on combinatorial causal triangulations of S^2 x S^1.",
    "Convergence of the mean volume profile to cos^2 (S^3) at large N3.",
    "Hausdorff dimension d_H = 3 of the extended phase.",
    "Large-scale spectral dimension 3, independent of the walk discretisation.",
    "Order of the transition in the uniform-measure convention.",
    "Existence and nature of a continuum limit of 2+1 CDT.",
    "Origin of the constant offset (@SHIFT@) between the AJL coupling k0 and the uniform-measure k0 (no source "
    "or derivation available; ln 3 = 1.099 is not supported).",
    "Direct comparison with the published Brunekreef-Loll curve at its own volume N3 = 64k with volume fixing "
    "on N31 (not run here; the comparison rests on N3 <= 16k and a finite-size extrapolation).",
    "Anything about 3+1 dimensions, D = 4, reflection positivity or a transfer matrix: not addressed by this part.",
]

NOT_DONE = [
    "N3 >= 8k in the extended phase: not attempted; the blob shape cannot be equilibrated within the budget "
    "(pilot estimates, not part of any receipt: tau_int of the rms width of several 1e3 sweeps at 4k and more at "
    "8k; the values measured at N3 <= 4k are in the receipt).",
    "Brunekreef-Loll comparison at their volume N3 = 64k and with volume fixing on N31 (core option fixmode = 1 "
    "exists but was not used); the finite-size sequence stops at N3 = 16k and is made at one coupling only.",
    "Like-for-like AJL comparison at T = 64, N3 = 16k, and the AJL correlator C(Delta).",
    "Latent-heat scaling and a multi-histogram analysis of the transition.",
    "Profile fits with the full covariance matrix of the slices, or a model of the profile that accounts for the "
    "width fluctuations of the lump.",
    "A second coupling in the extended phase to test k0-independence of the shape.",
    "Spatial Hausdorff dimension of the slices; optional Forman/Ollivier curvature statistics.",
    "A walk with stay probability 0.2 (the Benedetti-Henson discretisation).",
    "Count tables beyond 6-vertex slices and m <= 7 (the all-moves exact test is conditional on m_t <= 7).",
    "A proof (or a counterexample) of ergodicity.",
    "The T-independence test at more than one volume.",
]


def build_caveats(S, cfg, mode):
    pr_ = S.get("profiles", {})
    cav = [
        "All k0 values are in the uniform-labelled-measure convention.  Relation to published couplings: "
        "k0(public 3d-cdt code, Brunekreef-Loll) = k0(here) + ln 2 - 2T/N0 (derived; verified); k0(AJL) = k0(here) + "
        "%s (fitted at the T and N3 of this run, origin unknown).  Never quote a k0 of this part next to a "
        "literature value without the convention."
        % ("an offset not evaluated in this mode" if S.get("AJL", {}).get("mean_shift") is None
           else "%.2f" % S["AJL"]["mean_shift"]),
        "Transition locations depend on T and on the estimator; the windows quoted are finite-size, finite-run "
        "quantities, not critical couplings.",
        "The slowest mode is the shape of the extended universe.  Errors of shape quantities come from independent "
        "blocks of at least 20 integrated autocorrelation times; the autocorrelation time itself is estimated from "
        "the same chains (their length in units of tau_int is given per volume in the receipt) and carries an "
        "uncertainty of tens of per cent.",
        "Profile chi2 and AIC use diagonal errors on correlated slices: AIC differences are indicative rankings, "
        "not calibrated likelihood ratios.",
        "A volume that is not flagged is not thereby proven thermalised: the flags compare chain lengths with "
        "autocorrelation times measured on the same chains, and seeds with each other.",
        ("The lump is narrow (rms width %s slices at N3 = %s) in a box of %s slices; the stalk holds %s of N31.  "
         "Shape and scaling statements are lattice-scale statements."
         % (_f([pr_[t]["rms_width"][0] for t in sorted(pr_)], 2), sorted(pr_), [pr_[t]["T"] for t in sorted(pr_)],
            _f([pr_[t]["stalk_volume_share"][0] for t in sorted(pr_)], 2))) if pr_ else
        "The lump is narrow and the box short; shape and scaling statements are lattice-scale statements.",
        "T scales as N3^(1/3) and production chains start from cos^2-shaped seeds (declared under "
        "dimension_inputs).  Seed independence is checked at every volume, T at one volume only; outcome of the T "
        "control: " + t_control_sentence(S) + ".  Width, shape and scaling statements therefore hold for the "
        "stated T only.",
        "Published comparison data are figure extractions made by the verifier of this lab (BL: exact vector "
        "data; AJL: pixel digitisation with a read error of about 0.003); the BL curve has no error bars.",
        "The exact tests run at T = 3 with N3 <= about 60.  Large-volume correctness rests on the audits, mix "
        "independence and the parameter-free BL comparison.",
        "The all-moves exact test is conditional on m_t <= 7 per sandwich and N0 <= 14; the class-ensemble test "
        "uses a move-reachable set (it cannot detect unreachable states).",
        "THEOREM grades: B3-1a and B3-4a are short written proofs; B3-1b is an exhaustive computer enumeration "
        "(exact integers) whose completeness argument is in the docstring.  Everything else about the code is "
        "NUMERICAL.",
        "The hard BL gate carries a 1% allowance that was fixed after pilot runs had shown residuals of 0.1-0.3% "
        "at N3 = 8k (and after the verifier had reported 0.2-1.5% from shorter runs at 32k); it is therefore not a "
        "blind tolerance.",
        "Thresholds of the soft criteria (|z| < 3 for the thermalisation checks, 0.04 for the AJL shift scatter, "
        "O2 = 0.1 as phase boundary of the T = 3 bracket, 0.1 for the walk dependence of d_S, |z| < 3 for the "
        "finite-size extrapolation) were fixed before the production run and are stated in the checks.  Two "
        "criteria were CHANGED during the repair after reduced test runs and before production: (i) the T test "
        "now compares the lump at enlarged T with the reference sequence at equal blob volume instead of widths "
        "normalised by blob_volume^(1/d) (which presuppose a pure power law; those z values are still listed); "
        "(ii) the T = 3 points use moderate two-sided starts and a longer thermalisation after a transient of "
        "several thousand sweeps had been found in pilot runs.",
    ]
    if mode != "full":
        cav.insert(0, "This receipt is from mode '%s': a reduced configuration.  Quick mode is a smoke test whose "
                      "physics numbers are meaningless; standard mode has fewer and shorter chains than "
                      "production.  The canonical receipt is the one of --full." % mode)
    return cav


def build_disputes(S, checks, mode):
    """Points on which this lab, after testing, does not follow the verifier's
    report literally.  Generated from the numbers of this run; an entry is
    made only if the numbers of this run support it."""
    out = []
    if mode != "full":
        return out      # positions are taken on production numbers only
    dh = S.get("d_H")
    if dh and dh.get("fixed_d_fits") and dh["acceptable_fixed_d_at_p_gt_0.05"] != [2, 3, 4]:
        fx = dh["fixed_d_fits"]
        out.append({
            "item": "B3-8: wording 'd = 2, 3 and 4 all fit'",
            "verifier_statement": "d = 2, 3 and 4 are all acceptable once an offset below one lattice unit is "
                                  "allowed (said of the first receipt, N3 = 1k-8k; taken over as the wording to use)",
            "position": "not reproduced by the production data, hence not written in that form: with errors from "
                        "8 independent chains per volume the fixed-dimension fits accept d in %s only.  The "
                        "conclusion is unchanged: no value is attached to d_H (lump widths of %.1f-%.1f slices, "
                        "widths measured along one line T(N3), and %s)."
                        % (dh["acceptable_fixed_d_at_p_gt_0.05"], min(x[0] for x in dh["rms_widths"].values()),
                           max(x[0] for x in dh["rms_widths"].values()), t_control_sentence(S)),
            "evidence": "fits w = a V_blob^(1/d) + b at N3 = %s: %s; pure power law d = %s; rms widths %s."
                        % (sorted(int(t) for t in dh["rms_widths"]),
                           {k: "chi2 = %.2f / %d dof, p = %.4f, b = %.2f" % (x["chi2"], x["dof"], x["p_value"],
                                                                            x["b_offset_in_slices"])
                            for k, x in fx.items()},
                           _pm([dh["pure_power_law"]["d"], dh["pure_power_law"]["d_err"]], 2),
                           {t: _pm(x, 3) for t, x in dh["rms_widths"].items()})})
    bl = S.get("BL")
    fss = S.get("BL_fss")
    if bl and all(bl["starts_agree"].values()):
        rr = {k: 100 * bl["relative_residual"][str(k)] for k in bl["k0_BL"]}
        worst = max(abs(v) for v in rr.values())
        txt = ("This run, N3 = %d, chains of %d sweeps after %d sweeps of thermalisation, approached from above "
               "and from below (starts agree and no drift at every coupling): relative residuals %s per cent (in "
               "sigma: %s); implied shift from inverting the published curve %s against ln 2 = 0.6931."
               % (bl["N3"], bl["sweeps_per_chain"], bl["therm_sweeps"], {k: round(v, 2) for k, v in rr.items()},
                  {k: (None if bl["residual_in_sigma"][str(k)] is None else round(bl["residual_in_sigma"][str(k)], 1))
                   for k in bl["k0_BL"]}, _f(bl["implied_shift_mean"], 3)))
        fit = fss["fit"] if fss else None
        if fss:
            txt += ("  Finite-size sequence at k0(BL) = %.1f: O2 = %s at N3 = %s"
                    % (fss["k0_BL"], [_pm(q["O2"], 4) for q in fss["rows"]], [q["N3"] for q in fss["rows"]]))
            if fit:
                txt += ("; O2 = a + c/N3 with c = %s (chi2 = %.2f / %d dof) extrapolates to %s at N3 = %d, against "
                        "the published %.4f (z = %+.1f)."
                        % (_pm([fit["c"], fit["c_err"]], 1), fit["chi2"], fit["dof"],
                           _pm(fit["O2_extrapolated_to_published_volume"], 4), fit["published_volume"],
                           fit["published_O2"], fit["z_extrapolated_minus_published"]))
            else:
                txt += "; no fit (an error is not determined)."
        tr = [v for d in bl["thermalisation_first_quarter_minus_production_mean_by_start"].values()
              for v in d.values()]
        tr_f = {q["N3"]: {n: round(v, 4) for n, v in
                          q["thermalisation_first_quarter_minus_production_mean_by_start"].items()}
                for q in (fss["rows"] if fss else [])}
        all_neg = all(v < 0 for v in tr) and all(v < 0 for d in tr_f.values() for v in d.values())
        trans_txt = ("In this run the mean O2 over the first quarter of the thermalisation minus the production "
                     "mean is %s at k0(BL) = %s (range over couplings and starts: %.4f to %.4f); per volume and "
                     "start in the finite-size chains it is %s."
                     % ("negative for every coupling and start" if all(v < 0 for v in tr) else
                        "of mixed sign", _f(bl["k0_BL"], 0), min(tr), max(tr), tr_f) +
                     ("  So after preparation O2 is at first too LOW whatever the side from which the coupling is "
                      "approached, and short runs are biased low." if all_neg else
                      "  A one-sided transient is therefore not established by this run."))
        if worst < 0.75:
            out.append({
                "item": "B3-4: size and nature of the residual against the published Brunekreef-Loll curve",
                "verifier_statement": "curve reproduced to 0.2-1.5 per cent for k0 <= 5, with a residual that is "
                                      "4-9 sigma of the statistical errors and does not shrink from 8k to 32k "
                                      "(delta k0 about 0.02-0.045; best-fit shift 0.65-0.68 rather than 0.693); "
                                      "cause not identified",
                "position": "partly disputed.  (1) Size: with chains that discard %d sweeps of thermalisation the "
                            "largest residual of this run is %.2f per cent for k0(BL) <= 5.  %s  The verifier's 32k "
                            "values come from 4000-sweep runs after 1500 sweeps of thermalisation.  (2) Nature: %s  "
                            "A direct run at N3 = 64k with volume fixing on N31 was not made, so the point is not "
                            "closed (B3-12 g)."
                            % (bl["therm_sweeps"], worst, trans_txt, ("the residual is a finite-volume effect of this engine: O2 rises with N3 "
                                       "like a + c/N3 and the extrapolation to the published volume agrees with "
                                       "the published value within its error."
                                       if (fit and abs(fit["z_extrapolated_minus_published"]) < 3.0) else
                                       "the finite-size sequence of this run does not settle it.")),
                "evidence": txt})
    return out


# ----------------------------------------------------------------------------
# Entry points
# ----------------------------------------------------------------------------
def package_versions():
    import scipy
    import sympy
    import mpmath
    import networkx
    gcc = "unknown"
    try:
        gcc = subprocess.run(["gcc", "--version"], capture_output=True, text=True, timeout=30).stdout.splitlines()[0]
    except (OSError, IndexError, subprocess.SubprocessError) as exc:
        gcc = "unavailable (%s)" % exc
    return {"python": sys.version.split()[0], "numpy": np.__version__, "scipy": scipy.__version__,
            "sympy": sympy.__version__, "mpmath": mpmath.__version__, "networkx": networkx.__version__,
            "gcc": gcc, "platform": platform.platform()}


def script_sha256():
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def default_receipt_path(mode):
    stem = os.path.join(HERE, os.path.splitext(os.path.basename(__file__))[0])
    if mode == "full":
        return stem + "_results.json"
    return "%s_results_%s.json" % (stem, mode)


def run(mode="standard", workers=None, output=None, base_seed=BASE_SEED, verbose=True):
    """Run the whole suite in the given mode ('quick', 'standard', 'full'),
    write the receipt (default path by mode, or 'output') and return it."""
    import multiprocessing as mp
    if mode not in ("quick", "standard", "full"):
        raise ValueError("mode must be quick, standard or full")
    workers = 3 if workers is None else int(workers)
    if workers < 1:
        raise ValueError("workers must be >= 1")
    out_path = default_receipt_path(mode) if output is None else output
    t0 = time.time()
    sha = script_sha256()
    build_core(allow_compile=True)
    cfg, jobs = build_jobs(mode, base_seed)
    order = sorted(jobs, key=lambda j: -j["cost"])
    results = []
    if verbose:
        print("[cdt21] mode=%s jobs=%d workers=%d estimated %.0f process-seconds (about %.1f min wall)"
              % (mode, len(jobs), workers, sum(j["cost"] for j in jobs),
                 sum(j["cost"] for j in jobs) / workers / 60.0))
        sys.stdout.flush()
    ctx = mp.get_context("spawn")
    with ctx.Pool(processes=workers) as pool:
        for res in pool.imap_unordered(run_job_recorded, order, chunksize=1):
            results.append(res)
            if verbose:
                print("[cdt21] done %3d/%d %-10s %-34s wall %6.1f s  (elapsed %6.1f s)"
                      % (len(results), len(jobs), res["kind"],
                         str(res.get("name", res.get("part", res.get("tag", res.get("direction",
                                                                                     res.get("label", "")))))) +
                         " N3=%s" % res.get("target", "-"), res["wall_s"], time.time() - t0))
                sys.stdout.flush()
    failed = [r for r in results if r["kind"] == "failed"]
    results.sort(key=lambda r: (r["kind"], r.get("target", 0), r["seed"]))
    checks = [rec("all_jobs_completed", not failed,
                  "%d of %d worker jobs completed without an exception%s"
                  % (len(results) - len(failed), len(results),
                     "" if not failed else "; first error: " + failed[0]["error"]),
                  {"failed_jobs": [{"job": r["job"], "error": r["error"], "traceback": r["traceback"]}
                                   for r in failed]}, hard=True, grade="NUMERICAL")]
    summary = {}
    claims = []
    disputes = []
    if failed:
        for r in failed:
            print("[cdt21] JOB FAILED: %s\n%s" % (r["error"], r["traceback"]))
        for r in results:
            if r["kind"] == "validation":
                checks.extend(r["records"])
    else:
        ch, summary = assemble(mode, cfg, results, base_seed)
        checks.extend(ch)
        claims = build_claims(summary, checks, cfg, mode)
        disputes = build_disputes(summary, checks, mode)
    check_data = {c["name"]: c.pop("data") for c in checks}
    for c in checks:
        c["data_key"] = "check_data/" + c["name"]
    hard_failed = [c["name"] for c in checks if c["hard"] and c["passed"] is False]
    soft_failed = [c["name"] for c in checks if not c["hard"] and c["passed"] is False]
    counts = {"hard_passed": sum(1 for c in checks if c["hard"] and c["passed"] is True),
              "hard_failed": len(hard_failed),
              "soft_passed": sum(1 for c in checks if not c["hard"] and c["passed"] is True),
              "soft_failed": len(soft_failed),
              "informational": sum(1 for c in checks if c["passed"] is None),
              "hard_not_evaluated": [c["name"] for c in checks if c["hard"] and c["passed"] is None]}
    receipt = {
        "meta": {"script": os.path.basename(__file__), "script_sha256": sha, "part": "B3", "mode": mode,
                 "workers": workers,
                 "seeds": {"base_seed": base_seed,
                           "rule": "job seed = base_seed + 1000 * (position in build_jobs); numpy generators and "
                                   "the xoshiro256++ state of the C core are derived from it",
                           "jobs": [{"job": j["job"], "tag": j.get("name", j.get("part", j.get("tag", j.get(
                               "direction", j.get("label"))))), "target": j.get("target"), "k0": j.get("k0"),
                               "seed": j["seed"]} for j in jobs]},
                 "versions": package_versions(), "core": dict(_LIB_INFO), "runtime_s": None,
                 "assignment": "B3: Lemma B beyond mini-superspace, local-move Monte Carlo of 2+1 CDT",
                 "ensemble": "combinatorial (simplicial-manifold) causal triangulations of S^2 x S^1, periodic time, "
                             "T >= 3 slices, every slice a simplicial 2-sphere with >= 4 vertices; weight "
                             "exp(k0 N0 - k3 N3 - eps (N3 - N3_target)^2)/|Aut|",
                 "sweep_definition": "one sweep = N3_target attempted moves; production mix (add,del,flip,shift,"
                                     "ishift) = %s; T = 3 runs and exact tests use %s" % (PROD_MIX, DEFAULT_MIX),
                 "error_rule": "a quoted error needs at least %d independent blocks (chains or chain segments), "
                               "each at least %g integrated autocorrelation times long; otherwise the error is "
                               "null ('not determined')" % (MIN_BLOCKS, BLOCK_TAU),
                 "config": cfg,
                 "job_wall_s": [{"kind": r["kind"], "tag": r.get("name", r.get("part", r.get("tag", r.get(
                     "direction", r.get("label"))))), "target": r.get("target"), "seed": r["seed"],
                     "wall_s": r["wall_s"]} for r in results]},
        "claims": claims,
        "checks": checks,
        "check_counts": counts,
        "dimension_inputs": build_dimension_inputs(summary, checks),
        "caveats": build_caveats(summary, cfg, mode),
        "not_done": NOT_DONE,
        "open_statements": build_open_statements(summary),
        "disputes": disputes,
        "summary": summary,
        "literature": LIT,
        "check_data": check_data,
    }
    receipt["meta"]["runtime_s"] = time.time() - t0
    receipt = _jsonable(receipt)
    tmp = out_path + ".tmp%d" % os.getpid()
    with open(tmp, "w", encoding="ascii") as fh:
        json.dump(receipt, fh, indent=1, allow_nan=False, ensure_ascii=True)
    os.replace(tmp, out_path)
    receipt["_receipt_path"] = out_path
    return receipt


def main(argv=None):
    ap = argparse.ArgumentParser(description="2+1 CDT local-move Monte Carlo with exact validation (part B3)")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--quick", action="store_true", help="smoke test, about 2 minutes")
    g.add_argument("--standard", action="store_true", help="reduced production, about 8 minutes (default)")
    g.add_argument("--full", action="store_true", help="production, about 20-25 minutes with 3 workers")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--output", type=str, default=None,
                    help="receipt path (default: by mode; no mode overwrites another mode's receipt)")
    args = ap.parse_args(argv)
    mode = "full" if args.full else ("quick" if args.quick else "standard")
    receipt = run(mode, workers=args.workers, output=args.output)
    cc = receipt["check_counts"]
    print("[cdt21] receipt written to %s (wall %.1f s, mode %s, %d claims)"
          % (receipt["_receipt_path"], receipt["meta"]["runtime_s"], mode, len(receipt["claims"])))
    for name in cc["hard_not_evaluated"]:
        print("[cdt21] hard check NOT EVALUATED (counted as informational): %s" % name)
    for c in receipt["checks"]:
        if c["hard"] and c["passed"] is False:
            print("[cdt21] HARD FAILURE: %s -- %s" % (c["name"], c["detail"][:400]))
    print("[cdt21] hard checks: %d passed, %d failed" % (cc["hard_passed"], cc["hard_failed"]))
    print("[cdt21] soft checks: %d passed, %d failed" % (cc["soft_passed"], cc["soft_failed"]))
    for c in receipt["checks"]:
        if not c["hard"] and c["passed"] is False:
            print("[cdt21]   soft failure: %s" % c["name"])
    print("[cdt21] informational entries (no pass/fail): %d" % cc["informational"])
    return 1 if cc["hard_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
