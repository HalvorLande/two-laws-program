#!/usr/bin/env python3
# -*- coding: ascii -*-
r"""
lemma_c_mcmc.py  --  Lemma C (unfoliated pre-geometric emergence), assignment C2.

Label-unbiased, unfoliated causal-poset Monte Carlo over ALL labelled partial orders, with a measurement suite,
explicit convergence gates and calibrated acceptance tests.  The sampler and the measure contain no dimension, no
metric, no coordinates and no layer labels.  The FUNCTIONALS are not all dimension-blind: F4 and F6 reward the
rank-3 Boolean cube, a dimension-specific motif (its bulk density on Z^d is C(d,3)); the motif rank and the
link-degree capacity kappa are hand-set inputs.  Every place where a dimension or a target geometry enters is
listed in the receipt under "dimension_inputs".

CONFIGURATION SPACE AND MEASURE
    A configuration is a strict partial order P on N labelled elements, stored as its transitively closed boolean
    matrix C (C[i,j] <=> i < j).  Labels are arbitrary (NO linear label order, C is NOT upper triangular).  The
    sampled measure is  pi(P) ~ exp(-E(P))  with respect to the UNIFORM counting measure on labelled partial
    orders.  (Henson-Rideout-Sorkin-Surya, arXiv:1504.05902, sample *naturally labelled* orders, which weights an
    unlabelled order by its number of linear extensions; their restriction is removed here by drawing ORDERED
    pairs (i,j), i != j.)

MOVE SET (both moves are those of HRSS, adapted to arbitrary labels)
    Pick an ordered pair (i,j), i != j, uniformly from the N(N-1) pairs.
    RELATION MOVE
      (r-) if i<j is a link (covering relation): propose deleting the single relation i<j;
      (r+) else if i,j are incomparable and past(i) subset past(j) and fut(j) subset fut(i) ("critical pair"):
           propose adding the single relation i<j;
      else: null move.
    LINK MOVE
      (l-) if i<j is a link: propose deleting the Hasse edge (i,j), i.e. the new order is the transitive closure
           of the Hasse diagram minus that edge;
      (l+) else if i,j are incomparable and no element of incpast(i) is linked to an element of incfut(j)
           ("suitable pair"): propose adding the Hasse edge (i,j) (closure of Hasse diagram plus that edge);
      else: null move.
    A step uses the relation move with probability p_rel, else the link move; proposals are accepted with the
    Metropolis probability min(1, exp(-beta dE)) (and rejected outright if a hard constraint would be violated).

DETAILED BALANCE (proof; claim C2-1)
    (r-) and (r+) are mutually inverse and are proposed through the SAME ordered pair (i,j): after deleting a link
    relation (i,j), past(i) subset past(j)\{i} and fut(j) subset fut(i)\{j} still hold (transitivity of the old
    order), so (i,j) is a critical pair; after adding a critical-pair relation, (i,j) is a link (an intermediate c
    would give i<c<j already in the old order).  Each is proposed with probability p_rel/(N(N-1)).  Likewise
    (l-)/(l+): deleting a Hasse edge leaves all other Hasse edges covering relations and makes (i,j) suitable;
    adding a suitable edge creates exactly one new Hasse edge and destroys none.  Hence the proposal kernel is
    symmetric and Metropolis acceptance gives detailed balance w.r.t. exp(-E) on labelled posets, with no
    linear-extension factor; a hard-cap rejection keeps the kernel symmetric on the capped space.  The symmetry
    (involution) is verified EXHAUSTIVELY on all 19 / 219 / 4231 labelled posets with N = 3, 4, 5.
    WHAT THE CHECKS TEST.  The involution check tests the PROPOSAL TABLE of the compiled engine.  Given the
    involution, the transition matrix that the script builds in Python with an ideal Metropolis rule is reversible
    by construction, so "stationarity / detailed balance of that matrix" cannot fail and is NOT registered as a
    check (it is used only to obtain exact laws and relaxation times).  The engine's ACCEPT/REJECT code is tested
    separately: (i) chi-square tests of long-run histograms against the exact laws at N = 4, 5; (ii) exact
    ONE-STEP kernel tests, in which the engine's empirical one-step transition frequencies from fixed source
    states are compared with Metropolis probabilities computed from scratch in Python (own move semantics, own
    counters, own energies), including N = 8 source states that carry Boolean cubes, so that the n_B3 and
    chord-free-cube terms of F4/F6 are exercised by an exact law (no stationary-law test can do that: a cube
    needs 8 elements and there are 431,723,379 labelled posets on 8 points).

ERGODICITY (proof; claims C2-1, C2-2)
    Unconstrained: from any poset delete links one at a time with (r-) (each deletion leaves a valid poset with
    one relation fewer) until the antichain is reached; by symmetry every poset is reachable from the antichain.
    Null moves exist, so the chain is aperiodic.
    Hard link-degree cap (families F3, F4, F6): (r-) can CREATE links (deleting a<b in a<b<c makes a<c a covering
    relation), so relation moves alone are NOT ergodic on the capped space (exhibited exhaustively: kappa=1, the
    3-chain is frozen).  (l-) only removes one Hasse edge and never creates one, so link degrees only decrease
    along a link-deletion path to the antichain: with p_rel<1 the chain is ergodic on every capped space.
    All production runs use p_rel = 1/2.

SHARED DEFINITIONS (identical to agent C1)
    L = C & ~(C@C>0); dplus/dminus = out/in link degree; W2 = L@L;
    n_link = sum L; n_dia = sum binom(W2,2); p_dia = #{W2>=2};
    ovl = sum max(0,W2-2)^2; cap_k = sum_v max(0,dplus-k)^2 + max(0,dminus-k)^2;
    iso = #links in no elementary diamond; n_B3 = number of sub-digraphs of the Hasse diagram isomorphic to the
    Hasse diagram of the Boolean lattice B_3 (8 distinct elements, 12 links, counted as link-sets, not necessarily
    induced).
    F0: E=0.  F1: E=eps*n_dia.
    F2: E=b_cap*cap_k + b_link*n_link - mu*p_dia + b_ovl*ovl.
    F3: hard cap (reject link degree > kappa); E=gam*iso - mu*p_dia + b_ovl*ovl.
    F4: F3 - nu*n_B3, kappa in {2,3,4,5}.
    F5 (documented choice (a)): E = lam * sum_links F(e)^2 - mu * p_dia, where F(e) is the combinatorial
        Forman-Ricci curvature of the link e in the 2-complex whose 1-skeleton is the undirected Hasse graph and
        whose 2-cells are the elementary diamonds (i->j1->k, i->j2->k):
          F(e) = #{diamonds containing e} + 2
                 - #{links e' != e : (e' shares a vertex with e) XOR (e' shares a diamond with e)}.
        F vanishes on interior links of the product order [n]^d for EVERY d (checked for d=2,3,4), so the penalty
        carries no target dimension.  (Formula recalled from Forman 2003, not re-derived from the source; the two
        limiting checks -- flat on cubic lattices of every d, and 4-deg(u)-deg(v) without 2-cells -- are done.)
    F6 (own functional, the only one added): F3 - nu_i * n_B3i, where n_B3i counts only CHORD-FREE Boolean cubes
        (no atom linked to its non-incident coatom, i.e. the eight elements span exactly the twelve cube links).
        It is the F4 motif with the degenerate cubes of complete-bipartite stacks K_{k,k} removed (those carry
        C(k,3)*k(k-1)(k-2)*k sub-digraph cubes per element and dominate F4 for purely combinatorial reasons).
        Like F4 it rewards a RANK-3 motif chosen by hand.

THREE COUNTING STATEMENTS (proved here; the receipt evaluates the bounds numerically)
    T1 (F1 cannot have a bounded-degree phase; claim C2-6).  Every order of height <= 2 has W2 = 0, hence
        n_dia = 0 and weight 1 for every eps >= 0.  Orders of height <= 2 on a fixed bipartition
        (floor(N/2), ceil(N/2)) number 2^floor(N^2/4), so Z_F1 >= 2^floor(N^2/4).  A poset is determined by its
        Hasse diagram, so the number of posets with at most kN links is at most
        sum_{t<=kN} C(N(N-1),t) <= (kN+1)(eN/k)^(kN) (for kN <= N^2/2), each of weight <= 1.  Therefore
        P_F1(n_link <= kN) <= exp(kN ln(eN/k) + ln(kN+1) - floor(N^2/4) ln 2) -> 0: no bounded-degree phase
        exists in F1 for any eps, including eps ~ log N.
        WHAT T1 DOES NOT PROVE: it does not prove concentration on two-layer orders; that the F1 ensemble IS a
        bilayer at the simulated sizes is a NUMERICAL observation.  It refutes the INFERENCE that a positive
        per-loop burden removes the dense entropic class; the literal sentence of the derivation ("a loop burden
        annihilates KR") remains true of three-layer orders.
    T2 (hard cap + fixed couplings => vanishing diamond density; claim C2-7).  Let the link degrees be capped by
        k and the couplings (gam, mu, b_ovl, nu >= 0) be fixed.  (i) Lower bound: split the elements into l
        layers of width w = N/l and join consecutive layers by k-regular bipartite graphs; by the van der Waerden
        bound (Egorychev-Falikman) a d-regular bipartite graph on w+w vertices has >= (d/e)^w perfect matchings,
        so there are >= ((w-k)/e)^(kw) / (k!)^w such graphs; each resulting poset respects the cap and has
        E <= (gam k + b_ovl k^4) N.  Hence ln Z >= (l-1) w [k ln((w-k)/e) - ln k!] - (gam k + b_ovl k^4) N
        = k N ln N - O(N ln ln N) for l ~ ln N.  (ii) Upper bound: Hasse diagrams containing m pairwise
        link-disjoint diamonds number at most C(N^4, m) * (T+1) C(N^2, T) with T = kN - 4m, i.e.
        exp((k - m/N) N ln N + O(N)), and each has weight <= exp((mu k^2/2 + nu C(k,3) k^4) N).  With m = eps N
        the ratio is exp(-eps N ln N + O(N ln ln N)) -> 0.  Since every link lies in at most 2k(k-1) diamonds,
        p_dia >= delta N forces delta N / (8k(k-1)+1) link-disjoint diamonds; so p_dia/N -> 0 in probability.
        A diamond-rich phase can therefore survive N -> infinity only if mu or nu grows at least like log N.
        CAVEAT: the bound is asymptotic; the receipt computes the crossover size, which is astronomically large
        (10^80 and beyond at the scanned couplings), so T2 constrains no simulated size.
    T3 (counting certificate "outside the equilibrium support"; claims C2-14, C2-15).  Let Omega be the
        configuration space of a (family, coupling, N) point, |Omega| <= exp(S_max), and let x* be ANY state of
        Omega, so Z >= exp(-E(x*)).  For every real e,
            P_Gibbs( E(x) >= e ) = sum_{x: E(x) >= e} exp(-E(x)) / Z  <=  exp( S_max - e + E(x*) ).
        (Proof: every term of the numerator is <= exp(-e), there are at most |Omega| of them, and Z >= exp(-E(x*)).)
        S_max used here.  Without a hard cap: every unordered pair is i<j, j<i or incomparable, so
        |Omega| <= 3^(N(N-1)/2); and every finite poset has a linear extension sigma, after fixing which the order
        is a subset of the N(N-1)/2 sigma-increasing pairs, so |Omega| <= N! 2^(N(N-1)/2); the smaller of the two
        is taken.  Under a hard cap kappa, in addition: every element has at most kappa out-links chosen among the
        other N-1 elements and a poset is determined by its Hasse diagram, so
        |Omega| <= (sum_{t<=kappa} C(N-1,t))^N.  The three counting bounds are verified exhaustively at
        N = 3, 4, 5 and the inequality itself against the exact Boltzmann laws at N = 4, 5 (hard check).
        A chain all of whose recorded states have E >= e_min, at a point where some explicit state x* (a stack,
        tower or lattice, or any state found by any chain or tempering replica at that point) has
        S_max - e_min + E(x*) < -20, has therefore recorded only states inside a set of Gibbs probability below
        exp(-20): it is provably not sampling the equilibrium measure, whatever its acceptance rate.

UNITS OF RUN LENGTH
    One "sweep" in this script is N(N-1) attempted moves.  HRSS define a sweep as 2 n^3 attempted moves, i.e.
    2N^2/(N-1) of ours (98 at N = 48).  Every run length in the receipt is also given in HRSS sweeps.

CONVERGENCE AND REPORTING RULES (fixed before the production run, see receipt "definitions")
    * A chain is FROZEN if it accepted zero moves in the measurement window.  A frozen chain has no error bar
      (None), does not enter any R-hat, any pooled value or any phase label, and is listed explicitly.
    * A chain is CERTIFIED OUTSIDE THE EQUILIBRIUM SUPPORT if T3 gives log-probability < -20 for the set of
      energies it recorded.  Same exclusions.
    * A group = one (family, coupling, N) with all its initial conditions.  It is CONVERGED only if no chain is
      frozen or certified, there are at least 4 chains, and the Gelman-Rubin R-hat of R, L_max and E/N over the
      initial conditions is below 1.1.  Pooled values, errors and nearest-reference phase labels are
      produced ONLY for converged groups; all other groups are reported per initial condition with the label
      "UNDETERMINED (not equilibrated)".  A hard check verifies these rules on the assembled tables.
    * EQUILIBRIUM EVIDENCE for a group is exactly one of: (i) the group is converged; (ii) two-copy parallel
      tempering at that point and size met its criterion (below).  Nothing else counts.
    * Error bars: a pooled standard error needs at least 8 independent chains, each at least 20 integrated
      autocorrelation times long; a parallel-tempering error needs 8 blocks each at least 10 autocorrelation
      times long.  Otherwise the error is reported as None ("not determined").
    * Parallel tempering is run in two independent copies from disjoint sets of starts, on a list of
      (family, coupling, N) targets fixed in the source (PT_TARGETS); it counts as equilibrated only if both
      copies complete at least 4 round trips between the temperature extremes inside the measurement window and
      the split R-hat (2 copies x 2 halves) of R and E/N is below 1.1.  A run that fails the criterion is
      reported with its numbers and is not used as equilibrium evidence.  After tempering, a plain beta = 1
      chain is continued from the final beta = 1 replica (the lower bracket of the hysteresis).

ACCEPTANCE TESTS FOR "MANIFOLD-LIKE OF DIMENSION d" (per chain, calibrated on genuine sprinklings at the same N)
    A1  the Myrheim-Meyer dimension of the chain's mean ordering fraction lies in the 5%-95% band of single
        d-dimensional sprinklings at the same N.  Reported in addition, per chain: whether d_MM lies in the union
        band from the 5% quantile of the 3D reference to the 95% quantile of the 4D reference ("band_3to4"), and
        whether it lies in the nominal window [3,4].
    A2  interval scale-invariance: order intervals are binned by interior cardinality [2,4),[4,8),...; ordering
        fractions are pooled over the chain's snapshots per bin (numerators and denominators, no clipping); the
        largest |d_MM(bin) - d_MM(global)| over usable bins must not exceed the 95% quantile of the same statistic
        over emulated chains of genuine d-dim sprinklings.  If fewer than half of the emulated d-dim sprinkling
        chains have a usable bin at this N, A2 is reported as "not applicable at this N" (None), never as a
        failure and never as a pass.  A chain without any usable bin fails A2 only where at least 95% of the
        emulated genuine chains have one; otherwise its A2 is None as well.
    A3  interval abundances N_k/N (k=0..7) and L_max within 4 single-realisation standard deviations of the
        d-dim sprinkling.
    A chain (or pooled group) PASSES the test for d if A1 and A3 hold and A2 is not False.
    VERDICT RULE for the question "does some family condense to a 3- or 4-dimensional manifold-like phase"
    (fixed before production): a coupling point is a CANDIDATE if at BOTH of the two largest scan sizes there is
    equilibrium evidence and the pooled statistics pass the test for d = 3 or d = 4; it is "no" if there is
    equilibrium evidence at both sizes and the test fails at one of them; otherwise UNDETERMINED (no claim).
    The size and power of these tests on genuine sprinklings (acceptance matrix d_true x d_tested at every N),
    their pass rates on non-manifold ensembles (random bilayers, KR orders) and the size N at which A2 becomes
    usable for d = 3, 4 are COMPUTED by this script (M2_calibration.power); the acceptance rule of the first
    version of this lab (hard window [3,4] on a pooled mean, clipped tolerance) is emulated there as well, to
    measure how often it could have returned YES for a genuine 3D or 4D sprinkling at the scan sizes.

EPISTEMIC TAGS used in the receipt: THEOREM, NUMERICAL, LITERATURE, REFUTED_OR_OBSTRUCTION, OPEN.

MODULES
    M1  engine validation: exhaustive checks on all 19 / 219 / 4231 labelled posets (counters, proposal
        involution, connectivity, lemmas of T1), exact one-step kernel tests, chi-square tests of sampled
        histograms against the exact uniform / Boltzmann laws, differential and stress tests against a
        from-scratch Python reference, sub-lemmas of T2 on explicit capped posets.
    M2  reference ensembles and estimator calibration; sprinkling bands from many realisations; size/power of the
        acceptance tests; benchmark of the interval abundances against the Glaser-Surya closed form.
    M3  Metropolis runs for F0..F6 on a coarse coupling grid (with a log N branch) from several initial
        conditions; frozen / certificate flags; Gelman-Rubin diagnostics; two-copy parallel tempering on a fixed
        list of strong-coupling points; exact energies of explicit structures.
    M5  size probe: the decisive coupling points re-run at larger N with the same chain code.
    M4  the two decisive questions answered from tables, with the convergence status carried in every answer.

USAGE
    python lemma_c_mcmc.py [--quick | --standard | --full] [--workers N] [--output PATH] [--seed S]
    Python:  run(mode='standard', workers=None, output=None) -> dict
    Default receipts: --full -> lemma_c_mcmc_results.json (canonical), --standard ->
    lemma_c_mcmc_results_standard.json, --quick -> lemma_c_mcmc_results_quick.json.  Exit status is non-zero if
    and only if a hard check fails.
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
import shutil
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")      # one BLAS thread per process: the pool size is the only parallelism

import numpy as np
import scipy
from scipy.optimize import brentq, minimize_scalar
from scipy.sparse import csr_matrix, coo_matrix
from scipy.sparse.csgraph import connected_components, shortest_path
from scipy.special import gammaln
from scipy.stats import chi2 as chi2_dist

HERE = Path(__file__).resolve().parent
BUILD_DIR = HERE / "_build" / "c2"
NCOL = 17
COLS = ["n_rel", "lmax", "n_link", "n_dia", "p_dia", "ovl", "cap", "iso", "n_b3",
        "energy", "max_dplus", "max_dminus", "curv", "n_min", "n_max", "n_over", "n_b3i"]
CI = {k: i for i, k in enumerate(COLS)}
MAXN = 128
D_CLIP = 16.0
BASE_SEED = 20261202
SCRIPT_NAME = "lemma_c_mcmc.py"
RECEIPT_BY_MODE = {"full": "lemma_c_mcmc_results.json", "standard": "lemma_c_mcmc_results_standard.json",
                   "quick": "lemma_c_mcmc_results_quick.json"}
# every non-finite number that reaches the receipt writer is counted here (per process; tasks return their count)
NONFINITE = {"count": 0}

# =============================================================================
# C ENGINE
# =============================================================================
C_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXN 128
#define NW 2
#define NCOL 17
typedef uint64_t u64;
typedef int64_t i64;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

#define BIT(bs,i) (((bs)[(i)>>6]>>((i)&63))&1ULL)
#define SETB(bs,i) ((bs)[(i)>>6] |= (1ULL<<((i)&63)))
#define CLRB(bs,i) ((bs)[(i)>>6] &= ~(1ULL<<((i)&63)))
#define FOR_BITS(v,bs) \
  for (int _w_##v=0; _w_##v<NW; _w_##v++) \
  for (u64 _m_##v=(bs)[_w_##v]; _m_##v; _m_##v&=_m_##v-1) \
  for (int v=(_w_##v<<6)+__builtin_ctzll(_m_##v), _o_##v=1; _o_##v; _o_##v=0)

typedef struct {
    int n, kappa, hard, track_b3, track_b3i, use_curv, err;
    double eps, b_cap, b_link, mu, b_ovl, gam, nu, lam, nu_i, beta, p_rel;
    u64 rng[4];
    i64 n_rel, n_link, n_dia, p_dia, ovl, cap, iso, n_b3, n_b3i, n_over, curv;
    i64 stat[12];
    int32_t dplus[MAXN], dminus[MAXN];
    u64 fut[MAXN][NW], past[MAXN][NW], lout[MAXN][NW], lin[MAXN][NW];
    int32_t w2[MAXN][MAXN];
    int32_t dc[MAXN][MAXN];
    int32_t fe[MAXN][MAXN];
} State;

static inline int popc2(const u64* a){ return __builtin_popcountll(a[0])+__builtin_popcountll(a[1]); }
static inline int subset2(const u64*a,const u64*b){ return ((a[0]&~b[0])|(a[1]&~b[1]))==0; }

/* ---------------- RNG: xoshiro256** seeded by splitmix64 ---------------- */
static inline u64 rotl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static inline u64 rng_next(State*s){
    u64*r=s->rng; u64 res=rotl(r[1]*5,7)*9; u64 t=r[1]<<17;
    r[2]^=r[0]; r[3]^=r[1]; r[1]^=r[2]; r[0]^=r[3]; r[2]^=t; r[3]=rotl(r[3],45); return res; }
static inline double rng_double(State*s){ return (double)(rng_next(s)>>11)*(1.0/9007199254740992.0); }
static inline int rng_int(State*s,int n){
    u64 lim = UINT64_MAX - (UINT64_MAX % (u64)n); u64 x;
    do { x=rng_next(s); } while (x>=lim);
    return (int)(x % (u64)n); }
API void cs_seed(State*s,u64 seed){
    u64 z=seed;
    for(int i=0;i<4;i++){ z+=0x9E3779B97F4A7C15ULL; u64 x=z;
        x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL; x=(x^(x>>27))*0x94D049BB133111EBULL; s->rng[i]=x^(x>>31); }
    if(!(s->rng[0]|s->rng[1]|s->rng[2]|s->rng[3])) s->rng[0]=1;
}

/* ---------------- incremental counters ---------------- */
static inline void dplus_change(State*s,int v,int d){
    int k=s->kappa, o=s->dplus[v], nw=o+d; int eo=o>k?o-k:0, en=nw>k?nw-k:0;
    s->cap += (i64)en*en-(i64)eo*eo; s->n_over += (nw>k)-(o>k); s->dplus[v]=nw; }
static inline void dminus_change(State*s,int v,int d){
    int k=s->kappa, o=s->dminus[v], nw=o+d; int eo=o>k?o-k:0, en=nw>k?nw-k:0;
    s->cap += (i64)en*en-(i64)eo*eo; s->n_over += (nw>k)-(o>k); s->dminus[v]=nw; }
static inline void w2_change(State*s,int i,int k,int delta){
    int w=s->w2[i][k], w1=w+delta;
    s->n_dia += (i64)w1*(w1-1)/2 - (i64)w*(w-1)/2;
    s->p_dia += (w1>=2)-(w>=2);
    int o=w>2?w-2:0, o1=w1>2?w1-2:0;
    s->ovl += (i64)o1*o1-(i64)o*o;
    s->w2[i][k]=w1; }
static inline void dc_add(State*s,int a,int b,int delta){
    int d=s->dc[a][b], d1=d+delta;
    if(d==0 && d1>0) s->iso--; else if(d>0 && d1==0) s->iso++;
    if(d1<0) s->err=2;
    s->dc[a][b]=d1; }

/* ---------------- Boolean cubes B_3 ----------------
   A configuration is (o; {a1,a2,a3}; c12,c13,c23; t) with the 12 links o->ai, ai->cij, cij->t (8 distinct
   vertices).  ind=0: every such link-set counts (sub-digraph count, the shared definition of n_B3).
   ind=1: additionally none of the three chords a1->c23, a2->c13, a3->c12 is a link (the 8 elements span exactly
   the 12 cube links; in a transitively reduced digraph no other extra link is possible).                    */
static i64 cubes_role_bottom(u64 (*lo)[NW], int o, int a1, int ind){
    i64 cnt=0; int others[MAXN]; int m=0;
    FOR_BITS(v, lo[o]) { if(v!=a1) others[m++]=v; }
    for(int p=0;p<m;p++) for(int q=p+1;q<m;q++){
        int a2=others[p], a3=others[q];
        u64 U12[NW],U13[NW],U23[NW];
        for(int w=0;w<NW;w++){ U12[w]=lo[a1][w]&lo[a2][w]; U13[w]=lo[a1][w]&lo[a3][w]; U23[w]=lo[a2][w]&lo[a3][w];
            if(ind){ u64 all=U12[w]&U13[w]; U12[w]&=~all; U13[w]&=~all; U23[w]&=~all; } }
        if(!(U12[0]|U12[1]) || !(U13[0]|U13[1]) || !(U23[0]|U23[1])) continue;
        FOR_BITS(c12,U12) FOR_BITS(c13,U13) {
            if(c13==c12) continue;
            u64 T[NW]; T[0]=lo[c12][0]&lo[c13][0]; T[1]=lo[c12][1]&lo[c13][1];
            if(!(T[0]|T[1])) continue;
            FOR_BITS(c23,U23) {
                if(c23==c12||c23==c13) continue;
                cnt += __builtin_popcountll(T[0]&lo[c23][0])+__builtin_popcountll(T[1]&lo[c23][1]);
            }
        }
    }
    return cnt;
}
/* configurations in which (x,y) is a middle link atom->coatom */
static i64 cubes_role_middle(State*s,int x,int y,int ind){
    i64 cnt=0;
    FOR_BITS(o, s->lin[x]) {
        u64 AJ[NW]; AJ[0]=s->lout[o][0]&s->lin[y][0]; AJ[1]=s->lout[o][1]&s->lin[y][1]; CLRB(AJ,x);
        FOR_BITS(aj,AJ) {
            FOR_BITS(ak, s->lout[o]) {
                if(ak==x||ak==aj) continue;
                if(ind && BIT(s->lout[ak],y)) continue;
                u64 CIK[NW],CJK[NW];
                CIK[0]=s->lout[x][0]&s->lout[ak][0]; CIK[1]=s->lout[x][1]&s->lout[ak][1]; CLRB(CIK,y);
                CJK[0]=s->lout[aj][0]&s->lout[ak][0]; CJK[1]=s->lout[aj][1]&s->lout[ak][1]; CLRB(CJK,y);
                if(ind){ CIK[0]&=~s->lout[aj][0]; CIK[1]&=~s->lout[aj][1]; CJK[0]&=~s->lout[x][0]; CJK[1]&=~s->lout[x][1]; }
                if(!(CIK[0]|CIK[1])) continue;
                if(!(CJK[0]|CJK[1])) continue;
                FOR_BITS(cik,CIK) {
                    u64 T[NW]; T[0]=s->lout[y][0]&s->lout[cik][0]; T[1]=s->lout[y][1]&s->lout[cik][1];
                    if(!(T[0]|T[1])) continue;
                    FOR_BITS(cjk,CJK) {
                        if(cjk==cik) continue;
                        cnt += __builtin_popcountll(T[0]&s->lout[cjk][0])+__builtin_popcountll(T[1]&s->lout[cjk][1]);
                    }
                }
            }
        }
    }
    return cnt;
}
static i64 cubes_through(State*s,int a,int b,int ind){
    return cubes_role_bottom(s->lout,a,b,ind) + cubes_role_bottom(s->lin,b,a,ind) + cubes_role_middle(s,a,b,ind);
}
/* chord-free configurations of the current digraph in which (x,y) is a chord pair (x=a1, y=c23, x-/->y) */
static i64 cubes_chord(State*s,int x,int y){
    i64 cnt=0;
    FOR_BITS(o, s->lin[x]) {
        int cand[MAXN]; int m=0;
        u64 A[NW]; A[0]=s->lout[o][0]&s->lin[y][0]; A[1]=s->lout[o][1]&s->lin[y][1]; CLRB(A,x);
        FOR_BITS(v,A) { cand[m++]=v; }
        for(int p=0;p<m;p++) for(int q=p+1;q<m;q++){
            int a2=cand[p], a3=cand[q];
            u64 C12[NW],C13[NW];
            for(int w=0;w<NW;w++){ C12[w]=s->lout[x][w]&s->lout[a2][w]&~s->lout[a3][w]; C13[w]=s->lout[x][w]&s->lout[a3][w]&~s->lout[a2][w]; }
            if(!(C12[0]|C12[1]) || !(C13[0]|C13[1])) continue;
            FOR_BITS(c12,C12) {
                u64 T[NW]; T[0]=s->lout[c12][0]&s->lout[y][0]; T[1]=s->lout[c12][1]&s->lout[y][1];
                if(!(T[0]|T[1])) continue;
                FOR_BITS(c13,C13) { cnt += __builtin_popcountll(T[0]&s->lout[c13][0])+__builtin_popcountll(T[1]&s->lout[c13][1]); }
            }
        }
    }
    return cnt;
}
static i64 cubes_total(State*s,int ind){
    i64 cnt=0; int n=s->n;
    for(int o=0;o<n;o++){
        int outs[MAXN]; int m=0;
        FOR_BITS(v, s->lout[o]) { outs[m++]=v; }
        for(int p=0;p<m;p++) for(int q=p+1;q<m;q++) for(int r=q+1;r<m;r++){
            int a1=outs[p],a2=outs[q],a3=outs[r];
            u64 U12[NW],U13[NW],U23[NW];
            for(int w=0;w<NW;w++){ U12[w]=s->lout[a1][w]&s->lout[a2][w]; U13[w]=s->lout[a1][w]&s->lout[a3][w]; U23[w]=s->lout[a2][w]&s->lout[a3][w];
                if(ind){ u64 all=U12[w]&U13[w]; U12[w]&=~all; U13[w]&=~all; U23[w]&=~all; } }
            if(!(U12[0]|U12[1]) || !(U13[0]|U13[1]) || !(U23[0]|U23[1])) continue;
            FOR_BITS(c12,U12) FOR_BITS(c13,U13) {
                if(c13==c12) continue;
                u64 T[NW]; T[0]=s->lout[c12][0]&s->lout[c13][0]; T[1]=s->lout[c12][1]&s->lout[c13][1];
                if(!(T[0]|T[1])) continue;
                FOR_BITS(c23,U23) {
                    if(c23==c12||c23==c13) continue;
                    cnt += __builtin_popcountll(T[0]&s->lout[c23][0])+__builtin_popcountll(T[1]&s->lout[c23][1]);
                }
            }
        }
    }
    return cnt;
}
API i64 cs_cubes_edge_sum(State*s,int ind){
    i64 tot=0; for(int a=0;a<s->n;a++){ FOR_BITS(b,s->lout[a]) { tot+=cubes_through(s,a,b,ind); } } return tot; }
API i64 cs_cubes_total(State*s,int ind){ return cubes_total(s,ind); }

/* ---------------- Forman curvature (diamonds as 2-cells) ---------------- */
static u64 g_opp[MAXN][NW];   /* scratch, always left zeroed */
static i64 forman_edge(State*s,int u,int v){
    u64 Au[NW]={0,0}, Av[NW]={0,0}, rows[NW]={0,0}; i64 nopp=0;
    FOR_BITS(k, s->lout[v]) {
        u64 M[NW]; M[0]=s->lout[u][0]&s->lin[k][0]; M[1]=s->lout[u][1]&s->lin[k][1]; CLRB(M,v);
        if(!(M[0]|M[1])) continue;
        SETB(Av,k);
        FOR_BITS(j2,M) { SETB(Au,j2); if(!BIT(g_opp[j2],k)){ SETB(g_opp[j2],k); nopp++; SETB(rows,j2);} }
    }
    FOR_BITS(p, s->lin[u]) {
        u64 M[NW]; M[0]=s->lout[p][0]&s->lin[v][0]; M[1]=s->lout[p][1]&s->lin[v][1]; CLRB(M,u);
        if(!(M[0]|M[1])) continue;
        SETB(Au,p);
        FOR_BITS(j2,M) { SETB(Av,j2); if(!BIT(g_opp[p],j2)){ SETB(g_opp[p],j2); nopp++; SETB(rows,p);} }
    }
    FOR_BITS(r,rows) { g_opp[r][0]=0; g_opp[r][1]=0; }
    i64 Sv = (i64)s->dplus[u]+s->dminus[u]-1 + s->dplus[v]+s->dminus[v]-1;
    return (i64)s->dc[u][v] + 2 - (Sv - popc2(Au) - popc2(Av) + nopp);
}
static i64 curv_total(State*s){
    i64 tot=0;
    for(int u=0;u<s->n;u++){ FOR_BITS(v, s->lout[u]) { i64 F=forman_edge(s,u,v); tot+=F*F; } }
    return tot;
}
API i64 cs_forman_edge(State*s,int u,int v){ if(!BIT(s->lout[u],v)) return -999999; return forman_edge(s,u,v); }

/* incremental bookkeeping of sum F(e)^2: links whose F can change in a move are marked, then re-evaluated */
static i64 g_mark[MAXN][MAXN]; static i64 g_stamp=0;
static int g_ma[MAXN*MAXN], g_mb[MAXN*MAXN], g_ex[MAXN*MAXN]; static int32_t g_old[MAXN*MAXN]; static int g_nm=0;
static inline void mark_edge(State*s,int a,int b,int existed){
    if(g_mark[a][b]==g_stamp) return;
    g_mark[a][b]=g_stamp; g_ma[g_nm]=a; g_mb[g_nm]=b; g_ex[g_nm]=existed; g_old[g_nm]=s->fe[a][b]; g_nm++;
}
/* (a,b) must currently be a link: marks all links incident to a or b and the opposite links of its diamonds */
static void mark_affected(State*s,int a,int b){
    FOR_BITS(k,s->lout[a]) { mark_edge(s,a,k,1); }
    FOR_BITS(p,s->lin[a]) { mark_edge(s,p,a,1); }
    FOR_BITS(k2,s->lout[b]) { mark_edge(s,b,k2,1); }
    FOR_BITS(p2,s->lin[b]) { mark_edge(s,p2,b,1); }
    FOR_BITS(k3,s->lout[b]) {
        u64 M[NW]; M[0]=s->lout[a][0]&s->lin[k3][0]; M[1]=s->lout[a][1]&s->lin[k3][1]; CLRB(M,b);
        FOR_BITS(j2,M) { mark_edge(s,j2,k3,1); }
    }
    FOR_BITS(p3,s->lin[a]) {
        u64 M[NW]; M[0]=s->lout[p3][0]&s->lin[b][0]; M[1]=s->lout[p3][1]&s->lin[b][1]; CLRB(M,a);
        FOR_BITS(j2,M) { mark_edge(s,p3,j2,1); }
    }
}
static void curv_update(State*s){
    i64 c=s->curv;
    for(int t=0;t<g_nm;t++){ int a=g_ma[t], b=g_mb[t];
        if(g_ex[t]) c -= (i64)g_old[t]*g_old[t];
        if(BIT(s->lout[a],b)){ i64 F=forman_edge(s,a,b); s->fe[a][b]=(int32_t)F; c+=F*F; }
    }
    s->curv=c;
}
static void curv_restore(State*s,i64 curv_old){
    for(int t=0;t<g_nm;t++){ if(g_ex[t]) s->fe[g_ma[t]][g_mb[t]]=g_old[t]; }
    s->curv=curv_old;
}

/* ---------------- link insertion / deletion on the Hasse digraph ---------------- */
static void add_link(State*s,int a,int b){
    if(s->track_b3i) s->n_b3i -= cubes_chord(s,a,b);
    dplus_change(s,a,1); dminus_change(s,b,1);
    SETB(s->lout[a],b); SETB(s->lin[b],a);
    s->n_link++; s->dc[a][b]=0; s->iso++;
    FOR_BITS(k, s->lout[b]) {
        int w=s->w2[a][k];
        if(w>0){
            u64 M[NW]; M[0]=s->lout[a][0]&s->lin[k][0]; M[1]=s->lout[a][1]&s->lin[k][1]; CLRB(M,b);
            FOR_BITS(m,M) { dc_add(s,a,m,1); dc_add(s,m,k,1); }
            dc_add(s,a,b,w); dc_add(s,b,k,w);
        }
        w2_change(s,a,k,1);
    }
    FOR_BITS(p, s->lin[a]) {
        int w=s->w2[p][b];
        if(w>0){
            u64 M[NW]; M[0]=s->lout[p][0]&s->lin[b][0]; M[1]=s->lout[p][1]&s->lin[b][1]; CLRB(M,a);
            FOR_BITS(m,M) { dc_add(s,p,m,1); dc_add(s,m,b,1); }
            dc_add(s,p,a,w); dc_add(s,a,b,w);
        }
        w2_change(s,p,b,1);
    }
    if(s->track_b3) s->n_b3 += cubes_through(s,a,b,0);
    if(s->track_b3i) s->n_b3i += cubes_through(s,a,b,1);
}
static void remove_link(State*s,int a,int b){
    if(s->track_b3) s->n_b3 -= cubes_through(s,a,b,0);
    if(s->track_b3i) s->n_b3i -= cubes_through(s,a,b,1);
    FOR_BITS(k, s->lout[b]) {
        int w=s->w2[a][k];
        if(w>1){
            u64 M[NW]; M[0]=s->lout[a][0]&s->lin[k][0]; M[1]=s->lout[a][1]&s->lin[k][1]; CLRB(M,b);
            FOR_BITS(m,M) { dc_add(s,a,m,-1); dc_add(s,m,k,-1); }
            dc_add(s,a,b,-(w-1)); dc_add(s,b,k,-(w-1));
        }
        w2_change(s,a,k,-1);
    }
    FOR_BITS(p, s->lin[a]) {
        int w=s->w2[p][b];
        if(w>1){
            u64 M[NW]; M[0]=s->lout[p][0]&s->lin[b][0]; M[1]=s->lout[p][1]&s->lin[b][1]; CLRB(M,a);
            FOR_BITS(m,M) { dc_add(s,p,m,-1); dc_add(s,m,b,-1); }
            dc_add(s,p,a,-(w-1)); dc_add(s,a,b,-(w-1));
        }
        w2_change(s,p,b,-1);
    }
    if(s->dc[a][b]!=0) s->err=1;
    s->iso--;
    CLRB(s->lout[a],b); CLRB(s->lin[b],a); s->n_link--;
    dplus_change(s,a,-1); dminus_change(s,b,-1);
    if(s->track_b3i) s->n_b3i += cubes_chord(s,a,b);
}

static inline double energy(const State*s){
    return s->eps*(double)s->n_dia + s->b_cap*(double)s->cap + s->b_link*(double)s->n_link
         - s->mu*(double)s->p_dia + s->b_ovl*(double)s->ovl + s->gam*(double)s->iso
         - s->nu*(double)s->n_b3 - s->nu_i*(double)s->n_b3i + s->lam*(double)s->curv;
}

/* ---------------- direct (from scratch) recomputation ---------------- */
static void rebuild_from_fut(State*s){
    int n=s->n;
    memset(s->past,0,sizeof(s->past)); memset(s->lout,0,sizeof(s->lout)); memset(s->lin,0,sizeof(s->lin));
    memset(s->dplus,0,sizeof(s->dplus)); memset(s->dminus,0,sizeof(s->dminus));
    memset(s->w2,0,sizeof(s->w2)); memset(s->dc,0,sizeof(s->dc));
    s->n_rel=0; s->n_link=0; s->n_dia=0; s->p_dia=0; s->ovl=0; s->cap=0; s->iso=0; s->n_over=0;
    for(int i=0;i<n;i++){ FOR_BITS(j,s->fut[i]) { SETB(s->past[j],i); } }
    for(int i=0;i<n;i++){ FOR_BITS(j,s->fut[i]) {
        s->n_rel++;
        if(((s->fut[i][0]&s->past[j][0])|(s->fut[i][1]&s->past[j][1]))==0){
            SETB(s->lout[i],j); SETB(s->lin[j],i); s->dplus[i]++; s->dminus[j]++; s->n_link++; }
    } }
    for(int a=0;a<n;a++){ FOR_BITS(b,s->lout[a]) { FOR_BITS(k,s->lout[b]) { s->w2[a][k]++; } } }
    for(int a=0;a<n;a++) for(int k=0;k<n;k++){ i64 w=s->w2[a][k];
        s->n_dia += w*(w-1)/2; s->p_dia += (w>=2); if(w>2) s->ovl += (w-2)*(w-2); }
    for(int v=0;v<n;v++){ int k=s->kappa;
        int e=s->dplus[v]>k?s->dplus[v]-k:0; s->cap+=(i64)e*e; s->n_over += (s->dplus[v]>k);
        e=s->dminus[v]>k?s->dminus[v]-k:0; s->cap+=(i64)e*e; s->n_over += (s->dminus[v]>k); }
    for(int a=0;a<n;a++){ FOR_BITS(b,s->lout[a]) {
        int d=0;
        FOR_BITS(k,s->lout[b]) { d+=s->w2[a][k]-1; }
        FOR_BITS(p,s->lin[a]) { d+=s->w2[p][b]-1; }
        s->dc[a][b]=d; if(d==0) s->iso++;
    } }
    s->n_b3=cubes_total(s,0); s->n_b3i=cubes_total(s,1);
    s->curv=0;
    for(int a=0;a<n;a++){ FOR_BITS(b,s->lout[a]) { i64 F=forman_edge(s,a,b); s->fe[a][b]=(int32_t)F; s->curv+=F*F; } }
}

API State* cs_new(void){ State*s=(State*)calloc(1,sizeof(State)); if(s){ s->n=2; s->kappa=3; s->beta=1.0; s->p_rel=0.5; cs_seed(s,1);} return s; }
API void cs_free(State*s){ free(s); }
static int valid_order(const State*s){
    int n=s->n;
    for(int i=0;i<n;i++){
        if(BIT(s->fut[i],i)) return 0;
        FOR_BITS(j,s->fut[i]) { if(j>=n) return 0; if(BIT(s->fut[j],i)) return 0; if(!subset2(s->fut[j],s->fut[i])) return 0; }
    }
    return 1;
}
API int cs_init(State*s,int n,const uint8_t*C){
    if(n<2||n>MAXN) return 1;
    s->n=n; memset(s->fut,0,sizeof(s->fut)); s->err=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(C[(size_t)i*n+j]) SETB(s->fut[i],j);
    if(!valid_order(s)) return 2;
    rebuild_from_fut(s); memset(s->stat,0,sizeof(s->stat));
    return 0;
}
API void cs_set_params(State*s,double eps,double b_cap,double b_link,double mu,double b_ovl,double gam,double nu,double lam,double nu_i,int kappa,int hard,double beta,double p_rel){
    s->eps=eps; s->b_cap=b_cap; s->b_link=b_link; s->mu=mu; s->b_ovl=b_ovl; s->gam=gam; s->nu=nu; s->lam=lam;
    s->kappa=kappa; s->hard=hard; s->beta=beta; s->p_rel=p_rel;
    s->nu_i=nu_i; s->track_b3=(nu!=0.0); s->track_b3i=(nu_i!=0.0); s->use_curv=(lam!=0.0);
    rebuild_from_fut(s);
}
API void cs_set_beta(State*s,double beta){ s->beta=beta; }
API double cs_energy(State*s){ return energy(s); }
API int cs_err(State*s){ return s->err; }
API void cs_get_C(State*s,uint8_t*out){ int n=s->n; for(int i=0;i<n;i++) for(int j=0;j<n;j++) out[(size_t)i*n+j]=(uint8_t)BIT(s->fut[i],j); }
API void cs_get_stats(State*s,i64*out){ for(int i=0;i<12;i++) out[i]=s->stat[i]; }
API void cs_reset_stats(State*s){ memset(s->stat,0,sizeof(s->stat)); }

static int lmax_of(State*s){
    int n=s->n; int cnt[MAXN+1]; int ord[MAXN]; int lev[MAXN]; int key[MAXN];
    memset(cnt,0,sizeof(cnt));
    for(int v=0;v<n;v++){ key[v]=popc2(s->past[v]); cnt[key[v]]++; }
    int pos=0; int start[MAXN+1];
    for(int k=0;k<=n;k++){ start[k]=pos; pos+=cnt[k]; }
    for(int v=0;v<n;v++){ ord[start[key[v]]++]=v; }
    int best=0;
    for(int t=0;t<n;t++){ int v=ord[t]; int l=1; FOR_BITS(u,s->lin[v]) { if(lev[u]+1>l) l=lev[u]+1; } lev[v]=l; if(l>best) best=l; }
    return best;
}
API void cs_measure(State*s,double*row){
    int n=s->n; int mdp=0,mdm=0,nmin=0,nmax=0;
    for(int v=0;v<n;v++){ if(s->dplus[v]>mdp) mdp=s->dplus[v]; if(s->dminus[v]>mdm) mdm=s->dminus[v];
        if(!(s->past[v][0]|s->past[v][1])) nmin++; if(!(s->fut[v][0]|s->fut[v][1])) nmax++; }
    if(!s->track_b3) s->n_b3=cubes_total(s,0);
    if(!s->track_b3i) s->n_b3i=cubes_total(s,1);
    if(!s->use_curv) s->curv=curv_total(s);
    row[0]=(double)s->n_rel; row[1]=(double)lmax_of(s); row[2]=(double)s->n_link; row[3]=(double)s->n_dia;
    row[4]=(double)s->p_dia; row[5]=(double)s->ovl; row[6]=(double)s->cap; row[7]=(double)s->iso;
    row[8]=(double)s->n_b3; row[9]=energy(s); row[10]=mdp; row[11]=mdm; row[12]=(double)s->curv;
    row[13]=nmin; row[14]=nmax; row[15]=(double)s->n_over; row[16]=(double)s->n_b3i;
}

/* full consistency check of the incremental state against a direct recomputation */
API int cs_check(State*s){
    if(s->err) return 900+s->err;
    if(!valid_order(s)) return 1;
    State*t=(State*)malloc(sizeof(State)); if(!t) return 99;
    memcpy(t,s,sizeof(State));
    rebuild_from_fut(t);
    int e=0; size_t nb=sizeof(u64)*NW*(size_t)s->n;
    if(memcmp(t->past,s->past,nb)) e=2;
    else if(memcmp(t->lout,s->lout,nb)) e=3;
    else if(memcmp(t->lin,s->lin,nb)) e=4;
    else if(memcmp(t->dplus,s->dplus,sizeof(int32_t)*(size_t)s->n)||memcmp(t->dminus,s->dminus,sizeof(int32_t)*(size_t)s->n)) e=5;
    else if(t->n_rel!=s->n_rel) e=6;
    else if(t->n_link!=s->n_link) e=7;
    else if(t->n_dia!=s->n_dia) e=8;
    else if(t->p_dia!=s->p_dia) e=9;
    else if(t->ovl!=s->ovl) e=10;
    else if(t->cap!=s->cap) e=11;
    else if(t->iso!=s->iso) e=12;
    else if(t->n_over!=s->n_over) e=13;
    else if(s->track_b3 && t->n_b3!=s->n_b3) e=14;
    else if(s->track_b3i && t->n_b3i!=s->n_b3i) e=20;
    else if(s->use_curv && t->curv!=s->curv) e=15;
    else {
        for(int a=0;a<s->n && !e;a++){
            if(memcmp(t->w2[a],s->w2[a],sizeof(int32_t)*(size_t)s->n)) e=16;
            FOR_BITS(b,s->lout[a]) { if(t->dc[a][b]!=s->dc[a][b]) e=17; if(s->use_curv && t->fe[a][b]!=s->fe[a][b]) e=19; }
        }
    }
    if(!e && s->hard && s->n_over>0) e=18;
    free(t);
    return e;
}

/* ---------------- moves ---------------- */
static int rel_move(State*s,int i,int j,int forced){
    int ra[2*MAXN+2], rb[2*MAXN+2], aa[2*MAXN+2], ab[2*MAXN+2]; int nr=0, na=0; int is_rem;
    if(BIT(s->lout[i],j)){
        is_rem=1; ra[nr]=i; rb[nr]=j; nr++;
        FOR_BITS(b, s->lout[j]) {
            u64 t[NW]; t[0]=s->fut[i][0]&s->past[b][0]; t[1]=s->fut[i][1]&s->past[b][1]; CLRB(t,j);
            if(!(t[0]|t[1])){ aa[na]=i; ab[na]=b; na++; }
        }
        FOR_BITS(a, s->lin[i]) {
            u64 t[NW]; t[0]=s->fut[a][0]&s->past[j][0]; t[1]=s->fut[a][1]&s->past[j][1]; CLRB(t,i);
            if(!(t[0]|t[1])){ aa[na]=a; ab[na]=j; na++; }
        }
    } else if(!BIT(s->fut[i],j) && !BIT(s->fut[j],i) && subset2(s->past[i],s->past[j]) && subset2(s->fut[j],s->fut[i])){
        is_rem=0; aa[na]=i; ab[na]=j; na++;
        u64 T[NW]; T[0]=s->lout[i][0]&s->fut[j][0]; T[1]=s->lout[i][1]&s->fut[j][1];
        FOR_BITS(b,T) { ra[nr]=i; rb[nr]=b; nr++; }
        T[0]=s->lin[j][0]&s->past[i][0]; T[1]=s->lin[j][1]&s->past[i][1];
        FOR_BITS(a,T) { ra[nr]=a; rb[nr]=j; nr++; }
    } else { s->stat[8]++; return 0; }
    s->stat[is_rem?2:0]++;
    if(s->hard && !forced){   /* cheap pre-check of the hard cap: only endpoints of added links can overflow */
        static int dpd[MAXN], dmd[MAXN]; int viol=0;
        for(int t=0;t<nr;t++){ dpd[ra[t]]--; dmd[rb[t]]--; }
        for(int t=0;t<na;t++){ dpd[aa[t]]++; dmd[ab[t]]++; }
        for(int t=0;t<na;t++){ if(s->dplus[aa[t]]+dpd[aa[t]]>s->kappa || s->dminus[ab[t]]+dmd[ab[t]]>s->kappa) viol=1; }
        for(int t=0;t<nr;t++){ dpd[ra[t]]=0; dmd[rb[t]]=0; }
        for(int t=0;t<na;t++){ dpd[aa[t]]=0; dmd[ab[t]]=0; }
        if(viol) return 0;
    }
    double e_old = energy(s); i64 curv_old=s->curv;
    if(s->use_curv){ g_stamp++; g_nm=0; for(int t=0;t<nr;t++) mark_affected(s,ra[t],rb[t]); }
    for(int t=0;t<nr;t++) remove_link(s,ra[t],rb[t]);
    for(int t=0;t<na;t++) add_link(s,aa[t],ab[t]);
    if(is_rem){ CLRB(s->fut[i],j); CLRB(s->past[j],i); s->n_rel--; }
    else { SETB(s->fut[i],j); SETB(s->past[j],i); s->n_rel++; }
    if(s->use_curv){ for(int t=0;t<na;t++) mark_edge(s,aa[t],ab[t],0); for(int t=0;t<na;t++) mark_affected(s,aa[t],ab[t]); curv_update(s); }
    int ok=1;
    if(!forced){
        if(s->hard && s->n_over>0) ok=0;
        else { double dE=energy(s)-e_old; if(dE>0.0){ if(rng_double(s)>=exp(-s->beta*dE)) ok=0; } }
    }
    if(!ok){
        for(int t=na-1;t>=0;t--) remove_link(s,aa[t],ab[t]);
        for(int t=nr-1;t>=0;t--) add_link(s,ra[t],rb[t]);
        if(is_rem){ SETB(s->fut[i],j); SETB(s->past[j],i); s->n_rel++; }
        else { CLRB(s->fut[i],j); CLRB(s->past[j],i); s->n_rel--; }
        if(s->use_curv) curv_restore(s,curv_old);
        return 0;
    }
    s->stat[is_rem?3:1]++;
    return 1;
}

static void sort_by_key(int*list,int*key,int m){
    for(int a=1;a<m;a++){ int lz=list[a], kz=key[a]; int b=a-1;
        while(b>=0 && key[b]>kz){ list[b+1]=list[b]; key[b+1]=key[b]; b--; }
        list[b+1]=lz; key[b+1]=kz; }
}
static int link_move(State*s,int x,int y,int forced){
    int n=s->n; u64 sf[MAXN][NW], sp[MAXN][NW];
    size_t nb=sizeof(u64)*NW*(size_t)n;
    if(BIT(s->lout[x],y)){
        s->stat[6]++;
        double e_old=energy(s); i64 curv_old=s->curv; i64 nrel_old=s->n_rel;
        memcpy(sf,s->fut,nb); memcpy(sp,s->past,nb);
        if(s->use_curv){ g_stamp++; g_nm=0; mark_affected(s,x,y); }
        remove_link(s,x,y);
        int list[MAXN], key[MAXN]; int m=0;
        u64 IP[NW]={sp[x][0],sp[x][1]}; SETB(IP,x);
        FOR_BITS(z,IP) { list[m]=z; key[m]=popc2(sf[z]); m++; }
        sort_by_key(list,key,m);
        for(int t=0;t<m;t++){ int z=list[t]; u64 f[NW]={0,0};
            FOR_BITS(c,s->lout[z]) { f[0]|=s->fut[c][0]; f[1]|=s->fut[c][1]; SETB(f,c); }
            s->fut[z][0]=f[0]; s->fut[z][1]=f[1]; }
        m=0; u64 IF[NW]={sf[y][0],sf[y][1]}; SETB(IF,y);
        FOR_BITS(w,IF) { list[m]=w; key[m]=popc2(sp[w]); m++; }
        sort_by_key(list,key,m);
        for(int t=0;t<m;t++){ int w=list[t]; u64 f[NW]={0,0};
            FOR_BITS(c,s->lin[w]) { f[0]|=s->past[c][0]; f[1]|=s->past[c][1]; SETB(f,c); }
            s->past[w][0]=f[0]; s->past[w][1]=f[1]; }
        i64 nr=0; for(int v=0;v<n;v++) nr+=popc2(s->fut[v]); s->n_rel=nr;
        if(s->use_curv) curv_update(s);
        int ok=1;
        if(!forced){
            if(s->hard && s->n_over>0) ok=0;
            else { double dE=energy(s)-e_old; if(dE>0.0){ if(rng_double(s)>=exp(-s->beta*dE)) ok=0; } }
        }
        if(!ok){ memcpy(s->fut,sf,nb); memcpy(s->past,sp,nb); s->n_rel=nrel_old; add_link(s,x,y); if(s->use_curv) curv_restore(s,curv_old); return 0; }
        s->stat[7]++; return 1;
    } else if(!BIT(s->fut[x],y) && !BIT(s->fut[y],x)){
        u64 IP[NW]={s->past[x][0],s->past[x][1]}; SETB(IP,x);
        u64 IF[NW]={s->fut[y][0],s->fut[y][1]}; SETB(IF,y);
        int suit=1;
        FOR_BITS(z,IP) { if((s->lout[z][0]&IF[0])|(s->lout[z][1]&IF[1])) suit=0; }
        if(!suit){ s->stat[8]++; return 0; }
        s->stat[4]++;
        if(s->hard && !forced && (s->dplus[x]+1>s->kappa || s->dminus[y]+1>s->kappa)) return 0;
        double e_old=energy(s); i64 curv_old=s->curv; i64 nrel_old=s->n_rel;
        memcpy(sf,s->fut,nb); memcpy(sp,s->past,nb);
        add_link(s,x,y);
        FOR_BITS(z,IP) { s->fut[z][0]|=IF[0]; s->fut[z][1]|=IF[1]; }
        FOR_BITS(w,IF) { s->past[w][0]|=IP[0]; s->past[w][1]|=IP[1]; }
        i64 nr=0; for(int v=0;v<n;v++) nr+=popc2(s->fut[v]); s->n_rel=nr;
        if(s->use_curv){ g_stamp++; g_nm=0; mark_edge(s,x,y,0); mark_affected(s,x,y); curv_update(s); }
        int ok=1;
        if(!forced){
            if(s->hard && s->n_over>0) ok=0;
            else { double dE=energy(s)-e_old; if(dE>0.0){ if(rng_double(s)>=exp(-s->beta*dE)) ok=0; } }
        }
        if(!ok){ memcpy(s->fut,sf,nb); memcpy(s->past,sp,nb); s->n_rel=nrel_old; remove_link(s,x,y); if(s->use_curv) curv_restore(s,curv_old); return 0; }
        s->stat[5]++; return 1;
    }
    s->stat[8]++; return 0;
}
static inline void step(State*s){
    int n=s->n; int i=rng_int(s,n); int j=rng_int(s,n-1); if(j>=i) j++;
    s->stat[9]++;
    if(rng_double(s) < s->p_rel) rel_move(s,i,j,0); else link_move(s,i,j,0);
}
API void cs_run(State*s,i64 nmoves){ for(i64 t=0;t<nmoves;t++) step(s); }
/* forced (unconditional) application of a move, for exhaustive enumeration */
API int cs_apply(State*s,int type,int i,int j){ return type==0 ? rel_move(s,i,j,1) : link_move(s,i,j,1); }

API int cs_trace(State*s,int nmeas,i64 moves_per_meas,double*out,int snap_every,uint8_t*snaps,int max_snaps,int check_every){
    int ns=0; int n=s->n;
    for(int m=0;m<nmeas;m++){
        for(i64 t=0;t<moves_per_meas;t++) step(s);
        cs_measure(s,out+(size_t)m*NCOL);
        if(snap_every>0 && ((m+1)%snap_every==0) && ns<max_snaps){ cs_get_C(s,snaps+(size_t)ns*n*n); ns++; }
        if(check_every>0 && ((m+1)%check_every==0)){ int e=cs_check(s); if(e) return e; }
        if(s->err) return 900+s->err;
    }
    return 0;
}

/* ---------------- tiny-N state codes and histograms ---------------- */
API u64 cs_code(State*s){
    int n=s->n; u64 code=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++){ if(i==j) continue; int p=i*(n-1)+(j<i?j:j-1); if(BIT(s->fut[i],j)) code|=(1ULL<<p); }
    return code;
}
API int cs_load_code(State*s,int n,u64 code){
    if(n<2||n>8) return 1;
    s->n=n; memset(s->fut,0,sizeof(s->fut)); s->err=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++){ if(i==j) continue; int p=i*(n-1)+(j<i?j:j-1); if((code>>p)&1ULL) SETB(s->fut[i],j); }
    if(!valid_order(s)) return 2;
    rebuild_from_fut(s);
    return 0;
}
API int cs_hist(State*s,i64 nsamples,i64 thin,i64*hist){
    if(s->n>5) return 1;
    for(i64 k=0;k<nsamples;k++){ for(i64 t=0;t<thin;t++) step(s); hist[cs_code(s)]++; }
    return s->err;
}
/* one-step kernel sampling (n<=8): from the state `code` perform ONE ordinary Metropolis step, record the code of
   the resulting state, and reload the source state whenever the step was accepted.  Uses exactly the production
   step() (pair selection, move choice, hard-cap test, accept/reject, roll-back). */
API int cs_onestep(State*s,int n,u64 code,i64 nsamples,u64*out){
    if(n<2||n>8) return 1;
    if(cs_load_code(s,n,code)) return 2;
    for(i64 k=0;k<nsamples;k++){
        i64 a0=s->stat[1]+s->stat[3]+s->stat[5]+s->stat[7];
        step(s);
        out[k]=cs_code(s);
        if(s->err) return 900+s->err;
        if(s->stat[1]+s->stat[3]+s->stat[5]+s->stat[7]!=a0){ if(cs_load_code(s,n,code)) return 3; }
        else if(out[k]!=code) return 4;
    }
    return cs_check(s);
}
"""

_LIB = None


def build_engine() -> Path:
    """Compile the C engine with gcc into _build/c2/.  Any failure is fatal (no fallback)."""
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256(C_SRC.encode("utf-8")).hexdigest()[:16]
    ext = ".dll" if os.name == "nt" else ".so"
    lib_path = BUILD_DIR / f"lemma_c_mcmc_{h}{ext}"
    if lib_path.exists():
        return lib_path
    gcc = shutil.which("gcc")
    if gcc is None and Path("C:/Strawberry/c/bin/gcc.exe").exists():
        gcc = "C:/Strawberry/c/bin/gcc.exe"
    if gcc is None:
        raise RuntimeError("FATAL: gcc not found on PATH; the C engine is mandatory (no fallback physics).")
    src = BUILD_DIR / f"lemma_c_mcmc_{h}.c"
    src.write_text(C_SRC, encoding="utf-8")
    tmp = BUILD_DIR / f"lemma_c_mcmc_{h}_{os.getpid()}{ext}"
    cmd = [gcc, "-O2", "-shared", "-static", "-static-libgcc", "-o", str(tmp), str(src)]
    if os.name != "nt":
        cmd.insert(2, "-fPIC")
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not tmp.exists():
        raise RuntimeError("FATAL: gcc failed to build the C engine:\n" + res.stdout + "\n" + res.stderr)
    try:
        os.replace(tmp, lib_path)
    except OSError:
        if not lib_path.exists():
            raise
        tmp.unlink(missing_ok=True)
    return lib_path


def get_lib():
    global _LIB
    if _LIB is not None:
        return _LIB
    path = build_engine()
    try:
        lib = ctypes.CDLL(str(path))
    except OSError as exc:
        raise RuntimeError(f"FATAL: could not load compiled engine {path}: {exc}") from exc
    vp, i32, i64, u64, dbl = ctypes.c_void_p, ctypes.c_int, ctypes.c_int64, ctypes.c_uint64, ctypes.c_double
    pu8 = ctypes.POINTER(ctypes.c_uint8)
    pd = ctypes.POINTER(ctypes.c_double)
    pi64 = ctypes.POINTER(ctypes.c_int64)
    sig = {
        "cs_new": (vp, []), "cs_free": (None, [vp]), "cs_seed": (None, [vp, u64]),
        "cs_init": (i32, [vp, i32, pu8]),
        "cs_set_params": (None, [vp] + [dbl] * 9 + [i32, i32, dbl, dbl]),
        "cs_set_beta": (None, [vp, dbl]), "cs_energy": (dbl, [vp]), "cs_err": (i32, [vp]),
        "cs_get_C": (None, [vp, pu8]), "cs_get_stats": (None, [vp, pi64]), "cs_reset_stats": (None, [vp]),
        "cs_measure": (None, [vp, pd]), "cs_check": (i32, [vp]), "cs_run": (None, [vp, i64]),
        "cs_apply": (i32, [vp, i32, i32, i32]),
        "cs_trace": (i32, [vp, i32, i64, pd, i32, pu8, i32, i32]),
        "cs_code": (u64, [vp]), "cs_load_code": (i32, [vp, i32, u64]), "cs_hist": (i32, [vp, i64, i64, pi64]),
        "cs_cubes_edge_sum": (i64, [vp, i32]), "cs_cubes_total": (i64, [vp, i32]), "cs_forman_edge": (i64, [vp, i32, i32]),
        "cs_onestep": (i32, [vp, i32, u64, i64, ctypes.POINTER(ctypes.c_uint64)]),
    }
    for name, (res, args) in sig.items():
        fn = getattr(lib, name)
        fn.restype = res
        fn.argtypes = args
    _LIB = lib
    return lib


PARAM_KEYS = ["eps", "b_cap", "b_link", "mu", "b_ovl", "gam", "nu", "lam", "nu_i"]
BASE_PARAMS = dict(eps=0.0, b_cap=0.0, b_link=0.0, mu=0.0, b_ovl=0.0, gam=0.0, nu=0.0, lam=0.0, nu_i=0.0,
                   kappa=3, hard=0, beta=1.0, p_rel=0.5)


class Chain:
    """Thin ctypes wrapper around one C State."""

    def __init__(self, C=None, params=None, seed=1):
        self.lib = get_lib()
        self.h = self.lib.cs_new()
        if not self.h:
            raise MemoryError("cs_new failed")
        self.params = dict(BASE_PARAMS)
        if params:
            self.params.update(params)
        self.n = 2
        if C is not None:
            self.load(C)
        self.set_params(self.params)
        self.lib.cs_seed(self.h, ctypes.c_uint64(int(seed) & 0xFFFFFFFFFFFFFFFF))

    def __del__(self):
        lib, h = getattr(self, "lib", None), getattr(self, "h", None)
        if lib is not None and h:
            lib.cs_free(h)
            self.h = None

    def load(self, C):
        C8 = np.ascontiguousarray(C, dtype=np.uint8)
        n = C8.shape[0]
        rc = self.lib.cs_init(self.h, n, C8.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)))
        if rc != 0:
            raise ValueError(f"cs_init rejected the matrix (code {rc}): not a strict partial order or bad size")
        self.n = n

    def load_code(self, n, code):
        rc = self.lib.cs_load_code(self.h, n, ctypes.c_uint64(int(code)))
        if rc != 0:
            raise ValueError(f"cs_load_code failed ({rc})")
        self.n = n

    def set_params(self, p):
        self.params.update(p)
        q = self.params
        self.lib.cs_set_params(self.h, q["eps"], q["b_cap"], q["b_link"], q["mu"], q["b_ovl"], q["gam"], q["nu"],
                               q["lam"], q["nu_i"], int(q["kappa"]), int(q["hard"]), q["beta"], q["p_rel"])

    def set_beta(self, beta):
        self.params["beta"] = beta
        self.lib.cs_set_beta(self.h, beta)

    def run(self, nmoves):
        self.lib.cs_run(self.h, int(nmoves))

    def measure(self):
        row = np.zeros(NCOL)
        self.lib.cs_measure(self.h, row.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        return row

    def energy(self):
        return float(self.lib.cs_energy(self.h))

    def check(self):
        return int(self.lib.cs_check(self.h))

    def get_C(self):
        out = np.zeros((self.n, self.n), dtype=np.uint8)
        self.lib.cs_get_C(self.h, out.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)))
        return out.astype(bool)

    def stats(self):
        out = np.zeros(12, dtype=np.int64)
        self.lib.cs_get_stats(self.h, out.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)))
        return out

    def reset_stats(self):
        self.lib.cs_reset_stats(self.h)

    def apply(self, typ, i, j):
        return int(self.lib.cs_apply(self.h, typ, i, j))

    def code(self):
        return int(self.lib.cs_code(self.h))

    def trace(self, nmeas, moves_per_meas, snap_every=0, check_every=0):
        out = np.zeros((nmeas, NCOL))
        nsn = (nmeas // snap_every) if snap_every > 0 else 0
        snaps = np.zeros((max(nsn, 1), self.n, self.n), dtype=np.uint8)
        rc = self.lib.cs_trace(self.h, nmeas, int(moves_per_meas), out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                               snap_every, snaps.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), nsn, check_every)
        return rc, out, snaps[:nsn].astype(bool)

    def hist(self, nsamples, thin, nbits):
        h = np.zeros(1 << nbits, dtype=np.int64)
        rc = self.lib.cs_hist(self.h, int(nsamples), int(thin), h.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)))
        return rc, h


# =============================================================================
# POSET GENERATORS (references and initial conditions)
# =============================================================================
def closure(A):
    C = np.array(A, dtype=bool)
    for k in range(C.shape[0]):
        C |= np.outer(C[:, k], C[k, :])
    return C


def links_of(C):
    Ci = C.astype(np.int64)
    return C & ((Ci @ Ci) == 0)


def is_strict_order(C):
    Ci = C.astype(np.int64)
    if np.any(np.diag(C)) or np.any(C & C.T):
        return False
    return not np.any(((Ci @ Ci) > 0) & ~C)


def gen_antichain(N):
    return np.zeros((N, N), dtype=bool)


def gen_chain(N):
    return np.triu(np.ones((N, N), dtype=bool), 1)


def gen_kr(N, rng):
    """Three-layer Kleitman-Rothschild order: layers N/4, N/2, N/4; adjacent-layer relations iid 1/2;
    every bottom element below every top element (class A(X1,X2,X3) of HRSS Sec. 2.2)."""
    n1 = N // 4
    n2 = N // 2
    A = np.zeros((N, N), dtype=bool)
    A[:n1, n1:n1 + n2] = rng.random((n1, n2)) < 0.5
    A[n1:n1 + n2, n1 + n2:] = rng.random((n2, N - n1 - n2)) < 0.5
    A[:n1, n1 + n2:] = True
    return A


def gen_bilayer(N, rng):
    n1 = N // 2
    A = np.zeros((N, N), dtype=bool)
    A[:n1, n1:] = rng.random((n1, N - n1)) < 0.5
    return A


def gen_sprinkle(N, d, rng):
    """N points uniform in the Alexandrov interval |t|+|x|<1 of d-dimensional Minkowski space; causal order."""
    ts, xs = [], []
    have = 0
    while have < N:
        m = max(64, 8 * (N - have) * d)
        t = rng.uniform(-1.0, 1.0, size=m)
        x = rng.uniform(-1.0, 1.0, size=(m, d - 1))
        keep = np.abs(t) + np.sqrt((x * x).sum(axis=1)) < 1.0
        ts.append(t[keep])
        xs.append(x[keep])
        have += int(keep.sum())
    t = np.concatenate(ts)[:N]
    x = np.concatenate(xs)[:N]
    dt = t[None, :] - t[:, None]
    dx2 = np.zeros((N, N))
    for k in range(d - 1):          # coordinate by coordinate: O(N^2) memory instead of O(N^2 d)
        dk = x[None, :, k] - x[:, None, k]
        dx2 += dk * dk
    return (dt > 0) & (dt * dt > dx2)


def grid_dims(N, d):
    """Most balanced factorisation of N into d factors >= 2 (exact if one exists, else largest product <= N)."""
    best = None

    def rec(prefix, start, remaining, depth):
        nonlocal best
        if depth == d - 1:
            if remaining >= start:
                cand = prefix + [remaining]
                score = cand[-1] / cand[0]
                if best is None or score < best[0]:
                    best = (score, cand)
            return
        a = start
        while a ** (d - depth) <= remaining:
            if remaining % a == 0:
                rec(prefix + [a], a, remaining // a, depth + 1)
            a += 1

    M = N
    while best is None and M >= 2 ** d:
        rec([], 2, M, 0)
        if best is None:
            M -= 1
    if best is None:
        raise ValueError(f"no grid of dimension {d} fits in N={N}")
    return best[1]


def gen_grid(dims, N=None):
    """Product order of chains [a1]x...x[ad]; padded with isolated elements up to N."""
    pts = np.array(list(itertools.product(*[range(a) for a in dims])), dtype=np.int64)
    le = np.all(pts[:, None, :] <= pts[None, :, :], axis=2)
    C0 = le & ~np.eye(len(pts), dtype=bool)
    n = len(pts)
    N = n if N is None else N
    C = np.zeros((N, N), dtype=bool)
    C[:n, :n] = C0
    return C


def gen_xladder(N, w):
    """Crossed ladder: layers of w elements, complete bipartite K_{w,w} links between consecutive layers."""
    nl = N // w
    A = np.zeros((N, N), dtype=bool)
    for t in range(nl - 1):
        A[t * w:(t + 1) * w, (t + 1) * w:(t + 2) * w] = True
    return closure(A)


def gen_tower(N, mods, gens):
    """Cayley tower: layer = abelian group prod Z_mods; (t,g) -> (t+1, g+s), s in gens.  Padded with isolated."""
    G = list(itertools.product(*[range(m) for m in mods]))
    idx = {g: i for i, g in enumerate(G)}
    w = len(G)
    nl = N // w
    A = np.zeros((N, N), dtype=bool)
    for t in range(nl - 1):
        for g in G:
            for s in gens:
                h = tuple((a + b) % m for a, b, m in zip(g, s, mods))
                A[t * w + idx[g], (t + 1) * w + idx[h]] = True
    return closure(A)


def gen_tree(N):
    A = np.zeros((N, N), dtype=bool)
    for v in range(1, N):
        A[(v - 1) // 2, v] = True
    return closure(A)


def gen_graph_order(N, p, rng):
    """Random graph order G(N,p) (transitive percolation): i<j in label order related w.p. p, then closure."""
    A = np.triu(rng.random((N, N)) < p, 1)
    return closure(A)


def gen_layered(N, k, rng):
    """Random bounded-degree layered poset: layers of width w=round(sqrt(N)); consecutive layers joined by the
    union of k random perfect matchings (all link degrees <= k)."""
    w = max(2, int(round(math.sqrt(N))))
    nl = N // w
    A = np.zeros((N, N), dtype=bool)
    for t in range(nl - 1):
        for _ in range(k):
            perm = rng.permutation(w)
            A[t * w + np.arange(w), (t + 1) * w + perm] = True
    rem = N - nl * w
    if rem > 0 and nl >= 1:
        for r in range(rem):
            A[(nl - 1) * w + (r % w), nl * w + r] = True
    return closure(A)


def prune_to_cap(C, kappa, rng):
    """Delete random Hasse edges until every link degree is <= kappa, then re-close.  (A sub-digraph of a
    transitive reduction is its own transitive reduction, so the result respects the cap.)"""
    L = links_of(C)
    N = L.shape[0]
    for v in rng.permutation(N):
        out = np.flatnonzero(L[v])
        if out.size > kappa:
            L[v, rng.choice(out, size=out.size - kappa, replace=False)] = False
    for v in rng.permutation(N):
        inn = np.flatnonzero(L[:, v])
        if inn.size > kappa:
            L[rng.choice(inn, size=inn.size - kappa, replace=False), v] = False
    return closure(L)


def relabel(C, rng):
    p = rng.permutation(C.shape[0])
    return C[np.ix_(p, p)]


TOWER_K3 = ((2, 4), ((0, 0), (1, 0), (0, 1)))
TOWER_K4 = ((2, 2, 4), ((0, 0, 0), (1, 0, 0), (0, 0, 1), (0, 1, 1)))

REF_CLASSES = ["sprinkle2", "sprinkle3", "sprinkle4", "grid2", "grid3", "grid4", "kr", "bilayer",
               "ladder2", "ladder3", "xladder2", "xladder3", "xladder4", "xladder5", "tower_k3", "tree",
               "graph_order", "layered3", "chain", "antichain"]
STOCHASTIC_REFS = {"sprinkle2", "sprinkle3", "sprinkle4", "kr", "bilayer", "graph_order", "layered3"}


def gen_reference(name, N, rng):
    if name.startswith("sprinkle"):
        return gen_sprinkle(N, int(name[-1]), rng)
    if name.startswith("grid"):
        return gen_grid(grid_dims(N, int(name[-1])), N)
    if name == "kr":
        return gen_kr(N, rng)
    if name == "bilayer":
        return gen_bilayer(N, rng)
    if name == "ladder2":
        return gen_grid([2, N // 2], N)
    if name == "ladder3":
        return gen_grid([3, N // 3], N)
    if name.startswith("xladder"):
        return gen_xladder(N, int(name[7:]))
    if name == "tower_k3":
        return gen_tower(N, *TOWER_K3)
    if name == "tower_k4":
        return gen_tower(N, *TOWER_K4)
    if name == "tree":
        return gen_tree(N)
    if name == "graph_order":
        return gen_graph_order(N, 0.5, rng)
    if name == "layered3":
        return gen_layered(N, 3, rng)
    if name == "chain":
        return gen_chain(N)
    if name == "antichain":
        return gen_antichain(N)
    if name == "cubes":
        nb = N // 8
        C = np.zeros((N, N), dtype=bool)
        B = gen_grid([2, 2, 2])
        for b in range(nb):
            C[8 * b:8 * b + 8, 8 * b:8 * b + 8] = B
        return C
    raise ValueError(name)


# =============================================================================
# ESTIMATORS
# =============================================================================
_DGRID = np.linspace(1.0, D_CLIP, 15001)
_FGRID = np.exp(gammaln(_DGRID + 1) + gammaln(_DGRID / 2) - gammaln(1.5 * _DGRID)) / 2.0


def mm_f(d):
    """Myrheim-Meyer ordering fraction of an Alexandrov interval in d-dim Minkowski space."""
    return float(np.exp(gammaln(d + 1) + gammaln(d / 2) - gammaln(1.5 * d)) / 2.0)


def dmm_from_R(R):
    """Myrheim-Meyer dimension of an ordering fraction, saturating at D_CLIP for R <= f(D_CLIP) (including R = 0).
    A missing or non-finite ordering fraction is an error, never a number."""
    if R is None or not math.isfinite(R):
        raise ValueError("dmm_from_R: ordering fraction is None or not finite")
    if R <= _FGRID[-1]:
        return D_CLIP
    if R >= 1.0:
        return 1.0
    return float(np.interp(R, _FGRID[::-1], _DGRID[::-1]))


def dmm_saturated(R):
    return bool(R <= _FGRID[-1])


INT_BINS = [(2, 4), (4, 8), (8, 16), (16, 32), (32, 64), (64, 128)]
INT_BINS_LONG = INT_BINS + [(128, 256), (256, 512), (512, 1024)]
MIN_PAIRS = 5        # intervals per configuration (per snapshot on average) for a bin to be usable
MIN_DEN = 10         # pairs of interior elements per configuration (per snapshot on average) for a bin to be usable
SIGMAS = np.logspace(-1, 3, 41)


def heavy_obs(C, row):
    """Full label-invariant observable vector of one configuration.  `row` is the C-engine measurement row."""
    N = C.shape[0]
    Ci = C.astype(np.int64)
    C2 = Ci @ Ci
    L = C & (C2 == 0)
    n_rel = int(C.sum())
    n_link = int(L.sum())
    o = {}
    R = 2.0 * n_rel / (N * (N - 1))
    o["R"] = R
    o["d_mm"] = dmm_from_R(R)
    # ---- height layers
    order = np.argsort(C.sum(axis=0), kind="stable")
    lev = np.ones(N, dtype=np.int64)
    for v in order:
        p = np.flatnonzero(L[:, v])
        if p.size:
            lev[v] = 1 + lev[p].max()
    lmax = int(lev.max())
    sizes = np.bincount(lev)[1:]
    la, lb = np.nonzero(L)
    o["Lmax"] = lmax
    o["h_frac"] = lmax / N
    o["max_layer_frac"] = float(sizes.max()) / N
    o["skip_frac"] = float(np.mean(lev[lb] - lev[la] > 1)) if n_link else 0.0
    # ---- link degrees
    dp = L.sum(axis=1)
    dm = L.sum(axis=0)
    o["link_deg"] = n_link / N
    o["maxdeg"] = int(max(dp.max(), dm.max()))
    o["deg_sd"] = float(np.std(dp + dm))
    o["frac_isolated"] = float(np.mean((C.sum(axis=0) + C.sum(axis=1)) == 0))
    o["min_frac"] = float(row[CI["n_min"]]) / N
    o["max_frac"] = float(row[CI["n_max"]]) / N
    # ---- M10 loop content (from the engine row)
    o["p_dia_per"] = float(row[CI["p_dia"]]) / N
    o["n_dia_per"] = float(row[CI["n_dia"]]) / N
    o["ovl_per"] = float(row[CI["ovl"]]) / N
    o["iso_frac"] = float(row[CI["iso"]]) / n_link if n_link else 1.0
    o["b3_per"] = float(row[CI["n_b3"]]) / N
    o["b3i_per"] = float(row[CI["n_b3i"]]) / N
    o["curv_per_link"] = float(row[CI["curv"]]) / n_link if n_link else 0.0
    # ---- order intervals: abundances and scale dependence of the Myrheim-Meyer dimension
    C3 = C2 @ Ci
    nint = C2[C]
    rint = C3[C]
    Nk = np.bincount(nint, minlength=max(N - 1, 8))
    o["Nk"] = [int(x) for x in Nk[:8]]
    # raw per-bin data for the calibrated interval test (pooled later; nothing is clipped):
    #   bins_raw[b] = [number of intervals, relations inside them, pairs of interior elements inside them]
    # legacy per-configuration values (clipped at D_CLIP when a bin has no interior relation) are used ONLY by the
    # nearest-reference heuristic and by the emulation of the withdrawn acceptance rule.
    dbins, pop, raw = [], 0, []
    for lo, hi in INT_BINS:
        sel = (nint >= lo) & (nint < hi)
        cnt = int(sel.sum())
        den = int((nint[sel] * (nint[sel] - 1) // 2).sum()) if cnt else 0
        num = int(rint[sel].sum()) if cnt else 0
        raw.append([cnt, num, den])
        if cnt >= MIN_PAIRS:
            dbins.append(dmm_from_R(num / den))
            pop += 1
        else:
            dbins.append(None)
    o["bins_raw"] = raw
    o["dmm_bins"] = dbins
    o["int_bins_pop"] = pop
    vals = [x for x in dbins if x is not None]
    o["dmm_int_mean"] = float(np.mean(vals)) if vals else None
    o["dmm_dev"] = float(max(abs(x - o["d_mm"]) for x in vals)) if vals else None
    o["int_frac"] = float(np.mean(nint >= 2)) if nint.size else 0.0
    # ---- undirected Hasse graph: components, spectral dimension, diameter, ball growth
    A = L | L.T
    ncomp, lab = connected_components(csr_matrix(A), directed=False)
    cs = np.bincount(lab)
    idx = np.flatnonzero(lab == int(np.argmax(cs)))
    o["n_comp"] = int(ncomp)
    o["giant_frac"] = len(idx) / N
    o["ds_curve"] = None
    o["ds_peak"] = None
    o["ds_sigma_peak"] = None
    o["diam"] = None
    o["mean_dist"] = None
    o["ball_dim"] = None
    if len(idx) >= 4:
        Ag = A[np.ix_(idx, idx)].astype(float)
        deg = Ag.sum(axis=1)
        dinv = 1.0 / np.sqrt(deg)
        Lap = np.eye(len(idx)) - dinv[:, None] * Ag * dinv[None, :]
        lam = np.clip(np.linalg.eigvalsh(Lap), 0.0, None)
        w = np.exp(-np.outer(SIGMAS, lam))
        dS = 2.0 * SIGMAS * (w * lam[None, :]).sum(axis=1) / w.sum(axis=1)
        o["ds_curve"] = [float(x) for x in dS]
        k = int(np.argmax(dS))
        o["ds_peak"] = float(dS[k])
        o["ds_sigma_peak"] = float(SIGMAS[k])
        dist = shortest_path(csr_matrix(Ag), method="D", directed=False, unweighted=True)
        diam = int(dist.max())
        o["diam"] = diam
        o["mean_dist"] = float(dist[np.triu_indices(len(idx), 1)].mean())
        rs = np.arange(1, diam + 1)
        balls = np.array([float((dist <= r).sum()) / len(idx) for r in rs])
        ok = balls <= 0.5 * len(idx)
        if ok.sum() >= 2:
            o["ball_dim"] = float(np.polyfit(np.log(rs[ok]), np.log(balls[ok]), 1)[0])
    o["layer_sizes"] = [int(x) for x in sizes]
    return o


FEATS = ["R", "h_frac", "link_deg", "maxdeg_frac", "skip_frac", "max_layer_frac", "p_dia_log", "ovl_log",
         "iso_frac", "b3_log", "int_frac", "dmm_int_mean", "giant_frac", "ds_peak", "diam_frac"]


def feature_vector(o, N):
    return np.array([
        o["R"], o["h_frac"], o["link_deg"], o["maxdeg"] / N, o["skip_frac"], o["max_layer_frac"],
        math.log1p(o["p_dia_per"]), math.log1p(o["ovl_per"]), o["iso_frac"], math.log1p(o["b3_per"]),
        o["int_frac"], D_CLIP if o["dmm_int_mean"] is None else o["dmm_int_mean"], o["giant_frac"],
        0.0 if o["ds_peak"] is None else o["ds_peak"], 0.0 if o["diam"] is None else o["diam"] / N,
    ], dtype=float)


SCALAR_KEYS = ["R", "d_mm", "Lmax", "h_frac", "max_layer_frac", "skip_frac", "link_deg", "maxdeg", "deg_sd",
               "frac_isolated", "min_frac", "max_frac", "p_dia_per", "n_dia_per", "ovl_per", "iso_frac", "b3_per",
               "b3i_per", "curv_per_link", "int_bins_pop", "dmm_int_mean", "dmm_dev", "int_frac", "n_comp", "giant_frac",
               "ds_peak", "ds_sigma_peak", "diam", "mean_dist", "ball_dim"]


def aggregate_heavy(obs_list, N):
    """Mean / sd over a list of heavy_obs dicts (None entries skipped, availability recorded)."""
    agg = {}
    for k in SCALAR_KEYS:
        vals = [o[k] for o in obs_list if o[k] is not None]
        if vals:
            agg[k] = [rnd(np.mean(vals)), rnd(np.std(vals)), len(vals)]
        else:
            agg[k] = [None, None, 0]
    nk = np.array([o["Nk"] + [0] * (8 - len(o["Nk"])) for o in obs_list], dtype=float)
    agg["Nk_per_N"] = [rnd(x / N) for x in nk.mean(axis=0)]
    agg["Nk_per_N_sd"] = [rnd(x / N) for x in nk.std(axis=0)]
    curves = [o["ds_curve"] for o in obs_list if o["ds_curve"] is not None]
    agg["ds_curve"] = [rnd(x, 3) for x in np.mean(curves, axis=0)] if curves else None
    nb = len(INT_BINS)
    agg["dmm_bins"] = []
    for b in range(nb):
        vals = [o["dmm_bins"][b] for o in obs_list if o["dmm_bins"][b] is not None]
        agg["dmm_bins"].append([rnd(np.mean(vals)), len(vals)] if vals else [None, 0])
    # pooled raw counts per interval-size bin over the configurations: [intervals, relations inside, interior pairs]
    agg["bins_sum"] = np.sum([o["bins_raw"] for o in obs_list], axis=0).astype(np.int64).tolist()
    agg["nsnap"] = len(obs_list)
    feats = np.array([feature_vector(o, N) for o in obs_list])
    agg["feat"] = [rnd(x) for x in feats.mean(axis=0)]
    agg["feat_sd"] = [rnd(x) for x in feats.std(axis=0)]
    return agg


def rnd(x, sig=5):
    """Round to `sig` significant digits.  None stays None (a declared missing value).  A NON-FINITE number is
    turned into None AND counted in NONFINITE (the count is reported in the receipt, never silently dropped)."""
    if x is None:
        return None
    x = float(x)
    if not math.isfinite(x):
        NONFINITE["count"] += 1
        return None
    if x == 0.0:
        return 0.0
    return float(f"{x:.{sig}g}")


def tau_int(x):
    """Integrated autocorrelation time (in samples), Sokal automatic window c=5.  None if the series is frozen."""
    x = np.asarray(x, dtype=float)
    n = len(x)
    xm = x - x.mean()
    var = float(np.mean(xm * xm))
    if n < 8 or var <= 1e-300:
        return None
    f = np.fft.rfft(xm, 2 * n)
    acf = np.fft.irfft(f * np.conj(f))[:n] / (var * n)
    tau = 0.5
    for W in range(1, n // 2):
        tau += acf[W]
        if W >= 5.0 * tau:
            break
    return float(max(tau, 0.5))


MIN_TAU_MULT = 20.0   # a series must be at least this many integrated autocorrelation times long to carry an error


def mean_err(x):
    """(mean, standard error, tau_int in samples).  The error is None ("not determined") when the series has no
    variance in the window (frozen or constant) or is shorter than MIN_TAU_MULT * tau_int; it is never 0.0 by
    default."""
    x = np.asarray(x, dtype=float)
    t = tau_int(x)
    if t is None:
        return float(x.mean()), None, None
    if len(x) < MIN_TAU_MULT * t:
        return float(x.mean()), None, t
    return float(x.mean()), float(np.std(x)) * math.sqrt(2.0 * t / len(x)), t


def gelman_rubin(series):
    """Classic potential scale reduction factor over M chains of equal length n.  Callers must pass only chains
    that accepted moves in the window (frozen chains are excluded before this function is reached).  Returns None
    (undefined, counted as NOT converged) if fewer than two chains are given or if the within-chain variance
    vanishes while the chain means differ; returns 1.0 if every chain is constant at the SAME value (an observable
    that is constant on the visited states, e.g. E = 0 for F0)."""
    arr = np.asarray(series, dtype=float)
    if arr.ndim != 2 or arr.shape[0] < 2:
        return None
    M, n = arr.shape
    W = float(np.mean(np.var(arr, axis=1, ddof=1)))
    Bn = float(np.var(arr.mean(axis=1), ddof=1))
    if W <= 1e-300:
        return 1.0 if Bn <= 1e-300 else None
    return math.sqrt(((n - 1.0) / n * W + Bn) / W)


# =============================================================================
# PYTHON REFERENCE IMPLEMENTATION (independent of the C engine; from definitions)
# =============================================================================
def py_counters(C, kappa=3):
    N = C.shape[0]
    L = links_of(C)
    Li = L.astype(np.int64)
    W2 = Li @ Li
    out = {"n_rel": int(C.sum()), "n_link": int(L.sum())}
    out["n_dia"] = int((W2 * (W2 - 1) // 2).sum())
    out["p_dia"] = int((W2 >= 2).sum())
    out["ovl"] = int((np.maximum(0, W2 - 2) ** 2).sum())
    dp, dm = L.sum(axis=1), L.sum(axis=0)
    out["cap"] = int((np.maximum(0, dp - kappa) ** 2).sum() + (np.maximum(0, dm - kappa) ** 2).sum())
    # explicit diamond list
    succ = [set(np.flatnonzero(L[i])) for i in range(N)]
    diamonds = []
    for i in range(N):
        for j1, j2 in itertools.combinations(sorted(succ[i]), 2):
            for k in succ[j1] & succ[j2]:
                diamonds.append(frozenset([(i, j1), (i, j2), (j1, k), (j2, k)]))
    in_dia = set()
    for dset in diamonds:
        in_dia |= dset
    edges = [(int(a), int(b)) for a, b in zip(*np.nonzero(L))]
    out["iso"] = len(edges) - len(in_dia)
    # Forman curvature from the definition
    curv = 0
    by_edge = {e: [] for e in edges}
    for dset in diamonds:
        for e in dset:
            by_edge[e].append(dset)
    for e in edges:
        faces = by_edge[e]
        sv = {f for f in edges if f != e and (set(f) & set(e))}
        sf = set()
        for dset in faces:
            sf |= dset
        sf.discard(e)
        F = len(faces) + 2 - len(sv ^ sf)
        curv += F * F
    out["curv"] = curv
    # Boolean cubes
    nb3 = 0
    nb3i = 0
    for o in range(N):
        for a1, a2, a3 in itertools.combinations(sorted(succ[o]), 3):
            U12, U13, U23 = succ[a1] & succ[a2], succ[a1] & succ[a3], succ[a2] & succ[a3]
            for c12 in U12:
                for c13 in U13:
                    if c13 == c12:
                        continue
                    for c23 in U23:
                        if c23 == c12 or c23 == c13:
                            continue
                        tops = len(succ[c12] & succ[c13] & succ[c23])
                        nb3 += tops
                        if not (L[a3, c12] or L[a2, c13] or L[a1, c23]):
                            nb3i += tops
    out["n_b3"] = nb3
    out["n_b3i"] = nb3i
    # longest chain
    order = np.argsort(C.sum(axis=0), kind="stable")
    lev = np.ones(N, dtype=np.int64)
    for v in order:
        p = np.flatnonzero(C[:, v])
        if p.size:
            lev[v] = 1 + lev[p].max()
    out["lmax"] = int(lev.max())
    return out


def py_energy(cnt, p):
    return (p["eps"] * cnt["n_dia"] + p["b_cap"] * cnt["cap"] + p["b_link"] * cnt["n_link"] - p["mu"] * cnt["p_dia"]
            + p["b_ovl"] * cnt["ovl"] + p["gam"] * cnt["iso"] - p["nu"] * cnt["n_b3"] - p["nu_i"] * cnt["n_b3i"]
            + p["lam"] * cnt["curv"])


def py_move(C, typ, i, j):
    """Reference semantics of the two moves, from scratch.  Returns the new matrix or None (null move)."""
    L = links_of(C)
    if typ == 0:
        if L[i, j]:
            C2 = C.copy()
            C2[i, j] = False
            return C2
        if (not C[i, j]) and (not C[j, i]) and np.all(C[:, i] <= C[:, j]) and np.all(C[j, :] <= C[i, :]):
            C2 = C.copy()
            C2[i, j] = True
            return C2
        return None
    if L[i, j]:
        H = L.copy()
        H[i, j] = False
        return closure(H)
    if (not C[i, j]) and (not C[j, i]):
        IP = C[:, i].copy()
        IP[i] = True
        IF = C[j, :].copy()
        IF[j] = True
        if L[np.ix_(IP, IF)].any():
            return None
        H = L.copy()
        H[i, j] = True
        return closure(H)
    return None


def pair_index(n, i, j):
    return i * (n - 1) + (j if j < i else j - 1)


def enumerate_posets(n):
    """All strict partial orders on n labelled elements as bit codes (bit pair_index(i,j) <=> i<j)."""
    nb = n * (n - 1)
    codes = np.arange(1 << nb, dtype=np.uint32)

    def bit(i, j):
        return ((codes >> np.uint32(pair_index(n, i, j))) & np.uint32(1)).astype(bool)

    B = {(i, j): bit(i, j) for i in range(n) for j in range(n) if i != j}
    ok = np.ones(codes.shape, dtype=bool)
    for i in range(n):
        for j in range(i + 1, n):
            ok &= ~(B[(i, j)] & B[(j, i)])
    for a, b, c in itertools.permutations(range(n), 3):
        ok &= ~(B[(a, b)] & B[(b, c)]) | B[(a, c)]
    return codes[ok].astype(np.int64)


def code_to_C(n, code):
    C = np.zeros((n, n), dtype=bool)
    for i in range(n):
        for j in range(n):
            if i != j and (code >> pair_index(n, i, j)) & 1:
                C[i, j] = True
    return C


# =============================================================================
# CHECK REGISTRY
# =============================================================================
def fmt(v, n=900):
    """Compact ASCII rendering of a value for a check detail."""
    s = v if isinstance(v, str) else json.dumps(v, default=str, separators=(",", ":"))
    s = s.encode("ascii", "backslashreplace").decode("ascii")
    return s if len(s) <= n else s[:n - 3] + "..."


class Checks:
    """Uniform check registry: {name, passed, hard, detail}.
    passed is True / False / None.  None means INFORMATIONAL: such an entry is never counted as passed and can
    never be hard.  Only hard entries decide the exit status."""

    def __init__(self):
        self.items = []

    def add(self, name, passed, hard, detail):
        if passed is None and hard:
            raise ValueError("a hard check must be decidable (passed may not be None): " + name)
        rec = {"name": fmt(name, 400), "passed": (None if passed is None else bool(passed)), "hard": bool(hard),
               "detail": fmt(detail, 1200)}
        self.items.append(rec)
        flag = "info" if passed is None else ("ok" if passed else ("HARD-FAIL" if hard else "soft-fail"))
        print(f"   [{flag:9s}] {rec['name']}: {fmt(detail, 160)}")
        sys.stdout.flush()
        return rec

    def tally(self):
        hp = [c["name"] for c in self.items if c["hard"] and c["passed"] is True]
        hf = [c["name"] for c in self.items if c["hard"] and c["passed"] is False]
        sp = [c["name"] for c in self.items if (not c["hard"]) and c["passed"] is True]
        sf = [c["name"] for c in self.items if (not c["hard"]) and c["passed"] is False]
        info = [c["name"] for c in self.items if c["passed"] is None]
        return {"hard_passed": len(hp), "hard_failed": len(hf), "hard_failed_names": hf, "soft_passed": len(sp),
                "soft_failed": len(sf), "soft_failed_names": sf, "informational": len(info)}


# =============================================================================
# M1: ENGINE VALIDATION
# =============================================================================
def chi2_test(hist_counts, probs, min_exp=5.0):
    """Pearson chi-square of observed counts against probabilities; cells with expectation < min_exp pooled."""
    n = float(hist_counts.sum())
    exp = probs * n
    big = exp >= min_exp
    O = list(hist_counts[big].astype(float))
    E = list(exp[big])
    if (~big).any():
        O.append(float(hist_counts[~big].sum()))
        E.append(float(exp[~big].sum()))
    O, E = np.array(O), np.array(E)
    keep = E > 0
    stat = float(((O[keep] - E[keep]) ** 2 / E[keep]).sum())
    dof = int(keep.sum()) - 1
    if dof < 1:
        return stat, dof, None
    return stat, dof, float(chi2_dist.sf(stat, dof))


def move_tables(n, codes):
    """Exhaustive forced-move tables through the C engine: tgt[type][state, pair] = target state index or -1."""
    ch = Chain()
    index = {int(c): k for k, c in enumerate(codes)}
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    tgt = np.full((2, len(codes), len(pairs)), -1, dtype=np.int64)
    for typ in (0, 1):
        for k, c in enumerate(codes):
            for q, (i, j) in enumerate(pairs):
                ch.load_code(n, c)
                if ch.apply(typ, i, j):
                    c2 = ch.code()
                    if c2 not in index:
                        raise AssertionError(f"move produced a non-poset code {c2}")
                    tgt[typ, k, q] = index[c2]
    return tgt, pairs


def exact_chain_analysis(n, codes, tgt, energies, allowed, p_rel, want_gap=True):
    """Exact transition matrix of an IDEAL Metropolis chain (acceptance written here in Python) on the engine's
    forced-move table, restricted to `allowed` states.  Used for: the exact law pi = exp(-E)/Z, the number of
    connected components of the move graph, and the second eigenvalue (relaxation time -> thinning interval).
    NOTE: given the proposal involution this matrix is reversible w.r.t. pi BY CONSTRUCTION, so its stationarity
    is not a test of anything and is not registered as a check; it does not exercise the engine's accept code."""
    ns, npairs = tgt.shape[1], tgt.shape[2]
    ids = np.flatnonzero(allowed)
    pos = -np.ones(ns, dtype=np.int64)
    pos[ids] = np.arange(len(ids))
    E = energies[ids]
    w = np.exp(-(E - E.min()))
    pi = w / w.sum()
    rows, cols, vals = [], [], []
    stay = np.ones(len(ids))
    for typ, pt in ((0, p_rel), (1, 1.0 - p_rel)):
        if pt <= 0:
            continue
        T = tgt[typ][ids]
        for q in range(npairs):
            t = T[:, q]
            good = (t >= 0)
            good[good] &= allowed[t[good]]
            src = np.flatnonzero(good)
            dst = pos[t[src]]
            acc = np.minimum(1.0, np.exp(-(E[dst] - E[src])))
            pr = pt / npairs * acc
            rows.append(src)
            cols.append(dst)
            vals.append(pr)
            np.subtract.at(stay, src, pr)
    rows.append(np.arange(len(ids)))
    cols.append(np.arange(len(ids)))
    vals.append(stay)
    P = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                   shape=(len(ids), len(ids))).tocsr()
    ncomp, _ = connected_components(P, directed=False)
    lam2 = None
    if want_gap and ncomp == 1 and len(ids) > 3:
        d = np.sqrt(pi)
        S = P.multiply(d[:, None]).multiply(1.0 / d[None, :]).tocsr()
        S = (S + S.T) * 0.5
        if len(ids) <= 600:
            ev = np.linalg.eigvalsh(S.toarray())
            lam2 = float(ev[-2])
        else:
            from scipy.sparse.linalg import eigsh
            ev = eigsh(S, k=3, which="LA", return_eigenvectors=False, tol=1e-10)
            lam2 = float(np.sort(ev)[-2])
    return {"n_states": int(len(ids)), "components": int(ncomp), "lambda2": lam2, "pi": pi, "ids": ids}


def code_of(C):
    n = C.shape[0]
    code = 0
    for i in range(n):
        for j in range(n):
            if i != j and C[i, j]:
                code |= 1 << pair_index(n, i, j)
    return code


def py_maxdeg(C):
    L = links_of(C)
    return int(max(L.sum(axis=0).max(), L.sum(axis=1).max()))


def py_onestep_law(C, p):
    """Exact one-step law of the Metropolis chain from state C, computed FROM SCRATCH in Python: own move
    semantics (py_move), own counters (py_counters), own energy (py_energy), own hard-cap test.  Independent of
    the engine's move tables.  Returns ({state code: probability}, number of proposals whose n_B3 or chord-free
    cube count differs from the source and whose acceptance probability is strictly between 0 and 1)."""
    n = C.shape[0]
    kap = int(p["kappa"])
    c0 = py_counters(C, kappa=kap)
    E0 = py_energy(c0, p)
    key0 = code_of(C)
    law = {key0: 0.0}
    w = 1.0 / (n * (n - 1))
    n_cube_sensitive = 0
    for typ, pt in ((0, p["p_rel"]), (1, 1.0 - p["p_rel"])):
        if pt <= 0:
            continue
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                pr = pt * w
                C2 = py_move(C, typ, i, j)
                if C2 is None or (p["hard"] and py_maxdeg(C2) > kap):
                    law[key0] += pr
                    continue
                c2 = py_counters(C2, kappa=kap)
                dE = py_energy(c2, p) - E0
                a = 1.0 if dE <= 0 else math.exp(-p["beta"] * dE)
                if (c2["n_b3"] != c0["n_b3"] or c2["n_b3i"] != c0["n_b3i"]) and 0.0 < a < 1.0:
                    n_cube_sensitive += 1
                k2 = code_of(C2)
                law[k2] = law.get(k2, 0.0) + pr * a
                law[key0] += pr * (1.0 - a)
    return law, n_cube_sensitive


def onestep_test(C, p, nsamp, seed):
    """Engine one-step transition frequencies from source state C against py_onestep_law."""
    n = C.shape[0]
    pp = dict(BASE_PARAMS)
    pp.update(p)
    law, ncs = py_onestep_law(C, pp)
    ch = Chain(C, pp, seed=seed)
    out = np.zeros(nsamp, dtype=np.uint64)
    rc = ch.lib.cs_onestep(ch.h, n, ctypes.c_uint64(code_of(C)), nsamp, out.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)))
    if rc != 0:
        raise AssertionError(f"cs_onestep internal error {rc}")
    codes, counts = np.unique(out, return_counts=True)
    keys = sorted(law)
    idx = {k: t for t, k in enumerate(keys)}
    obs = np.zeros(len(keys))
    outside = 0
    for c, m in zip(codes.tolist(), counts.tolist()):
        if c in idx and law[c] > 0.0:
            obs[idx[c]] += m
        else:
            outside += m
    probs = np.array([law[k] for k in keys])
    stat, dof, pval = chi2_test(obs, probs)
    return {"N": n, "samples": int(nsamp), "targets": int((probs > 0).sum()), "chi2": rnd(stat), "dof": dof,
            "p_value": pval, "outside_support": int(outside), "stay_prob_exact": rnd(law[code_of(C)]),
            "stay_freq": rnd(float(obs[idx[code_of(C)]]) / nsamp), "cube_sensitive_proposals": int(ncs)}


def hist_task(args):
    """Worker: long-run histogram of the compiled chain on the support codes (tiny N)."""
    n, params, seed, thin, nsamp, codes = args
    nb = n * (n - 1)
    chn = Chain(np.zeros((n, n), dtype=bool), params, seed=seed)
    chn.run(20 * thin)
    rc, h = chn.hist(nsamp, thin, nb)
    if rc != 0:
        raise AssertionError(f"cs_hist internal error {rc}")
    codes = np.asarray(codes, dtype=np.int64)
    on = h[codes]
    return on, int(h.sum() - on.sum()), int(chn.check())


def diamonds_of(L):
    n = L.shape[0]
    succ = [sorted(np.flatnonzero(L[v]).tolist()) for v in range(n)]
    ds = []
    for i in range(n):
        for j1, j2 in itertools.combinations(succ[i], 2):
            for k in set(succ[j1]) & set(succ[j2]):
                ds.append(((i, j1), (i, j2), (j1, k), (j2, k)))
    return ds


def count_regular_bipartite(w, k):
    """Exact number of k-regular bipartite graphs on w+w labelled vertices (w x w 0/1 matrices with all row and
    column sums k), by transfer over rows."""
    from functools import lru_cache
    rows = list(itertools.combinations(range(w), k))

    @lru_cache(None)
    def rec(r, cols):
        if r == w:
            return 1 if all(c == 0 for c in cols) else 0
        tot = 0
        for c in rows:
            if all(cols[j] > 0 for j in c):
                nc = list(cols)
                for j in c:
                    nc[j] -= 1
                tot += rec(r + 1, tuple(nc))
        return tot

    return rec(0, tuple([k] * w))


def anchored_counts(L, o):
    """From-definition counts anchored at the bottom element o of a Hasse (link) matrix L: diamond pairs (o,k)
    with >= 2 two-step link paths, and sub-digraph / chord-free Boolean cubes with bottom o.  Independent of the
    engine (ported from the verifier's check of the bulk densities)."""
    n = L.shape[0]
    succ = [set(np.flatnonzero(L[v]).tolist()) for v in range(n)]
    w2 = {}
    for a in succ[o]:
        for k in succ[a]:
            w2[k] = w2.get(k, 0) + 1
    p_dia = sum(1 for v in w2.values() if v >= 2)
    cubes = 0
    cubes_cf = 0
    for a1, a2, a3 in itertools.permutations(sorted(succ[o]), 3):
        for c12 in succ[a1] & succ[a2]:
            for c13 in succ[a1] & succ[a3]:
                if c13 == c12:
                    continue
                for c23 in succ[a2] & succ[a3]:
                    if c23 in (c12, c13):
                        continue
                    for t in succ[c12] & succ[c13] & succ[c23]:
                        if len({o, a1, a2, a3, c12, c13, c23, t}) != 8:
                            continue
                        cubes += 1
                        if not (L[a1, c23] or L[a2, c13] or L[a3, c12]):
                            cubes_cf += 1
    if cubes % 6 or cubes_cf % 6:
        raise AssertionError("cube count not divisible by |Aut| = 6")
    return {"p_dia": p_dia, "n_B3": cubes // 6, "n_B3_induced": cubes_cf // 6}


BULK_SPECS = {
    "xladder2 (K_{2,2} stack)": (2, lambda n: gen_xladder(n, 2)),
    "xladder3 (K_{3,3} stack)": (3, lambda n: gen_xladder(n, 3)),
    "xladder4 (K_{4,4} stack)": (4, lambda n: gen_xladder(n, 4)),
    "xladder5 (K_{5,5} stack)": (5, lambda n: gen_xladder(n, 5)),
    "tower_k3 (Z_2 x Z_4)": (8, lambda n: gen_tower(n, *TOWER_K3)),
    "tower_k4 (Z_2 x Z_2 x Z_4)": (16, lambda n: gen_tower(n, *TOWER_K4)),
    "Z^2 quotient (Z_7 layers)": (7, lambda n: gen_tower(n, (7,), ((0,), (1,)))),
    "Z^3 quotient (Z_5^2 layers)": (25, lambda n: gen_tower(n, (5, 5), ((0, 0), (1, 0), (0, 1)))),
    "Z^4 quotient (Z_3^3 layers)": (27, lambda n: gen_tower(n, (3, 3, 3), ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)))),
}


def bulk_densities():
    """Exact per-element bulk densities of the counters for explicit layered structures: (i) with the engine, as
    the difference between stacks of L+1 and L layers divided by the layer size; (ii) independently, with the
    from-definition Python count anchored at every element of the second layer of a 5-layer stack (which sees
    complete neighbourhoods).  Returns (table, number of disagreements between (i) and (ii))."""
    ch = Chain()
    out = {}
    bad = 0
    for name, (w, gen) in BULK_SPECS.items():
        rows = []
        for Lyr in ((6, 7) if w <= 16 else ((4, 5) if w == 25 else (3, 4))):
            if w * Lyr > MAXN:
                raise AssertionError("bulk density stack exceeds MAXN")
            ch.load(gen(w * Lyr))
            ch.set_params({})
            rows.append(ch.measure())
        d = (rows[1] - rows[0]) / w
        nl = 5 if w * 5 <= 160 else 4
        Lm = links_of(gen(w * nl))
        anc = [anchored_counts(Lm, o) for o in range(w, 2 * w)]
        same = all(a == anc[0] for a in anc)
        e = {"layer_size": w, "max_link_degree": int(max(rows[1][CI["max_dplus"]], rows[1][CI["max_dminus"]])),
             "n_link": rnd(d[CI["n_link"]]), "p_dia": rnd(d[CI["p_dia"]]), "n_dia": rnd(d[CI["n_dia"]]),
             "ovl": rnd(d[CI["ovl"]]), "iso": rnd(d[CI["iso"]]), "n_B3": rnd(d[CI["n_b3"]]),
             "n_B3_induced": rnd(d[CI["n_b3i"]]), "sum_F2": rnd(d[CI["curv"]]),
             "python_anchored_count": anc[0], "python_anchored_all_bulk_elements_agree": bool(same)}
        ok = same and abs(d[CI["p_dia"]] - anc[0]["p_dia"]) < 1e-9 and abs(d[CI["n_b3"]] - anc[0]["n_B3"]) < 1e-9 \
            and abs(d[CI["n_b3i"]] - anc[0]["n_B3_induced"]) < 1e-9
        e["engine_equals_python"] = bool(ok)
        bad += int(not ok)
        out[name] = e
    return out, bad


def m1_validation(cfg, checks, seed, pool):
    print("== M1: engine and exact validation ==")
    out = {}
    get_lib()
    # ---- Myrheim-Meyer formula: the functions USED by the script (mm_f and its tabulated inverse dmm_from_R)
    #      against exact symbolic values of Gamma(d+1)Gamma(d/2)/(2 Gamma(3d/2)) at d = 2, 3, 4, 6
    import sympy as sp
    mm_rows = {}
    ok_mm = True
    for dd in (2, 3, 4, 6):
        ex = sp.gamma(dd + 1) * sp.gamma(sp.Rational(dd, 2)) / (2 * sp.gamma(sp.Rational(3 * dd, 2)))
        exf = float(sp.N(ex, 30))
        inv = dmm_from_R(exf)
        mm_rows[f"d={dd}"] = {"exact": str(sp.nsimplify(sp.simplify(ex))), "mm_f": rnd(mm_f(float(dd)), 12),
                              "dmm_from_R(exact)": rnd(inv, 8)}
        ok_mm &= (abs(mm_f(float(dd)) - exf) < 1e-12 and abs(inv - dd) < 1e-5)
    ok_mm &= (sp.simplify(sp.gamma(3) * sp.gamma(1) / (2 * sp.gamma(3)) - sp.Rational(1, 2)) == 0
              and sp.simplify(sp.gamma(5) * sp.gamma(2) / (2 * sp.gamma(6)) - sp.Rational(1, 10)) == 0)
    ok_mm &= (dmm_from_R(1.0) == 1.0 and dmm_from_R(0.0) == D_CLIP and dmm_saturated(0.0) and not dmm_saturated(0.1))
    checks.add("Myrheim-Meyer ordering fraction as coded: mm_f(d) equals the exact symbolic value at d = 2, 3, 4, 6 "
               "(f(2)=1/2, f(4)=1/10) to 1e-12 and the tabulated inverse dmm_from_R returns d to 1e-5; saturation "
               "flags at R = 0 and R = 1", ok_mm, True, mm_rows)
    # ---- enumeration
    posets = {}
    for n, expect in ((3, 19), (4, 219), (5, 4231)):
        codes = enumerate_posets(n)
        posets[n] = codes
        checks.add(f"number of labelled posets on {n} elements, brute force over 2^{n * (n - 1)} relations",
                   len(codes) == expect, True, f"{len(codes)} found; OEIS A001035 gives {expect}")
    # ---- exhaustive counter cross-check C vs Python definitions
    ch = Chain(params=dict(kappa=1))
    for n in (3, 4, 5):
        bad = 0
        cnts = []
        for c in posets[n]:
            ch.load_code(n, c)
            ch.set_params({})
            row = ch.measure()
            pc = py_counters(code_to_C(n, int(c)), kappa=1)
            cnts.append(pc)
            for key in ("n_rel", "n_link", "n_dia", "p_dia", "ovl", "cap", "iso", "n_b3", "n_b3i", "curv", "lmax"):
                if int(row[CI[key]]) != pc[key]:
                    bad += 1
        posets[(n, "cnt")] = cnts
        if n >= 4:
            checks.add(f"C-engine counters == Python definitions on ALL labelled posets, N={n} (kappa=1 for cap)",
                       bad == 0, True, {"states": int(len(posets[n])), "mismatches": bad})
    # ---- lemmas of theorem T1, exhaustively on N = 4, 5, and the counting inequality in exact arithmetic
    t1 = {}
    okt1 = True
    for n in (4, 5):
        cnts = posets[(n, "cnt")]
        h2_with_dia = sum(1 for c in cnts if c["lmax"] <= 2 and c["n_dia"] != 0)
        nA = n // 2
        bip = 0
        for c in posets[n]:
            C = code_to_C(n, int(c))
            if not C[nA:, :].any() and not C[:, :nA].any():
                bip += 1
        nl = np.array([c["n_link"] for c in cnts])
        worst = min(sum(math.comb(n * (n - 1), t) for t in range(m + 1)) - int((nl <= m).sum()) for m in range(n * (n - 1) + 1))
        t1[f"N={n}"] = {"height<=2_orders_with_n_dia!=0": h2_with_dia, "orders_on_fixed_bipartition": bip,
                        "2^floor(N^2/4)": 2 ** (n * n // 4), "min_over_m of binomial_sum(m) - #posets(n_link<=m)": int(worst)}
        okt1 &= (h2_with_dia == 0 and bip == 2 ** (n * n // 4) and worst >= 0)
    viol = 0
    for kap in (2, 3, 4):
        for N in range(2 * kap, 201):
            exact = sum(math.comb(N * (N - 1), t) for t in range(kap * N + 1))
            closed = kap * N * math.log(math.e * N / kap) + math.log(kap * N + 1)
            if math.log(exact) > closed + 1e-9:
                viol += 1
    t1["closed_form_vs_exact_binomial_sum_violations_N<=200_kappa=2,3,4"] = viol
    okt1 &= (viol == 0)
    out["T1_lemmas"] = t1
    checks.add("T1 lemmas: height<=2 => n_dia=0; exactly 2^floor(N^2/4) orders on the fixed bipartition; "
               "#posets(n_link<=m) <= sum_t<=m C(N(N-1),t) (all exhaustive, N=4,5); closed-form bound >= exact "
               "binomial sum for kappa=2,3,4, N<=200 (exact integers)", okt1, True, t1)
    # ---- move tables, involution, connectivity
    tables = {}
    for n in (3, 4, 5):
        tgt, pairs = move_tables(n, posets[n])
        tables[n] = tgt
        ns = len(posets[n])
        viol = 0
        for typ in (0, 1):
            T = tgt[typ]
            for q in range(len(pairs)):
                t = T[:, q]
                src = np.flatnonzero(t >= 0)
                back = T[t[src], q]
                viol += int((back != src).sum())
        checks.add(f"proposal involution: the same (type, pair) maps the target back to the source, all states x "
                   f"pairs, N={n} (tests the engine's PROPOSAL table; implies symmetric proposals)", viol == 0, True,
                   {"states": ns, "pairs": len(pairs), "violations": viol})
        nonnull = [float((tgt[t] >= 0).mean()) for t in (0, 1)]
        out[f"N{n}_nonnull_fraction_rel_link"] = [rnd(x) for x in nonnull]
    conn = {}
    for n in (3, 4, 5):
        maxdeg = np.array([py_maxdeg(code_to_C(n, int(c))) for c in posets[n]])
        posets[(n, "maxdeg")] = maxdeg
        for kap in (None, 1, 2, 3):
            allowed = np.ones(len(maxdeg), dtype=bool) if kap is None else (maxdeg <= kap)
            for name, p_rel in (("relation_only", 1.0), ("link_only", 0.0), ("mixture", 0.5)):
                res = exact_chain_analysis(n, posets[n], tables[n], np.zeros(len(maxdeg)), allowed, p_rel,
                                           want_gap=False)
                conn[f"N{n}_kappa{kap}_{name}"] = {"states": res["n_states"], "components": res["components"]}
    out["connectivity"] = conn
    ok_unc = all(conn[f"N{n}_kappaNone_{m}"]["components"] == 1 for n in (3, 4, 5)
                 for m in ("relation_only", "link_only", "mixture"))
    checks.add("ergodicity (unconstrained): move graph connected for relation-only, link-only, mixture, N=3,4,5 "
               "(exhaustive)", ok_unc, True, {k: v for k, v in conn.items() if "kappaNone" in k})
    ok_cap = all(conn[f"N{n}_kappa{k}_{m}"]["components"] == 1 for n in (3, 4, 5) for k in (1, 2, 3)
                 for m in ("link_only", "mixture"))
    checks.add("ergodicity under a hard link-degree cap kappa=1,2,3 with link moves (link-only and mixture), "
               "N=3,4,5 (exhaustive)", ok_cap, True,
               {k: v for k, v in conn.items() if "kappaNone" not in k and "relation_only" not in k})
    rel_cap = {k: v for k, v in conn.items() if "relation_only" in k and "kappaNone" not in k}
    broken = {k: v for k, v in rel_cap.items() if v["components"] > 1}
    # explicit frozen state: the 3-chain 0<1<2 under kappa = 1 with relation moves only
    c3 = code_of(gen_chain(3))
    k3 = int(np.flatnonzero(posets[3] == c3)[0])
    t3 = tables[3][0][k3]
    md3 = posets[(3, "maxdeg")]
    frozen3 = {"null_pairs": int((t3 < 0).sum()), "proposals_violating_cap": int(sum(1 for t in t3 if t >= 0 and md3[t] > 1)),
               "allowed_moves": int(sum(1 for t in t3 if t >= 0 and md3[t] <= 1)),
               "link_moves_allowed": int(sum(1 for t in tables[3][1][k3] if t >= 0 and md3[t] <= 1))}
    out["frozen_3chain_kappa1"] = frozen3
    ok_obs = (all(conn[f"N{n}_kappa1_relation_only"]["components"] > 1 for n in (3, 4, 5))
              and frozen3["allowed_moves"] == 0 and frozen3["link_moves_allowed"] > 0)
    checks.add("OBSTRUCTION: relation moves alone are NOT ergodic under a hard degree cap: components > 1 for "
               "kappa=1 at N=3,4,5 (exhaustive) and the 3-chain has no allowed relation move but has allowed link "
               "moves", ok_obs, True, {"relation_only": rel_cap, "frozen_3chain": frozen3, "disconnected": sorted(broken)})
    # ---- exact laws for the functionals used + relaxation times (NOT a check, see exact_chain_analysis)
    test_params = {
        "F0_null": dict(),
        "F1_eps": dict(eps=0.7),
        "F2_base": dict(b_cap=1.8, b_link=0.6, mu=1.2, b_ovl=0.8, kappa=3),
        "F2_k1": dict(b_cap=0.7, b_link=0.3, mu=1.2, b_ovl=0.8, kappa=1),
        "F3_k2": dict(gam=1.0, mu=1.2, b_ovl=0.8, kappa=2, hard=1),
        "F3_k1": dict(gam=0.5, mu=1.0, b_ovl=0.8, kappa=1, hard=1),
        "F5_forman": dict(lam=0.3, mu=1.2),
    }
    mixes = {"F0_null": (("relation_only", 1.0), ("mixture", 0.5), ("prel0.2", 0.2), ("prel0.8", 0.8)),
             "F3_k1": (("prel0.2", 0.2),), "F1_eps": (("mixture", 0.5),)}
    exact = {}
    exact_E = {}
    for n in (4, 5):
        cnts = posets[(n, "cnt")]
        for tname, tp in test_params.items():
            p = dict(BASE_PARAMS)
            p.update(tp)
            kap = p["kappa"]
            cc = cnts if kap == 1 else [py_counters(code_to_C(n, int(c)), kappa=kap) for c in posets[n]]
            E = np.array([py_energy(c, p) for c in cc])
            exact_E[(n, tname)] = E
            allowed = (posets[(n, "maxdeg")] <= kap) if p["hard"] else np.ones(len(E), dtype=bool)
            for mname, p_rel in mixes.get(tname, (("relation_only", 1.0), ("mixture", 0.5))):
                if p["hard"] and p_rel == 1.0:
                    continue   # relation-only is not ergodic under a hard cap (obstruction above)
                exact[(n, tname, mname)] = (exact_chain_analysis(n, posets[n], tables[n], E, allowed, p_rel), p_rel)
    # ---- theorem T3: counting bounds (exhaustive) and the certificate inequality against the exact laws
    t3 = {"counting": {}, "inequality_cases": 0, "inequality_violations": 0, "tightest_slack": None}
    okt3 = True
    for n in (3, 4, 5):
        tot = int(len(posets[n]))
        b3n, bfact = 3 ** (n * (n - 1) // 2), math.factorial(n) * 2 ** (n * (n - 1) // 2)
        e = {"labelled_posets": tot, "3^C(N,2)": b3n, "N!*2^C(N,2)": bfact, "capped[count,bound]": {}}
        okt3 &= (tot <= min(b3n, bfact) and abs(smax_log(n, dict(hard=0, kappa=0)) - math.log(min(b3n, bfact))) < 1e-9)
        for kap in (1, 2, 3):
            cnt = int((posets[(n, "maxdeg")] <= kap).sum())
            bound = sum(math.comb(n - 1, t) for t in range(kap + 1)) ** n
            e["capped[count,bound]"][f"kappa={kap}"] = [cnt, bound]
            okt3 &= (cnt <= bound and math.log(cnt) <= smax_log(n, dict(hard=1, kappa=kap)) + 1e-9)
        t3["counting"][f"N={n}"] = e
    slack = math.inf
    for (n, tname, mname), (res, _) in exact.items():
        pp = dict(BASE_PARAMS)
        pp.update(test_params[tname])
        Es = exact_E[(n, tname)][res["ids"]]
        S = smax_log(n, pp)
        e_star = float(Es.min())
        for e_thr in np.unique(Es):
            lhs = float(res["pi"][Es >= e_thr].sum())
            rhs = math.exp(min(S - float(e_thr) + e_star, 50.0))
            t3["inequality_cases"] += 1
            t3["inequality_violations"] += int(lhs > rhs * (1 + 1e-12))
            slack = min(slack, math.log(rhs) - math.log(lhs))
    t3["tightest_slack"] = rnd(slack)
    okt3 &= (t3["inequality_violations"] == 0 and t3["inequality_cases"] > 0)
    out["T3_counting_bounds"] = t3
    checks.add("T3: |Omega| <= min(3^C(N,2), N! 2^C(N,2)) and capped count <= (sum_t<=kappa C(N-1,t))^N on ALL labelled "
               "posets with N=3,4,5 (exhaustive); certificate inequality P(E>=e) <= exp(S_max - e + E_min) against the "
               "exact Boltzmann laws for every energy threshold", okt3, True,
               {"counting": {k: [v["labelled_posets"], v["3^C(N,2)"], v["N!*2^C(N,2)"]] for k, v in t3["counting"].items()},
                "inequality_cases": t3["inequality_cases"], "violations": t3["inequality_violations"],
                "tightest_slack_in_log": t3["tightest_slack"]})
    out["relaxation_time_moves"] = {f"N{k[0]}_{k[1]}_{k[2]}": (None if r["lambda2"] is None else
                                                                rnd(1.0 / (1.0 - r["lambda2"])))
                                    for k, (r, _) in exact.items()}
    out["exact_matrix_note"] = ("the exact Metropolis matrices built on the engine's proposal table are reversible "
                                "by construction once the involution check passes; they supply the exact laws and "
                                "the thinning intervals and are deliberately not registered as a check")
    # ---- exact ONE-STEP kernel tests (the engine's accept/reject path against from-scratch probabilities)
    rng = np.random.default_rng(seed + 55)
    one = []
    k_seed = 0
    for n in (4, 5):
        for tname, tp in test_params.items():
            p = dict(BASE_PARAMS)
            p.update(tp)
            p["p_rel"] = 0.2 if tname == "F3_k1" else 0.5
            ids = np.arange(len(posets[n]))
            if p["hard"]:
                ids = ids[posets[(n, "maxdeg")] <= p["kappa"]]
            nl = np.array([posets[(n, "cnt")][i]["n_link"] for i in ids])
            ids = ids[nl >= 1]   # sources with at least one link (both deletions and additions are proposed)
            for sidx in rng.choice(ids, size=cfg["onestep_sources"], replace=False):
                k_seed += 1
                r = onestep_test(code_to_C(n, int(posets[n][sidx])), p, cfg["onestep_samples"], seed + 7000 + k_seed)
                r["case"] = f"N{n}_{tname}_state{int(sidx)}"
                one.append(r)
    B3 = gen_grid([2, 2, 2])            # element index = 4a+2b+c ; bottom 0, atoms 1,2,4, coatoms 3,5,6, top 7
    cube_sources = {"B_3": B3, "B_3 minus relation 0<1": py_move(B3, 0, 0, 1),
                    "B_3 minus Hasse edge 1->3": py_move(B3, 1, 1, 3), "B_3 plus chord 1->6": py_move(B3, 1, 1, 6),
                    "[2]x[4] ladder": gen_grid([2, 4])}
    cube_params = {"all_terms_soft_cap": dict(eps=0.05, b_cap=0.3, b_link=0.1, mu=0.6, b_ovl=0.2, gam=0.3, nu=0.7,
                                              nu_i=0.5, lam=0.03, kappa=3, hard=0),
                   "F4_like_hard_k3": dict(gam=0.4, mu=0.8, b_ovl=0.3, nu=0.9, kappa=3, hard=1),
                   "F6_like_hard_k3": dict(gam=0.4, mu=0.8, b_ovl=0.3, nu_i=1.1, kappa=3, hard=1)}
    for sname, Cs in cube_sources.items():
        if Cs is None or not is_strict_order(Cs):
            raise AssertionError("cube source state construction failed: " + sname)
        for pname, pp in cube_params.items():
            k_seed += 1
            r = onestep_test(Cs, pp, cfg["onestep_samples"], seed + 7000 + k_seed)
            r["case"] = f"N8_{pname}_{sname}"
            one.append(r)
    m_one = len(one)
    thr_one = 1e-3 / m_one
    pvals = [r["p_value"] for r in one if r["p_value"] is not None]
    n_cube = sum(r["cube_sensitive_proposals"] for r in one if r["N"] == 8)
    ok_one = (len(pvals) == m_one and min(pvals) > thr_one and all(r["outside_support"] == 0 for r in one)
              and n_cube >= 10)
    out["onestep_kernel_tests"] = [{k: (rnd(v) if k == "p_value" else v) for k, v in r.items()} for r in one]
    checks.add("exact ONE-STEP kernel: engine transition frequencies from fixed source states == Metropolis "
               "probabilities computed from scratch in Python (N=4,5: F0,F1,F2,F3-hard,F5; N=8 cube-bearing "
               "sources with n_B3 / chord-free cube / Forman terms and hard cap)", ok_one, True,
               {"tests": m_one, "samples_each": cfg["onestep_samples"], "min_p": rnd(min(pvals)) if pvals else None,
                "family_wise_threshold": f"p > 1e-3/{m_one}", "samples_on_zero_probability_states": int(sum(r["outside_support"] for r in one)),
                "N8_proposals_whose_acceptance_depends_on_a_cube_count": int(n_cube)})
    checks.add("one-step kernel p-values: Bonferroni 5% family-wise level (soft)", bool(pvals) and min(pvals) > 0.05 / m_one,
               False, {"min_p": rnd(min(pvals)) if pvals else None, "tests": m_one})
    # ---- long-run sampling tests (stationary law of the compiled chain), run in the worker pool
    tasks, meta = [], []
    idx_seed = 0
    for n in (4, 5):
        nb = n * (n - 1)
        codes = posets[n]
        for (nn, tname, mname), (res, p_rel) in exact.items():
            if nn != n:
                continue
            if n == 5 and tname in ("F2_k1", "F3_k2", "F3_k1") and not cfg["all_hist"]:
                continue   # quick mode skips the slowest-mixing N=5 cases
            p = dict(BASE_PARAMS)
            p.update(test_params[tname])
            p["p_rel"] = p_rel
            lam2 = res["lambda2"]
            if lam2 is None:
                raise AssertionError("relaxation time unavailable: cannot choose the thinning interval")
            # thin so that the slowest mode has decayed to 1e-3 between samples (samples ~ independent)
            thin = int(max(math.ceil(math.log(1e-3) / math.log(max(lam2, 1e-9))), nb))
            nsamp = int(min(cfg["hist_samples"][n], max(cfg["hist_moves_budget"] // thin, 20 * len(res["ids"]) // 4)))
            idx_seed += 1
            tasks.append((n, p, seed + 1000 * n + idx_seed, thin, nsamp, codes[res["ids"]]))
            meta.append((f"N{n}_{tname}_{mname}", res, thin, nsamp, tname))
    samp = {}
    for (key, res, thin, nsamp, tname), (on, outside, chk) in zip(meta, pool.map(hist_task, tasks)):
        stat, dof, pval = chi2_test(on, res["pi"])
        samp[key] = {"samples": int(nsamp), "thin_moves": int(thin), "chi2": rnd(stat), "dof": dof, "p_value": pval,
                     "outside_support": outside, "states_visited": int((on > 0).sum()), "states": int(len(res["ids"])),
                     "engine_check": chk}
    m_s = len(samp)
    ps = [v["p_value"] for v in samp.values()]
    ok_s = (all(x is not None for x in ps) and min(ps) > 1e-3 / m_s and all(v["outside_support"] == 0 for v in samp.values())
            and all(v["engine_check"] == 0 for v in samp.values()))
    uni = {k: v for k, v in samp.items() if "F0_null" in k}
    # "every state visited" is required only where the expected count per state is >= 20 (probability that a
    # correct sampler misses a state there is below 5e-6 for 4231 states); below that it is recorded, not tested
    ok_u = all(v["p_value"] is not None and v["p_value"] > 1e-3 / m_s and v["outside_support"] == 0
               and (v["states_visited"] == v["states"] or v["samples"] < 20 * v["states"]) for v in uni.values())
    checks.add("E=0 uniformity gate: sampled histogram vs the exact UNIFORM law on all labelled posets, N=4,5, "
               "relation-only and mixtures p_rel=0.2,0.5,0.8; none outside the support; every state visited "
               "wherever the expected count per state is >= 20", ok_u,
               True, {k: {"p": rnd(v["p_value"]), "chi2": v["chi2"], "dof": v["dof"], "samples": v["samples"],
                          "visited": [v["states_visited"], v["states"]]} for k, v in uni.items()})
    checks.add("sampled histograms vs exact Boltzmann laws (F1, F2 x2, F3 hard cap kappa=2 and kappa=1, F5), N=4,5: "
               "family-wise level 1e-3 (Bonferroni), no sample outside the support", ok_s, True,
               {"tests": m_s, "min_p": rnd(min(ps)), "threshold": f"p > 1e-3/{m_s}",
                "p_values": {k: rnd(v["p_value"], 3) for k, v in samp.items() if "F0_null" not in k}})
    checks.add("sampled-histogram p-values: Bonferroni 5% family-wise level (soft)", min(ps) > 0.05 / m_s, False,
               {"min_p": rnd(min(ps)), "tests": m_s})
    out["sampling"] = {k: {kk: (rnd(vv) if kk == "p_value" else vv) for kk, vv in v.items()} for k, v in samp.items()}
    out["sampling_min_p"] = rnd(min(ps))
    out["sampling_max_samples"] = int(max(v["samples"] for v in samp.values()))
    # ---- differential test: incremental C state vs Python-from-scratch along random forced-move sequences
    rng = np.random.default_rng(seed + 77)
    diff = {"sequences": 0, "moves_changed": 0, "mismatches": 0, "null_disagree": 0, "check_fail": 0}
    pfull = dict(eps=0.1, b_cap=0.5, b_link=0.2, mu=0.7, b_ovl=0.3, gam=0.4, nu=0.6, lam=0.05, nu_i=0.9, kappa=2)
    starts = []
    for n in cfg["diff_sizes"]:
        starts += [gen_sprinkle(n, 2, rng), gen_sprinkle(n, 3, rng), gen_layered(n, 3, rng), gen_kr(n, rng),
                   gen_grid(grid_dims(n, 3), n) if n >= 8 else gen_chain(n)]
    for C0 in starts:
        n = C0.shape[0]
        C = relabel(closure(C0), rng)
        chn = Chain(C, pfull, seed=5)
        diff["sequences"] += 1
        for _ in range(cfg["diff_moves"]):
            typ = int(rng.integers(0, 2))
            i = int(rng.integers(0, n))
            j = int(rng.integers(0, n - 1))
            j += (j >= i)
            ref = py_move(C, typ, i, j)
            changed = chn.apply(typ, i, j)
            if (ref is None) != (changed == 0):
                diff["null_disagree"] += 1
                break
            if ref is None:
                continue
            if not is_strict_order(ref):
                diff["mismatches"] += 1
                break
            C = ref
            diff["moves_changed"] += 1
            if not np.array_equal(chn.get_C(), C):
                diff["mismatches"] += 1
                break
            if chn.check() != 0:
                diff["check_fail"] += 1
                break
            row = chn.measure()
            pc = py_counters(C, kappa=2)
            for key in ("n_rel", "n_link", "n_dia", "p_dia", "ovl", "cap", "iso", "n_b3", "n_b3i", "curv", "lmax"):
                if int(row[CI[key]]) != pc[key]:
                    diff["mismatches"] += 1
            if abs(row[CI["energy"]] - py_energy(pc, dict(BASE_PARAMS, **pfull))) > 1e-9:
                diff["mismatches"] += 1
    okd = (diff["mismatches"] == 0 and diff["null_disagree"] == 0 and diff["check_fail"] == 0
           and diff["moves_changed"] >= 10 * diff["sequences"])
    checks.add("differential test: incremental C engine == Python from-scratch reference along random forced-move "
               "sequences (relation + link moves; all counters incl. iso, n_B3, chord-free n_B3, Forman; energy); at "
               "least 10 state-changing moves per sequence on average required",
               okd, True, diff)
    # ---- stress test: Metropolis chains with every energy term on, at couplings weak enough that thousands of
    #      moves are accepted, from cube-bearing starts; direct recomputation after every block
    stress = {"chains": 0, "checks": 0, "failures": 0, "accepted_moves": 0, "blocks_with_cubes": 0,
              "blocks_with_chord_free_cubes": 0, "distinct_n_B3_values": 0}
    seen_b3 = set()
    for n, kap, hard, start in ((16, 3, 0, "cubes"), (24, 4, 1, "grid3"), (32, 5, 1, "tower"), (32, 3, 0, "layered"),
                                (24, 3, 1, "tower")):
        pst = dict(eps=0.01, b_cap=0.2, b_link=0.05, mu=0.5, b_ovl=0.1, gam=0.15, nu=0.08, lam=0.01, nu_i=0.25,
                   kappa=kap, hard=hard)
        if start == "cubes":
            C0 = gen_reference("cubes", n, rng)
        elif start == "grid3":
            C0 = gen_grid(grid_dims(n, 3), n)
        elif start == "tower":
            C0 = gen_tower(n, *TOWER_K3)
        else:
            C0 = gen_layered(n, 3, rng)
        C0 = relabel(prune_to_cap(C0, kap, rng) if hard else closure(C0), rng)
        chn = Chain(C0, pst, seed=seed + n + kap)
        stress["chains"] += 1
        for _ in range(cfg["stress_checks"]):
            chn.run(20 * n)
            stress["checks"] += 1
            stress["failures"] += int(chn.check() != 0)
            row = chn.measure()
            stress["blocks_with_cubes"] += int(row[CI["n_b3"]] > 0)
            stress["blocks_with_chord_free_cubes"] += int(row[CI["n_b3i"]] > 0)
            seen_b3.add(int(row[CI["n_b3"]]))
        st = chn.stats()
        stress["accepted_moves"] += int(st[1] + st[3] + st[5] + st[7])
    stress["distinct_n_B3_values"] = len(seen_b3)
    oks = (stress["failures"] == 0 and stress["accepted_moves"] >= cfg["stress_min_accepted"]
           and stress["blocks_with_cubes"] >= 10 and stress["distinct_n_B3_values"] >= 3)
    checks.add("stress test: Metropolis chains with ALL energy terms on (incl. n_B3, chord-free n_B3, Forman), "
               "incremental state == direct recomputation after every block; thousands of accepted moves and "
               "changing cube counts required", oks, True,
               dict(stress, required_accepted_moves=cfg["stress_min_accepted"]))
    # ---- Boolean-cube counts: definitional tests (sub-digraph count n_B3 and chord-free count n_B3i)
    b3 = {}
    chn = Chain()
    lib = get_lib()
    for name, C, expect, expect_i in (("B_3", gen_grid([2, 2, 2]), 1, 1), ("B_4", gen_grid([2, 2, 2, 2]), 8, 8),
                                      ("[3]^3", gen_grid([3, 3, 3]), 8, 8), ("[2]x[3]x[4]", gen_grid([2, 3, 4]), 6, 6),
                                      ("[4]^2", gen_grid([4, 4]), 0, 0),
                                      ("K_{3,3} stack x4", gen_xladder(12, 3), 3 * 6 * 3, 0),
                                      ("K_{4,4} stack x4", gen_xladder(16, 4), 4 * 4 * 24 * 4, 0)):
        chn.load(C)
        chn.set_params({})
        tot, toti = int(lib.cs_cubes_total(chn.h, 0)), int(lib.cs_cubes_total(chn.h, 1))
        es, esi = int(lib.cs_cubes_edge_sum(chn.h, 0)), int(lib.cs_cubes_edge_sum(chn.h, 1))
        b3[name] = {"n_B3": tot, "expected": expect, "n_B3_induced": toti, "expected_induced": expect_i,
                    "edge_sums_over_12": [es / 12.0, esi / 12.0]}
    import networkx as nx
    cube = nx.DiGraph([(int(a), int(b)) for a, b in zip(*np.nonzero(links_of(gen_grid([2, 2, 2]))))])
    nx_ok = True
    nx_cases = []
    for trial in range(cfg["nx_trials"]):
        n = 12
        base = [gen_grid([2, 2, 3]), gen_xladder(12, 3), gen_layered(12, 3, rng),
                gen_tower(12, (2, 2), ((0, 0), (1, 0), (0, 1)))][trial % 4]
        C = relabel(closure(base), rng)
        chn.load(C)
        chn.set_params({})
        for _ in range(6):   # random forced link/relation moves to de-symmetrise the test graph
            i = int(rng.integers(0, n))
            j = int(rng.integers(0, n - 1))
            j += (j >= i)
            chn.apply(int(rng.integers(0, 2)), i, j)
        C = chn.get_C()
        G = nx.DiGraph()
        G.add_nodes_from(range(n))
        G.add_edges_from([(int(a), int(b)) for a, b in zip(*np.nonzero(links_of(C)))])
        gm = nx.algorithms.isomorphism.DiGraphMatcher(G, cube)
        mono = sum(1 for _ in gm.subgraph_monomorphisms_iter())
        indu = sum(1 for _ in nx.algorithms.isomorphism.DiGraphMatcher(G, cube).subgraph_isomorphisms_iter())
        tot, toti = int(lib.cs_cubes_total(chn.h, 0)), int(lib.cs_cubes_total(chn.h, 1))
        nx_cases.append([mono // 6, tot, indu // 6, toti])
        nx_ok &= (mono % 6 == 0) and (mono // 6 == tot) and (indu % 6 == 0) and (indu // 6 == toti)
    okb = all(v["n_B3"] == v["expected"] and v["n_B3_induced"] == v["expected_induced"]
              and abs(v["edge_sums_over_12"][0] - v["n_B3"]) < 1e-9 and abs(v["edge_sums_over_12"][1] - v["n_B3_induced"]) < 1e-9
              for v in b3.values()) and nx_ok
    out["cube_counts"] = {"cases": b3, "networkx[mono/6,engine,induced/6,engine_i]": nx_cases}
    checks.add("n_B3 (sub-digraph) and n_B3i (chord-free): counts derived by hand on B_3, B_4, [3]^3, [2]x[3]x[4], "
               "[4]^2, K_{3,3} and K_{4,4} stacks; 12*count == sum over links; == networkx monomorphisms/6 resp. "
               "induced subgraph isomorphisms/6 on randomised 12-element posets", okb, True,
               {"cases": {k: [v["n_B3"], v["n_B3_induced"]] for k, v in b3.items()}, "networkx_trials": len(nx_cases)})
    # ---- Forman curvature: flat on interior links of [n]^d for every d; 4-deg-deg without 2-cells
    fl = {}
    okf = True
    for dims in ([7, 7], [5, 5, 5]):
        pts = list(itertools.product(*[range(a) for a in dims]))
        C = gen_grid(dims)
        chn.load(C)
        chn.set_params({})
        L = links_of(C)
        vals_int, n_int = set(), 0
        for a, b in zip(*np.nonzero(L)):
            pa, pb = pts[a], pts[b]
            if all(1 <= x <= m - 2 for x, m in zip(pa, dims)) and all(1 <= x <= m - 2 for x, m in zip(pb, dims)):
                vals_int.add(int(lib.cs_forman_edge(chn.h, int(a), int(b))))
                n_int += 1
        fl[f"open grid {dims}"] = {"interior_links": n_int, "F_values": sorted(vals_int)}
        okf &= (n_int > 0 and vals_int == {0})
    # d=4: the open grid [5]^4 exceeds MAXN, so use the quotient of Z^4 by <3(e_i-e_0)> written as a tower with
    # layers Z_3^3 (4 layers, 108 elements); links between layers 1 and 2 have complete Z^4 neighbourhoods.
    T4 = gen_tower(108, (3, 3, 3), ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)))
    chn.load(T4)
    chn.set_params({})
    L = links_of(T4)
    v4, n4 = set(), 0
    for a, b in zip(*np.nonzero(L)):
        if a // 27 == 1 and b // 27 == 2:
            v4.add(int(lib.cs_forman_edge(chn.h, int(a), int(b))))
            n4 += 1
    fl["Z^4 quotient tower (Z_3^3 layers), bulk links"] = {"interior_links": n4, "F_values": sorted(v4)}
    okf &= (n4 > 0 and v4 == {0})
    XL = gen_xladder(12, 2)
    chn.load(XL)
    chn.set_params({})
    fl["crossed ladder K_{2,2} stack, bulk link"] = {"F_values": [int(lib.cs_forman_edge(chn.h, 4, 6))]}
    Ttree = gen_tree(31)
    chn.load(Ttree)
    chn.set_params({})
    Lt = links_of(Ttree)
    deg = Lt.sum(axis=0) + Lt.sum(axis=1)
    tree_ok = all(int(lib.cs_forman_edge(chn.h, int(a), int(b))) == 4 - deg[a] - deg[b]
                  for a, b in zip(*np.nonzero(Lt)))
    okf &= tree_ok
    out["forman_limits"] = fl
    checks.add("Forman curvature with diamond 2-cells: F=0 on all bulk links of the cubic lattice in d=2,3,4; "
               "F=4-deg(u)-deg(v) on a tree (limiting cases only; the formula itself is recalled, not sourced)",
               okf, True, {"grids": fl, "tree_formula_ok": bool(tree_ok)})
    # ---- bulk densities: engine difference-of-stacks against the independent from-definition anchored count
    dens, bad = bulk_densities()
    out["bulk_densities_per_element"] = dens
    kkk = {k: math.comb(k, 3) * k * (k - 1) * (k - 2) * k for k in (3, 4, 5)}
    ok_k = all(abs(dens[f"xladder{k} (K_{{{k},{k}}} stack)"]["n_B3"] - kkk[k]) < 1e-9
               and dens[f"xladder{k} (K_{{{k},{k}}} stack)"]["n_B3_induced"] == 0 for k in (3, 4, 5))
    checks.add("exact bulk densities per element: engine (difference of stacks) == independent Python count anchored "
               "at bulk elements, for 9 periodic structures; K_{k,k} stacks carry C(k,3)k(k-1)(k-2)k sub-digraph "
               "cubes and no chord-free cube", bad == 0 and ok_k, True,
               {k: [v["max_link_degree"], v["p_dia"], v["n_B3"], v["n_B3_induced"]] for k, v in dens.items()})
    # ---- sub-lemmas of theorem T2 on explicit capped posets (ported from the verifier)
    sub = []
    cases = [("K33 stack", gen_xladder(24, 3), 3), ("K44 stack", gen_xladder(32, 4), 4), ("K55 stack", gen_xladder(30, 5), 5),
             ("tower Z2xZ4", gen_tower(48, *TOWER_K3), 3), ("tower Z2xZ2xZ4", gen_tower(80, *TOWER_K4), 4)]
    for t in range(6):
        k = 3 + t % 3
        w = 6 + t
        A = np.zeros((6 * w, 6 * w), dtype=bool)
        for lay in range(5):
            for _ in range(k):
                perm = rng.permutation(w)
                A[lay * w + np.arange(w), (lay + 1) * w + perm] = True
        cases.append((f"random layered k={k} #{t}", closure(A), k))
    for name, C, k in cases:
        L = links_of(C)
        n = L.shape[0]
        Li = L.astype(np.int64)
        W2 = Li @ Li
        p_dia = int((W2 >= 2).sum())
        ovl = int((np.maximum(0, W2 - 2) ** 2).sum())
        ds = diamonds_of(L)
        per_link = {}
        for d in ds:
            for e in d:
                per_link[e] = per_link.get(e, 0) + 1
        max_per_link = max(per_link.values()) if per_link else 0
        onep = {}
        for d in ds:
            onep.setdefault((d[0][0], d[2][1]), d)
        used, m = set(), 0
        for d in onep.values():
            if not (set(d) & used):
                used |= set(d)
                m += 1
        chn.load(C)
        chn.set_params(dict(BASE_PARAMS, gam=1.0, b_ovl=0.8, kappa=k))
        row = chn.measure()
        cub = int(row[CI["n_b3"]])
        iso = int(row[CI["iso"]])
        sub.append({"case": name, "N": n, "kappa": k, "cap_respected": bool(py_maxdeg(C) <= k),
                    "p_dia<=N k^2/2": bool(p_dia <= n * k * k / 2), "ovl<=N k^4": bool(ovl <= n * k ** 4),
                    "max_diamonds_per_link<=2k(k-1)": bool(max_per_link <= 2 * k * (k - 1)),
                    "greedy_link_disjoint>=p_dia/(8k(k-1)+1)": bool(m >= p_dia / (8 * k * (k - 1) + 1)),
                    "n_B3<=C(k,3)k^4 N": bool(cub <= math.comb(k, 3) * k ** 4 * n),
                    "gam*iso+b_ovl*ovl<=(gam k+b_ovl k^4)N": bool(1.0 * iso + 0.8 * ovl <= (1.0 * k + 0.8 * k ** 4) * n)})
    vdw = []
    for w, k in ((4, 2), (5, 2), (6, 2), (6, 3), (7, 3)):
        ex = count_regular_bipartite(w, k)
        bound = ((w - k) / math.e) ** (k * w) / math.factorial(k) ** w
        vdw.append({"w": w, "k": k, "exact": int(ex), "lower_bound": rnd(bound), "holds": bool(ex >= bound)})
    ok_sub = all(all(v for kk, v in s.items() if isinstance(v, bool)) for s in sub) and all(v["holds"] for v in vdw)
    out["T2_sublemmas"] = {"capped_posets": sub, "regular_bipartite_count_vs_bound": vdw}
    checks.add("T2 sub-lemmas on 11 explicit capped posets (p_dia, ovl, diamonds per link, link-disjoint diamonds, "
               "n_B3, energy bound of the layered class) and the van der Waerden count bound against exact counts of "
               "k-regular bipartite graphs", ok_sub, True,
               {"posets": len(sub), "exact_regular_bipartite_counts": [v["exact"] for v in vdw]})
    return out


# =============================================================================
# M2: REFERENCE ENSEMBLES, ESTIMATOR CALIBRATION, SIZE AND POWER OF THE ACCEPTANCE TESTS
# =============================================================================
def gs_expected(d, nbar, m):
    """Glaser-Surya (arXiv:1309.3403) eq. (16)+(18): expected number of m-element order intervals in a Poisson
    sprinkling of mean nbar into an Alexandrov interval of d-dim Minkowski space.  LITERATURE formula."""
    import mpmath as mp
    mp.mp.dps = 60 + int(1.2 * nbar)
    nb = mp.mpf(nbar)
    tot = mp.mpf(0)
    dd = mp.mpf(d)
    nmax = int(6 * nbar + 80)
    for n in range(m, nmax):
        G = mp.gamma(dd * n / 2 + 1) * mp.gamma(dd * (n + 1) / 2 + 1) / (mp.gamma(dd * (n + 2) / 2) * mp.gamma(dd * (n + 3) / 2))
        tot += (-1) ** (n + m) * nb ** (n + 2) * mp.factorial(n) / (mp.factorial(n - m) * mp.factorial(n + 2)) * G
    return float(mp.gamma(dd) ** 2 / mp.factorial(m) * tot)


def exact_2d_links(nbar):
    """Own derivation (d=2, Poisson): <N_0> = nbar^2 int_0^1 int_0^1 (1-a)(1-b) exp(-nbar a b) da db
    = sum_n (-nbar)^(n+2) n!/((n+2)!)^2 ; evaluated by quadrature (independent of the series)."""
    from scipy.integrate import dblquad
    val, _ = dblquad(lambda b, a: (1 - a) * (1 - b) * math.exp(-nbar * a * b), 0, 1, 0, 1, epsabs=1e-12, epsrel=1e-12)
    return nbar * nbar * val


def calib_task(args):
    name, N, seed, nreal = args
    rng = np.random.default_rng(seed)
    ch = Chain()
    obs = []
    for _ in range(nreal):
        C = gen_reference(name, N, rng)
        C = relabel(closure(C) if name in ("kr", "bilayer") else C, rng)
        ch.load(C)
        ch.set_params({})
        if ch.check() != 0:
            raise AssertionError(f"engine check failed on reference {name}")
        obs.append(heavy_obs(C, ch.measure()))
    return name, N, obs


def light_obs(C, bins=INT_BINS):
    """Cheap label-invariant observables of one configuration, written independently of heavy_obs (float BLAS
    products instead of integer products): ordering fraction, longest chain, interval abundances N_0..N_7 and,
    per dyadic interval-size bin, [number of intervals, relations inside them, interior pairs inside them];
    plus the legacy per-configuration clipped statistic (dmm_dev, populated bins) of the withdrawn rule."""
    N = C.shape[0]
    Cf = C.astype(np.float64)
    C2 = Cf @ Cf
    C3 = C2 @ Cf
    nint = np.rint(C2[C]).astype(np.int64)
    rint = np.rint(C3[C]).astype(np.int64)
    R = 2.0 * float(C.sum()) / (N * (N - 1))
    order = np.argsort(C.sum(axis=0), kind="stable")
    lev = np.ones(N, dtype=np.int64)
    for v in order:
        p = C[:, v]
        if p.any():
            lev[v] = 1 + lev[p].max()
    Nk = np.bincount(nint, minlength=8)[:8]
    raw = np.zeros((len(bins), 3), dtype=np.int64)
    leg_d = []
    for b, (lo, hi) in enumerate(bins):
        sel = (nint >= lo) & (nint < hi)
        cnt = int(sel.sum())
        if cnt:
            raw[b] = (cnt, int(rint[sel].sum()), int((nint[sel] * (nint[sel] - 1) // 2).sum()))
        if cnt >= MIN_PAIRS and b < len(INT_BINS):
            leg_d.append(dmm_from_R(raw[b, 1] / raw[b, 2]))
    dglob = dmm_from_R(R)
    leg_dev = max(abs(x - dglob) for x in leg_d) if leg_d else float("nan")
    return R, int(lev.max()), Nk, raw, leg_dev, len(leg_d)


def light_task(args):
    """Worker: n_real sprinklings of dimension d at size N -> arrays of light observables."""
    N, d, seed, nreal, long_bins = args     # d: sprinkling dimension (int) or a non-manifold class name
    rng = np.random.default_rng(seed)
    bins = INT_BINS_LONG if long_bins else INT_BINS
    R = np.zeros(nreal)
    Lm = np.zeros(nreal)
    Nk = np.zeros((nreal, 8))
    raw = np.zeros((nreal, len(bins), 3), dtype=np.int64)
    ldev = np.zeros(nreal)
    lpop = np.zeros(nreal)
    for r in range(nreal):
        C = gen_sprinkle(N, d, rng) if isinstance(d, int) else closure(gen_reference(d, N, rng))
        R[r], Lm[r], Nk[r], raw[r], ldev[r], lpop[r] = light_obs(C, bins)
    return N, d, {"R": R, "Lmax": Lm, "Nk": Nk, "raw": raw, "legacy_dev": ldev, "legacy_pop": lpop}


def scale_stat(R_glob, bins, nsnap):
    """Interval scale-invariance statistic of test A2 from POOLED per-bin counts (sum over nsnap configurations).
    A bin is usable if it holds on average >= MIN_PAIRS intervals and >= MIN_DEN interior pairs per configuration.
    Returns (dev, usable bin indices, per-bin d_MM list, saturated flag).  dev = max |d_MM(bin) - d_MM(global)| over
    usable bins, None if there is no usable bin; a usable bin whose pooled ordering fraction is <= f(D_CLIP)
    (interior elements with essentially no relations among them) sets saturated=True and dev=inf (a failure of
    scale invariance that is reported as such, not clipped into a finite number)."""
    dglob = dmm_from_R(R_glob)
    usable, dlist, sat, dev = [], [], False, None
    for b in range(len(bins)):
        cnt, num, den = int(bins[b][0]), int(bins[b][1]), int(bins[b][2])
        if cnt >= MIN_PAIRS * nsnap and den >= MIN_DEN * nsnap:
            usable.append(b)
            Rb = num / den
            if dmm_saturated(Rb):
                sat = True
                dlist.append(None)
                dev = math.inf
            else:
                db = dmm_from_R(Rb)
                dlist.append(db)
                if dev is None or abs(db - dglob) > dev:
                    dev = abs(db - dglob)
        else:
            dlist.append(None)
    return dev, usable, dlist, sat


def chain_tests(stat, N, light):
    """Acceptance tests A1-A3 of the docstring for one chain (or one emulated chain).
    stat = {"R": mean ordering fraction, "Lmax": mean longest chain, "Nk_per_N": mean N_k/N (k=0..7),
            "bins": pooled [cnt, num, den] per bin, "nsnap": number of pooled configurations}."""
    ref = light[str(N)]
    R = float(stat["R"])
    dc = dmm_from_R(R)
    dev, usable, dlist, sat = scale_stat(R, stat["bins"], stat["nsnap"])
    out = {"d_mm": rnd(dc), "d_mm_saturated": dmm_saturated(R), "nominal_window_3_4": bool(3.0 <= dc <= 4.0),
           "band_3to4": bool(ref["band_3to4"][0] <= dc <= ref["band_3to4"][1]),
           "usable_bins": len(usable), "dmm_by_bin": [rnd(x, 4) for x in dlist],
           "scale_dev": (None if dev is None or not math.isfinite(dev) else rnd(dev, 4)), "scale_saturated_bin": bool(sat)}
    nk = np.array(stat["Nk_per_N"], dtype=float)
    for d in (2, 3, 4):
        r = ref[f"d{d}"]
        a1 = bool(r["d_mm_q05_q95"][0] <= dc <= r["d_mm_q05_q95"][1])
        if r["A2_tolerance_q95"] is None:
            a2 = None                                   # not applicable at this N for this d
        elif dev is None:
            # this chain has no usable bin: a failure only if essentially every genuine chain has one
            a2 = False if r["A2_frac_chains_with_usable_bin"] >= 0.95 else None
        else:
            a2 = bool(dev <= r["A2_tolerance_q95"])
        z = (nk - np.array(r["Nk_per_N_mean"])) / np.sqrt(np.array(r["Nk_per_N_sd"]) ** 2 + 0.02 ** 2)
        zl = (float(stat["Lmax"]) - r["Lmax_mean_sd"][0]) / math.sqrt(r["Lmax_mean_sd"][1] ** 2 + 0.25)
        a3 = bool(float(np.abs(z).max()) < 4.0 and abs(zl) < 4.0)
        out[f"d{d}"] = {"A1": a1, "A2": a2, "A3": a3, "pass": bool(a1 and a3 and (a2 is not False)),
                        "Nk_max_abs_z": rnd(float(np.abs(z).max()), 4), "Lmax_z": rnd(zl, 4)}
    out["candidate_3or4"] = bool(out["d3"]["pass"] or out["d4"]["pass"])
    return out


def t2_crossover_table():
    """Size N at which the bound of theorem T2 drops below 1, with N treated as a real number and the number of
    layers l optimised continuously (ported from the verifier's solver; replaces the former scan up to 10^70)."""
    def per_element(lnN, kap, eps, mu, nu, gam, b_ovl):
        c2 = math.comb(kap, 3) * kap ** 4
        T = kap - 4 * eps
        U = eps * (1 + 3 * lnN - math.log(eps)) + T * (1 + lnN - math.log(T)) + (mu * kap * kap / 2 + nu * c2)
        if lnN < 600:
            U += math.log(T * math.exp(lnN) + 1) / math.exp(lnN)

        def neg_lo(logl):
            lnw = lnN - logl
            if lnw < math.log(kap + 1.0001):
                return 1e300
            ln_wk = lnw + math.log1p(-kap * math.exp(-lnw))
            return -((1 - math.exp(-logl)) * (kap * (ln_wk - 1) - math.lgamma(kap + 1)) - (gam * kap + b_ovl * kap ** 4))

        hi = min(40.0, max(math.log(2.0) + 1e-6, lnN - math.log(kap + 1.01)))
        r = minimize_scalar(neg_lo, bounds=(math.log(2.0), hi), method="bounded", options={"xatol": 1e-10})
        return U + r.fun, math.exp(r.x)

    out = {}
    for kap, mu, nu, gam, b_ovl in ((3, 0.3, 0.0, 1.0, 0.8), (3, 1.2, 0.0, 1.0, 0.8), (3, 3.0, 0.0, 1.0, 0.8),
                                    (3, 3.0, 2.0, 1.0, 0.8), (4, 3.0, 0.0, 1.0, 0.8), (3, 0.0, 0.0, 0.0, 0.0)):
        for eps in (0.5, 0.1):
            key = f"kappa={kap},mu={mu},nu={nu},gam={gam},b_ovl={b_ovl},eps={eps}"
            f = lambda x: per_element(x, kap, eps, mu, nu, gam, b_ovl)[0]
            lo, hi = math.log(1e3), 1e6
            if f(hi) >= 0:
                out[key] = {"log10_N_crossover": None, "note": "no crossover below ln N = 1e6"}
            elif f(lo) < 0:
                out[key] = {"log10_N_crossover": 3.0, "note": "bound already below 1 at N = 1e3"}
            else:
                x = brentq(f, lo, hi, xtol=1e-9)
                out[key] = {"log10_N_crossover": rnd(x / math.log(10.0), 5), "optimal_layers": rnd(per_element(x, kap, eps, mu, nu, gam, b_ovl)[1], 4)}
    return out


def m2_calibration(cfg, checks, seed, pool):
    print("== M2: reference ensembles, calibration, size and power of the acceptance tests ==")
    out = {}
    # ---- benchmark against Glaser-Surya closed form (Poisson sprinklings)
    rng = np.random.default_rng(seed + 11)
    nbar = cfg["gs_nbar"]
    bench = {}
    worst_z = 0.0
    for d in (2, 3, 4):
        acc = np.zeros((cfg["gs_real"], 4))
        rel = np.zeros(cfg["gs_real"])
        for r in range(cfg["gs_real"]):
            n = int(rng.poisson(nbar))
            if n < 2:
                continue
            C = gen_sprinkle(n, d, rng)
            Ci = C.astype(np.int64)
            nint = (Ci @ Ci)[C]
            acc[r] = np.bincount(nint, minlength=4)[:4]
            rel[r] = C.sum()
        mean = acc.mean(axis=0)
        se = acc.std(axis=0, ddof=1) / math.sqrt(cfg["gs_real"])
        th = [gs_expected(d, nbar, m) for m in range(4)]
        z = [(mean[m] - th[m]) / se[m] for m in range(4)]
        th_rel = nbar ** 2 * mm_f(d) / 2.0
        z_rel = (rel.mean() - th_rel) / (rel.std(ddof=1) / math.sqrt(cfg["gs_real"]))
        bench[f"d{d}"] = {"mc_mean_N0..N3": [rnd(x) for x in mean], "mc_se": [rnd(x) for x in se],
                          "glaser_surya_formula": [rnd(x) for x in th], "z": [rnd(x, 3) for x in z],
                          "relations_mc": rnd(rel.mean()), "relations_MM": rnd(th_rel), "z_relations": rnd(z_rel, 3)}
        worst_z = max(worst_z, max(abs(x) for x in z), abs(z_rel))
    ex2 = exact_2d_links(nbar)
    gs2 = gs_expected(2, nbar, 0)
    checks.add("d=2 link abundance: own integral (quadrature) vs Glaser-Surya eq.(16) series, relative 1e-8",
               abs(ex2 - gs2) < 1e-8 * abs(ex2), True, {"own_integral": rnd(ex2, 10), "gs_series": rnd(gs2, 10)})
    checks.add(f"sprinkling generator + interval counting vs Glaser-Surya <N_m^d> (literature formula), Poisson mean "
               f"{nbar}, d=2,3,4, m=0..3, and the Myrheim-Meyer relation count: all |z| < 4", worst_z < 4.0, True,
               {"worst_abs_z": rnd(worst_z, 3), "realisations": cfg["gs_real"]})
    out["glaser_surya_benchmark"] = bench
    # ---- submit everything that runs in the pool: heavy reference table, light sprinkling ensembles, required-N
    Ns_all = sorted(set(cfg["Ns"]) | set(cfg["probe_Ns"]))
    heavy_tasks = []
    for N in cfg["Ns"]:
        for k, name in enumerate(REF_CLASSES):
            nreal = cfg["calib_real"] if name in STOCHASTIC_REFS else 1
            heavy_tasks.append((name, N, seed + 100000 + 1000 * N + k, nreal))
    n_light = cfg["light_real"] - cfg["light_real"] % cfg["nsnap"]
    light_tasks = [(N, d, seed + 300000 + 1000 * N + d, n_light, False) for N in Ns_all for d in (2, 3, 4)]
    NON_MANIFOLD = ("bilayer", "kr")
    light_tasks += [(N, nm, seed + 350000 + 1000 * N + k, n_light, False) for N in Ns_all for k, nm in enumerate(NON_MANIFOLD)]
    need_tasks = [(N, d, seed + 400000 + 10 * N + d, (cfg["need_real"] if N <= 400 else max(6, cfg["need_real"] // 4)), True)
                  for N in cfg["need_Ns"] for d in (3, 4)]
    fut_h = [pool.submit(calib_task, t) for t in heavy_tasks]
    fut_l = [pool.submit(light_task, t) for t in light_tasks]
    fut_n = [pool.submit(light_task, t) for t in need_tasks]
    refs = {}
    for f in fut_h:
        name, N, obs = f.result()
        refs[(name, N)] = obs
    table = {}
    feats = {}
    for N in cfg["Ns"]:
        table[str(N)] = {}
        feats[N] = {}
        for name in REF_CLASSES:
            obs = refs[(name, N)]
            agg = aggregate_heavy(obs, N)
            F = np.array([feature_vector(o, N) for o in obs])
            feats[N][name] = (F.mean(axis=0), F.std(axis=0))
            entry = {k: agg[k] for k in SCALAR_KEYS}
            entry["Nk_per_N"] = agg["Nk_per_N"]
            entry["Nk_per_N_sd"] = agg["Nk_per_N_sd"]
            entry["ds_curve"] = agg["ds_curve"]
            entry["n_real"] = len(obs)
            table[str(N)][name] = entry
    out["table"] = table
    out["table_note"] = ("heavy reference table (mean, sd, n) from calib_real realisations per stochastic class; it "
                         "feeds only the nearest-reference heuristic and the L_max exponents.  Sprinkling bands and "
                         "tolerances used by the acceptance tests come from the larger 'light' ensembles below.")
    # ---- light sprinkling ensembles: bands, A2 tolerance, acceptance matrix
    raw = {}
    for f in fut_l:
        N, d, arrs = f.result()
        raw[(N, d)] = arrs
    nsnap = cfg["nsnap"]
    n_emul = n_light // nsnap
    light = {}
    emul = {}
    for N in Ns_all:
        e = {}
        for d in (2, 3, 4):
            a = raw[(N, d)]
            dm = np.array([dmm_from_R(x) for x in a["R"]])
            nk = a["Nk"] / N
            em = []
            for k in range(n_emul):
                sl = slice(k * nsnap, (k + 1) * nsnap)
                em.append({"R": float(a["R"][sl].mean()), "Lmax": float(a["Lmax"][sl].mean()),
                           "Nk_per_N": nk[sl].mean(axis=0), "bins": a["raw"][sl].sum(axis=0), "nsnap": nsnap})
            emul[(N, d)] = em
            st = [scale_stat(x["R"], x["bins"], nsnap) for x in em]
            n_us = np.array([len(s[1]) for s in st])
            devs = np.array([s[0] for s in st if s[0] is not None], dtype=float)
            applicable = float(np.mean(n_us >= 1))
            tol = None
            if applicable >= 0.5 and devs.size >= 8:
                q = float(np.quantile(devs, 0.95))
                tol = q if math.isfinite(q) else None
            e[f"d{d}"] = {"n_real": int(len(dm)), "R_mean_sd": [rnd(a["R"].mean()), rnd(a["R"].std())],
                          "R_exact_MM": rnd(mm_f(d)), "d_mm_mean_sd": [rnd(dm.mean()), rnd(dm.std())],
                          "d_mm_q05_q95": [rnd(np.quantile(dm, 0.05)), rnd(np.quantile(dm, 0.95))],
                          "frac_single_realisations_in_nominal_window_3_4": rnd(np.mean((dm >= 3.0) & (dm <= 4.0))),
                          "Nk_per_N_mean": [rnd(x) for x in nk.mean(axis=0)], "Nk_per_N_sd": [rnd(x) for x in nk.std(axis=0)],
                          "Lmax_mean_sd": [rnd(a["Lmax"].mean()), rnd(a["Lmax"].std())],
                          "emulated_chains": int(n_emul), "snapshots_per_emulated_chain": int(nsnap),
                          "A2_mean_usable_bins": rnd(n_us.mean()), "A2_frac_chains_with_usable_bin": rnd(applicable),
                          "A2_frac_chains_with_2_usable_bins": rnd(np.mean(n_us >= 2)),
                          "A2_tolerance_q95": (None if tol is None else rnd(tol, 4)),
                          "A2_status": ("applicable" if tol is not None else "not applicable at this N")}
        e["band_3to4"] = [e["d3"]["d_mm_q05_q95"][0], e["d4"]["d_mm_q05_q95"][1]]
        light[str(N)] = e
    acc_m = {}
    for N in Ns_all:
        m = {}
        for dt in (2, 3, 4):
            res = [chain_tests(x, N, light) for x in emul[(N, dt)]]
            m[f"true_d{dt}"] = {f"passes_test_d{dd}": rnd(np.mean([r[f"d{dd}"]["pass"] for r in res])) for dd in (2, 3, 4)}
            m[f"true_d{dt}"]["in_nominal_window_3_4"] = rnd(np.mean([r["nominal_window_3_4"] for r in res]))
            m[f"true_d{dt}"]["in_band_3to4"] = rnd(np.mean([r["band_3to4"] for r in res]))
            m[f"true_d{dt}"]["candidate_3or4"] = rnd(np.mean([r["candidate_3or4"] for r in res]))
            m[f"true_d{dt}"]["A2_applicable_for_own_d"] = light[str(N)][f"d{dt}"]["A2_status"] == "applicable"
        acc_m[str(N)] = m
    # ---- the same per-chain tests applied to emulated chains of NON-MANIFOLD ensembles (power against them)
    non_man = {}
    for N in Ns_all:
        e = {}
        for nm in NON_MANIFOLD:
            a = raw[(N, nm)]
            nk = a["Nk"] / N
            res = []
            for k in range(n_emul):
                sl = slice(k * nsnap, (k + 1) * nsnap)
                res.append(chain_tests({"R": float(a["R"][sl].mean()), "Lmax": float(a["Lmax"][sl].mean()),
                                        "Nk_per_N": nk[sl].mean(axis=0), "bins": a["raw"][sl].sum(axis=0), "nsnap": nsnap},
                                       N, light))
            e[nm] = {"d_mm_of_mean_R": rnd(dmm_from_R(float(a["R"].mean()))),
                     "in_nominal_window_3_4": rnd(np.mean([r["nominal_window_3_4"] for r in res])),
                     "in_band_3to4": rnd(np.mean([r["band_3to4"] for r in res])),
                     "passes_test_d2": rnd(np.mean([r["d2"]["pass"] for r in res])),
                     "passes_test_d3": rnd(np.mean([r["d3"]["pass"] for r in res])),
                     "passes_test_d4": rnd(np.mean([r["d4"]["pass"] for r in res]))}
        non_man[str(N)] = e
    # ---- emulation of the WITHDRAWN acceptance rule (hard window [3,4] on a pooled mean; clipped tolerance)
    legacy = {}
    for N in cfg["Ns"]:
        q = [float(np.nanquantile(raw[(N, dd)]["legacy_dev"], 0.95)) for dd in (3, 4)
             if np.isfinite(raw[(N, dd)]["legacy_dev"]).any()]
        q95 = max(q) if q else None
        for d in (3, 4):
            a = raw[(N, d)]
            per = 40
            ng = len(a["R"]) // per
            c1 = c2 = c12 = 0
            for g in range(ng):
                sl = slice(g * per, (g + 1) * per)
                Rch = a["R"][sl].reshape(5, 8).mean(axis=1)
                dv = a["legacy_dev"][sl].reshape(5, 8)
                chain_dev = [float(np.nanmean(r)) for r in dv if np.isfinite(r).any()]
                pop = float(a["legacy_pop"][sl].mean())
                dmm = dmm_from_R(float(Rch.mean()))
                C1 = 3.0 <= dmm <= 4.0
                C2 = bool(chain_dev) and q95 is not None and pop >= 1.0 and float(np.mean(chain_dev)) <= q95
                c1 += C1
                c2 += C2
                c12 += (C1 and C2)
            legacy[f"N{N}_true_d{d}"] = {"emulated_groups": int(ng), "clipped_tolerance_q95": rnd(q95, 4),
                                         "mean_populated_bins": rnd(a["legacy_pop"].mean()),
                                         "P(C1)": rnd(c1 / max(ng, 1)), "P(C2)": rnd(c2 / max(ng, 1)),
                                         "P(C1 and C2)": rnd(c12 / max(ng, 1))}
    two = cfg["Ns"][-2:]
    for d in (3, 4):
        legacy[f"P(YES)_true_d{d}"] = {
            "rule": f"C1 and C2 at both N={two[0]} and N={two[-1]} (independent groups)",
            "value": rnd(float(np.prod([legacy[f"N{N}_true_d{d}"]["P(C1 and C2)"] for N in two])))}
    # ---- which N does an interval scale-invariance test for d = 3, 4 need?
    need = {}
    for f in fut_n:
        N, d, a = f.result()
        rows = []
        pops = []
        for r in range(len(a["R"])):
            pops.append(int(sum(1 for b in range(len(INT_BINS_LONG)) if a["raw"][r, b, 0] >= MIN_PAIRS and a["raw"][r, b, 2] >= MIN_DEN)))
        for b, (lo, hi) in enumerate(INT_BINS_LONG):
            ok = (a["raw"][:, b, 0] >= MIN_PAIRS) & (a["raw"][:, b, 2] >= MIN_DEN) & (a["raw"][:, b, 1] > 0)
            dv = np.array([dmm_from_R(a["raw"][r, b, 1] / a["raw"][r, b, 2]) for r in np.flatnonzero(ok)])
            rows.append([lo, hi, rnd(ok.mean(), 3), rnd(dv.mean(), 4) if dv.size else None, rnd(dv.std(), 3) if dv.size else None])
        good = sum(1 for r in rows if r[2] is not None and r[2] >= 0.9 and r[4] is not None and r[4] <= 0.5)
        need[f"d{d}_N{N}"] = {"n_real": int(len(a["R"])), "mean_usable_bins_single_configuration": rnd(np.mean(pops)),
                              "bins_usable_in_90pct_with_sd<=0.5": int(good),
                              "per_bin[lo,hi,frac_usable,mean_dmm,sd_dmm]": rows}
    rule = ("smallest tested N such that, at this and at every larger tested N, at least 3 dyadic bins are usable in "
            ">= 90% of single configurations with per-bin d_MM scatter <= 0.5")
    needN = {}
    for d in (3, 4):
        good_from = None
        for N in sorted(cfg["need_Ns"], reverse=True):
            if need[f"d{d}_N{N}"]["bins_usable_in_90pct_with_sd<=0.5"] >= 3:
                good_from = N
            else:
                break
        needN[f"d{d}"] = good_from
    out["light"] = light
    out["power"] = {
        "acceptance_matrix": acc_m,
        "acceptance_matrix_note": ("fraction of emulated chains (means over nsnap independent genuine sprinklings of "
                                   "dimension true_d) that pass the per-chain test A1&A3&(A2 if applicable) for the "
                                   "tested dimension; diagonal = size of the test, off-diagonal = 1 - power"),
        "non_manifold_pass_rates": non_man,
        "non_manifold_note": ("fraction of emulated chains of random bilayers (two layers, relations iid 1/2) and of "
                              "three-layer Kleitman-Rothschild orders that pass the per-chain sprinkling tests"),
        "withdrawn_rule_emulation": legacy,
        "withdrawn_rule_note": ("rule of the first version of this lab: C1 = d_MM of the mean ordering fraction pooled "
                                "over 5 chains in [3,4]; C2 = pooled clipped dmm_dev <= max over d=3,4 of its 95% "
                                "quantile and >= 1 populated bin on average; YES needs C1 and C2 at the two largest N. "
                                "Emulated on genuine sprinklings (5 chains x 8 snapshots per group)."),
        "required_N_for_interval_test": need, "required_N_rule": rule, "required_N": needN,
        "tested_sizes": cfg["need_Ns"]}
    # ---- L_max growth exponents of the references over the run sizes (heavy table)
    Ns = np.array(cfg["Ns"], dtype=float)
    expo = {}
    for name in REF_CLASSES:
        lm = np.array([table[str(N)][name]["Lmax"][0] for N in cfg["Ns"]], dtype=float)
        e = {"Lmax": [rnd(x) for x in lm]}
        if len(Ns) >= 2 and np.all(lm > 0):
            e["alpha_Lmax"] = rnd(np.polyfit(np.log(Ns), np.log(lm), 1)[0])
        expo[name] = e
    for d in (2, 3, 4):   # sprinklings: use the large light ensembles
        lm = np.array([light[str(N)][f"d{d}"]["Lmax_mean_sd"][0] for N in cfg["Ns"]], dtype=float)
        expo[f"sprinkle{d}"] = {"Lmax": [rnd(x) for x in lm], "alpha_Lmax": rnd(np.polyfit(np.log(Ns), np.log(lm), 1)[0]) if len(Ns) >= 2 else None,
                                "asymptotic": rnd(1.0 / d), "source": "light ensembles"}
    out["growth_exponents"] = expo
    # ---- classifier: scale floors and self-test
    floors = {}
    for N in cfg["Ns"]:
        M = np.array([feats[N][name][0] for name in REF_CLASSES])
        floors[N] = 0.05 * (M.max(axis=0) - M.min(axis=0)) + 1e-6
    out["_feats"] = feats
    out["_floors"] = floors
    conf = {}
    acc_tot, n_tot = 0, 0
    rng = np.random.default_rng(seed + 12)
    chn = Chain()
    for N in cfg["Ns"]:
        for name in sorted(STOCHASTIC_REFS):
            hits = 0
            for _ in range(cfg["classify_tests"]):
                C = relabel(closure(gen_reference(name, N, rng)), rng)
                chn.load(C)
                chn.set_params({})
                o = heavy_obs(C, chn.measure())
                cls, dist, _ = classify(feature_vector(o, N), N, out)
                hits += (cls == name)
            conf[f"{name}@N{N}"] = rnd(hits / cfg["classify_tests"])
            acc_tot += hits
            n_tot += cfg["classify_tests"]
    out["classifier_selftest_accuracy"] = conf
    checks.add("nearest-reference heuristic: accuracy >= 0.8 overall on fresh realisations of the stochastic references "
               "(soft; the heuristic only supplies descriptive labels for converged groups)",
               (acc_tot / max(n_tot, 1)) >= 0.8, False,
               {"overall": rnd(acc_tot / max(n_tot, 1)), "worst": min(conf.values()) if conf else None})
    # ---- soft sanity checks of the acceptance tests on genuine sprinklings
    diag = [acc_m[str(N)][f"true_d{d}"][f"passes_test_d{d}"] for N in cfg["Ns"] for d in (2, 3, 4)]
    checks.add("size of the per-chain acceptance test: emulated chains of genuine d-dim sprinklings pass their own "
               "test in >= 80% of cases at every scan size (soft)", min(diag) >= 0.8, False,
               {"min_diagonal_acceptance": rnd(min(diag)), "by_N_d": diag})
    checks.add("power statement (informational): P(YES) of the withdrawn rule on a genuine 4D sprinkling, and the "
               "size at which the interval test A2 becomes usable", None, False,
               {"withdrawn_rule_P(YES)_true_d4": legacy["P(YES)_true_d4"]["value"],
                "withdrawn_rule_P(YES)_true_d3": legacy["P(YES)_true_d3"]["value"],
                "A2_status_for_d4_by_N": {str(N): light[str(N)]["d4"]["A2_status"] for N in Ns_all},
                "required_N": needN, "tested_sizes": cfg["need_Ns"]})
    return out


CLASS_NONE_THRESHOLD = 3.0


def classify(fv, N, calib, exclude=()):
    """Nearest calibrated reference (descriptive heuristic).  Each reference class is a diagonal Gaussian in
    feature space with standard deviation sqrt(sd_class^2 + floor^2); classes are ranked by the negative
    log-likelihood and the result is 'none' if the RMS z-score to the winner exceeds the threshold.
    Returns (class, rms_z, [best, rms_z, runner-up, rms_z])."""
    feats, floor = calib["_feats"][N], calib["_floors"][N]
    ds = []
    for name, (mu, sd) in feats.items():
        if name in exclude:
            continue
        sig2 = sd * sd + floor * floor
        z2 = (fv - mu) ** 2 / sig2
        nll = float(np.sum(z2 + np.log(sig2 / (floor * floor))))
        ds.append((nll, float(np.sqrt(np.mean(z2))), name))
    ds.sort()
    best = ds[0]
    cls = best[2] if best[1] <= CLASS_NONE_THRESHOLD else "none"
    return cls, rnd(best[1], 4), [ds[0][2], rnd(ds[0][1], 4), ds[1][2], rnd(ds[1][1], 4)]


# =============================================================================
# M3: RUNS
# =============================================================================
F2_BASE = dict(b_cap=1.8, b_link=0.6, mu=1.2, b_ovl=0.8, kappa=3)
F3_BASE = dict(gam=1.0, mu=1.2, b_ovl=0.8, kappa=3, hard=1)
# decisive weak-coupling / exactly understood points that are re-run at larger N (module M5)
PROBE_POINTS = [("F1", "eps=2.0"), ("F2", "base(1.8,0.6,1.2,0.8;k3)"), ("F3", "mu=0.3"),
                ("F3", "base(g1,mu1.2,ovl0.8;k3)"), ("F3", "kappa=2,mu=3")]
# strong-coupling points that receive two-copy parallel tempering.  The list is FIXED IN THE SOURCE (it is not
# chosen from the outcome of the run).  First entries: the point at which per-chain window values occurred in the
# first version of this lab (F5, lam=2, mu=1.2), at every size the budget allows.
PT_TARGETS = {
    "quick": [("F5", "lam=2.0,mu=1.2", 16)],
    "standard": [("F5", "lam=2.0,mu=1.2", 24), ("F3", "mu=3.0", 24)],
    "full": [("F5", "lam=2.0,mu=1.2", 24), ("F5", "lam=2.0,mu=1.2", 32), ("F5", "lam=2.0,mu=1.2", 48),
             ("F3", "mu=3.0", 24), ("F3", "mu=3.0", 32), ("F3", "mu=3.0", 48), ("F6", "k5,nu_i=2,mu=3", 32)],
}
PT_STARTS = (("antichain", "chain", "sprinkle4", "bilayer"), ("grid3", "tower", "kr", "sprinkle2"))
# inverse-temperature ladder: 14 values tuned ONCE, before production, on swap acceptances of F5 (lam=2, mu=1.2)
# at N=48 (sampler tuning only; no observable was looked at for the choice); for smaller N the same curve is
# resampled with fewer points (K ~ sqrt(N), see MODES[...]["pt_K"]).
PT_BASE_LADDER = [1.0, 0.84, 0.70, 0.58, 0.48, 0.40, 0.33, 0.27, 0.22, 0.18, 0.15, 0.12, 0.095, 0.07]


def pt_ladder(K):
    x = np.linspace(0.0, 1.0, len(PT_BASE_LADDER))
    return [round(float(np.exp(np.interp(k / (K - 1.0), x, np.log(PT_BASE_LADDER)))), 4) for k in range(K)]


PT_MIN_TRIPS = 4          # round trips per copy inside the measurement window
PT_RHAT = 1.1             # split R-hat (2 copies x 2 halves) of R and E/N
PT_BLOCKS = 8             # blocks for the tempering error (4 per copy)
PT_BLOCK_TAU = 10.0       # each block must be at least this many integrated autocorrelation times long
LOG_CERT = -20.0          # theorem T3: log-probability bound below which a chain is certified outside the support
SLOW_FRAC = 1e-4          # a chain whose accepted-move fraction is below this is flagged "slow" (reported, not excluded)
MIN_CHAINS_CONVERGED = 4  # a group needs at least this many chains to be called converged
MIN_CHAINS_ERROR = 8      # a pooled standard error needs at least this many independent chains


def family_points(mode):
    """Coarse coupling grids.  `logN` multiplies every continuous coupling by ln(N)/ln(16)."""
    P = {}
    P["F0"] = [dict(tag="E=0")]
    P["F1"] = [dict(tag=f"eps={e}", eps=e) for e in (0.02, 0.1, 0.5, 2.0)] + \
              [dict(tag="eps=0.5*lnN/ln16", eps=0.5, logN=True), dict(tag="eps=2*lnN/ln16", eps=2.0, logN=True)]
    f2 = [dict(tag="base(1.8,0.6,1.2,0.8;k3)")]
    f2 += [dict(tag=f"mu={m}", mu=m) for m in (0.3, 2.4, 4.8)]
    f2 += [dict(tag=f"b_link={b}", b_link=b) for b in (0.0, 1.5)]
    f2 += [dict(tag=f"kappa={k}", kappa=k) for k in (2, 4)]
    f2 += [dict(tag="b_ovl=0", b_ovl=0.0)]
    f2 += [dict(tag="base*lnN/ln16", logN=True), dict(tag="mu=4.8,all*lnN/ln16", mu=4.8, logN=True)]
    P["F2"] = [dict(F2_BASE, **p) for p in f2]
    f3 = [dict(tag="base(g1,mu1.2,ovl0.8;k3)")]
    f3 += [dict(tag=f"mu={m}", mu=m) for m in (0.3, 3.0, 6.0)]
    f3 += [dict(tag=f"gam={g}", gam=g) for g in (0.0, 3.0)]
    f3 += [dict(tag="b_ovl=0,mu=3", b_ovl=0.0, mu=3.0)]
    f3 += [dict(tag=f"kappa={k},mu=3", kappa=k, mu=3.0) for k in (2, 4)]
    f3 += [dict(tag="mu=3,all*lnN/ln16", mu=3.0, logN=True), dict(tag="mu=6,all*lnN/ln16", mu=6.0, logN=True)]
    P["F3"] = [dict(F3_BASE, **p) for p in f3]
    f4 = []
    for k in (2, 3, 4, 5):
        f4 += [dict(tag=f"k{k},nu=0.5,mu=3", kappa=k, nu=0.5, mu=3.0), dict(tag=f"k{k},nu=2,mu=3", kappa=k, nu=2.0, mu=3.0)]
    for k in (2, 3, 4, 5):
        f4 += [dict(tag=f"k{k},nu=2,mu=3,all*lnN/ln16", kappa=k, nu=2.0, mu=3.0, logN=True)]
    P["F4"] = [dict(F3_BASE, **p) for p in f4]
    f5 = [dict(tag=f"lam={l},mu={m}", lam=l, mu=m) for l in (0.1, 0.5, 2.0) for m in (1.2, 3.0)]
    f5 += [dict(tag="lam=0.5,mu=3,all*lnN/ln16", lam=0.5, mu=3.0, logN=True)]
    P["F5"] = f5
    f6 = []
    for k in (3, 4, 5):
        f6 += [dict(tag=f"k{k},nu_i=2,mu=3", kappa=k, nu_i=2.0, mu=3.0),
               dict(tag=f"k{k},nu_i=2,mu=3,all*lnN/ln16", kappa=k, nu_i=2.0, mu=3.0, logN=True)]
    P["F6"] = [dict(F3_BASE, **p) for p in f6]
    if mode == "quick":
        # smoke grid: first and last point of every family plus the parallel-tempering target of quick mode
        keep = {(f, t) for f, t, _ in PT_TARGETS["quick"]}
        P = {f: [p for k, p in enumerate(pts) if k in (0, len(pts) - 1) or (f, p["tag"]) in keep]
             for f, pts in P.items()}
    return P


def resolve_params(point, N):
    p = dict(BASE_PARAMS)
    for k, v in point.items():
        if k in p:
            p[k] = v
    if point.get("logN"):
        fac = math.log(N) / math.log(16.0)
        for k in PARAM_KEYS:
            p[k] = p[k] * fac
    return p


def make_init(name, N, params, rng):
    if name in ("antichain", "anneal"):
        C = gen_antichain(N)
    elif name == "chain":
        C = gen_chain(N)
    elif name == "kr":
        C = closure(gen_kr(N, rng))
    elif name == "bilayer":
        C = gen_bilayer(N, rng)
    elif name == "sprinkle2":
        C = gen_sprinkle(N, 2, rng)
    elif name == "sprinkle4":
        C = gen_sprinkle(N, 4, rng)
    elif name == "grid3":
        C = gen_grid(grid_dims(N, 3), N)
    elif name == "ladder":
        C = gen_grid([2, N // 2], N)
    elif name == "tower":
        C = gen_tower(N, *TOWER_K3)
    else:
        raise ValueError(name)
    if params["hard"]:
        C = prune_to_cap(C, int(params["kappa"]), rng)
    return relabel(C, rng)


def hrss_sweeps(N, sweeps):
    """Convert a run length in sweeps of N(N-1) moves into HRSS sweeps of 2 N^3 moves (arXiv:1504.05902)."""
    return sweeps * (N - 1) / (2.0 * N * N)


def smax_log(N, params):
    """Theorem T3: natural log of an upper bound on the number of configurations of a (family, coupling, N)."""
    npair = N * (N - 1) / 2.0
    s = min(npair * math.log(3.0), math.lgamma(N + 1) + npair * math.log(2.0))
    if params["hard"]:
        k = int(params["kappa"])
        s = min(s, N * math.log(sum(math.comb(N - 1, t) for t in range(k + 1))))
    return s


def summarize_trace(tr, N, sweeps_per_meas):
    """Means, errors (None = not determined, see mean_err) and integrated autocorrelation times of one trace."""
    npairs = N * (N - 1) / 2.0
    s = {}
    series = {"R": tr[:, CI["n_rel"]] / npairs, "Lmax": tr[:, CI["lmax"]], "E_per_N": tr[:, CI["energy"]] / N,
              "link_deg": tr[:, CI["n_link"]] / N, "p_dia_per": tr[:, CI["p_dia"]] / N,
              "n_dia_per": tr[:, CI["n_dia"]] / N, "iso_per": tr[:, CI["iso"]] / N, "b3_per": tr[:, CI["n_b3"]] / N,
              "b3i_per": tr[:, CI["n_b3i"]] / N,
              "ovl_per": tr[:, CI["ovl"]] / N, "maxdeg": np.maximum(tr[:, CI["max_dplus"]], tr[:, CI["max_dminus"]])}
    len_ok = True
    for k, x in series.items():
        m, e, t = mean_err(x)
        s[k] = [rnd(m), (None if e is None else rnd(e))]
        if k in ("R", "Lmax", "E_per_N"):
            s["tau_" + k + "_sweeps"] = None if t is None else rnd(t * sweeps_per_meas, 4)
            s["len_over_tau_" + k] = None if t is None else rnd(len(x) / t, 4)
            if t is not None and len(x) < MIN_TAU_MULT * t:
                len_ok = False
    # a chain "is long enough" if its ordering fraction moved and every non-constant control series is at least
    # MIN_TAU_MULT integrated autocorrelation times long
    s["len_ok"] = bool(len_ok and s["tau_R_sweeps"] is not None)
    half = len(tr) // 2
    for k in ("R", "E_per_N"):
        a, b = series[k][:half], series[k][half:]
        sd = math.sqrt((np.var(a) + np.var(b)) / 2.0)
        s["drift_" + k] = rnd((b.mean() - a.mean()) / sd, 3) if sd > 1e-12 else None
    return s, series


def chain_task(task):
    """One Markov chain: burn-in (optionally annealed), measurement trace, snapshots, heavy observables."""
    t0 = time.time()
    nf0 = NONFINITE["count"]
    fam, pidx, point, N, init, seed, cfg = task
    params = resolve_params(point, N)
    rng = np.random.default_rng(seed)
    C0 = make_init(init, N, params, rng)
    ch = Chain(C0, params, seed=seed)
    row0 = ch.measure()
    if params["hard"] and row0[CI["n_over"]] != 0:
        raise AssertionError("initial condition violates the hard cap")
    mps = N * (N - 1)
    fac = cfg["sweep_factor"].get(fam, 1.0)
    burn, meas, nmeas = int(cfg["sweeps_burn"] * fac), int(cfg["sweeps_meas"] * fac), cfg["nmeas"]
    nb = 20
    burn_tr = [[rnd(row0[CI["n_rel"]] / (N * (N - 1) / 2.0), 4), rnd(row0[CI["energy"]] / N, 4)]]
    for b in range(nb):
        if init == "anneal":
            ch.set_beta(0.05 + 0.95 * (b + 1) / nb)
        ch.run(max(1, burn // nb) * mps)
        if (b + 1) % 5 == 0:
            r = ch.measure()
            burn_tr.append([rnd(r[CI["n_rel"]] / (N * (N - 1) / 2.0), 4), rnd(r[CI["energy"]] / N, 4)])
    ch.set_beta(1.0)
    ch.reset_stats()
    spm = max(1, meas // nmeas)
    snap_every = max(1, nmeas // cfg["nsnap"])
    rc, tr, snaps = ch.trace(nmeas, spm * mps, snap_every=snap_every, check_every=cfg["check_every"])
    chk = ch.check() if rc == 0 else rc
    st = ch.stats()
    summ, series = summarize_trace(tr, N, spm)
    rows = tr[snap_every - 1::snap_every][:len(snaps)]
    hobs = [heavy_obs(snaps[k], rows[k]) for k in range(len(snaps))]
    agg = aggregate_heavy(hobs, N)
    accepted = int(st[1] + st[3] + st[5] + st[7])

    def rate(a, b):
        return rnd(st[a] / st[b], 4) if st[b] > 0 else None

    sw = [max(1, burn // nb) * nb, spm * nmeas]
    rec = {"family": fam, "pidx": pidx, "tag": point["tag"], "N": N, "init": init, "seed": int(seed),
           "engine_check": int(chk), "summary": summ, "heavy": agg,
           "acc": {"rel_add": rate(1, 0), "rel_rem": rate(3, 2), "link_add": rate(5, 4), "link_rem": rate(7, 6),
                   "null_frac": rate(8, 9), "accepted_moves": accepted, "attempted_moves": int(st[9]),
                   "changed_frac": rnd(accepted / max(int(st[9]), 1), 4)},
           "frozen": bool(accepted == 0),
           "E_min_recorded": float(tr[:, CI["energy"]].min()),
           "burn_trace_R_E": burn_tr,
           "final_layer_sizes": hobs[-1]["layer_sizes"] if hobs else None,
           "sweeps": sw, "hrss_sweeps": [rnd(hrss_sweeps(N, sw[0]), 4), rnd(hrss_sweeps(N, sw[1]), 4)],
           "wall_s": rnd(time.time() - t0, 3)}
    rec["_series"] = {k: series[k].astype(np.float32) for k in ("R", "Lmax", "E_per_N")}
    rec["nonfinite"] = NONFINITE["count"] - nf0
    return rec


def pt_task(task):
    """ONE copy of parallel tempering over inverse temperatures (beta multiplies E; hard constraints are kept at
    every beta, so every replica state belongs to the configuration space of the point).  Swap rule: adjacent
    pairs, alternating parity, accepted with min(1, exp((beta_k - beta_k+1)(E_k - E_k+1)))."""
    t0 = time.time()
    nf0 = NONFINITE["count"]
    fam, pidx, point, N, copy, seed, cfg = task
    params = resolve_params(point, N)
    betas = pt_ladder(cfg["pt_K"][str(N)])
    K = len(betas)
    rng = np.random.default_rng(seed)
    names = PT_STARTS[copy % 2]
    reps = [Chain(make_init(names[k % len(names)], N, params, rng), params, seed=seed + 17 * k + 1) for k in range(K)]
    slot = list(range(K))                 # slot[k] = replica index currently at betas[k]
    mps = N * (N - 1)
    pfac = cfg["pt_rounds_factor"].get(fam, 1.0)
    rounds_burn, rounds_meas = [int(x * pfac) for x in cfg["pt_rounds"][str(N)]]
    spr = cfg["pt_sweeps_per_round"]
    tries = np.zeros(K - 1)
    acc = np.zeros(K - 1)
    last_end = [0 if k == 0 else (1 if k == K - 1 else -1) for k in range(K)]   # per replica: last extreme visited
    trips_all, trips_meas = 0, 0
    rows, snaps, seen = [], [], set()
    e_min = math.inf
    snap_every = max(1, rounds_meas // cfg["nsnap"])
    for rd in range(rounds_burn + rounds_meas):
        for k in range(K):
            c = reps[slot[k]]
            c.set_beta(betas[k])
            c.run(spr * mps)
        En = [reps[slot[k]].energy() for k in range(K)]
        e_min = min(e_min, min(En))
        for k in range(rd % 2, K - 1, 2):
            tries[k] += 1
            d = (betas[k] - betas[k + 1]) * (En[k] - En[k + 1])
            if d >= 0 or rng.random() < math.exp(d):
                slot[k], slot[k + 1] = slot[k + 1], slot[k]
                En[k], En[k + 1] = En[k + 1], En[k]
                acc[k] += 1
        r0, rK = slot[0], slot[K - 1]
        if last_end[rK] == 0:
            last_end[rK] = 1
        if last_end[r0] == 1:
            last_end[r0] = 0
            trips_all += 1
            trips_meas += int(rd >= rounds_burn)
        elif last_end[r0] == -1:
            last_end[r0] = 0
        if rd >= rounds_burn:
            c = reps[slot[0]]
            rows.append(c.measure())
            seen.add(slot[0])
            if (rd - rounds_burn + 1) % snap_every == 0 and len(snaps) < cfg["nsnap"]:
                snaps.append((c.get_C(), rows[-1]))
    tr = np.array(rows)
    summ, series = summarize_trace(tr, N, spr)
    # plain beta=1 follow-up chain started from the final beta=1 replica state: the lower bracket of the hysteresis
    # (a chain that starts in the low-energy state found by tempering and is then left to itself)
    c = reps[slot[0]]
    c.set_beta(1.0)
    c.reset_stats()
    nf = 40
    spf = max(1, int(cfg["sweeps_meas"] * cfg["sweep_factor"].get(fam, 1.0)) // nf)
    rcf, trf, _ = c.trace(nf, spf * mps, 0, 0)
    stf = c.stats()
    Rf = trf[:, CI["n_rel"]] / (N * (N - 1) / 2.0)
    Ef = trf[:, CI["energy"]] / N
    q = nf // 4
    follow = {"sweeps": nf * spf, "accepted_moves": int(stf[1] + stf[3] + stf[5] + stf[7]),
              "R_first_quarter": rnd(Rf[:q].mean()), "R_last_quarter": rnd(Rf[-q:].mean()),
              "E_per_N_first_quarter": rnd(Ef[:q].mean()), "E_per_N_last_quarter": rnd(Ef[-q:].mean()),
              "d_mm_of_mean_R": rnd(dmm_from_R(float(Rf.mean()))),
              "frac_samples_in_nominal_window_3_4": rnd(float(np.mean((Rf >= mm_f(4.0)) & (Rf <= mm_f(3.0)))))}
    chk = max(c.check() for c in reps)
    if rcf != 0:
        chk = max(chk, rcf)
    hobs = [heavy_obs(C, r) for C, r in snaps]
    agg = aggregate_heavy(hobs, N)
    Rs = series["R"]
    sw = [rounds_burn * spr, rounds_meas * spr]
    rec = {"family": fam, "pidx": pidx, "tag": point["tag"], "N": N, "copy": int(copy), "starts": list(names),
           "seed": int(seed), "engine_check": int(chk), "summary": summ, "heavy": agg,
           "swap_acc": [rnd(a / max(t, 1), 3) for a, t in zip(acc, tries)],
           "round_trips_total": int(trips_all), "round_trips_in_measurement": int(trips_meas),
           "distinct_replicas_at_beta1_in_measurement": int(len(seen)),
           "frac_beta1_samples_in_nominal_window_3_4": rnd(float(np.mean((Rs >= mm_f(4.0)) & (Rs <= mm_f(3.0))))),
           "E_min_any_replica": float(e_min), "betas": betas, "plain_followup_from_final_beta1_state": follow,
           "rounds": [rounds_burn, rounds_meas], "sweeps_per_replica": sw,
           "hrss_sweeps_per_replica": [rnd(hrss_sweeps(N, sw[0]), 4), rnd(hrss_sweeps(N, sw[1]), 4)],
           "wall_s": rnd(time.time() - t0, 3)}
    rec["_series"] = {k: series[k].astype(np.float64) for k in ("R", "Lmax", "E_per_N")}
    rec["nonfinite"] = NONFINITE["count"] - nf0
    return rec


def task_seed(base, *ids):
    return int(np.random.SeedSequence([base] + [int(x) for x in ids]).generate_state(1)[0])


REF_STRUCTS = ["antichain", "chain", "ladder2", "xladder2", "xladder3", "xladder4", "xladder5", "tower_k3", "tower_k4",
               "grid2", "grid3", "grid4", "cubes"]


def reference_energies(points, Ns):
    """Exact total energies of explicit structures under every (family, point, N); None if the structure violates
    the hard cap of the point (it is then not a state of that configuration space)."""
    rng = np.random.default_rng(0)     # the listed structures are deterministic; rng is never consumed
    out = {}
    ch = Chain()
    for N in Ns:
        mats = {nm: closure(gen_reference(nm, N, rng)) for nm in REF_STRUCTS}
        for fam, pts in points.items():
            for pidx, pt in enumerate(pts):
                p = resolve_params(pt, N)
                e = {}
                for nm in REF_STRUCTS:
                    ch.load(mats[nm])
                    ch.set_params(p)
                    row = ch.measure()
                    e[nm] = None if (p["hard"] and row[CI["n_over"]] > 0) else float(row[CI["energy"]])
                out[f"{fam}|{pidx}|{N}"] = e
    return out


def chain_stat(rec):
    """Statistics of one chain (or one tempering copy) that enter the acceptance tests A1-A3."""
    return {"R": float(rec["summary"]["R"][0]), "Lmax": float(rec["summary"]["Lmax"][0]),
            "Nk_per_N": np.array(rec["heavy"]["Nk_per_N"], dtype=float),
            "bins": np.array(rec["heavy"]["bins_sum"], dtype=np.int64), "nsnap": int(rec["heavy"]["nsnap"])}


def pool_stats(stats):
    """Pool several chain statistics: means of R, L_max, N_k/N; per-bin interval counts are summed."""
    return {"R": float(np.mean([s["R"] for s in stats])), "Lmax": float(np.mean([s["Lmax"] for s in stats])),
            "Nk_per_N": np.mean([s["Nk_per_N"] for s in stats], axis=0),
            "bins": np.sum([s["bins"] for s in stats], axis=0), "nsnap": int(sum(s["nsnap"] for s in stats))}


POOLED_KEYS = ("R", "Lmax", "E_per_N", "link_deg", "p_dia_per", "n_dia_per", "iso_per", "b3_per", "b3i_per",
               "ovl_per", "maxdeg")
CHAIN_HEAVY_KEYS = ("ds_peak", "ball_dim", "diam", "giant_frac", "skip_frac", "max_layer_frac", "int_frac", "h_frac")
UNDETERMINED = "UNDETERMINED (not equilibrated)"


def assemble_group(rs, point, N, cfg, calib, ref_e, pt_min=None):
    """Convergence status and reporting of one (family, coupling, N) group, following the rules of the docstring:
    frozen chains and chains certified outside the equilibrium support (theorem T3) are flagged and excluded from
    R-hat; a group with any such chain, with fewer than MIN_CHAINS_CONVERGED chains or with an R-hat above the
    threshold is UNDETERMINED and gets no pooled value, no error bar and no phase label."""
    fam, pidx = rs[0]["family"], rs[0]["pidx"]
    params = resolve_params(point, N)
    S = smax_log(N, params)
    cands = [(v, "explicit:" + k) for k, v in ref_e.items() if v is not None]
    cands += [(r["E_min_recorded"], "chain:" + r["init"]) for r in rs]
    if pt_min is not None:
        cands.append((pt_min, "parallel-tempering replica"))
    e_star, e_src = min(cands)
    g = {"family": fam, "pidx": pidx, "tag": rs[0]["tag"], "N": N, "logN_branch": bool(point.get("logN")),
         "params": {k: rnd(v) for k, v in params.items() if k in PARAM_KEYS + ["kappa", "hard"]},
         "log_config_space_bound_T3": rnd(S), "best_known_E_per_N": rnd(e_star / N), "best_known_state": e_src}
    chains, stats = [], []
    for r in rs:
        logp = S - r["E_min_recorded"] + e_star
        cert = bool(logp < LOG_CERT)
        st = chain_stat(r)
        stats.append(st)
        status = "frozen" if r["frozen"] else ("certified_outside_support" if cert else "active")
        if r["frozen"] and cert:
            status = "frozen+certified_outside_support"
        chains.append({"init": r["init"], "status": status, "frozen": bool(r["frozen"]),
                       "certified_outside_support": cert, "T3_log_prob_bound": rnd(logp),
                       "slow": bool(r["acc"]["changed_frac"] < SLOW_FRAC), "len_ok": r["summary"]["len_ok"],
                       "d_mm": rnd(dmm_from_R(st["R"])), "tests": chain_tests(st, N, calib["light"]),
                       "summary": r["summary"], "acc": r["acc"],
                       "E_min_recorded_per_N": rnd(r["E_min_recorded"] / N),
                       "heavy": {k: r["heavy"][k][0] for k in CHAIN_HEAVY_KEYS},
                       "final_layer_sizes": r["final_layer_sizes"], "burn_trace_R_E": r["burn_trace_R_E"],
                       "sweeps": r["sweeps"], "hrss_sweeps": r["hrss_sweeps"], "wall_s": r["wall_s"]})
    act = [k for k, c in enumerate(chains) if c["status"] == "active"]
    g["n_chains"] = len(chains)
    g["n_frozen"] = sum(1 for c in chains if c["frozen"])
    g["n_certified_outside_support"] = sum(1 for c in chains if c["certified_outside_support"])
    g["n_slow"] = sum(1 for c in chains if c["slow"])
    g["n_active"] = len(act)
    for key in ("R", "Lmax", "E_per_N"):
        g["rhat_" + key] = rnd(gelman_rubin([rs[k]["_series"][key] for k in act]), 4) if len(act) >= 2 else None
    rh = [g["rhat_R"], g["rhat_Lmax"], g["rhat_E_per_N"]]
    g["converged"] = bool(len(act) == len(chains) and len(chains) >= MIN_CHAINS_CONVERGED
                          and all(x is not None and x < cfg["rhat_ok"] for x in rh))
    g["status"] = "converged" if g["converged"] else UNDETERMINED
    taus = [c["summary"]["tau_R_sweeps"] for c in chains if c["summary"]["tau_R_sweeps"] is not None]
    g["tau_R_sweeps_max"] = rnd(max(taus), 4) if taus else None
    lot = [c["summary"]["len_over_tau_R"] for c in chains if c["summary"]["len_over_tau_R"] is not None]
    g["len_over_tau_R_min"] = rnd(min(lot), 4) if lot else None
    g["changed_frac_min_max"] = [rnd(min(c["acc"]["changed_frac"] for c in chains), 4),
                                 rnd(max(c["acc"]["changed_frac"] for c in chains), 4)]
    g["by_init"] = {c["init"]: {"status": c["status"], "R": c["summary"]["R"][0], "d_mm": c["d_mm"],
                                "E_per_N": c["summary"]["E_per_N"][0], "Lmax": c["summary"]["Lmax"][0]} for c in chains}
    g["_stats"] = stats
    g["_feat"] = [np.array(r["heavy"]["feat"], dtype=float) for r in rs]
    g["_feat_sd"] = [np.array(r["heavy"]["feat_sd"], dtype=float) for r in rs]
    if g["converged"]:
        se_ok = bool(len(rs) >= MIN_CHAINS_ERROR and all(c["len_ok"] for c in chains))
        pooled = {}
        for key in POOLED_KEYS:
            vals = np.array([r["summary"][key][0] for r in rs], dtype=float)
            pooled[key] = [rnd(vals.mean()), (rnd(vals.std(ddof=1) / math.sqrt(len(vals))) if se_ok else None),
                           rnd(vals.min()), rnd(vals.max())]
        for key in SCALAR_KEYS:
            if key in pooled:
                continue
            vals = [r["heavy"][key][0] for r in rs if r["heavy"][key][0] is not None]
            if vals:
                pooled[key] = [rnd(np.mean(vals)), (rnd(np.std(vals, ddof=1) / math.sqrt(len(vals)))
                                                    if (se_ok and len(vals) == len(rs)) else None),
                               rnd(np.min(vals)), rnd(np.max(vals))]
            else:
                pooled[key] = [None, None, None, None]
        pooled["d_mm_of_mean_R"] = rnd(dmm_from_R(pooled["R"][0]))
        g["pooled"] = pooled
        g["pooled_format"] = ("[mean over chains, standard error between chains (None = not determined: fewer than "
                              f"{MIN_CHAINS_ERROR} chains or a chain shorter than {MIN_TAU_MULT:g} tau_int), min chain, max chain]")
        g["pooled_error_determined"] = se_ok
        g["pooled_tests"] = chain_tests(pool_stats(stats), N, calib["light"])
        curves = [r["heavy"]["ds_curve"] for r in rs if r["heavy"]["ds_curve"] is not None]
        g["ds_curve_mean"] = [rnd(x, 3) for x in np.mean(curves, axis=0)] if curves else None
    else:
        g["pooled"] = None
        g["pooled_tests"] = None
        g["transient_ranges_active_chains"] = None
        if act:
            g["transient_ranges_active_chains"] = {
                key: [rnd(min(chains[k]["summary"][key][0] for k in act)), rnd(max(chains[k]["summary"][key][0] for k in act))]
                for key in ("R", "Lmax", "E_per_N", "link_deg", "p_dia_per")}
            g["transient_ranges_active_chains"]["d_mm"] = [rnd(min(chains[k]["d_mm"] for k in act)),
                                                           rnd(max(chains[k]["d_mm"] for k in act))]
    g["chains"] = chains
    return g


def label_group(g, N, calib):
    """Nearest-reference labels (descriptive heuristic) -- ONLY for converged groups."""
    if not g["converged"]:
        g["class"] = UNDETERMINED
        g["classes"] = []
        g["classes_refs_only"] = []
        return
    cl, clr, tops = [], [], []
    for c, fv in zip(g["chains"], g["_feat"]):
        cls, dist, top = classify(fv, N, calib)
        cls_ref, dist_ref, top_ref = classify(fv, N, calib, exclude=("uniform_F0",))
        c["class"], c["class_top2"], c["class_refs_only"] = cls, top, cls_ref
        cl.append(cls)
        clr.append(cls_ref)
        tops.append(top_ref)
    g["classes"] = sorted(set(cl))
    g["class"] = g["classes"][0] if len(g["classes"]) == 1 else "mixed: " + "/".join(g["classes"])
    g["classes_refs_only"] = sorted(set(clr))
    g["classes_refs_only_top2"] = tops


def split_halves(x):
    h = len(x) // 2
    return [np.asarray(x[:h], dtype=float), np.asarray(x[h:2 * h], dtype=float)]


def pt_combine(a, b, N, calib):
    """Combine the two independent tempering copies of one point.  Equilibrated only if BOTH copies complete at
    least PT_MIN_TRIPS round trips inside the measurement window and the split R-hat (2 copies x 2 halves) of R
    and of E/N is below PT_RHAT.  Errors: PT_BLOCKS block means (half of them per copy); reported only if every
    block is at least PT_BLOCK_TAU integrated autocorrelation times long, else None."""
    out = {"family": a["family"], "pidx": a["pidx"], "tag": a["tag"], "N": N}
    rh = {}
    for key in ("R", "E_per_N"):
        rh[key] = gelman_rubin(split_halves(a["_series"][key]) + split_halves(b["_series"][key]))
    out["split_rhat"] = {k: rnd(v, 4) for k, v in rh.items()}
    out["round_trips_in_measurement"] = [a["round_trips_in_measurement"], b["round_trips_in_measurement"]]
    out["round_trips_total"] = [a["round_trips_total"], b["round_trips_total"]]
    trips_ok = min(out["round_trips_in_measurement"]) >= PT_MIN_TRIPS
    rhat_ok = all(v is not None and v < PT_RHAT for v in rh.values())
    out["equilibrated"] = bool(trips_ok and rhat_ok)
    out["criterion"] = (f"both copies >= {PT_MIN_TRIPS} round trips in the measurement window and split R-hat of R "
                        f"and E/N < {PT_RHAT}")
    out["failed_because"] = [x for x, ok in (("round trips", trips_ok), ("split R-hat", rhat_ok)) if not ok]
    nb = PT_BLOCKS // 2
    est = {}
    for key in ("R", "E_per_N", "Lmax"):
        blocks, ok = [], True
        for rec in (a, b):
            x = np.asarray(rec["_series"][key], dtype=float)
            t = tau_int(x)
            L = len(x) // nb
            if t is not None and L < PT_BLOCK_TAU * t:
                ok = False
            blocks += [float(x[i * L:(i + 1) * L].mean()) for i in range(nb)]
        m = float(np.mean(blocks))
        sd = float(np.std(blocks, ddof=1))
        est[key] = [rnd(m), (rnd(sd / math.sqrt(len(blocks))) if (ok and sd > 0) else None)]
    out["estimate_beta1"] = est
    out["estimate_format"] = (f"[mean over {PT_BLOCKS} blocks ({nb} per copy), standard error or None if a block is "
                              f"shorter than {PT_BLOCK_TAU:g} tau_int]")
    out["d_mm_of_mean_R"] = rnd(dmm_from_R(float(np.mean([a["summary"]["R"][0], b["summary"]["R"][0]]))))
    out["frac_beta1_samples_in_nominal_window_3_4"] = [a["frac_beta1_samples_in_nominal_window_3_4"],
                                                       b["frac_beta1_samples_in_nominal_window_3_4"]]
    st = [chain_stat(a), chain_stat(b)]
    out["tests_pooled"] = chain_tests(pool_stats(st), N, calib["light"])
    out["E_min_any_replica_per_N"] = rnd(min(a["E_min_any_replica"], b["E_min_any_replica"]) / N)
    out["copies"] = []
    for rec, s in zip((a, b), st):
        out["copies"].append({"copy": rec["copy"], "starts": rec["starts"], "summary": rec["summary"],
                              "d_mm": rnd(dmm_from_R(s["R"])), "swap_acc": rec["swap_acc"],
                              "round_trips_total": rec["round_trips_total"],
                              "round_trips_in_measurement": rec["round_trips_in_measurement"],
                              "distinct_replicas_at_beta1_in_measurement": rec["distinct_replicas_at_beta1_in_measurement"],
                              "rounds": rec["rounds"], "sweeps_per_replica": rec["sweeps_per_replica"],
                              "hrss_sweeps_per_replica": rec["hrss_sweeps_per_replica"],
                              "heavy": {k: rec["heavy"][k][0] for k in CHAIN_HEAVY_KEYS},
                              "betas": rec["betas"],
                              "plain_followup_from_final_beta1_state": rec["plain_followup_from_final_beta1_state"],
                              "engine_check": rec["engine_check"], "wall_s": rec["wall_s"]})
    return out


def run_tasks(pool, fn, tasks, label):
    """Submit tasks (longest first is the caller's job) and collect results in submission order, with progress."""
    t0 = time.time()
    futs = [pool.submit(fn, t) for t in tasks]
    res = []
    step = max(1, len(futs) // 8)
    for k, f in enumerate(futs):
        res.append(f.result())
        if (k + 1) % step == 0 or k + 1 == len(futs):
            print(f"   ... {label}: {k + 1}/{len(futs)} done, {time.time() - t0:.0f}s")
            sys.stdout.flush()
    return res


def m3_runs(cfg, calib, checks, seed, pool, mode):
    print("== M3: Monte Carlo runs ==")
    points = family_points(mode)
    fam_ids = {f: k for k, f in enumerate(sorted(points))}
    tag_idx = {(f, p["tag"]): k for f, pts in points.items() for k, p in enumerate(pts)}
    # ---- parallel tempering first in the queue (the longest tasks), then the plain chains by decreasing size
    pt_list = []
    for fam, tag, N in PT_TARGETS[mode]:
        if (fam, tag) not in tag_idx or N not in cfg["Ns"] or str(N) not in cfg["pt_K"] or str(N) not in cfg["pt_rounds"]:
            raise AssertionError(f"parallel-tempering target {(fam, tag, N)} is not in the scan grid / tempering "
                                 f"schedule of mode {mode}")
        pt_list.append((fam, tag_idx[(fam, tag)], N))
    pt_tasks = [(fam, pidx, points[fam][pidx], N, copy, task_seed(seed, 999, fam_ids[fam], pidx, N, copy), cfg)
                for fam, pidx, N in pt_list for copy in (0, 1)]
    pt_tasks.sort(key=lambda t: -t[3])
    tasks = []
    for fam, pts in points.items():
        for pidx, pt in enumerate(pts):
            for N in cfg["Ns"]:
                for ii, init in enumerate(cfg["inits"]):
                    tasks.append((fam, pidx, pt, N, init, task_seed(seed, fam_ids[fam], pidx, N, ii), cfg))
    tasks.sort(key=lambda t: -t[3])
    print(f"   {len(tasks)} chains over {sum(len(v) for v in points.values())} coupling points, N in {cfg['Ns']}, "
          f"{len(cfg['inits'])} initial conditions each; {len(pt_tasks)} tempering copies on {len(pt_list)} points")
    sys.stdout.flush()
    pt_futs = [pool.submit(pt_task, t) for t in pt_tasks]
    recs = run_tasks(pool, chain_task, tasks, "chains")
    pt_recs = [f.result() for f in pt_futs]
    print(f"   ... tempering: {len(pt_recs)} copies done")
    sys.stdout.flush()
    nonfinite = sum(r["nonfinite"] for r in recs) + sum(r["nonfinite"] for r in pt_recs)
    bad = [r for r in recs if r["engine_check"] != 0]
    checks.add("engine self-consistency (incremental state == direct recomputation, every check_every measurements "
               "and at the end) in every production chain", len(bad) == 0, True, {"chains": len(recs), "failed": len(bad)})
    badpt = [r for r in pt_recs if r["engine_check"] != 0]
    checks.add("engine self-consistency in every parallel-tempering replica", len(badpt) == 0 and len(pt_recs) == len(pt_tasks),
               True, {"copies": len(pt_recs), "replicas_per_copy_by_N": cfg["pt_K"], "failed": len(badpt)})
    ref_e = reference_energies(points, cfg["Ns"])
    pt_by = {}
    for r in pt_recs:
        pt_by.setdefault((r["family"], r["pidx"], r["N"]), {})[r["copy"]] = r
    by = {}
    for r in recs:
        by.setdefault((r["family"], r["pidx"], r["N"]), []).append(r)
    summary = {}
    for key in sorted(by):
        fam, pidx, N = key
        pmin = min(r["E_min_any_replica"] for r in pt_by[key].values()) if key in pt_by else None
        summary[f"{fam}|{pidx}|{N}"] = assemble_group(by[key], points[fam][pidx], N, cfg, calib, ref_e[f"{fam}|{pidx}|{N}"], pmin)
    # ---- the unbiased null ensemble F0 becomes an additional reference class at each N where it is converged
    f0_ref = {}
    for N in cfg["Ns"]:
        g = summary.get(f"F0|0|{N}")
        f0_ref[str(N)] = bool(g is not None and g["converged"])
        if f0_ref[str(N)]:
            M, S = np.array(g["_feat"]), np.array(g["_feat_sd"])
            calib["_feats"][N]["uniform_F0"] = (M.mean(axis=0), np.sqrt((S ** 2).mean(axis=0) + M.var(axis=0)))
    for g in summary.values():
        label_group(g, g["N"], calib)
    # ---- parallel tempering: combine the two copies, attach to the group
    pt_out = []
    for fam, pidx, N in pt_list:
        cp = pt_by[(fam, pidx, N)]
        e = pt_combine(cp[0], cp[1], N, calib)
        g = summary[f"{fam}|{pidx}|{N}"]
        e["plain_chain_status"] = g["status"]
        e["plain_chains_by_init"] = g["by_init"]
        e["plain_chains_best_known_E_per_N"] = g["best_known_E_per_N"]
        g["parallel_tempering"] = {k: e[k] for k in ("equilibrated", "split_rhat", "round_trips_in_measurement",
                                                     "estimate_beta1", "d_mm_of_mean_R", "tests_pooled",
                                                     "frac_beta1_samples_in_nominal_window_3_4", "E_min_any_replica_per_N",
                                                     "failed_because")}
        pt_out.append(e)
    walls = [r["wall_s"] for r in recs]
    byfam = {}
    for g in summary.values():
        a = byfam.setdefault(g["family"], {"groups": 0, "converged": 0, "chains": 0, "frozen_chains": 0,
                                           "certified_chains": 0, "slow_chains": 0,
                                           "groups_with_every_chain_certified_or_frozen": 0})
        a["groups"] += 1
        a["converged"] += int(g["converged"])
        a["chains"] += g["n_chains"]
        a["frozen_chains"] += g["n_frozen"]
        a["certified_chains"] += g["n_certified_outside_support"]
        a["slow_chains"] += g["n_slow"]
        a["groups_with_every_chain_certified_or_frozen"] += int(g["n_active"] == 0)
    meta = {"n_chains": len(recs), "chain_wall_s_total": rnd(sum(walls)), "chain_wall_s_max": rnd(max(walls)),
            "pt_wall_s_total": rnd(sum(r["wall_s"] for r in pt_recs)) if pt_recs else 0.0,
            "points": {f: [p["tag"] for p in pts] for f, pts in points.items()},
            "inits": cfg["inits"], "uniform_F0_used_as_reference_class": f0_ref,
            "status_by_family": byfam,
            "explicit_structure_energies_per_N": {k: {n: (None if v is None else rnd(v / int(k.split("|")[2])))
                                                       for n, v in e.items()} for k, e in ref_e.items()}}
    return {"groups": summary, "parallel_tempering": pt_out, "meta": meta, "_points": points, "_nonfinite": nonfinite,
            "_tag_idx": tag_idx}


# =============================================================================
# M5: SIZE PROBE -- the decisive coupling points pushed to larger N (same chain code path, same status rules)
# =============================================================================
def m5_size_probe(cfg, calib, m3, checks, seed, pool):
    print("== M5: size probe ==")
    Ns = cfg["probe_Ns"]
    if not Ns:
        return {"skipped": "no probe sizes configured in this mode", "points": [], "_nonfinite": 0}
    points = m3["_points"]
    sel = [(fam, m3["_tag_idx"][(fam, tag)]) for fam, tag in PROBE_POINTS if (fam, tag) in m3["_tag_idx"]]
    tasks = []
    for fam, pidx in sel:
        for N in Ns:
            for ii, init in enumerate(cfg["probe_inits"]):
                tasks.append((fam, pidx, points[fam][pidx], N, init, task_seed(seed, 777, ord(fam[1]), pidx, N, ii), cfg))
    tasks.sort(key=lambda t: -t[3])
    recs = run_tasks(pool, chain_task, tasks, "probe chains")
    bad = [r for r in recs if r["engine_check"] != 0]
    checks.add("engine self-consistency in every size-probe chain", len(bad) == 0, True,
               {"chains": len(recs), "failed": len(bad)})
    sub = {f: [points[f][p] for p in sorted({pp for ff, pp in sel if ff == f})] for f in sorted({f for f, _ in sel})}
    ref_e_sub = reference_energies(sub, Ns)
    remap = {f: {p: k for k, p in enumerate(sorted({pp for ff, pp in sel if ff == f}))} for f in sub}
    out = {"sizes": Ns, "inits": cfg["probe_inits"], "groups": {}, "points": [],
           "explicit_structure_energies_per_N": {
               f"{fam}|{pidx}|{N}": {n: (None if v is None else rnd(v / N))
                                     for n, v in ref_e_sub[f"{fam}|{remap[fam][pidx]}|{N}"].items()}
               for fam, pidx in sel for N in Ns}}
    for fam, pidx in sel:
        pt = points[fam][pidx]
        row = {"family": fam, "tag": pt["tag"], "per_N": []}
        for N in cfg["Ns"] + list(Ns):
            if N in cfg["Ns"]:
                g, src = m3["groups"][f"{fam}|{pidx}|{N}"], "M3"
            else:
                rs = [r for r in recs if r["family"] == fam and r["pidx"] == pidx and r["N"] == N]
                g = assemble_group(rs, pt, N, cfg, calib, ref_e_sub[f"{fam}|{remap[fam][pidx]}|{N}"])
                g["class"] = "not labelled (no reference table at probe sizes)" if g["converged"] else UNDETERMINED
                out["groups"][f"{fam}|{pidx}|{N}"] = g
                src = "M5"
            e = {"N": N, "source": src, "status": g["status"], "converged": g["converged"], "n_chains": g["n_chains"],
                 "n_frozen": g["n_frozen"], "n_certified_outside_support": g["n_certified_outside_support"],
                 "rhat_R": g["rhat_R"], "rhat_Lmax": g["rhat_Lmax"], "rhat_E_per_N": g["rhat_E_per_N"],
                 "tau_R_sweeps_max": g["tau_R_sweeps_max"], "len_over_tau_R_min": g["len_over_tau_R_min"],
                 "by_init": g["by_init"]}
            if g["converged"]:
                p, t = g["pooled"], g["pooled_tests"]
                e.update({"R": p["R"][0], "R_se": p["R"][1], "d_mm": p["d_mm_of_mean_R"], "Lmax": p["Lmax"][0],
                          "Lmax_se": p["Lmax"][1], "link_deg": p["link_deg"][0], "p_dia_per": p["p_dia_per"][0],
                          "p_dia_per_se": p["p_dia_per"][1], "E_per_N": p["E_per_N"][0], "maxdeg": p["maxdeg"][0],
                          "ds_peak": p["ds_peak"][0],
                          "dmm_by_bin_pooled_over_all_chains": t["dmm_by_bin"], "usable_bins": t["usable_bins"],
                          "scale_dev": t["scale_dev"], "tests": {f"d{d}": t[f"d{d}"] for d in (2, 3, 4)}})
            else:
                e["transient_ranges_active_chains"] = g.get("transient_ranges_active_chains")
            row["per_N"].append(e)
        conv = [e for e in row["per_N"] if e["converged"]]
        row["all_sizes_converged"] = bool(len(conv) == len(row["per_N"]))
        row["alpha_Lmax_converged_sizes"] = rnd(loglog_slope([e["N"] for e in conv], [e["Lmax"] for e in conv])) if len(conv) >= 3 else None
        row["sizes_used_for_alpha"] = [e["N"] for e in conv] if len(conv) >= 3 else []
        out["points"].append(row)
    out["_nonfinite"] = sum(r["nonfinite"] for r in recs)
    return out


# =============================================================================
# ANALYTIC BOUNDS (numbers behind the three counting statements of the docstring)
# =============================================================================
def analytic_bounds(Ns):
    out = {}
    ln2 = math.log(2.0)

    def t1_log(N, kap):
        return kap * N * math.log(math.e * N / kap) + math.log(kap * N + 1) - (N * N // 4) * ln2

    f1 = {}
    for kap in (2, 3, 4, 6, 8):
        last_bad = max(N for N in range(2 * kap, 20001) if t1_log(N, kap) >= 0.0)
        f1[f"kappa={kap}"] = int(last_bad + 1)
    out["F1_theorem_T1"] = {
        "statement": "for every eps>=0: P_F1(n_link <= kappa*N) <= exp(kappa*N*ln(e*N/kappa) + ln(kappa*N+1) - floor(N^2/4)*ln2)",
        "smallest_N_from_which_the_bound_stays_below_1_(scanned_to_N=20000)": f1,
        "log_bound_at_run_sizes": {str(N): {f"kappa={k}": rnd(t1_log(N, k)) for k in (2, 3, 4)} for N in Ns},
        "does_not_prove": "concentration on two-layer orders (that the F1 ensemble is a bilayer at the simulated sizes "
                          "is a numerical observation, see M4_decisive.F1_at_largest_N)"}
    cross = t2_crossover_table()
    vals = [v["log10_N_crossover"] for k, v in cross.items() if v["log10_N_crossover"] is not None and "mu=0.0" not in k]
    zero = {k: v["log10_N_crossover"] for k, v in cross.items() if "mu=0.0" in k}
    out["capped_theorem_T2"] = {
        "statement": "hard cap kappa, fixed couplings: P(at least eps*N link-disjoint diamonds) <= exp(U(N)-Lo(N)) -> 0, "
                     "U = m ln(e N^4/m) + ln(T+1) + T ln(e N^2/T) + (mu kappa^2/2 + nu C(kappa,3) kappa^4) N, m = eps N, "
                     "T = kappa N - 4m; Lo = max_l (l-1)(N/l)[kappa ln((N/l-kappa)/e) - ln kappa!] - (gam kappa + b_ovl kappa^4) N",
        "log10_of_N_at_which_the_bound_drops_below_1": cross,
        "log10_N_crossover_min_max_scanned_couplings": [rnd(min(vals)), rnd(max(vals))] if vals else None,
        "log10_N_crossover_zero_couplings_(pure_entropy_count)": zero,
        "reading": "the theorem is asymptotic: at the scanned couplings it constrains no size reachable by simulation"}
    out["certificate_theorem_T3"] = {
        "statement": "for any state x* of the configuration space Omega and any e: P_Gibbs(E >= e) <= exp(S_max - e + E(x*)), "
                     "|Omega| <= exp(S_max)",
        "S_max": "min( C(N,2) ln 3 , ln N! + C(N,2) ln 2 ) without a hard cap; additionally N ln(sum_{t<=kappa} C(N-1,t)) "
                 "under a hard cap kappa",
        "certified_if": f"S_max - e_min(chain) + E(x*) < {LOG_CERT}",
        "S_max_at_run_sizes": {str(N): {"uncapped": rnd(smax_log(N, dict(hard=0, kappa=3))),
                                        **{f"hard_cap_kappa={k}": rnd(smax_log(N, dict(hard=1, kappa=k))) for k in (2, 3, 4, 5)}}
                               for N in Ns}}
    return out


# =============================================================================
# M4: THE TWO DECISIVE QUESTIONS
# =============================================================================
def loglog_slope(Ns, vals):
    if len(Ns) < 2 or any(v is None or v <= 0 for v in vals):
        return None
    return float(np.polyfit(np.log(np.array(Ns, dtype=float)), np.log(np.array(vals, dtype=float)), 1)[0])


def evidence_of(g):
    """Equilibrium evidence of a group, or None.  Only two kinds exist: plain chains converged across all initial
    conditions, or two-copy parallel tempering that met its pre-set criterion."""
    if g["converged"]:
        p = g["pooled"]
        return {"source": "plain chains converged", "d_mm": p["d_mm_of_mean_R"], "tests": g["pooled_tests"],
                "R": p["R"][0], "Lmax": p["Lmax"][0], "E_per_N": p["E_per_N"][0],
                "int_frac": p["int_frac"][0], "n_dia_per": p["n_dia_per"][0]}
    pt = g.get("parallel_tempering")
    if pt and pt["equilibrated"]:
        e = pt["estimate_beta1"]
        return {"source": "parallel tempering equilibrated (two copies)", "d_mm": pt["d_mm_of_mean_R"],
                "tests": pt["tests_pooled"], "R": e["R"][0], "Lmax": e["Lmax"][0], "E_per_N": e["E_per_N"][0],
                "int_frac": None, "n_dia_per": None}
    return None


def m4_analysis(cfg, calib, m1, m3, m5, checks):
    print("== M4: decisive questions ==")
    groups = m3["groups"]
    points = m3["_points"]
    Ns = cfg["Ns"]
    two = Ns[-2:]
    out = {"analytic_bounds": analytic_bounds(Ns)}
    # ---------------- status of the whole scan
    by_status = {"groups": len(groups), "converged": sum(1 for g in groups.values() if g["converged"]),
                 "chains": sum(g["n_chains"] for g in groups.values()),
                 "frozen_chains": sum(g["n_frozen"] for g in groups.values()),
                 "certified_outside_support_chains": sum(g["n_certified_outside_support"] for g in groups.values()),
                 "slow_chains": sum(g["n_slow"] for g in groups.values()),
                 "chains_shorter_than_%g_tau" % MIN_TAU_MULT: sum(1 for g in groups.values() for c in g["chains"]
                                                                  if not c["len_ok"] and not c["frozen"]),
                 "groups_with_determined_pooled_error": sum(1 for g in groups.values() if g["converged"] and g["pooled_error_determined"])}
    by_status["undetermined"] = by_status["groups"] - by_status["converged"]
    by_status["by_family"] = m3["meta"]["status_by_family"]
    by_status["converged_by_N"] = {str(N): [sum(1 for g in groups.values() if g["N"] == N and g["converged"]),
                                            sum(1 for g in groups.values() if g["N"] == N)] for N in Ns}
    out["status_summary"] = by_status
    # ---------------- question (a): per point, per N, with the convergence status carried everywhere
    table_a, win, cand_chains = [], [], []
    band_counts = {}
    for fam, pts in points.items():
        for pidx, pt in enumerate(pts):
            perN = []
            for N in Ns:
                g = groups[f"{fam}|{pidx}|{N}"]
                ev = evidence_of(g)
                ptg = g.get("parallel_tempering")
                e = {"N": N, "status": g["status"], "equilibrium_evidence": (ev["source"] if ev else None),
                     "d_mm_equilibrium": (ev["d_mm"] if ev else None),
                     "passes_d3_or_d4_test": (ev["tests"]["candidate_3or4"] if ev else None),
                     "passes_test_d2_d3_d4": ([ev["tests"][f"d{d}"]["pass"] for d in (2, 3, 4)] if ev else None),
                     "in_nominal_window_3_4": (ev["tests"]["nominal_window_3_4"] if ev else None),
                     "Lmax_equilibrium": (ev["Lmax"] if ev else None),
                     "n_chains": g["n_chains"], "n_frozen": g["n_frozen"],
                     "n_certified_outside_support": g["n_certified_outside_support"],
                     "rhat_R_Lmax_E": [g["rhat_R"], g["rhat_Lmax"], g["rhat_E_per_N"]],
                     "tau_R_sweeps_max": g["tau_R_sweeps_max"],
                     "d_mm_by_chain": {c["init"]: c["d_mm"] for c in g["chains"]},
                     "chains_in_nominal_window_3_4": [c["init"] for c in g["chains"] if c["tests"]["nominal_window_3_4"]],
                     "chains_passing_d3_or_d4_test": [c["init"] for c in g["chains"] if c["tests"]["candidate_3or4"]],
                     "class": g["class"],
                     "tempering": (None if not ptg else {"equilibrated": ptg["equilibrated"], "d_mm": ptg["d_mm_of_mean_R"],
                                                         "split_rhat": ptg["split_rhat"],
                                                         "round_trips_in_measurement": ptg["round_trips_in_measurement"]})}
                perN.append(e)
                for c in g["chains"]:
                    t = c["tests"]
                    k = f"{fam}|N={N}|{c['status']}"
                    if t["band_3to4"]:
                        band_counts[k] = band_counts.get(k, 0) + 1
                    rec = {"family": fam, "tag": pt["tag"], "N": N, "init": c["init"], "d_mm": c["d_mm"],
                           "E_per_N": c["summary"]["E_per_N"][0], "drift_E": c["summary"]["drift_E_per_N"],
                           "best_known_E_per_N_at_this_point": g["best_known_E_per_N"],
                           "chain_status": c["status"], "group_status": g["status"],
                           "tempering_at_this_point_and_size": (None if not ptg else
                                                                {"equilibrated": ptg["equilibrated"], "d_mm": ptg["d_mm_of_mean_R"],
                                                                 "E_per_N": ptg["estimate_beta1"]["E_per_N"][0],
                                                                 "frac_beta1_samples_in_window": ptg["frac_beta1_samples_in_nominal_window_3_4"]})}
                    if t["nominal_window_3_4"]:
                        win.append(rec)
                    if t["candidate_3or4"] and N in two:
                        cand_chains.append(dict(rec, passes=[d for d in (3, 4) if t[f"d{d}"]["pass"]]))
            last2 = perN[-2:]
            if all(e["equilibrium_evidence"] for e in last2):
                verdict = "CANDIDATE" if all(e["passes_d3_or_d4_test"] for e in last2) else "no (equilibrium established)"
            else:
                verdict = UNDETERMINED
            allconv = all(groups[f"{fam}|{pidx}|{N}"]["converged"] for N in Ns)
            alpha = loglog_slope(Ns, [groups[f"{fam}|{pidx}|{N}"]["pooled"]["Lmax"][0] for N in Ns]) if allconv else None
            table_a.append({"family": fam, "tag": pt["tag"], "logN_branch": bool(pt.get("logN")), "verdict": verdict,
                            "alpha_Lmax_(only_if_converged_at_every_N)": rnd(alpha),
                            "per_N": perN})
    out["question_a_table"] = table_a
    out["question_a_rule"] = (
        "Fixed before the production run.  A (family, coupling) point is a CANDIDATE for a manifold-like phase of "
        f"dimension 3 or 4 if, at BOTH of the two largest scan sizes (N = {two}), there is equilibrium evidence (plain "
        "chains converged, or two-copy parallel tempering that met its criterion) AND the pooled statistics pass the "
        "calibrated acceptance test for d = 3 or for d = 4 (A1 and A3, and A2 where applicable).  If equilibrium "
        "evidence exists at both sizes and the test fails at one of them, the verdict is 'no'.  Otherwise the verdict "
        "is UNDETERMINED: no equilibrium value is quoted and nothing is claimed.  The rule can return CANDIDATE for a "
        "genuine sprinkling: see M2_calibration.power.acceptance_matrix for its measured size and power.")
    cands = [f"{r['family']}:{r['tag']}" for r in table_a if r["verdict"] == "CANDIDATE"]
    nos = [f"{r['family']}:{r['tag']}" for r in table_a if r["verdict"].startswith("no")]
    und = [f"{r['family']}:{r['tag']}" for r in table_a if r["verdict"] == UNDETERMINED]
    vfam = {}
    for r in table_a:
        a = vfam.setdefault(r["family"], {"points": 0, "candidate": 0, "no": 0, "undetermined": 0})
        a["points"] += 1
        a["candidate" if r["verdict"] == "CANDIDATE" else ("no" if r["verdict"].startswith("no") else "undetermined")] += 1
    out["question_a_candidates"] = cands
    out["question_a_points_with_verdict_no"] = nos
    out["question_a_points_undetermined"] = und
    out["question_a_verdicts_by_family"] = vfam
    # largest Myrheim-Meyer dimension among groups WITH equilibrium evidence
    evid = []
    for g in groups.values():
        ev = evidence_of(g)
        if ev:
            evid.append({"family": g["family"], "tag": g["tag"], "N": g["N"], "source": ev["source"], "d_mm": ev["d_mm"],
                         "R": ev["R"], "Lmax": ev["Lmax"], "fraction_of_related_pairs_with_>=2_interior_elements": ev["int_frac"],
                         "n_dia_per_N": ev["n_dia_per"], "in_nominal_window_3_4": ev["tests"]["nominal_window_3_4"],
                         "passes_d3_or_d4_test": ev["tests"]["candidate_3or4"]})
    evid.sort(key=lambda x: -x["d_mm"])
    out["equilibrium_groups_total"] = len(evid)
    out["equilibrium_groups_in_nominal_window_3_4"] = [e for e in evid if e["in_nominal_window_3_4"]]
    out["equilibrium_d_mm_max_by_N"] = {}
    for N in Ns:
        ee = [e for e in evid if e["N"] == N]
        nonF1 = [e for e in ee if e["family"] != "F1"]
        out["equilibrium_d_mm_max_by_N"][str(N)] = {
            "groups_with_equilibrium_evidence": len(ee), "max": (ee[0] if ee else None),
            "max_outside_F1": (nonF1[0] if nonF1 else None)}
    out["equilibrium_d_mm_top8_at_largest_N"] = [e for e in evid if e["N"] == Ns[-1]][:8]
    out["equilibrium_groups_passing_d3_or_d4_test"] = [
        {k: e[k] for k in ("family", "tag", "N", "d_mm", "Lmax", "source")} for e in evid if e["passes_d3_or_d4_test"]]
    # per-chain window values: never hidden in an average
    win.sort(key=lambda x: (x["family"], x["tag"], x["N"], x["init"]))
    out["chains_in_nominal_window_3_4"] = win
    out["chains_with_dmm_between_3p0_and_3p4"] = [w for w in win if 3.0 <= w["d_mm"] <= 3.4]
    out["chains_in_calibrated_band_3to4_counts_by_family_N_status"] = dict(sorted(band_counts.items()))
    out["chains_passing_d3_or_d4_test_at_the_two_largest_N"] = cand_chains
    unresolved = [w for w in win if not (w["tempering_at_this_point_and_size"] and w["tempering_at_this_point_and_size"]["equilibrated"]
                                         and not (3.0 <= w["tempering_at_this_point_and_size"]["d_mm"] <= 4.0))
                  and w["chain_status"] == "active" and w["group_status"] != "converged"]
    out["window_chains_without_equilibrium_resolution"] = [
        {k: w[k] for k in ("family", "tag", "N", "init", "d_mm", "E_per_N")} for w in unresolved]
    conv_fam = {f: f"{a['converged']}/{a['groups']}" for f, a in sorted(m3["meta"]["status_by_family"].items())}
    emax = evid[0] if evid else None
    if cands:
        head = "CANDIDATES FOUND (to be examined, not a proof): " + "; ".join(cands) + ". "
    else:
        head = ("NONE OBSERVED: no scanned (family, coupling) point is a candidate for a 3- or 4-dimensional "
                "manifold-like phase under the pre-set rule. ")
    out["question_a_answer"] = (
        head + f"Of {len(table_a)} points, {len(nos)} have equilibrium evidence at both of the two largest sizes and fail "
        f"the calibrated d=3 / d=4 tests; {len(und)} are UNDETERMINED (not equilibrated) and carry no claim. "
        f"Groups with equilibrium evidence: {len(evid)} of {len(groups)} (converged by family: {json.dumps(conv_fam)}); "
        + (f"their largest Myrheim-Meyer dimension is {emax['d_mm']} ({emax['family']}:{emax['tag']}, N={emax['N']}); "
           if emax else "none; ")
        + f"{len(out['equilibrium_groups_in_nominal_window_3_4'])} of them lie in the nominal window [3,4]. "
        f"Individual chains with d_MM in [3,4]: {len(win)} (listed in chains_in_nominal_window_3_4; "
        f"{len(unresolved)} of them are active chains of undetermined groups without equilibrated tempering at that "
        "point and size). A negative answer here is a statement about this coarse grid at these sizes with tests of "
        "limited power (M2_calibration.power); it is not evidence about d=4 beyond what that power allows.")
    checks.add("M4(a) outcome under the pre-set rule (informational: a scientific finding, not a pass/fail test)", None,
               False, {"candidates": cands, "points": len(table_a), "verdict_no": len(nos), "undetermined": len(und),
                       "chains_in_nominal_window_3_4": len(win), "equilibrium_groups": len(evid)})
    checks.add("convergence gate: every (family, coupling, N) group is converged across initial conditions "
               "(no frozen chain, no chain certified outside the equilibrium support, R-hat of R, L_max and E/N "
               "below the threshold); SOFT -- undetermined groups are reported as such and carry no claim",
               by_status["undetermined"] == 0, False,
               {"groups": by_status["groups"], "converged": by_status["converged"], "undetermined": by_status["undetermined"],
                "rhat_threshold": cfg["rhat_ok"], "converged_over_total_by_family": conv_fam,
                "frozen_chains": by_status["frozen_chains"], "certified_chains": by_status["certified_outside_support_chains"]})
    checks.add("every chain whose Myrheim-Meyer dimension lies in the nominal window [3,4] is resolved by equilibrium "
               "evidence at the same point and size (group converged, chain frozen or certified, or equilibrated "
               "tempering outside the window); SOFT", len(unresolved) == 0, False,
               {"window_chains": len(win), "unresolved": len(unresolved),
                "unresolved_points": sorted({f"{w['family']}:{w['tag']}@N{w['N']}" for w in unresolved})})
    pts_pt = m3["parallel_tempering"]
    if pts_pt:
        neq = [f"{e['family']}:{e['tag']}@N{e['N']}" for e in pts_pt if not e["equilibrated"]]
        checks.add("parallel tempering met its pre-set criterion at every target (both copies >= "
                   f"{PT_MIN_TRIPS} round trips in the measurement window, split R-hat of R and E/N < {PT_RHAT}); SOFT",
                   len(neq) == 0, False, {"targets": len(pts_pt), "not_equilibrated": neq})
    # ---------------- reporting rules verified mechanically on the assembled tables (hard)
    viol = []
    allg = list(groups.items()) + list(m5.get("groups", {}).items())
    for key, g in allg:
        bad_chain = any(c["frozen"] or c["certified_outside_support"] for c in g["chains"])
        if g["converged"] and (bad_chain or g["n_chains"] < MIN_CHAINS_CONVERGED
                               or any(g[k] is None or g[k] >= cfg["rhat_ok"] for k in ("rhat_R", "rhat_Lmax", "rhat_E_per_N"))):
            viol.append(key + ": converged flag inconsistent")
        if not g["converged"] and (g["pooled"] is not None or g["pooled_tests"] is not None or g["class"] != UNDETERMINED):
            viol.append(key + ": pooled value or label on an undetermined group")
        if g["converged"] and g["pooled"]["R"][1] is not None and (g["n_chains"] < MIN_CHAINS_ERROR or not all(c["len_ok"] for c in g["chains"])):
            viol.append(key + ": error bar without 8 long chains")
        for c in g["chains"]:
            if c["frozen"] and any(c["summary"][k][1] is not None for k in ("R", "E_per_N")):
                viol.append(key + ": frozen chain with an error bar")
            if c["frozen"] != (c["acc"]["accepted_moves"] == 0):
                viol.append(key + ": frozen flag inconsistent")
    for r in table_a:
        for e in r["per_N"]:
            g = groups[[k for k in groups if groups[k]["family"] == r["family"] and groups[k]["tag"] == r["tag"]
                        and groups[k]["N"] == e["N"]][0]]
            if e["d_mm_equilibrium"] is not None and evidence_of(g) is None:
                viol.append(f"{r['family']}:{r['tag']}@{e['N']}: equilibrium value without evidence")
    checks.add("reporting rules hold on the assembled tables: pooled values, error bars and phase labels exist only "
               "for converged groups; converged groups contain no frozen or certified chain; frozen chains carry no "
               "error bar; error bars need >= 8 chains each >= 20 tau_int long; equilibrium values only with evidence",
               len(viol) == 0, True, {"groups_checked": len(allg), "violations": viol[:10], "n_violations": len(viol)})
    # ---------------- compatibility with a d-dimensional sprinkling, d = 2, 3, 4 (groups with equilibrium evidence)
    compat = []
    for r in table_a:
        row = {"family": r["family"], "tag": r["tag"], "per_N": [
            {"N": e["N"], "status": e["status"], "passes_test_d2_d3_d4": e["passes_test_d2_d3_d4"]} for e in r["per_N"]]}
        for k, d in enumerate((2, 3, 4)):
            l2 = r["per_N"][-2:]
            row[f"compatible_d{d}_at_two_largest_N"] = (None if any(e["passes_test_d2_d3_d4"] is None for e in l2)
                                                         else bool(all(e["passes_test_d2_d3_d4"][k] for e in l2)))
        compat.append(row)
    out["sprinkle_compatibility"] = compat
    for d in (2, 3, 4):
        out[f"points_compatible_with_sprinkle{d}_at_two_largest_N"] = [
            f"{r['family']}:{r['tag']}" for r in compat if r[f"compatible_d{d}_at_two_largest_N"] is True]
    # ---------------- null baseline F0
    nb = []
    for N in Ns:
        g = groups.get(f"F0|0|{N}")
        if g is None:
            continue
        e = {"N": N, "status": g["status"], "rhat_R": g["rhat_R"], "tau_R_sweeps_max": g["tau_R_sweeps_max"],
             "sweeps_measured": g["chains"][0]["sweeps"][1], "hrss_sweeps_measured": g["chains"][0]["hrss_sweeps"][1]}
        if g["converged"]:
            p = g["pooled"]
            e.update({"R": p["R"][0], "R_se": p["R"][1], "Lmax": p["Lmax"][0], "Lmax_se": p["Lmax"][1],
                      "d_mm": p["d_mm_of_mean_R"], "link_deg": p["link_deg"][0], "max_layer_frac": p["max_layer_frac"][0],
                      "classes_refs_only": g["classes_refs_only"], "passes_test_d2_d3_d4":
                      [g["pooled_tests"][f"d{d}"]["pass"] for d in (2, 3, 4)]})
        nb.append(e)
    out["null_baseline_F0"] = nb
    # ---------------- question (b): what the hard cap dials (status carried; transients flagged)
    table_b = []
    for fam in ("F2", "F3", "F4", "F5", "F6"):
        for pidx, pt in enumerate(points.get(fam, [])):
            gs = [groups[f"{fam}|{pidx}|{N}"] for N in Ns]
            row = {"family": fam, "tag": pt["tag"], "kappa": pt.get("kappa", BASE_PARAMS["kappa"]),
                   "hard": pt.get("hard", 0), "logN_branch": bool(pt.get("logN")), "N": Ns,
                   "status": [g["status"] for g in gs], "converged": [g["converged"] for g in gs],
                   "n_frozen": [g["n_frozen"] for g in gs],
                   "n_certified_outside_support": [g["n_certified_outside_support"] for g in gs],
                   "rhat_R": [g["rhat_R"] for g in gs]}
            for key in ("R", "ds_peak", "ball_dim", "link_deg", "p_dia_per", "b3_per", "b3i_per", "Lmax", "h_frac",
                        "giant_frac", "diam", "E_per_N", "skip_frac", "max_layer_frac"):
                row[key] = [(g["pooled"][key][0] if g["converged"] else None) for g in gs]
            row["d_mm"] = [(g["pooled"]["d_mm_of_mean_R"] if g["converged"] else None) for g in gs]
            row["alpha_Lmax_(only_if_converged_at_every_N)"] = rnd(loglog_slope(Ns, row["Lmax"])) if all(row["converged"]) else None
            # fixed-run-length transients of the ACTIVE chains: [min, max] over the initial conditions per N, and the
            # L_max exponent PER START (starts active at every N).  Starts are never averaged into one number.
            def rng_of(vals):
                vals = [v for v in vals if v is not None]
                return [rnd(min(vals)), rnd(max(vals))] if vals else None
            tr_l, tr_d, tr_s = [], [], []
            for g in gs:
                act = [c for c in g["chains"] if c["status"] == "active"]
                tr_l.append(rng_of([c["summary"]["Lmax"][0] for c in act]))
                tr_d.append(rng_of([c["d_mm"] for c in act]))
                tr_s.append(rng_of([c["heavy"]["ds_peak"] for c in act]))
            a_start = {}
            for init in cfg["inits"]:
                cs = [[c for c in g["chains"] if c["init"] == init][0] for g in gs]
                if all(c["status"] == "active" for c in cs):
                    a_start[init] = rnd(loglog_slope(Ns, [c["summary"]["Lmax"][0] for c in cs]), 4)
            row["transient_ranges_over_active_starts"] = {
                "Lmax": tr_l, "d_mm": tr_d, "ds_peak": tr_s, "alpha_Lmax_per_start": a_start,
                "alpha_Lmax_range": rng_of(list(a_start.values())),
                "note": "[min, max] over initial conditions at a fixed run length; NOT estimators of the Gibbs "
                        "measure unless the group is converged"}
            row["class"] = [g["class"] for g in gs]
            table_b.append(row)
    out["question_b_table"] = table_b
    dial = []
    for r in table_b:
        if r["family"] in ("F4", "F6") or (r["family"] in ("F2", "F3") and "kappa=" in r["tag"]) \
                or (r["family"] == "F3" and r["tag"] in ("mu=3.0", "mu=0.3", "base(g1,mu1.2,ovl0.8;k3)")):
            t = r["transient_ranges_over_active_starts"]
            dial.append({"family": r["family"], "tag": r["tag"], "kappa": r["kappa"], "hard": r["hard"],
                         "logN_branch": r["logN_branch"], "N": Ns[-1], "status": r["status"][-1],
                         "n_frozen": r["n_frozen"][-1], "n_certified_outside_support": r["n_certified_outside_support"][-1],
                         "equilibrium": (None if not r["converged"][-1] else
                                         {"d_mm": r["d_mm"][-1], "ds_peak": r["ds_peak"][-1], "Lmax": r["Lmax"][-1],
                                          "link_deg": r["link_deg"][-1], "p_dia_per": r["p_dia_per"][-1],
                                          "alpha_Lmax": r["alpha_Lmax_(only_if_converged_at_every_N)"]}),
                         "transient_ranges_over_active_starts": {
                             "d_mm": t["d_mm"][-1], "ds_peak": t["ds_peak"][-1], "Lmax": t["Lmax"][-1],
                             "alpha_Lmax": t["alpha_Lmax_range"]}})
    out["kappa_dial_at_largest_N"] = dial
    dconv, dtran = {}, {}
    for e in dial:
        if not e["hard"]:
            continue
        if e["equilibrium"] is not None:
            dconv.setdefault(str(e["kappa"]), []).append({"point": f"{e['family']}:{e['tag']}", **e["equilibrium"]})
        else:
            a = dtran.setdefault(str(e["kappa"]), {"points": [], "alpha_Lmax": [], "ds_peak": [], "d_mm": [],
                                                   "points_with_certified_chains": 0, "points_without_active_chain": 0})
            a["points"].append(f"{e['family']}:{e['tag']}")
            a["points_with_certified_chains"] += int(e["n_certified_outside_support"] > 0)
            a["points_without_active_chain"] += int(e["transient_ranges_over_active_starts"]["d_mm"] is None)
            for k in ("alpha_Lmax", "ds_peak", "d_mm"):
                if e["transient_ranges_over_active_starts"][k] is not None:
                    a[k] += e["transient_ranges_over_active_starts"][k]
    out["kappa_dial_converged_points_only"] = dict(sorted(dconv.items()))
    out["kappa_dial_arrested_transients"] = {
        k: {"n_points": len(v["points"]), "points_with_certified_chains": v["points_with_certified_chains"],
            "points_without_active_chain": v["points_without_active_chain"],
            "alpha_Lmax_min_max_over_points_and_starts": [rnd(min(v["alpha_Lmax"])), rnd(max(v["alpha_Lmax"]))] if v["alpha_Lmax"] else None,
            "ds_peak_min_max_over_points_and_starts": [rnd(min(v["ds_peak"])), rnd(max(v["ds_peak"]))] if v["ds_peak"] else None,
            "d_mm_min_max_over_points_and_starts": [rnd(min(v["d_mm"])), rnd(max(v["d_mm"]))] if v["d_mm"] else None,
            "label": "arrested transients at the fixed run length of this receipt (ranges over points and initial "
                     "conditions, nothing averaged); not properties of the Gibbs measure"}
        for k, v in sorted(dtran.items())}
    f1 = []
    bl = calib["table"][str(Ns[-1])]["bilayer"]
    for pidx, pt in enumerate(points.get("F1", [])):
        g = groups[f"F1|{pidx}|{Ns[-1]}"]
        e = {"tag": pt["tag"], "N": Ns[-1], "status": g["status"], "R_bilayer_ref": bl["R"][0],
             "link_deg_bilayer_ref": bl["link_deg"][0]}
        if g["converged"]:
            p = g["pooled"]
            e.update({"R": p["R"][0], "R_se": p["R"][1], "d_mm": p["d_mm_of_mean_R"], "Lmax": p["Lmax"][0],
                      "n_dia_per": p["n_dia_per"][0], "link_deg": p["link_deg"][0],
                      "fraction_of_related_pairs_with_>=2_interior_elements": p["int_frac"][0], "classes": g["classes"]})
        f1.append(e)
    out["F1_at_largest_N"] = f1
    trend = []
    for r in table_b:
        trend.append({"family": r["family"], "tag": r["tag"], "logN_branch": r["logN_branch"], "N": Ns,
                      "converged": r["converged"], "p_dia_per_N": r["p_dia_per"], "d_mm": r["d_mm"],
                      "all_sizes_converged": bool(all(r["converged"]))})
    out["N_trend_fixed_vs_logN"] = trend
    # ---------------- energies of explicit structures against the chains; T3 certificates
    refE = m3["meta"]["explicit_structure_energies_per_N"]
    ecomp, cert = [], {}
    for key, g in groups.items():
        e = refE[key]
        vals = sorted((v, k) for k, v in e.items() if v is not None)
        cmeans = [c["summary"]["E_per_N"][0] for c in g["chains"]]
        logps = [c["T3_log_prob_bound"] for c in g["chains"]]
        ecomp.append({"family": g["family"], "tag": g["tag"], "N": g["N"], "status": g["status"],
                      "chain_mean_E_per_N_min_max": [rnd(min(cmeans)), rnd(max(cmeans))],
                      "best_explicit_structure": [vals[0][1], vals[0][0]] if vals else None,
                      "best_known_E_per_N": g["best_known_E_per_N"], "best_known_state": g["best_known_state"],
                      "log_config_space_bound_T3": g["log_config_space_bound_T3"],
                      "T3_log_prob_bound_min_max_over_chains": [rnd(min(logps)), rnd(max(logps))],
                      "chains_certified_outside_support": g["n_certified_outside_support"], "n_chains": g["n_chains"]})
        a = cert.setdefault(g["family"], {"groups": 0, "groups_with_every_chain_certified": 0,
                                          "groups_with_some_chain_certified": 0, "most_negative_log_prob_bound": 0.0,
                                          "least_negative_log_prob_bound_among_fully_certified_groups": None})
        a["groups"] += 1
        allc = g["n_certified_outside_support"] == g["n_chains"]
        a["groups_with_every_chain_certified"] += int(allc)
        a["groups_with_some_chain_certified"] += int(g["n_certified_outside_support"] > 0)
        a["most_negative_log_prob_bound"] = rnd(min(a["most_negative_log_prob_bound"], min(logps)))
        if allc:
            cur = a["least_negative_log_prob_bound_among_fully_certified_groups"]
            a["least_negative_log_prob_bound_among_fully_certified_groups"] = rnd(max(logps) if cur is None else max(cur, max(logps)))
    out["explicit_structure_energies_vs_chains"] = ecomp
    out["T3_certificates_by_family"] = dict(sorted(cert.items()))
    return out


# =============================================================================
# DRIVER
# =============================================================================
INITS_ALL = ["antichain", "chain", "kr", "sprinkle4", "grid3", "ladder", "tower", "anneal"]
INITS_FEW = ["antichain", "kr", "sprinkle4", "tower"]
SWEEP_FACTOR = {"F0": 4.0, "F5": 0.5}   # F0 is cheap and slow-mixing (HRSS); F5 is the most expensive per move
MODES = {
    "quick": dict(Ns=[16, 24], inits=INITS_FEW, sweeps_burn=400, sweeps_meas=800, nmeas=80, nsnap=4, check_every=20,
                  calib_real=8, classify_tests=4, gs_real=150, gs_nbar=24, light_real=240, need_real=6,
                  need_Ns=[48, 96, 200], hist_samples={4: 30000, 5: 40000}, hist_moves_budget=8_000_000, all_hist=False,
                  onestep_sources=2, onestep_samples=40000, diff_sizes=[8, 12], diff_moves=60, stress_checks=60,
                  stress_min_accepted=2000, nx_trials=4, rhat_ok=1.1,
                  pt_K={"16": 8}, pt_rounds={"16": (300, 900)}, pt_rounds_factor={}, pt_sweeps_per_round=2,
                  sweep_factor=SWEEP_FACTOR, probe_Ns=[32], probe_inits=INITS_FEW),
    "standard": dict(Ns=[16, 24, 32, 48], inits=INITS_ALL, sweeps_burn=800, sweeps_meas=1600, nmeas=200, nsnap=8,
                     check_every=50, calib_real=24, classify_tests=12, gs_real=600, gs_nbar=32, light_real=800,
                     need_real=24, need_Ns=[48, 96, 200, 400, 800], hist_samples={4: 150000, 5: 250000},
                     hist_moves_budget=30_000_000, all_hist=True, onestep_sources=3, onestep_samples=100000,
                     diff_sizes=[8, 12, 20], diff_moves=150, stress_checks=200, stress_min_accepted=5000, nx_trials=10,
                     rhat_ok=1.1, pt_K={"24": 10}, pt_rounds={"24": (3000, 9000)}, pt_rounds_factor={"F3": 2.0},
                     pt_sweeps_per_round=2, sweep_factor=SWEEP_FACTOR, probe_Ns=[64, 96], probe_inits=INITS_FEW),
    "full": dict(Ns=[16, 24, 32, 48], inits=INITS_ALL, sweeps_burn=1600, sweeps_meas=3200, nmeas=400, nsnap=16,
                 check_every=100, calib_real=48, classify_tests=20, gs_real=2000, gs_nbar=32, light_real=1600,
                 need_real=60, need_Ns=[48, 64, 96, 200, 400, 800], hist_samples={4: 400000, 5: 600000},
                 hist_moves_budget=100_000_000, all_hist=True, onestep_sources=6, onestep_samples=400000,
                 diff_sizes=[8, 12, 20, 32], diff_moves=300, stress_checks=600, stress_min_accepted=20000, nx_trials=24,
                 rhat_ok=1.1, pt_K={"24": 10, "32": 12, "48": 14},
                 pt_rounds={"24": (16000, 32000), "32": (6000, 12000), "48": (1600, 3600)},
                 pt_rounds_factor={"F3": 2.0, "F6": 2.0}, pt_sweeps_per_round=2, sweep_factor=SWEEP_FACTOR,
                 probe_Ns=[64, 96], probe_inits=INITS_ALL),
}


def dump_receipt(res):
    """Valid ASCII JSON, one line per second/third-level entry (keeps the receipt diff-able)."""
    def line(v):
        return json.dumps(v, separators=(",", ":"), allow_nan=False)
    parts = []
    for k, v in res.items():
        if isinstance(v, dict) and k.startswith("M") and "_" in k:
            sub = []
            for k2, v2 in v.items():
                if isinstance(v2, dict) and k2 in ("groups", "table", "light"):
                    sub.append("  " + json.dumps(k2) + ": {\n" + ",\n".join("   " + json.dumps(k3) + ": " + line(v3)
                                                                             for k3, v3 in v2.items()) + "\n  }")
                elif isinstance(v2, list) and v2 and isinstance(v2[0], dict):
                    sub.append("  " + json.dumps(k2) + ": [\n" + ",\n".join("   " + line(v3) for v3 in v2) + "\n  ]")
                else:
                    sub.append("  " + json.dumps(k2) + ": " + line(v2))
            parts.append(" " + json.dumps(k) + ": {\n" + ",\n".join(sub) + "\n }")
        elif isinstance(v, list) and v and isinstance(v[0], (dict, str)):
            parts.append(" " + json.dumps(k) + ": [\n" + ",\n".join("  " + line(x) for x in v) + "\n ]")
        elif isinstance(v, dict):
            parts.append(" " + json.dumps(k) + ": {\n" + ",\n".join("  " + json.dumps(k2) + ": " + line(v2)
                                                                    for k2, v2 in v.items()) + "\n }")
        else:
            parts.append(" " + json.dumps(k) + ": " + line(v))
    text = "{\n" + ",\n".join(parts) + "\n}\n"
    json.loads(text)   # hard guarantee that the receipt is valid JSON
    text.encode("ascii")
    return text


def strip_private(obj):
    """Drop private keys (leading underscore) and convert numpy scalars.  A non-finite float becomes None AND is
    counted in NONFINITE (reported in the receipt and tested by a hard check)."""
    if isinstance(obj, dict):
        return {str(k): strip_private(v) for k, v in obj.items() if not str(k).startswith("_")}
    if isinstance(obj, (list, tuple)):
        return [strip_private(v) for v in obj]
    if isinstance(obj, np.bool_):
        return bool(obj)
    if isinstance(obj, np.integer):
        return int(obj)
    if isinstance(obj, np.floating):
        return rnd(float(obj), 8)
    if isinstance(obj, np.ndarray):
        return strip_private(obj.tolist())
    if isinstance(obj, float) and not math.isfinite(obj):
        NONFINITE["count"] += 1
        return None
    return obj


DIMENSION_INPUTS = (
    "The sampler and the measure contain no dimension, no metric, no coordinates and no layer labels: moves act on "
    "ordered pairs of arbitrary labels and the uniform law is verified exactly on all labelled posets with N = 4, 5. "
    "A dimension or a target geometry enters in the following places, all declared. "
    "(1) INITIAL CONDITIONS include a 4D Minkowski sprinkling (sprinkle4), a 3D product order (grid3), a Z_2 x Z_4 "
    "tower, a 2-row ladder; the tempering starts add a 2D sprinkling and a bilayer. This matters: a chain started from "
    "a 4D sprinkling begins at ordering fraction f(4) = 0.1 and one started from the antichain begins at 0, so with slow "
    "dynamics both sit inside or cross the Myrheim-Meyer window [3,4] during the measurement; this is the origin of "
    "the per-chain window values listed in M4_decisive.chains_in_nominal_window_3_4. "
    "(2) MEASUREMENT uses targets: the nominal window [3,4], and bands, interval tolerances and abundance profiles "
    "calibrated on 2D, 3D and 4D Minkowski sprinklings into an Alexandrov interval; the question asked (d = 3 or 4) "
    "is itself a target. These enter the analysis only, never the dynamics. "
    "(3) FUNCTIONALS: F4 and F6 reward the rank-3 Boolean cube, a dimension-specific motif chosen by hand (its bulk "
    "density on Z^d is C(d,3)); F2-F6 reward elementary diamonds (rank-2 motif, density C(d,2) on Z^d). "
    "(4) The capacity kappa (3 in F2, inherited from k_cap = 3 of the older audit m10_to_manifold_audit.py; 2 to 5 "
    "elsewhere) is a hand-set dial and the dimension-like observables follow it. "
    "(5) The coupling values, the log N branch normalisation ln N / ln 16 and the scan sizes are hand-set. "
    "No functional contains D = 4 as a number and no target manifold is assumed in the dynamics.")


def build_claims(res):
    """The claims registry (final wording).  Every number quoted is read from this receipt at run time; nothing is
    typed in by hand.  Ids follow the builder's self-report (C2-1 .. C2-17); C2-18 is new (power of the tests)."""
    m1, m2, m3, m4, m5 = (res["M1_validation"], res["M2_calibration"], res["M3_runs"], res["M4_decisive"],
                          res["M5_size_probe"])
    cfg = res["config"]
    Ns = cfg["Ns"]
    Nmax = Ns[-1]
    ab = m4["analytic_bounds"]
    ss = m4["status_summary"]
    conn = m1["connectivity"]
    samp = m1["sampling"]
    one = m1["onestep_kernel_tests"]
    light = m2["light"]
    power = m2["power"]
    J = lambda v, n=1200: fmt(v, n)

    def grp(fam, tag, N):
        for g in m3["groups"].values():
            if g["family"] == fam and g["tag"] == tag and g["N"] == N:
                return g
        return None

    def probe(fam, tag):
        for r in m5.get("points", []):
            if r["family"] == fam and r["tag"] == tag:
                return r
        return None

    claims = []

    def add(cid, grade, statement, scope, evidence, keys):
        claims.append({"id": cid, "statement": statement, "grade": grade, "scope": scope, "evidence": evidence,
                       "receipt_keys": keys})

    # ---- C2-1
    add("C2-1", "THEOREM",
        "The Metropolis chain built from the relation move and the link move, with ORDERED pairs (i,j) drawn uniformly "
        "on arbitrarily labelled posets, has a symmetric proposal kernel and exp(-E)/Z (with respect to the uniform "
        "counting measure on labelled partial orders, no linear-extension factor) as its stationary law. Unconstrained "
        "it is ergodic; with link moves it is ergodic under any hard link-degree cap, because deleting a Hasse edge "
        "never creates a link.",
        "all N (proofs in the docstring); machine verification exhaustive for N = 3, 4, 5",
        "Proofs: docstring sections DETAILED BALANCE and ERGODICITY. Hard exact checks: proposal involution on all "
        "19 / 219 / 4231 labelled posets (0 violations for every state, pair and move type); move graph connected for "
        "relation-only, link-only and mixture without a cap and for link-only and mixture under kappa = 1, 2, 3. "
        "The exact Metropolis matrices built in Python on the engine's proposal table are reversible by construction "
        "once the involution holds; they are NOT counted as a check (they only supply exact laws and relaxation "
        "times). The engine's accept/reject code is tested separately (C2-3).",
        ["checks", "M1_validation.connectivity", "M1_validation.relaxation_time_moves", "M1_validation.exact_matrix_note"])
    # ---- C2-2
    k1 = {k: v for k, v in conn.items() if "kappa1_relation_only" in k}
    k23 = {k: v["components"] for k, v in conn.items() if "relation_only" in k and ("kappa2" in k or "kappa3" in k)}
    add("C2-2", "REFUTED_OR_OBSTRUCTION",
        "The relation move alone (the move pair named in the brief) is NOT ergodic once a hard link-degree cap is "
        "imposed: deleting a covering relation can create new links. Families F3, F4, F6 therefore need the link move.",
        "exhaustive for N = 3, 4, 5 and kappa = 1, 2, 3; larger N and kappa >= 2 not examined",
        f"kappa=1, relation moves only: {J(k1)}. Explicit frozen state: the 3-chain under kappa=1 "
        f"({J(m1['frozen_3chain_kappa1'])}). For kappa = 2, 3 the relation-only move graph is still connected at "
        f"N <= 5 (components: {J(k23)}); whether it stays connected at larger N is not determined. All production "
        "runs use the 50/50 mixture, which is provably ergodic.",
        ["M1_validation.connectivity", "M1_validation.frozen_3chain_kappa1", "checks"])
    # ---- C2-3
    ps = [v["p_value"] for v in samp.values()]
    uni5 = {k: [v["chi2"], v["dof"], v["p_value"]] for k, v in samp.items() if k.startswith("N5_F0_null")}
    n8 = [r for r in one if r["N"] == 8]
    add("C2-3", "NUMERICAL",
        "The compiled C sampler reproduces (i) the exact uniform law at E=0 on all 219 and all 4231 labelled posets and "
        "the exact Boltzmann laws of F1, F2 (two parameter sets), F3 with hard cap (kappa = 2 and 1) and F5 at N = 4 "
        "and 5 in long-run histograms, and (ii) the exact one-step Metropolis kernel from fixed source states, "
        "including N = 8 states that carry Boolean cubes under energies with n_B3, chord-free n_B3 and Forman terms. "
        "No stationary-law test can exercise the cube terms of F4/F6 (a cube needs 8 elements); those terms are "
        "validated by the one-step kernel tests, by counter identities and by the stress test, not by an exact "
        "stationary law.",
        "N = 4, 5 (stationary laws), N = 4, 5, 8 (one-step kernels), N <= 32 (stress and differential tests)",
        f"{len(samp)} chi-square histogram tests, thinned by about 7 exact relaxation times, up to "
        f"{m1['sampling_max_samples']} samples each, minimum p = {m1['sampling_min_p']} (family-wise threshold "
        f"1e-3/{len(samp)}), no sample outside the support; N=5 uniform [chi2, dof, p]: {J(uni5)}. "
        f"{len(one)} one-step kernel tests with {cfg['onestep_samples']} samples each, minimum p = "
        f"{rnd(min(r['p_value'] for r in one))}; the {len(n8)} tests at N=8 contain "
        f"{sum(r['cube_sensitive_proposals'] for r in n8)} proposals whose acceptance probability depends on a cube "
        "count. Stress and differential tests: see the checks block (accepted moves and mismatches are recorded "
        "there). Engine self-check passed in every production, tempering and probe chain (hard checks).",
        ["M1_validation.sampling", "M1_validation.sampling_min_p", "M1_validation.onestep_kernel_tests", "checks"])
    # ---- C2-4
    ch0 = grp("F2", "base(1.8,0.6,1.2,0.8;k3)", Nmax)
    hr = (ch0["chains"][0]["hrss_sweeps"] if ch0 else None)
    sw = (ch0["chains"][0]["sweeps"] if ch0 else None)
    add("C2-4", "LITERATURE",
        "Henson-Rideout-Sorkin-Surya (arXiv:1504.05902) sample NATURALLY LABELLED posets, i.e. they weight an "
        "unlabelled order by its number of linear extensions; their chain mixes relation and link moves, uses sweeps of "
        "2 n^3 moves with acceptance about 1/2, and their thermalisation and autocorrelation times grow roughly "
        "exponentially in n (about 30 sweeps at n = 47; T_therm = 47,000 sweeps at n = 67 in their Fig. 3 caption, "
        "41,000 in the Fig. 2 caption). The brief's statement that the move pair has no linear-extension bias is true "
        "only after replacing their natural-labelled pair selection by ordered pairs on arbitrary labels, which is "
        "what this script does. UNITS: a sweep of this lab is N(N-1) moves, i.e. (N-1)/(2N^2) HRSS sweeps (1/"
        f"{rnd(2.0 * Nmax * Nmax / (Nmax - 1), 3)} at N = {Nmax}).",
        "quotation of arXiv:1504.05902 (pp. 4-12) and arXiv:1309.3403 (eqs. 16, 18); not recomputed",
        "Read from the arXiv PDFs by the builder and re-read independently by the verifier (page references in the "
        "verifier's report); not re-read in the repair pass. The Glaser-Surya interval-abundance formula is used as a "
        "literature formula; its d=2 case equals an independent quadrature and its d=2,3,4 values agree with the "
        "sprinkling Monte Carlo of this script (hard checks). Run length of a plain chain of this receipt at "
        f"N = {Nmax} (burn-in, measurement): {sw} sweeps of this lab = {hr} HRSS sweeps"
        + (f", i.e. {'below' if hr and hr[0] + hr[1] < 30 else 'not below'} the 30 HRSS sweeps quoted by HRSS for "
           f"thermalising their E=0 chain at n=47 (F0 chains run 4 times longer)." if hr else "."),
        ["literature", "M2_calibration.glaser_surya_benchmark", "definitions.sweep"])
    # ---- C2-5
    def lt(N, d):
        e = light[str(N)][f"d{d}"]
        return f"{e['d_mm_mean_sd'][0]} +/- {e['d_mm_mean_sd'][1]} (5-95% band {e['d_mm_q05_q95'][0]}-{e['d_mm_q05_q95'][1]})"
    a2 = {str(N): light[str(N)]["d4"]["A2_status"] for N in sorted(int(k) for k in light)}
    ub = {str(N): light[str(N)]["d4"]["A2_mean_usable_bins"] for N in sorted(int(k) for k in light)}
    legtol = {k: v["clipped_tolerance_q95"] for k, v in power["withdrawn_rule_emulation"].items() if k.endswith("true_d4") and k.startswith("N")}
    ge = m2["growth_exponents"]
    add("C2-5", "NUMERICAL",
        f"Estimator calibration at the run sizes, from {light[str(Ns[0])]['d4']['n_real']} sprinklings per size and "
        f"dimension: the Myrheim-Meyer dimension of a single 4D sprinkling is {lt(Ns[0], 4)} at N = {Ns[0]} and "
        f"{lt(Nmax, 4)} at N = {Nmax}; a 3D sprinkling gives {lt(Nmax, 3)} and a 2D one {lt(Nmax, 2)} at N = {Nmax}. "
        "Status of the interval scale-invariance test (A2) for d = 4 by N: "
        f"{J(a2)}; mean number of usable dyadic interval-size bins per emulated 4D chain {J(ub)}. The tolerance of "
        "about 12 dimension units quoted by the first version of this lab was a saturation artefact of clipping empty "
        f"bins to d = {D_CLIP:g} (re-computed here as the 'clipped tolerance': {J(legtol)}), not a calibration. "
        f"L_max exponents fitted over N = {Ns[0]}-{Nmax}: {ge['sprinkle2']['alpha_Lmax']}, {ge['sprinkle3']['alpha_Lmax']}, "
        f"{ge['sprinkle4']['alpha_Lmax']} for d = 2, 3, 4 (asymptotic 1/d).",
        f"N in {sorted(int(k) for k in light)}; Minkowski sprinklings into an Alexandrov interval",
        f"M2_calibration.light (bands, tolerances), M2_calibration.power (size, power, required N: {J(power['required_N'])} "
        f"by the rule '{power['required_N_rule']}', tested sizes {power['tested_sizes']}). Nearest-reference heuristic: "
        f"self-test accuracy {J(min(m2['classifier_selftest_accuracy'].values()))} (worst class) -- it supplies "
        "descriptive labels for converged groups only.",
        ["M2_calibration.light", "M2_calibration.power", "M2_calibration.growth_exponents",
         "M2_calibration.classifier_selftest_accuracy"])
    # ---- C2-6
    t1 = ab["F1_theorem_T1"]
    f1c = [e for e in m4["F1_at_largest_N"] if e["status"] == "converged"]
    add("C2-6", "THEOREM",
        "T1: for F1 (E = eps*n_dia) and every eps >= 0, P(n_link <= kappa*N) <= exp(kappa*N*ln(e*N/kappa) + "
        "ln(kappa*N+1) - floor(N^2/4)*ln 2). All orders of height <= 2 have n_dia = 0, so Z >= 2^floor(N^2/4): a pure "
        "loop burden cannot produce a bounded-degree phase. This REFUTES THE INFERENCE that a positive per-loop burden "
        "removes the dense entropic class (reading of DERIVATION section 6); the literal sentence that a loop burden "
        "suppresses the three-layer KR order is not contradicted. T1 does not prove concentration on two-layer orders.",
        "all N and all eps >= 0 (proof); the bound is below 1 only from the sizes listed in the evidence",
        f"Proof in the docstring (T1); its three lemmas are verified exhaustively at N = 4, 5 and the closed-form "
        f"bound against exact binomial sums for N <= 200 (hard check). Smallest N from which the bound stays below 1: "
        f"{J(t1['smallest_N_from_which_the_bound_stays_below_1_(scanned_to_N=20000)'])}. NUMERICAL companion (not part "
        f"of the theorem): the converged F1 groups at N = {Nmax}, to be compared with the random-bilayer reference "
        f"(R_bilayer_ref, link_deg_bilayer_ref; a bilayer has L_max = 2 and no diamonds): {J(f1c, 1500)}.",
        ["M4_decisive.analytic_bounds.F1_theorem_T1", "M1_validation.T1_lemmas", "M4_decisive.F1_at_largest_N"])
    # ---- C2-7
    t2 = ab["capped_theorem_T2"]
    add("C2-7", "THEOREM",
        "T2: under a hard link-degree cap kappa with fixed couplings (F3, F4, F6), the probability of having eps*N "
        "link-disjoint elementary diamonds tends to 0 as N -> infinity for every eps > 0, hence p_dia/N -> 0 in "
        "probability. A diamond-rich phase can survive the limit only if mu or nu grows at least like log N. The "
        "theorem is asymptotic and constrains no simulated size.",
        "N -> infinity; fixed couplings; hard cap",
        "Counting proof in the docstring (T2); its sub-lemmas hold on 11 explicit capped posets and the van der "
        "Waerden count bound holds against exact counts of regular bipartite graphs (hard check). The bound drops "
        f"below 1 only at N = 10^x with x between {t2['log10_N_crossover_min_max_scanned_couplings'][0]} and "
        f"{t2['log10_N_crossover_min_max_scanned_couplings'][1]} for the coupling sets of the table (kappa = 3, 4; "
        f"mu = 0.3 to 3; nu = 0, 2; eps = 0.5, 0.1; continuous solver); even with all couplings set to zero the "
        f"pure entropy count gives x = {J(t2['log10_N_crossover_zero_couplings_(pure_entropy_count)'])}.",
        ["M4_decisive.analytic_bounds.capped_theorem_T2", "M1_validation.T2_sublemmas"])
    # ---- C2-8
    bd = m1["bulk_densities_per_element"]
    short = {k: [v["max_link_degree"], v["p_dia"], v["n_B3"], v["n_B3_induced"]] for k, v in bd.items()}
    f5g = grp("F5", "lam=2.0,mu=1.2", Nmax)
    f5ref = None
    if f5g is not None:
        idx = [k for k, g in m3["groups"].items() if g is f5g][0]
        e = m3["meta"]["explicit_structure_energies_per_N"][idx]
        f5ref = {k: e[k] for k in ("grid2", "grid3", "grid4", "xladder2", "antichain")}
    add("C2-8", "THEOREM",
        "Exact bulk densities per element of explicit periodic configurations: the 3D cubic lattice has 3 diamond pairs "
        "and 1 Boolean cube, while the Z_2 x Z_4 tower with the same link degree 3 has 4 and 2; the 4D lattice has 6 "
        "and 4, the Z_2 x Z_2 x Z_4 tower with link degree 4 has 8 and 8; K_{k,k} stacks carry 18, 384, 3000 "
        "sub-digraph cubes per element for k = 3, 4, 5 and zero chord-free cubes. Hence, AS A STATEMENT ABOUT BULK "
        "ENERGY DENSITY AT EQUAL LINK DEGREE, the cubic lattices are not minimisers of F3, F4 or F6 for mu > 0, "
        "nu > 0. The Forman penalty of F5 vanishes on bulk links of Z^d for d = 2, 3, 4 while the reward is "
        "-mu*C(d,2) per element, so the bulk energy density of F5 has no preferred finite dimension. These are bulk "
        "statements: at the simulated sizes boundary terms dominate F5 and nothing follows for N <= 48.",
        "infinite periodic structures (bulk densities); exact finite computations",
        f"Two independent computations agree (hard check): engine difference of stacks and a from-definition Python "
        f"count anchored at bulk elements. [max link degree, diamond pairs, sub-digraph cubes, chord-free cubes] per "
        f"element: {J(short, 900)}. Boundary dominance for F5 (lam=2, mu=1.2) at N = {Nmax}, exact E/N of explicit "
        f"finite structures: {J(f5ref)}. Only upper bounds on ground-state energies are established; the true "
        "minimisers are not identified.",
        ["M1_validation.bulk_densities_per_element", "M3_runs.meta.explicit_structure_energies_per_N",
         "M4_decisive.explicit_structure_energies_vs_chains"])
    # ---- C2-9 (headline)
    emax = m4["equilibrium_d_mm_max_by_N"][str(Nmax)]
    win = m4["chains_in_nominal_window_3_4"]
    w34 = m4["chains_with_dmm_between_3p0_and_3p4"]
    wshort = [[w["family"], w["tag"], w["N"], w["init"], w["d_mm"], w["E_per_N"], w["chain_status"]] for w in win]
    ptl = [[e["family"], e["tag"], e["N"], e["equilibrated"], e["d_mm_of_mean_R"], e["estimate_beta1"]["E_per_N"][0],
            e["round_trips_in_measurement"], e["split_rhat"], e["frac_beta1_samples_in_nominal_window_3_4"]]
           for e in m3["parallel_tempering"]]
    mx = emax["max"]
    mo = emax["max_outside_F1"]
    trivial = bool(mx and mx["Lmax"] < 3.0 and mx["fraction_of_related_pairs_with_>=2_interior_elements"] is not None
                   and mx["fraction_of_related_pairs_with_>=2_interior_elements"] < 0.01)
    wstart = {}
    for w in win:
        wstart[w["init"]] = wstart.get(w["init"], 0) + 1
    add("C2-9", "NUMERICAL",
        "M4(a): " + m4["question_a_answer"] + " "
        + (f"At N = {Nmax}, where equilibrium is established the largest Myrheim-Meyer dimension is {mx['d_mm']} "
           f"({mx['family']}:{mx['tag']}, L_max = {mx['Lmax']}, fraction of related pairs with at least two interior "
           f"elements = {mx['fraction_of_related_pairs_with_>=2_interior_elements']}"
           + (", i.e. a trivial two-layer order" if trivial else "") + ")"
           + (f"; outside F1 it is {mo['d_mm']} ({mo['family']}:{mo['tag']})." if mo else ".") if mx else "")
        + " The strong-coupling families are largely not equilibrated (C2-15) and nothing is claimed for them (C2-17). "
        "A chain started from the antichain begins at ordering fraction 0 and one started from a 4D sprinkling at "
        "0.1, so with slow dynamics such chains sit inside or cross the window [3,4] as transients; the window chains "
        f"of this run by start: {J(wstart)}. Every such chain is listed, none is averaged away.",
        f"the {len(m4['question_a_table'])} scanned (family, coupling) points of F0-F6 at N = {Ns}, "
        f"{len(cfg['inits'])} initial conditions each; groups with equilibrium evidence only",
        f"Verdicts by family: {J(m4['question_a_verdicts_by_family'])}. Chains with d_MM in [3,4] "
        f"[family, coupling, N, start, d_MM, E/N, chain status] ({len(win)} chains, {len(w34)} of them between 3.0 and "
        f"3.4): {J(wshort, 2400)}. Two-copy parallel tempering [family, coupling, N, equilibrated, d_MM, E/N, round "
        f"trips in measurement, split R-hat, fraction of beta=1 samples in the window]: {J(ptl, 1800)}. "
        f"Equilibrium groups passing the calibrated d=3 or d=4 test at any N (low power at small N, see C2-18): "
        f"{J(m4['equilibrium_groups_passing_d3_or_d4_test'], 1500)}.",
        ["M4_decisive.question_a_answer", "M4_decisive.question_a_rule", "M4_decisive.question_a_table",
         "M4_decisive.chains_in_nominal_window_3_4", "M4_decisive.chains_with_dmm_between_3p0_and_3p4",
         "M4_decisive.equilibrium_d_mm_max_by_N", "M4_decisive.equilibrium_groups_passing_d3_or_d4_test",
         "M3_runs.parallel_tempering", "M2_calibration.power"])
    # ---- C2-10
    rows10 = []
    for fam, tag in (("F3", "mu=0.3"), ("F2", "base(1.8,0.6,1.2,0.8;k3)")):
        r = probe(fam, tag)
        if r is None:
            continue
        rows10.append({"point": f"{fam}:{tag}", "N": [e["N"] for e in r["per_N"]],
                       "converged": [e["converged"] for e in r["per_N"]],
                       "d_mm": [e.get("d_mm") for e in r["per_N"]], "p_dia_per_N": [e.get("p_dia_per") for e in r["per_N"]],
                       "passes_2D_test": [(e["tests"]["d2"]["pass"] if "tests" in e else None) for e in r["per_N"]],
                       "Nk_max_abs_z_vs_2D": [(e["tests"]["d2"]["Nk_max_abs_z"] if "tests" in e else None) for e in r["per_N"]],
                       "dmm_by_bin_at_largest_N": r["per_N"][-1].get("dmm_by_bin_pooled_over_all_chains"),
                       "alpha_Lmax": r["alpha_Lmax_converged_sizes"]})
    d10 = [x for r in rows10 for x in r["d_mm"] if x is not None]
    p10 = {r["point"]: [N for N, ok in zip(r["N"], r["passes_2D_test"]) if ok] for r in rows10}
    f10 = {r["point"]: [N for N, ok in zip(r["N"], r["passes_2D_test"]) if ok is False] for r in rows10}
    add("C2-10", "NUMERICAL",
        "The geometric-looking equilibrium phase of this scan is the weak-coupling capped one (F2 base point, F3 with "
        f"mu = 0.3). At its converged sizes its Myrheim-Meyer dimension lies between {min(d10) if d10 else None} and "
        f"{max(d10) if d10 else None}. Sizes at which the pooled group passes the calibrated 2D-sprinkling test: "
        f"{J(p10)}; sizes at which it fails: {J(f10)}. The evidence gives, per size, the largest |z| of its "
        "interval-abundance profile against 2D sprinklings and its interval dimension by size bin (pooled over all "
        "chains) at the largest probe size. Non-converged sizes are shown as null and carry no statement.",
        f"two coupling points; N = {Ns} and probe sizes {cfg['probe_Ns']}; {len(cfg['probe_inits'])} starts at the probe sizes",
        J(rows10, 2600),
        ["M5_size_probe.points", "M5_size_probe.groups", "M4_decisive.sprinkle_compatibility",
         "M4_decisive.points_compatible_with_sprinkle2_at_two_largest_N"])
    # ---- C2-11
    add("C2-11", "NUMERICAL",
        "M4(b), dialling. AS A STATEMENT ABOUT THE GIBBS MEASURE THE KAPPA DIAL IS OPEN (C2-17): most hard-cap points "
        "with kappa >= 3 at strong coupling are not equilibrated. What is numerical: (i) for the converged hard-cap "
        "points, the equilibrium values listed in the evidence; (ii) for the others, at the fixed run length of this "
        "receipt, the transient values per initial condition (reported as ranges over the active starts, never "
        "averaged) of the spectral-dimension peak, the height exponent of L_max and d_MM, which differ between kappa "
        "values, between starts and between estimators. These transients are run-length dependent (the independent "
        "verifier of this lab found the height exponent at kappa = 3 moving from 0.56 to 0.74 between the first "
        "schedule and one 100 times longer) and F4 rows with certified chains are provably outside the equilibrium "
        "support (C2-14).",
        f"hard-cap points at N = {Nmax}; fixed run length {sw} sweeps (burn-in, measurement)",
        f"Converged points by kappa: {J(m4['kappa_dial_converged_points_only'], 1500)}. Arrested transients by kappa: "
        f"{J(m4['kappa_dial_arrested_transients'], 1200)}.",
        ["M4_decisive.kappa_dial_converged_points_only", "M4_decisive.kappa_dial_arrested_transients",
         "M4_decisive.kappa_dial_at_largest_N", "M4_decisive.question_b_table"])
    # ---- C2-12
    rows12 = []
    for fam, tag in PROBE_POINTS[1:4]:
        r = probe(fam, tag)
        if r is not None:
            rows12.append({"point": f"{fam}:{tag}", "N": [e["N"] for e in r["per_N"]],
                           "converged": [e["converged"] for e in r["per_N"]],
                           "p_dia_per_N": [e.get("p_dia_per") for e in r["per_N"]],
                           "p_dia_per_N_se": [e.get("p_dia_per_se") for e in r["per_N"]],
                           "d_mm": [e.get("d_mm") for e in r["per_N"]]})
    logn = [t for t in m4["N_trend_fixed_vs_logN"] if t["logN_branch"] and t["family"] in ("F2", "F3")]
    both, falls = [], []
    for r in rows12:
        v = dict(zip(r["N"], r["p_dia_per_N"]))
        Nl = max(r["N"])
        if v.get(Nmax) is not None and v.get(Nl) is not None and Nl > Nmax:
            both.append(r["point"])
            if v[Nl] < v[Nmax]:
                falls.append(r["point"])
    logn_all = [f"{t['family']}:{t['tag']}" for t in logn if t["all_sizes_converged"]]
    add("C2-12", "NUMERICAL",
        "M4(b), N-dependence at fixed couplings: of the probed weak or moderate coupling points, "
        f"{len(both)} are converged both at N = {Nmax} and at the largest probe size; for {len(falls)} of them "
        f"({J(falls)}) the diamond density p_dia/N is lower at the largest probe size than at N = {Nmax} (values and "
        "standard errors in the evidence). T2 proves that p_dia/N must vanish eventually, but only far beyond any "
        "simulated size. On the log N branch a trend may be quoted only for points converged at every size: "
        f"{J(logn_all)}; the other log N points of F2 and F3 are not converged and show no trend that may be quoted.",
        f"three coupling points at N = {Ns + list(cfg['probe_Ns'])}; log N branch at N = {Ns}",
        f"Fixed couplings: {J(rows12, 1500)}. Log N branch (F2, F3): {J(logn, 1500)}.",
        ["M5_size_probe.points", "M4_decisive.N_trend_fixed_vs_logN"])
    # ---- C2-13
    g13 = grp("F3", "kappa=2,mu=3", Nmax)
    ev13 = "point not in this mode's grid"
    if g13 is not None:
        idx = [k for k, g in m3["groups"].items() if g is g13][0]
        exl = m3["meta"]["explicit_structure_energies_per_N"][idx]["xladder2"]
        es = {c["init"]: c["summary"]["E_per_N"][0] for c in g13["chains"]}
        near = [k for k, v in es.items() if abs(v - exl) <= 0.01]
        ev13 = (f"N = {Nmax}: exact E/N of the explicit crossed ladder (K_{{2,2}} stack) = {rnd(exl)}; chain means by "
                f"start: {J(es)}; {len(near)} of {len(es)} starts are within 0.01 of it, the others are still relaxing "
                f"or elsewhere; group status: {g13['status']}; L_max by start: "
                f"{J({c['init']: c['summary']['Lmax'][0] for c in g13['chains']})}. ")
        r = probe("F3", "kappa=2,mu=3")
        if r is not None:
            pidx13 = int(idx.split("|")[1])
            tab, per_start = [], {}
            for e in r["per_N"]:
                key = f"F3|{pidx13}|{e['N']}"
                src = m3["meta"]["explicit_structure_energies_per_N"] if e["source"] == "M3" else m5["explicit_structure_energies_per_N"]
                ex = src[key]["xladder2"]
                bi = e["by_init"]
                lm = [v["Lmax"] for v in bi.values()]
                tab.append({"N": e["N"], "status": e["status"], "exact_E_per_N_crossed_ladder": ex,
                            "starts_within_0.01": sum(1 for v in bi.values() if abs(v["E_per_N"] - ex) <= 0.01),
                            "starts": len(bi), "Lmax_min_max_over_starts": [min(lm), max(lm)],
                            "Lmax_over_N_min_max": [rnd(min(lm) / e["N"], 3), rnd(max(lm) / e["N"], 3)]})
                for k, v in bi.items():
                    per_start.setdefault(k, []).append((e["N"], v["Lmax"]))
            nsz = len(r["per_N"])
            slopes = [loglog_slope([a for a, _ in v], [b for _, b in v]) for v in per_start.values() if len(v) == nsz]
            ev13 += (f"Per size (per-start values; the group need not be converged for this statement): {J(tab, 1800)}. "
                     f"L_max exponent per start over all sizes (starts present at every size): min "
                     f"{rnd(min(slopes), 3) if slopes else None}, max {rnd(max(slopes), 3) if slopes else None}. ")
        gb = grp("F2", "base(1.8,0.6,1.2,0.8;k3)", Nmax)
        if gb is not None and gb["converged"]:
            ev13 += (f"F2 base point at N = {Nmax}: converged at R = {gb['pooled']['R'][0]}, L_max = {gb['pooled']['Lmax'][0]} "
                     "(the old [1B] run reported R = 0.91 at N = 36 on naturally ordered DAGs from a single KR start).")
    add("C2-13", "NUMERICAL",
        "With kappa = 2 and mu = 3 (F3) the state reached from the different initial conditions has the energy of "
        "the crossed ladder, a stack of K_{2,2} (a quasi-one-dimensional order with L_max of about N/2), to within the "
        "tolerance and for the number of starts stated in the evidence. This is a PER-START statement about the "
        "low-energy state that is reached, not a pooled equilibrium value (by the convergence rule of this lab the "
        "group can remain UNDETERMINED when chains freeze into different defect configurations). It is the ladder "
        "trap of the old [1B] run, here on the unbiased measure. At the base couplings of [1B] itself the unbiased "
        "measure does not give that ladder.",
        f"one coupling point (kappa = 2, mu = 3) at N = {Ns} and the probe sizes; F2 base point at N = {Nmax}",
        ev13,
        ["M3_runs.groups", "M5_size_probe.points", "M3_runs.meta.explicit_structure_energies_per_N"])
    # ---- C2-14
    c4 = m4["T3_certificates_by_family"].get("F4", {})
    k5 = [e for e in m4["explicit_structure_energies_vs_chains"] if e["family"] == "F4" and e["N"] == Nmax and e["tag"] == "k5,nu=2,mu=3"]
    add("C2-14", "REFUTED_OR_OBSTRUCTION",
        "The transverse-holonomy reward of F4 (sub-digraph Boolean cubes) is not shown to produce transverse "
        "dimensions anywhere, and at the certified points it provably does not describe what the chains sampled: "
        f"for {c4.get('groups_with_every_chain_certified')} of the {c4.get('groups')} F4 groups (theorem T3) every "
        "recorded state of every plain chain lies in a set of Gibbs probability below exp(-20), because explicit "
        "complete-bipartite stacks K_{k,k} (quasi-one-dimensional, L_max = N/k) have an energy lower by more than "
        "the total entropy of the configuration space. At those points the Gibbs measure is carried by states whose "
        "energy is within S_max + 20 of the stack energy; the cube reward is dominated by the degenerate cubes of "
        "complete-bipartite layers.",
        f"F4 at the scanned couplings, N = {Ns}; rigorous given the exact energies of the explicit stacks",
        f"T3 (docstring) with S_max from the hard-cap count and x* = the explicit stack: {J(c4)}. Example at N = {Nmax}, "
        f"kappa = 5, nu = 2: {J(k5, 700)}. The counting bounds behind S_max are verified exhaustively at N = 3, 4, 5 "
        "(hard check). What is NOT proved: that the equilibrium state IS a K_{k,k} stack (only that its energy is "
        "within S_max + 20 of the stack energy, far below every sampled state). The statement about F6 (chord-free "
        "cubes) is numerical and is made in C2-15.",
        ["M4_decisive.T3_certificates_by_family", "M4_decisive.explicit_structure_energies_vs_chains",
         "M4_decisive.analytic_bounds.certificate_theorem_T3", "M1_validation.T3_counting_bounds",
         "M1_validation.bulk_densities_per_element"])
    # ---- C2-15
    sbf = m3["meta"]["status_by_family"]
    pt_other = [[e["family"], e["tag"], e["N"], e["equilibrated"], e["failed_because"], e["d_mm_of_mean_R"],
                 e["estimate_beta1"]["R"][0], e["estimate_beta1"]["E_per_N"][0], e["plain_chains_best_known_E_per_N"]]
                for e in m3["parallel_tempering"] if e["family"] != "F5"]
    f6 = sbf.get("F6", {})
    add("C2-15", "NUMERICAL",
        "Strong-coupling runs are glassy and initial-condition dependent. Per family, the number of converged groups, "
        "of frozen chains (zero accepted moves in the measurement window), of chains certified outside the "
        "equilibrium support and of slow chains is given in the evidence. Pooled values, error bars and phase labels "
        "are produced ONLY for converged groups (enforced by a hard check on the assembled tables); every other group "
        "is reported per initial condition as UNDETERMINED. F6 (chord-free cubes, the own functional): "
        f"{f6.get('converged')} of {f6.get('groups')} groups converged; that removing the degenerate cubes 'does not "
        "rescue' the cube reward is therefore only an observation on non-equilibrated chains and tempering runs, not "
        "an obstruction.",
        f"all {ss['groups']} groups of the scan ({ss['chains']} chains), N = {Ns}",
        f"Status by family: {J(sbf, 1600)}. Totals: {ss['converged']} of {ss['groups']} groups converged, "
        f"{ss['frozen_chains']} frozen chains, {ss['certified_outside_support_chains']} certified chains, "
        f"{ss['slow_chains']} slow chains (accepted-move fraction below {SLOW_FRAC:g}). Two-copy parallel tempering "
        "outside F5 [family, coupling, N, equilibrated, failed criterion, d_MM, R, E/N, best E/N known from plain "
        f"chains or explicit structures]: {J(pt_other, 1200)}.",
        ["M4_decisive.status_summary", "M3_runs.meta.status_by_family", "M3_runs.groups", "M3_runs.parallel_tempering",
         "checks"])
    # ---- C2-16
    add("C2-16", "NUMERICAL",
        "Null baseline: the unbiased uniform ensemble F0 (E = 0), per size: convergence status, ordering fraction and "
        "L_max with errors, the labels a classifier restricted to the textbook references assigns to it, and whether "
        "it passes the calibrated 2D / 3D / 4D sprinkling tests (evidence). A nearest-reference label or a passed "
        "sprinkling test at small N therefore carries no evidential weight by itself.",
        f"F0 at N = {Ns}, {len(cfg['inits'])} initial conditions",
        J(m4["null_baseline_F0"], 2200),
        ["M4_decisive.null_baseline_F0", "M3_runs.groups", "M2_calibration.power"])
    # ---- C2-17
    und_pts = m4["question_a_points_undetermined"]
    pt_ne = [f"{e['family']}:{e['tag']}@N{e['N']}" for e in m3["parallel_tempering"] if not e["equilibrated"]]
    add("C2-17", "OPEN",
        "Open: (i) Lemma C itself, i.e. existence of any label-invariant, dimension-agnostic functional on finite posets "
        "whose Gibbs measure concentrates as N -> infinity on orders with interval-scale-invariant Myrheim-Meyer "
        "dimension 4 and a foliation; (ii) the true minimisers of F3, F4, F6 at fixed kappa; (iii) a version of T2 with "
        "a crossover scale that reaches simulable N; (iv) the N -> infinity limit of the weak-coupling capped phase; "
        f"(v) the equilibrium state of every UNDETERMINED group of this receipt ({ss['undetermined']} of {ss['groups']} "
        f"groups; {len(und_pts)} of {len(m4['question_a_table'])} coupling points have no verdict), including the "
        "kappa dial as a property of the Gibbs measure and every tempering target that did not meet its criterion "
        f"({J(pt_ne)}); (vi) any test of scale-invariant dimension 4, which needs sizes far above those simulated "
        "(C2-18).",
        "not addressed by any computation in this receipt",
        f"Points without a verdict: {J(und_pts, 1500)}.",
        ["M4_decisive.question_a_points_undetermined", "M4_decisive.status_summary", "open_statements"])
    # ---- C2-18 (new)
    am = power["acceptance_matrix"]
    diag = {str(N): {f"d{d}": am[str(N)][f"true_d{d}"][f"passes_test_d{d}"] for d in (2, 3, 4)} for N in Ns}
    off = {str(N): {"true_d2_passes_d3": am[str(N)]["true_d2"]["passes_test_d3"], "true_d3_passes_d4": am[str(N)]["true_d3"]["passes_test_d4"],
                    "true_d4_passes_d3": am[str(N)]["true_d4"]["passes_test_d3"], "true_d2_passes_d4": am[str(N)]["true_d2"]["passes_test_d4"]}
           for N in Ns}
    leg = power["withdrawn_rule_emulation"]
    bil3 = {N: v["bilayer"]["passes_test_d3"] for N, v in power["non_manifold_pass_rates"].items()}
    add("C2-18", "NUMERICAL",
        "Statistical power of the acceptance tests at the sizes used. (1) The acceptance rule of the first version of "
        "this lab (hard window [3,4] on a mean over starts, clipped interval tolerance, both of the two largest sizes) "
        f"returns YES for a GENUINE 4D sprinkling with probability {leg['P(YES)_true_d4']['value']} and for a genuine 3D "
        f"sprinkling with probability {leg['P(YES)_true_d3']['value']} (emulation on sprinklings; a rule that cannot "
        "say YES to the genuine object carries no information when it says NO). (2) The per-chain test used here (A1 "
        "calibrated band, A3 abundance profile and L_max, A2 only where applicable) accepts genuine sprinklings of its "
        "own dimension with the probabilities in the evidence (size) and confuses neighbouring dimensions and "
        "non-manifold ensembles with the probabilities listed there (1 - power); in particular a random bilayer "
        f"passes the d = 3 test with probability {J(bil3)} (by N). (3) Status of the interval scale-invariance test "
        f"A2 for d = 4 by size: {J(a2)} ('applicable' only means that at least half of the emulated genuine chains "
        "have one usable bin). By the stated rule (three usable dyadic bins with per-bin scatter <= 0.5 in 90% of "
        f"single configurations) a scale-invariance test needs N >= {power['required_N'].get('d4')} for d = 4 and "
        f"N >= {power['required_N'].get('d3')} for d = 3 (smallest of the tested sizes {power['tested_sizes']} from "
        "which the rule holds; None = larger than every tested size). A negative answer of this lab is therefore "
        f"a statement about the global ordering fraction, the abundance profile and L_max at N <= {Nmax} (N <= "
        f"{max(cfg['probe_Ns']) if cfg['probe_Ns'] else Nmax} for the probe points), never about scale-invariant "
        "dimension 4.",
        f"genuine Minkowski sprinklings, random bilayers and KR orders at N = {Ns} and the probe sizes",
        f"Own-dimension acceptance (size): {J(diag)}. Cross acceptance (1 - power): {J(off, 900)}. Non-manifold "
        f"ensembles passing the d=3 / d=4 tests: {J(power['non_manifold_pass_rates'], 900)}. Withdrawn rule per size: "
        f"{J({k: v for k, v in leg.items() if k.startswith('N')}, 900)}.",
        ["M2_calibration.power.acceptance_matrix", "M2_calibration.power.withdrawn_rule_emulation",
         "M2_calibration.power.non_manifold_pass_rates", "M2_calibration.power.required_N_for_interval_test",
         "M2_calibration.light"])
    return claims


# numbers QUOTED from the independent verifier's report for F5 (lam=2, mu=1.2) parallel tempering: the values it
# called "equilibrium" and the lowest energy per element it saw.  Used only by build_disputes (not recomputed).
VERIFIER_PT_F5 = {24: {"R": 0.59, "d_mm": 1.78, "E_per_N": -3.3, "E_min_per_N": -3.5, "runs": 2},
                  32: {"R": [0.59, 0.62], "d_mm": [1.70, 1.78], "E_per_N": [-4.4, -4.5], "E_min_per_N": -4.725, "runs": 2},
                  48: {"R": 0.64, "d_mm": 1.66, "E_per_N": -7.0, "E_min_per_N": -7.2, "runs": 1}}


def build_disputes(res):
    """Points on which this run contradicts or qualifies the independent verifier (evidence from this receipt)."""
    out = []
    for e in res["M3_runs"]["parallel_tempering"]:
        if e["family"] != "F5" or e["tag"] != "lam=2.0,mu=1.2" or e["N"] not in VERIFIER_PT_F5:
            continue
        v = VERIFIER_PT_F5[e["N"]]
        mine = e["E_min_any_replica_per_N"]
        if mine < v["E_min_per_N"] - 0.02:
            cps = [[c["summary"]["R"][0], c["summary"]["E_per_N"][0]] for c in e["copies"]]
            out.append({
                "item": f"verifier, claim C2-9 / strongest_verified_results: 'equilibrium' of F5 (lam=2, mu=1.2) at N = {e['N']} "
                        f"from the verifier's own parallel tempering (quoted: R = {v['R']}, d_MM = {v['d_mm']}, E/N = "
                        f"{v['E_per_N']}, lowest E/N seen = {v['E_min_per_N']}, {v['runs']} run(s))",
                "position": "QUALIFIED, not overturned: the verifier's tempering runs had not reached equilibrium either. "
                            "The qualitative conclusion (Myrheim-Meyer dimension about 1.7-1.8, far outside the window "
                            "[3,4]; the window chains are transients) is confirmed; the quoted equilibrium values of R "
                            "and E/N are not established.",
                "evidence": f"this run finds replica states with E/N = {mine} at N = {e['N']}, below the lowest energy "
                            f"the verifier reported ({v['E_min_per_N']}); the two tempering copies of this run give "
                            f"[R, E/N] = {cps} with split R-hat {e['split_rhat']} and round trips "
                            f"{e['round_trips_in_measurement']} (criterion met: {e['equilibrated']}); d_MM of the mean "
                            f"ordering fraction = {e['d_mm_of_mean_R']}; fraction of beta=1 samples in the window = "
                            f"{e['frac_beta1_samples_in_nominal_window_3_4']}.",
                "receipt_keys": ["M3_runs.parallel_tempering"]})
    return out


def run(mode="standard", workers=None, output=None, seed=BASE_SEED):
    """Run the lab.  mode in {'quick','standard','full'}; workers: number of worker processes (default 3);
    output: receipt path (default by mode, see RECEIPT_BY_MODE).  Writes the receipt and returns it as a dict."""
    t0 = time.time()
    if mode not in MODES:
        raise ValueError(mode)
    workers = 3 if workers is None else int(workers)
    if workers < 1:
        raise ValueError("workers must be >= 1")
    cfg = dict(MODES[mode])
    out_path = Path(output) if output else HERE / RECEIPT_BY_MODE[mode]
    for other, name in RECEIPT_BY_MODE.items():
        if other != mode and out_path.resolve() == (HERE / name).resolve():
            raise ValueError(f"refusing to write a {mode}-mode receipt over the default receipt of mode '{other}' ({name})")
    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    lib_path = build_engine()
    get_lib()
    NONFINITE["count"] = 0
    checks = Checks()
    print(f"{SCRIPT_NAME} mode={mode} workers={workers} seed={seed} engine={lib_path.name}")
    with ProcessPoolExecutor(max_workers=workers) as pool:
        m1 = m1_validation(cfg, checks, seed, pool)
        t1 = time.time()
        m2 = m2_calibration(cfg, checks, seed, pool)
        t2 = time.time()
        m3 = m3_runs(cfg, m2, checks, seed, pool, mode)
        t3 = time.time()
        m5 = m5_size_probe(cfg, m2, m3, checks, seed, pool)
        t5 = time.time()
    m4 = m4_analysis(cfg, m2, m1, m3, m5, checks)
    Nmax = cfg["Ns"][-1]
    sw = [cfg["sweeps_burn"], cfg["sweeps_meas"]]
    result = {
        "meta": {"script": SCRIPT_NAME, "script_sha256": script_sha, "part": "C2", "mode": mode, "workers": workers,
                 "seeds": {"base_seed": int(seed),
                           "derivation": "numpy SeedSequence([base, family, point, N, start]) per chain; "
                                         "SeedSequence([base, 999, family, point, N, copy]) per tempering copy; "
                                         "xoshiro256** seeded by splitmix64 in C"},
                 "versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
                              "sympy": __import__("sympy").__version__, "mpmath": __import__("mpmath").__version__,
                              "networkx": __import__("networkx").__version__, "platform": platform.platform(),
                              "engine": lib_path.name},
                 "runtime_s": None, "runtime_breakdown_s": None, "receipt": out_path.name,
                 "receipt_by_mode": RECEIPT_BY_MODE},
        "config": {k: v for k, v in cfg.items()},
        "definitions": {
            "measure": "exp(-E) w.r.t. the uniform counting measure on labelled strict partial orders (no natural-labelling bias)",
            "sweep": "N(N-1) attempted moves; each move: relation move w.p. 1/2 else link move (HRSS arXiv:1504.05902, "
                     "ordered pairs).  One HRSS sweep = 2 N^3 moves = 2N^2/(N-1) sweeps of this lab "
                     f"({rnd(2.0 * Nmax * Nmax / (Nmax - 1), 4)} at N = {Nmax}); plain chains of this receipt run "
                     f"{sw} sweeps (burn-in, measurement; x4 for F0, x0.5 for F5) = "
                     f"{[rnd(hrss_sweeps(Nmax, s), 4) for s in sw]} HRSS sweeps at N = {Nmax}",
            "F5": "E = lam*sum_links F(e)^2 - mu*p_dia; F = Forman-Ricci curvature of the Hasse graph with elementary diamonds as 2-cells",
            "F6": "own functional: F3 - nu_i*n_B3i with n_B3i = number of CHORD-FREE (Hasse-induced) Boolean cubes; same hard cap as F3/F4",
            "n_B3": "sub-digraph count of B_3 Hasse diagrams (link-sets); n_B3i additionally requires that no atom is linked to its non-incident coatom",
            "initial_conditions": "antichain, chain, kr (3-layer), sprinkle4 (4D Minkowski diamond), grid3 ([a]x[b]x[c]), "
                                  "ladder ([2]x[N/2]), tower (Z_2xZ_4 Cayley tower), anneal (antichain, beta ramped 0.05->1 "
                                  "during burn-in); tempering copies start from {antichain, chain, sprinkle4, bilayer} and "
                                  "{grid3, tower, kr, sprinkle2}; under a hard cap every start is pruned to the cap by "
                                  "deleting random Hasse edges; labels are randomly permuted",
            "logN_branch": "all continuous couplings multiplied by ln(N)/ln(16)",
            "d_MM": f"inverse of R = Gamma(d+1)Gamma(d/2)/(2 Gamma(3d/2)) on [1,{D_CLIP:g}]; R <= f({D_CLIP:g}) is reported as "
                    f"saturated (d_MM = {D_CLIP:g}); a missing or non-finite R raises an error",
            "frozen_chain": "zero accepted moves in the measurement window; no error bar, excluded from R-hat, pooled values and labels",
            "slow_chain": f"accepted-move fraction below {SLOW_FRAC:g} (flag only)",
            "certified_chain": f"theorem T3: S_max - e_min(chain) + E(x*) < {LOG_CERT}; x* = lowest-energy state known at "
                               "the point (explicit structures, any chain, any tempering replica)",
            "converged_group": f"no frozen or certified chain, >= {MIN_CHAINS_CONVERGED} chains, Gelman-Rubin R-hat of R, "
                               f"L_max and E/N over the initial conditions < {cfg['rhat_ok']}",
            "errors": f"chain error = sd*sqrt(2 tau_int/n), None if the series is constant or shorter than {MIN_TAU_MULT:g} "
                      f"tau_int; pooled error = sd between chains / sqrt(M), None unless M >= {MIN_CHAINS_ERROR} chains "
                      f"each >= {MIN_TAU_MULT:g} tau_int long; tempering error from {PT_BLOCKS} blocks each >= "
                      f"{PT_BLOCK_TAU:g} tau_int long, else None",
            "tempering": f"two independent copies from disjoint starts; ladder = PT_BASE_LADDER resampled to K(N) values; "
                         f"equilibrated iff both copies >= {PT_MIN_TRIPS} round trips in the measurement window and "
                         f"split R-hat (2 copies x 2 halves) of R and E/N < {PT_RHAT}; targets fixed in the source: "
                         f"{PT_TARGETS[mode]}",
            "acceptance_tests": "A1: d_MM of the mean ordering fraction in the 5-95% band of single d-dim sprinklings at "
                                "the same N; A2: max |d_MM(bin) - d_MM(global)| over usable dyadic interval-size bins "
                                f"(>= {MIN_PAIRS} intervals and >= {MIN_DEN} interior pairs per configuration on average, "
                                "pooled counts, no clipping) <= 95% quantile over emulated d-dim sprinkling chains, "
                                "'not applicable' (None) if fewer than half of the emulated chains have a usable bin; "
                                "A3: N_k/N (k=0..7) and L_max within 4 single-realisation sd (floors 0.02 and 0.5); "
                                "pass = A1 and A3 and (A2 is not False)",
            "spectral_dimension": "d_S(sigma) = -2 dlnP/dln sigma, P = mean exp(-sigma*lambda_i), normalised Laplacian of the "
                                  "largest component of the undirected Hasse graph; sigma = logspace(-1,3,41)",
            "classification": f"nearest reference centroid in z-score space with floor 5% of feature range; 'none' if "
                              f"distance > {CLASS_NONE_THRESHOLD}; features = {FEATS}; descriptive heuristic, applied to "
                              "converged groups only",
            "ref_classes": REF_CLASSES, "trace_columns": COLS},
        "literature": {
            "arXiv:1504.05902 (Henson, Rideout, Sorkin, Surya)": {
                "grade": "LITERATURE", "how_used": "move set re-implemented for arbitrary labels; nothing recomputed from their data",
                "quoted": [
                    "their sample space is NATURALLY LABELLED posets, i.e. unlabelled posets weighted by the number of linear extensions (p.5)",
                    "relation move = delete a link relation / add a critical-pair relation; link move = delete / add a Hasse edge on a suitable pair; a uniform mixture thermalises faster than either alone (pp.7-9)",
                    "one sweep = 2 n^3 attempted moves, acceptance close to 1/2 (p.10); n=47 approaches equilibrium after about 30 sweeps (Fig.1); T_therm = 47,000 at n=67 (Fig.3 caption; Fig.2 caption says 41,000); both times appear to grow exponentially with n (p.11)"],
                "source_check": "page references as re-read by the independent verifier of this lab; not re-read in the repair pass"},
            "arXiv:1309.3403 (Glaser, Surya)": {
                "grade": "LITERATURE", "how_used": "eqs. (16) and (18) for <N_m^d>; transcription checked at d=2 by an independent integral and at d=2,3,4 by Monte Carlo (checks block)"},
            "Forman 2003 (combinatorial Ricci curvature)": {
                "grade": "LITERATURE", "how_used": "edge-curvature formula recalled, NOT checked against the source; the exact definition used is in the docstring (F5) and its two limiting cases are hard checks"},
            "OEIS A001035": {"grade": "LITERATURE", "how_used": "19, 219 and 4231 labelled posets on 3, 4 and 5 points; recomputed here by brute force"}},
        "M1_validation": m1, "M2_calibration": m2, "M3_runs": m3, "M4_decisive": m4, "M5_size_probe": m5,
    }
    nonfin_tasks = int(m2.get("_nonfinite", 0)) + int(m3["_nonfinite"]) + int(m5["_nonfinite"])
    stripped = strip_private(result)
    nonfin = nonfin_tasks + NONFINITE["count"]
    checks.add("no non-finite number was produced anywhere (every NaN/inf that reaches a rounding or the receipt "
               "writer is counted; a NaN ordering fraction raises)", nonfin == 0, True,
               {"non_finite_values_replaced_by_null": nonfin, "in_worker_tasks": nonfin_tasks})
    result = stripped
    result["claims"] = build_claims(result)
    grades = {"THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN"}
    ids = [c["id"] for c in result["claims"]]
    okc = (len(set(ids)) == len(ids) and all(c["grade"] in grades for c in result["claims"])
           and all(set(c) == {"id", "statement", "grade", "scope", "evidence", "receipt_keys"} for c in result["claims"]))

    def has_key(path):
        cur = result
        for part in path.split("."):
            if not isinstance(cur, dict) or part not in cur:
                return part in ("checks", "open_statements") and cur is result
            cur = cur[part]
        return True

    missing = sorted({k for c in result["claims"] for k in c["receipt_keys"] if not has_key(k)})
    checks.add("claims registry is well formed: unique ids, grades from the vocabulary, every receipt key cited by a "
               "claim exists in this receipt", okc and not missing, True,
               {"claims": len(ids), "missing_receipt_keys": missing})
    ss = result["M4_decisive"]["status_summary"]
    pt_ne = [f"{e['family']}:{e['tag']}@N{e['N']}" for e in result["M3_runs"]["parallel_tempering"] if not e["equilibrated"]]
    result["dimension_inputs"] = DIMENSION_INPUTS
    a2_status = {N: v["d4"]["A2_status"] for N, v in result["M2_calibration"]["light"].items()}
    ab_ = result["M4_decisive"]["analytic_bounds"]
    t2_range = ab_["capped_theorem_T2"]["log10_N_crossover_min_max_scanned_couplings"]
    t1_from = ab_["F1_theorem_T1"]["smallest_N_from_which_the_bound_stays_below_1_(scanned_to_N=20000)"]
    result["caveats"] = [
        f"Sizes: N <= {Nmax} for the scan, N in {cfg['probe_Ns']} for the probe points only. Status of the interval "
        f"scale-invariance test for d = 4 by size: {a2_status}; where it is not applicable the answer to M4(a) rests "
        "on the global ordering fraction, the interval-abundance profile and L_max.",
        f"The coupling grid is coarse ({len(result['M4_decisive']['question_a_table'])} points). 'None observed' means not "
        "found on this grid among the groups with equilibrium evidence; it is not a proof for the families.",
        f"{ss['undetermined']} of {ss['groups']} groups are UNDETERMINED (not equilibrated): no equilibrium value, no error "
        "bar and no phase label is given for them; their per-chain numbers are transients at a fixed run length.",
        f"Parallel tempering was run on {len(result['M3_runs']['parallel_tempering'])} (point, size) targets fixed in the "
        f"source; targets that did not meet the pre-set criterion: {pt_ne}. A tempering run that fails the criterion "
        "is reported with its numbers but is not used as equilibrium evidence.",
        "The tempering ladder (PT_BASE_LADDER) was tuned on swap acceptances of F5 (lam=2, mu=1.2) at N=48 before the "
        "production run; this is sampler tuning and involved no observable of the analysis. No acceptance window, "
        "band or selection rule was changed after looking at production results.",
        "Acceptance tests are calibrated on emulated chains of INDEPENDENT sprinklings; snapshots of a Markov chain are "
        "correlated, so a genuine manifold-like phase could fluctuate more than the calibration assumes. This matters "
        "only for the size of the tests, not for the rejections reported here.",
        "Test A1 uses the band of single sprinklings while a chain supplies a mean, so the test is conservative in size "
        "(it accepts genuine sprinklings almost always) and correspondingly weak in power at small N (C2-18).",
        f"T2 is asymptotic (crossover at 10^x elements, x in {t2_range} for the tabulated couplings); the T1 bound is "
        f"below 1 only from N = {t1_from}.",
        "T3 certificates use a crude entropy bound; a chain that is not certified may still be far from equilibrium.",
        "The definition of n_B3 in the shared block does not say whether cubes must be induced. F4 uses the "
        "sub-digraph count and F6 the chord-free count; part C1 may have chosen differently.",
        "F5 uses the Forman variant only, with a formula recalled and not checked against the source; F5 chains run "
        "half as many sweeps as the others.",
        f"The log N branch multiplies all continuous couplings by ln N / ln 16, a factor of only "
        f"{rnd(math.log(Nmax) / math.log(16.0), 3)} at N = {Nmax}.",
        "The nearest-reference classifier is a heuristic (diagonal Gaussian in 15 features with a floor; an interval "
        f"dimension that is undefined enters as {D_CLIP:g}); labels are given for converged groups only and should "
        "not be quoted without the observables.",
        "The spectral-dimension peak at these sizes tracks mean link degree, not geometry.",
        "Under a hard cap, dense initial conditions (KR, 4D sprinkling, grid, tower) are first pruned to the cap by "
        "deleting random Hasse edges.",
        "Integrated autocorrelation times are estimated inside each chain (Sokal window); a chain trapped in a "
        "metastable state can show a short tau and still be far from equilibrium, which is why convergence is judged "
        "across initial conditions and by tempering.",
        "The superseded builder receipt (standard mode, kept in _build/repair/C2/) contained eight chains with d_MM "
        "between 3.0 and 3.4 at F5 lam=2 (N = 24, 32, 48); the corresponding chains of THIS run are listed in "
        "M4_decisive.chains_in_nominal_window_3_4 and may differ in number because seeds and run lengths differ.",
    ]
    result["not_done"] = [
        "Parallel tempering for F5 lam=2, mu=3 (which may show window transients at N = 48), for F5 at lam = 0.1 and 0.5, "
        "for F2 at strong coupling, for F4, and for F6 beyond the targets listed in definitions.tempering.",
        "No run beyond N = 96 and no finite-size scaling analysis of any transition; N = 128 probe not run.",
        "F5 variant (b), the holographic boundary-count term, and an Ollivier-Ricci variant were not implemented.",
        "Only one own functional (F6) was added.",
        "True ground states of F3, F4, F6 were not determined; only explicit upper bounds.",
        "Connectivity of the relation-only chain under kappa >= 2 was not checked beyond N = 5.",
        "No reweighting to the unlabelled measure.",
        "The Forman curvature formula was not compared with Forman's paper.",
        "Spectral dimension, ball dimension and the nearest-reference classifier were not independently re-implemented.",
        "The literature PDFs were not re-read in the repair pass (they were read by the builder and by the verifier).",
        "No second production run with a different base seed is stored (use --seed to produce one).",
    ]
    result["open_statements"] = [
        "Lemma C: existence of a label-invariant, dimension-agnostic functional on finite posets whose Gibbs measure "
        "concentrates as N -> infinity on orders with interval-scale-invariant Myrheim-Meyer dimension 4 and a foliation.",
        "The equilibrium state of every UNDETERMINED group of this receipt, in particular the strong-coupling points of "
        "F2, F3, F5, F6 and all F4 points with kappa >= 3.",
        "The kappa dial as a property of the Gibbs measure (only transients at fixed run length are available for kappa >= 3).",
        "The true minimisers of F3, F4, F6 at fixed kappa (conjecture from the bulk densities: compactified towers or "
        "complete-bipartite stacks of bounded width, hence quasi-one-dimensional).",
        "A version of T2 with a crossover scale that reaches simulable N.",
        "The N -> infinity limit of the weak-coupling capped phase.",
        "Whether the relation-only chain is ergodic under a hard cap kappa >= 2 at N > 5.",
    ]
    result["disputes"] = build_disputes(result)
    result["checks"] = checks.items
    tally = checks.tally()
    result["check_tally"] = tally
    result["meta"]["runtime_s"] = rnd(time.time() - t0, 5)
    result["meta"]["runtime_breakdown_s"] = {"M1": rnd(t1 - t0, 4), "M2": rnd(t2 - t1, 4), "M3": rnd(t3 - t2, 4),
                                             "M5": rnd(t5 - t3, 4), "M4_and_claims": rnd(time.time() - t5, 4)}
    # key order of the uniform contract first
    ordered = {k: result[k] for k in ("meta", "claims", "checks", "dimension_inputs", "caveats", "not_done",
                                      "open_statements", "disputes", "check_tally", "config", "definitions",
                                      "literature", "M1_validation", "M2_calibration", "M3_runs", "M4_decisive",
                                      "M5_size_probe")}
    out_path.write_text(dump_receipt(ordered), encoding="ascii", newline="\n")
    print(f"receipt: {out_path}  ({out_path.stat().st_size / 1e6:.2f} MB)  runtime {ordered['meta']['runtime_s']} s")
    return ordered


def main(argv=None):
    ap = argparse.ArgumentParser(description="Lemma C, part C2: label-unbiased causal-poset Monte Carlo (families F0..F6)")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--quick", action="store_true", help="smoke test (about a minute)")
    g.add_argument("--standard", action="store_true", help="default tier")
    g.add_argument("--full", action="store_true", help="production tier (canonical receipt)")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--output", type=str, default=None, help="receipt path (default depends on the mode)")
    ap.add_argument("--seed", type=int, default=BASE_SEED)
    args = ap.parse_args(argv)
    mode = "full" if args.full else ("quick" if args.quick else "standard")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="ascii", errors="backslashreplace")
    res = run(mode, workers=args.workers, output=args.output, seed=args.seed)
    t = res["check_tally"]
    print(f"hard checks: {t['hard_passed']} passed, {t['hard_failed']} failed")
    for name in t["hard_failed_names"]:
        print(f"  HARD FAILURE: {name}")
    print(f"soft checks: {t['soft_passed']} passed, {t['soft_failed']} failed")
    for name in t["soft_failed_names"]:
        print(f"  soft failure: {name}")
    print(f"informational entries (not counted as passed): {t['informational']}")
    return 1 if t["hard_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
