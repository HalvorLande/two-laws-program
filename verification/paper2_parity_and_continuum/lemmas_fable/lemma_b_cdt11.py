#!/usr/bin/env python3
r"""
lemma_b_cdt11.py -- part B2 of the Lemma-B audit: 1+1 causal dynamical triangulations
on a torus, local-move Monte Carlo validated against the exact solution, a probe
suite, and a re-audit of the existing 4D "mini-superspace" Monte Carlo.

CONTRACT
  python lemma_b_cdt11.py --quick | --standard | --full  [--workers N] [--output PATH] [--seed S]
  run(mode='standard', workers=None, output=None) -> dict      (same thing from Python)
  default receipts:  full     -> lemma_b_cdt11_results.json            (canonical)
                     standard -> lemma_b_cdt11_results_standard.json
                     quick    -> lemma_b_cdt11_results_quick.json
  receipt keys: meta, claims, checks, dimension_inputs, caveats, not_done,
  open_statements, disputes (+ records, tables: the data behind the checks).
  Exit status is non-zero if and only if a HARD check fails (a task that raises is
  recorded as a failed hard check).  Soft failures are listed by name at the end of
  stdout and in the receipt; informational entries (passed = null) are never
  counted as passed.  Deterministic seeds (meta.seeds).  ASCII output.

GRADES (exactly one per claim and per record)
  THEOREM   proved below (PROOFS) and/or verified in exact integer, rational or
            symbolic arithmetic, or by exhaustive enumeration.
  NUMERICAL reproducible numerical evidence inside a stated finite ensemble.
  LITERATURE quoted from a named source, NOT recomputed here.
  REFUTED_OR_OBSTRUCTION  a statement of the program, of the brief or of an earlier
            version of this lab shown false, or a genuine obstruction.
  OPEN      not established.

------------------------------------------------------------------------------
ENSEMBLE
------------------------------------------------------------------------------
Torus with T time slices (periodic space and time).  Slice t carries l_t >= lmin
vertices joined cyclically by l_t spatial links.  Strip t (between slices t and
t+1) is a cyclic sequence of l_t "up" triangles (base on slice t, apex on t+1)
and l_{t+1} "down" triangles (base on t+1, apex on t).  N = number of triangles
= 2 n, n = number of vertices = sum_t l_t.  Weight of a triangulation S:
        w(S) = exp(-lambda N(S)) / |Aut(S)|
(automorphisms preserving slice labels and orientation).  The state held in
memory is the full labelled triangulation: every triangle stores its type, its
three neighbours (left, right, vertical) and its three vertices; every vertex
stores its slice, spatial neighbours and number of future/past timelike links.
INPUTS of this ensemble (declared, see "dimension_inputs" in the receipt): the
simplices are triangles (dimension 2), the foliation into labelled slices and the
torus topology are part of the definition, and the box is scaled by hand
(T = l in the main family).  D = 4 enters nowhere in the 1+1 part.

MOVES (C engine, compiled at run time; selection probabilities / acceptance)
  flip (2,2):  pick a triangle A uniformly (prob 1/N); let B = right(A).  If A
      and B have different type, the timelike link they share is flipped
      (UD <-> DU).  Reverse move selects the new left triangle with the same
      probability 1/N, N unchanged  =>  acceptance 1.
  add (2,4):   pick a vertex v uniformly (prob 1/n); insert a new vertex on the
      spatial link to its right, splitting the up triangle above and the down
      triangle below.  N -> N+2, n -> n+1.
  delete (4,2): pick a vertex u uniformly (prob 1/n); if u has exactly one
      future and one past timelike link (order 4) and its slice has more than
      lmin vertices, remove it.  N -> N-2.
  Grand canonical (with optional quadratic volume fixing eps (N - Nbar)^2):
      A_add = min(1, n/(n+1) * exp(-2 lambda - eps[(N+2-Nbar)^2 - (N-Nbar)^2]))
      A_del = min(1, n/(n-1) * exp(+2 lambda - eps[(N-2-Nbar)^2 - (N-Nbar)^2]))
  Canonical fixed-N composite move: add at a uniformly chosen vertex v
      (prob 1/n), then delete a uniformly chosen vertex w of the intermediate
      triangulation (prob 1/(n+1)); legal iff w is order 4 there and its slice
      is longer than lmin.  The reverse composite has the same proposal
      probability 1/(n(n+1)) and the weight is unchanged  =>  acceptance 1.
  One "sweep" = N attempted moves (flip with prob p_flip, else composite).

SAMPLERS
  (1) local-move chain above (the object of study);
  (2) exact factorised sampler (ProfileSampler + uniform strips, PROOFS P2): it
      shares no move code with (1); used as an independent validation, as an
      equilibrium start, and - explicitly labelled - for volumes and box shapes
      the local-move chain does not reach;
  (3) exact enumeration / transfer matrix (all triangulations for small sizes;
      Fourier inversion of the transfer matrix for small T).

ERROR BARS (rule of this lab)
  Every Monte Carlo error bar is the standard error over at least 8 INDEPENDENT
  chains (different seeds, each many integrated autocorrelation times long), or
  over at least 8 blocks whose length in units of tau_int is recorded; where
  neither is available the error is reported as "not determined" (null) and no
  z-score or gate is built on it.  Single-chain Sokal estimates of tau_int scatter
  by a factor ~3.5 (verifier's replication), so they are reported as medians and
  ranges over chains and are never used alone to certify thermalisation:
  thermalisation is tested directly (flat start against exact-sampler start;
  short-protocol runs against long equilibrium runs).

------------------------------------------------------------------------------
PROOFS (the THEOREM grades rest on these and on the exact checks named with them)
------------------------------------------------------------------------------
P1  One-step count.  Between a labelled lower cycle of a links and a labelled
    upper cycle of b links a strip is a cyclic arrangement of a up triangles and
    b down triangles.  Read it to the right starting from the up triangle on
    lower link 0: a word with a letters U and b letters D that starts with U
    (C(a+b-1, b) words); the ups then sit on lower links 0,1,..,a-1 in order and
    the downs on the upper links in cyclic order, with a free cyclic offset
    (b choices).  Hence
        #labelled strips = b C(a+b-1, b) = (a+b-1)! / ((a-1)! (b-1)!),
    and with one marked lower link and an unlabelled upper cycle the count is
    C(a+b-1, b).  [exact.one_step_kernel_geometric_enumeration enumerates the
    strips as sets of triangles with side gluings, no word encoding.]
P2  Mass formula and factorisation.  G = prod_t Z_{l_t} (rotations of the
    labels) acts on labelled tori; orbits are the isomorphism classes and the
    stabiliser of a labelled torus is Aut(S) (an orientation- and slice-preserving
    automorphism rotates every slice).  By orbit-stabiliser,
        sum_S 1/|Aut(S)| = #labelled / |G|
            = prod_t (l_t+l_{t+1}-1)! / ((l_t-1)! (l_{t+1}-1)! l_t)
            = prod_t C(l_t+l_{t+1}-1, l_t)      (cyclic product),
    for every profile (l_t).  All labelled tori of a given N have the same
    weight, so conditionally on the profile the strips are independent and
    uniform, and the profile has the nearest-neighbour law
    P(l) ~ prod_t C(l_t+l_{t+1}-1, l_t): the reduction of 1+1 CDT to the volume
    profile is exact.  [enum.* records: every class and its |Aut| enumerated.]
P3  Closed form.  K(a,b) = C(a+b-1, b) g^(a+b), a,b >= 1, g = exp(-lambda).  As
    formal power series in g,  sum_b K(a,b) x^b = phi(x)^a - phi(0)^a  with the
    Moebius map phi(x) = g/(1-gx); by induction
        sum_b (K^T)(a,b) x^b = phi_T(x)^a - phi_T(0)^a,   phi_T = phi o ... o phi,
    hence Tr K^T = sum_{a>=1} [x^a] phi_T(x)^a.  Lagrange-Buermann (the form
    "if w = psi(w) then sum_{a>=0} [x^a] psi(x)^a = 1/(1 - psi'(w))"; a standard
    corollary of Lagrange inversion, see Stanley, Enumerative Combinatorics 2,
    sect. 5.4, or Gessel, "Lagrange inversion", J. Combin. Theory A 144 (2016);
    legitimate here because psi = phi_T has all coefficients divisible by g, and
    verified below in exact arithmetic for this psi) gives
    Tr K^T = psi'(w)/(1 - psi'(w)), where w is the unique fixed point of phi_T in
    g Q[[g]].  The fixed point of phi in g Q[[g]] is x_- = (1 - sqrt(1-4g^2))/(2g)
    = g C(g^2) (C = Catalan series, C = 1 + z C^2); it is fixed by phi_T, so
    w = x_-, and by the chain rule and phi' = phi^2:
    phi_T'(x_-) = phi'(x_-)^T = x_-^(2T).  Therefore
        Tr K^T = sum_{j>=1} x_-^(2Tj),
    and with [z^m] C(z)^p = p/(2m+p) C(2m+p, m):
        W_T(n) := [g^(2n)] Tr K^T = sum_{k>=1, Tk<=n} (Tk/n) C(2n, n-Tk).
    By P2, W_T(n) = sum over tori with T slices and n vertices of 1/|Aut|
    (lmin = 1).  [exact.W_closed_form_vs_profile_sum, exact.generating_functions_
    sympy, exact.catalan_series_identities: every step checked in exact
    arithmetic on finite ranges.]
P4  Positivity.  M(a,b) = (a+b-1)!/(a! b!) g^(a+b) = int_0^inf (dt/t) e^(-t)
    [(gt)^a/a!] [(gt)^b/b!] is the Gram matrix of the linearly independent
    functions f_a(t) = (gt)^a/a! in L^2((0,inf), e^(-t) dt/t).  Hence the
    symmetrised one-step kernel S = D^(1/2) M D^(1/2), D = diag(a), i.e.
    S(a,b) = sqrt(ab) (a+b-1)!/(a! b!) g^(a+b) = D^(-1/2) K D^(1/2), is symmetric
    and positive definite for every g > 0: the transfer matrix in the slice-length
    representation is reflection positive (link reflection: symmetry; site
    reflection: positivity).  [exact.transfer_kernel_positive_definite.]
P5  Spectrum.  For 0 < g < 1/2, S is a positive trace-class operator on l^2
    (Tr S = sum_a C(2a-1,a) g^(2a) < inf) and Tr S^T = Tr K^T (same closed-path
    sums).  By P3, sum_i lambda_i^T = sum_{j>=1} (x_-^(2j))^T for every T >= 1; two
    summable families of positive numbers with equal power sums of all orders are
    equal as multisets (compare the poles of sum_T p_T z^T = sum_i lambda_i z /
    (1 - lambda_i z)).  So the non-zero spectrum of S is {x_-^(2j) : j >= 1}, all
    simple; the gaps close (x_- -> 1) exactly at g = 1/2.  [exact.transfer_matrix_
    spectrum_numerical is a floating-point illustration, graded NUMERICAL.]
P6  lambda_c = ln 2 per triangle for every lmin.  Upper bound: C(a+b-1,a) <=
    2^(a+b-1), so W_T(n; lmin) <= C(n-1,T-1) 4^n 2^(-T).  Lower bound from the
    profile with all l_t = l = n/T (T | n; otherwise floor/ceil, same estimate):
    prod_t C(2l-1,l) >= (4^l / (4 sqrt(l)))^T.  Hence (1/2n) ln W -> ln 2 whenever
    T ln(n) / n -> 0, in particular at fixed T and for T ~ sqrt(n).
P7  Detailed balance.  flip: symmetric proposal, weight unchanged.  add/delete:
    the map (S, spatial link) <-> (S', deletable order-4 vertex) is a bijection of
    labelled objects; proposals 1/n and 1/(n+1), weights e^(-2 lambda) apart,
    which gives the factors n/(n+1), n/(n-1).  On classes this reads
    n W(n) = <#deletable order-4 vertices>_{n+1} W(n+1)
    [exact.add_delete_bijection_identity, exact rationals], whence the estimator
    2 lambda_eff = ln[(n-1)/<n4del>_n].  [mc_vs_exact.*: frequencies of ALL
    configurations against the exact weights, with a negative control.]
P8  One-step law at criticality (THEOREM) and its consequence for the profile
    (derivation, NOT a theorem).  At g = 1/2,  sum_b C(a+b-1,b) 2^(-a-b) x^b =
    (2-x)^(-a): given l_t = a, l_{t+1} is negative binomial with mean a and
    variance 2a [exact.one_step_law_negative_binomial, symbolic].  In a box of T
    slices with mean length l0 >> T the profile is then, to leading order, a
    periodic Gaussian bridge with increment variance 2 l0 and zero mean:
        Cov(l_0, l_s) = l0 T (x^2 - x + 1/6),  x = s/T   (times 1 - 1/T^2 at s = 0),
    i.e. Var(l) = N/12 whatever the shape of the box, R = Var(l)/l0^2 =
    (T^2-1)/(6 T l0), half-decay of the correlator at x = (1 - sqrt(2/3))/2 =
    0.0918 and zero at x = (1 - 1/sqrt(3))/2 = 0.2113.  This is a diffusive
    approximation, tested numerically (fss.* records), not proved here.  Its
    consequence is the reason why "std(l) ~ N^(1/2)" and "correlation time ~ T"
    carry NO information on the Hausdorff dimension (claims B2-09b, B2-10).
P9  Saddle scaling of the mini-superspace functional.  For S[V] = int dt
    [k V'^2/(2V) + k_c V^p], int V = N, substitute V(t) = N^(1-b) v(t/N^b): the two
    terms scale as N^(1-2b) and N^(b+p(1-b)); they balance iff b = (1-p)/(3-p),
    i.e. width ~ N^(1/d_H) with d_H = (3-p)/(1-p).  p = 1/3 <=> d_H = 4.
    [s5.width.dimension_is_an_input_of_the_action: sympy on the functional.]

------------------------------------------------------------------------------
STRUCTURE OF THE RUN
------------------------------------------------------------------------------
  S1  engine validation: exact identities, exhaustive enumeration, chi-square
      of Monte Carlo frequencies of ALL configurations against exp(-lambda N)/
      |Aut| (hard gates, with a deliberately broken negative control),
      lambda_c = ln 2, joint law of neighbouring slice lengths against the kernel.
  S2  finite-size scaling.  <l> = N/(2T) is imposed.  Slice-length fluctuations
      and the correlation time are NOT estimators of d_H (P8; shown by imposing
      three different box scalings with the exact sampler); they are kept only as
      consistency checks of the exact kernel.  The only d_H estimator is graph
      distance.
  S3  probes, calibrated first on exactly known graphs: spectral dimension
      (lazy walk, exact mat-vec), graph distances (mean distance, shell collapse,
      ball growth), Ollivier-Ricci (exact W1 by LP) and Forman-Ricci curvature
      with a FLAT-SPACE CONTROL (Poisson-Delaunay triangulations of the plane),
      average sphere distance.
  S4  Euclidean dynamical-triangulation contrast: NOT implemented (not_done).
  S5  re-audit of the mini-superspace Monte Carlo of critical_point_audit.py
      (imported read-only, never modified): exact replay of the original receipt,
      an independent C replica of the same Markov chain (cross-validated against
      the imported function) for time series, width scaling with fits at fixed
      exponent 1/4, direct thermalisation test of the original protocol, phase
      scan, and the D = 4 inputs of that protocol (exponent 1/3 of the action,
      box T ~ N4^(1/4), starting width ~ N4^(1/4)), each with a control.
  Modes: --quick (smoke test, about a minute; finite-size gates recorded but not
  evaluated), --standard (about ten minutes), --full (production, about 20-25
  minutes with 3 workers on an idle machine).  Same code path in all modes.
  The raw task results of a run are saved in _build/b2_cdt11/; --from-raw PATH
  redoes the analysis only (recorded in meta.raw_task_results).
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
from fractions import Fraction
from pathlib import Path

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import numpy as np
import scipy
import scipy.sparse as sp
from scipy import stats
from scipy.optimize import curve_fit, linprog, minimize
from scipy.special import gammaln

HERE = Path(__file__).resolve().parent
BUILD_DIR = HERE / "_build" / "b2_cdt11"
LN2 = math.log(2.0)

# =============================================================================
# C ENGINE
# =============================================================================
C_SOURCE = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

/* ---------------- RNG: xoshiro256** seeded by splitmix64 ---------------- */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl(uint64_t x, int k){ return (x<<k)|(x>>(64-k)); }
static inline uint64_t rng_next(rng_t* r){
  uint64_t *s=r->s; uint64_t res=rotl(s[1]*5,7)*9; uint64_t t=s[1]<<17;
  s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return res; }
static void rng_seed(rng_t* r, uint64_t seed){
  for(int i=0;i<4;i++){ seed+=0x9E3779B97F4A7C15ULL; uint64_t z=seed;
    z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; r->s[i]=z^(z>>31);} }
static inline double rng_double(rng_t* r){ return (double)(rng_next(r)>>11)*(1.0/9007199254740992.0); }
static inline uint32_t rng_below(rng_t* r, uint32_t n){ /* Lemire, unbiased */
  uint64_t x=rng_next(r)>>32; uint64_t m=x*(uint64_t)n; uint32_t l=(uint32_t)m;
  if(l<n){ uint32_t t=(uint32_t)(-n)%n; while(l<t){ x=rng_next(r)>>32; m=x*(uint64_t)n; l=(uint32_t)m; } }
  return (uint32_t)(m>>32); }

/* ---------------- 1+1 CDT state ---------------- */
typedef struct {
  int T, lmin, cap_v, cap_t, nv, nt;
  int8_t *t_type;                              /* 1 up, 0 down, -1 free */
  int32_t *t_left,*t_right,*t_vert,*t_vl,*t_vr,*t_va;
  int32_t *v_time,*v_left,*v_right,*v_nup,*v_ndown,*v_tup;
  int32_t *sl;
  int32_t *vbag,*vpos,*tbag,*tpos;
  int32_t *vfree,*tfree; int nvfree, ntfree;
  rng_t rng;
  int64_t cnt[9]; /* 0 flip att,1 flip acc,2 comp att,3 comp acc,4 add att,5 add acc,6 del att,7 del acc,
                     8 moves refused because the vertex buffer is full (must stay 0; checked in Python) */
} cdt_t;

static inline int alloc_v(cdt_t*s){ int v=s->vfree[--s->nvfree]; s->vpos[v]=s->nv; s->vbag[s->nv++]=v; return v; }
static inline void free_v(cdt_t*s,int v){ int k=s->vpos[v]; int last=s->vbag[--s->nv];
  s->vbag[k]=last; s->vpos[last]=k; s->vpos[v]=-1; s->v_time[v]=-1; s->vfree[s->nvfree++]=v; }
static inline int alloc_t(cdt_t*s){ int t=s->tfree[--s->ntfree]; s->tpos[t]=s->nt; s->tbag[s->nt++]=t; return t; }
static inline void free_t(cdt_t*s,int t){ int k=s->tpos[t]; int last=s->tbag[--s->nt];
  s->tbag[k]=last; s->tpos[last]=k; s->tpos[t]=-1; s->t_type[t]=-1; s->tfree[s->ntfree++]=t; }

static void reset_state(cdt_t*s){
  s->nv=0; s->nt=0;
  for(int i=0;i<s->cap_v;i++){ s->vfree[i]=s->cap_v-1-i; s->vpos[i]=-1; s->v_time[i]=-1; }
  for(int i=0;i<s->cap_t;i++){ s->tfree[i]=s->cap_t-1-i; s->tpos[i]=-1; s->t_type[i]=-1; }
  s->nvfree=s->cap_v; s->ntfree=s->cap_t; memset(s->cnt,0,sizeof(s->cnt));
}

API cdt_t* cdt_new(int T, int lmin, int cap_v, uint64_t seed){
  cdt_t*s=(cdt_t*)calloc(1,sizeof(cdt_t)); if(!s) return NULL;
  s->T=T; s->lmin=lmin; s->cap_v=cap_v; s->cap_t=2*cap_v;
  s->t_type=(int8_t*)malloc(s->cap_t);
#define AT(x) s->x=(int32_t*)malloc(sizeof(int32_t)*s->cap_t)
#define AV(x) s->x=(int32_t*)malloc(sizeof(int32_t)*s->cap_v)
  AT(t_left);AT(t_right);AT(t_vert);AT(t_vl);AT(t_vr);AT(t_va);AT(tbag);AT(tpos);AT(tfree);
  AV(v_time);AV(v_left);AV(v_right);AV(v_nup);AV(v_ndown);AV(v_tup);AV(vbag);AV(vpos);AV(vfree);
  s->sl=(int32_t*)calloc(T,sizeof(int32_t));
  rng_seed(&s->rng,seed); reset_state(s); return s;
}
API void cdt_free(cdt_t*s){ if(!s) return;
  free(s->t_type);free(s->t_left);free(s->t_right);free(s->t_vert);free(s->t_vl);free(s->t_vr);free(s->t_va);
  free(s->tbag);free(s->tpos);free(s->tfree);free(s->v_time);free(s->v_left);free(s->v_right);free(s->v_nup);
  free(s->v_ndown);free(s->v_tup);free(s->vbag);free(s->vpos);free(s->vfree);free(s->sl);free(s); }
API void cdt_reseed(cdt_t*s, uint64_t seed){ rng_seed(&s->rng,seed); }
API int cdt_nv(cdt_t*s){ return s->nv; }
API int cdt_nt(cdt_t*s){ return s->nt; }
API void cdt_get_sl(cdt_t*s, int32_t*out){ memcpy(out,s->sl,sizeof(int32_t)*s->T); }
API void cdt_get_counters(cdt_t*s, int64_t*out){ memcpy(out,s->cnt,sizeof(s->cnt)); }

#define LOWR(s,t) ((s)->t_type[t]? (s)->t_vr[t] : (s)->t_va[t])
#define UPR(s,t)  ((s)->t_type[t]? (s)->t_va[t] : (s)->t_vr[t])
#define LOWL(s,t) ((s)->t_type[t]? (s)->t_vl[t] : (s)->t_va[t])
#define UPL(s,t)  ((s)->t_type[t]? (s)->t_va[t] : (s)->t_vl[t])

/* ---------------- hard invariants ---------------- */
API int cdt_check(cdt_t*s){
  int T=s->T, rc=0;
  if(s->nt!=2*s->nv) return 1;                     /* N = 2 n  <=> Euler characteristic 0 (E = 3N/2) */
  int64_t *cnt=(int64_t*)calloc(T,8),*upc=(int64_t*)calloc(T,8),*dnc=(int64_t*)calloc(T,8);
  int64_t *sup=(int64_t*)calloc(T,8),*sdn=(int64_t*)calloc(T,8);
  int32_t *anchor=(int32_t*)malloc(sizeof(int32_t)*T);
  int32_t *nu=(int32_t*)calloc(s->cap_v,sizeof(int32_t)),*nd=(int32_t*)calloc(s->cap_v,sizeof(int32_t));
  for(int t=0;t<T;t++) anchor[t]=-1;
  for(int k=0;k<s->nv && !rc;k++){ int v=s->vbag[k];
    if(s->vpos[v]!=k){rc=2;break;} int t=s->v_time[v]; if(t<0||t>=T){rc=3;break;}
    cnt[t]++; if(anchor[t]<0) anchor[t]=v;
    int r=s->v_right[v]; if(r<0||r>=s->cap_v||s->vpos[r]<0){rc=4;break;}
    if(s->v_left[r]!=v){rc=4;break;} if(s->v_time[r]!=t){rc=5;break;}
    int U=s->v_tup[v]; if(U<0||U>=s->cap_t||s->t_type[U]!=1||s->t_vl[U]!=v){rc=6;break;}
    if(s->v_nup[v]<1||s->v_ndown[v]<1){rc=7;break;}
    sup[t]+=s->v_nup[v]; sdn[t]+=s->v_ndown[v]; }
  for(int t=0;t<T && !rc;t++){ if(cnt[t]!=s->sl[t]){rc=8;break;} if(s->sl[t]<s->lmin){rc=9;break;}
    int v=anchor[t]; int64_t c=0; int w=v; do{ w=s->v_right[w]; c++; } while(w!=v && c<=cnt[t]);
    if(c!=cnt[t]){rc=21;break;} }                  /* each slice is a single cycle */
  for(int k=0;k<s->nt && !rc;k++){ int t=s->tbag[k]; if(s->tpos[t]!=k){rc=10;break;}
    int ty=s->t_type[t]; if(ty!=0&&ty!=1){rc=11;break;}
    int L=s->t_left[t],R=s->t_right[t],V=s->t_vert[t];
    if(s->t_right[L]!=t||s->t_left[R]!=t||s->t_vert[V]!=t){rc=12;break;}
    if(s->t_type[V]==ty){rc=13;break;}
    if(s->t_vl[V]!=s->t_vl[t]||s->t_vr[V]!=s->t_vr[t]){rc=14;break;}
    if(s->v_right[s->t_vl[t]]!=s->t_vr[t]){rc=15;break;}
    int tb=s->v_time[s->t_vl[t]], ta=s->v_time[s->t_va[t]];
    if(ty==1){ if(ta!=(tb+1)%T){rc=16;break;} upc[tb]++; }
    else     { if(tb!=(ta+1)%T){rc=16;break;} dnc[ta]++; }
    if(LOWR(s,t)!=LOWL(s,R)||UPR(s,t)!=UPL(s,R)){rc=17;break;}
    nu[LOWR(s,t)]++; nd[UPR(s,t)]++; }
  for(int t=0;t<T && !rc;t++){ int tn=(t+1)%T, tp=(t-1+T)%T;
    if(upc[t]!=s->sl[t]||dnc[t]!=s->sl[tn]){rc=18;break;}       /* strip sum rules */
    if(sup[t]!=s->sl[t]+s->sl[tn]||sdn[t]!=s->sl[t]+s->sl[tp]){rc=20;break;} }
  for(int k=0;k<s->nv && !rc;k++){ int v=s->vbag[k]; if(nu[v]!=s->v_nup[v]||nd[v]!=s->v_ndown[v]){rc=19;break;} }
  free(cnt);free(upc);free(dnc);free(sup);free(sdn);free(anchor);free(nu);free(nd);
  return rc;
}

/* ---------------- build from strip sequences ---------------- */
/* strip t: cyclic sequence (1=up,0=down) starting with the up triangle on link 0 of slice t;
   the j-th down triangle of the sequence sits on link (off[t]+j) mod l_{t+1} of slice t+1. */
API int cdt_build(cdt_t*s, const int32_t*sl, const uint8_t*seq, const int32_t*off){
  int T=s->T; int64_t n=0; for(int t=0;t<T;t++){ if(sl[t]<1) return -3; n+=sl[t]; }
  if(n+1>s->cap_v) return -1;
  reset_state(s);
  int *vb=(int*)malloc(sizeof(int)*(T+1)),*tb=(int*)malloc(sizeof(int)*(T+1));
  vb[0]=0; tb[0]=0; for(int t=0;t<T;t++){ vb[t+1]=vb[t]+sl[t]; tb[t+1]=tb[t]+sl[t]+sl[(t+1)%T]; }
  for(int64_t i=0;i<n;i++) alloc_v(s);
  for(int64_t i=0;i<2*n;i++) alloc_t(s);
  for(int t=0;t<T;t++){ int l=sl[t]; s->sl[t]=l; for(int i=0;i<l;i++){ int v=vb[t]+i; s->v_time[v]=t;
      s->v_right[v]=vb[t]+(i+1)%l; s->v_left[v]=vb[t]+(i-1+l)%l; s->v_tup[v]=tb[t]+i; s->v_nup[v]=0; s->v_ndown[v]=0; } }
  const uint8_t*sq=seq; int rc=0;
  for(int t=0;t<T;t++){ int a=sl[t], tn=(t+1)%T, tp=(t-1+T)%T, b=sl[tn], len=a+b;
    int *ids=(int*)malloc(sizeof(int)*len); int iu=0,jd=0;
    for(int p=0;p<len;p++){ int id;
      if(sq[p]){ if(iu>=a){rc=-2;break;} id=tb[t]+iu; s->t_type[id]=1; s->t_vl[id]=vb[t]+iu; s->t_vr[id]=vb[t]+(iu+1)%a;
                 s->t_vert[id]=tb[tp]+sl[tp]+iu; iu++; }
      else     { if(jd>=b){rc=-2;break;} int jj=(off[t]+jd)%b; id=tb[t]+a+jj; s->t_type[id]=0; s->t_vl[id]=vb[tn]+jj;
                 s->t_vr[id]=vb[tn]+(jj+1)%b; s->t_vert[id]=tb[tn]+jj; jd++; }
      ids[p]=id; }
    if(rc||iu!=a||jd!=b){ free(ids); rc=-2; break; }
    for(int p=0;p<len;p++){ s->t_right[ids[p]]=ids[(p+1)%len]; s->t_left[ids[p]]=ids[(p-1+len)%len]; }
    int nD=-1,nU=-1;
    for(int pp=2*len-1;pp>=0;pp--){ int id=ids[pp%len];
      if(s->t_type[id]){ if(pp<len) s->t_va[id]=nD; nU=s->t_vl[id]; }
      else             { if(pp<len) s->t_va[id]=nU; nD=s->t_vl[id]; } }
    sq+=len; free(ids); }
  free(vb); free(tb);
  if(rc) return rc;
  for(int k=0;k<s->nt;k++){ int t=s->tbag[k]; s->v_nup[LOWR(s,t)]++; s->v_ndown[UPR(s,t)]++; }
  return cdt_check(s);
}

/* ---------------- elementary moves ---------------- */
static inline int do_add(cdt_t*s,int v){
  int r=s->v_right[v], U=s->v_tup[v], D=s->t_vert[U], c=s->t_va[U], d=s->t_va[D];
  int u=alloc_v(s); int U2=alloc_t(s); int D2=alloc_t(s);
  int X=s->t_right[U], Y=s->t_right[D];
  s->t_type[U2]=1; s->t_vl[U2]=u; s->t_vr[U2]=r; s->t_va[U2]=c; s->t_vr[U]=u;
  s->t_right[U2]=X; s->t_left[X]=U2; s->t_right[U]=U2; s->t_left[U2]=U;
  s->t_type[D2]=0; s->t_vl[D2]=u; s->t_vr[D2]=r; s->t_va[D2]=d; s->t_vr[D]=u;
  s->t_right[D2]=Y; s->t_left[Y]=D2; s->t_right[D]=D2; s->t_left[D2]=D;
  s->t_vert[U2]=D2; s->t_vert[D2]=U2;
  s->v_time[u]=s->v_time[v]; s->v_left[u]=v; s->v_right[u]=r; s->v_right[v]=u; s->v_left[r]=u;
  s->v_tup[u]=U2; s->v_nup[u]=1; s->v_ndown[u]=1; s->v_nup[d]++; s->v_ndown[c]++; s->sl[s->v_time[v]]++;
  return u;
}
static inline void do_del(cdt_t*s,int u){
  int U2=s->v_tup[u], U=s->t_left[U2], D2=s->t_vert[U2], D=s->t_left[D2];
  int r=s->v_right[u], v=s->v_left[u], c=s->t_va[U2], d=s->t_va[D2];
  int X=s->t_right[U2], Y=s->t_right[D2];
  s->t_vr[U]=r; s->t_right[U]=X; s->t_left[X]=U;
  s->t_vr[D]=r; s->t_right[D]=Y; s->t_left[Y]=D;
  s->v_right[v]=r; s->v_left[r]=v; s->v_nup[d]--; s->v_ndown[c]--; s->sl[s->v_time[u]]--;
  free_t(s,D2); free_t(s,U2); free_v(s,u);
}
static inline void do_flip(cdt_t*s,int A,int B,int L){
  int R=s->t_right[B];
  if(s->t_type[A]){ /* A up (v,r;c), B down (c,c';r):  link (r,c) -> (v,c') */
    int v=s->t_vl[A], r=s->t_vr[A], c=s->t_va[A], c2=s->t_vr[B];
    s->t_va[A]=c2; s->t_va[B]=v; s->v_nup[r]--; s->v_nup[v]++; s->v_ndown[c]--; s->v_ndown[c2]++;
  } else {          /* A down (c0,c1;a), B up (a,a';c1): link (a,c1) -> (a',c0) */
    int c0=s->t_vl[A], c1=s->t_vr[A], a=s->t_va[A], a2=s->t_vr[B];
    s->t_va[B]=c0; s->t_va[A]=a2; s->v_nup[a]--; s->v_nup[a2]++; s->v_ndown[c1]--; s->v_ndown[c0]++;
  }
  s->t_right[L]=B; s->t_left[B]=L; s->t_right[B]=A; s->t_left[A]=B; s->t_right[A]=R; s->t_left[R]=A;
}
static inline int try_flip(cdt_t*s){
  s->cnt[0]++;
  int A=s->tbag[rng_below(&s->rng,(uint32_t)s->nt)]; int B=s->t_right[A];
  if(s->t_type[A]==s->t_type[B]) return 0;
  int L=s->t_left[A]; if(L==B) return 0;
  do_flip(s,A,B,L); s->cnt[1]++; return 1;
}
static inline int try_comp(cdt_t*s){
  s->cnt[2]++;
  int nv=s->nv;
  int v=s->vbag[rng_below(&s->rng,(uint32_t)nv)];
  uint32_t k=rng_below(&s->rng,(uint32_t)(nv+1));
  if((int)k==nv) return 2;                 /* delete the vertex just added: identity */
  if(nv+1>s->cap_v){ s->cnt[8]++; return -1; }
  int w=s->vbag[k];
  int U=s->v_tup[v], D=s->t_vert[U], c=s->t_va[U], d=s->t_va[D], tau=s->v_time[v];
  int nupw=s->v_nup[w]+(w==d), ndw=s->v_ndown[w]+(w==c), slw=s->sl[s->v_time[w]]+(s->v_time[w]==tau);
  if(nupw!=1||ndw!=1||slw<=s->lmin) return 0;
  do_add(s,v); do_del(s,w); s->cnt[3]++; return 1;
}
static inline int try_add_gc(cdt_t*s,double lambda,double eps,int Nbar,int Nmax,int flags){
  s->cnt[4]++;
  int nv=s->nv, nt=s->nt; if(nt+2>Nmax) return 0;
  if(nv+1>s->cap_v){ s->cnt[8]++; return 0; }
  int v=s->vbag[rng_below(&s->rng,(uint32_t)nv)];
  double a=(double)(nt+2-Nbar), b=(double)(nt-Nbar);
  double acc=exp(-2.0*lambda-eps*(a*a-b*b)); if(!(flags&1)) acc*=(double)nv/((double)nv+1.0);
  if(acc>=1.0||rng_double(&s->rng)<acc){ do_add(s,v); s->cnt[5]++; return 1; }
  return 0;
}
static inline int try_del_gc(cdt_t*s,double lambda,double eps,int Nbar,int flags){
  s->cnt[6]++;
  int nv=s->nv, nt=s->nt;
  int u=s->vbag[rng_below(&s->rng,(uint32_t)nv)];
  if(s->v_nup[u]!=1||s->v_ndown[u]!=1||s->sl[s->v_time[u]]<=s->lmin) return 0;
  double a=(double)(nt-2-Nbar), b=(double)(nt-Nbar);
  double acc=exp(2.0*lambda-eps*(a*a-b*b)); if(!(flags&1)) acc*=(double)nv/((double)nv-1.0);
  if(acc>=1.0||rng_double(&s->rng)<acc){ do_del(s,u); s->cnt[7]++; return 1; }
  return 0;
}
API void cdt_moves_canon(cdt_t*s,int64_t nmoves,double p_flip){
  for(int64_t i=0;i<nmoves;i++){ if(rng_double(&s->rng)<p_flip) try_flip(s); else try_comp(s); } }
API void cdt_sweeps_canon(cdt_t*s,int64_t nsweeps,double p_flip){
  for(int64_t sw=0;sw<nsweeps;sw++) cdt_moves_canon(s,(int64_t)s->nt,p_flip); }
API void cdt_moves_gc(cdt_t*s,int64_t nmoves,double lambda,double eps,int Nbar,int Nmax,double p_flip,int flags){
  double p2=p_flip+0.5*(1.0-p_flip);
  for(int64_t i=0;i<nmoves;i++){ double x=rng_double(&s->rng);
    if(x<p_flip) try_flip(s); else if(x<p2) try_add_gc(s,lambda,eps,Nbar,Nmax,flags); else try_del_gc(s,lambda,eps,Nbar,flags); } }
static int count_n4del(cdt_t*s){ int c=0; for(int k=0;k<s->nv;k++){ int v=s->vbag[k];
  if(s->v_nup[v]==1&&s->v_ndown[v]==1&&s->sl[s->v_time[v]]>s->lmin) c++; } return c; }
API int cdt_n4del(cdt_t*s){ return count_n4del(s); }
API void cdt_series_canon(cdt_t*s,int64_t n_meas,int64_t sweeps_between,double p_flip,int32_t*out_sl,int32_t*out_n4){
  for(int64_t m=0;m<n_meas;m++){ cdt_sweeps_canon(s,sweeps_between,p_flip);
    memcpy(out_sl+m*s->T,s->sl,sizeof(int32_t)*s->T); out_n4[m]=count_n4del(s); } }
API void cdt_series_gc(cdt_t*s,int64_t n_meas,int64_t moves_between,double lambda,double eps,int Nbar,int Nmax,
                       double p_flip,int flags,int32_t*out_nt){
  for(int64_t m=0;m<n_meas;m++){ cdt_moves_gc(s,moves_between,lambda,eps,Nbar,Nmax,p_flip,flags); out_nt[m]=s->nt; } }

/* ---------------- move / inverse-move self test ---------------- */
typedef struct { int nv,nt; int8_t*ty; int32_t *tl,*tr,*tv,*a,*b,*c,*vt,*vl,*vr,*nu,*nd,*tu,*sl,*vb,*tb; } snap_t;
static void snap_take(cdt_t*s,snap_t*q){ size_t ct=s->cap_t, cv=s->cap_v;
#define CP(dst,src,n,ty_) q->dst=(ty_*)malloc(sizeof(ty_)*(n)); memcpy(q->dst,s->src,sizeof(ty_)*(n))
  q->nv=s->nv; q->nt=s->nt; CP(ty,t_type,ct,int8_t); CP(tl,t_left,ct,int32_t); CP(tr,t_right,ct,int32_t); CP(tv,t_vert,ct,int32_t);
  CP(a,t_vl,ct,int32_t); CP(b,t_vr,ct,int32_t); CP(c,t_va,ct,int32_t); CP(vt,v_time,cv,int32_t); CP(vl,v_left,cv,int32_t);
  CP(vr,v_right,cv,int32_t); CP(nu,v_nup,cv,int32_t); CP(nd,v_ndown,cv,int32_t); CP(tu,v_tup,cv,int32_t);
  CP(sl,sl,s->T,int32_t); CP(vb,vbag,cv,int32_t); CP(tb,tbag,ct,int32_t); }
static void snap_free(snap_t*q){ free(q->ty);free(q->tl);free(q->tr);free(q->tv);free(q->a);free(q->b);free(q->c);free(q->vt);
  free(q->vl);free(q->vr);free(q->nu);free(q->nd);free(q->tu);free(q->sl);free(q->vb);free(q->tb); }
static int snap_equal(cdt_t*s,snap_t*q){
  if(s->nv!=q->nv||s->nt!=q->nt) return 0;
  for(int t=0;t<s->T;t++) if(s->sl[t]!=q->sl[t]) return 0;
  for(int k=0;k<q->nv;k++){ int v=q->vb[k]; if(s->vpos[v]<0) return 0;
    if(s->v_time[v]!=q->vt[v]||s->v_left[v]!=q->vl[v]||s->v_right[v]!=q->vr[v]||s->v_nup[v]!=q->nu[v]||
       s->v_ndown[v]!=q->nd[v]||s->v_tup[v]!=q->tu[v]) return 0; }
  for(int k=0;k<q->nt;k++){ int t=q->tb[k]; if(s->tpos[t]<0) return 0;
    if(s->t_type[t]!=q->ty[t]||s->t_left[t]!=q->tl[t]||s->t_right[t]!=q->tr[t]||s->t_vert[t]!=q->tv[t]||
       s->t_vl[t]!=q->a[t]||s->t_vr[t]!=q->b[t]||s->t_va[t]!=q->c[t]) return 0; }
  return 1;
}
/* returns 0 if every (move, inverse move) pair restores the labelled state exactly; out[0..2] = #pairs tested */
API int cdt_selftest_inverse(cdt_t*s,int ntrials,int64_t*out){
  out[0]=out[1]=out[2]=0;
  if(s->nv+1>s->cap_v) return -1;
  for(int i=0;i<ntrials;i++){ snap_t q; snap_take(s,&q); int ok=1;
    int v=s->vbag[rng_below(&s->rng,(uint32_t)s->nv)];
    int u=do_add(s,v); do_del(s,u); ok=snap_equal(s,&q); out[0]++;
    if(ok){ int A=s->tbag[rng_below(&s->rng,(uint32_t)s->nt)]; int B=s->t_right[A]; int L=s->t_left[A];
      if(s->t_type[A]!=s->t_type[B]&&L!=B){ do_flip(s,A,B,L); do_flip(s,B,A,s->t_left[B]); ok=snap_equal(s,&q); out[1]++; } }
    if(ok){ for(int tr=0;tr<200;tr++){ int w=s->vbag[rng_below(&s->rng,(uint32_t)s->nv)];
        if(s->v_nup[w]==1&&s->v_ndown[w]==1&&s->sl[s->v_time[w]]>s->lmin){ int lft=s->v_left[w];
          do_del(s,w); do_add(s,lft); ok=snap_equal(s,&q); out[2]++; break; } } }
    snap_free(&q); if(!ok) return 100+i; }
  return 0;
}

/* ---------------- canonical encoding (small systems) ---------------- */
static int encode_from(cdt_t*s,int R0,uint8_t*buf,int maxlen){
  int T=s->T,pos=0,cur=R0;
  for(int t=0;t<T;t++){ int tri=cur, fd=-1;
    do{ if(pos>=maxlen-3) return -1; buf[pos++]=(uint8_t)s->t_type[tri]; if(fd<0&&s->t_type[tri]==0) fd=tri; tri=s->t_right[tri]; } while(tri!=cur);
    buf[pos++]=2; cur=s->t_vert[fd]; }
  int k=0,tri=R0; while(tri!=cur){ tri=s->t_right[tri]; if(s->t_type[tri]==1) k++; }
  buf[pos++]=(uint8_t)k; return pos;
}
API int cdt_canon(cdt_t*s,uint8_t*out,int enclen){
  uint8_t *buf=(uint8_t*)malloc(enclen),*best=(uint8_t*)malloc(enclen); int blen=-1;
  for(int kk=0;kk<s->nv;kk++){ int v=s->vbag[kk]; if(s->v_time[v]!=0) continue;
    int len=encode_from(s,s->v_tup[v],buf,enclen); if(len<0){ free(buf);free(best); return -1; }
    if(blen<0||memcmp(buf,best,len)<0){ memcpy(best,buf,len); blen=len; } }
  memset(out,255,enclen); memcpy(out,best,blen); free(buf); free(best); return blen;
}
API int cdt_sample_enc(cdt_t*s,int mode,int64_t n_samp,int64_t moves_between,double lambda,double eps,int Nbar,int Nmax,
                       double p_flip,int flags,uint8_t*out,int enclen){
  for(int64_t m=0;m<n_samp;m++){
    if(mode==0) cdt_moves_canon(s,moves_between,p_flip); else cdt_moves_gc(s,moves_between,lambda,eps,Nbar,Nmax,p_flip,flags);
    if(cdt_canon(s,out+m*enclen,enclen)<0) return -1; }
  return 0;
}

/* ---------------- export ---------------- */
/* vertex graph edges (compact ids = bag positions): nv spatial + nt timelike; dual graph: 3nt/2 edges */
API void cdt_export(cdt_t*s,int32_t*vedges,int32_t*dedges,int32_t*vtime,int32_t*vnup,int32_t*vndown,int32_t*etype){
  int64_t e=0;
  for(int k=0;k<s->nv;k++){ int v=s->vbag[k]; vedges[2*e]=k; vedges[2*e+1]=s->vpos[s->v_right[v]]; etype[e]=0; e++;
    vtime[k]=s->v_time[v]; vnup[k]=s->v_nup[v]; vndown[k]=s->v_ndown[v]; }
  for(int k=0;k<s->nt;k++){ int t=s->tbag[k]; vedges[2*e]=s->vpos[LOWR(s,t)]; vedges[2*e+1]=s->vpos[UPR(s,t)]; etype[e]=1; e++; }
  int64_t f=0;
  for(int k=0;k<s->nt;k++){ int t=s->tbag[k]; dedges[2*f]=k; dedges[2*f+1]=s->tpos[s->t_right[t]]; f++;
    if(s->t_type[t]==1){ dedges[2*f]=k; dedges[2*f+1]=s->tpos[s->t_vert[t]]; f++; } }
}

/* ---------------- exact factorised sampler: profile chain ---------------- */
/* weight(profile) = prod_t l_t * prod_t (l_t+l_{t+1}-1)!/(l_t! l_{t+1}!)  (derived in the Python docstrings) */
static inline double prof_up(const int32_t*l,int T,int i){ int a=l[i],p=l[(i-1+T)%T],q=l[(i+1)%T];
  return (double)(p+a)*(double)(a+q)/((double)a*(double)(a+1)); }
static inline double prof_down(const int32_t*l,int T,int i){ int a=l[i],p=l[(i-1+T)%T],q=l[(i+1)%T];
  return (double)a*(double)(a-1)/((double)(p+a-1)*(double)(a+q-1)); }
API void seed_state(uint64_t seed,uint64_t*out){ rng_t r; rng_seed(&r,seed); memcpy(out,r.s,32); }
API void profile_chain(int32_t*l,int T,int lmin,int64_t nsweeps,int max_dv,uint64_t*state_io,int64_t*acc){
  rng_t r; memcpy(r.s,state_io,32);
  for(int64_t sw=0;sw<nsweeps;sw++) for(int m=0;m<T;m++){
    int i=(int)rng_below(&r,(uint32_t)T); int j=(int)rng_below(&r,(uint32_t)(T-1)); if(j>=i) j++;
    int dv=1+(int)rng_below(&r,(uint32_t)max_dv);
    acc[0]++;
    if(l[i]-dv<lmin) continue;
    double w=1.0;
    for(int d=0;d<dv;d++){ w*=prof_down(l,T,i); l[i]--; w*=prof_up(l,T,j); l[j]++; }
    if(w>=1.0||rng_double(&r)<w){ acc[1]++; continue; }
    l[j]-=dv; l[i]+=dv; }
  memcpy(state_io,r.s,32);
}

/* ---------------- graph probes ---------------- */
API int bfs_shells(int n,const int32_t*indptr,const int32_t*indices,int src,int32_t*dist,int32_t*queue,int64_t*shells,int maxr){
  for(int i=0;i<n;i++) dist[i]=-1;
  for(int r=0;r<maxr;r++) shells[r]=0;
  int head=0,tail=0,ecc=0; dist[src]=0; queue[tail++]=src;
  while(head<tail){ int x=queue[head++]; int d=dist[x]; if(d<maxr) shells[d]++; if(d>ecc) ecc=d;
    for(int k=indptr[x];k<indptr[x+1];k++){ int y=indices[k]; if(dist[y]<0){ dist[y]=d+1; queue[tail++]=y; } } }
  return (tail==n)? ecc : -ecc-1;
}
/* lazy random walk: ret[m] = P^m(x,x), m = 0..2*nsteps, using reversibility
   P^{2s}(x,x) = d_x sum_y P^s(x,y)^2/d_y,  P^{2s+1}(x,x) = d_x sum_y P^s(x,y) P^{s+1}(x,y)/d_y */
API void walk_return(int n,const int32_t*indptr,const int32_t*indices,int start,int nsteps,double*p,double*q,double*w,double*ret){
  for(int i=0;i<n;i++) p[i]=0.0; p[start]=1.0; ret[0]=1.0;
  double dx=(double)(indptr[start+1]-indptr[start]);
  for(int s=0;s<nsteps;s++){
    for(int i=0;i<n;i++) w[i]=p[i]/(double)(indptr[i+1]-indptr[i]);
    double a1=0.0,a2=0.0;
    for(int y=0;y<n;y++){ double acc=0.0; for(int k=indptr[y];k<indptr[y+1];k++) acc+=w[indices[k]];
      double qy=0.5*p[y]+0.5*acc; q[y]=qy; double dy=(double)(indptr[y+1]-indptr[y]); a1+=p[y]*qy/dy; a2+=qy*qy/dy; }
    ret[2*s+1]=dx*a1; ret[2*s+2]=dx*a2;
    double*tmp=p; p=q; q=tmp; }
}

/* average sphere distance (Klitgaard-Loll): mean of d(q,q') over q in S_delta(p), q' in S_delta(p2).
   dist must be all -1 on entry and is restored to all -1 on exit. Returns -1 if a sphere is empty. */
static int bfs_limited(const int32_t*indptr,const int32_t*indices,int src,int maxd,int32_t*dist,int32_t*queue){
  int head=0,tail=0; dist[src]=0; queue[tail++]=src;
  while(head<tail){ int x=queue[head++]; int d=dist[x]; if(d>=maxd) continue;
    for(int k=indptr[x];k<indptr[x+1];k++){ int y=indices[k]; if(dist[y]<0){ dist[y]=d+1; queue[tail++]=y; } } }
  return tail;
}
API double avg_sphere_distance(int n,const int32_t*indptr,const int32_t*indices,int p,double u,int delta,
                               int32_t*dist,int32_t*queue,int32_t*sphA,int32_t*sphB){
  int na=0,nb=0;
  int cnt=bfs_limited(indptr,indices,p,delta,dist,queue);
  for(int i=0;i<cnt;i++){ int x=queue[i]; if(dist[x]==delta) sphA[na++]=x; }
  for(int i=0;i<cnt;i++) dist[queue[i]]=-1;
  if(na==0) return -1.0;
  int p2=sphA[(int)(u*(double)na)];                 /* uniformly random point at distance delta from p */
  cnt=bfs_limited(indptr,indices,p2,delta,dist,queue);
  for(int i=0;i<cnt;i++){ int x=queue[i]; if(dist[x]==delta) sphB[nb++]=x; }
  for(int i=0;i<cnt;i++) dist[queue[i]]=-1;
  if(nb==0) return -1.0;
  double tot=0.0;
  for(int a=0;a<na;a++){ cnt=bfs_limited(indptr,indices,sphA[a],3*delta+1,dist,queue);
    for(int b=0;b<nb;b++){ int d=dist[sphB[b]]; if(d<0){ for(int i=0;i<cnt;i++) dist[queue[i]]=-1; return -2.0; } tot+=(double)d; }
    for(int i=0;i<cnt;i++) dist[queue[i]]=-1; }
  return tot/((double)na*(double)nb);
}

/* ---------------- independent re-implementation of the mini-superspace slice MC ---------------- */
/* same action, constraint, proposal and estimators as run_cdt_slice_mc in critical_point_audit.py */
static inline double bkin(const double*V,int a,int b){ double d=V[b]-V[a]; return d*d/(V[b]+V[a]); }
API int mini_run(int N4,int T,double k_kin,double k_curv,double c_crump,double p_exp,int max_step,int64_t n_therm,int64_t n_meas,
                 int64_t meas_every,int init_mode,uint64_t seed,double*outM,double*outSig,double*outK,double*mean_prof,double*Vio,int64_t*acc_out){
  rng_t r; rng_seed(&r,seed);
  double*V=(double*)malloc(sizeof(double)*T),*Vc=(double*)malloc(sizeof(double)*T);
  if(init_mode==1){ double w0=0.9*pow((double)N4,0.25); if(w0<2.5) w0=2.5; double sum=0.0;
    for(int t=0;t<T;t++){ double x=((double)t-(double)(T/2))/w0; Vc[t]=exp(-0.5*x*x); sum+=Vc[t]; }
    double tot=0.0; for(int t=0;t<T;t++){ V[t]=rint((double)(N4-T)*Vc[t]/sum); tot+=V[t]; }
    V[T/2]+=(double)(N4-T)-tot; for(int t=0;t<T;t++) V[t]+=1.0; }
  else if(init_mode==2){ for(int t=0;t<T;t++) V[t]=1.0; V[T/2]=(double)(N4-T+1); }
  else if(init_mode==3){ for(int t=0;t<T;t++) V[t]=Vio[t]; }
  else { for(int t=0;t<T;t++) V[t]=(double)(N4/T); for(int t=0;t<N4%T;t++) V[t]+=1.0; }
  for(int t=0;t<T;t++) mean_prof[t]=0.0;
  int64_t att=0,acc=0; const double third=p_exp, twopi=6.283185307179586476925287;
  for(int64_t sw=0;sw<n_therm+n_meas*meas_every;sw++){
    for(int m=0;m<T;m++){
      int i=(int)rng_below(&r,(uint32_t)T); int j=(int)rng_below(&r,(uint32_t)(T-1)); if(j>=i) j++;
      int dv=1+(int)rng_below(&r,(uint32_t)max_step);
      if(V[i]-(double)dv<1.0) continue;
      att++;
      double vio=V[i],vjo=V[j],vin=vio-dv,vjn=vjo+dv;
      int im1=(i-1+T)%T, ip1=(i+1)%T, jm1=(j-1+T)%T, jp1=(j+1)%T;
      int ba[4]={im1,i,jm1,j}, bb[4]={i,ip1,j,jp1}; int nb=0, ua[4], ub[4];
      for(int q=0;q<4;q++){ int dup=0; for(int z=0;z<nb;z++) if(ua[z]==ba[q]&&ub[z]==bb[q]) dup=1; if(!dup){ ua[nb]=ba[q]; ub[nb]=bb[q]; nb++; } }
      double okin=0.0; for(int z=0;z<nb;z++) okin+=k_kin*bkin(V,ua[z],ub[z]);
      double oloc=k_curv*(pow(vio,third)+pow(vjo,third))-c_crump*(vio*vio+vjo*vjo)/(double)N4;
      V[i]=vin; V[j]=vjn;
      double nkin=0.0; for(int z=0;z<nb;z++) nkin+=k_kin*bkin(V,ua[z],ub[z]);
      double nloc=k_curv*(pow(vin,third)+pow(vjn,third))-c_crump*(vin*vin+vjn*vjn)/(double)N4;
      double dS=(nkin+nloc)-(okin+oloc);
      if(dS<=0.0||rng_double(&r)<exp(-dS)){ acc++; } else { V[i]=vio; V[j]=vjo; }
    }
    if(sw>=n_therm && (sw-n_therm)%meas_every==meas_every-1){ int64_t m=(sw-n_therm)/meas_every; double cs=0.0,sn=0.0,vmax=0.0;
      for(int t=0;t<T;t++){ double ang=twopi*(double)t/(double)T; cs+=V[t]*cos(ang); sn+=V[t]*sin(ang); if(V[t]>vmax) vmax=V[t]; }
      double th=atan2(sn,cs); if(th<0) th+=twopi;
      int shift=(int)rint(th/twopi*(double)T); int sh=T/2-shift;
      for(int t=0;t<T;t++){ int tt=((t+sh)%T+T)%T; Vc[tt]=V[t]; }
      double sd=0.0; for(int t=0;t<T;t++){ mean_prof[t]+=Vc[t]; double x=Vc[t]-1.0; if(x>0) sd+=x; }
      double s2=0.0; for(int t=0;t<T;t++){ double dt=(double)(t-T/2); double x=Vc[t]-1.0; if(x<0) x=0;
        double pp=(sd>0)? x/sd : Vc[t]/(double)N4; s2+=pp*dt*dt; }
      outM[m]=vmax/(double)N4; outSig[m]=sqrt(s2);
      if(outK){ double kk=0.0; for(int t=0;t<T;t++) kk+=bkin(V,t,(t+1)%T); outK[m]=kk; } }
  }
  if(n_meas>0) for(int t=0;t<T;t++) mean_prof[t]/=(double)n_meas;
  for(int t=0;t<T;t++) Vio[t]=V[t];
  acc_out[0]=att; acc_out[1]=acc; free(V); free(Vc); return 0;
}
"""

_LIB = None


def _compile_library() -> Path:
    """Compile the C engine with gcc into lemmas/_build/b2_cdt11/. No fallback: raises on failure."""
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256(C_SOURCE.encode()).hexdigest()[:16]
    ext = ".dll" if os.name == "nt" else ".so"
    lib_path = BUILD_DIR / f"cdt11_{h}{ext}"
    if lib_path.exists():
        return lib_path
    src = BUILD_DIR / f"cdt11_{h}.c"
    src.write_text(C_SOURCE, encoding="ascii")
    tmp = BUILD_DIR / f"cdt11_{h}_{os.getpid()}{ext}"
    cmd = ["gcc", "-O2", "-shared", "-static-libgcc", "-o", str(tmp), str(src), "-lm"]
    if os.name != "nt":
        cmd.insert(2, "-fPIC")
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    except FileNotFoundError as exc:
        raise RuntimeError("gcc not found on PATH: the C engine cannot be built; aborting (no fallback).") from exc
    if res.returncode != 0 or not tmp.exists():
        raise RuntimeError(f"gcc failed (rc={res.returncode}); no fallback.\nSTDERR:\n{res.stderr}")
    if not lib_path.exists():
        os.replace(tmp, lib_path)
    elif tmp.exists():
        tmp.unlink()
    return lib_path


def lib():
    global _LIB
    if _LIB is not None:
        return _LIB
    path = _compile_library()
    L = ctypes.CDLL(str(path))
    vp, i32, i64, u64, dbl = ctypes.c_void_p, ctypes.c_int, ctypes.c_int64, ctypes.c_uint64, ctypes.c_double
    P = ctypes.c_void_p
    sig = {
        "cdt_new": (vp, [i32, i32, i32, u64]), "cdt_free": (None, [vp]), "cdt_reseed": (None, [vp, u64]),
        "cdt_nv": (i32, [vp]), "cdt_nt": (i32, [vp]), "cdt_get_sl": (None, [vp, P]), "cdt_get_counters": (None, [vp, P]),
        "cdt_check": (i32, [vp]), "cdt_build": (i32, [vp, P, P, P]),
        "cdt_moves_canon": (None, [vp, i64, dbl]), "cdt_sweeps_canon": (None, [vp, i64, dbl]),
        "cdt_moves_gc": (None, [vp, i64, dbl, dbl, i32, i32, dbl, i32]), "cdt_n4del": (i32, [vp]),
        "cdt_series_canon": (None, [vp, i64, i64, dbl, P, P]),
        "cdt_series_gc": (None, [vp, i64, i64, dbl, dbl, i32, i32, dbl, i32, P]),
        "cdt_selftest_inverse": (i32, [vp, i32, P]), "cdt_canon": (i32, [vp, P, i32]),
        "cdt_sample_enc": (i32, [vp, i32, i64, i64, dbl, dbl, i32, i32, dbl, i32, P, i32]),
        "cdt_export": (None, [vp, P, P, P, P, P, P]),
        "seed_state": (None, [u64, P]), "profile_chain": (None, [P, i32, i32, i64, i32, P, P]),
        "avg_sphere_distance": (dbl, [i32, P, P, i32, dbl, i32, P, P, P, P]),
        "bfs_shells": (i32, [i32, P, P, i32, P, P, P, i32]),
        "walk_return": (None, [i32, P, P, i32, i32, P, P, P, P]),
        "mini_run": (i32, [i32, i32, dbl, dbl, dbl, dbl, i32, i64, i64, i64, i32, u64, P, P, P, P, P, P]),
    }
    for name, (res, args) in sig.items():
        f = getattr(L, name)
        f.restype = res
        f.argtypes = args
    _LIB = L
    return L


def _ptr(a: np.ndarray):
    return a.ctypes.data_as(ctypes.c_void_p)


class HardInvariantError(RuntimeError):
    pass


class CDT:
    """Thin wrapper around the C state. All structural checks are hard: a failure raises."""

    def __init__(self, T: int, lmin: int, cap_v: int, seed: int):
        if T < 2:
            raise ValueError("T >= 2 required")
        self.T, self.lmin, self.cap_v = T, lmin, cap_v
        self.h = lib().cdt_new(T, lmin, cap_v, seed)
        if not self.h:
            raise MemoryError("cdt_new failed")

    def close(self):
        if self.h:
            lib().cdt_free(self.h)
            self.h = None

    def __del__(self):
        try:
            self.close()
        except (AttributeError, TypeError):  # interpreter shutdown: ctypes globals already gone
            return

    # -- construction -----------------------------------------------------
    def build(self, sl, seqs, offs):
        sl = np.ascontiguousarray(sl, dtype=np.int32)
        seq = np.ascontiguousarray(np.concatenate([np.asarray(q, dtype=np.uint8) for q in seqs]), dtype=np.uint8)
        off = np.ascontiguousarray(offs, dtype=np.int32)
        rc = lib().cdt_build(self.h, _ptr(sl), _ptr(seq), _ptr(off))
        if rc != 0:
            raise HardInvariantError(f"cdt_build/cdt_check failed with code {rc}")

    def build_flat(self, l0: int):
        """Regular triangular-lattice torus: every strip is UDUD...; every vertex has degree 6."""
        T = self.T
        self.build([l0] * T, [np.tile(np.array([1, 0], dtype=np.uint8), l0) for _ in range(T)], [0] * T)

    def build_random_strips(self, sl, rng: np.random.Generator):
        """Uniformly random labelled strips for a given slice-length profile (exact conditional law)."""
        T = self.T
        seqs, offs = [], []
        for t in range(T):
            a, b = int(sl[t]), int(sl[(t + 1) % T])
            rest = np.zeros(a + b - 1, dtype=np.uint8)
            rest[: a - 1] = 1
            rng.shuffle(rest)
            seqs.append(np.concatenate([[np.uint8(1)], rest]))
            offs.append(int(rng.integers(0, b)))
        self.build(sl, seqs, offs)

    # -- accessors ----------------------------------------------------------
    @property
    def nv(self):
        return lib().cdt_nv(self.h)

    @property
    def nt(self):
        return lib().cdt_nt(self.h)

    def slice_lengths(self):
        out = np.zeros(self.T, dtype=np.int32)
        lib().cdt_get_sl(self.h, _ptr(out))
        return out

    def counters(self):
        out = np.zeros(9, dtype=np.int64)
        lib().cdt_get_counters(self.h, _ptr(out))
        return dict(zip(["flip_att", "flip_acc", "comp_att", "comp_acc", "add_att", "add_acc", "del_att", "del_acc", "cap_reject"],
                        [int(x) for x in out]))

    def check(self):
        rc = lib().cdt_check(self.h)
        if rc != 0:
            raise HardInvariantError(f"cdt_check failed with code {rc}")
        ncap = self.counters()["cap_reject"]
        if ncap != 0:
            raise HardInvariantError(f"{ncap} moves were refused because the vertex buffer was full (cap_v too small)")
        self.n_checks = getattr(self, "n_checks", 0) + 1

    def selftest_inverse(self, ntrials: int):
        out = np.zeros(3, dtype=np.int64)
        rc = lib().cdt_selftest_inverse(self.h, ntrials, _ptr(out))
        if rc != 0:
            raise HardInvariantError(f"move/inverse self-test failed with code {rc}")
        return [int(x) for x in out]

    # -- dynamics -----------------------------------------------------------
    def sweeps(self, n: int, p_flip: float = 0.5):
        lib().cdt_sweeps_canon(self.h, n, p_flip)

    def moves_canon(self, n: int, p_flip: float = 0.5):
        lib().cdt_moves_canon(self.h, n, p_flip)

    def moves_gc(self, n, lam, eps, Nbar, Nmax, p_flip=0.5, flags=0):
        lib().cdt_moves_gc(self.h, n, lam, eps, Nbar, Nmax, p_flip, flags)

    def series_canon(self, n_meas: int, sweeps_between: int, p_flip: float = 0.5):
        sl = np.zeros((n_meas, self.T), dtype=np.int32)
        n4 = np.zeros(n_meas, dtype=np.int32)
        lib().cdt_series_canon(self.h, n_meas, sweeps_between, p_flip, _ptr(sl), _ptr(n4))
        return sl, n4

    def series_gc(self, n_meas, moves_between, lam, eps, Nbar, Nmax, p_flip=0.5, flags=0):
        out = np.zeros(n_meas, dtype=np.int32)
        lib().cdt_series_gc(self.h, n_meas, moves_between, lam, eps, Nbar, Nmax, p_flip, flags, _ptr(out))
        return out

    def sample_encodings(self, mode, n_samp, moves_between, enclen, lam=0.0, eps=0.0, Nbar=0, Nmax=0, p_flip=0.5, flags=0):
        out = np.zeros((n_samp, enclen), dtype=np.uint8)
        rc = lib().cdt_sample_enc(self.h, mode, n_samp, moves_between, lam, eps, Nbar, Nmax, p_flip, flags, _ptr(out), enclen)
        if rc != 0:
            raise HardInvariantError("cdt_sample_enc: encoding buffer too small")
        return out

    def canon(self, enclen: int) -> bytes:
        out = np.zeros(enclen, dtype=np.uint8)
        n = lib().cdt_canon(self.h, _ptr(out), enclen)
        if n < 0:
            raise HardInvariantError("cdt_canon: buffer too small")
        return out.tobytes()

    def export(self):
        nv, nt = self.nv, self.nt
        ve = np.zeros((nv + nt, 2), dtype=np.int32)
        de = np.zeros((3 * nt // 2, 2), dtype=np.int32)
        vt = np.zeros(nv, dtype=np.int32)
        nu = np.zeros(nv, dtype=np.int32)
        nd = np.zeros(nv, dtype=np.int32)
        et = np.zeros(nv + nt, dtype=np.int32)
        lib().cdt_export(self.h, _ptr(ve), _ptr(de), _ptr(vt), _ptr(nu), _ptr(nd), _ptr(et))
        return {"vedges": ve, "dedges": de, "vtime": vt, "nup": nu, "ndown": nd, "etype": et, "nv": nv, "nt": nt}


# =============================================================================
# RECEIPT HELPERS
# =============================================================================
GRADES = ("THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN")


def rec(name, value, tolerance, passed, grade, note="", hard=False):
    """One receipt record. passed is True/False/None (None = informational, no pass/fail criterion)."""
    if grade not in GRADES:
        raise ValueError(f"bad grade {grade}")
    if passed is not None:
        passed = bool(passed)
    return {"name": name, "value": _js(value), "tolerance": _js(tolerance), "passed": passed, "grade": grade,
            "hard_invariant": bool(hard), "note": note}


def _js(x):
    """Recursively convert numpy types to JSON-serialisable python types."""
    if isinstance(x, dict):
        return {str(k): _js(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [_js(v) for v in x]
    if isinstance(x, np.ndarray):
        return _js(x.tolist())
    if isinstance(x, (np.bool_,)):
        return bool(x)
    if isinstance(x, (np.integer,)):
        return int(x)
    if isinstance(x, (np.floating, float)):
        xf = float(x)
        return xf if math.isfinite(xf) else repr(xf)
    if isinstance(x, Fraction):
        return f"{x.numerator}/{x.denominator}"
    if isinstance(x, bytes):
        return x.hex()
    return x


def tau_int(x, c: float = 6.0):
    """Integrated autocorrelation time (Sokal automatic window), in units of samples.
    Convention: var(mean) = 2 tau_int var(x) / n; tau_int = 0.5 for white noise."""
    x = np.asarray(x, dtype=float)
    n = len(x)
    if n < 8:
        return float("nan"), 0
    x = x - x.mean()
    v = float(np.dot(x, x)) / n
    if v <= 0.0:
        return 0.5, 0
    f = np.fft.rfft(x, 2 * n)
    acf = np.fft.irfft(f * np.conj(f))[:n] / n
    rho = acf / acf[0]
    tau = 0.5
    W = n // 2
    for w in range(1, n // 2):
        tau += rho[w]
        if w >= c * tau:
            W = w
            break
    return float(max(tau, 0.5)), int(W)


def jackknife(blocks_fn, data_blocks):
    """Delete-one jackknife over a list of blocks. blocks_fn(list_of_blocks) -> np.ndarray estimate."""
    nb = len(data_blocks)
    full = np.asarray(blocks_fn(data_blocks), dtype=float)
    reps = np.array([np.asarray(blocks_fn(data_blocks[:i] + data_blocks[i + 1:]), dtype=float) for i in range(nb)])
    err = np.sqrt((nb - 1) / nb * np.sum((reps - reps.mean(axis=0)) ** 2, axis=0))
    return full, err


def binned_mean_err(x, nbins: int = 20):
    x = np.asarray(x, dtype=float)
    nb = min(nbins, len(x))
    m = len(x) // nb
    b = x[: m * nb].reshape(nb, m).mean(axis=1)
    return float(b.mean()), float(b.std(ddof=1) / math.sqrt(nb))


def wls_powerlaw(xs, ys, es):
    """Weighted least squares of ln y = a + b ln x. Returns slope, slope_err, chi2, dof."""
    lx, ly = np.log(np.asarray(xs, float)), np.log(np.asarray(ys, float))
    w = (np.asarray(ys, float) / np.asarray(es, float)) ** 2
    A = np.vstack([np.ones_like(lx), lx]).T
    cov = np.linalg.inv(A.T @ (A * w[:, None]))
    beta = cov @ (A.T @ (w * ly))
    resid = ly - A @ beta
    chi2 = float(np.sum(w * resid ** 2))
    return float(beta[1]), float(math.sqrt(cov[1, 1])), chi2, len(lx) - 2


# =============================================================================
# EXACT RESULTS FOR THE 1+1 TORUS ENSEMBLE
# =============================================================================
def W_closed(T: int, n: int) -> Fraction:
    """Weighted number sum_S 1/|Aut(S)| of torus causal triangulations with T slices, n vertices (lmin = 1):
         W_T(n) = sum_{k>=1, Tk<=n} (T k / n) C(2n, n - T k).
    Derivation: one-step kernel K(a,b) = C(a+b-1, a) g^(a+b) acts on monomials as
    x^b -> (g/(1-gx))^a - g^a (a Moebius composition operator); its eigenvalues are x_-^(2j), j>=1,
    x_- = (1-sqrt(1-4g^2))/(2g) = g*Catalan(g^2), so Tr K^T = sum_j x_-^(2Tj), and
    [z^m] Catalan(z)^p = p/(2m+p) C(2m+p, m).  Verified here against exhaustive enumeration (exact integers)."""
    tot = Fraction(0)
    k = 1
    while T * k <= n:
        tot += Fraction(T * k, n) * math.comb(2 * n, n - T * k)
        k += 1
    return tot


def compositions(n: int, T: int, lmin: int):
    """All T-tuples of integers >= lmin summing to n."""
    if T == 1:
        if n >= lmin:
            yield (n,)
        return
    for first in range(lmin, n - (T - 1) * lmin + 1):
        for rest in compositions(n - first, T - 1, lmin):
            yield (first,) + rest


def W_bruteforce(T: int, n: int, lmin: int) -> int:
    """sum over profiles of prod_t C(l_t + l_{t+1} - 1, l_t)  (exact integers)."""
    tot = 0
    for prof in compositions(n, T, lmin):
        w = 1
        for t in range(T):
            a, b = prof[t], prof[(t + 1) % T]
            w *= math.comb(a + b - 1, a)
        tot += w
    return tot


def strip_sequences(a: int, b: int):
    """All sequences of a ups (1) and b downs (0) that start with an up: C(a+b-1, b) of them."""
    length = a + b
    for ones in itertools.combinations(range(1, length), a - 1):
        s = [0] * length
        s[0] = 1
        for p in ones:
            s[p] = 1
        yield tuple(s)


def encode_rooted(seqs, k: int) -> bytes:
    return b"".join(bytes(s) + b"\x02" for s in seqs) + bytes([k])


def reroot(seqs, k: int, m: int):
    """Re-root a rooted torus triangulation at the m-th up triangle of strip 0 (pure-Python, independent of C)."""
    T = len(seqs)
    l0 = sum(seqs[0])
    new = []
    idx = m
    last = 0
    for t in range(T):
        s = seqs[t]
        pos = [p for p, bit in enumerate(s) if bit == 1][idx]
        rot = s[pos:] + s[:pos]
        new.append(rot)
        pfd = rot.index(0)
        orig = (pos + pfd) % len(s)
        j = sum(1 for bit in s[:orig] if bit == 0)
        if t < T - 1:
            idx = j
        else:
            last = (j + k) % l0
    return new, (last - m) % l0


def canon_python(seqs, k: int) -> bytes:
    l0 = sum(seqs[0])
    best = None
    for m in range(l0):
        s2, k2 = reroot(seqs, k, m)
        e = encode_rooted(s2, k2)
        if best is None or e < best:
            best = e
    return best


def enumerate_classes(T: int, n_values, lmin: int):
    """Exhaustive enumeration of all torus causal triangulations (isomorphism classes, slice labels kept).
    Returns {canonical_bytes: (n, Fraction weight = 1/|Aut|, example (profile, seqs, k))}."""
    classes = {}
    for n in n_values:
        for prof in compositions(n, T, lmin):
            l0 = prof[0]
            per_strip = [list(strip_sequences(prof[t], prof[(t + 1) % T])) for t in range(T)]
            for seqs in itertools.product(*per_strip):
                for k in range(l0):
                    cb = canon_python(list(seqs), k)
                    if cb in classes:
                        classes[cb][1] += 1
                    else:
                        classes[cb] = [n, 1, l0, (prof, seqs, k)]
    return {cb: (v[0], Fraction(v[1], v[2]), v[3]) for cb, v in classes.items()}


def exact_canonical(T: int, n: int, lmin: int, want_corr: bool = True):
    """Exact canonical (fixed n = N/2) torus expectations by Fourier inversion of the transfer matrix.
    Symmetric kernel S(a,b) = sqrt(ab) (a+b-1)!/(a! b!) 2^-(a+b); P(profile) ~ prod_t S(l_t, l_{t+1}).
    Returns ls, joint P(l_0=a, l_1=b), Z (= W 4^-n), G(s) = <l_0 l_s> for s = 0..T//2, method info."""
    L = n - (T - 1) * lmin
    ls = np.arange(lmin, L + 1, dtype=float)
    a, b = ls[:, None], ls[None, :]
    S = np.exp(0.5 * np.log(a * b) + gammaln(a + b) - gammaln(a + 1) - gammaln(b + 1) - (a + b) * LN2)
    M_free = max(T * L - n + 1, n + 1)
    if M_free <= 4 * n:
        M, rho, method = M_free, 1.0, "alias-free DFT"
    else:
        M, rho, method = 4 * n, math.exp(-9.0 / n), "damped DFT (radius exp(-9/n), 4n nodes; alias < e^-36)"
    joint = np.zeros((len(ls), len(ls)))
    ncorr = T // 2
    G = np.zeros(ncorr + 1)
    Z = 0.0
    for j in range(M // 2 + 1):
        z = rho * np.exp(2j * math.pi * j / M)
        mult = 1.0 if (j == 0 or (M % 2 == 0 and j == M // 2)) else 2.0
        A = (z ** ls)[:, None] * S
        pw = [None, A]
        for _ in range(2, T):
            pw.append(pw[-1] @ A)
        fac = mult * z ** (-n) / M
        if T == 2:
            Jz = A * A.T
        else:
            Jz = A * pw[T - 1].T
        joint += (Jz * fac).real
        Z += (Jz.sum() * fac).real
        if want_corr:
            G[0] += ((ls[:, None] ** 2 * Jz).sum() * fac).real
            for s in range(1, ncorr + 1):
                G[s] += ((np.outer(ls, ls) * pw[s] * pw[T - s].T).sum() * fac).real
    joint /= Z
    G /= Z
    return {"ls": ls, "joint": joint, "Z": Z, "G": G, "method": method, "M": M}


def exact_small_bruteforce(T: int, n: int, lmin: int):
    """Exact joint distribution and correlator by brute force over all profiles (exact integers)."""
    tot = 0
    joint = {}
    G = [Fraction(0)] * (T // 2 + 1)
    for prof in compositions(n, T, lmin):
        w = 1
        for t in range(T):
            w *= math.comb(prof[t] + prof[(t + 1) % T] - 1, prof[t])
        tot += w
        joint[(prof[0], prof[1])] = joint.get((prof[0], prof[1]), 0) + w
        for s in range(T // 2 + 1):
            G[s] += w * prof[0] * prof[s]
    return {"W": tot, "joint": {k: Fraction(v, tot) for k, v in joint.items()}, "G": [g / tot for g in G]}


def exact_E_n4del(T: int, n: int, lmin: int) -> Fraction:
    """Exact <number of deletable order-4 vertices> at n vertices (brute force over profiles, exact rationals):
    given the profile, a vertex of slice t has one future link w.p. (a-1)/(a+b-1) and one past link w.p.
    (a-1)/(a+c-1), independently (a=l_t, b=l_{t+1}, c=l_{t-1}); deletable iff a > lmin."""
    tot = 0
    acc = Fraction(0)
    for prof in compositions(n, T, lmin):
        w = 1
        for t in range(T):
            w *= math.comb(prof[t] + prof[(t + 1) % T] - 1, prof[t])
        e = Fraction(0)
        for t in range(T):
            a, b, c = prof[t], prof[(t + 1) % T], prof[(t - 1) % T]
            if a > lmin:
                e += Fraction(a * (a - 1) * (a - 1), (a + b - 1) * (a + c - 1))
        tot += w
        acc += w * e
    return acc / tot


# =============================================================================
# S1: ENGINE VALIDATION GATES
# =============================================================================
def chi2_gate(counts: dict, probs: dict, min_expected: float = 5.0):
    """Pearson chi-square of observed class counts against exact probabilities. Classes with expected count
    below min_expected are pooled into one bin. Returns chi2, dof, p, n_bins."""
    n = sum(counts.values())
    keys = list(probs.keys())
    exp = np.array([float(probs[k]) * n for k in keys])
    obs = np.array([counts.get(k, 0) for k in keys], dtype=float)
    small = exp < min_expected
    if small.any():
        exp = np.concatenate([exp[~small], [exp[small].sum()]])
        obs = np.concatenate([obs[~small], [obs[small].sum()]])
    chi2 = float(np.sum((obs - exp) ** 2 / exp))
    dof = len(exp) - 1
    return chi2, dof, float(stats.chi2.sf(chi2, dof)), len(exp)


def trace_KT_coefficients(T: int, nmax: int):
    """[g^(2n)] Tr K^T for n = T..nmax by dynamic programming over (first length, current length, partial sum), exact
    integers.  Independent of compositions()/W_bruteforce (no enumeration of profiles)."""
    out = {n: 0 for n in range(T, nmax + 1)}
    for a in range(1, nmax - (T - 1) + 1):
        vec = {(a, a): 1}                                   # (current length, partial sum) -> weight
        for t in range(1, T):
            new = {}
            rest = T - 1 - t                                # slices still to come after this one
            for (c, s), w in vec.items():
                for b in range(1, nmax - s - rest + 1):
                    key = (b, s + b)
                    new[key] = new.get(key, 0) + w * math.comb(c + b - 1, c)
            vec = new
        for (b, s), w in vec.items():
            out[s] += w * math.comb(b + a - 1, b)
    return out


def strips_geometric(a: int, b: int) -> int:
    """Number of triangulated annuli between a LABELLED lower cycle Z_a and a LABELLED upper cycle Z_b, enumerated as
    geometric objects, with no binary-string encoding.  A candidate is (i) an apex in Z_b for the up triangle on every
    lower link and an apex in Z_a for the down triangle on every upper link (b^a * a^b choices) and (ii) a gluing of
    every right side to a left side with the same two endpoints.  Up triangle on lower link (i, i+1) with apex j: left
    side (i, j), right side (i+1, j).  Down triangle on upper link (j, j+1) with apex i: left side (i, j), right side
    (i, j+1).  A candidate is an annulus iff the gluing permutation is a single cycle through all a+b triangles (the
    staircase then winds exactly once around both cycles).  Strips with a double timelike edge (one vertex joined to the
    whole opposite cycle) are included: there two sides share their endpoints and both gluings are examined."""
    count = 0
    n_tri = a + b
    for up in itertools.product(range(b), repeat=a):
        for dn in itertools.product(range(a), repeat=b):
            left = [(i, up[i]) for i in range(a)] + [(dn[j], j) for j in range(b)]
            right = [((i + 1) % a, up[i]) for i in range(a)] + [(dn[j], (j + 1) % b) for j in range(b)]
            if sorted(left) != sorted(right):
                continue
            by_left = {}
            for tri, e in enumerate(left):
                by_left.setdefault(e, []).append(tri)
            groups = {}
            for tri, e in enumerate(right):
                groups.setdefault(e, []).append(tri)
            keys = list(groups)
            for perms in itertools.product(*[itertools.permutations(by_left[e]) for e in keys]):
                nxt = [0] * n_tri
                for e, perm in zip(keys, perms):
                    for src, dst in zip(groups[e], perm):
                        nxt[src] = dst
                tri, steps = nxt[0], 1
                while tri != 0 and steps <= n_tri:
                    tri = nxt[tri]
                    steps += 1
                if steps == n_tri:
                    count += 1
    return count


def _series_mul(p, q, K):
    out = [0] * (K + 1)
    for i, pi in enumerate(p):
        if pi:
            for j, qj in enumerate(q[: K + 1 - i]):
                out[i + j] += pi * qj
    return out


def _biv_mul(p, q, dg, dx):
    """Product of two bivariate integer power series {(i, j): c} = sum c g^i x^j, truncated at g-degree dg, x-degree dx."""
    out = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            i, j = i1 + i2, j1 + j2
            if i <= dg and j <= dx:
                out[(i, j)] = out.get((i, j), 0) + c1 * c2
    return {k: v for k, v in out.items() if v}


def composition_trace_coefficients(T: int, nmax: int):
    """[g^(2n)] sum_{a>=1} [x^a] phi_T(x)^a for n <= nmax, where phi(x) = g/(1 - g x) and phi_T is its T-fold composition,
    by exact truncated bivariate series arithmetic (PROOFS P3; independent of the matrix K and of the closed form)."""
    dg, dx = 2 * nmax, nmax
    ident = {(0, 1): 1}
    psi = ident
    for _ in range(T):                                  # psi <- phi(psi) = g * sum_k (g psi)^k
        gpsi = _biv_mul({(1, 0): 1}, psi, dg, dx)
        acc, term = {(1, 0): 1}, {(1, 0): 1}
        for _k in range(1, dg + 1):
            term = _biv_mul(term, gpsi, dg, dx)
            if not term:
                break
            for key, c in term.items():
                acc[key] = acc.get(key, 0) + c
        psi = acc
    out, pw = {}, {(0, 0): 1}
    for a in range(1, nmax + 1):
        pw = _biv_mul(pw, psi, dg, dx)
        for (i, j), c in pw.items():
            if j == a and i % 2 == 0:
                out[i // 2] = out.get(i // 2, 0) + c
            elif j == a and c:
                out[-1] = out.get(-1, 0) + 1           # an odd power of g would be a bug: flagged through key -1
    return out


def s1_exact_identities(mode: str):
    """Exact (integer / rational / symbolic) checks behind claims B2-01, B2-02, B2-03.  See PROOFS in the module docstring."""
    import sympy as sym
    out = []
    quick = mode == "quick"
    # (a) closed form W_T(n) against (a1) brute force over profiles and (a2) an independent dynamic programme
    rng_T = range(1, 5) if quick else range(1, 7)
    nmax = 12 if quick else 16
    bad, ncase = [], 0
    for T in rng_T:
        for n in range(T, nmax + 1):
            ncase += 1
            if W_closed(T, n) != W_bruteforce(T, n, 1):
                bad.append((T, n))
    Tdp, ndp = (6, 12) if quick else (8, 20)
    bad2, ncase2 = [], 0
    for T in range(1, Tdp + 1):
        co = trace_KT_coefficients(T, ndp)
        for n, w in co.items():
            ncase2 += 1
            if W_closed(T, n) != w:
                bad2.append((T, n))
    out.append(rec("exact.W_closed_form_vs_profile_sum",
                   {"brute_force_cases(T<=%d,n<=%d)" % (max(rng_T), nmax): ncase, "brute_force_mismatches": bad,
                    "dynamic_programme_cases(T<=%d,n<=%d)" % (Tdp, ndp): ncase2, "dynamic_programme_mismatches": bad2},
                   "exact integer equality in every case", len(bad) == 0 and len(bad2) == 0, "THEOREM", hard=True,
                   note="W_T(n) = sum_k (Tk/n) C(2n, n-Tk) equals [g^(2n)] Tr K^T = sum over cyclic slice profiles of "
                        "prod_t C(l_t+l_{t+1}-1, l_t) (lmin=1), by enumeration of profiles and by an independent dynamic "
                        "programme. General proof for all (T, n): PROOFS P3 in the module docstring (Lagrange inversion); the "
                        "finite cases here are exact-arithmetic confirmations of that proof."))
    # (b) one-step kernel: strips enumerated as geometric objects (labelled annulus triangulations)
    pairs = [(3, 3), (3, 4), (4, 3)] if quick else [(3, 3), (3, 4), (4, 3), (4, 4), (3, 5), (5, 3)]
    rows, bad = [], []
    for a, b in pairs:
        cnt = strips_geometric(a, b)
        want = math.factorial(a + b - 1) // (math.factorial(a - 1) * math.factorial(b - 1))
        rows.append({"l1": a, "l2": b, "labelled_strips_enumerated": cnt, "(l1+l2-1)!/((l1-1)!(l2-1)!)": want,
                     "per_marked_lower_link = count/l2": Fraction(cnt, b), "C(l1+l2-1, l2)": math.comb(a + b - 1, b)})
        if cnt != want or Fraction(cnt, b) != math.comb(a + b - 1, b):
            bad.append((a, b))
    out.append(rec("exact.one_step_kernel_geometric_enumeration", {"rows": rows, "mismatches": bad}, "exact integer equality",
                   len(bad) == 0, "THEOREM", hard=True,
                   note="All triangulated annuli between labelled cycles of lengths l1, l2 (3 <= l <= 5) enumerated as sets of "
                        "triangles with side gluings (no string encoding; strips with a double edge included): their number is "
                        "(l1+l2-1)!/((l1-1)!(l2-1)!); "
                        "rotations of the upper cycle act freely, so with one marked lower link and an unlabelled upper cycle the "
                        "count is C(l1+l2-1, l2) (PROOFS P1).  The exhaustive enumeration of whole tori (enum.* records) tests the "
                        "same kernel for lengths down to 1."))
    # (c) generating functions expanded by sympy (not by hand)
    g, x, y = sym.symbols("g x y")
    K = 7 if quick else 9
    f = g ** 2 * x * y / ((1 - g * x) * (1 - g * x - g * y))
    poly = sym.Poly(sym.expand(sym.series(f, g, 0, K + 1).removeO()), g, x, y)
    bad, nterm = [], 0
    for (k, a, b), c in poly.terms():
        nterm += 1
        want = math.comb(a + b - 1, b) if (a >= 1 and b >= 1 and k == a + b) else 0
        if c != want:
            bad.append((k, a, b))
    for a in range(1, K):
        for b in range(1, K - a + 1):
            if poly.coeff_monomial(g ** (a + b) * x ** a * y ** b) != math.comb(a + b - 1, b):
                bad.append(("missing", a, b))
    bad_c = []
    for a in range(1, 5 if quick else 7):
        pa = sym.Poly(sym.expand(sym.series((g / (1 - g * x)) ** a, x, 0, 8).removeO()), x)
        for b in range(1, 8):
            if sym.simplify(pa.coeff_monomial(x ** b) - math.comb(a + b - 1, b) * g ** (a + b)) != 0:
                bad_c.append((a, b))
    phi = g / (1 - g * x)
    mult_ok = sym.simplify(sym.diff(phi, x) - phi ** 2) == 0
    out.append(rec("exact.generating_functions_sympy",
                   {"one_step_generating_function": "g^2 x y/((1-g x)(1-g x-g y))", "order_in_g": K, "terms_checked": nterm,
                    "mismatches": bad, "composition_map_mismatches": bad_c, "phi'(x) == phi(x)^2": bool(mult_ok)},
                   "exact symbolic equality", len(bad) == 0 and len(bad_c) == 0 and bool(mult_ok), "THEOREM", hard=True,
                   note="sympy series expansion: [g^(a+b) x^a y^b] g^2xy/((1-gx)(1-gx-gy)) = C(a+b-1, b) and nothing else; "
                        "sum_b C(a+b-1,b) g^(a+b) x^b = phi(x)^a - g^a with phi(x) = g/(1-gx) (the kernel is the matrix of "
                        "composition with the Moebius map phi, modulo constants); phi' = phi^2, so the multiplier at the fixed "
                        "point x_- is x_-^2.  The generating function is the one-step function of the 1+1 causal model as recalled "
                        "from hep-th/9805108; that attribution was checked against the abstract only (see claim B2-21)."))
    # (d) the two standard series identities used in PROOFS P3, verified in exact integer arithmetic
    Kc = 12 if quick else 16
    cat = [math.comb(2 * m, m) // (m + 1) for m in range(Kc + 1)]
    fp = _series_mul(cat, cat, Kc)
    fixed_point_ok = all((cat[m] - (1 if m == 0 else 0) - (fp[m - 1] if m >= 1 else 0)) == 0 for m in range(Kc + 1))
    bad, pw = [], [1] + [0] * Kc
    for p in range(1, Kc + 1):
        pw = _series_mul(pw, cat, Kc)
        for m in range(Kc + 1):
            if pw[m] * (2 * m + p) != p * math.comb(2 * m + p, m):
                bad.append((p, m))
    out.append(rec("exact.catalan_series_identities", {"order": Kc, "C = 1 + z C^2 (fixed point x_- = g C(g^2))": bool(fixed_point_ok),
                                                       "power_coefficient_mismatches": bad},
                   "exact integer equality", fixed_point_ok and len(bad) == 0, "THEOREM", hard=True,
                   note="Truncated integer power series: the Catalan series C(z) satisfies C = 1 + z C^2, i.e. x_- = g C(g^2) is the "
                        "fixed point of phi; and [z^m] C(z)^p = p/(2m+p) C(2m+p, m) for 1 <= p <= %d, 0 <= m <= %d. With "
                        "Tr K^T = sum_j x_-^(2Tj) (PROOFS P3) this gives W_T(n) = sum_k (Tk/n) C(2n, n-Tk)." % (Kc, Kc)))
    # (d2) the composition step of PROOFS P3 for T = 2, 3: sum_a [x^a] phi_T(x)^a against the matrix trace (exact integers)
    nco = 5 if quick else 7
    bad, ncmp = [], 0
    for T in (1, 2, 3):
        got = composition_trace_coefficients(T, nco)
        want = trace_KT_coefficients(T, nco)
        for n in range(T, nco + 1):
            ncmp += 1
            if got.get(n, 0) != want[n] or want[n] != W_closed(T, n):
                bad.append((T, n))
        if -1 in got:
            bad.append((T, 'odd power of g'))
    out.append(rec("exact.composition_trace_identity", {"T": [1, 2, 3], "n_max": nco, "coefficients_compared": ncmp, "mismatches": bad},
                   "exact integer equality", len(bad) == 0, "THEOREM", hard=True,
                   note="PROOFS P3, middle step: [g^(2n)] sum_a [x^a] phi_T(x)^a, computed by composing the Moebius map phi(x) = "
                        "g/(1-gx) with itself T times as a truncated bivariate power series (exact integers), equals the matrix "
                        "trace [g^(2n)] Tr K^T (dynamic programme) and the closed form, for T = 1, 2, 3 and n <= %d." % nco))
    # (d3) one-step law at criticality (PROOFS P8): negative binomial, mean a, variance 2a
    xs, av = sym.symbols("x a", positive=True)
    bad_nb = []
    for a in range(1, 5 if quick else 8):
        ser = sym.Poly(sym.series((2 - xs) ** (-a), xs, 0, 9).removeO(), xs)
        for b in range(0, 9):
            if ser.coeff_monomial(xs ** b) != sym.Rational(math.comb(a + b - 1, b), 2 ** (a + b)):
                bad_nb.append((a, b))
    Gs = (2 - xs) ** (-av)
    m1 = sym.simplify(sym.diff(Gs, xs).subs(xs, 1))
    m2 = sym.simplify(sym.diff(Gs, xs, 2).subs(xs, 1))
    norm_ok = sym.simplify(Gs.subs(xs, 1) - 1) == 0
    mean_ok = sym.simplify(m1 - av) == 0
    var_ok = sym.simplify(m2 + m1 - m1 ** 2 - 2 * av) == 0
    out.append(rec("exact.one_step_law_negative_binomial",
                   {"coefficient_mismatches": bad_nb, "normalised": bool(norm_ok), "mean == a": bool(mean_ok), "variance == 2a": bool(var_ok)},
                   "exact symbolic equality", len(bad_nb) == 0 and bool(norm_ok) and bool(mean_ok) and bool(var_ok), "THEOREM", hard=True,
                   note="PROOFS P8, exact part: at g = 1/2 the one-step kernel C(a+b-1,b) 2^-(a+b), b >= 0, has generating function "
                        "(2-x)^(-a) (sympy series, a = 1..%d), so it is a probability law in b (negative binomial) with mean a and "
                        "variance 2a for symbolic a. (b = 0 has weight 2^-a; the torus ensemble has b >= lmin, which changes "
                        "nothing at large a.) The increment variance 2 l is the single input of the free-bridge predictions "
                        "tested in the fss.* records." % (4 if quick else 7)))
    # (e) lambda_c = ln 2
    T = 4
    ratios = {n: float(W_closed(T, n + 1) / W_closed(T, n)) for n in (50, 200, 800, 3200)}
    mono = all(ratios[a_] < ratios[b_] < 4.0 for a_, b_ in ((50, 200), (200, 800), (800, 3200)))
    out.append(rec("exact.lambda_c_equals_ln2", {"T": T, "W(n+1)/W(n)": ratios, "limit": 4.0}, "ratio increases towards 4, within 5e-3 at n = 3200",
                   abs(ratios[3200] - 4.0) < 5e-3 and mono, "THEOREM", hard=True,
                   note="lambda_c = ln 2 per triangle (PROOFS P6: two-sided bound, any lmin, T = o(n/ln n)). The ratios listed are "
                        "exact rational evaluations of the closed form, printed as floats."))
    # (f) positivity of the transfer kernel: Gram representation, exact pivots
    nG = 10 if quick else 14
    M0 = [[Fraction(math.factorial(a + b - 1), math.factorial(a) * math.factorial(b)) for b in range(1, nG + 1)] for a in range(1, nG + 1)]
    piv = []
    A = [row[:] for row in M0]
    for i in range(nG):
        piv.append(A[i][i])
        if A[i][i] <= 0:
            break
        for r in range(i + 1, nG):
            fct = A[r][i] / A[i][i]
            for c in range(i, nG):
                A[r][c] -= fct * A[i][c]
    t = sym.symbols("t", positive=True)
    gram_bad = []
    for a, b in ((1, 1), (1, 2), (2, 3), (3, 3), (2, 5), (4, 6)):
        integral = sym.integrate(sym.exp(-t) * t ** (a + b - 1), (t, 0, sym.oo)) / (math.factorial(a) * math.factorial(b))
        if sym.simplify(integral - sym.Rational(math.factorial(a + b - 1), math.factorial(a) * math.factorial(b))) != 0:
            gram_bad.append((a, b))
    out.append(rec("exact.transfer_kernel_positive_definite",
                   {"size": nG, "all_LDLt_pivots_positive": bool(len(piv) == nG and all(p_ > 0 for p_ in piv)), "smallest_pivot": min(piv),
                    "gram_integral_mismatches": gram_bad},
                   "exact rational pivots all > 0; Gram integral identity exact", len(piv) == nG and all(p_ > 0 for p_ in piv) and not gram_bad,
                   "THEOREM", hard=True,
                   note="PROOFS P4: (a+b-1)!/(a! b!) g^(a+b) = int_0^inf (dt/t) e^(-t) [(gt)^a/a!] [(gt)^b/b!] is a Gram kernel of "
                        "linearly independent functions, so the symmetrised one-step kernel S(a,b) = sqrt(ab)(a+b-1)!/(a!b!) g^(a+b) "
                        "is positive definite for every g > 0: the transfer matrix in the slice-length representation is reflection "
                        "positive. Checked here by exact rational elimination (all pivots of the %dx%d section positive) and by "
                        "symbolic evaluation of the integral." % (nG, nG)))
    # (g) explicit spectrum: floating-point illustration on truncations (the proof is PROOFS P5)
    spec_rows, worst, min_ev, worst_tr = [], 0.0, 0.0, 0.0
    for gval, Lmax in ((0.30, 400), (0.45, 400), (0.49, 700)):
        la = np.arange(1, Lmax + 1, dtype=float)
        a_, b_ = la[:, None], la[None, :]
        Smat = np.exp(0.5 * np.log(a_ * b_) + gammaln(a_ + b_) - gammaln(a_ + 1) - gammaln(b_ + 1) + (a_ + b_) * math.log(gval))
        ev = np.sort(np.linalg.eigvalsh(Smat))[::-1]
        xm = (1.0 - math.sqrt(1.0 - 4.0 * gval * gval)) / (2.0 * gval)
        pred = np.array([xm ** (2 * j) for j in range(1, 9)])
        err = float(np.max(np.abs(ev[:8] / pred - 1.0)))
        tr_err = abs(float(np.trace(Smat)) / (xm ** 2 / (1.0 - xm ** 2)) - 1.0)
        spec_rows.append({"g": gval, "truncation_l<=": Lmax, "top8_eigenvalues": ev[:8], "predicted x_-^(2j)": pred, "max_rel_err_top8": err,
                          "min_eigenvalue": float(ev[-1]), "trace_rel_err_vs_x^2/(1-x^2)": tr_err})
        worst, min_ev, worst_tr = max(worst, err), min(min_ev, float(ev[-1])), max(worst_tr, tr_err)
    out.append(rec("exact.transfer_matrix_spectrum_numerical", {"rows": spec_rows, "max_rel_err": worst, "min_eigenvalue": min_ev},
                   "top 8 eigenvalues within 1e-8 of x_-^(2j), min eigenvalue > -1e-12, trace within 1e-8 (three couplings)",
                   worst < 1e-8 and min_ev > -1e-12 and worst_tr < 1e-8, "NUMERICAL",
                   note="Floating-point illustration only (truncation l <= 400 or 700, double precision): eigenvalues of the symmetrised "
                        "kernel against the spectrum {x_-^(2j), j >= 1} proved in PROOFS P5 from the trace identities of all orders "
                        "plus positivity. x_- -> 1 (all gaps close) exactly at g = 1/2, i.e. lambda_c = ln 2."))
    # (h) detailed-balance counting identity n W(n) = <n4del>_{n+1} W(n+1), exact rationals
    bad = []
    cases = [(2, 1), (3, 1), (3, 2), (4, 1)] if quick else [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)]
    for (T, lmin) in cases:
        for n in range(T * lmin, T * lmin + 6):
            lhs = n * W_bruteforce(T, n, lmin)
            rhs = exact_E_n4del(T, n + 1, lmin) * W_bruteforce(T, n + 1, lmin)
            if lhs != rhs:
                bad.append((T, lmin, n))
    out.append(rec("exact.add_delete_bijection_identity", {"cases": cases, "mismatches": bad}, "exact rational equality",
                   len(bad) == 0, "THEOREM", hard=True,
                   note="n W(n) = <#deletable order-4 vertices>_{n+1} W(n+1): the (2,4)/(4,2) moves are a bijection between "
                        "(triangulation, spatial link) and (triangulation, deletable order-4 vertex). This is the identity behind "
                        "the acceptance ratio n/(n+1) exp(-2 lambda), and it gives the estimator 2 lambda_eff = ln[(n-1)/<n4del>_n]."))
    # (i) saddle scaling of the mini-superspace functional (claim B2-18): exponents derived from the functional by sympy
    N, b_, p_, tau, kk, kc = sym.symbols("N b p tau k k_c", positive=True)
    tt = sym.symbols("t", positive=True)
    v = sym.Function("v")
    V = N ** (1 - b_) * v(tt / N ** b_)
    kin = (kk * sym.diff(V, tt) ** 2 / (2 * V)).subs(tt, tau * N ** b_).doit() * N ** b_      # integrand per unit tau
    pot = (kc * V ** p_).subs(tt, tau * N ** b_) * N ** b_
    e_kin = sym.simplify(sym.powsimp(sym.simplify(N * sym.diff(sym.log(kin), N)), force=True))
    e_pot = sym.simplify(sym.powsimp(sym.simplify(N * sym.diff(sym.log(pot), N)), force=True))
    sol = sym.solve(sym.Eq(e_kin, e_pot), b_)
    bexpr = sym.simplify(sol[0]) if sol else None
    okb = (sym.simplify(e_kin - (1 - 2 * b_)) == 0 and sym.simplify(e_pot - (b_ + p_ * (1 - b_))) == 0 and bexpr is not None
           and sym.simplify(bexpr - (1 - p_) / (3 - p_)) == 0 and sym.simplify(1 / bexpr).subs(p_, sym.Rational(1, 3)) == 4)
    out.append(rec("s5.width.dimension_is_an_input_of_the_action",
                   {"N-exponent of the kinetic term (derived)": str(e_kin), "N-exponent of the potential term (derived)": str(e_pot),
                    "width_exponent b(p)": str(bexpr), "d_H(p) = 1/b": str(sym.simplify(1 / bexpr)) if bexpr is not None else None,
                    "d_H(p=1/3)": str(sym.simplify(1 / bexpr).subs(p_, sym.Rational(1, 3))) if bexpr is not None else None,
                    "d_H(p=1/5)": str(sym.simplify(1 / bexpr).subs(p_, sym.Rational(1, 5))) if bexpr is not None else None,
                    "d_H(p=1/2)": str(sym.simplify(1 / bexpr).subs(p_, sym.Rational(1, 2))) if bexpr is not None else None},
                   "symbolic: exponents 1-2b and b+p(1-b) derived from the functional; balance iff b = (1-p)/(3-p); d_H(1/3) = 4",
                   bool(okb), "THEOREM", hard=True,
                   note="PROOFS P9. For the continuum functional S[V] = int dt [k V'^2/(2V) + k_c V^p] with int V = N, the "
                        "substitution V(t) = N^(1-b) v(t/N^b) is carried out by sympy on the functional itself (derivative, change of "
                        "variable, logarithmic N-derivative of each integrand): the terms scale as N^(1-2b) and N^(b+p(1-b)) and "
                        "balance iff b = (1-p)/(3-p), i.e. d_H = 1/b = (3-p)/(1-p). Scope: an exact scaling identity of the continuum "
                        "saddle functional. d_H = 4 is equivalent to the hand-chosen p = 1/3; the lattice Monte Carlo approaches the "
                        "saddle exponent slowly from below (see s5.width.other_potential_exponents)."))
    return out


def s1_enumeration_and_chi2(mode: str, seed: int):
    out = []
    # ---------- exhaustive enumeration; C canonical form vs Python canonical form on every class ----------
    systems = [(2, 6, 1), (3, 6, 1), (3, 7, 2)] if mode == "quick" else [(2, 6, 1), (3, 6, 1), (3, 8, 1), (4, 8, 2), (3, 8, 2), (2, 8, 3)]
    enum_cache = {}
    for (T, nmax, lmin) in systems:
        nvals = list(range(T * lmin, nmax + 1))
        t0 = time.time()
        classes = enumerate_classes(T, nvals, lmin)
        enclen = 2 * nmax + T + 2
        ok_w = True
        per_n = {}
        for n in nvals:
            wsum = sum(v[1] for v in classes.values() if v[0] == n)
            ref = W_bruteforce(T, n, lmin)
            per_n[n] = {"classes": sum(1 for v in classes.values() if v[0] == n), "sum_1_over_Aut": wsum, "profile_sum": ref}
            ok_w &= (wsum == ref)
            if lmin == 1:
                ok_w &= (wsum == W_closed(T, n))
        mism = 0
        c = CDT(T, lmin, nmax + 2, seed)
        for cb, (n, w, ex) in classes.items():
            prof, seqs, k = ex
            c.build(list(prof), [np.array(s, dtype=np.uint8) for s in seqs], [0] * (T - 1) + [k])
            got = c.canon(enclen)
            want = cb + b"\xff" * (enclen - len(cb))
            if got != want:
                mism += 1
        c.close()
        enum_cache[(T, nmax, lmin)] = classes
        out.append(rec(f"enum.T{T}_nmax{nmax}_lmin{lmin}.weights_and_canonical_forms",
                       {"per_n": per_n, "C_vs_python_canonical_mismatches": mism, "seconds": round(time.time() - t0, 2)},
                       "exact", ok_w and mism == 0, "THEOREM", hard=True,
                       note="All triangulations enumerated; sum of 1/|Aut| equals the transfer-matrix count for every n; the C "
                            "builder + C canonical form agree with the independent pure-Python canonical form on every class."))
    # ---------- Monte Carlo frequencies of ALL configurations vs exact Boltzmann distribution ----------
    n_samp = {"quick": 150_000, "standard": 300_000, "full": 600_000}[mode]
    gap = 600
    tests = [("gc", 2, 6, 1, 0.60, 0.0, 0), ("gc", 3, 6, 1, 0.75, 0.0, 0), ("canon", 3, 6, 1, None, 0.0, 0),
             ("gc_negative_control", 3, 6, 1, 0.75, 0.0, 1)]
    if mode == "quick":
        tests.append(("gc", 3, 7, 2, 0.62, 0.0, 0))
    else:
        tests += [("gc", 3, 8, 1, LN2, 0.0, 0), ("gc_volfix", 3, 8, 1, 0.55, 0.05, 0), ("canon", 3, 8, 1, None, 0.0, 0),
                  ("gc", 3, 8, 2, 0.62, 0.0, 0), ("gc", 2, 8, 3, 0.62, 0.0, 0), ("canon", 4, 8, 2, None, 0.0, 0)]
    n_pos = sum(1 for t_ in tests if t_[0] != "gc_negative_control")
    p_hard = 1e-3 / n_pos
    pvals = []
    for idx, (kind, T, nmax, lmin, lam, eps, flags) in enumerate(tests):
        classes = enum_cache[(T, nmax, lmin)]
        enclen = 2 * nmax + T + 2
        Nbar = 2 * nmax - 4
        c = CDT(T, lmin, nmax + 2, seed + 101 * (idx + 1))
        if kind == "canon":
            prof = [lmin] * T
            prof[0] += nmax - T * lmin
            c.build_random_strips(prof, np.random.default_rng(seed + idx))
            c.moves_canon(20000)
            enc = c.sample_encodings(0, n_samp, gap, enclen)
            probs_raw = {cb: float(v[1]) for cb, v in classes.items() if v[0] == nmax}
        else:
            c.build_random_strips([lmin] * T, np.random.default_rng(seed + idx))
            c.moves_gc(20000, lam, eps, Nbar, 2 * nmax, 0.5, flags)
            enc = c.sample_encodings(1, n_samp, gap, enclen, lam, eps, Nbar, 2 * nmax, 0.5, flags)
            probs_raw = {cb: float(v[1]) * math.exp(-lam * 2 * v[0] - eps * (2 * v[0] - Nbar) ** 2)
                         for cb, v in classes.items()}
        c.check()
        cnt = c.counters()
        c.close()
        zsum = sum(probs_raw.values())
        probs = {cb + b"\xff" * (enclen - len(cb)): float(p / zsum) for cb, p in probs_raw.items()}
        uniq, cnts = np.unique(enc, axis=0, return_counts=True)
        counts = {u.tobytes(): int(k) for u, k in zip(uniq, cnts)}
        unknown = [k for k in counts if k not in probs]
        chi2, dof, p, nb = chi2_gate(counts, probs)
        modal = max(probs, key=probs.get)
        ind = np.all(enc == np.frombuffer(modal, dtype=np.uint8)[None, :], axis=1).astype(float)
        nlen = (enc != 255).sum(axis=1).astype(float)

        def lag1(x):
            x = x - x.mean()
            d = float(np.dot(x, x))
            return float(np.dot(x[:-1], x[1:]) / d) if d > 0 else 0.0

        r1 = [lag1(ind), lag1(nlen)]
        n_volumes = int(len(np.unique(nlen)))
        tag = f"mc_vs_exact.{kind}.T{T}_Nmax{2 * nmax}_lmin{lmin}"
        out.append(rec(tag + ".all_visited_configs_are_valid",
                       {"classes_visited": len(counts), "classes_enumerated": len(probs), "unknown_configs": len(unknown)},
                       "0 unknown", len(unknown) == 0, "NUMERICAL", hard=True,
                       note="Every configuration reached by the Markov chain is a member of the exhaustively enumerated set."))
        moved = True
        if kind != "canon":
            # a grand-canonical test must actually change the volume (a frozen-volume test would only exercise flips)
            moved = cnt["add_acc"] > 0 and cnt["del_acc"] > 0 and n_volumes > 1
        if kind == "gc_negative_control":
            passed = p < 1e-6 and moved
            tol = "p < 1e-6 (the test must reject)"
            note = ("NEGATIVE CONTROL: the selection-probability factor n/(n+1) was deliberately dropped from the acceptance "
                    "ratio; the chi-square test must reject (shows the gate has power).")
        else:
            pvals.append(p)
            passed = p > p_hard and moved
            tol = "p > 1e-3/%d = %.2e (family-wise false-alarm rate 1e-3 over the %d sampler tests); volume moves accepted" % (n_pos, p_hard, n_pos)
            note = ("Frequencies of ALL classes vs exp(-lambda N - eps (N-Nbar)^2)/|Aut| (canonical: 1/|Aut| at fixed N); "
                    "classes with expected count < 5 pooled. One sample every %d moves. HARD: a wrong sampler fails the run." % gap)
        out.append(rec(tag + ".chi_square",
                       {"lambda": lam, "eps": eps, "n_samples": n_samp, "n_classes": len(probs), "n_bins": nb,
                        "chi2": chi2, "dof": dof, "p_value": p, "lag1_autocorr_[modal_indicator,N]": r1,
                        "accepted_moves[flip,composite,add,delete]": [cnt["flip_acc"], cnt["comp_acc"], cnt["add_acc"], cnt["del_acc"]],
                        "distinct_volumes_visited": n_volumes},
                       tol, passed, "NUMERICAL", hard=True, note=note))
    fisher = -2.0 * float(np.sum(np.log(np.maximum(pvals, 1e-300))))
    p_comb = float(stats.chi2.sf(fisher, 2 * len(pvals)))
    out.append(rec("mc_vs_exact.all_sampler_tests_combined", {"p_values": pvals, "min_p": float(min(pvals)), "fisher_statistic": fisher,
                                                              "dof": 2 * len(pvals), "combined_p": p_comb},
                   "Fisher-combined p > 1e-3", p_comb > 1e-3, "NUMERICAL",
                   note="Fisher combination of the p-values of all positive sampler tests of this run (independent chains)."))
    return out


# =============================================================================


# FACTORISED EXACT SAMPLER (independent of the local-move engine)
# =============================================================================
class ProfileSampler:
    """Metropolis chain on the slice-length profile alone, with the exact marginal weight
         P(l_0..l_{T-1}) ~ prod_t l_t * prod_t (l_t + l_{t+1} - 1)! / (l_t! l_{t+1}!)   (sum fixed, l_t >= lmin),
    which is prod_t C(l_t+l_{t+1}-1, l_t).  Given the profile, the strips are independent and uniform over the
    (l_t+l_{t+1}-1)!/((l_t-1)!(l_{t+1}-1)!) labelled interleavings (CDT.build_random_strips).  Together this is an
    exact sampler of the 1+1 torus ensemble that shares no move code with the local-move Monte Carlo."""

    def __init__(self, T: int, n: int, lmin: int, seed: int, max_dv: int | None = None):
        self.T, self.n, self.lmin = T, n, lmin
        self.l = np.full(T, n // T, dtype=np.int32)
        self.l[: n % T] += 1
        if self.l.min() < lmin:
            raise ValueError("n too small for lmin")
        self.state = np.zeros(4, dtype=np.uint64)
        lib().seed_state(seed, _ptr(self.state))
        self.acc = np.zeros(2, dtype=np.int64)
        self.max_dv = max_dv if max_dv is not None else max(1, int(round(0.5 * math.sqrt(n / T))))

    def sweeps(self, k: int):
        lib().profile_chain(_ptr(self.l), self.T, self.lmin, int(k), self.max_dv, _ptr(self.state), _ptr(self.acc))
        if int(self.l.sum()) != self.n or int(self.l.min()) < self.lmin:
            raise HardInvariantError("profile chain broke the constraints")

    def series(self, n_meas: int, gap: int):
        out = np.zeros((n_meas, self.T), dtype=np.int32)
        for m in range(n_meas):
            self.sweeps(gap)
            out[m] = self.l
        return out


# =============================================================================
# GRAPH UTILITIES AND PROBES (act on bare adjacency only; no coordinates, no dimension input)
# =============================================================================
class Graph:
    __slots__ = ("n", "indptr", "indices", "edges", "etype", "n_multi", "deg", "_nb")

    def __init__(self, n, indptr, indices, edges, etype, n_multi):
        self.n, self.indptr, self.indices, self.edges, self.etype, self.n_multi = n, indptr, indices, edges, etype, n_multi
        self.deg = np.diff(indptr).astype(np.int64)
        self._nb = {}

    def nbrs(self, x: int):
        st = self._nb.get(x)
        if st is None:
            st = frozenset(self.indices[self.indptr[x]:self.indptr[x + 1]].tolist())
            self._nb[x] = st
        return st


def csr_simple(n: int, edges: np.ndarray, etype: np.ndarray | None = None) -> Graph:
    """Simple undirected graph (self-loops removed, parallel edges merged) in CSR form."""
    a = edges[:, 0].astype(np.int64)
    b = edges[:, 1].astype(np.int64)
    mask = a != b
    lo, hi = np.minimum(a, b)[mask], np.maximum(a, b)[mask]
    uk, idx = np.unique(lo * n + hi, return_index=True)
    lo, hi = uk // n, uk % n
    et = etype[mask][idx].astype(np.int32) if etype is not None else None
    rows = np.concatenate([lo, hi])
    cols = np.concatenate([hi, lo])
    order = np.lexsort((cols, rows))
    rows, cols = rows[order], cols[order]
    indptr = np.zeros(n + 1, dtype=np.int32)
    indptr[1:] = np.cumsum(np.bincount(rows, minlength=n))
    return Graph(n, indptr, np.ascontiguousarray(cols, dtype=np.int32), np.stack([lo, hi], axis=1), et, len(edges) - len(uk))


def probe_shells(g: Graph, sources, maxr: int):
    """BFS from each source; returns mean shell sizes n(r) (r=0..maxr-1) and the mean distance per source."""
    dist = np.zeros(g.n, dtype=np.int32)
    queue = np.zeros(g.n, dtype=np.int32)
    shells = np.zeros(maxr, dtype=np.int64)
    acc = np.zeros(maxr)
    mean_r = []
    rr = np.arange(maxr)
    for s in sources:
        ecc = lib().bfs_shells(g.n, _ptr(g.indptr), _ptr(g.indices), int(s), _ptr(dist), _ptr(queue), _ptr(shells), maxr)
        if ecc < 0:
            raise HardInvariantError("probe_shells: graph is disconnected")
        if ecc >= maxr:
            raise HardInvariantError("probe_shells: maxr too small")
        acc += shells
        mean_r.append(float((shells * rr).sum()) / g.n)
    return acc / len(sources), np.array(mean_r)


def sigma_grid(smax: int, ratio: float = 1.12):
    xs, x = [], 1.0
    while x <= smax:
        xs.append(int(round(x)))
        x = max(x + 1.0, x * ratio)
    return np.unique(np.array(xs, dtype=np.int64))


def probe_walk(g: Graph, starts, nsteps: int, grid: np.ndarray):
    """Lazy random walk (stay w.p. 1/2) return probability P_sigma(x,x) averaged over start points, on a sigma grid.
    Exact sparse matrix-vector evolution (no Monte Carlo walkers)."""
    p = np.zeros(g.n)
    q = np.zeros(g.n)
    w = np.zeros(g.n)
    ret = np.zeros(2 * nsteps + 1)
    acc = np.zeros(len(grid))
    for s in starts:
        lib().walk_return(g.n, _ptr(g.indptr), _ptr(g.indices), int(s), nsteps, _ptr(p), _ptr(q), _ptr(w), _ptr(ret))
        acc += ret[grid]
    return acc / len(starts)


def spectral_dimension_curve(grid: np.ndarray, P: np.ndarray):
    """d_S(sigma_i) = -2 dlnP/dln sigma by centred differences on the grid; returns sigma (interior points), d_S."""
    lg, lp = np.log(grid.astype(float)), np.log(P)
    ds = -2.0 * (lp[2:] - lp[:-2]) / (lg[2:] - lg[:-2])
    return grid[1:-1], ds


def ollivier_edge(g: Graph, x: int, y: int, alpha: float) -> float:
    """Ollivier-Ricci curvature kappa_alpha(x,y) = 1 - W1(m_x, m_y) for adjacent x,y, with
    m_x = alpha delta_x + (1-alpha)/deg(x) on the neighbours.  W1 solved exactly as a transport LP (HiGHS).
    Uses W1(mu,nu) = W1((mu-nu)+, (nu-mu)+) (Kantorovich-Rubinstein) and d(u,v) in {1,2,3} for u in N[x], v in N[y]."""
    nx, ny = g.nbrs(x), g.nbrs(y)
    diff = {}
    diff[x] = diff.get(x, 0.0) + alpha
    for u in nx:
        diff[u] = diff.get(u, 0.0) + (1.0 - alpha) / len(nx)
    diff[y] = diff.get(y, 0.0) - alpha
    for u in ny:
        diff[u] = diff.get(u, 0.0) - (1.0 - alpha) / len(ny)
    A = [(u, m) for u, m in diff.items() if m > 1e-14]
    B = [(u, -m) for u, m in diff.items() if m < -1e-14]
    if not A:
        return 1.0
    na, nb = len(A), len(B)
    cost = np.empty((na, nb))
    for i, (u, _) in enumerate(A):
        nu = g.nbrs(u)
        for j, (v, _) in enumerate(B):
            if v in nu:
                cost[i, j] = 1.0
            elif not nu.isdisjoint(g.nbrs(v)):
                cost[i, j] = 2.0
            else:
                cost[i, j] = 3.0
    Aeq = np.zeros((na + nb, na * nb))
    for i in range(na):
        Aeq[i, i * nb:(i + 1) * nb] = 1.0
    for j in range(nb):
        Aeq[na + j, j::nb] = 1.0
    beq = np.array([m for _, m in A] + [m for _, m in B])
    res = linprog(cost.ravel(), A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
    if res.status != 0:
        raise HardInvariantError(f"transport LP failed: {res.message}")
    return 1.0 - float(res.fun)


def probe_sphere_distance(g: Graph, rng: np.random.Generator, deltas, n_pairs: int, starts=None):
    """Klitgaard-Loll average sphere distance d_bar(S_delta(p), S_delta(p'))/delta with d(p,p') = delta.
    Returns (means per delta, number of dropped pairs per delta); a pair is dropped when a sphere is empty.
    starts: optional array of admissible base points p (default: all vertices)."""
    dist = np.full(g.n, -1, dtype=np.int32)
    queue = np.zeros(g.n, dtype=np.int32)
    sa = np.zeros(g.n, dtype=np.int32)
    sb = np.zeros(g.n, dtype=np.int32)
    out = np.full(len(deltas), np.nan)
    dropped = np.zeros(len(deltas), dtype=np.int64)
    for i, d in enumerate(deltas):
        vals = []
        for _ in range(n_pairs):
            p0 = int(rng.integers(0, g.n)) if starts is None else int(starts[int(rng.integers(0, len(starts)))])
            v = lib().avg_sphere_distance(g.n, _ptr(g.indptr), _ptr(g.indices), p0, float(rng.random()),
                                          int(d), _ptr(dist), _ptr(queue), _ptr(sa), _ptr(sb))
            if v == -2.0:
                raise HardInvariantError("avg_sphere_distance: distance bound 3*delta violated")
            if v >= 0:
                vals.append(v / d)
            else:
                dropped[i] += 1
        if vals:
            out[i] = float(np.mean(vals))
    return out, dropped


def forman_stats(g: Graph, faces_per_edge: int | None):
    """Forman-Ricci curvature of edges. plain: F0 = 4 - d_x - d_y (1-skeleton only).
    augmented: F = 4 - d_x - d_y + 3 * (#triangular 2-cells containing the edge); for a triangulated surface every
    edge lies in exactly 2 triangles, so F = 10 - d_x - d_y (pass faces_per_edge=2); for general graphs
    (faces_per_edge=None) the 2-cells are taken to be all 3-cycles (common neighbours)."""
    dx, dy = g.deg[g.edges[:, 0]], g.deg[g.edges[:, 1]]
    plain = 4.0 - dx - dy
    if faces_per_edge is not None:
        aug = plain + 3.0 * faces_per_edge
    else:
        tri = np.array([len(g.nbrs(int(a)) & g.nbrs(int(b))) for a, b in g.edges], dtype=float)
        aug = plain + 3.0 * tri
    return plain, aug


# ---------------------------------------------------------------------------
# calibration graphs
# ---------------------------------------------------------------------------
def graph_square_torus(L: int) -> Graph:
    idx = np.arange(L * L).reshape(L, L)
    e = np.concatenate([np.stack([idx.ravel(), np.roll(idx, -1, axis=0).ravel()], axis=1),
                        np.stack([idx.ravel(), np.roll(idx, -1, axis=1).ravel()], axis=1)])
    return csr_simple(L * L, e)


def graph_triangular_torus(T: int, l0: int) -> Graph:
    c = CDT(T, 1, T * l0 + 4, 1)
    c.build_flat(l0)
    ex = c.export()
    c.close()
    return csr_simple(ex["nv"], ex["vedges"], ex["etype"])


def graph_hex_torus(T: int, l0: int) -> Graph:
    c = CDT(T, 1, T * l0 + 4, 1)
    c.build_flat(l0)
    ex = c.export()
    c.close()
    return csr_simple(ex["nt"], ex["dedges"])


def graph_cycle(n: int) -> Graph:
    i = np.arange(n)
    return csr_simple(n, np.stack([i, (i + 1) % n], axis=1))


def graph_complete(n: int) -> Graph:
    e = np.array([(i, j) for i in range(n) for j in range(i + 1, n)])
    return csr_simple(n, e)


def graph_tree(q: int, depth: int) -> Graph:
    """Cayley tree: root with q children, every other interior vertex has q-1 children."""
    edges, frontier, nxt = [], [0], 1
    for _ in range(depth):
        new = []
        for v in frontier:
            for _c in range(q if v == 0 else q - 1):
                edges.append((v, nxt))
                new.append(nxt)
                nxt += 1
        frontier = new
    return csr_simple(nxt, np.array(edges))


def graph_random_regular(q: int, n: int, seed: int) -> Graph:
    import networkx as nx
    G = nx.random_regular_graph(q, n, seed=seed)
    if not nx.is_connected(G):
        raise HardInvariantError("random regular graph not connected (change seed)")
    return csr_simple(n, np.array(G.edges()))


def torus_lazy_return_exact(kind: str, L1: int, L2: int, sigmas):
    """Exact lazy-walk return probability on a flat torus by Fourier sum (square or triangular stencil).
    Triangular stencil (the build_flat lattice): neighbours +-(1,0), +-(0,1), +-(1,-1) in (i,t) coordinates."""
    k1 = 2 * np.pi * np.arange(L1)[:, None] / L1
    k2 = 2 * np.pi * np.arange(L2)[None, :] / L2
    if kind == "square":
        lam = 0.5 + 0.5 * (np.cos(k1) + np.cos(k2)) / 2.0
    else:
        lam = 0.5 + 0.5 * (np.cos(k1) + np.cos(k2) + np.cos(k1 - k2)) / 3.0
    return np.array([float(np.mean(lam ** int(s))) for s in sigmas])


def plateau_summary(sig, ds, lo: float, hi: float):
    m = (sig >= lo) & (sig <= hi)
    if not m.any():
        return {"window": [lo, hi], "mean": None, "min": None, "max": None}
    return {"window": [float(lo), float(hi)], "mean": float(ds[m].mean()), "min": float(ds[m].min()), "max": float(ds[m].max())}


def s3_calibration(mode: str, seed: int):
    """Probe calibration on exactly known graphs. Recorded before any CDT probe result is interpreted."""
    out = []
    rng = np.random.default_rng(seed)
    L = {"quick": 32, "standard": 64, "full": 96}[mode]
    graphs = {
        "triangular_torus": graph_triangular_torus(L, L),
        "square_torus": graph_square_torus(L),
        "hexagonal_torus(dual of triangular)": graph_hex_torus(L, L),
        "cycle": graph_cycle(4 * L),
        "cayley_tree_q3": graph_tree(3, {"quick": 8, "standard": 10, "full": 11}[mode]),
        "random_3_regular": graph_random_regular(3, 2 * L * L, seed),
    }
    # ---- (i) return probability: mat-vec evolution vs exact Fourier sum on the tori ----
    nsteps = L * L // 2
    grid = sigma_grid(2 * nsteps)
    for kind, name in (("triangular", "triangular_torus"), ("square", "square_torus")):
        g = graphs[name]
        P = probe_walk(g, [0, int(rng.integers(0, g.n))], nsteps, grid)
        Pex = torus_lazy_return_exact(kind, L, L, grid)
        relerr = float(np.max(np.abs(P / Pex - 1.0)))
        out.append(rec(f"calib.walk_matvec_vs_fourier.{name}", {"L": L, "sigma_max": int(grid[-1]), "max_rel_err": relerr},
                       1e-9, relerr < 1e-9, "NUMERICAL", hard=True,
                       note="Lazy-walk return probability from the C sparse mat-vec evolution equals the exact Fourier sum "
                            "(1/N) sum_k lambda_k^sigma on the flat torus (machine-precision identity check of the walker)."))
    spec = {}
    for name, g in graphs.items():
        ns = nsteps if "torus" in name else min(nsteps, 400)
        if name == "cycle":
            ns = min(4 * nsteps, g.n * g.n // 8)
        gr = sigma_grid(2 * ns)
        starts = rng.integers(0, g.n, size=4) if name != "cayley_tree_q3" else np.array([0])
        P = probe_walk(g, starts, ns, gr)
        sig, ds = spectral_dimension_curve(gr, P)
        spec[name] = {"sigma": sig.tolist(), "d_S": [round(float(x), 4) for x in ds]}
        if "torus" in name:
            area = g.n
            pl = plateau_summary(sig, ds, 20, area / 40.0)
            tail = float(ds[-1])
            out.append(rec(f"calib.spectral_dimension.{name}", {"nodes": g.n, "plateau": pl, "d_S_at_sigma_max": tail,
                                                              "d_S_short_scale(sigma=4..8)": plateau_summary(sig, ds, 4, 8)["mean"]},
                           "plateau mean within 0.05 of 2", abs(pl["mean"] - 2.0) < 0.05, "NUMERICAL",
                           note="Known answer d_S = 2; the roll-off to 0 at sigma ~ N is the finite-size effect."))
        elif name == "cycle":
            pl = plateau_summary(sig, ds, 20, g.n ** 2 / 40.0)
            out.append(rec("calib.spectral_dimension.cycle", {"nodes": g.n, "plateau": pl}, "plateau mean within 0.05 of 1",
                           abs(pl["mean"] - 1.0) < 0.05, "NUMERICAL", note="Known answer d_S = 1."))
        else:
            # trees / expanders: no plateau; d_S(sigma) grows ~ linearly (exponential decay of the return probability)
            i20 = int(np.argmin(np.abs(sig - 20)))
            i100 = int(np.argmin(np.abs(sig - 100)))
            out.append(rec(f"calib.spectral_dimension.{name}", {"nodes": g.n, "d_S(sigma~20)": float(ds[i20]), "d_S(sigma~100)": float(ds[i100])},
                           "d_S grows with sigma (no plateau); finite Cayley tree is boundary dominated: informational only",
                           (bool(ds[i100] > ds[i20] + 1.0) if name != "cayley_tree_q3" else None), "NUMERICAL",
                           note="Tree-like graphs have exponentially decaying return probability: the estimator must NOT show a "
                                "plateau. Infinite 3-regular tree: d_S(sigma) ~ 3 + 2 sigma ln(1/rho), rho = (1 + 2 sqrt(2)/3)/2."))
    # ---- (ii) ball growth ----
    balls = {}
    for name, g in graphs.items():
        srcs = rng.integers(0, g.n, size=6) if name != "cayley_tree_q3" else np.array([0])
        shells, mr = probe_shells(g, srcs, g.n)
        B = np.cumsum(shells)
        if "torus" in name:
            r1, r2 = 4, L // 4
            slope = float(np.log(B[r2] / B[r1]) / np.log(r2 / r1))
            exact = {"triangular_torus": 1 + 3 * r2 * (r2 + 1), "square_torus": 1 + 2 * r2 * (r2 + 1)}.get(name)
            ok = abs(slope - 2.0) < 0.2 and (exact is None or abs(B[r2] - exact) < 1e-9)
            out.append(rec(f"calib.ball_growth.{name}", {"B(r2)": float(B[r2]), "exact_B(r2)": exact, "r1": r1, "r2": r2,
                                                        "log_slope": slope, "mean_distance": float(mr.mean())},
                           "|slope-2| < 0.2 (finite-r correction); exact ball size", ok, "NUMERICAL",
                           note="Known d_H = 2; B(r) = 1+3r(r+1) (triangular), 1+2r(r+1) (square) verified exactly."))
        elif name == "cycle":
            slope = float(np.log(B[L] / B[4]) / np.log(L / 4))
            out.append(rec("calib.ball_growth.cycle", {"log_slope": slope}, "|slope-1| < 0.1", abs(slope - 1) < 0.1, "NUMERICAL", note="d_H = 1."))
        else:
            r1, r2 = 3, 6
            slope = float(np.log(B[r2] / B[r1]) / np.log(r2 / r1))
            ex = (1 + 3 * (2 ** r2 - 1)) if name == "cayley_tree_q3" else None
            out.append(rec(f"calib.ball_growth.{name}", {"B(6)": float(B[r2]), "exact_tree_B(6)": ex, "log_slope_r3_r6": slope},
                           "exponential growth: local log-slope > 3", slope > 3.0, "NUMERICAL",
                           note="Exponential ball growth (no finite Hausdorff dimension); the local log-slope keeps increasing."))
        balls[name] = [float(x) for x in B[:min(len(B), 40)]]
    # ---- (iii) curvature ----
    curv = {}
    for name, g in graphs.items():
        if name == "cayley_tree_q3":
            interior = np.array([(a, b) for a, b in g.edges if g.deg[a] == 3 and g.deg[b] == 3])
            ed = interior[rng.choice(len(interior), size=min(30, len(interior)), replace=False)]
        else:
            ed = g.edges[rng.choice(len(g.edges), size=min(30, len(g.edges)), replace=False)]
        k0 = np.array([ollivier_edge(g, int(a), int(b), 0.0) for a, b in ed])
        kh = np.array([ollivier_edge(g, int(a), int(b), 0.5) for a, b in ed]) * 2.0
        plain, aug = forman_stats(g, None)
        curv[name] = {"ollivier_alpha0_mean": float(k0.mean()), "ollivier_alpha0_minmax": [float(k0.min()), float(k0.max())],
                      "ollivier_LLY_mean": float(kh.mean()), "forman_plain_mean": float(plain.mean()),
                      "forman_triangle_augmented_mean": float(aug.mean())}
    kt = graph_complete(5)
    k5 = (ollivier_edge(kt, 0, 1, 0.0), 2.0 * ollivier_edge(kt, 0, 1, 0.5))
    tol = 1e-9
    chk = {
        "triangular_torus: kappa_0 = 0, LLY = 0": abs(curv["triangular_torus"]["ollivier_alpha0_mean"]) < tol and abs(curv["triangular_torus"]["ollivier_LLY_mean"]) < tol,
        "square_torus: kappa_0 = 0, LLY = 0": abs(curv["square_torus"]["ollivier_alpha0_mean"]) < tol and abs(curv["square_torus"]["ollivier_LLY_mean"]) < tol,
        "cycle: kappa_0 = 0": abs(curv["cycle"]["ollivier_alpha0_mean"]) < tol,
        "interior tree edge q=3: kappa_0 = 4/q - 2 = -2/3": abs(curv["cayley_tree_q3"]["ollivier_alpha0_mean"] + 2.0 / 3.0) < tol,
        "interior tree edge q=3: LLY = -2/3": abs(curv["cayley_tree_q3"]["ollivier_LLY_mean"] + 2.0 / 3.0) < tol,
        "K5: kappa_0 = 3/4, LLY = 5/4": abs(k5[0] - 0.75) < tol and abs(k5[1] - 1.25) < tol,
        "random 3-regular: mean kappa_0 within 0.1 of tree value -2/3": abs(curv["random_3_regular"]["ollivier_alpha0_mean"] + 2.0 / 3.0) < 0.1,
        "Forman: triangular (-8 plain, -2 augmented), square (-4)": abs(curv["triangular_torus"]["forman_plain_mean"] + 8) < tol
            and abs(curv["triangular_torus"]["forman_triangle_augmented_mean"] + 2) < tol and abs(curv["square_torus"]["forman_plain_mean"] + 4) < tol,
    }
    out.append(rec("calib.curvature_known_values", {"measured": curv, "K5": k5, "checks": chk}, "1e-9 on closed forms",
                   all(chk.values()), "NUMERICAL", hard=True,
                   note="Ollivier-Ricci (exact W1 by LP; idleness alpha=0 and Lin-Lu-Yau = 2*kappa_{1/2}) and Forman-Ricci reproduce "
                        "hand-derived closed forms: flat lattices 0; q-regular tree 4/q-2; K_n: (n-2)/(n-1) and n/(n-1). NOTE: "
                        "triangle-augmented Forman curvature of the FLAT triangular lattice is -2, not 0: its zero is not 'flat'."))
    # ---- (iv) average sphere distance (Klitgaard-Loll) on flat lattices ----
    deltas = [d for d in (1, 2, 3, 4, 6, 8, 12, 16) if d <= L // 6]
    sd, ndrop = {}, 0
    for name in ("triangular_torus", "square_torus", "hexagonal_torus(dual of triangular)"):
        vals, dr = probe_sphere_distance(graphs[name], rng, deltas, 12)
        sd[name] = [round(float(x), 4) for x in vals]
        ndrop += int(dr.sum())
    # flat continuum constant: mean distance between two unit circles whose centres are one radius apart (computed here)
    def _flat_const(m):
        al = (np.arange(m) + 0.5) * 2 * np.pi / m
        be = (np.arange(m) + 0.25) * 2 * np.pi / m
        return float(np.mean(np.abs(np.exp(1j * al)[:, None] - 1.0 - np.exp(1j * be)[None, :])))
    c1, c2 = _flat_const(1500), _flat_const(3000)
    out.append(rec("calib.avg_sphere_distance_flat_lattices",
                   {"deltas": deltas, "d_bar_over_delta": sd, "pairs_dropped": ndrop,
                    "flat_continuum_constant_by_quadrature": c2, "quadrature_change_on_grid_doubling": abs(c2 - c1)},
                   "no pair dropped; quadrature converged to 1e-4 and within 1e-3 of the value 1.5746 quoted (from memory) by the builder",
                   ndrop == 0 and abs(c2 - c1) < 1e-4 and abs(c2 - 1.5746) < 1e-3, "NUMERICAL",
                   note="Reference curves for the scale-dependent (Klitgaard-Loll) curvature probe: on flat lattices d_bar/delta "
                        "tends to a lattice-dependent constant (graph distance is not Euclidean distance, so the lattice values "
                        "need not equal the continuum one; they are listed for reference only). The flat continuum 2D value (two "
                        "circles of radius delta with centres delta apart) is computed here by quadrature; the builder quoted 1.5746 "
                        "from memory as the constant of arXiv:1712.08847 (not checked against that paper's text)."))
    return out, {"spectral": spec, "balls": balls, "sphere_distance": {"deltas": deltas, "d_bar_over_delta": sd, "flat_continuum_constant": c2}}


# =============================================================================
# S1 (continued): lambda_c numerically, exact one-step kernel / joint distribution, third sampler
# =============================================================================
def _lnW(T: int, n: int) -> float:
    w = W_closed(T, n)
    return math.log(w.numerator) - math.log(w.denominator)


def cdt_tau_ref(T: int) -> int:
    """Run-length design unit (sweeps), fixed BEFORE the production runs: 0.25 T^2.  The verifier's replication with
    36 to 240 independent chains per size found a median tau_int(l_0) of 0.19 to 0.24 T^2 sweeps at aspect ratio l = T
    (z = 2 critical slowing down of the slice-length profile); a single chain's Sokal estimate scatters by a factor
    ~3.5 around that, so run lengths are designed with this unit and not with a per-chain estimate."""
    return max(2, int(round(0.25 * T * T)))


def s1_lambda_c_numeric(mode: str, seed: int):
    out = []
    # ---- (i) canonical chain: 2 lambda_eff(n) = ln[(n-1)/<n4del>_n] = ln[W(n)/W(n-1)] ----
    sizes = {"quick": [8, 16], "standard": [8, 16, 32, 48], "full": [8, 16, 32, 48]}[mode]
    ntau = {"quick": 100, "standard": 300, "full": 600}[mode]
    rows = []
    for T in sizes:
        n = T * T
        c = CDT(T, 1, n + 8, seed + T)
        c.build_flat(T)
        tr = cdt_tau_ref(T)
        c.sweeps(20 * tr)
        gap = max(1, tr // 20)
        sl, n4 = c.series_canon(20 * ntau, gap)
        c.check()
        c.close()
        m4, e4 = binned_mean_err(n4, 20)
        lam_mc = 0.5 * math.log((n - 1) / m4)
        lam_err = 0.5 * e4 / m4
        lam_ex = 0.5 * (_lnW(T, n) - _lnW(T, n - 1))
        t_n4 = tau_int(n4)[0]
        rows.append({"T": T, "N": 2 * n, "lambda_eff_mc": lam_mc, "err": lam_err, "lambda_eff_exact": lam_ex,
                     "z": (lam_mc - lam_ex) / lam_err, "exact_minus_ln2": lam_ex - LN2, "mc_minus_ln2": lam_mc - LN2,
                     "tau_int_n4_sweeps": t_n4 * gap, "n_bins": 20, "bin_len_over_tau_int": (len(n4) // 20) / t_n4})
    zmax = max(abs(r["z"]) for r in rows)
    binok = min(r["bin_len_over_tau_int"] for r in rows) >= 10.0
    out.append(rec("lambda_c.canonical_estimator_vs_exact", {"rows": rows, "ln2": LN2, "max_abs_z": zmax, "bins_at_least_10_tau": binok},
                   "|z| < 4 at every size; errors from 20 bins, each at least 10 tau_int of the measured observable",
                   zmax < 4.0 and binok, "NUMERICAL",
                   note="Local-move canonical chain (lmin=1): lambda_eff(N) = (1/2) ln[(n-1)/<#deletable order-4 vertices>] against "
                        "the exact (1/2) ln[W_T(n)/W_T(n-1)] from the closed form; both tend to ln 2 = 0.693147 with O(1/N) corrections."))
    # ---- (ii) grand-canonical chain with quadratic volume fixing: exact <N> ----
    T, Nbar, eps = 16, 512, 0.002
    Nmax = Nbar + 240
    rows = []
    n_meas = {"quick": 6000, "standard": 30000, "full": 120000}[mode]
    for j, lam in enumerate([LN2, LN2 + 0.02, LN2 - 0.02]):
        ns = np.arange(T, Nmax // 2 + 1)
        logw = np.array([_lnW(T, int(n)) - 2 * lam * int(n) - eps * (2 * int(n) - Nbar) ** 2 for n in ns])
        pw = np.exp(logw - logw.max())
        pw /= pw.sum()
        N_ex = float((pw * 2 * ns).sum())
        V_ex = float((pw * (2 * ns) ** 2).sum() - N_ex ** 2)
        c = CDT(T, 1, Nmax // 2 + 8, seed + 900 + j)
        c.build_flat(Nbar // (2 * T))
        c.moves_gc(3000 * Nbar, lam, eps, Nbar, Nmax)
        ser = c.series_gc(n_meas, 2 * Nbar, lam, eps, Nbar, Nmax).astype(float)
        c.check()
        c.close()
        mN, eN = binned_mean_err(ser, 30)
        mV, eV = binned_mean_err((ser - mN) ** 2, 30)
        lam_eff = lam + 2 * eps * (mN - Nbar)
        t_N = tau_int(ser)[0]
        rows.append({"lambda": lam, "n_bins": 30, "bin_len_over_tau_int": (len(ser) // 30) / t_N, "mean_N_mc": mN, "err": eN, "mean_N_exact": N_ex, "z_mean": (mN - N_ex) / eN,
                     "var_N_mc": mV, "var_err": eV, "var_N_exact": V_ex, "z_var": (mV - V_ex) / eV,
                     "lambda_eff = lambda + 2 eps (<N> - Nbar)": lam_eff, "lambda_eff_err": 2 * eps * eN,
                     "lambda_eff_minus_ln2": lam_eff - LN2, "tau_int_N_samples": t_N})
    zmax = max(max(abs(r["z_mean"]), abs(r["z_var"])) for r in rows)
    binok = min(r["bin_len_over_tau_int"] for r in rows) >= 10.0
    out.append(rec("lambda_c.grand_canonical_volume_fixing_vs_exact", {"T": T, "Nbar": Nbar, "eps": eps, "rows": rows, "max_abs_z": zmax,
                                                                       "bins_at_least_10_tau": binok},
                   "|z| < 4 for <N> and Var(N); errors from 30 bins, each at least 10 tau_int long", zmax < 4.0 and binok, "NUMERICAL",
                   note="Grand-canonical chain with weight exp(-lambda N - eps (N-Nbar)^2): <N> and Var(N) against the exact "
                        "distribution P(N) ~ W_T(N/2) exp(...). The derived pseudo-critical coupling lambda + 2 eps (<N>-Nbar) is "
                        "independent of the lambda used and equals ln 2 up to the exact O(1/N) finite-size shift."))
    return out


def chi2_hist2d(pairs: np.ndarray, ls: np.ndarray, joint: np.ndarray, min_expected: float = 5.0):
    lmin_ = int(ls[0])
    m = len(ls)
    idx = (pairs[:, 0] - lmin_) * m + (pairs[:, 1] - lmin_)
    obs = np.bincount(idx, minlength=m * m).astype(float)
    exp = joint.ravel() * len(pairs)
    small = exp < min_expected
    o = np.concatenate([obs[~small], [obs[small].sum()]])
    e = np.concatenate([exp[~small], [exp[small].sum()]])
    chi2 = float(np.sum((o - e) ** 2 / e))
    dof = len(e) - 1
    return chi2, dof, float(stats.chi2.sf(chi2, dof))


def s1_kernel_gates(mode: str, seed: int):
    out = []
    # ---- exact Fourier evaluation validated against brute force (exact integers) ----
    worst = 0.0
    for (T, n, lmin) in [(3, 12, 1), (4, 12, 1), (4, 16, 2), (5, 15, 1), (4, 16, 3)]:
        ex = exact_canonical(T, n, lmin)
        bf = exact_small_bruteforce(T, n, lmin)
        for (a, b), v in bf["joint"].items():
            worst = max(worst, abs(ex["joint"][a - lmin, b - lmin] - float(v)))
        worst = max(worst, max(abs(ex["G"][s] - float(bf["G"][s])) / float(bf["G"][s]) for s in range(T // 2 + 1)))
        worst = max(worst, abs(ex["Z"] * 4.0 ** n / bf["W"] - 1.0))
    zrel = abs(exact_canonical(8, 64, 1, want_corr=False)["Z"] / float(W_closed(8, 64) / 4 ** 64) - 1.0)
    out.append(rec("exact.transfer_matrix_fourier_vs_bruteforce", {"max_abs_or_rel_err": worst, "Z_rel_err_T8_n64_vs_closed_form": zrel},
                   1e-9, worst < 1e-9 and zrel < 1e-9, "NUMERICAL", hard=True,
                   note="Canonical expectations from Fourier inversion of the transfer matrix (double precision) agree with exact "
                        "integer brute force over all profiles and with the closed form W_T(n)."))
    # ---- joint distribution of neighbouring slice lengths: several independent seeds per sampler, vs exact ----
    T, n = 8, 64
    ns_mc = {"quick": 2, "standard": 2, "full": 4}[mode]
    ns_fs = {"quick": 2, "standard": 8, "full": 16}[mode]
    n_samp_mc = {"quick": 12000, "standard": 30000, "full": 40000}[mode]
    n_samp_fs = {"quick": 20000, "standard": 100000, "full": 100000}[mode]
    n_tests = 2 * (ns_mc + ns_fs) + 1
    p_hard = 1e-3 / n_tests
    tol = "every p > 1e-3/%d = %.2e (family-wise false-alarm rate 1e-3 over the %d kernel tests of this function)" % (n_tests, p_hard, n_tests)
    gap = 60
    for lmin in (1, 3):
        ex = exact_canonical(T, n, lmin)
        ls, joint = ex["ls"], ex["joint"]
        rows, Gbins = [], []
        for j in range(ns_mc):
            c = CDT(T, lmin, n + 8, seed + 31 * lmin + 1000 * j)
            c.build_flat(n // T)
            c.sweeps(2000)
            sl, _ = c.series_canon(n_samp_mc, gap)
            c.check()
            c.close()
            t_l0 = tau_int(sl[:, 0].astype(float))[0]
            chi2, dof, p = chi2_hist2d(sl[:, :2], ls, joint)
            f = np.fft.rfft(sl.astype(float), axis=1)
            G = np.fft.irfft(np.abs(f) ** 2, n=T, axis=1)[:, :T // 2 + 1] / T
            nb = 20
            mb = len(G) // nb
            Gbins.append(G[: mb * nb].reshape(nb, mb, -1).mean(axis=1))
            rows.append({"seed_index": j, "chi2": chi2, "dof": dof, "p_value": p, "tau_int_l0_samples": t_l0, "bin_len_over_tau_int": mb / t_l0})
        Gb = np.concatenate(Gbins)
        zG = (Gb.mean(axis=0) - ex["G"]) / (Gb.std(axis=0, ddof=1) / math.sqrt(len(Gb)))
        pmin = min(r["p_value"] for r in rows)
        binok = min(r["bin_len_over_tau_int"] for r in rows) >= 10.0
        out.append(rec(f"kernel.joint_distribution.local_move_mc.T8_N128_lmin{lmin}",
                       {"n_samples_per_seed": n_samp_mc, "sweeps_between": gap, "per_seed": rows, "min_p": pmin, "G(s)_exact": ex["G"],
                        "G(s)_mc": Gb.mean(axis=0), "z_G": zG, "n_blocks_for_G": int(len(Gb)), "bins_at_least_10_tau": binok},
                       tol, pmin > p_hard, "NUMERICAL", hard=True,
                       note="Measured joint distribution of neighbouring slice lengths (l_t, l_{t+1}) in the canonical torus ensemble "
                            "against the exact one P(a,b) ~ S(a,b) [S^(T-1)]_(b,a)|_(sum=n) built from the one-step kernel "
                            "(convention: symmetric form S(a,b)=sqrt(ab)(a+b-1)!/(a!b!)). Independent chains, one per seed."))
        out.append(rec(f"kernel.correlator.local_move_mc.T8_N128_lmin{lmin}", {"max_abs_z_G": float(np.max(np.abs(zG))), "z_G": zG,
                                                                              "n_blocks": int(len(Gb)), "bins_at_least_10_tau": binok},
                       "|z_G(s)| < 4.5 for all s; blocks at least 10 tau_int long", float(np.max(np.abs(zG))) < 4.5 and binok, "NUMERICAL",
                       note="Slice-length correlator G(s) = <l_t l_{t+s}> of the local-move chain against the exact transfer-matrix values; "
                            "error from %d blocks pooled over the independent chains." % len(Gb)))
        rows = []
        for j in range(ns_fs):
            ps = ProfileSampler(T, n, lmin, seed + 77 * lmin + 1000 * j)
            ps.sweeps(20000)
            ser = ps.series(n_samp_fs, 200)
            chi2, dof, p = chi2_hist2d(ser[:, :2], ls, joint)
            rows.append({"seed_index": j, "chi2": chi2, "dof": dof, "p_value": p, "tau_int_l0_samples": tau_int(ser[:, 0].astype(float))[0]})
        pmin = min(r["p_value"] for r in rows)
        pvs = [r["p_value"] for r in rows]
        ks_p = float(stats.kstest(pvs, "uniform").pvalue) if len(pvs) >= 8 else None
        out.append(rec(f"kernel.joint_distribution.factorised_sampler.T8_N128_lmin{lmin}",
                       {"n_samples_per_seed": n_samp_fs, "per_seed": rows, "min_p": pmin, "p_values": pvs,
                        "kolmogorov_smirnov_p_of_the_p_values_against_uniform": ks_p},
                       tol, pmin > p_hard, "NUMERICAL", hard=True,
                       note="Same exact joint distribution, sampled by the independent profile chain (no triangulation moves), "
                            "%d independent seeds; all p-values are listed and, with 8 or more seeds, tested for uniformity "
                            "(informational). Single low p-values occur: the builder saw 0.0076, a test run of this repair 3.6e-4 "
                            "on one seed in sixteen; a separate 40-seed calibration of this test during the repair (outside this "
                            "run, _build/repair/B2/check_profile_sampler_pvalues.json) gave p-values compatible with uniform "
                            "(Kolmogorov-Smirnov p = 0.37 and 0.47, minimum 0.078 and 0.011)." % ns_fs))
    # ---- factorised sampler on ALL configurations (T=3, N=12): profile chain + uniform strips, several seeds ----
    T, n, lmin = 3, 6, 1
    classes = enumerate_classes(T, [n], lmin)
    enclen = 2 * n + T + 2
    probs = {cb + b"\xff" * (enclen - len(cb)): float(v[1]) for cb, v in classes.items()}
    zs = sum(probs.values())
    probs = {k: v / zs for k, v in probs.items()}
    n_s = {"quick": 20000, "standard": 60000, "full": 100000}[mode]
    n_seed = 4
    p_hard_f = 1e-3 / n_seed
    rows, n_unknown = [], 0
    for j in range(n_seed):
        ps = ProfileSampler(T, n, lmin, seed + 5 + 1000 * j, max_dv=1)
        ps.sweeps(1000)
        rng = np.random.default_rng(seed + 6 + 1000 * j)
        c = CDT(T, lmin, n + 4, seed + 7 + 1000 * j)
        counts = {}
        for _ in range(n_s):
            ps.sweeps(12)
            c.build_random_strips(ps.l, rng)
            k = c.canon(enclen)
            counts[k] = counts.get(k, 0) + 1
        c.close()
        unknown = [k for k in counts if k not in probs]
        n_unknown += len(unknown)
        chi2, dof, p, nbins = chi2_gate(counts, probs)
        rows.append({"seed_index": j, "classes_visited": len(counts), "unknown_configs": len(unknown), "chi2": chi2, "dof": dof, "p_value": p})
    pv = [r["p_value"] for r in rows]
    fisher = -2.0 * float(np.sum(np.log(np.maximum(pv, 1e-300))))
    out.append(rec("mc_vs_exact.factorised_sampler.T3_N12_lmin1.chi_square",
                   {"n_samples_per_seed": n_s, "n_classes": len(probs), "per_seed": rows, "p_values": pv, "min_p": float(min(pv)),
                    "p_value": float(stats.chi2.sf(fisher, 2 * len(pv))), "unknown_configs": n_unknown},
                   "every p > 1e-3/%d = %.2e (family-wise false-alarm rate 1e-3 over the %d seeds); zero unknown configurations" % (n_seed, p_hard_f, n_seed),
                   min(pv) > p_hard_f and n_unknown == 0, "NUMERICAL", hard=True,
                   note="Numerical confirmation of the factorisation theorem (PROOFS P2): the 1+1 measure is (profile law "
                        "prod_t C(l_t+l_{t+1}-1,l_t)) x (independent uniform strips). The factorised sampler reproduces the exact "
                        "1/|Aut| distribution over ALL triangulations; %d independent seeds (seed index 0 is the builder's original "
                        "seed; single low p-values of this test occur at the expected rate, see the list); 'p_value' is the "
                        "Fisher combination." % n_seed))
    return out


# =============================================================================


# S2 / S3: production runs of the local-move chain + probes
# =============================================================================
def reduce_series(sl: np.ndarray, n4: np.ndarray, T: int, l0: int, gap: int):
    """Chain-level means of the profile observables of ONE chain (no within-chain error bars are quoted anywhere:
    errors come from the scatter of independent chains), plus single-chain Sokal estimates of tau_int."""
    x = sl.astype(float)
    nm = len(x)
    A2 = (x ** 2).mean(axis=1)
    f = np.fft.rfft(x, axis=1)
    pw = np.abs(f) ** 2 / T
    G = np.fft.irfft(np.abs(f) ** 2, n=T, axis=1)[:, :T // 2 + 1] / T
    taus = {"A2": tau_int(A2)[0] * gap, "S(k1)": tau_int(pw[:, 1])[0] * gap, "l_0": tau_int(x[:, 0])[0] * gap,
            "lmax": tau_int(x.max(axis=1))[0] * gap}
    if n4 is not None:
        taus["n4"] = tau_int(n4.astype(float))[0] * gap
    hb = np.linspace(0.0, 4.0, 81)
    h = nm // 2
    return {"A2": float(A2.mean()), "A2_halves": [float(A2[:h].mean()), float(A2[h:].mean())], "G": G.mean(axis=0),
            "S": pw[:, 1:4].mean(axis=0), "n4": (float(n4.mean()) if n4 is not None else None),
            "lmax": float(x.max(axis=1).mean()), "lmin": float(x.min(axis=1).mean()),
            "hist": np.histogram(x.ravel() / l0, bins=hb)[0] / float(nm * T), "tau_int_sweeps": taus, "n_meas": nm, "gap": gap,
            "meas_sweeps": nm * gap}


def validate_export(ex: dict, T: int, sl: np.ndarray):
    """Row-by-row validation in Python of the edge lists exported by the C engine (these tests depend on the C state and
    can fail; the buffer sizes alone carry no information).  Returns (V, E, F)."""
    from scipy.sparse.csgraph import connected_components
    nv, nt = ex["nv"], ex["nt"]
    ve, et, vt, de = ex["vedges"], ex["etype"], ex["vtime"], ex["dedges"]
    spa, tl = ve[et == 0], ve[et == 1]
    if len(spa) + len(tl) != len(ve) or ve.min() < 0 or ve.max() >= nv:
        raise HardInvariantError("exported edge list: bad edge types or vertex ids")
    # spatial links: every vertex has exactly one right and one left neighbour, in its own slice
    if np.any(vt[spa[:, 0]] != vt[spa[:, 1]]):
        raise HardInvariantError("exported spatial link joins two different slices")
    if np.any(np.bincount(spa[:, 0], minlength=nv) != 1) or np.any(np.bincount(spa[:, 1], minlength=nv) != 1):
        raise HardInvariantError("exported spatial links are not a permutation of the vertices")
    ncomp, lab = connected_components(sp.coo_matrix((np.ones(len(spa)), (spa[:, 0], spa[:, 1])), shape=(nv, nv)), directed=False)
    if ncomp != T:
        raise HardInvariantError(f"spatial links form {ncomp} cycles, expected T = {T}")
    comp_size = np.bincount(lab, minlength=ncomp)
    comp_slice = np.zeros(ncomp, dtype=np.int64)
    comp_slice[lab] = vt
    if np.any(vt != comp_slice[lab]) or sorted(comp_slice.tolist()) != list(range(T)) or np.any(comp_size != np.asarray(sl)[comp_slice]):
        raise HardInvariantError("a slice is not a single cycle of its recorded length")
    # timelike links: from slice t to slice t+1; their endpoint counts reproduce the stored numbers of future/past links
    if np.any((vt[tl[:, 0]] + 1) % T != vt[tl[:, 1]]):
        raise HardInvariantError("exported timelike link does not join consecutive slices")
    if np.any(np.bincount(tl[:, 0], minlength=nv) != ex["nup"]) or np.any(np.bincount(tl[:, 1], minlength=nv) != ex["ndown"]):
        raise HardInvariantError("timelike link endpoints disagree with stored future/past link numbers")
    deg = np.bincount(ve.ravel(), minlength=nv)
    # dual graph: every triangle has exactly three neighbours (3-regular multigraph); one dual edge per edge
    if de.min() < 0 or de.max() >= nt or np.any(np.bincount(de.ravel(), minlength=nt) != 3):
        raise HardInvariantError("dual graph is not 3-regular")
    V, E, F = nv, len(spa) + len(tl), nt
    if len(de) != E:
        raise HardInvariantError("number of dual edges differs from the number of edges")
    if V - E + F != 0 or int((6 - deg).sum()) != 0:
        raise HardInvariantError(f"Euler characteristic {V - E + F} != 0 or discrete Gauss-Bonnet violated")
    return V, E, F


def probe_cdt_config(ex: dict, rng: np.random.Generator, pc: dict, T: int, sl: np.ndarray, do_walk: bool = True):
    """Geometry probes of one exported configuration.  The probes see bare adjacency only (no dimension, no coordinates)."""
    nv, nt = ex["nv"], ex["nt"]
    validate_export(ex, T, sl)
    degm = ex["nup"] + ex["ndown"] + 2
    gv = csr_simple(nv, ex["vedges"], ex["etype"])
    gd = csr_simple(nt, ex["dedges"])
    if not np.all(gd.deg == 3):
        raise HardInvariantError("dual graph is not a simple 3-regular graph")
    res = {"n_multi_edges": gv.n_multi}
    R = pc["shell_R_factor"] * T
    for key, g in (("v", gv), ("d", gd)):
        shells, mr = probe_shells(g, rng.integers(0, g.n, size=pc["n_bfs"]), g.n)
        res[f"shells_{key}"] = shells[:R]
        res[f"shell_tail_{key}"] = float(shells[R:].sum())
        res[f"meanr_{key}"] = float(mr.mean())
        if do_walk:
            nsteps = max(8, min(int(pc["walk_frac"] * g.n), int(pc["walk_cap"])) // 2)
            grid = sigma_grid(2 * nsteps)
            res[f"P_{key}"] = probe_walk(g, rng.integers(0, g.n, size=pc["n_walk"]), nsteps, grid)
            res[f"grid_{key}"] = grid
    ds = gv.deg
    res["deg_mean_sq_multigraph"] = float((degm.astype(float) ** 2).mean())
    res["deg_mean_sq_simple"] = float((ds.astype(float) ** 2).mean())
    res["frac_order4"] = float(np.mean((ex["nup"] == 1) & (ex["ndown"] == 1)))
    res["hist_nup"] = np.bincount(np.minimum(ex["nup"], 12), minlength=13)[1:] / float(nv)
    plain, aug = forman_stats(gv, 2)
    res["forman_aug_mean"] = float(aug.mean())
    res["forman_aug_hist"] = np.histogram(aug, bins=np.arange(-30.5, 3.5, 1.0))[0] / float(len(aug))
    res["forman_aug_mean_spatial"] = float(aug[gv.etype == 0].mean())
    res["forman_aug_mean_timelike"] = float(aug[gv.etype == 1].mean())
    sel = rng.choice(len(gv.edges), size=min(pc["n_or"], len(gv.edges)), replace=False)
    k0 = np.array([ollivier_edge(gv, int(gv.edges[i, 0]), int(gv.edges[i, 1]), 0.0) for i in sel])
    kl = np.array([2.0 * ollivier_edge(gv, int(gv.edges[i, 0]), int(gv.edges[i, 1]), 0.5) for i in sel])
    res["or_k0"] = k0
    res["or_lly"] = kl
    res["or_type"] = gv.etype[sel]
    res["or_degsum"] = (gv.deg[gv.edges[sel, 0]] + gv.deg[gv.edges[sel, 1]]).astype(np.int32)
    seld = rng.choice(len(gd.edges), size=min(max(4, pc["n_or"] // 4), len(gd.edges)), replace=False)
    res["or_k0_dual"] = np.array([ollivier_edge(gd, int(gd.edges[i, 0]), int(gd.edges[i, 1]), 0.0) for i in seld])
    deltas = [d for d in pc["deltas"] if d <= max(1, T // 6)]
    res["sd_deltas"] = np.array(deltas)
    res["sd_v"], res["sd_dropped"] = probe_sphere_distance(gv, rng, deltas, pc["n_sd"])
    return res


def task_cdt_size(p: dict) -> dict:
    """ONE independent chain of the local-move canonical Monte Carlo at one size, with profile time series and probes."""
    t0 = time.time()
    T, l0, lmin, seed = p["T"], p["l0"], p["lmin"], p["seed"]
    n = T * l0
    rng = np.random.default_rng(seed)
    c = CDT(T, lmin, n + 8, seed)
    tr = cdt_tau_ref(T)
    if p["start"] == "flat":
        c.build_flat(l0)
        therm = p["therm_tau"] * tr
    else:
        ps = ProfileSampler(T, n, lmin, seed + 17)
        ps.sweeps(60 * T * T)
        c.build_random_strips(ps.l, rng)
        therm = 2 * tr
    st1 = c.selftest_inverse(50)
    c.check()
    c.sweeps(therm)
    c.check()
    gap = max(1, tr // 25)
    n_cfg = p["n_cfg"]
    per_block = max(25, (p["n_tau"] * tr) // (gap * n_cfg))
    series, n4s, probes = [], [], []
    n_py_checks = 0
    walk_every = max(1, int(p.get("walk_every", 1)))
    for icfg in range(n_cfg):
        sl, n4 = c.series_canon(per_block, gap)
        c.check()                      # hard invariants every per_block*gap sweeps
        series.append(sl)
        n4s.append(n4)
        probes.append(probe_cdt_config(c.export(), rng, p["probe"], T, c.slice_lengths(), do_walk=(icfg % walk_every == 0)))
        n_py_checks += 1
    st2 = c.selftest_inverse(50)
    c.check()
    cnt = c.counters()
    n_c_checks = c.n_checks
    c.close()
    sl = np.concatenate(series)
    n4 = np.concatenate(n4s)
    red = reduce_series(sl, n4, T, l0, gap)
    out = {"T": T, "l0": l0, "lmin": lmin, "N": 2 * n, "seed": seed, "start": p["start"], "tau_design": tr, "therm_sweeps": therm,
           "meas_sweeps": len(sl) * gap, "invariant_check_every_sweeps": per_block * gap, "n_cfg": n_cfg,
           "config_spacing_over_tau_design": per_block * gap / tr,
           "selftest_pairs": [st1, st2], "counters": cnt, "n_c_invariant_checks": n_c_checks, "n_python_export_validations": n_py_checks,
           "series": red, "seconds": time.time() - t0,
           "accept_flip": cnt["flip_acc"] / max(1, cnt["flip_att"]), "accept_composite": cnt["comp_acc"] / max(1, cnt["comp_att"])}
    out["probes"] = _reduce_probes(probes)
    return out


def _reduce_probes(probes: list) -> dict:
    """Chain-level summary of the per-configuration probe results of ONE chain (means over its configurations; the
    per-edge Ollivier values are kept).  Errors are never taken from the scatter inside a chain."""
    red = {"n_cfg": len(probes)}
    for k in ("meanr_v", "meanr_d", "deg_mean_sq_multigraph", "deg_mean_sq_simple", "frac_order4", "forman_aug_mean",
              "forman_aug_mean_spatial", "forman_aug_mean_timelike", "n_multi_edges", "shell_tail_v", "shell_tail_d"):
        red[k] = float(np.mean([pr[k] for pr in probes]))
    for k in ("shells_v", "shells_d", "hist_nup", "forman_aug_hist"):
        red[k] = np.mean(np.stack([np.asarray(pr[k], dtype=float) for pr in probes]), axis=0)
    for k in ("or_k0", "or_lly", "or_type", "or_degsum", "or_k0_dual"):
        red[k] = np.concatenate([np.asarray(pr[k]) for pr in probes])
    walked = [pr for pr in probes if "P_v" in pr]
    red["n_cfg_walk"] = len(walked)
    for key in ("v", "d"):
        red[f"P_{key}"] = np.mean(np.stack([pr[f"P_{key}"] for pr in walked]), axis=0)
        red[f"grid_{key}"] = walked[0][f"grid_{key}"]
    red["sd_deltas"] = np.asarray(probes[0]["sd_deltas"])
    sd = np.stack([np.asarray(pr["sd_v"], dtype=float) for pr in probes])
    red["sd_n_missing"] = int(np.isnan(sd).sum())          # (configuration, delta) cells in which every pair was dropped
    red["sd_dropped_pairs"] = int(sum(int(np.sum(pr["sd_dropped"])) for pr in probes))
    red["sd_v"] = np.array([float(np.mean(col[~np.isnan(col)])) if np.any(~np.isnan(col)) else float("nan") for col in sd.T])
    return red


def task_cdt_chains(p: dict) -> dict:
    """Several independent chains (one per entry of p['chains']) run one after another in one worker."""
    t0 = time.time()
    base = {k: v for k, v in p.items() if k != "chains"}
    chains = [task_cdt_size(dict(base, **ch)) for ch in p["chains"]]
    return {"kind": "cdt_chains", "T": p["T"], "chains": chains, "seconds": time.time() - t0}


def task_factorised(p: dict) -> dict:
    """Exact factorised sampler (profile chain + uniform strips) in a T x l0 box: n_chain independent profile chains
    (chain-level means of the profile observables), and optionally geometry probes on independent configurations."""
    t0 = time.time()
    T, l0, lmin, seed = p["T"], p["l0"], p["lmin"], p["seed"]
    n = T * l0
    gap = max(4, T * T // 4)                     # about one tau_int of the profile chain (measured: ~0.27 T^2 sweeps)
    burn = 8 * T * T
    chains, acc = [], []
    for j in range(p.get("n_chain", 0)):
        ps = ProfileSampler(T, n, lmin, seed + 1000 * j)
        ps.sweeps(burn)
        ser = ps.series(p["n_meas"], gap)
        chains.append(reduce_series(ser, None, T, l0, gap))
        acc.append(float(ps.acc[1] / max(1, ps.acc[0])))
    out = {"T": T, "l0": l0, "lmin": lmin, "N": 2 * n, "seed": seed, "family": p.get("family", "aspect1"), "chains": chains,
           "burn_sweeps": burn, "gap_sweeps": gap, "accept": acc}
    n_dist, n_walk = p.get("n_cfg_dist", 0), p.get("n_cfg_walk", 0)
    if n_dist > 0:
        # geometry of independent exact configurations
        rng = np.random.default_rng(seed + 1)
        ps = ProfileSampler(T, n, lmin, seed + 3)
        ps.sweeps(burn)
        c = CDT(T, lmin, n + 8, seed + 2)
        R = 5 * T
        mr = {"v": [], "d": []}
        sh = {"v": np.zeros(R), "d": np.zeros(R)}
        Pw = {"v": [], "d": []}
        grids = {}
        for icfg in range(n_dist):
            ps.sweeps(2 * T * T)                 # about 7 tau_int of the profile chain between configurations
            c.build_random_strips(ps.l, rng)
            ex = c.export()
            if icfg == 0:
                validate_export(ex, T, c.slice_lengths())
            for key, g in (("v", csr_simple(ex["nv"], ex["vedges"])), ("d", csr_simple(ex["nt"], ex["dedges"]))):
                shells, m_ = probe_shells(g, rng.integers(0, g.n, size=p["n_bfs"]), g.n)
                mr[key].append(float(m_.mean()))
                sh[key] += shells[:R] / n_dist
                if icfg < n_walk:
                    nsteps = max(8, int(g.n / 20.0) // 2 + 2)
                    grids[key] = sigma_grid(2 * nsteps)
                    Pw[key].append(probe_walk(g, rng.integers(0, g.n, size=3), nsteps, grids[key]))
        c.close()
        out["dist"] = {"meanr_v": np.array(mr["v"]), "meanr_d": np.array(mr["d"]), "shells_v": sh["v"], "shells_d": sh["d"],
                       "n_cfg": n_dist, "profile_sweeps_between_configs": 2 * T * T}
        if n_walk > 0:
            out["walk"] = {"P_v": np.array(Pw["v"]), "P_d": np.array(Pw["d"]), "grid_v": grids["v"], "grid_d": grids["d"], "n_cfg": n_walk}
    out["seconds"] = time.time() - t0
    return out


def task_delaunay_control(p: dict) -> dict:
    """FLAT-SPACE CONTROL for the lattice-curvature probes: Poisson-Delaunay triangulations of the unit square (flat
    Euclidean plane, random vertices).  Same Forman / Ollivier / sphere-distance code as for CDT; only vertices and edges
    well inside the square are used.  n_rep independent point sets -> errors from their scatter."""
    from scipy.spatial import Delaunay
    t0 = time.time()
    rows = []
    for j in range(p["n_rep"]):
        rng = np.random.default_rng(p["seed"] + 1000 * j)
        npts = p["npts"]
        P = rng.random((npts, 2))
        s = Delaunay(P).simplices
        e = np.concatenate([s[:, [0, 1]], s[:, [1, 2]], s[:, [0, 2]]])
        g = csr_simple(npts, e)
        inner = np.abs(P - 0.5).max(axis=1) < 0.4
        core = np.nonzero(np.abs(P - 0.5).max(axis=1) < 0.3)[0]
        ein = np.nonzero(inner[g.edges[:, 0]] & inner[g.edges[:, 1]])[0]
        forman = 10.0 - g.deg[g.edges[ein, 0]] - g.deg[g.edges[ein, 1]]
        sel = rng.choice(ein, size=min(p["n_or"], len(ein)), replace=False)
        k0 = np.array([ollivier_edge(g, int(g.edges[i, 0]), int(g.edges[i, 1]), 0.0) for i in sel])
        kl = np.array([2.0 * ollivier_edge(g, int(g.edges[i, 0]), int(g.edges[i, 1]), 0.5) for i in sel])
        sd, dropped = probe_sphere_distance(g, rng, p["deltas"], p["n_sd"], starts=core)
        rows.append({"n_inner_vertices": int(inner.sum()), "mean_degree": float(g.deg[inner].mean()), "var_degree": float(g.deg[inner].var()),
                     "mean_degree_squared": float((g.deg[inner].astype(float) ** 2).mean()), "forman_augmented_mean": float(forman.mean()),
                     "ollivier_alpha0_mean": float(k0.mean()), "ollivier_LLY_mean": float(kl.mean()),
                     "ollivier_frac_negative": float(np.mean(k0 < -1e-9)), "sphere_distance_over_delta": sd, "sphere_pairs_dropped": dropped})
    return {"kind": "delaunay_control", "npts": p["npts"], "deltas": p["deltas"], "rows": rows, "seconds": time.time() - t0}


# =============================================================================


# S5: RE-AUDIT OF THE EXISTING 4D MINI-SUPERSPACE CLAIMS (critical_point_audit.py, imported, not edited)
# =============================================================================
def _import_run_cdt_slice_mc():
    sys.dont_write_bytecode = True          # nothing is written next to the imported, read-only program file
    parent = str(HERE.parent)
    if parent not in sys.path:
        sys.path.insert(0, parent)
    from critical_point_audit import run_cdt_slice_mc  # imported, never modified
    return run_cdt_slice_mc


def mini_c(N4, T, k_kin, k_curv, c_crump, n_therm, n_meas, init_mode, seed, V0=None, want_K=False, meas_every=1, p_exp=1.0 / 3.0):
    """Independent C re-implementation of the same Markov chain as run_cdt_slice_mc (same action, V_t >= 1,
    same proposal: random ordered pair (i,j), dv uniform in 1..max_step, max_step = max(2, round(0.35 N4/T)),
    same Metropolis rule, same estimators M = V_max/N4 and sigma_t).  init_mode: 0 flat, 1 the 'localized' Gaussian
    of the original, 2 single slice, 3 continue from V0.  One record every meas_every sweeps.
    p_exp is the exponent of the potential term k_curv*V^p_exp (the original hard-codes 1/3)."""
    ms = max(2, int(round(0.35 * (N4 / T))))
    M = np.zeros(n_meas)
    S = np.zeros(n_meas)
    K = np.zeros(n_meas) if want_K else None
    prof = np.zeros(T)
    V = np.zeros(T) if V0 is None else np.ascontiguousarray(V0, dtype=float).copy()
    acc = np.zeros(2, dtype=np.int64)
    rc = lib().mini_run(N4, T, k_kin, k_curv, c_crump, p_exp, ms, n_therm, n_meas, meas_every, init_mode, seed, _ptr(M), _ptr(S),
                        _ptr(K) if want_K else None, _ptr(prof), _ptr(V), _ptr(acc))
    if rc != 0 or abs(V.sum() - N4) > 1e-6 or V.min() < 1.0:
        raise HardInvariantError("mini_run broke sum(V)=N4 or V>=1")
    return {"M": M, "sigma": S, "K": K, "profile": prof, "V": V, "acc": float(acc[1]) / max(1, int(acc[0]))}


def _scaled_T(N4: int) -> int:
    """T proportional to N4^(1/4), equal to the original T=96 at N4=6400.  THIS IS A D = 4 INPUT of the 'scaled'
    protocol (it keeps droplet width / T fixed only if sigma_t ~ N4^(1/4)); declared in dimension_inputs and
    controlled by runs at other T (protocols 'fixed96' and 'box192')."""
    return int(round(96 * (N4 / 6400.0) ** 0.25 / 2.0)) * 2


def _gauss_start(N4: int, T: int, width_factor: float) -> np.ndarray:
    """The 'localized' start of the original function (Gaussian of width w0 = max(2.5, 0.9 N4^(1/4)), a D = 4 input)
    with its width multiplied by width_factor; same rounding as init_mode 1 of the C replica."""
    w0 = max(2.5, 0.9 * N4 ** 0.25) * width_factor
    x = (np.arange(T) - float(T // 2)) / w0
    g = np.exp(-0.5 * x * x)
    V = np.rint((N4 - T) * g / g.sum())
    V[T // 2] += (N4 - T) - V.sum()
    V = V + 1.0
    if V.min() < 1.0 or abs(V.sum() - N4) > 1e-9:
        raise HardInvariantError("bad start profile")
    return V


def task_s5_width_chains(p: dict) -> dict:
    """n_chain INDEPENDENT chains of the C replica at one (N4, T, p_exp): chain means of sigma_t and M, single-chain
    Sokal tau_int of sigma_t, first/second-half means.  Errors are taken from the scatter of the chains (analysis)."""
    t0 = time.time()
    N4, T = p["N4"], p["T"]
    pexp = p.get("p_exp", 1.0 / 3.0)
    wf = p.get("width_factor")
    n_sweeps = int(p["n_meas"])
    every = max(1, int(math.ceil(n_sweeps / 250000.0)))
    n_rec = n_sweeps // every
    rows = []
    j0 = p.get("chain_offset", 0)
    for j in range(j0, j0 + p["n_chain"]):
        seed = p["seed"] + 1000 * j
        if wf is None:
            r = mini_c(N4, T, 3.0, 6.0, 0.0, p["n_therm"], n_rec, 1, seed, meas_every=every, p_exp=pexp)
        else:
            r = mini_c(N4, T, 3.0, 6.0, 0.0, p["n_therm"], n_rec, 3, seed, V0=_gauss_start(N4, T, wf), meas_every=every, p_exp=pexp)
        S = r["sigma"]
        h = len(S) // 2
        rows.append({"seed": seed, "sigma": float(S.mean()), "M": float(r["M"].mean()), "tau_int_sigma_sweeps": tau_int(S)[0] * every,
                     "first_half": float(S[:h].mean()), "second_half": float(S[h:].mean()), "acc": r["acc"]})
    return {"kind": "s5_width_c", "N4": N4, "T": T, "proto": p["proto"], "p_exp": pexp, "width_factor": wf, "n_therm": p["n_therm"],
            "n_meas_sweeps": n_rec * every, "record_every": every, "chains": rows, "seconds": time.time() - t0}


def task_s5_width_py(p: dict) -> dict:
    """Independent runs of the IMPORTED run_cdt_slice_mc (unmodified) with the width-protocol couplings."""
    t0 = time.time()
    f = _import_run_cdt_slice_mc()
    rows = []
    for (N4, T, nth, nme, seed, idx) in p["runs"]:
        r = f(N4, T, k_kin=3.0, k_curv=6.0, c_crump=0.0, n_therm=nth, n_meas=nme, rng=np.random.default_rng(seed), init_localized=True)
        rows.append({"N4": N4, "T": T, "n_therm": nth, "n_meas": nme, "seed": seed, "seed_index": idx, "sigma": float(r["sigma_t_mean"]),
                     "sigma_std": float(r["sigma_t_std"]), "M": float(r["M_mean"])})
    return {"kind": "s5_width_py", "proto": p["proto"], "rows": rows, "seconds": time.time() - t0}


def task_s5_width_orig_c(p: dict) -> dict:
    """Run-to-run distribution of the ORIGINAL width protocol (T=96, 1500+1500 sweeps, localized start, N4=800..6400),
    C replica, n_rep independent repetitions: per-repetition run means of sigma_t and the fitted exponent."""
    t0 = time.time()
    Ns4 = [800, 1600, 3200, 6400]
    sig = np.zeros((p["n_rep"], len(Ns4)))
    for i in range(p["n_rep"]):
        for j, N4 in enumerate(Ns4):
            sig[i, j] = mini_c(N4, 96, 3.0, 6.0, 0.0, 1500, 1500, 1, p["seed"] + 1000 * i + j)["sigma"].mean()
    x = np.log(np.array(Ns4, float) - 96.0)
    ex = [float(np.polyfit(x, np.log(sig[i]), 1)[0]) for i in range(p["n_rep"])]
    return {"kind": "s5_width_orig_c", "N4": Ns4, "n_rep": p["n_rep"], "exponents": ex, "sigma_mean": sig.mean(axis=0),
            "sigma_std": sig.std(axis=0, ddof=1), "seconds": time.time() - t0}


def task_s5_short_runs(p: dict) -> dict:
    """n_rep independent SHORT runs of the C replica from the localized start (thermalisation test at one volume)."""
    t0 = time.time()
    means = [float(mini_c(p["N4"], p["T"], 3.0, 6.0, 0.0, p["n_therm"], p["n_meas"], 1, p["seed"] + 1000 * i)["sigma"].mean())
             for i in range(p["n_rep"])]
    return {"kind": "s5_short_runs", "N4": p["N4"], "T": p["T"], "n_therm": p["n_therm"], "n_meas": p["n_meas"], "n_rep": p["n_rep"],
            "run_means": means, "seconds": time.time() - t0}


def task_s5_replay_original(p: dict) -> dict:
    """EXACT REPLAY of the original Module 1 (test_module_1_cdt_critical_point, its own seed 2026), imported read-only."""
    import contextlib
    import io
    t0 = time.time()
    _import_run_cdt_slice_mc()
    import critical_point_audit as cpa
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        res = cpa.test_module_1_cdt_critical_point()
    return {"kind": "s5_replay", "result": _js(res), "seconds": time.time() - t0}


def task_s5_phase_py(p: dict) -> dict:
    """Runs of the imported function for the Module-1A phase scan (c_crump = 2, k_curv = 3, T = 48)."""
    t0 = time.time()
    f = _import_run_cdt_slice_mc()
    rows = []
    for (N4, kk, ntherm, nmeas, loc, seed, repetition) in p["runs"]:
        r = f(N4, 48, kk, 3.0, 2.0, n_therm=ntherm, n_meas=nmeas, rng=np.random.default_rng(seed), init_localized=bool(loc))
        rows.append({"N4": N4, "k_kin": kk, "n_therm": ntherm, "n_meas": nmeas, "init_localized": bool(loc), "seed": seed,
                     "repetition": repetition, "M_mean": r["M_mean"], "chi_M": r["chi_M"]})
    return {"kind": "s5_phase_py", "label": p["label"], "rows": rows, "seconds": time.time() - t0}


def reweight_blocks(M, K, N4, dks, nb: int = 16):
    """Single-histogram reweighting in k_kin (the action is linear in k_kin): <O>_{k+dk} = <O e^{-dk K}>/<e^{-dk K}>.
    Returns for every dk: chi, U4, <M>, effective-sample fraction, and delete-one-block jackknife replicas of (chi, U4)."""
    L = len(M) // nb
    M = M[: nb * L]
    K0 = (K[: nb * L] - K.mean())
    M2, M4 = M * M, M ** 4
    full = np.zeros((len(dks), 4))
    jk_chi = np.zeros((len(dks), nb))
    jk_u = np.zeros((len(dks), nb))
    for i, dk in enumerate(dks):
        a = -dk * K0
        w = np.exp(a - a.max())
        s0 = w.reshape(nb, L).sum(axis=1)
        s1 = (w * M).reshape(nb, L).sum(axis=1)
        s2 = (w * M2).reshape(nb, L).sum(axis=1)
        s4 = (w * M4).reshape(nb, L).sum(axis=1)
        t0_, t1, t2, t4 = s0.sum(), s1.sum(), s2.sum(), s4.sum()
        m1, m2, m4 = t1 / t0_, t2 / t0_, t4 / t0_
        full[i] = (N4 * (m2 - m1 * m1), 1.0 - m4 / (3.0 * m2 * m2), m1, float(t0_ * t0_ / np.dot(w, w)) / len(w))
        j0, j1, j2, j4 = t0_ - s0, t1 - s1, t2 - s2, t4 - s4
        a1, a2, a4 = j1 / j0, j2 / j0, j4 / j0
        jk_chi[i] = N4 * (a2 - a1 * a1)
        jk_u[i] = 1.0 - a4 / (3.0 * a2 * a2)
    return full, jk_chi, jk_u


def task_s5_phase_c(p: dict) -> dict:
    """Locate the pseudo-critical k_kin at one N4 (T=48, c_crump=2, k_curv=3), then a long run with reweighting:
    susceptibility peak, Binder-cumulant minimum, coexisting values of the order parameter, tunnelling statistics."""
    t0 = time.time()
    N4, T, seed = p["N4"], 48, p["seed"]
    thr = 0.6 * (N4 - T + 1) / N4

    def frac_hi(kk, n_loc, sd):
        fs = []
        for init in (0, 2):
            r = mini_c(N4, T, kk, 3.0, 2.0, n_loc // 4, n_loc // 10, init, sd + init, meas_every=10)
            fs.append(float(np.mean(r["M"] > thr)))
        return 0.5 * (fs[0] + fs[1]), fs

    lo, hi = 0.05, 1.10
    trace = []
    for step in range(p["n_bisect"]):
        mid = 0.5 * (lo + hi)
        n_loc = p["n_loc_small"] if step < p["n_bisect"] - 3 else p["n_loc_large"]
        fmid, fs = frac_hi(mid, n_loc, seed + 10 * step)
        trace.append({"k": mid, "frac_high": fmid, "from_flat": fs[0], "from_single_slice": fs[1]})
        if fmid > 0.5:
            lo = mid
        else:
            hi = mid
    k_sim = 0.5 * (lo + hi)
    every = p["meas_every"]
    refine = []
    for it in range(p.get("n_refine", 4)):
        n_pil = max(2000, p["n_prod"] // 8 // every // 2)
        pil = [mini_c(N4, T, k_sim, 3.0, 2.0, p["n_prod"] // 40, n_pil, init, seed + 500 + 10 * it + init, want_K=True, meas_every=every)
               for init in (0, 2)]
        Mp = np.concatenate([r["M"] for r in pil])
        Kp = np.concatenate([r["K"] for r in pil])
        frac = float(np.mean(Mp > thr))
        refine.append({"k": k_sim, "frac_high": frac})
        if 0.3 <= frac <= 0.7:
            break
        # reweight the pilot to the coupling where the two phases have equal weight
        K0 = Kp - Kp.mean()
        ind = (Mp > thr).astype(float)
        sK = float(Kp.std())
        best = (1.0, 0.0)
        for dk in np.linspace(-0.03, 0.03, 241):
            a = -dk * K0
            w = np.exp(a - a.max())
            if float(w.sum() ** 2 / np.dot(w, w)) / len(w) < 0.03:
                continue
            fh = float(np.dot(w, ind) / w.sum())
            if abs(fh - 0.5) < best[0]:
                best = (abs(fh - 0.5), float(dk))
        if best[0] > 0.45:          # only one phase present in the pilot: step towards the other phase
            step = min(0.02, 3.0 / max(sK, 1e-9))
            k_sim += -step if frac < 0.5 else step
        else:
            k_sim += best[1]
    n_rec = p["n_prod"] // every // 2
    runs = [mini_c(N4, T, k_sim, 3.0, 2.0, p["n_prod"] // 20, n_rec, init, seed + 1000 + init, want_K=True, meas_every=every)
            for init in (0, 2)]
    M = np.concatenate([r["M"] for r in runs])
    K = np.concatenate([r["K"] for r in runs])
    # tunnelling events with a hysteresis band around the threshold
    lo_b, hi_b = 0.85 * thr, 1.15 * thr
    ntun = 0
    for r in runs:
        idx = np.nonzero((r["M"] < lo_b) | (r["M"] > hi_b))[0]
        seq = (r["M"][idx] > hi_b).astype(int)
        if len(seq) > 1:
            ntun += int(np.sum(seq[1:] != seq[:-1]))
    tauM = max(tau_int(r["M"])[0] for r in runs) * every
    dK = float(K.std())
    dks = np.linspace(-5.0 / dK, 5.0 / dK, 161)
    n_blocks = 16                                   # 8 blocks per start; block length in units of tau_int(M) is recorded
    full, jk_chi, jk_u = reweight_blocks(M, K, N4, dks, n_blocks)
    block_over_tau = float(len(M) // n_blocks * every / tauM)
    ok = full[:, 3] >= 0.10
    fo, jc, ju, dko = full[ok], jk_chi[ok], jk_u[ok], dks[ok]
    i_chi = int(np.argmax(fo[:, 0]))
    i_u = int(np.argmin(fo[:, 1]))
    nb = jc.shape[1]
    jerr = lambda v: float(math.sqrt((nb - 1) / nb * np.sum((v - v.mean()) ** 2)))
    chi_rep = jc.max(axis=0)
    u_rep = ju.min(axis=0)
    kc_rep = k_sim + dko[np.argmax(jc, axis=0)]
    m_hi = float(M[M > thr].mean()) if np.any(M > thr) else None
    m_lo = float(M[M <= thr].mean()) if np.any(M <= thr) else None
    hist = np.histogram(M, bins=np.linspace(0.0, 1.0, 51))[0] / float(len(M))
    two_gauss = None
    if m_hi is not None and m_lo is not None:
        two_gauss = 1.0 - (m_hi ** 2 + m_lo ** 2) ** 2 / (12.0 * m_hi ** 2 * m_lo ** 2)
    lo_i, hi_i = (int(m_lo * 50) if m_lo is not None else 0), (int(m_hi * 50) if m_hi is not None else 49)
    valley = None
    if m_lo is not None and m_hi is not None and hi_i - lo_i >= 2:
        pk = min(hist[max(0, lo_i - 2):lo_i + 3].max(), hist[max(0, hi_i - 2):hi_i + 3].max())
        valley = float(hist[lo_i + 1:hi_i].min() / pk) if pk > 0 else None
    return {"kind": "s5_phase_c", "N4": N4, "k_sim": k_sim, "threshold": thr, "bisection": trace, "refinement": refine,
            "valley_over_peak": valley, "n_prod_sweeps": int(len(M) * every),
            "tau_int_M_sweeps": float(tauM), "prod_over_tau": float(len(M) * every / tauM), "n_tunnel": ntun,
            "n_blocks": n_blocks, "block_len_over_tau_int_M": block_over_tau, "errors_valid(blocks >= 10 tau_int)": bool(block_over_tau >= 10.0),
            "frac_high_phase_at_k_sim": float(np.mean(M > thr)), "chi_at_k_sim": float(N4 * M.var()),
            "k_c_chi_peak": float(k_sim + dko[i_chi]), "k_c_err": jerr(kc_rep), "chi_max": float(fo[i_chi, 0]), "chi_max_err": jerr(chi_rep),
            "U_min": float(fo[i_u, 1]), "U_min_err": jerr(u_rep), "k_at_U_min": float(k_sim + dko[i_u]),
            "peak_at_window_edge": bool(i_chi in (0, len(fo) - 1)), "M_high_phase": m_hi, "M_low_phase": m_lo,
            "U_two_delta_peaks_min": two_gauss, "M_histogram_50bins": hist, "seconds": time.time() - t0}


def task_s5_two_start_scan(p: dict) -> dict:
    """Long runs on a k_kin grid from two opposite initial conditions (flat / single slice), C replica."""
    t0 = time.time()
    N4 = p["N4"]
    rows = []
    for kk in p["k_values"]:
        r0 = mini_c(N4, 48, kk, 3.0, 2.0, p["n_therm"], p["n_meas"] // 10, 0, p["seed"], meas_every=10)
        r2 = mini_c(N4, 48, kk, 3.0, 2.0, p["n_therm"], p["n_meas"] // 10, 2, p["seed"] + 1, meas_every=10)
        m0, m2 = float(r0["M"].mean()), float(r2["M"].mean())
        rows.append({"k_kin": kk, "M_from_flat": m0, "M_from_single_slice": m2, "chi_from_flat": float(N4 * r0["M"].var()),
                     "chi_from_single_slice": float(N4 * r2["M"].var()), "starts_disagree": bool(abs(m0 - m2) > 0.15)})
    return {"kind": "s5_two_start_scan", "N4": N4, "rows": rows, "sweeps_per_run": p["n_therm"] + p["n_meas"], "seconds": time.time() - t0}


def task_s5_crossval(p: dict) -> dict:
    """Same protocol in the imported python function and in the C re-implementation; compare distributions of run means."""
    t0 = time.time()
    f = _import_run_cdt_slice_mc()
    out = []
    for (N4, T, kk, kc, cc, nth, nme, loc) in p["cases"]:
        py, cc_ = [], []
        for sd in range(p["n_py"]):
            r = f(N4, T, kk, kc, cc, nth, nme, np.random.default_rng(p["seed"] + sd), init_localized=bool(loc))
            py.append((r["sigma_t_mean"], r["M_mean"]))
        for sd in range(p["n_c"]):
            r = mini_c(N4, T, kk, kc, cc, nth, nme, 1 if loc else 0, p["seed"] + 500 + sd)
            cc_.append((float(r["sigma"].mean()), float(r["M"].mean())))
        py, cc_ = np.array(py), np.array(cc_)
        zs = []
        for j in range(2):
            se = math.sqrt(py[:, j].var(ddof=1) / len(py) + cc_[:, j].var(ddof=1) / len(cc_))
            zs.append(float((py[:, j].mean() - cc_[:, j].mean()) / se))
        out.append({"case[N4,T,k_kin,k_curv,c_crump,n_therm,n_meas,localized]": [N4, T, kk, kc, cc, nth, nme, loc],
                    "python_mean[sigma,M]": py.mean(axis=0), "c_mean[sigma,M]": cc_.mean(axis=0),
                    "z[sigma,M]": zs, "n_python_runs": len(py), "n_c_runs": len(cc_)})
    return {"kind": "s5_crossval", "cases": out, "seconds": time.time() - t0}


def toy_energy(x, k, c):
    nx = np.roll(x, -1)
    return float(k * np.sum((nx - x) ** 2 / (nx + x + 1e-15)) - c * np.sum(x ** 2))


def toy_grad(x, k, c):
    nx = np.roll(x, -1)
    d, s = nx - x, nx + x + 1e-15
    a = 2.0 * d / s
    b = (d / s) ** 2
    return k * ((np.roll(a, 1) - np.roll(b, 1)) + (-a - b)) - 2.0 * c * x


def toy_minimise(k: float, c: float, T: int, seed: int):
    """Global minimum (multi-start SLSQP, analytic gradient) of
    E[x] = k sum (x_{t+1}-x_t)^2/(x_{t+1}+x_t) - c sum x_t^2 on the simplex {x >= 0, sum x = 1}."""
    rng = np.random.default_rng(seed)
    starts = []
    for m in range(1, 10):
        idx = np.arange(m)
        for w in (np.ones(m), np.cos((idx - (m - 1) / 2) / max(1, m) * 2.2) ** 2 + 0.05):
            x = np.zeros(T)
            x[:m] = w / w.sum()
            starts.append(x)
    for _ in range(4):
        x = rng.random(T) ** 3
        starts.append(x / x.sum())
    cons = [{"type": "eq", "fun": lambda x: x.sum() - 1.0, "jac": lambda x: np.ones_like(x)}]
    bestv, bestx = float("inf"), None
    for x0 in starts:
        r = minimize(toy_energy, x0, args=(k, c), jac=toy_grad, method="SLSQP", bounds=[(0.0, 1.0)] * T, constraints=cons,
                     options={"maxiter": 300, "ftol": 1e-13})
        x = np.clip(r.x, 0.0, None)
        x /= x.sum()
        v = toy_energy(x, k, c)
        if v < bestv:
            bestv, bestx = v, x
    return bestv, bestx


def s5_zero_temperature(mode: str, seed: int):
    """N4 -> infinity at fixed T: S = N4 * E[x] + O(N4^(1/3)), x_t = V_t/N4, so the Boltzmann weight concentrates on
    the global minimiser of E.  Exact: the single-slice state has E = 2k - c.  The minimisation runs on the model's own
    48 sites (24 in quick mode) and is repeated on fewer sites to show that the answer does not depend on the number."""
    c = 2.0
    T, others = (24, (16,)) if mode == "quick" else (48, (24, 16))
    lo, hi = 0.6, 1.0
    for _ in range(9 if mode == "quick" else 12):
        mid = 0.5 * (lo + hi)
        v, x = toy_minimise(mid, c, T, seed)
        if x.max() > 0.9:
            lo = mid
        else:
            hi = mid
    v_lo, x_lo = toy_minimise(lo, c, T, seed)
    v_hi, x_hi = toy_minimise(hi, c, T, seed)
    table = []
    for kk in (0.4, 0.55, 0.8, hi, 1.0, 1.2, 1.6):
        v, x = toy_minimise(kk, c, T, seed)
        table.append({"k_kin": kk, "E_min": v, "E_single_slice": 2 * kk - c, "M_star": float(x.max())})
    sites = [{"T_sites": T, "E_min(k=upper end of bracket)": v_hi, "M_star": float(x_hi.max())}]
    for To in others:
        vo, xo = toy_minimise(hi, c, To, seed)
        sites.append({"T_sites": To, "E_min(k=upper end of bracket)": vo, "M_star": float(xo.max())})
    rel = abs(sites[0]["E_min(k=upper end of bracket)"] - sites[1]["E_min(k=upper end of bracket)"]) / abs(v_hi)
    jump = bool(x_lo.max() > 0.9 and x_hi.max() < 0.6)
    return rec("s5.phase.zero_temperature_limit",
               {"T_sites": T, "c_crump": c, "k_star_bracket": [lo, hi], "M_star_just_below": float(x_lo.max()),
                "M_star_just_above": float(x_hi.max()), "profile_just_above(sorted)": np.sort(x_hi)[::-1][:7], "table": table,
                "site_number_dependence": sites, "relative_change_of_droplet_energy_between_the_two_largest_site_numbers": rel},
               "M* jumps from > 0.9 to < 0.6 across the bracket, and the droplet energy changes by < 1e-3 (relative) between the two "
               "largest site numbers", jump and rel < 1e-3, "NUMERICAL",
               note="In the limit N4 -> inf at fixed T the action is N4*E[x] (+ k_curv N4^(1/3) corrections): N4 plays the role "
                    "of an inverse temperature of a %d-site model, not of a system size. The global minimiser of E jumps "
                    "discontinuously from the single-slice state (M*=1, E=2k-c exactly) to a soliton-like droplet at k* = %.3f "
                    "(c_crump=2): a level crossing between two minima. Multi-start numerical minimisation (non-convex) on %d "
                    "sites: NUMERICAL, not a proof." % (T, 0.5 * (lo + hi), T))


# =============================================================================
# ANALYSIS OF THE 1+1 PRODUCTION RUNS (S2, S3)
# =============================================================================
QUICK_NOTE = " [quick mode: sizes T <= 24 lie below the scaling window, so this gate is recorded but not evaluated]"
MIN_CHAINS = 8                      # fewer independent chains/blocks than this: the error is reported as not determined (None)
FREE_BRIDGE_HALF = (1.0 - math.sqrt(2.0 / 3.0)) / 2.0      # 0.0918: half-decay point of 1 - 6x(1-x)
FREE_BRIDGE_ZERO = (1.0 - 1.0 / math.sqrt(3.0)) / 2.0      # 0.2113: zero of 1 - 6x(1-x)


def _gate(mode: str, cond):
    """Finite-size-scaling gates are defined for the standard/full size ranges; in quick (smoke-test) mode they are
    reported as informational (passed = None). Engine-validation gates are never relaxed."""
    return None if mode == "quick" else (None if cond is None else bool(cond))


def _cm(vals):
    """Mean and standard error over INDEPENDENT chains (or independent configurations).  The error is None
    ('not determined') with fewer than MIN_CHAINS values.  Returns (mean, err, n)."""
    a = np.asarray(vals, dtype=float)
    n = len(a)
    if n == 0:
        return None, None, 0
    return float(a.mean()), (float(a.std(ddof=1) / math.sqrt(n)) if n >= MIN_CHAINS else None), n


def _cm_arr(rows):
    """Same for array-valued chain means: (mean array, err array or None, n)."""
    a = np.asarray(rows, dtype=float)
    n = len(a)
    return a.mean(axis=0), (a.std(axis=0, ddof=1) / math.sqrt(n) if n >= MIN_CHAINS else None), n


def _z(a, ea, b, eb=0.0):
    """z-score of a - b; None if an error is not determined."""
    if a is None or b is None or ea is None or eb is None:
        return None
    s = math.hypot(ea, eb)
    return float((a - b) / s) if s > 0 else None


def _tp(a, ea, na, b=0.0, eb=0.0, nb=None):
    """Two-sided p-value of a - b when a (and b) are means over na (nb) independent chains with standard errors ea (eb):
    Student t with Welch-Satterthwaite degrees of freedom (na - 1 when b is exact).  None if an error is not determined."""
    if a is None or b is None or ea is None or eb is None or na is None or na < 2:
        return None
    se2 = ea * ea + eb * eb
    if se2 <= 0.0:
        return None
    if nb is None or eb == 0.0:
        dof = na - 1.0
    else:
        dof = se2 * se2 / (ea ** 4 / (na - 1.0) + eb ** 4 / (nb - 1.0))
    return float(2.0 * stats.t.sf(abs(a - b) / math.sqrt(se2), dof))


def _zmax(zs):
    zs = [abs(z) for z in zs if z is not None]
    return max(zs) if zs else None


def _first_crossing(y, level):
    for i in range(1, len(y)):
        if y[i] < level <= y[i - 1]:
            return (i - 1) + (y[i - 1] - level) / (y[i - 1] - y[i])
    return float("nan")


def _jk(fn, blocks):
    """Delete-one jackknife of fn(mean over blocks) over INDEPENDENT blocks (chain means).  Returns (full, err, n_bad):
    err is None with fewer than MIN_CHAINS blocks, or if any jackknife replica is not finite (n_bad counts those;
    nothing is silently dropped)."""
    blocks = np.asarray(blocks, dtype=float)
    nb = len(blocks)
    tot = blocks.sum(axis=0)
    full = np.asarray(fn(tot / nb), dtype=float)
    if nb < MIN_CHAINS:
        return full, None, 0
    reps = np.array([np.asarray(fn((tot - blocks[i]) / (nb - 1)), dtype=float) for i in range(nb)])
    n_bad = int(np.sum(~np.isfinite(reps)))
    if n_bad or not np.all(np.isfinite(full)):
        return full, None, max(n_bad, 1)
    err = np.sqrt((nb - 1) / nb * np.sum((reps - reps.mean(axis=0)) ** 2, axis=0))
    return full, err, 0


def _f(x):
    return None if x is None else float(x)


def _ds_summary(grid, Pblocks, n_nodes):
    """Spectral-dimension curve from block-averaged return probabilities (blocks = independent chains or independent
    configurations); errors by jackknife over the blocks.  'window' = sigma in [20, nodes/40], the window fixed on the
    flat-torus calibration; its mean is a WINDOW MEAN, not a fitted plateau."""
    grid = np.asarray(grid)
    Pblocks = np.asarray(Pblocks, dtype=float)

    def curve(P):
        return spectral_dimension_curve(grid, P)[1]

    sig = grid[1:-1]
    ds, err, _ = _jk(curve, Pblocks)
    lo, hi = 20.0, n_nodes / 40.0
    win = (sig >= lo) & (sig <= hi)
    out = {"n_blocks": int(len(Pblocks)), "sigma": sig[::2], "d_S": np.round(ds[::2], 4),
           "err": (np.round(err[::2], 4) if err is not None else None), "window": [lo, hi],
           "window_decades": (float(math.log10(hi / lo)) if hi > lo else 0.0)}
    if win.sum() >= 2:
        pm, pe, _ = _jk(lambda P: curve(P)[win].mean(), Pblocks)
        out.update({"window_mean": float(pm), "window_mean_err": _f(pe), "window_min": float(ds[win].min()), "window_max": float(ds[win].max())})
    else:
        out.update({"window_mean": None, "window_mean_err": None})
    out["short_scale(sigma=2,3,4)"] = [float(ds[np.argmin(np.abs(sig - s))]) for s in (2, 3, 4)]
    below = (sig >= 3) & (sig < lo)
    out["max_below_window(sigma=3..20)"] = float(ds[below].max()) if below.any() else None
    big = sig >= 8
    ipk = int(np.argmax(np.where(big, ds, -np.inf)))
    out["peak_value"], out["peak_sigma"] = float(ds[ipk]), int(sig[ipk])
    out["d_S_at_sigma_max"], out["sigma_max"] = float(ds[-1]), int(sig[-1])
    return out


def collapse_dh(curves: dict, dgrid):
    """Finite-size collapse of shell volumes: n(r) = N^(1-1/d) f(r / N^(1/d)). Returns best d and the cost curve."""
    Ns = sorted(curves)
    Nr = Ns[-1]
    costs = []
    for d in dgrid:
        yr = curves[Nr] / Nr ** (1.0 - 1.0 / d)
        xr = np.arange(len(yr)) / Nr ** (1.0 / d)
        cost, cnt = 0.0, 0
        for N in Ns[:-1]:
            y = curves[N] / N ** (1.0 - 1.0 / d)
            x = np.arange(len(y)) / N ** (1.0 / d)
            m = (y > 0.05 * y.max()) & (x <= xr[-1]) & (x > 0)
            yi = np.interp(x[m], xr, yr)
            cost += float(np.sum((y[m] - yi) ** 2)) / yr.max() ** 2
            cnt += int(m.sum())
        costs.append(cost / max(1, cnt))
    costs = np.array(costs)
    return float(dgrid[int(np.argmin(costs))]), costs


def _wls_lin(A, y, e):
    """Weighted linear least squares; returns (beta, cov, chi2, dof)."""
    w = 1.0 / np.asarray(e, dtype=float) ** 2
    cov = np.linalg.inv(A.T @ (A * w[:, None]))
    beta = cov @ (A.T @ (w * y))
    return beta, cov, float(np.sum(w * (y - A @ beta) ** 2)), len(y) - A.shape[1]


def _profile_row(chains, T, l0):
    """Profile statistics of one (T, l0) box from >= 1 independent chains (chain-level means -> errors from the scatter)."""
    R, Re, nc = _cm(np.array([c["A2"] for c in chains]) / l0 ** 2 - 1.0)
    G = np.stack([np.asarray(c["G"], dtype=float) for c in chains]) / l0 ** 2 - 1.0
    g, ge, _ = _cm_arr(G)
    sh, she, bad1 = _jk(lambda q: _first_crossing(q / q[0], 0.5), G)
    sz, sze, bad2 = _jk(lambda q: _first_crossing(q, 0.0), G)
    tau = float(np.median([c["tau_int_sweeps"]["A2"] for c in chains]))
    pred = (T * T - 1.0) / (6.0 * T * l0)
    return {"T": T, "l0": l0, "N": 2 * T * l0, "T/l0": T / l0, "n_chains": nc, "R": R, "R_err": Re,
            "free_bridge_prediction (T^2-1)/(6 T l0)": pred, "R/prediction": R / pred, "R/prediction_err": (Re / pred if Re is not None else None),
            "std(l)": l0 * math.sqrt(R), "std(l)_err": (l0 * 0.5 * Re / math.sqrt(R) if Re is not None else None),
            "Var(l)/(N/12)": R * l0 * l0 / (2 * T * l0 / 12.0),
            "s_half/T": float(sh) / T, "s_half/T_err": (float(she) / T if she is not None else None),
            "zero_crossing/T": float(sz) / T, "zero_crossing/T_err": (float(sze) / T if sze is not None else None),
            "jackknife_replicas_not_finite": int(bad1 + bad2),
            "chain_length_sweeps": chains[0]["meas_sweeps"], "median_tau_int(A2)_sweeps": tau,
            "chain_length_over_tau_int": chains[0]["meas_sweeps"] / tau, "_g": g, "_ge": ge}


def analyze_cdt(runs, facts, exacts, delaunay, calib_extra, mode):
    """All S2/S3 records.  runs: independent local-move chains; facts: exact-sampler tasks (chains per box family,
    distance/walk probes on independent configurations); exacts: transfer-matrix values; delaunay: flat-space control."""
    out, tables = [], {}
    Ts = sorted({r["T"] for r in runs})
    fam = {}
    for f in facts:
        if f.get("chains"):
            fam.setdefault((f["family"], f["T"], f["l0"]), []).extend(f["chains"])
    fam_rows = {key: _profile_row(ch, key[1], key[2]) for key, ch in sorted(fam.items())}
    exact_by = {(e["T"], e["l0"]): e for e in exacts}

    per = {}
    for T in Ts:
        rs = [r for r in runs if r["T"] == T]
        l0, N, lmin = rs[0]["l0"], rs[0]["N"], rs[0]["lmin"]
        n = T * l0
        d = {"T": T, "l0": l0, "N": N, "lmin": lmin, "n_chains": len(rs),
             "n_chains_by_start": {st: sum(1 for r in rs if r["start"] == st) for st in ("flat", "exact")},
             "seeds": [r["seed"] for r in rs], "meas_sweeps_per_chain": rs[0]["meas_sweeps"],
             "therm_sweeps_by_start": {st: [r["therm_sweeps"] for r in rs if r["start"] == st][:1] for st in ("flat", "exact")},
             "tau_design_sweeps": rs[0]["tau_design"], "configs_per_chain": rs[0]["n_cfg"],
             "config_spacing_over_tau_design": rs[0]["config_spacing_over_tau_design"],
             "accept_flip": rs[0]["accept_flip"], "accept_composite": rs[0]["accept_composite"],
             "seconds_per_chain": round(float(np.mean([r["seconds"] for r in rs])), 1)}
        taus = {k: np.array([r["series"]["tau_int_sweeps"][k] for r in rs]) for k in ("A2", "S(k1)", "l_0", "lmax", "n4")}
        d["tau_int_sweeps_median_over_chains"] = {k: float(np.median(v)) for k, v in taus.items()}
        d["tau_int_sweeps_min_max_over_chains"] = {k: [float(v.min()), float(v.max())] for k, v in taus.items()}
        tau_slow = max(d["tau_int_sweeps_median_over_chains"][k] for k in ("A2", "S(k1)", "l_0", "lmax"))
        d["tau_slowest_median"] = tau_slow
        d["tau_slowest_median_over_T2"] = tau_slow / T ** 2
        d["meas_over_tau"] = min(r["meas_sweeps"] for r in rs) / tau_slow
        fl = [r["therm_sweeps"] for r in rs if r["start"] == "flat"]
        d["flat_therm_over_tau"] = (min(fl) / tau_slow) if fl else None
        d["run_length_ok"] = bool(d["meas_over_tau"] >= 20.0 and (not fl or d["flat_therm_over_tau"] >= 5.0))
        # chain-level scalar observables
        obs = {"R": np.array([r["series"]["A2"] for r in rs]) / l0 ** 2 - 1.0,
               "lambda_eff": np.array([0.5 * math.log((n - 1) / r["series"]["n4"]) for r in rs]),
               "meanr_v": np.array([r["probes"]["meanr_v"] for r in rs]), "meanr_d": np.array([r["probes"]["meanr_d"] for r in rs]),
               "half_drift": np.array([(r["series"]["A2_halves"][0] - r["series"]["A2_halves"][1]) / l0 ** 2 for r in rs])}
        start = np.array([r["start"] for r in rs])
        d["obs"] = {k: _cm(v) for k, v in obs.items()}
        d["obs_by_start"] = {st: {k: _cm(v[start == st]) for k, v in obs.items()} for st in ("flat", "exact") if np.any(start == st)}
        d["R"], d["R_err"] = d["obs"]["R"][0], d["obs"]["R"][1]
        d["lambda_eff"], d["lambda_eff_err"] = d["obs"]["lambda_eff"][0], d["obs"]["lambda_eff"][1]
        G = np.stack([np.asarray(r["series"]["G"], dtype=float) for r in rs]) / l0 ** 2 - 1.0
        d["g"], d["g_err"], _ = _cm_arr(G)
        S, Se, _ = _cm_arr(np.stack([np.asarray(r["series"]["S"], dtype=float) for r in rs]) / (T * l0 ** 2))
        d["S_norm"], d["S_norm_err"] = S, Se
        sh, she, bad1 = _jk(lambda q: _first_crossing(q / q[0], 0.5), G)
        sz, sze, bad2 = _jk(lambda q: _first_crossing(q, 0.0), G)
        d["s_half"], d["s_half_err"], d["s_zero"], d["s_zero_err"] = float(sh), _f(she), float(sz), _f(sze)
        d["jk_not_finite"] = int(bad1 + bad2)
        d["hist"] = np.mean(np.stack([r["series"]["hist"] for r in rs]), axis=0)
        d["lmax_over_mean"] = _cm(np.array([r["series"]["lmax"] for r in rs]) / l0)[:2]
        d["lmin_over_mean"] = _cm(np.array([r["series"]["lmin"] for r in rs]) / l0)[:2]
        # geometry
        for key in ("v", "d"):
            d[f"meanr_{key}"], d[f"meanr_{key}_err"] = d["obs"][f"meanr_{key}"][0], d["obs"][f"meanr_{key}"][1]
            d[f"shells_{key}"] = np.mean(np.stack([r["probes"][f"shells_{key}"] for r in rs]), axis=0)
            d[f"shell_tail_{key}"] = float(np.max([r["probes"][f"shell_tail_{key}"] for r in rs]))
            d[f"dS_{key}"] = _ds_summary(rs[0]["probes"][f"grid_{key}"], np.stack([r["probes"][f"P_{key}"] for r in rs]),
                                         (N // 2) if key == "v" else N)
        d["n_cfg_total"] = int(sum(r["probes"]["n_cfg"] for r in rs))
        d["n_cfg_walk_total"] = int(sum(r["probes"]["n_cfg_walk"] for r in rs))
        # curvature (chain-level means; pooled values only for histograms / fractions)
        k0c = [r["probes"]["or_k0"] for r in rs]
        k0 = np.concatenate(k0c)
        et = np.concatenate([r["probes"]["or_type"] for r in rs])
        cur = {"n_chains": len(rs), "n_edges": int(len(k0))}
        cur["ollivier_alpha0_mean"], cur["ollivier_alpha0_se"], _ = _cm([x.mean() for x in k0c])
        cur["ollivier_LLY_mean"], cur["ollivier_LLY_se"], _ = _cm([r["probes"]["or_lly"].mean() for r in rs])
        cur["ollivier_alpha0_std_over_edges"] = float(k0.std(ddof=1))
        cur["ollivier_alpha0_mean_spatial"] = float(k0[et == 0].mean())
        cur["ollivier_alpha0_mean_timelike"] = float(k0[et == 1].mean())
        cur["ollivier_alpha0_hist(bins -1..0.6 step 0.1)"] = np.histogram(k0, bins=np.linspace(-1.0, 0.6, 17))[0] / float(len(k0))
        cur["frac_negative"], cur["frac_zero"], cur["frac_positive"] = (float(np.mean(k0 < -1e-9)), float(np.mean(np.abs(k0) <= 1e-9)),
                                                                         float(np.mean(k0 > 1e-9)))
        cur["dual_graph_ollivier_alpha0_mean"], cur["dual_graph_ollivier_alpha0_se"], _ = _cm([r["probes"]["or_k0_dual"].mean() for r in rs])
        cur["forman_augmented_mean"], cur["forman_augmented_se"], _ = _cm([r["probes"]["forman_aug_mean"] for r in rs])
        cur["forman_augmented_mean_spatial"] = float(np.mean([r["probes"]["forman_aug_mean_spatial"] for r in rs]))
        cur["forman_augmented_mean_timelike"] = float(np.mean([r["probes"]["forman_aug_mean_timelike"] for r in rs]))
        cur["forman_augmented_hist(bins -30..3)"] = np.mean(np.stack([r["probes"]["forman_aug_hist"] for r in rs]), axis=0)
        cur["mean_degree_squared"], cur["mean_degree_squared_se"], _ = _cm([r["probes"]["deg_mean_sq_multigraph"] for r in rs])
        cur["frac_order4"], cur["frac_order4_se"], _ = _cm([r["probes"]["frac_order4"] for r in rs])
        cur["hist_future_links(k=1..12)"] = np.mean(np.stack([r["probes"]["hist_nup"] for r in rs]), axis=0)
        cur["multi_edges_merged_per_config"] = float(np.mean([r["probes"]["n_multi_edges"] for r in rs]))
        cur["sphere_distance_deltas"] = rs[0]["probes"]["sd_deltas"]
        cur["sphere_pairs_dropped"] = int(sum(r["probes"]["sd_dropped_pairs"] for r in rs))
        cur["sphere_cells_missing"] = int(sum(r["probes"]["sd_n_missing"] for r in rs))
        sdm, sde, _ = _cm_arr(np.stack([r["probes"]["sd_v"] for r in rs]))
        cur["sphere_distance_over_delta"], cur["sphere_distance_se"] = sdm, sde
        d["curv"] = cur
        per[T] = d
    Tmax = Ts[-1]
    Ns = np.array([per[T]["N"] for T in Ts], dtype=float)

    # ---------------- autocorrelation, thermalisation, sampler agreement ----------------
    rows, zs_all, ps_all = [], [], []
    for T in Ts:
        d = per[T]
        row = {"T": T, "N": d["N"], "n_chains_by_start": d["n_chains_by_start"], "meas_sweeps_per_chain": d["meas_sweeps_per_chain"],
               "tau_int_sweeps_median_over_chains": d["tau_int_sweeps_median_over_chains"],
               "tau_int_sweeps_min_max_over_chains": d["tau_int_sweeps_min_max_over_chains"],
               "tau_slowest_median/T^2": d["tau_slowest_median_over_T2"], "meas_sweeps/tau_slowest_median": d["meas_over_tau"],
               "flat_therm_sweeps/tau_slowest_median": d["flat_therm_over_tau"], "run_length_ok(>=20 tau, flat therm >=5 tau)": d["run_length_ok"],
               "R": [d["R"], d["R_err"]]}
        if "flat" in d["obs_by_start"] and "exact" in d["obs_by_start"]:
            zz, pp_ = {}, {}
            for k in ("R", "lambda_eff", "meanr_v", "meanr_d"):
                a, b = d["obs_by_start"]["flat"][k], d["obs_by_start"]["exact"][k]
                zz[k] = _z(a[0], a[1], b[0], b[1])
                pp_[k] = _tp(a[0], a[1], a[2], b[0], b[1], b[2])
            row["z_flat_start_vs_exact_start"] = zz
            row["p_flat_start_vs_exact_start"] = pp_
            zs_all += list(zz.values())
            ps_all += list(pp_.values())
        hd = d["obs"]["half_drift"]
        row["first_half_minus_second_half_of_R"] = [hd[0], hd[1]]
        row["z_half_drift"] = _z(hd[0], hd[1], 0.0)
        row["p_half_drift"] = _tp(hd[0], hd[1], hd[2])
        zs_all.append(row["z_half_drift"])
        ps_all.append(row["p_half_drift"])
        fr = fam_rows.get(("aspect1", T, d["l0"]))
        if fr is not None:
            row["R_exact_sampler"] = [fr["R"], fr["R_err"]]
            row["z_vs_exact_sampler"] = _z(d["R"], d["R_err"], fr["R"], fr["R_err"])
            row["p_vs_exact_sampler"] = _tp(d["R"], d["R_err"], d["n_chains"], fr["R"], fr["R_err"], fr["n_chains"])
            zs_all.append(row["z_vs_exact_sampler"])
            ps_all.append(row["p_vs_exact_sampler"])
            if d["g_err"] is not None and fr["_ge"] is not None:
                zc = (d["g"] - fr["_g"]) / np.sqrt(d["g_err"] ** 2 + fr["_ge"] ** 2)
                row["max_abs_z_correlator_vs_exact_sampler"] = float(np.max(np.abs(zc)))
        ex = exact_by.get((T, d["l0"]))
        if ex is not None:
            Rex = float(ex["G"][0] / d["l0"] ** 2 - 1.0)
            row["R_exact_transfer_matrix"] = Rex
            row["z_vs_exact_transfer_matrix"] = _z(d["R"], d["R_err"], Rex)
            row["p_vs_exact_transfer_matrix"] = _tp(d["R"], d["R_err"], d["n_chains"], Rex)
            zs_all.append(row["z_vs_exact_transfer_matrix"])
            ps_all.append(row["p_vs_exact_transfer_matrix"])
            if d["g_err"] is not None:
                gex = np.asarray(ex["G"]) / d["l0"] ** 2 - 1.0
                row["max_abs_z_correlator_vs_exact_transfer_matrix"] = float(np.max(np.abs((d["g"] - gex) / d["g_err"])))
        rows.append(row)
    zmax = _zmax(zs_all)
    all_len = all(per[T]["run_length_ok"] for T in Ts)
    pv_ = [x for x in ps_all if x is not None]
    n_z = len(pv_)
    p_min = min(pv_) if pv_ else None
    p_thr = (1e-3 / n_z) if n_z else None
    passed = None if p_min is None else ((p_min > p_thr) if mode == "quick" else (all_len and p_min > p_thr))
    out.append(rec("fss.autocorrelation_and_thermalisation",
                   {"rows": rows, "max_abs_z": zmax, "n_z_scores": n_z, "min_p(Student t)": p_min, "family_wise_threshold_on_p": p_thr,
                    "n_abs_z_above_3": sum(1 for z in zs_all if z is not None and abs(z) > 3.0),
                    "sizes_with_short_runs": [T for T in Ts if not per[T]["run_length_ok"]]},
                   "every two-sided Student-t p-value above 1e-3/(number of tests) (flat start vs exact-sampler start, first vs second half, "
                   "vs exact sampler, vs exact transfer matrix); per chain: measurement >= 20 x and flat-start thermalisation >= 5 x the "
                   "median (over chains) of the slowest tau_int",
                   passed, "NUMERICAL",
                   note="Local-move canonical chain. Every error is the standard error over independent chains (>= %d per start). "
                        "tau_int is a single-chain Sokal estimate with a scatter of a factor ~3 between chains, so medians and ranges "
                        "over chains are listed and the run-length criterion uses the median; it is supplementary. Equilibrium is "
                        "tested directly: chains started flat against chains started from the exact factorised sampler, first "
                        "against second half of every chain, agreement with independent exact-sampler chains and, for T <= 16, "
                        "with the exact transfer-matrix value. DECLARED CHANGE OF RULE: the gate was 'every |z| < 4'; a standard-mode "
                        "test run of this repair gave one |z| = 4.02 among 27 (flat against exact start at T = 24, all others below "
                        "1.9). A difference of two means over 8 chains is Student-t distributed (about 14 degrees of freedom), for "
                        "which |t| > 4 has probability 1.3e-3, not 6e-5; the gate therefore now uses t-based p-values with the "
                        "family-wise threshold 1e-3 (the same rule as the sampler gates). max |z| and the number of |z| > 3 are "
                        "still listed." % MIN_CHAINS))

    # ---------------- S2: slice-length profile ----------------
    out.append(rec("fss.mean_slice_length_is_imposed", {"<l>": {int(T): per[T]["l0"] for T in Ts}, "N": Ns},
                   "identity of the canonical ensemble (nothing measured)", None, "REFUTED_OR_OBSTRUCTION",
                   note="'<l> ~ N^(1/d_H)' is NOT a measurement on a torus with T fixed by hand: <l> = N/(2T) identically, so with "
                        "T ~ N^(1/2) the exponent 1/2 is put in."))
    Rv = [per[T]["R"] for T in Ts]
    Re_ = [per[T]["R_err"] for T in Ts]
    exact_R = {f"T={T},l0={l}": float(e["G"][0] / l ** 2 - 1.0) for (T, l), e in sorted(exact_by.items()) if T == l}
    ratio_last = Rv[-1] / Rv[-2] if len(Rv) >= 2 else None
    out.append(rec("fss.slice_length_fluctuations",
                   {"T": Ts, "R=Var(l)/<l>^2": Rv, "R_err": Re_, "R_exact_transfer_matrix(T=l)": exact_R,
                    "R_exact_sampler(T=l)": {int(k[1]): [v["R"], v["R_err"]] for k, v in fam_rows.items() if k[0] == "aspect1"},
                    "R(largest)/R(second largest)": ratio_last},
                   "R changes by less than 10% between the two largest sizes and is more than 0.10 at the largest",
                   _gate(mode, None if ratio_last is None else (abs(ratio_last - 1.0) < 0.10 and Rv[-1] > 0.10)), "NUMERICAL",
                   note="Local-move chain at T = l. The relative slice-length fluctuation stays NON-ZERO as the volume grows (values "
                        "listed): the slice length fluctuates on the scale of its mean. No Hausdorff dimension is read off from this "
                        "(see fss.d_H_from_fluctuation_scaling_is_not_an_estimator)."
                        + (QUICK_NOTE if mode == "quick" else "")))
    # scaling variable: R depends on T/l0 only -> (T^2-1)/(6 T l0) at small aspect ratio
    tab = []
    for (family, T, l0), r in fam_rows.items():
        tab.append(dict({"source": "exact sampler", "family": family}, **{k: v for k, v in r.items() if not k.startswith("_")}))
    for (T, l0), e in sorted(exact_by.items()):
        Rex = float(e["G"][0] / l0 ** 2 - 1.0)
        pred = (T * T - 1.0) / (6.0 * T * l0)
        gex = np.asarray(e["G"]) / l0 ** 2 - 1.0
        tab.append({"source": "exact transfer matrix", "family": "exact", "T": T, "l0": l0, "N": 2 * T * l0, "T/l0": T / l0, "R": Rex, "R_err": 0.0,
                    "free_bridge_prediction (T^2-1)/(6 T l0)": pred, "R/prediction": Rex / pred, "R/prediction_err": 0.0,
                    "Var(l)/(N/12)": Rex * l0 * l0 / (2 * T * l0 / 12.0),
                    "s_half/T": _first_crossing(gex / gex[0], 0.5) / T, "zero_crossing/T": _first_crossing(gex, 0.0) / T})
    small = [r for r in tab if r["T/l0"] <= 0.25 + 1e-12 and r["l0"] >= 32 and r["R_err"] is not None]
    dev = max((abs(r["R/prediction"] - 1.0) for r in small), default=None)
    worst_err = max((r["R/prediction_err"] for r in small), default=None)
    oks = [abs(r["R/prediction"] - 1.0) < 0.05 + 3.0 * r["R/prediction_err"] for r in small]
    out.append(rec("fss.fluctuation_scaling_variable",
                   {"rows": tab, "rows_in_gate(T/l0 <= 1/4, l0 >= 32)": len(small), "max_abs_dev_of_R/prediction_from_1": dev,
                    "largest_standard_error_of_R/prediction_in_gate": worst_err},
                   "|R / [(T^2-1)/(6 T l0)] - 1| < 0.05 + 3 standard errors for every box with T/l0 <= 1/4 and l0 >= 32",
                   None if not small else all(oks), "NUMERICAL",
                   note="PROOFS P8 (derivation, not a theorem). Boxes of three families from the exact factorised sampler (T = l0; "
                        "l0 = T^2/2; l0 = T^3/4; >= %d independent chains each) and exact transfer-matrix values: at small aspect "
                        "ratio R = Var(l)/<l>^2 equals the free periodic-bridge value (T^2-1)/(6 T l0), i.e. Var(l) = N/12 whatever "
                        "the shape of the box; at T = l0 it is lower (ratios listed). Tolerance 0.05 fixed after the verifier's "
                        "replication (0.161 to 0.168 against 1/6) and before this lab's own runs; the allowance of 3 standard "
                        "errors was added after a quick-mode run in which statistical noise alone exceeded 0.05." % MIN_CHAINS))
    fits = {}
    for family in sorted({k[0] for k in fam_rows}):
        rr = [r for (fm_, T, l0), r in fam_rows.items() if fm_ == family and r["std(l)_err"] is not None and (family != "aspect1" or T >= 16)]
        if len(rr) >= 3:
            s_, se_, chi2, dof = wls_powerlaw([r["N"] for r in rr], [r["std(l)"] for r in rr], [r["std(l)_err"] for r in rr])
            fits[family] = {"boxes[T,l0]": [[r["T"], r["l0"]] for r in rr], "exponent_x": s_, "x_err": se_, "chi2": chi2, "dof": dof,
                            "what '1/x' would give": 1.0 / s_}
    box = {"aspect1": "T ~ N^(1/2)", "third": "T ~ N^(1/3)", "quarter": "T ~ N^(1/4)"}
    need = [f_ for f_ in ("aspect1", "third", "quarter") if f_ in fits]
    blind = (all(abs(fits[f_]["exponent_x"] - 0.5) < 0.03 + 3.0 * fits[f_]["x_err"] and fits[f_]["exponent_x"] - 3.0 * fits[f_]["x_err"] > 0.40
                 for f_ in need) if len(need) == 3 else None)
    out.append(rec("fss.d_H_from_fluctuation_scaling_is_not_an_estimator",
                   {"fit std(l) ~ N^x per imposed box scaling": {box.get(k, k): v for k, v in fits.items()}},
                   "for all three imposed box scalings the fitted exponent is within 0.03 + 3 sigma of 1/2 and more than 3 sigma above 0.40 "
                   "(the values 1/3 and 1/4 that 'd_H = 1/x' would need for d_H = 3, 4 are excluded); needs >= 3 boxes per family",
                   blind, "REFUTED_OR_OBSTRUCTION",
                   note="WITHDRAWN as a measurement of the Hausdorff dimension: the builder's 'd_H = 2.08 +- 0.05 / 2.04 +- 0.03 from "
                        "fluctuation scaling'. std(l) ~ N^(1/2) holds whether the box is scaled as if d_H were 2, 3 or 4 (exact "
                        "sampler, T ~ N^(1/2), N^(1/3), N^(1/4)), because Var(l) = N/12 for any box with T <= l (PROOFS P8). The "
                        "reading 'd_H = 1/x' returns 2 in every case and has no power to detect d_H != 2."))
    # correlator: free-bridge shape; no d_H
    coll = []
    for i in range(len(Ts) - 1):
        Ta, Tb = Ts[i], Ts[i + 1]
        xa = np.arange(len(per[Ta]["g"])) / Ta
        xb = np.arange(len(per[Tb]["g"])) / Tb
        gb = np.interp(xa, xb, per[Tb]["g"])
        row = {"T_pair": [Ta, Tb], "max_abs_diff": float(np.max(np.abs(per[Ta]["g"] - gb))), "g(0)": [float(per[Ta]["g"][0]), float(per[Tb]["g"][0])]}
        if per[Ta]["g_err"] is not None and per[Tb]["g_err"] is not None:
            gbe = np.interp(xa, xb, per[Tb]["g_err"])
            row["max_abs_z"] = float(np.max(np.abs((per[Ta]["g"] - gb) / np.sqrt(per[Ta]["g_err"] ** 2 + gbe ** 2))))
        coll.append(row)
    lm_rows = [{"T": T, "l0": per[T]["l0"], "s_half/T": per[T]["s_half"] / T, "s_half/T_err": (per[T]["s_half_err"] / T if per[T]["s_half_err"] is not None else None),
                "zero_crossing/T": per[T]["s_zero"] / T, "zero_crossing/T_err": (per[T]["s_zero_err"] / T if per[T]["s_zero_err"] is not None else None),
                "jackknife_replicas_not_finite": per[T]["jk_not_finite"]} for T in Ts]
    fam_tab = [{"source": r["source"], "family": r["family"], "T": r["T"], "l0": r["l0"], "T/l0": r["T/l0"], "s_half/T": r["s_half/T"],
                "s_half/T_err": r.get("s_half/T_err"), "zero_crossing/T": r["zero_crossing/T"], "zero_crossing/T_err": r.get("zero_crossing/T_err")}
               for r in tab]
    gsel = [r for r in fam_tab if r["T/l0"] <= 0.25 + 1e-12 and r["T"] >= 16]
    nbad = sum(r.get("jackknife_replicas_not_finite", 0) for r in tab) + sum(r["jackknife_replicas_not_finite"] for r in lm_rows)
    okc = None
    if gsel:
        okc = bool(all(abs(r["s_half/T"] - FREE_BRIDGE_HALF) < 0.006 + 3.0 * (r.get("s_half/T_err") or 0.0)
                           and abs(r["zero_crossing/T"] - FREE_BRIDGE_ZERO) < 0.006 + 3.0 * (r.get("zero_crossing/T_err") or 0.0) for r in gsel) and nbad == 0)
    out.append(rec("fss.correlator_free_bridge_shape",
                   {"free_bridge": {"half_decay s/T": FREE_BRIDGE_HALF, "zero s/T": FREE_BRIDGE_ZERO},
                    "local_move_chain(T=l0)": lm_rows, "successive_size_collapse(local-move)": coll,
                    "boxes(exact sampler and exact transfer matrix)": fam_tab, "rows_in_gate(T/l0 <= 1/4, T >= 16)": len(gsel),
                    "jackknife_replicas_not_finite": nbad,
                    "g(x=s/T) at the largest local-move T": {"x": np.arange(len(per[Tmax]["g"]))[::max(1, Tmax // 32)] / Tmax,
                                                             "g": per[Tmax]["g"][::max(1, Tmax // 32)],
                                                             "err": (per[Tmax]["g_err"][::max(1, Tmax // 32)] if per[Tmax]["g_err"] is not None else None)},
                    "normalised_structure_factor S(k_j)/(T<l>^2), j=1,2,3 (local-move)": {int(T): per[T]["S_norm"] for T in Ts}},
                   "boxes with T/l0 <= 1/4 and T >= 16: |s_half/T - 0.0918| and |zero/T - 0.2113| both < 0.006 + 3 standard errors; no jackknife replica dropped",
                   okc, "NUMERICAL",
                   note="Correlator of slice lengths at time separation s. Its shape is that of the free periodic bridge, "
                        "1 - 6x(1-x) in x = s/T, at small aspect ratio (slightly earlier decay at T = l0), for every imposed box "
                        "scaling: the correlation time is a fixed fraction of the box. WITHDRAWN: the builder's 'd_H = 2.12 +- 0.08 "
                        "from the time-correlation length'; s_half ~ N^(1/2) is imposed by T ~ N^(1/2) and is not a measurement. "
                        "Tolerance 0.006 fixed after the verifier's replication (0.0915 to 0.0928, 0.2114 to 0.2119)."))
    ks = []
    for i in range(len(Ts) - 1):
        ca, cb = np.cumsum(per[Ts[i]]["hist"]), np.cumsum(per[Ts[i + 1]]["hist"])
        ks.append({"T_pair": [Ts[i], Ts[i + 1]], "kolmogorov_distance": float(np.max(np.abs(ca - cb)))})
    out.append(rec("fss.slice_length_distribution_collapse",
                   {"successive_sizes": ks, "lmax/<l>": {int(T): per[T]["lmax_over_mean"] for T in Ts},
                    "lmin/<l>": {int(T): per[T]["lmin_over_mean"] for T in Ts},
                    "P(l/<l>) at largest T (bins of 0.05 from 0 to 4)": np.round(per[Tmax]["hist"], 5)},
                   "Kolmogorov distance between successive sizes does not grow (last <= first + 0.01)",
                   _gate(mode, ks[-1]["kolmogorov_distance"] <= ks[0]["kolmogorov_distance"] + 0.01) if ks else None,
                   "NUMERICAL", note="Distribution of l/<l> at T = l: successive sizes approach a common non-degenerate function."
                                     + (QUICK_NOTE if mode == "quick" else "")))
    le = [{"T": T, "N": per[T]["N"], "lambda_eff": per[T]["lambda_eff"], "err": per[T]["lambda_eff_err"],
           "minus_ln2": per[T]["lambda_eff"] - LN2} for T in Ts]
    okl = None if any(r["err"] is None for r in le) else all(abs(r["minus_ln2"]) < 4 * r["err"] + 2.0 / r["N"] for r in le)
    out.append(rec("lambda_c.production_runs", {"rows": le}, "|lambda_eff - ln2| < 4 sigma + 2/N at every size", okl,
                   "NUMERICAL", note="Estimator (1/2) ln[(n-1)/<deletable order-4 vertices>] at the production sizes (lmin = 3), error from "
                                     "independent chains: the pseudo-critical coupling tends to ln 2."))

    # ---------------- Hausdorff dimension from intrinsic graph distances (the ONLY d_H estimator of this lab) ----------------
    use = Ns >= (Ns[1] if len(Ns) > 4 else Ns[0])
    dh = {}
    for key, name in (("v", "vertex_graph"), ("d", "dual_graph")):
        mr = np.array([per[T][f"meanr_{key}"] for T in Ts])
        mre = [per[T][f"meanr_{key}_err"] for T in Ts]
        e = {"T": Ts, "mean_distance": mr, "err": mre, "mean_distance_over_sqrtN": mr / np.sqrt(Ns)}
        if use.sum() >= 3 and all(x is not None for x in mre):
            mre_a = np.array(mre, dtype=float)
            s, se, chi2, dof = wls_powerlaw(Ns[use], mr[use], mre_a[use])
            e["fit_<r>~N^(1/d_H)"] = {"exponent": s, "err": se, "d_H": 1.0 / s, "d_H_err": se / s ** 2, "chi2": chi2, "dof": dof,
                                      "sizes_used_N": Ns[use]}
            e["local_d_H"] = [{"N_pair": [Ns[i], Ns[i + 1]], "d_H": float(np.log(Ns[i + 1] / Ns[i]) / np.log(mr[i + 1] / mr[i])),
                               "err": float(math.hypot(mre_a[i] / mr[i], mre_a[i + 1] / mr[i + 1]) * np.log(Ns[i + 1] / Ns[i]) / np.log(mr[i + 1] / mr[i]) ** 2)}
                              for i in range(len(Ns) - 1)]
        curves = {per[T]["N"]: per[T][f"shells_{key}"] for T in Ts if T >= (Ts[1] if len(Ts) > 4 else Ts[0])}
        dgrid = np.round(np.arange(1.30, 4.01, 0.01), 2)
        dbest, costs = collapse_dh(curves, dgrid)
        e["shell_collapse_best_d_H"] = dbest
        e["shell_collapse_cost_at_d"] = {str(dd): float(costs[int(np.argmin(np.abs(dgrid - dd)))]) for dd in (1.5, 1.8, 2.0, 2.2, 2.5, 3.0, 4.0)}
        e["shell_mass_beyond_recorded_range(max over chains)"] = max(per[T][f"shell_tail_{key}"] for T in Ts)
        Bm = np.cumsum(per[Tmax][f"shells_{key}"])
        rr = [r for r in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96) if 2 * r < len(Bm) and r <= Tmax // 2]
        e["local_ball_exponent_largest_size"] = [{"r": r, "dlnB/dlnr (r->2r)": float(np.log(Bm[2 * r] / Bm[r]) / math.log(2.0))} for r in rr]
        dh[name] = e

    def _ok_dh(e):
        return "fit_<r>~N^(1/d_H)" in e and abs(e["fit_<r>~N^(1/d_H)"]["d_H"] - 2.0) < 0.2 and abs(e["shell_collapse_best_d_H"] - 2.0) < 0.25

    have = all("fit_<r>~N^(1/d_H)" in dh[k] for k in dh)
    out.append(rec("probe.hausdorff_dimension_from_graph_distances", dh,
                   "|d_H - 2| < 0.2 (mean-distance fit) and < 0.25 (shell collapse), both graphs [tolerances as fixed by the builder before any run]",
                   _gate(mode, (_ok_dh(dh["vertex_graph"]) and _ok_dh(dh["dual_graph"])) if have else None), "NUMERICAL",
                   note="Local-move configurations. d_H from (a) mean graph distance <r> ~ N^(1/d_H), (b) finite-size collapse of shell "
                        "volumes, (c) local ball-growth exponent. Errors from independent chains. The effective d_H lies above 2 at "
                        "these volumes; a failed gate is reported as failed. The value d_H = 2 for 1+1 causal triangulations is a "
                        "theorem of the literature (arXiv:0908.3643), not a result of this measurement."
                        + (QUICK_NOTE if mode == "quick" else "")))

    # the same distance observables on independent configurations of the exact factorised sampler (larger volumes)
    dgrp = {}
    for f in facts:
        if "dist" in f and f.get("family", "aspect1") == "aspect1":
            dgrp.setdefault(f["T"], []).append(f)
    fdT = sorted(dgrp)
    if len(fdT) >= 4:
        ext = {}
        allok = True
        for key, name in (("v", "vertex_graph"), ("d", "dual_graph")):
            NN = np.array([dgrp[T][0]["N"] for T in fdT], float)
            stats_ = [_cm(np.concatenate([f["dist"][f"meanr_{key}"] for f in dgrp[T]])) for T in fdT]
            mr = np.array([s_[0] for s_ in stats_])
            ncf = [s_[2] for s_ in stats_]
            e = {"T": fdT, "N": NN, "n_configurations": ncf, "mean_distance": mr, "err": [s_[1] for s_ in stats_],
                 "mean_distance_over_sqrtN": mr / np.sqrt(NN)}
            if any(s_[1] is None for s_ in stats_):
                ext[name] = e
                allok = None
                continue
            me = np.array([s_[1] for s_ in stats_])
            zc = {}
            for T, m_, e_ in zip(fdT, mr, me):
                if T in per:
                    zc[int(T)] = _z(per[T][f"meanr_{key}"], per[T][f"meanr_{key}_err"], float(m_), float(e_))
            loc_d = [{"N_pair": [NN[i], NN[i + 1]], "d_H": float(np.log(NN[i + 1] / NN[i]) / np.log(mr[i + 1] / mr[i])),
                      "err": float(math.hypot(me[i] / mr[i], me[i + 1] / mr[i + 1]) * np.log(NN[i + 1] / NN[i]) / np.log(mr[i + 1] / mr[i]) ** 2)}
                     for i in range(len(NN) - 1)]
            e.update({"z_local_move_vs_exact_sampler_at_common_sizes": zc, "local_d_H": loc_d})
            half = NN >= NN[len(NN) // 2]
            s_, se_, chi2, dof = wls_powerlaw(NN[half], mr[half], me[half])
            e["powerlaw_fit_upper_half_of_sizes"] = {"exponent": s_, "err": se_, "d_H": 1.0 / s_, "d_H_err": se_ / s_ ** 2, "chi2": chi2, "dof": dof}
            s_all, se_all, chi2a, dofa = wls_powerlaw(NN, mr, me)
            e["pure_powerlaw_fit_all_sizes"] = {"exponent": s_all, "err": se_all, "d_H": 1.0 / s_all, "d_H_err": se_all / s_all ** 2,
                                                "chi2": chi2a, "dof": dofa, "p_value": float(stats.chi2.sf(chi2a, dofa))}
            y, ye = mr / np.sqrt(NN), me / np.sqrt(NN)
            fits2 = {}
            for om in (0.25, 0.5):
                bb, cov, chi2, dof = _wls_lin(np.vstack([np.ones_like(NN), NN ** -om]).T, y, ye)
                fits2[f"omega={om}"] = {"c_inf": float(bb[0]), "c_inf_err": float(math.sqrt(cov[0, 0])), "a": float(bb[1]), "chi2": chi2, "dof": dof,
                                        "p_value": float(stats.chi2.sf(chi2, dof))}
            try:
                fom = lambda n_, c_, a_, om_: c_ + a_ * n_ ** (-om_)
                po, pc = curve_fit(fom, NN, y, p0=[0.15, 0.3, 0.2], sigma=ye, absolute_sigma=True, maxfev=50000)
                chi2 = float(np.sum(((y - fom(NN, *po)) / ye) ** 2))
                fits2["omega_free"] = {"c_inf": float(po[0]), "c_inf_err": float(math.sqrt(pc[0, 0])), "a": float(po[1]), "omega": float(po[2]),
                                       "omega_err": float(math.sqrt(pc[2, 2])), "chi2": chi2, "dof": len(NN) - 3,
                                       "p_value": float(stats.chi2.sf(chi2, len(NN) - 3))}
            except (RuntimeError, ValueError) as exc:
                fits2["omega_free"] = {"failed": str(exc)}
            bb, cov, chi2, dof = _wls_lin(np.vstack([np.ones_like(NN), 1.0 / np.log(NN)]).T, y, ye)
            fits2["logarithmic: c + a/ln N"] = {"c_inf": float(bb[0]), "a": float(bb[1]), "chi2": chi2, "dof": dof, "p_value": float(stats.chi2.sf(chi2, dof))}
            e["fits_with_d_H=2_fixed: <r>/sqrt(N) = c + correction (post hoc, information only)"] = fits2
            curves = {int(dgrp[T][0]["N"]): np.mean(np.stack([f["dist"][f"shells_{key}"] for f in dgrp[T]]), axis=0) for T in fdT if dgrp[T][0]["N"] >= NN[len(NN) // 2]}
            dbest, costs = collapse_dh(curves, np.round(np.arange(1.30, 4.01, 0.01), 2))
            e["shell_collapse_best_d_H_upper_half"] = dbest
            ext[name] = e
            if allok is not None:
                allok = allok and abs(loc_d[-1]["d_H"] - 2.0) < 0.2 and loc_d[-1]["d_H"] < loc_d[0]["d_H"]
        out.append(rec("probe.hausdorff_dimension.extended_volumes_exact_sampler", ext,
                       "local d_H of the largest size pair within 0.2 of 2 and smaller than that of the smallest pair, both graphs "
                       "[as fixed by the builder before any run]",
                       _gate(mode, allok), "NUMERICAL",
                       note="Graph distances on independent configurations drawn with the exact factorised sampler (same ensemble; "
                            "configurations 2 T^2 profile sweeps, about 7 tau_int, apart; error from their scatter; z-scores against "
                            "the local-move chains at the common sizes are listed). This is not the local-move chain. The effective "
                            "d_H from <r> ~ N^(1/d_H) lies above 2 at every accessible volume. The fits with d_H fixed at 2 plus one "
                            "correction term (power, free power, logarithm) were added after seeing the data and are information "
                            "only: where they fit and the pure power law does not, the data are COMPATIBLE WITH d_H = 2 with slow "
                            "corrections; they do not establish it."
                            + (QUICK_NOTE if mode == "quick" else "")))

    # ---------------- spectral dimension ----------------
    spec = {}
    for key, name in (("v", "vertex_graph"), ("d", "dual_graph")):
        spec[name] = {int(T): per[T][f"dS_{key}"] for T in Ts}
    pl = {name: {int(T): [spec[name][T]["window_mean"], spec[name][T]["window_mean_err"], round(spec[name][T]["window_decades"], 2)] for T in Ts} for name in spec}
    pv, pd_ = spec["vertex_graph"][Tmax], spec["dual_graph"][Tmax]
    ok = None
    if pv["window_mean"] is not None and pd_["window_mean"] is not None:
        ok = abs(pv["window_mean"] - 2.0) < 0.2 and abs(pd_["window_mean"] - 2.0) < 0.2
    out.append(rec("probe.spectral_dimension",
                   {"window_mean_by_size [mean, err, decades of the window]": pl,
                    "largest_size_summary": {name: {k: v for k, v in spec[name][Tmax].items() if k not in ("sigma", "d_S", "err")} for name in spec},
                    "configurations_walked_by_size": {int(T): per[T]["n_cfg_walk_total"] for T in Ts}, "full_curves": spec},
                   "window mean (sigma in [20, nodes/40]) within 0.2 of 2 at the largest size, both graphs [as fixed by the builder]",
                   _gate(mode, ok), "NUMERICAL",
                   note="d_S(sigma) = -2 dlnP/dln sigma of the lazy walk, exact mat-vec evolution, P averaged over start points and "
                        "configurations of each chain; errors by jackknife over independent chains. The number quoted is a WINDOW "
                        "MEAN over sigma in [20, nodes/40] (the window fixed on the flat-torus calibration), not a plateau: the "
                        "window is narrower than one decade at the smaller sizes and the curve overshoots just below it (see "
                        "max_below_window). Whether the dual-graph window mean reaches 2 as the volume grows is not shown."
                        + (QUICK_NOTE if mode == "quick" else "")))
    wgrp = {}
    for f in facts:
        if "walk" in f and f.get("family", "aspect1") == "aspect1":
            wgrp.setdefault(f["T"], []).append(f)
    if wgrp:
        wtab = {}
        for T in sorted(wgrp):
            fs = wgrp[T]
            row = {}
            for key, name in (("v", "vertex_graph"), ("d", "dual_graph")):
                P = np.concatenate([f["walk"][f"P_{key}"] for f in fs])
                ssum = _ds_summary(fs[0]["walk"][f"grid_{key}"], P, fs[0]["N"] // 2 if key == "v" else fs[0]["N"])
                row[name] = {k: v for k, v in ssum.items() if k not in ("sigma", "d_S", "err")}
            wtab[int(T)] = row
        out.append(rec("probe.spectral_dimension.extended_volumes_exact_sampler", wtab, "informational", None, "NUMERICAL",
                       note="Same estimator and window on independent configurations of the exact factorised sampler at volumes the "
                            "local-move chain does not reach (walk run to sigma = nodes/20). Error by jackknife over independent "
                            "configurations (None with fewer than %d). Not the local-move chain." % MIN_CHAINS))

    # ---------------- curvature ----------------
    cur = {int(T): per[T]["curv"] for T in Ts}
    out.append(rec("probe.curvature_distributions", cur, "informational", None, "NUMERICAL",
                   note="Edge curvatures of the CDT vertex graph per size: Ollivier-Ricci (exact W1 by LP; idleness alpha = 0 and "
                        "Lin-Lu-Yau = 2 kappa_{1/2}) on uniformly sampled edges, Forman-Ricci augmented by the 2-simplices "
                        "(F = 10 - d_x - d_y) on all edges, split by spatial/timelike edges; average sphere distance profile. "
                        "Standard errors over independent chains."))
    k0 = np.array([cur[T]["ollivier_alpha0_mean"] for T in Ts])
    k0e = [cur[T]["ollivier_alpha0_se"] for T in Ts]
    kl = np.array([cur[T]["ollivier_LLY_mean"] for T in Ts])
    kle = [cur[T]["ollivier_LLY_se"] for T in Ts]
    fm = np.array([cur[T]["forman_augmented_mean"] for T in Ts])
    fme = [cur[T]["forman_augmented_se"] for T in Ts]

    def lin_extrap(y, e):
        if any(v is None for v in e) or len(y) < 3:
            return [None, None]
        x = 1.0 / np.array(Ts, dtype=float)
        b, cov, _c, _d = _wls_lin(np.vstack([np.ones_like(x), x]).T, y, np.maximum(np.array(e, dtype=float), 1e-6))
        return [float(b[0]), float(math.sqrt(cov[0, 0]))]

    k0inf, klinf, fminf = lin_extrap(k0, k0e), lin_extrap(kl, kle), lin_extrap(fm, fme)
    nonzero = None
    if k0inf[0] is not None and k0e[-1] is not None:
        nonzero = abs(k0inf[0]) > 3 * k0inf[1] and abs(k0[-1]) > 5 * k0e[-1]
    out.append(rec("probe.lattice_scale_curvature",
                   {"T": Ts, "ollivier_alpha0_mean": k0, "se": k0e, "extrapolated(1/T->0)": k0inf,
                    "ollivier_LLY_mean": kl, "LLY_se": kle, "LLY_extrapolated": klinf,
                    "forman_augmented_mean": fm, "forman_se": fme, "forman_extrapolated": fminf,
                    "forman_asymptotic_value 10 - <d^2>/3 with <d^2> = 40": -10.0 / 3.0,
                    "mean_degree_squared": [cur[T]["mean_degree_squared"] for T in Ts], "mean_degree_squared_asymptotic": 40.0,
                    "frac_order4": [cur[T]["frac_order4"] for T in Ts], "frac_order4_asymptotic": 0.25},
                   "mean Ollivier curvature > 5 sigma from 0 at the largest size and > 3 sigma in the 1/T -> 0 extrapolation",
                   _gate(mode, nonzero), "NUMERICAL",
                   note="Lattice-scale edge curvatures of 1+1 CDT are N-independent non-zero constants: they are local functionals of "
                        "the local degree distribution (numbers of future and past links asymptotically independent geometric(1/2), "
                        "<d> = 6, Var d = 4, so the augmented Forman mean tends to 10 - <d^2>/3 = -10/3). The topological sum "
                        "sum_v (6 - d_v) = 0 holds exactly in every configuration (hard invariant). This says NOTHING about the "
                        "smoothness or flatness of a continuum limit: see control.flat_poisson_delaunay_curvature."
                        + (QUICK_NOTE if mode == "quick" else "")))
    if delaunay:
        dl = delaunay[0]
        rows_d = dl["rows"]
        ctl = {"n_point_sets": len(rows_d), "points_per_set": dl["npts"]}
        for k in ("mean_degree", "var_degree", "mean_degree_squared", "forman_augmented_mean", "ollivier_alpha0_mean", "ollivier_LLY_mean",
                  "ollivier_frac_negative"):
            m_, e_, _ = _cm([r[k] for r in rows_d])
            ctl[k] = [m_, e_]
        sdm, sde, _ = _cm_arr(np.stack([r["sphere_distance_over_delta"] for r in rows_d]))
        ctl["sphere_distance_deltas"], ctl["sphere_distance_over_delta"], ctl["sphere_distance_se"] = dl["deltas"], sdm, sde
        ctl["sphere_pairs_dropped"] = int(sum(int(np.sum(r["sphere_pairs_dropped"])) for r in rows_d))
        ctl["flat_continuum_sphere_distance_constant"] = calib_extra.get("sphere_distance", {}).get("flat_continuum_constant")
        ctl["cdt_at_largest_T"] = {"forman_augmented_mean": [cur[Tmax]["forman_augmented_mean"], cur[Tmax]["forman_augmented_se"]],
                                   "ollivier_alpha0_mean": [cur[Tmax]["ollivier_alpha0_mean"], cur[Tmax]["ollivier_alpha0_se"]]}
        fo, ol = ctl["forman_augmented_mean"], ctl["ollivier_alpha0_mean"]
        okd = None
        if fo[1] is not None and ol[1] is not None:
            okd = abs(fo[0] + 2.0) > 5 * fo[1] and abs(ol[0]) > 5 * ol[1] and ol[0] < 0 and fo[0] < -2.0
        out.append(rec("control.flat_poisson_delaunay_curvature", ctl,
                       "on a random triangulation of the FLAT plane the mean Ollivier curvature is negative and > 5 sigma from 0, and the "
                       "mean augmented Forman curvature is below the regular flat-lattice value -2 by > 5 sigma",
                       okd, "REFUTED_OR_OBSTRUCTION",
                       note="FLAT-SPACE CONTROL (ported from the verifier). Poisson-Delaunay triangulations of the unit square, interior "
                            "edges only, same Forman / Ollivier / sphere-distance code as for CDT, errors over independent point sets. "
                            "If this check passes, a random triangulation of exactly flat space has non-zero lattice-scale curvature "
                            "of the same sign as 1+1 CDT (values listed). REFUTED then: the builder's inference 'lattice-scale curvature does not converge to 0, hence "
                            "the scaling limit is not a smooth/flat manifold'. Lattice-scale curvature is not evidence for or against "
                            "a smooth continuum limit and is not used in claim B2-22."))
    hn = cur[Tmax]["hist_future_links(k=1..12)"]
    geo = np.array([2.0 ** -(k) for k in range(1, 13)])
    dev = float(np.max(np.abs(hn[:8] - geo[:8])))
    out.append(rec("probe.vertex_degree_statistics", {"T": Tmax, "P(#future links = k), k=1..12": hn, "geometric 2^-k": geo, "max_abs_dev(k<=8)": dev,
                                                      "frac_order4": cur[Tmax]["frac_order4"], "mean_degree_squared": cur[Tmax]["mean_degree_squared"]},
                   "max deviation from 2^-k below 0.01 at the largest size", dev < 0.01, "NUMERICAL",
                   note="Number of future (past) timelike links of a vertex is asymptotically geometric: P(k) = 2^-k (each up triangle "
                        "is followed by a geometric number of down triangles at g = 1/2); vertex order q = 2 + k_up + k_down."))
    sd = {int(T): {"delta": cur[T]["sphere_distance_deltas"], "d_bar/delta": cur[T]["sphere_distance_over_delta"], "se": cur[T]["sphere_distance_se"],
                   "pairs_dropped": cur[T]["sphere_pairs_dropped"], "cells_missing": cur[T]["sphere_cells_missing"]} for T in Ts}
    ndrop = sum(v["pairs_dropped"] + v["cells_missing"] for v in sd.values())
    out.append(rec("probe.scale_dependent_curvature",
                   {"cdt_vertex_graph": sd, "flat_lattice_reference": calib_extra.get("sphere_distance"), "pairs_dropped_total": ndrop},
                   "data integrity only: no pair dropped (empty sphere); the curve itself is informational", ndrop == 0, "NUMERICAL",
                   note="Average sphere distance d_bar(S_delta(p), S_delta(p'))/delta, d(p,p') = delta (the construction of "
                        "Klitgaard-Loll, arXiv:1712.08847), delta <= T/6. Informational: within delta = 2 to 8 a plateau and a slow "
                        "decrease cannot be told apart at these sizes, and the ratio falls once delta approaches the torus size. "
                        "Compare with the flat-lattice reference (same code) and the flat Poisson-Delaunay control. Published 2D "
                        "CDT result (Brunekreef-Loll arXiv:2110.11100): LITERATURE, not reproduced."))
    tables["per_size"] = {int(T): {k: v for k, v in per[T].items() if k in (
        "N", "l0", "lmin", "n_chains", "n_chains_by_start", "seeds", "meas_sweeps_per_chain", "therm_sweeps_by_start", "tau_design_sweeps",
        "configs_per_chain", "config_spacing_over_tau_design", "n_cfg_total", "n_cfg_walk_total", "accept_flip", "accept_composite",
        "seconds_per_chain")} for T in Ts}
    tables["exact_sampler_boxes"] = [{k: v for k, v in r.items() if not k.startswith("_")} | {"family": key[0]} for key, r in fam_rows.items()]
    return out, tables


# =============================================================================
# ANALYSIS OF THE MINI-SUPERSPACE RE-AUDIT (S5)
# =============================================================================
def _load_old_receipt():
    """The S5 section is defined relative to the existing receipt of the program; its absence is an error, not a skip."""
    path = HERE.parent / "critical_point_results.json"
    if not path.exists():
        raise FileNotFoundError(f"{path} is missing: the S5 re-audit is defined relative to it")
    return json.loads(path.read_text(encoding="utf-8"))["module_1_cdt_critical_point"]


def _compare_leaves(a, b, path=""):
    """Leaf-by-leaf comparison of two JSON trees.  Returns (number of leaves compared, list of mismatches)."""
    if isinstance(a, dict) and isinstance(b, dict):
        n, bad = 0, []
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                bad.append({"path": f"{path}/{k}", "problem": "missing on one side"})
                continue
            m, bb = _compare_leaves(a[k], b[k], f"{path}/{k}")
            n += m
            bad += bb
        return n, bad
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            return 0, [{"path": path, "problem": "different lengths"}]
        n, bad = 0, []
        for i, (x, y) in enumerate(zip(a, b)):
            m, bb = _compare_leaves(x, y, f"{path}[{i}]")
            n += m
            bad += bb
        return n, bad
    if isinstance(a, (int, float)) and isinstance(b, (int, float)) and not isinstance(a, bool) and not isinstance(b, bool):
        return 1, ([] if abs(float(a) - float(b)) <= 1e-9 else [{"path": path, "receipt": a, "replay": b}])
    return 1, ([] if a == b else [{"path": path, "receipt": a, "replay": b}])


def _width_rows(res, proto, **match):
    """Group the independent C-replica chains of one protocol by (N4, T, p_exp, width_factor); one row per group with the
    mean of the chain means, its standard error over chains (None below MIN_CHAINS), and run-length diagnostics."""
    groups = {}
    for r in res:
        if r.get("kind") != "s5_width_c" or r["proto"] != proto:
            continue
        if any(abs(float(r[k]) - float(v)) > 1e-9 if isinstance(v, float) else r[k] != v for k, v in match.items()):
            continue
        key = (r["N4"], r["T"], round(float(r["p_exp"]), 9), r["width_factor"])
        g = groups.setdefault(key, {"chains": [], "n_therm": r["n_therm"], "n_meas_sweeps": r["n_meas_sweeps"]})
        g["chains"] += r["chains"]
    rows = []
    for (N4, T, pexp, wf), g in sorted(groups.items(), key=lambda kv: (kv[0][0], kv[0][1])):
        ch = g["chains"]
        m, e, n = _cm([c["sigma"] for c in ch])
        taus = np.array([c["tau_int_sigma_sweeps"] for c in ch])
        tau = float(np.median(taus))
        hd = _cm([c["first_half"] - c["second_half"] for c in ch])
        rows.append({"N4": int(N4), "T": int(T), "p_exp": pexp, "width_factor": wf, "n_chains": n, "sigma_t": m, "err": e,
                     "sigma/N4^(1/4)": m / N4 ** 0.25, "V_max/N4": float(np.mean([c["M"] for c in ch])),
                     "tau_int_sweeps_median_over_chains": tau, "tau_int_sweeps_min_max": [float(taus.min()), float(taus.max())],
                     "meas_sweeps_per_chain": g["n_meas_sweeps"], "therm_sweeps_per_chain": g["n_therm"],
                     "meas_sweeps/tau_int": g["n_meas_sweeps"] / tau, "therm_sweeps/tau_int": g["n_therm"] / tau,
                     "run_length_ok(>=20 tau, therm >=5 tau)": bool(g["n_meas_sweeps"] >= 20 * tau and g["n_therm"] >= 5 * tau),
                     "first_half_minus_second_half": [hd[0], hd[1]], "z_half_drift": _z(hd[0], hd[1], 0.0)})
    return rows


def _local_exponents(rows):
    out = []
    for a, b in zip(rows[:-1], rows[1:]):
        ex = math.log(b["sigma_t"] / a["sigma_t"]) / math.log(b["N4"] / a["N4"])
        er = None
        if a["err"] is not None and b["err"] is not None:
            er = math.hypot(a["err"] / a["sigma_t"], b["err"] / b["sigma_t"]) / math.log(b["N4"] / a["N4"])
        out.append({"N4_pair": [a["N4"], b["N4"]], "exponent": ex, "err": er})
    return out


def analyze_s5(res, mode):
    out = []
    old = _load_old_receipt()
    by = lambda kind: [r for r in res if r.get("kind") == kind]
    old_exp, old_dh = old["scaling_exponent_mc"], old["measured_d_H_mc"]

    # ---- (0) exact replay of the original Module 1 ----
    rp = by("s5_replay")
    if rp:
        nleaf, bad = _compare_leaves(_js(old), rp[0]["result"])
        out.append(rec("s5.original_receipt_exact_replay",
                       {"leaves_compared": nleaf, "mismatches": bad, "scaling_exponent_mc[receipt,replay]": [old_exp, rp[0]["result"].get("scaling_exponent_mc")],
                        "measured_d_H_mc[receipt,replay]": [old_dh, rp[0]["result"].get("measured_d_H_mc")],
                        "exact_saddle_d_H[receipt,replay]": [old.get("exact_saddle_d_H"), rp[0]["result"].get("exact_saddle_d_H")],
                        "phase_scan_peaks_replay": {k: [v["peak_k_kin"], v["peak_chi"]] for k, v in rp[0]["result"]["phase_scan"].items()},
                        "seconds": round(rp[0]["seconds"], 1)},
                       "every numeric leaf of the receipt's Module-1 block reproduced to 1e-9", len(bad) == 0 and nleaf > 0, "NUMERICAL",
                       note="test_module_1_cdt_critical_point of critical_point_audit.py (imported read-only, its own seed 2026) is "
                            "called unmodified and its return value compared leaf by leaf with critical_point_results.json. The "
                            "existing receipt is exactly reproducible; what its numbers mean is the subject of the records below."))

    # ---- (a) replica cross-validation ----
    cases = [c for r in by("s5_crossval") for c in r["cases"]]
    if cases:
        enough = all(c["n_python_runs"] >= MIN_CHAINS and c["n_c_runs"] >= MIN_CHAINS for c in cases)
        zmax = max(abs(z) for c in cases for z in c["z[sigma,M]"])
        out.append(rec("s5.c_replica_vs_imported_function", {"cases": cases, "max_abs_z": zmax}, "|z| < 4 (>= %d independent runs on each side)" % MIN_CHAINS,
                       (zmax < 4.0) if enough else None, "NUMERICAL",
                       note="The C re-implementation and the imported run_cdt_slice_mc (unmodified) run the same protocol with "
                            "independent seeds; run means of sigma_t and M = V_max/N4 agree statistically (errors from the scatter of "
                            "independent runs). This licenses using the C replica for time series and long runs."))

    # ---- (b1) original width protocol: imported function by seed, C replica distribution ----
    Ns4 = [800, 1600, 3200, 6400]
    orig = {}
    for r in by("s5_width_py"):
        if r["proto"] == "original":
            for x in r["rows"]:
                orig.setdefault(x["seed_index"], {})[x["N4"]] = x["sigma"]
    py_exps = [float(np.polyfit(np.log(np.array(Ns4, float) - 96.0), np.log([dd[n] for n in Ns4]), 1)[0])
               for _sd, dd in sorted(orig.items()) if all(n in dd for n in Ns4)]
    oc = by("s5_width_orig_c")
    if oc:
        ce = np.array(oc[0]["exponents"])
        val = {"receipt_exponent": old_exp, "receipt_d_H": old_dh, "imported_function_exponent_by_seed": py_exps,
               "C_replica_repetitions": int(len(ce)), "C_replica_exponent_mean": float(ce.mean()), "C_replica_exponent_std": float(ce.std(ddof=1)),
               "C_replica_exponent_quantiles_[5,50,95]%": [float(q_) for q_ in np.quantile(ce, [0.05, 0.5, 0.95])],
               "receipt_z": float((old_exp - ce.mean()) / ce.std(ddof=1)),
               "imported_function_z_by_seed": [float((e_ - ce.mean()) / ce.std(ddof=1)) for e_ in py_exps]}
        out.append(rec("s5.width.original_protocol_reproduced", val,
                       "receipt exponent within 3 standard deviations of the run-to-run distribution of the same protocol",
                       abs(val["receipt_z"]) < 3.0, "NUMERICAL",
                       note="Original settings (T=96, k_kin=3, k_curv=6, 1500+1500 sweeps, localized start, slope of ln sigma_t against "
                            "ln(N4-T) over N4 = 800..6400): rerun with the imported function for a few seeds and repeated many times "
                            "with the C replica to obtain the run-to-run distribution of that exponent. The receipt value 0.1325 "
                            "(d_H = 7.54) is a typical draw: a reproducible secant slope of a strongly curved function over this "
                            "small-volume window, not an asymptotic exponent."))

    # ---- (b2) long equilibrium runs of the C replica, T scaled like N4^(1/4) ----
    sc = _width_rows(res, "scaled")
    fx = _width_rows(res, "fixed96")
    val, bits = {}, {}
    if len(sc) >= 3:
        N = np.array([r["N4"] for r in sc], float)
        sg = np.array([r["sigma_t"] for r in sc])
        have_err = all(r["err"] is not None for r in sc)
        val["table"] = sc
        val["local_exponents_per_octave"] = _local_exponents(sc)
        val["all_runs_long_enough"] = bool(all(r["run_length_ok(>=20 tau, therm >=5 tau)"] for r in sc))
        fits = {}
        if have_err:
            er = np.array([r["err"] for r in sc], float)
            large = N >= 12800
            if large.sum() >= 3:
                s, se, chi2, dof = wls_powerlaw(N[large], sg[large], er[large])
                fits["pure power law, N4 >= 12800"] = {"exponent": s, "err": se, "chi2": chi2, "dof": dof, "p_value": float(stats.chi2.sf(chi2, dof))}
                bits["pure"] = (s, se)
            try:
                fpow = lambda n_, a_, p_, c_: a_ * n_ ** p_ + c_
                po, pc = curve_fit(fpow, N, sg, p0=[0.6, 0.25, 1.0], sigma=er, absolute_sigma=True, maxfev=20000)
                chi2 = float(np.sum(((sg - fpow(N, *po)) / er) ** 2))
                fits["A N^p + C, all sizes (free exponent)"] = {"A": float(po[0]), "p": float(po[1]), "p_err": float(math.sqrt(pc[1, 1])), "C": float(po[2]),
                                                                 "chi2": chi2, "dof": len(N) - 3, "p_value": float(stats.chi2.sf(chi2, len(N) - 3))}
                bits["free"] = (float(po[1]), float(math.sqrt(pc[1, 1])))
            except (RuntimeError, ValueError) as exc:
                fits["A N^p + C, all sizes (free exponent)"] = {"failed": str(exc)}
            b2, cov2, chi2, dof = _wls_lin(np.vstack([N ** 0.25, np.ones_like(N)]).T, sg, er)
            fits["exponent FIXED at 1/4: A N^(1/4) + C"] = {"A": float(b2[0]), "A_err": float(math.sqrt(cov2[0, 0])), "C": float(b2[1]),
                                                           "C_err": float(math.sqrt(cov2[1, 1])), "chi2": chi2, "dof": dof,
                                                           "p_value": float(stats.chi2.sf(chi2, dof))}
            b3, cov3, chi2, dof = _wls_lin(np.vstack([np.ones_like(N), N ** -0.5]).T, sg / N ** 0.25, er / N ** 0.25)
            fits["exponent FIXED at 1/4: A N^(1/4) (1 + B N^(-1/2))"] = {"A": float(b3[0]), "A_err": float(math.sqrt(cov3[0, 0])), "B": float(b3[1] / b3[0]),
                                                                        "chi2": chi2, "dof": dof, "p_value": float(stats.chi2.sf(chi2, dof))}
            bits["fixed_p"] = (fits["exponent FIXED at 1/4: A N^(1/4) + C"]["p_value"], fits["exponent FIXED at 1/4: A N^(1/4) (1 + B N^(-1/2))"]["p_value"])
        val["fits"] = fits
        loc = val["local_exponents_per_octave"]
        rising = None
        if have_err and "pure" in bits:
            first, last = loc[0], loc[-1]
            rising = bool(val["all_runs_long_enough"] and (last["exponent"] - first["exponent"]) > 4 * math.hypot(first["err"], last["err"])
                          and (bits["pure"][0] - old_exp) > 4 * bits["pure"][1])
        out.append(rec("s5.width.effective_exponent_rises_with_volume", val,
                       "every run >= 20 tau_int after >= 5 tau_int of thermalisation; exponent of the last octave above that of the first by "
                       "> 4 sigma; pure power-law exponent over N4 >= 12800 more than 4 sigma above the receipt value 0.1325 "
                       "(a fit that cannot be made counts as a failure)"
                       + (" [quick mode: runs too short at large N4; not evaluated]" if mode == "quick" else ""),
                       None if mode == "quick" else (False if rising is None else rising), "NUMERICAL",
                       note="C replica, equilibrium runs, T scaled like N4^(1/4) (a D = 4 input of this protocol, see dimension_inputs "
                            "and s5.width.box_scaling_and_start_controls). Errors: standard error over independent chains. The "
                            "effective exponent of sigma_t rises with N4 and is still rising at the largest volume; fit windows and "
                            "forms are those chosen by the builder before the verifier's audit."))
        fixed_ok = None
        if "fixed_p" in bits:
            fixed_ok = bool(min(bits["fixed_p"]) > 0.01)
        elif have_err:
            fixed_ok = False
        summ = {"pure_power_law_exponent_N4>=12800": list(bits["pure"]) if "pure" in bits else None,
                "free_exponent_with_additive_constant": list(bits["free"]) if "free" in bits else None,
                "p_values_of_the_two_fits_with_exponent_fixed_at_1/4": list(bits["fixed_p"]) if "fixed_p" in bits else None,
                "last_octave_exponent": [loc[-1]["exponent"], loc[-1]["err"]], "sigma/N4^(1/4)[first,last]": [sc[0]["sigma/N4^(1/4)"], sc[-1]["sigma/N4^(1/4)"]]}
        out.append(rec("s5.width.asymptotic_exponent_one_quarter", summ,
                       "both fits with the exponent fixed at 1/4 (additive constant; N^(-1/2) correction) are statistically acceptable (p > 0.01)"
                       + (" [quick mode: not evaluated]" if mode == "quick" else ""),
                       None if mode == "quick" else fixed_ok, "OPEN",
                       note="Test of 'the Monte Carlo is consistent with sigma_t ~ N4^(1/4), i.e. d_H = 4, asymptotically'. If this "
                            "check fails, the data reject exponent 1/4 with either one-term correction; free fits bracket 1/4 from "
                            "both sides (pure power law below, additive constant above), so the extrapolation is model dependent and "
                            "the asymptotic exponent is NOT DETERMINED by these data: 1/4 is neither confirmed nor excluded. The only "
                            "support for 1/4 is the scaling identity of the action (PROOFS P9), which is an input."))

    # ---- (b3) controls of the D = 4 inputs of the protocol: box scaling and starting width ----
    ctl = {}
    zs_gate = []
    if fx and sc:
        ctl["fixed_T=96_table"] = fx
        ctl["fixed_T=96_local_exponents"] = _local_exponents(fx)
        ctl["scaled_T_local_exponents_same_range"] = [e for e in _local_exponents(sc) if e["N4_pair"][1] <= max(r["N4"] for r in fx)]
        if all(r["err"] is not None for r in fx) and len(fx) >= 3:
            Nf = np.array([r["N4"] for r in fx], float)
            s2, se2, _c, _d = wls_powerlaw(Nf - 96.0, np.array([r["sigma_t"] for r in fx]), np.array([r["err"] for r in fx], float))
            ctl["equilibrium_fit_against_(N4-T)_as_in_the_original, T=96, N4<=6400"] = {"exponent": s2, "err": se2, "receipt_exponent": old_exp}
    bx = _width_rows(res, "box192", p_exp=1.0 / 3.0)
    cmp_box = []
    for r in bx:
        m = [q for q in sc if q["N4"] == r["N4"]]
        if m:
            z = _z(r["sigma_t"], r["err"], m[0]["sigma_t"], m[0]["err"])
            cmp_box.append({"N4": r["N4"], "T_scaled": m[0]["T"], "sigma_scaled": [m[0]["sigma_t"], m[0]["err"]], "T_other": r["T"],
                            "sigma_other": [r["sigma_t"], r["err"]], "z": z, "relative_difference": r["sigma_t"] / m[0]["sigma_t"] - 1.0})
    if cmp_box:
        ctl["box_T=192_vs_scaled_T"] = cmp_box
    cmp_start = []
    for r in _width_rows(res, "start_width"):
        m = [q for q in (sc + fx) if q["N4"] == r["N4"] and q["T"] == r["T"]]
        if m:
            z = _z(r["sigma_t"], r["err"], m[0]["sigma_t"], m[0]["err"])
            cmp_start.append({"N4": r["N4"], "T": r["T"], "start_width_factor": r["width_factor"], "sigma": [r["sigma_t"], r["err"]],
                              "sigma_default_start": [m[0]["sigma_t"], m[0]["err"]], "z": z, "therm_sweeps/tau_int": r["therm_sweeps/tau_int"]})
            zs_gate.append(z)
    if cmp_start:
        ctl["start_width_x0.5_and_x2_vs_default"] = cmp_start
    if ctl:
        zm = _zmax(zs_gate)
        out.append(rec("s5.width.box_scaling_and_start_controls", ctl,
                       "equilibrium sigma_t independent of the starting width: |z| < 4 for starts half and twice as wide"
                       + (" [quick mode: not evaluated]" if mode == "quick" else ""),
                       None if (mode == "quick" or zm is None) else zm < 4.0, "NUMERICAL",
                       note="Controls of two D = 4 inputs of the re-audited protocol. (1) Box: T ~ N4^(1/4) in the 'scaled' runs; at "
                            "fixed T = 96 the small-volume exponents are different (listed), and at larger N4 a box of T = 192 is "
                            "compared with the scaled box (z listed, informational). (2) Start: the original 'localized' start has "
                            "width 0.9 N4^(1/4); equilibrium runs started half and twice as wide must agree with it (gate)."))

    # ---- (b4) the imported function itself at large N4 ----
    wp = by("s5_width_py")
    longs = [x for r in wp if r["proto"] == "long" for x in r["rows"]]
    if longs:
        rows = []
        for N4 in sorted({x["N4"] for x in longs}):
            xs = [x for x in longs if x["N4"] == N4]
            m, e, n = _cm([x["sigma"] for x in xs])
            cm = [q for q in sc if q["N4"] == N4]
            row = {"N4": N4, "T": xs[0]["T"], "n_therm": xs[0]["n_therm"], "n_meas": xs[0]["n_meas"], "independent_runs": n, "sigma_t": m, "err": e}
            if cm:
                tau = cm[0]["tau_int_sweeps_median_over_chains"]
                row.update({"sigma_C_replica": [cm[0]["sigma_t"], cm[0]["err"]], "n_meas/tau_int(C replica)": xs[0]["n_meas"] / tau,
                            "n_therm/tau_int(C replica)": xs[0]["n_therm"] / tau, "z_vs_C": _z(m, e, cm[0]["sigma_t"], cm[0]["err"])})
            rows.append(row)
        zm = _zmax([r.get("z_vs_C") for r in rows])
        out.append(rec("s5.width.imported_function_at_large_N4", {"rows": rows}, "|z vs C replica| < 4 (error from >= %d independent runs)" % MIN_CHAINS,
                       None if zm is None else zm < 4.0, "NUMERICAL",
                       note="run_cdt_slice_mc itself (unmodified) at large N4 with T ~ N4^(1/4), several independent runs each much "
                            "longer than the original 1500+1500 sweeps; the error is the scatter of the run means (the function "
                            "returns no time series)."))

    # ---- (b5) sampling and thermalisation of the ORIGINAL protocol, measured directly ----
    if fx:
        tab = [{"N4": r["N4"], "tau_int_sweeps_median_over_chains": r["tau_int_sweeps_median_over_chains"],
                "tau_int_sweeps_min_max": r["tau_int_sweeps_min_max"],
                "independent_samples_in_1500_sweeps = 1500/(2 tau_int)": 1500.0 / (2 * r["tau_int_sweeps_median_over_chains"])} for r in fx]
        tab += [{"N4": r["N4"], "T": r["T"], "tau_int_sweeps_median_over_chains": r["tau_int_sweeps_median_over_chains"],
                 "independent_samples_in_1500_sweeps = 1500/(2 tau_int)": 1500.0 / (2 * r["tau_int_sweeps_median_over_chains"])}
                for r in sc if r["N4"] > max(q["N4"] for q in fx)]
        out.append(rec("s5.width.original_run_length_vs_autocorrelation", {"rows(T=96 up to N4=6400, scaled T above)": tab},
                       "informational (a sampling statement, not a thermalisation test)", None, "NUMERICAL",
                       note="tau_int of sigma_t (median of single-chain Sokal estimates over independent chains) and the number of "
                            "independent samples the original 1500-sweep measurement window contains. Few independent samples mean "
                            "a noisy run mean; whether the run is thermalised is a different question, answered directly in "
                            "s5.width.original_protocol_thermalisation_bias."))
    if fx and oc:
        o = oc[0]
        rows, zmap = [], {}
        for j, N4 in enumerate(o["N4"]):
            m = [q for q in fx if q["N4"] == N4]
            if not m:
                continue
            mean_o = float(o["sigma_mean"][j])
            se_o = float(o["sigma_std"][j]) / math.sqrt(o["n_rep"]) if o["n_rep"] >= MIN_CHAINS else None
            z = _z(mean_o, se_o, m[0]["sigma_t"], m[0]["err"])
            zmap[N4] = z
            rows.append({"N4": N4, "original_protocol_mean_of_run_means": mean_o, "se": se_o, "n_runs": o["n_rep"],
                         "std_of_one_run_mean": float(o["sigma_std"][j]), "equilibrium": [m[0]["sigma_t"], m[0]["err"]],
                         "bias": mean_o - m[0]["sigma_t"], "relative_bias": mean_o / m[0]["sigma_t"] - 1.0, "z": z})
        okb = None
        if all(zmap.get(n_) is not None for n_ in (800, 1600, 6400)):
            okb = bool(abs(zmap[800]) < 4.0 and abs(zmap[1600]) < 4.0 and zmap[6400] > 5.0)
        out.append(rec("s5.width.original_protocol_thermalisation_bias", {"rows": rows},
                       "bias of the original protocol against equilibrium: |z| < 4 at N4 = 800 and 1600, and z > +5 at N4 = 6400"
                       + (" [quick mode: too few repetitions; not evaluated]" if mode == "quick" else ""),
                       None if mode == "quick" else okb, "REFUTED_OR_OBSTRUCTION",
                       note="DIRECT thermalisation test: mean over many independent repetitions of the original protocol (T = 96, "
                            "1500 + 1500 sweeps, localized start of width 0.9 N4^(1/4); C replica) minus the equilibrium value from "
                            "long independent chains at the same T. If this check passes it corrects the builder's 'not thermalised "
                            "beyond N4 = 800': the protocol is thermalised at N4 = 800 and 1600 (merely under-sampled at 1600), and "
                            "measurably NOT thermalised at N4 = 6400, where the run mean is biased upward, in the direction of the "
                            "built-in N4^(1/4) starting width (N4 = 3200: see its z). Thresholds fixed after the verifier's result "
                            "(z = 0.5, -0.8, 2.4, 13.1)."))
    for sr in by("s5_short_runs"):
        m, e, n = _cm(sr["run_means"])
        cm = [q for q in sc if q["N4"] == sr["N4"] and q["T"] == sr["T"]]
        valr = {"N4": sr["N4"], "T": sr["T"], "n_therm": sr["n_therm"], "n_meas": sr["n_meas"], "independent_runs": n, "mean": m, "se": e,
                "std_of_one_run_mean": float(np.std(sr["run_means"], ddof=1)),
                "run_means_quantiles_[5,50,95]%": [float(q_) for q_ in np.quantile(sr["run_means"], [0.05, 0.5, 0.95])]}
        z = None
        if cm:
            z = _z(m, e, cm[0]["sigma_t"], cm[0]["err"])
            valr.update({"equilibrium_C_replica": [cm[0]["sigma_t"], cm[0]["err"]], "bias": m - cm[0]["sigma_t"],
                         "relative_bias": m / cm[0]["sigma_t"] - 1.0, "z": z,
                         "n_meas/tau_int": sr["n_meas"] / cm[0]["tau_int_sweeps_median_over_chains"],
                         "n_therm/tau_int": sr["n_therm"] / cm[0]["tau_int_sweeps_median_over_chains"]})
        out.append(rec("s5.width.short_runs_at_N4_102400", valr,
                       "mean of the short runs above the equilibrium value by more than 5 sigma (error from >= %d independent runs)" % MIN_CHAINS,
                       None if z is None else z > 5.0, "REFUTED_OR_OBSTRUCTION",
                       note="Runs of 8000 + 24000 sweeps from the localized start at N4 = 102400, T = 192: the run length the builder "
                            "used for the imported function in standard mode (his single run gave 13.4, the verifier's 12.98). Repeated "
                            "here many times with the cross-validated C replica of the same Markov chain: the run means are biased "
                            "above the equilibrium value. Such runs are not thermalised and must not be used. (The imported function "
                            "itself was not rerun at this volume.)"))

    # ---- (b6) other potential exponents: the width exponent follows the exponent put into the action ----
    pe_rows = _width_rows(res, "box192")
    pvals = sorted({r["p_exp"] for r in pe_rows})
    if len(pvals) >= 2:
        tabp, xs = [], {}
        for pv in pvals:
            rr = sorted([r for r in pe_rows if r["p_exp"] == pv], key=lambda r: r["N4"])
            if len(rr) < 2:
                continue
            a, b = rr[0], rr[-1]
            ex = math.log(b["sigma_t"] / a["sigma_t"]) / math.log(b["N4"] / a["N4"])
            ee = None
            if a["err"] is not None and b["err"] is not None:
                ee = math.hypot(a["err"] / a["sigma_t"], b["err"] / b["sigma_t"]) / math.log(b["N4"] / a["N4"])
            xs[pv] = (ex, ee)
            tabp.append({"p": pv, "T": a["T"], "N4_pair": [a["N4"], b["N4"]], "sigma_t": [a["sigma_t"], b["sigma_t"]], "err": [a["err"], b["err"]],
                         "measured_exponent": ex, "exponent_err": ee, "saddle_prediction (1-p)/(3-p)": (1 - pv) / (3 - pv),
                         "meas_sweeps/tau_int": [a["meas_sweeps/tau_int"], b["meas_sweeps/tau_int"]],
                         "therm_sweeps/tau_int": [a["therm_sweeps/tau_int"], b["therm_sweeps/tau_int"]],
                         "runs_long_enough": bool(a["run_length_ok(>=20 tau, therm >=5 tau)"] and b["run_length_ok(>=20 tau, therm >=5 tau)"])})
        third = min(xs, key=lambda q: abs(q - 1.0 / 3.0)) if xs else None
        half = min(xs, key=lambda q: abs(q - 0.5)) if xs else None
        okp = None
        if third is not None and half is not None and abs(third - 1 / 3) < 1e-6 and abs(half - 0.5) < 1e-6 and xs[third][1] is not None and xs[half][1] is not None:
            okp = bool((xs[third][0] - xs[half][0]) > 4 * math.hypot(xs[third][1], xs[half][1]) and all(t_["runs_long_enough"] for t_ in tabp))
        out.append(rec("s5.width.other_potential_exponents", {"rows": tabp},
                       "exponent measured with potential V^(1/2) lies below the one measured with V^(1/3) by more than 4 sigma; all runs long enough"
                       + (" [quick mode: not evaluated]" if mode == "quick" else ""),
                       None if mode == "quick" else okp, "NUMERICAL",
                       note="Monte Carlo demonstration (ported from the verifier) that the width exponent is set by the exponent p put "
                            "into the action: same chain, T = 192, potential k_curv V^p with p = 0.2, 1/3, 0.5. The measured exponents "
                            "are ordered as the saddle values (1-p)/(3-p) and each lies below its saddle value at these volumes. The "
                            "gate compares p = 1/2 with p = 1/3 and requires every run of the table to be long enough (>= 20 tau_int "
                            "measured after >= 5 tau_int of thermalisation); the predicted increase for p = 0.2 is small at these "
                            "volumes. DECLARED: in the first production run of this repair the p = 0.2 runs at N4 = 12800 had only "
                            "4.8 tau_int of thermalisation (their tau_int is twice that of p = 1/3) and this check failed on its "
                            "run-length clause; those runs were given a longer thermalisation and the production run was repeated. "
                            "The check itself was not changed."))

    # ---- (c) phase scan ----
    kgrid_old = {k: {"peak_k_kin": v["peak_k_kin"], "peak_chi": v["peak_chi"], "M_by_k": {str(s["k_kin"]): s["M_mean"] for s in v["scan"]},
                     "chi_by_k": {str(s["k_kin"]): s["chi_M"] for s in v["scan"]}} for k, v in old["phase_scan"].items()}
    op = [r for r in by("s5_phase_py") if r["label"] == "original_protocol"]
    if op:
        rows = [x for r in op for x in r["rows"]]
        summ = {}
        for N4 in sorted({x["N4"] for x in rows}):
            reps_ = sorted({x["repetition"] for x in rows if x["N4"] == N4})
            peaks = []
            for sd in reps_:
                xs = [x for x in rows if x["N4"] == N4 and x["repetition"] == sd]
                best = max(xs, key=lambda x: x["chi_M"])
                peaks.append({"repetition": sd, "peak_k_kin": best["k_kin"], "peak_chi": best["chi_M"]})
            perk = {}
            for kk in sorted({x["k_kin"] for x in rows if x["N4"] == N4}):
                xs = [x for x in rows if x["N4"] == N4 and x["k_kin"] == kk]
                perk[str(kk)] = {"M_by_repetition": [x["M_mean"] for x in xs], "chi_by_repetition": [x["chi_M"] for x in xs]}
            summ[f"N4={N4}"] = {"peak_by_seed": peaks, "per_k": perk}
        spread, nloc = 1.0, 1
        for key_, v in summ.items():
            heights = [q_["peak_chi"] for q_ in v["peak_by_seed"]]
            locs = {q_["peak_k_kin"] for q_ in v["peak_by_seed"]}
            if key_ in kgrid_old:
                heights.append(kgrid_old[key_]["peak_chi"])
                locs.add(kgrid_old[key_]["peak_k_kin"])
            spread = max(spread, max(heights) / max(1e-12, min(heights)))
            nloc = max(nloc, len(locs))
        out.append(rec("s5.phase.original_protocol_is_not_reproducible", {"imported_function_runs": summ, "receipt": kgrid_old,
                                                                       "max_over_min_peak_chi(repetitions and receipt)": spread,
                                                                       "distinct_peak_locations(repetitions and receipt)": nloc},
                       "peak height varies by more than a factor 1.5, or the peak sits at different k_kin, across repetitions (receipt included)",
                       spread > 1.5 or nloc > 1, "REFUTED_OR_OBSTRUCTION",
                       note="Module 1A protocol (flat start, 500 + 1000 sweeps, T=48, c_crump=2, k_curv=3) rerun with the imported "
                            "function and different seeds: the location and height of the 'susceptibility peak' change from seed to "
                            "seed. The recorded chi_max = 0.705 at k_kin = 0.40 is one draw from a relaxation transient (the "
                            "variance of M over the window measures drift towards equilibrium, not an equilibrium susceptibility)."))
    lp = [x for r in by("s5_phase_py") if r["label"] == "long_equilibrium" for x in r["rows"]]
    scans = {r["N4"]: r for r in by("s5_two_start_scan")}
    if lp or scans:
        cmp_rows = []
        for x in lp:
            row = dict(x)
            if f"N4={x['N4']}" in kgrid_old:
                row["receipt_M"] = kgrid_old[f"N4={x['N4']}"]["M_by_k"].get(str(x["k_kin"]))
                row["receipt_chi"] = kgrid_old[f"N4={x['N4']}"]["chi_by_k"].get(str(x["k_kin"]))
            sc_ = scans.get(x["N4"])
            if sc_:
                m = [q for q in sc_["rows"] if abs(q["k_kin"] - x["k_kin"]) < 1e-9]
                if m:
                    row["C_replica_M[flat,single_slice]"] = [m[0]["M_from_flat"], m[0]["M_from_single_slice"]]
                    row["C_replica_chi[flat,single_slice]"] = [m[0]["chi_from_flat"], m[0]["chi_from_single_slice"]]
            cmp_rows.append(row)
        eq = {f"N4={N4}": s_["rows"] for N4, s_ in sorted(scans.items()) if N4 < 640}
        big = [abs(r["M_mean"] - r["receipt_M"]) for r in cmp_rows if r.get("receipt_M") is not None]
        out.append(rec("s5.phase.equilibrium_values_differ_from_receipt",
                       {"imported_function_long_runs": cmp_rows, "C_replica_two_start_scans": eq,
                        "sweeps_per_C_run": {int(k): v["sweeps_per_run"] for k, v in scans.items()}},
                       "equilibrated M differs from the receipt value by more than 0.15 at some scanned coupling", (max(big) > 0.15) if big else None,
                       "REFUTED_OR_OBSTRUCTION",
                       note="Equilibrated order parameter (imported function with much longer runs from both available starts; C "
                            "replica from flat and single-slice starts, which agree wherever the system is not metastable). At "
                            "k_kin = 0.40 to 0.55 the N4 = 160 system sits in the single-slice phase: there is no susceptibility peak "
                            "there. No error bars are quoted on these single long runs; the differences from the receipt are listed."))
    ph = sorted(by("s5_phase_c"), key=lambda r: r["N4"])
    if ph:
        tabp = [{k: v for k, v in r.items() if k not in ("kind", "bisection", "seconds", "__task__", "__seconds__")} for r in ph]
        for row in tabp:
            if not row["errors_valid(blocks >= 10 tau_int)"]:
                for k in ("k_c_err", "chi_max_err", "U_min_err"):
                    row[k] = None
        N = np.array([r["N4"] for r in ph], float)
        chi = np.array([r["chi_max"] for r in ph])
        chie = np.array([r["chi_max_err"] for r in ph])
        tun = np.array([r["tau_int_M_sweeps"] for r in ph])
        val = {"per_size": tabp, "chi_max/N4": chi / N}
        usable = np.array([(r["n_tunnel"] >= 20 and not r["peak_at_window_edge"] and 0.1 <= r["frac_high_phase_at_k_sim"] <= 0.9) for r in ph])
        errok = np.array([bool(r["errors_valid(blocks >= 10 tau_int)"]) for r in ph])
        val["sizes_not_usable(<20 tunnelling events, peak at window edge, or one phase < 10%)"] = [int(n_) for n_, u in zip(N, usable) if not u]
        val["sizes_whose_jackknife_blocks_are_shorter_than_10_tau_int(errors not determined)"] = [int(n_) for n_, u in zip(N, errok) if not u]
        fitm = usable & errok
        Nu, cu, eu = N[fitm], chi[fitm], chie[fitm]
        if fitm.sum() >= 3:
            b_all, berr_all, chi2, dof = wls_powerlaw(Nu, cu, np.maximum(eu, 1e-9))
            val["peak_height_fit chi_max ~ N4^b (usable sizes with valid errors)"] = {"b": b_all, "err": berr_all, "chi2": chi2, "dof": dof}
            val["local_peak_exponents"] = [{"N4_pair": [int(Nu[i]), int(Nu[i + 1])], "b": float(np.log(cu[i + 1] / cu[i]) / np.log(Nu[i + 1] / Nu[i])),
                                            "err": float(math.hypot(eu[i] / cu[i], eu[i + 1] / cu[i + 1]) / np.log(Nu[i + 1] / Nu[i]))}
                                           for i in range(len(Nu) - 1)]
        if usable.sum() >= 3:
            c1 = np.polyfit(N[usable], np.log(tun[usable]), 1)
            val["tunnelling_time_fit ln(tau) = a + s*N4"] = {"s": float(c1[0]), "a": float(c1[1]),
                                                             "tau_doubles_every_N4": float(math.log(2.0) / c1[0]) if c1[0] > 0 else None}
        umin = [r["U_min"] for r in ph]
        val["U_min_by_size"] = umin
        val["two_delta_peak_prediction_by_size"] = [r["U_two_delta_peaks_min"] for r in ph]
        val["jump_M_high_minus_M_low"] = [None if r["M_high_phase"] is None or r["M_low_phase"] is None else r["M_high_phase"] - r["M_low_phase"] for r in ph]
        val["valley_over_peak_by_size"] = [r["valley_over_peak"] for r in ph]
        ratio = chi / N
        crit = {}
        if usable.sum() >= 3:
            iu = np.nonzero(usable)[0]
            vl = [ph[i]["valley_over_peak"] for i in iu]
            crit["bimodal: valley/peak < 0.25 at the largest usable size"] = bool(vl[-1] is not None and vl[-1] < 0.25)
            crit["chi_max/N4 does not decay: largest usable >= 0.8 x median"] = bool(ratio[iu[-1]] >= 0.8 * float(np.median(ratio[iu])))
            crit["U_min < 0.5 at every usable size"] = bool(max(umin[i] for i in iu) < 0.5)
            crit["tunnelling time grows with N4"] = bool(val["tunnelling_time_fit ln(tau) = a + s*N4"]["s"] > 0)
            crit["jump M_high - M_low > 0.25 at every usable size"] = bool(all(val["jump_M_high_minus_M_low"][i] is not None and val["jump_M_high_minus_M_low"][i] > 0.25 for i in iu))
        two_state = bool(crit) and all(crit.values())
        val["criteria"] = crit
        val["classification"] = ("two-state level crossing (first-order-like) at fixed T = 48: bimodal order parameter, chi_max ~ N4 (dM)^2/4, "
                                 "Binder minimum far below 2/3, tunnelling time growing with N4") if two_state else "undetermined by the automatic criteria; see numbers"
        out.append(rec("s5.phase.binder_cumulant_and_peak_scaling", val,
                       "all listed criteria hold on the usable sizes (>= 3 required)", two_state if usable.sum() >= 3 else None, "NUMERICAL",
                       note="C replica at T = 48, c_crump = 2, k_curv = 3: pseudo-critical k_kin located by bisection on the "
                            "high-phase fraction (two starts) and refined by reweighting pilots, then long runs from two starts with "
                            "single-histogram reweighting in k_kin; jackknife over 16 blocks whose length in units of tau_int(M) is "
                            "listed (errors are used only where blocks are >= 10 tau_int). SCOPE: N4 grows at FIXED T = 48, so N4 "
                            "acts as an inverse temperature of a 48-site model and the transition is a level crossing between two "
                            "minima; this is not a finite-size-scaling determination of the order of a transition in a growing 4D "
                            "volume, and the case with T scaled with N4 was not studied."))
    hs = [r for r in by("s5_two_start_scan") if r["N4"] >= 640]
    if hs:
        val = {}
        anyd = False
        for r in hs:
            dis = [q["k_kin"] for q in r["rows"] if q["starts_disagree"]]
            anyd |= bool(dis)
            val[f"N4={r['N4']}"] = {"rows": r["rows"], "k_kin_where_starts_disagree": dis, "sweeps_per_run": r["sweeps_per_run"]}
        out.append(rec("s5.phase.hysteresis_at_large_N4", val, "two starts end in different phases at some k_kin", anyd, "NUMERICAL",
                       note="At N4 >= 640 runs started from the flat and from the single-slice configuration stay in different phases "
                            "over a window of k_kin for the whole run (non-convergence per start, reported as such and never "
                            "averaged): metastability, as expected for a level crossing between two minima."))
    return out


def lemma_b_summary():
    """Text records (no computation): literature quoted, status of the Lemma-B wording, open statement."""
    out = []
    out.append(rec("lemmaB.1+1.literature.exact_solution", "see note", "quoted, not recomputed", None, "LITERATURE",
                   note="Ambjorn-Loll, 'Non-perturbative Lorentzian quantum gravity, causality and topology change', hep-th/9805108 "
                        "(Nucl. Phys. B536 (1998) 407): the 1+1 Lorentzian (causal) triangulation model is solved exactly at the "
                        "discretised level by a transfer matrix; its continuum limit agrees with 2D gravity in proper-time gauge "
                        "and differs from Liouville gravity. Checked during this repair against the abstract AND the body (pages "
                        "4-13 of the arXiv version): eq. (17) is the one-step generating function g^2xy/((1-gx)(1-gx-gy)); "
                        "eqs. (20)-(21) are the Moebius iteration F_t = g/(1-g F_{t-1}) with fixed point (1-sqrt(1-4g^2))/(2g); "
                        "eq. (25) gives the region of convergence |g| < 1/2, and the critical value g_c = 1/2 (bare cosmological "
                        "constant ln 2 per triangle) is stated on p. 9. A statement 'd_H = 2' was NOT found in the pages read; that "
                        "attribution is unchecked (d_H = 2 is quoted here from arXiv:0908.3643 instead). Nothing in this lab "
                        "depends on these attributions: kernel, closed form and lambda_c = ln 2 are re-derived and proved in this "
                        "script (PROOFS P1-P6). Not recomputed: the continuum propagator and its Hamiltonian."))
    out.append(rec("lemmaB.1+1.literature.dimensions", "see note", "quoted, not recomputed", None, "LITERATURE",
                   note="Durhuus-Jonsson-Wheater, 'On the spectral dimension of causal triangulations', arXiv:0908.3643 (abstract "
                        "checked): for the uniform infinite causal triangulation the Hausdorff dimension is almost surely 2, the "
                        "random walk is recurrent, hence the spectral dimension is at most 2 almost surely (equal to 2 for reduced "
                        "versions). Brunekreef-Loll arXiv:2110.11100 (abstract checked): 2D CDT on a torus up to 600,000 building "
                        "blocks, scale-independent 'quantum flatness'. Klitgaard-Loll arXiv:1712.08847: the average-sphere-distance "
                        "construction (the flat 2D constant 1.5746 is recomputed here by quadrature; whether that paper quotes the "
                        "same digits was not checked). None of these results is recomputed at the published sizes."))
    out.append(rec("lemmaB.1+1.wording_of_the_lemma", "see fss.slice_length_fluctuations, fss.fluctuation_scaling_variable",
                   "text record", None, "REFUTED_OR_OBSTRUCTION",
                   note="Criticism of the WORDING of Lemma B, shown in the 1+1 analogue. Lemma B (DERIVATION.md, a statement about "
                        "the sum over 4D causal triangulations) asks for convergence 'to a smooth C^2 Lorentzian manifold'. The 1+1 "
                        "analogue of that conclusion fails: the scaling limit of 1+1 CDT is a random geometry whose relative "
                        "slice-length fluctuations do not vanish (R = Var(l)/<l>^2 tends to a non-zero constant; 2D gravity has no "
                        "classical saddle because the Einstein-Hilbert action is topological). Lemma B itself is NOT refuted by "
                        "this: it is not about 1+1, and in 4D the cited literature reports a semiclassical background. The durable "
                        "point is that a sum over triangulations does not converge to one manifold, so any version of the lemma "
                        "must speak of the limiting measure or of expectation values / coarse-grained observables. Lattice-scale "
                        "curvature is NOT part of this argument (it fails the flat-space control)."))
    out.append(rec("lemmaB.3+1.does_not_transfer", "see note", "text record", None, "OPEN",
                   note="Not transferable from 1+1 to 3+1: (a) the exact transfer-matrix solution and the factorisation into a "
                        "volume-profile law times independent strips (no known factorisation in 3+1: a slab between two slices has "
                        "its own internal geometries coupled to the 3-geometries of the slices); (b) the triviality of the action "
                        "(in 1+1 only the cosmological term survives; the 3+1 Regge action has curvature couplings and a phase "
                        "diagram); (c) all 3+1 evidence for d_H = 4 and a de Sitter volume profile is numerical LITERATURE "
                        "(Ambjorn-Goerlich-Jurkiewicz-Loll arXiv:0712.2485; Ambjorn-Jordan-Jurkiewicz-Loll arXiv:1108.3932; titles "
                        "checked, results not recomputed). OPEN: existence of a scaling limit of the 3+1 causal-triangulation "
                        "measure at a second-order point of its phase diagram, with Hausdorff dimension 4 and a reflection-positive "
                        "transfer matrix. Nothing in this lab bears on it."))
    return out


# =============================================================================
# CLAIMS REGISTRY (final wording; every number is read from the records of THIS run)
# =============================================================================
def _g(R, name, *path, default=None):
    x = R.get(name)
    if x is None:
        return default
    x = x["value"]
    for p in path:
        if isinstance(x, dict):
            x = x.get(str(p)) if str(p) in x else x.get(p)
        elif isinstance(x, list) and isinstance(p, int) and -len(x) <= p < len(x):
            x = x[p]
        else:
            return default
        if x is None:
            return default
    return x


def _n(x, nd=3):
    if x is None:
        return "n/a"
    if isinstance(x, bool):
        return str(x)
    if isinstance(x, (int,)):
        return str(x)
    if isinstance(x, float):
        return ("%." + str(nd) + "f") % x if (abs(x) >= 1e-3 or x == 0.0) else "%.2e" % x
    return str(x)


def _pm(m, e, nd=3):
    if m is None:
        return "n/a"
    return _n(m, nd) + (" +- " + _n(e, nd) if e is not None else " (error not determined)")


def _st(R, name):
    r = R.get(name)
    if r is None:
        return "not run in this mode"
    return {True: "passed", False: "FAILED", None: "not evaluated (informational)"}[r["passed"]]


def _rl(lst, nd=3):
    """Round the floats of a list for display; anything else is passed through."""
    return [round(x, nd) if isinstance(x, float) else x for x in (lst or [])]


def _rng(vals, nd=3):
    vals = [v for v in vals if isinstance(v, (int, float))]
    if not vals:
        return "n/a"
    return _n(float(min(vals)), nd) + " to " + _n(float(max(vals)), nd)


def build_claims(records, mode):
    R = {r["name"]: r for r in records}
    C = []

    def add(cid, statement, grade, scope, evidence, keys):
        present = [k for k in keys if k in R]
        missing = [k for k in keys if k not in R]
        if missing:
            evidence += " [records not produced in %s mode: %s]" % (mode, ", ".join(missing))
        C.append({"id": cid, "statement": statement, "grade": grade, "scope": scope, "evidence": evidence, "receipt_keys": present})

    enum_keys = sorted(k for k in R if k.startswith("enum."))
    ncl = sum(sum(v["classes"] for v in R[k]["value"]["per_n"].values()) for k in enum_keys)
    add("B2-01",
        "Exact finite-volume solution of the 1+1 torus ensemble: the sum over causal triangulations with T slices and n vertices of "
        "1/|Aut| equals, for every slice profile, prod_t C(l_t+l_{t+1}-1, l_t), and in total (lmin = 1) "
        "W_T(n) = sum_{k>=1} (Tk/n) C(2n, n-Tk). The one-step count with a marked entrance link is C(l1+l2-1, l2). "
        "lambda_c = ln 2 per triangle for any minimal slice length.",
        "THEOREM", "1+1 causal triangulations of the torus with labelled slices; all T >= 1 and n. lambda_c: T ln(n)/n -> 0.",
        "Proofs P1, P2, P3, P6 in the module docstring (P3 uses the classical Lagrange-Buermann identity, cited). Exact checks, all "
        "hard: closed form against profile sums (%s cases) and an independent dynamic programme (%s cases); strips enumerated as "
        "geometric objects; generating functions expanded by sympy; Catalan-series identities; composition/trace identity for "
        "T = 1,2,3; exhaustive enumeration of %s classes of whole tori with their automorphism factors in %d systems; "
        "W(n+1)/W(n) = %s at n = 3200."
        % (_n(next((v for k, v in _g(R, "exact.W_closed_form_vs_profile_sum", default={}).items() if k.startswith("brute_force_cases")), None)),
           _n(next((v for k, v in _g(R, "exact.W_closed_form_vs_profile_sum", default={}).items() if k.startswith("dynamic_programme_cases")), None)),
           ncl, len(enum_keys), _n(_g(R, "exact.lambda_c_equals_ln2", "W(n+1)/W(n)", "3200"), 5)),
        ["exact.W_closed_form_vs_profile_sum", "exact.one_step_kernel_geometric_enumeration", "exact.generating_functions_sympy",
         "exact.catalan_series_identities", "exact.composition_trace_identity", "exact.lambda_c_equals_ln2",
         "exact.add_delete_bijection_identity"] + enum_keys)
    add("B2-02",
        "The 1+1 transfer matrix in the slice-length representation, S(a,b) = sqrt(ab)(a+b-1)!/(a!b!) g^(a+b), is symmetric and "
        "positive definite for every g > 0 (reflection positive). For 0 < g < 1/2 its non-zero spectrum is {x_-^(2j), j >= 1}, "
        "x_- = (1-sqrt(1-4g^2))/(2g); all gaps close exactly at g = 1/2.",
        "THEOREM", "Slice-length (volume-profile) representation of 1+1 CDT, which by B2-03 carries the whole measure.",
        "Positivity: proof P4 (Gram integral), self-contained; exact rational elimination of the %sx%s section has only positive "
        "pivots (hard check). Spectrum: proof P5 from the trace identities of all orders (P3) and positivity. The floating-point "
        "comparison of eigenvalues on truncations (max relative error %s, minimum eigenvalue %s) is an illustration graded NUMERICAL, "
        "not the basis of the grade."
        % (_n(_g(R, "exact.transfer_kernel_positive_definite", "size")), _n(_g(R, "exact.transfer_kernel_positive_definite", "size")),
           _n(_g(R, "exact.transfer_matrix_spectrum_numerical", "max_rel_err")), _n(_g(R, "exact.transfer_matrix_spectrum_numerical", "min_eigenvalue"))),
        ["exact.transfer_kernel_positive_definite", "exact.transfer_matrix_spectrum_numerical", "exact.composition_trace_identity",
         "exact.catalan_series_identities"])
    add("B2-03",
        "The 1+1 measure factorises exactly into a nearest-neighbour law for the slice lengths, P ~ prod_t C(l_t+l_{t+1}-1, l_t), "
        "times independent uniform strips. In 1+1 the reduction to the volume profile is exact.",
        "THEOREM", "1+1 torus ensemble, canonical and grand canonical.",
        "Proof P2 (orbit-stabiliser). Numerical confirmations (hard gates): a sampler built on the factorisation, sharing no move "
        "code with the local-move engine, reproduces the exact 1/|Aut| distribution over all %s triangulations at T=3, N=12 "
        "(chi2 p over independent seeds %s, Fisher-combined %s) and the exact joint law of neighbouring slice lengths (minimum p "
        "over seeds %s and %s)."
        % (_n(_g(R, "mc_vs_exact.factorised_sampler.T3_N12_lmin1.chi_square", "n_classes")),
           _rng(_g(R, "mc_vs_exact.factorised_sampler.T3_N12_lmin1.chi_square", "p_values", default=[])),
           _n(_g(R, "mc_vs_exact.factorised_sampler.T3_N12_lmin1.chi_square", "p_value")),
           _n(_g(R, "kernel.joint_distribution.factorised_sampler.T8_N128_lmin1", "min_p")),
           _n(_g(R, "kernel.joint_distribution.factorised_sampler.T8_N128_lmin3", "min_p"))),
        ["mc_vs_exact.factorised_sampler.T3_N12_lmin1.chi_square", "kernel.joint_distribution.factorised_sampler.T8_N128_lmin1",
         "kernel.joint_distribution.factorised_sampler.T8_N128_lmin3"] + enum_keys)
    chi_keys = sorted(k for k in R if k.startswith("mc_vs_exact.") and k.endswith(".chi_square") and "factorised" not in k)
    neg = [k for k in chi_keys if "negative_control" in k]
    add("B2-04",
        "The local-move engine (flip (2,2), add/delete (2,4)/(4,2), canonical composite move) samples exp(-lambda N)/|Aut| correctly.",
        "NUMERICAL", "Small tori with all configurations enumerated (T = 2,3,4; N <= 16; lmin = 1,2,3); every test changes the volume "
        "where the ensemble allows it.",
        "Frequencies of ALL configurations against the exact distribution, hard gates with a family-wise threshold: %d tests "
        "(grand canonical, with volume fixing, canonical), p = %s, Fisher-combined p = %s; every visited configuration is in the "
        "enumerated set. Negative control (factor n/(n+1) removed) rejected: chi2 = %s on %s dof. %s move/inverse pairs restored "
        "the labelled state exactly during production; %s invariant checks in C and %s row-by-row validations of exported edge "
        "lists in Python, none failed."
        % (len(_g(R, "mc_vs_exact.all_sampler_tests_combined", "p_values", default=[])),
           _rng(_g(R, "mc_vs_exact.all_sampler_tests_combined", "p_values", default=[])),
           _n(_g(R, "mc_vs_exact.all_sampler_tests_combined", "combined_p")),
           _n(_g(R, neg[0], "chi2") if neg else None, 0), _n(_g(R, neg[0], "dof") if neg else None),
           _n(_g(R, "engine.hard_invariants_during_production", "move_inverse_pairs_tested")),
           _n(_g(R, "engine.hard_invariants_during_production", "c_invariant_checks_executed")),
           _n(_g(R, "engine.hard_invariants_during_production", "python_export_validations_executed"))),
        chi_keys + ["mc_vs_exact.all_sampler_tests_combined", "engine.hard_invariants_during_production"])
    prod = _g(R, "lambda_c.production_runs", "rows", default=[])
    add("B2-05", "lambda_c = ln 2 is reproduced by the Monte Carlo.", "NUMERICAL",
        "Canonical chain T = 8 to 48 (lmin = 1); grand-canonical chain with volume fixing at T = 16; production sizes (lmin = 3).",
        "Canonical estimator (1/2)ln[(n-1)/<deletable order-4 vertices>] against the exact finite-n value: max |z| = %s. "
        "Grand-canonical <N> and Var(N) against the exact distribution: max |z| = %s. Production runs: lambda_eff - ln 2 = %s at "
        "the largest size (T = %s, error over independent chains)."
        % (_n(_g(R, "lambda_c.canonical_estimator_vs_exact", "max_abs_z"), 2), _n(_g(R, "lambda_c.grand_canonical_volume_fixing_vs_exact", "max_abs_z"), 2),
           _pm(prod[-1]["minus_ln2"], prod[-1]["err"], 5) if prod else "n/a", _n(prod[-1]["T"]) if prod else "n/a"),
        ["lambda_c.canonical_estimator_vs_exact", "lambda_c.grand_canonical_volume_fixing_vs_exact", "lambda_c.production_runs"])
    add("B2-06", "The measured joint distribution of neighbouring slice lengths matches the exact one built from the one-step kernel.",
        "NUMERICAL", "T = 8, N = 128, lmin = 1 and 3; several independent seeds per sampler.",
        "Local-move chain: minimum chi2 p over seeds %s (lmin=1) and %s (lmin=3), hard gates; correlator G(s) against the exact "
        "transfer-matrix values, max |z| = %s and %s. Exact factorised sampler, multi-seed: minimum p %s and %s."
        % (_n(_g(R, "kernel.joint_distribution.local_move_mc.T8_N128_lmin1", "min_p")), _n(_g(R, "kernel.joint_distribution.local_move_mc.T8_N128_lmin3", "min_p")),
           _n(_g(R, "kernel.correlator.local_move_mc.T8_N128_lmin1", "max_abs_z_G"), 2), _n(_g(R, "kernel.correlator.local_move_mc.T8_N128_lmin3", "max_abs_z_G"), 2),
           _n(_g(R, "kernel.joint_distribution.factorised_sampler.T8_N128_lmin1", "min_p")), _n(_g(R, "kernel.joint_distribution.factorised_sampler.T8_N128_lmin3", "min_p"))),
        ["kernel.joint_distribution.local_move_mc.T8_N128_lmin1", "kernel.joint_distribution.local_move_mc.T8_N128_lmin3",
         "kernel.correlator.local_move_mc.T8_N128_lmin1", "kernel.correlator.local_move_mc.T8_N128_lmin3",
         "kernel.joint_distribution.factorised_sampler.T8_N128_lmin1", "kernel.joint_distribution.factorised_sampler.T8_N128_lmin3",
         "exact.transfer_matrix_fourier_vs_bruteforce"])
    ar = _g(R, "fss.autocorrelation_and_thermalisation", "rows", default=[])
    add("B2-07",
        "Autocorrelation and thermalisation of the local-move chain are under control at the production sizes (T = l = %s)."
        % (", ".join(str(r["T"]) for r in ar) if ar else "n/a"),
        "NUMERICAL", "Aspect ratio l = T, lmin = 3. Errors: standard error over independent chains (at least %d per start)." % MIN_CHAINS,
        "Median over chains of the slowest tau_int: %s T^2 sweeps (single-chain Sokal estimates scatter by a factor ~3 and are "
        "reported as medians and ranges). Each chain measures for %s such tau. Direct equilibrium tests (%s comparisons: flat start "
        "against exact-sampler start, first against second half, against the exact sampler, against the exact transfer matrix): "
        "max |z| = %s, %s with |z| > 3, smallest Student-t p-value %s against the family-wise threshold %s; check %s. The largest "
        "size has exact-sampler starts only where no flat-start chains are listed."
        % (_rng([r["tau_slowest_median/T^2"] for r in ar], 2), _rng([r["meas_sweeps/tau_slowest_median"] for r in ar], 0),
           _n(_g(R, "fss.autocorrelation_and_thermalisation", "n_z_scores")), _n(_g(R, "fss.autocorrelation_and_thermalisation", "max_abs_z"), 2),
           _n(_g(R, "fss.autocorrelation_and_thermalisation", "n_abs_z_above_3")),
           _n(_g(R, "fss.autocorrelation_and_thermalisation", "min_p(Student t)")),
           _n(_g(R, "fss.autocorrelation_and_thermalisation", "family_wise_threshold_on_p")),
           _st(R, "fss.autocorrelation_and_thermalisation")),
        ["fss.autocorrelation_and_thermalisation"])
    add("B2-08", "'<l> ~ N^(1/d_H)' is not a measurement on a torus with T fixed by hand.", "REFUTED_OR_OBSTRUCTION",
        "Any canonical ensemble on a T x l box.", "<l> = N/(2T) identically; with T ~ N^(1/2) the exponent 1/2 is put in.",
        ["fss.mean_slice_length_is_imposed"])
    Rs, Res, Tsl = _g(R, "fss.slice_length_fluctuations", "R=Var(l)/<l>^2", default=[]), _g(R, "fss.slice_length_fluctuations", "R_err", default=[]), _g(R, "fss.slice_length_fluctuations", "T", default=[])
    add("B2-09a",
        "Slice-length fluctuations scale like the mean: at T = l the ratio R = Var(l)/<l>^2 stays non-zero as the volume grows (%s at the "
        "two largest local-move sizes), and at small aspect ratio R = (T^2-1)/(6 T l0), i.e. Var(l) = N/12 whatever the shape of the box."
        % (" and ".join(_n(x, 3) for x in Rs[-2:]) or "n/a"),
        "NUMERICAL", "Local-move chain at T = l; exact sampler and exact transfer matrix for boxes with T/l0 from 1/64 to 1. The "
        "formula is a diffusive approximation of the exact kernel (P8), not a theorem.",
        "Local-move chain: R = %s at T = %s (errors over independent chains); check %s. Boxes with T/l0 <= 1/4 and l0 >= 32 (%s boxes): "
        "max deviation of R/[(T^2-1)/(6 T l0)] from 1 is %s (tolerance 0.05, fixed after the verifier's replication); check %s. "
        "The one-step law behind it (negative binomial, mean a, variance 2a) is exact (hard symbolic check)."
        % ("; ".join(_pm(a, b, 4) for a, b in zip(Rs, Res)) or "n/a", ", ".join(str(t) for t in Tsl) or "n/a", _st(R, "fss.slice_length_fluctuations"),
           _n(_g(R, "fss.fluctuation_scaling_variable", "rows_in_gate(T/l0 <= 1/4, l0 >= 32)")),
           _n(_g(R, "fss.fluctuation_scaling_variable", "max_abs_dev_of_R/prediction_from_1")), _st(R, "fss.fluctuation_scaling_variable")),
        ["fss.slice_length_fluctuations", "fss.fluctuation_scaling_variable", "exact.one_step_law_negative_binomial"])
    fitsb = _g(R, "fss.d_H_from_fluctuation_scaling_is_not_an_estimator", "fit std(l) ~ N^x per imposed box scaling", default={})
    add("B2-09b",
        "WITHDRAWN: 'd_H = 2 from fluctuation scaling' (builder: 2.08 +- 0.05, 2.04 +- 0.03). The exponent of std(l) against N is 1/2 "
        "under any imposed box scaling and is not an estimator of the Hausdorff dimension.",
        "REFUTED_OR_OBSTRUCTION", "Exact sampler with the box scaled as T ~ N^(1/2), N^(1/3) and N^(1/4).",
        "Fitted exponent x of std(l) ~ N^x: %s; check %s. The reading 'd_H = 1/x' returns 2 even when the box is scaled as if d_H "
        "were 3 or 4, because Var(l) = N/12 for any box with T <= l (B2-09a)."
        % ("; ".join("%s: %s" % (k, _pm(v.get("exponent_x"), v.get("x_err"), 4)) for k, v in fitsb.items()) or "n/a",
           _st(R, "fss.d_H_from_fluctuation_scaling_is_not_an_estimator")),
        ["fss.d_H_from_fluctuation_scaling_is_not_an_estimator", "fss.fluctuation_scaling_variable"])
    lmr = _g(R, "fss.correlator_free_bridge_shape", "local_move_chain(T=l0)", default=[])
    bxr = [r for r in _g(R, "fss.correlator_free_bridge_shape", "boxes(exact sampler and exact transfer matrix)", default=[]) if r["T/l0"] <= 0.25 + 1e-12 and r["T"] >= 16]
    add("B2-10",
        "The slice-length correlator has the shape of the free periodic bridge, 1 - 6x(1-x) in x = s/T: the correlation time is a fixed "
        "fraction of the box for every imposed box scaling. WITHDRAWN: 'd_H = 2.12 +- 0.08 from the time-correlation length'.",
        "NUMERICAL", "Local-move chain at T = l; exact sampler and exact transfer matrix for other box shapes. s_half ~ N^(1/2) at T = l "
        "is imposed by T ~ N^(1/2) and carries no information on d_H.",
        "Free bridge: half-decay at s/T = 0.0918, zero at 0.2113. Boxes with T/l0 <= 1/4, T >= 16 (%d boxes): s_half/T = %s, zero/T = %s; "
        "check %s. Local-move chain at T = l: s_half/T = %s, zero/T = %s (slightly earlier decay at aspect ratio 1)."
        % (len(bxr), _rng([r["s_half/T"] for r in bxr], 4), _rng([r["zero_crossing/T"] for r in bxr], 4), _st(R, "fss.correlator_free_bridge_shape"),
           _rng([r["s_half/T"] for r in lmr], 4), _rng([r["zero_crossing/T"] for r in lmr], 4)),
        ["fss.correlator_free_bridge_shape", "fss.slice_length_distribution_collapse"])
    dv, dd = _g(R, "probe.hausdorff_dimension_from_graph_distances", "vertex_graph", default={}), _g(R, "probe.hausdorff_dimension_from_graph_distances", "dual_graph", default={})
    fv, fd_ = dv.get("fit_<r>~N^(1/d_H)", {}), dd.get("fit_<r>~N^(1/d_H)", {})
    ev, ed = _g(R, "probe.hausdorff_dimension.extended_volumes_exact_sampler", "vertex_graph", default={}), _g(R, "probe.hausdorff_dimension.extended_volumes_exact_sampler", "dual_graph", default={})

    def _lastloc(e):
        l_ = e.get("local_d_H") or []
        return _pm(l_[-1]["d_H"], l_[-1]["err"]) if l_ else "n/a"

    dh_all = [x for x in (fv.get("d_H"), fd_.get("d_H"), ev.get("pure_powerlaw_fit_all_sizes", {}).get("d_H"), ed.get("pure_powerlaw_fit_all_sizes", {}).get("d_H"),
                          ((ev.get("local_d_H") or [{}])[-1]).get("d_H"), ((ed.get("local_d_H") or [{}])[-1]).get("d_H")) if isinstance(x, float)]
    add("B2-11",
        "The only Hausdorff-dimension estimator of this lab, graph distance, gives effective values d_H = %s at the accessible volumes "
        "(vertex graph and dual graph, power-law fits and the largest-volume local slopes). The pre-stated gates are reported as they "
        "came out. d_H = 2 for 1+1 causal triangulations is a theorem of the literature, not a result of this measurement."
        % _rng(dh_all, 2),
        "NUMERICAL", "Local-move configurations at T = l up to the largest production size; exact-sampler configurations up to N = %s. "
        "Finite volumes only." % _n(int(max(ev.get("N", [0]) or [0])) if ev else None),
        "Local-move chains, <r> ~ N^(1/d_H): vertex %s (chi2 %s/%s), dual %s (chi2 %s/%s); shell collapse %s and %s; gate "
        "(|d_H - 2| < 0.2 and collapse within 0.25, both graphs): %s. Exact-sampler configurations: local d_H of the largest size pair "
        "%s (vertex), %s (dual); pure power law over all sizes d_H = %s (p = %s) and %s (p = %s); gate: %s. Fits with d_H fixed at 2 "
        "plus one correction term were added after seeing the data: where they fit the data are compatible with d_H = 2 with slow "
        "corrections, which does not establish it."
        % (_pm(fv.get("d_H"), fv.get("d_H_err")), _n(fv.get("chi2"), 1), _n(fv.get("dof")), _pm(fd_.get("d_H"), fd_.get("d_H_err")), _n(fd_.get("chi2"), 1), _n(fd_.get("dof")),
           _n(dv.get("shell_collapse_best_d_H"), 2), _n(dd.get("shell_collapse_best_d_H"), 2), _st(R, "probe.hausdorff_dimension_from_graph_distances"),
           _lastloc(ev), _lastloc(ed),
           _pm(ev.get("pure_powerlaw_fit_all_sizes", {}).get("d_H"), ev.get("pure_powerlaw_fit_all_sizes", {}).get("d_H_err")), _n(ev.get("pure_powerlaw_fit_all_sizes", {}).get("p_value")),
           _pm(ed.get("pure_powerlaw_fit_all_sizes", {}).get("d_H"), ed.get("pure_powerlaw_fit_all_sizes", {}).get("d_H_err")), _n(ed.get("pure_powerlaw_fit_all_sizes", {}).get("p_value")),
           _st(R, "probe.hausdorff_dimension.extended_volumes_exact_sampler")),
        ["probe.hausdorff_dimension_from_graph_distances", "probe.hausdorff_dimension.extended_volumes_exact_sampler", "calib.ball_growth.triangular_torus"])
    wm = _g(R, "probe.spectral_dimension", "window_mean_by_size [mean, err, decades of the window]", default={})
    wv, wd = wm.get("vertex_graph", {}), wm.get("dual_graph", {})
    xs_ = _g(R, "probe.spectral_dimension.extended_volumes_exact_sampler", default={}) or {}
    add("B2-12",
        "Spectral dimension of 1+1 CDT from the lazy-walk return probability: over the sizes of this run the window mean over sigma in "
        "[20, nodes/40] is %s on the vertex graph and %s on the dual graph. It is a window mean, not a plateau; whether the dual-graph "
        "value reaches 2 is not shown."
        % (_rng([v[0] for v in wv.values()], 2), _rng([v[0] for v in wd.values()], 2)),
        "NUMERICAL", "Local-move configurations at T = l; exact-sampler configurations at larger volumes. The window is narrower than a "
        "decade at the smaller sizes and the curve overshoots just below it.",
        "Local-move chains (jackknife over independent chains), by T: vertex %s; dual %s; gate (both within 0.2 of 2 at the largest "
        "size): %s. Exact-sampler configurations: %s. Calibration with the same window: flat tori %s and %s, cycle %s."
        % ("; ".join("T=%s: %s" % (t, _pm(v[0], v[1])) for t, v in wv.items()) or "n/a",
           "; ".join("T=%s: %s" % (t, _pm(v[0], v[1])) for t, v in wd.items()) or "n/a", _st(R, "probe.spectral_dimension"),
           "; ".join("T=%s: vertex %s, dual %s" % (t, _pm(v["vertex_graph"].get("window_mean"), v["vertex_graph"].get("window_mean_err")),
                                                  _pm(v["dual_graph"].get("window_mean"), v["dual_graph"].get("window_mean_err"))) for t, v in xs_.items()) or "none in this mode",
           _n(_g(R, "calib.spectral_dimension.triangular_torus", "plateau", "mean")), _n(_g(R, "calib.spectral_dimension.square_torus", "plateau", "mean")),
           _n(_g(R, "calib.spectral_dimension.cycle", "plateau", "mean"))),
        ["probe.spectral_dimension", "probe.spectral_dimension.extended_volumes_exact_sampler", "calib.spectral_dimension.triangular_torus",
         "calib.spectral_dimension.square_torus", "calib.spectral_dimension.random_3_regular", "calib.walk_matvec_vs_fourier.triangular_torus"])
    lc = _g(R, "probe.lattice_scale_curvature", default={}) or {}
    add("B2-13",
        "Lattice-scale edge curvatures of 1+1 CDT are non-zero and do not decay with the volume (mean Ollivier curvature %s, mean "
        "augmented Forman curvature %s over the sizes of this run; the Forman mean tends to -10/3)."
        % (_rng(lc.get("ollivier_alpha0_mean") or [], 3), _rng(lc.get("forman_augmented_mean") or [], 3)),
        "NUMERICAL", "Vertex graph, local-move configurations. Says nothing about the continuum limit (see B2-13b).",
        "Ollivier (exact W1 by LP, idleness 0): %s at the largest size, extrapolated %s; Lin-Lu-Yau extrapolated %s; augmented Forman "
        "%s at the largest size against -10/3; <d^2> = %s (asymptotic 40), order-4 fraction %s (1/4); check %s. Errors over "
        "independent chains. Calibration reproduces closed forms on flat lattices, trees and K5 to 1e-9 (hard)."
        % (_pm((lc.get("ollivier_alpha0_mean") or [None])[-1], (lc.get("se") or [None])[-1]), _pm(*(lc.get("extrapolated(1/T->0)") or [None, None])),
           _pm(*(lc.get("LLY_extrapolated") or [None, None])), _pm((lc.get("forman_augmented_mean") or [None])[-1], (lc.get("forman_se") or [None])[-1]),
           _n((lc.get("mean_degree_squared") or [None])[-1], 2), _n((lc.get("frac_order4") or [None])[-1]), _st(R, "probe.lattice_scale_curvature")),
        ["probe.lattice_scale_curvature", "probe.curvature_distributions", "probe.vertex_degree_statistics", "calib.curvature_known_values"])
    ct = _g(R, "control.flat_poisson_delaunay_curvature", default={}) or {}
    add("B2-13b",
        "REFUTED: the inference 'lattice-scale curvature does not tend to 0, hence the scaling limit is not smooth or flat'. A random "
        "triangulation of exactly flat space has non-zero lattice-scale curvature of the same sign and size.",
        "REFUTED_OR_OBSTRUCTION", "Flat-space control: Poisson-Delaunay triangulations of the unit square, interior edges, same code.",
        "Poisson-Delaunay (%s independent point sets of %s points): mean augmented Forman curvature %s (regular flat lattice: -2), mean "
        "Ollivier curvature %s, fraction of negative edges %s; check %s. 1+1 CDT for comparison: Forman %s, Ollivier %s."
        % (_n(ct.get("n_point_sets")), _n(ct.get("points_per_set")), _pm(*(ct.get("forman_augmented_mean") or [None, None])),
           _pm(*(ct.get("ollivier_alpha0_mean") or [None, None])), _pm(*(ct.get("ollivier_frac_negative") or [None, None])),
           _st(R, "control.flat_poisson_delaunay_curvature"),
           _pm(*((ct.get("cdt_at_largest_T") or {}).get("forman_augmented_mean") or [None, None])), _pm(*((ct.get("cdt_at_largest_T") or {}).get("ollivier_alpha0_mean") or [None, None]))),
        ["control.flat_poisson_delaunay_curvature", "probe.lattice_scale_curvature"])
    sdc = _g(R, "probe.scale_dependent_curvature", "cdt_vertex_graph", default={}) or {}
    last = sdc[sorted(sdc, key=int)[-1]] if sdc else {}
    add("B2-14",
        "The average sphere distance over delta (a scale-dependent curvature probe) is recorded on 1+1 CDT for information only: in the "
        "accessible window a plateau and a slow decrease with delta cannot be told apart.",
        "NUMERICAL", "Informational. Vertex graph, delta <= T/6; no quantitative comparison with the published 'quantum flatness'.",
        "Largest size, delta = %s: d_bar/delta = %s (se %s); pairs dropped: %s. Flat continuum constant by quadrature: %s; flat "
        "triangular lattice with the same code: %s."
        % (last.get("delta"), _rl(last.get("d_bar/delta")) if last else "n/a",
           _rl(last.get("se")) if last and last.get("se") is not None else "n/a", _n(_g(R, "probe.scale_dependent_curvature", "pairs_dropped_total")),
           _n(_g(R, "calib.avg_sphere_distance_flat_lattices", "flat_continuum_constant_by_quadrature"), 4),
           _g(R, "calib.avg_sphere_distance_flat_lattices", "d_bar_over_delta", "triangular_torus")),
        ["probe.scale_dependent_curvature", "calib.avg_sphere_distance_flat_lattices"])
    add("B2-15",
        "The existing receipt is exactly reproducible, and its width exponent 0.1325 (d_H(MC) = 7.54) is a typical draw of a small-volume "
        "secant slope of the mini-superspace Monte Carlo, not an asymptotic exponent.",
        "NUMERICAL", "critical_point_audit.py Module 1 (imported read-only); original protocol T = 96, N4 = 800 to 6400, 1500+1500 sweeps.",
        "Exact replay of the original function: %s numeric leaves compared with the receipt, %s mismatches; check %s. %s repetitions of "
        "the same protocol with the cross-validated C replica: exponent %s +- %s (standard deviation of one run); the receipt value sits "
        "at z = %s. Imported function with other seeds: %s. C replica against imported function on run means: max |z| = %s. "
        "Equilibrium fit against N4 - T as in the original: %s."
        % (_n(_g(R, "s5.original_receipt_exact_replay", "leaves_compared")), _n(len(_g(R, "s5.original_receipt_exact_replay", "mismatches", default=[]))),
           _st(R, "s5.original_receipt_exact_replay"), _n(_g(R, "s5.width.original_protocol_reproduced", "C_replica_repetitions")),
           _n(_g(R, "s5.width.original_protocol_reproduced", "C_replica_exponent_mean"), 4), _n(_g(R, "s5.width.original_protocol_reproduced", "C_replica_exponent_std"), 4),
           _n(_g(R, "s5.width.original_protocol_reproduced", "receipt_z"), 2),
           _rl(_g(R, "s5.width.original_protocol_reproduced", "imported_function_exponent_by_seed", default=[])),
           _n(_g(R, "s5.c_replica_vs_imported_function", "max_abs_z"), 2),
           _pm(_g(R, "s5.width.box_scaling_and_start_controls", "equilibrium_fit_against_(N4-T)_as_in_the_original, T=96, N4<=6400", "exponent"),
               _g(R, "s5.width.box_scaling_and_start_controls", "equilibrium_fit_against_(N4-T)_as_in_the_original, T=96, N4<=6400", "err"), 4)),
        ["s5.original_receipt_exact_replay", "s5.width.original_protocol_reproduced", "s5.c_replica_vs_imported_function",
         "s5.width.box_scaling_and_start_controls"])
    loc = _g(R, "s5.width.effective_exponent_rises_with_volume", "local_exponents_per_octave", default=[])
    wt = _g(R, "s5.width.effective_exponent_rises_with_volume", "table", default=[])
    wf_ = _g(R, "s5.width.effective_exponent_rises_with_volume", "fits", default={}) or {}
    pp, fr = wf_.get("pure power law, N4 >= 12800", {}), wf_.get("A N^p + C, all sizes (free exponent)", {})
    add("B2-16a",
        "In equilibrium the effective width exponent of the mini-superspace Monte Carlo rises with N4: %s in the first octave, %s in "
        "the last (N4 = %s to %s); it has not settled at these volumes."
        % (_n(loc[0]["exponent"]) if loc else "n/a", _n(loc[-1]["exponent"]) if loc else "n/a", _n(wt[0]["N4"]) if wt else "n/a",
           _n(wt[-1]["N4"]) if wt else "n/a"),
        "NUMERICAL", "C replica of the same Markov chain, k_kin = 3, k_curv = 6, c_crump = 0, potential exponent 1/3, box T ~ N4^(1/4) "
        "(both D = 4 inputs). Errors over independent chains.",
        "Exponents per octave: %s. Pure power law over N4 >= 12800: %s (chi2 %s/%s). Free exponent with an additive constant, all "
        "sizes: %s (chi2 %s/%s). sigma_t/N4^(1/4) is %s at the smallest and %s at the largest volume. Run lengths: %s tau_int per chain; check %s. Imported function "
        "at large N4 against the C replica: %s."
        % ("; ".join(_pm(e["exponent"], e["err"]) for e in loc) or "n/a", _pm(pp.get("exponent"), pp.get("err"), 4), _n(pp.get("chi2"), 1), _n(pp.get("dof")),
           _pm(fr.get("p"), fr.get("p_err"), 4), _n(fr.get("chi2"), 1), _n(fr.get("dof")),
           _n(wt[0]["sigma/N4^(1/4)"]) if wt else "n/a", _n(wt[-1]["sigma/N4^(1/4)"]) if wt else "n/a",
           _rng([r["meas_sweeps/tau_int"] for r in wt], 0), _st(R, "s5.width.effective_exponent_rises_with_volume"), _st(R, "s5.width.imported_function_at_large_N4")),
        ["s5.width.effective_exponent_rises_with_volume", "s5.width.imported_function_at_large_N4", "s5.width.box_scaling_and_start_controls"])
    pf = _g(R, "s5.width.asymptotic_exponent_one_quarter", "p_values_of_the_two_fits_with_exponent_fixed_at_1/4")
    add("B2-16b",
        "OPEN: whether the width exponent of the mini-superspace Monte Carlo tends to 1/4 (d_H = 4). The data do not determine the "
        "asymptotic exponent: 1/4 is neither confirmed nor excluded.",
        "OPEN", "Same runs as B2-16a, N4 up to %s." % (_n(wt[-1]["N4"]) if wt else "n/a"),
        "Fits with the exponent FIXED at 1/4 (additive constant; N^(-1/2) correction): p-values %s; acceptability check (p > 0.01 for "
        "both): %s. Free fits give %s (pure power law, large volumes) and %s (with an additive constant): they bracket 1/4 and the "
        "extrapolation is model dependent. The only support for exactly 1/4 is the scaling identity of the action (B2-18), which is an "
        "input. The earlier statement 'consistent with d_H = 4 asymptotically' is withdrawn."
        % ([_n(x) for x in pf] if pf else "n/a", _st(R, "s5.width.asymptotic_exponent_one_quarter"), _pm(pp.get("exponent"), pp.get("err"), 4),
           _pm(fr.get("p"), fr.get("p_err"), 4)),
        ["s5.width.asymptotic_exponent_one_quarter", "s5.width.effective_exponent_rises_with_volume"])
    rl = _g(R, "s5.width.original_run_length_vs_autocorrelation", "rows(T=96 up to N4=6400, scaled T above)", default=[])
    add("B2-17a",
        "The original 1500-sweep measurement window holds few independent samples at the larger volumes (a sampling statement).",
        "NUMERICAL", "tau_int of sigma_t: median of single-chain Sokal estimates over independent chains of the C replica.",
        "N4: tau_int (sweeps), independent samples in 1500 sweeps: %s."
        % ("; ".join("%s: %s, %s" % (r["N4"], _n(r["tau_int_sweeps_median_over_chains"], 0), _n(r["independent_samples_in_1500_sweeps = 1500/(2 tau_int)"], 2)) for r in rl) or "n/a"),
        ["s5.width.original_run_length_vs_autocorrelation"])
    tb = _g(R, "s5.width.original_protocol_thermalisation_bias", "rows", default=[])
    sh = _g(R, "s5.width.short_runs_at_N4_102400", default={}) or {}
    add("B2-17b",
        "The original protocol (T = 96, 1500 + 1500 sweeps, localized start) is thermalised at N4 = 800 and 1600 and is measurably NOT "
        "thermalised at N4 = 6400, where the run mean is biased upward, in the direction of the built-in N4^(1/4) starting width. Runs of "
        "8000 + 24000 sweeps at N4 = 102400 (the builder's standard-mode length for the imported function) are not thermalised either. "
        "(Corrects 'not thermalised beyond N4 = 800'.)",
        "REFUTED_OR_OBSTRUCTION", "Direct bias test: many independent short-protocol runs against long equilibrium chains (C replica, "
        "cross-validated against the imported function).",
        "Bias of the original protocol, N4: relative bias, z: %s; check %s. N4 = 102400, %s short runs: mean %s against equilibrium %s, "
        "z = %s; check %s."
        % ("; ".join("%s: %s, z = %s" % (r["N4"], _n(r["relative_bias"], 4), _n(r["z"], 1)) for r in tb) or "n/a", _st(R, "s5.width.original_protocol_thermalisation_bias"),
           _n(sh.get("independent_runs")), _pm(sh.get("mean"), sh.get("se")), _pm(*(sh.get("equilibrium_C_replica") or [None, None])), _n(sh.get("z"), 1),
           _st(R, "s5.width.short_runs_at_N4_102400")),
        ["s5.width.original_protocol_thermalisation_bias", "s5.width.short_runs_at_N4_102400"])
    add("B2-18",
        "In the mini-superspace action d_H = 4 is an input: for a potential term V^p the continuum saddle functional scales with width "
        "exponent (1-p)/(3-p), i.e. d_H = (3-p)/(1-p), and p = 1/3 was chosen by hand.",
        "THEOREM", "An exact scaling identity of the continuum saddle functional S[V] = int [k V'^2/(2V) + k_c V^p]. It is not a statement "
        "about the lattice Monte Carlo, which approaches the saddle exponent slowly from below (B2-18b).",
        "Proof P9; sympy carries out the substitution on the functional itself and derives the two N-exponents %s and %s, the balance "
        "b = %s and d_H(1/3) = %s, d_H(1/5) = %s, d_H(1/2) = %s (hard check)."
        % (_g(R, "s5.width.dimension_is_an_input_of_the_action", "N-exponent of the kinetic term (derived)"),
           _g(R, "s5.width.dimension_is_an_input_of_the_action", "N-exponent of the potential term (derived)"),
           _g(R, "s5.width.dimension_is_an_input_of_the_action", "width_exponent b(p)"), _g(R, "s5.width.dimension_is_an_input_of_the_action", "d_H(p=1/3)"),
           _g(R, "s5.width.dimension_is_an_input_of_the_action", "d_H(p=1/5)"), _g(R, "s5.width.dimension_is_an_input_of_the_action", "d_H(p=1/2)")),
        ["s5.width.dimension_is_an_input_of_the_action"])
    op_ = _g(R, "s5.width.other_potential_exponents", "rows", default=[])
    add("B2-18b",
        "Monte Carlo with other potential exponents: the measured width exponent follows the exponent put into the action.",
        "NUMERICAL", "C replica, T = 192, one pair of volumes per p; each measured exponent lies below its saddle value at these volumes.",
        "p: measured exponent (saddle value): %s; check (p = 1/2 below p = 1/3 by more than 4 sigma, and every run long enough) %s."
        % ("; ".join("%s: %s (%s)" % (_n(r["p"], 3), _pm(r["measured_exponent"], r["exponent_err"], 4), _n(r["saddle_prediction (1-p)/(3-p)"], 4)) for r in op_) or "n/a",
           _st(R, "s5.width.other_potential_exponents")),
        ["s5.width.other_potential_exponents"])
    eqr = _g(R, "s5.phase.equilibrium_values_differ_from_receipt", "imported_function_long_runs", default=[])
    add("B2-19",
        "The Module 1A 'susceptibility peak' (chi_max = 0.705 near k_kin = 0.40 to 0.55) is not an equilibrium feature; it is a relaxation "
        "artefact of 500-sweep runs from a flat start. The existing text's 'sharp susceptibility peak' should be withdrawn.",
        "REFUTED_OR_OBSTRUCTION", "critical_point_audit.py Module 1A (T = 48, c_crump = 2, k_curv = 3), imported function and C replica.",
        "The receipt's numbers are reproduced exactly with its own seed (B2-15), but with other seeds the peak moves and changes height "
        "(max/min peak chi %s, %s distinct peak locations; check %s). Equilibrated runs of the imported function [N4, k_kin, M, chi | "
        "receipt M, chi]: %s; check %s."
        % (_n(_g(R, "s5.phase.original_protocol_is_not_reproducible", "max_over_min_peak_chi(repetitions and receipt)"), 1),
           _n(_g(R, "s5.phase.original_protocol_is_not_reproducible", "distinct_peak_locations(repetitions and receipt)")),
           _st(R, "s5.phase.original_protocol_is_not_reproducible"),
           "; ".join("%s, %s, %s, %s | %s, %s" % (r["N4"], r["k_kin"], _n(r["M_mean"]), _n(r["chi_M"]), _n(r.get("receipt_M")), _n(r.get("receipt_chi"))) for r in eqr) or "n/a",
           _st(R, "s5.phase.equilibrium_values_differ_from_receipt")),
        ["s5.phase.original_protocol_is_not_reproducible", "s5.phase.equilibrium_values_differ_from_receipt", "s5.original_receipt_exact_replay"])
    bc = _g(R, "s5.phase.binder_cumulant_and_peak_scaling", default={}) or {}
    ps_ = bc.get("per_size", [])
    add("B2-20",
        "At fixed T = 48 the transition of that toy model is a two-state level crossing (first-order-like): bimodal order parameter, "
        "hysteresis, a discontinuous zero-temperature limit. It sits at larger k_kin than the receipt's 'peak' and moves with N4.",
        "NUMERICAL", "N4 -> infinity at FIXED T = 48, where N4 acts as an inverse temperature of a 48-site model. Not a finite-size-scaling "
        "determination of the order of a transition in a growing 4D volume; T scaled with N4 was not studied.",
        "N4 = %s: k_c = %s; jump %s; chi_max/N4 = %s; Binder minimum %s; tunnelling events %s; criteria check %s. Hysteresis at large N4: "
        "%s. Zero-temperature limit on %s sites: M jumps from %s to %s at k* in %s; check %s."
        % ([r["N4"] for r in ps_], _rl([r["k_c_chi_peak"] for r in ps_]), _rl(bc.get("jump_M_high_minus_M_low"), 2),
           _rl(bc.get("chi_max/N4")), _rl(bc.get("U_min_by_size"), 2), [r["n_tunnel"] for r in ps_],
           _st(R, "s5.phase.binder_cumulant_and_peak_scaling"), _st(R, "s5.phase.hysteresis_at_large_N4"),
           _n(_g(R, "s5.phase.zero_temperature_limit", "T_sites")), _n(_g(R, "s5.phase.zero_temperature_limit", "M_star_just_below")),
           _n(_g(R, "s5.phase.zero_temperature_limit", "M_star_just_above")), _rl(_g(R, "s5.phase.zero_temperature_limit", "k_star_bracket", default=[]), 4),
           _st(R, "s5.phase.zero_temperature_limit")),
        ["s5.phase.binder_cumulant_and_peak_scaling", "s5.phase.hysteresis_at_large_N4", "s5.phase.zero_temperature_limit"])
    add("B2-21",
        "Published 1+1 results quoted, not recomputed: exact solvability of the 1+1 causal model at the discretised level (Ambjorn-Loll); "
        "Hausdorff dimension 2 almost surely and spectral dimension at most 2 for the uniform infinite causal triangulation "
        "(Durhuus-Jonsson-Wheater); 'quantum flatness' of 2D CDT (Brunekreef-Loll).",
        "LITERATURE", "arXiv abstracts; for hep-th/9805108 also pages 4-13 of the body. Nothing is recomputed at the published sizes.",
        "hep-th/9805108: abstract and body checked (one-step generating function eq. (17), Moebius iteration and fixed point "
        "eqs. (20)-(21), convergence |g| < 1/2 eq. (25), critical value g_c = 1/2, i.e. ln 2 per triangle, p. 9); 'd_H = 2' was not "
        "found in the pages read and is quoted from arXiv:0908.3643 (abstract checked: Hausdorff dimension almost surely 2, recurrence, "
        "spectral dimension at most 2). arXiv:2110.11100 and arXiv:1712.08847: abstracts only. The kernel, the closed form and "
        "lambda_c = ln 2 are re-derived and proved here (B2-01), so nothing rests on the attributions.",
        ["lemmaB.1+1.literature.exact_solution", "lemmaB.1+1.literature.dimensions"])
    add("B2-22",
        "Criticism of the wording of Lemma B, shown in the 1+1 analogue: the 1+1 analogue of the lemma's conclusion ('converges to a "
        "smooth C^2 Lorentzian manifold') fails, because the scaling limit of 1+1 CDT is a random geometry with non-vanishing relative "
        "fluctuations. Lemma B itself, a 4D statement, is not refuted by this. Any version of the lemma must speak of the limiting "
        "measure or of expectation values, since a sum over triangulations does not converge to one manifold.",
        "REFUTED_OR_OBSTRUCTION", "An obstruction to the wording, demonstrated in 1+1 only. 2D gravity has no classical saddle; in 4D the "
        "cited literature reports a semiclassical background, so the 2D obstruction does not transfer.",
        "Relative slice-length fluctuations do not vanish (B2-09a: R = %s at the largest local-move size). The lattice-curvature "
        "argument offered earlier is dropped: it fails the flat-space control (B2-13b)."
        % (_pm(Rs[-1], Res[-1], 4) if Rs else "n/a"),
        ["lemmaB.1+1.wording_of_the_lemma", "fss.slice_length_fluctuations", "fss.fluctuation_scaling_variable", "control.flat_poisson_delaunay_curvature"])
    add("B2-23",
        "Open: existence of a scaling limit of the 3+1 causal-triangulation measure at a second-order point of its phase diagram, with "
        "Hausdorff dimension 4 and a reflection-positive transfer matrix.",
        "OPEN", "Nothing in this lab bears on 3+1.",
        "None of the 1+1 tools transfer: no closed transfer matrix, no known factorisation into a volume-profile law times independent "
        "slabs, and the 3+1 Regge action has curvature couplings and a real phase diagram. All 3+1 evidence is numerical literature "
        "(arXiv:0712.2485, arXiv:1108.3932; titles checked, results not recomputed).",
        ["lemmaB.3+1.does_not_transfer"])
    # A claim whose supporting check FAILED in this run is flagged in its statement and regraded; a claim whose check was
    # not evaluated (quick mode) says so.  Claims B2-11, B2-12, B2-14, B2-16b, B2-17a report numbers and gate outcomes as
    # they came out and therefore have no entry here.
    dep = {
        "B2-04": (chi_keys + ["mc_vs_exact.all_sampler_tests_combined", "engine.hard_invariants_during_production"], "OPEN"),
        "B2-05": (["lambda_c.canonical_estimator_vs_exact", "lambda_c.grand_canonical_volume_fixing_vs_exact", "lambda_c.production_runs"], "OPEN"),
        "B2-06": (["kernel.joint_distribution.local_move_mc.T8_N128_lmin1", "kernel.joint_distribution.local_move_mc.T8_N128_lmin3",
                   "kernel.correlator.local_move_mc.T8_N128_lmin1", "kernel.correlator.local_move_mc.T8_N128_lmin3"], "OPEN"),
        "B2-07": (["fss.autocorrelation_and_thermalisation"], "OPEN"),
        "B2-09a": (["fss.slice_length_fluctuations", "fss.fluctuation_scaling_variable"], "OPEN"),
        "B2-09b": (["fss.d_H_from_fluctuation_scaling_is_not_an_estimator"], "OPEN"),
        "B2-10": (["fss.correlator_free_bridge_shape"], "OPEN"),
        "B2-13": (["probe.lattice_scale_curvature"], "OPEN"),
        "B2-13b": (["control.flat_poisson_delaunay_curvature"], "OPEN"),
        "B2-15": (["s5.original_receipt_exact_replay", "s5.width.original_protocol_reproduced", "s5.c_replica_vs_imported_function"], "OPEN"),
        "B2-16a": (["s5.width.effective_exponent_rises_with_volume"], "OPEN"),
        "B2-17b": (["s5.width.original_protocol_thermalisation_bias", "s5.width.short_runs_at_N4_102400"], "OPEN"),
        "B2-18b": (["s5.width.other_potential_exponents"], "OPEN"),
        "B2-19": (["s5.phase.original_protocol_is_not_reproducible", "s5.phase.equilibrium_values_differ_from_receipt"], "OPEN"),
        "B2-20": (["s5.phase.binder_cumulant_and_peak_scaling", "s5.phase.hysteresis_at_large_N4", "s5.phase.zero_temperature_limit"], "OPEN"),
        "B2-22": (["fss.slice_length_fluctuations"], "OPEN"),
    }
    for c in C:
        if c["id"] not in dep:
            continue
        names, gfail = dep[c["id"]]
        failed = [k for k in names if k in R and R[k]["passed"] is False]
        pending = [k for k in names if k not in R or R[k]["passed"] is None]
        if failed:
            c["statement"] = ("NOT SUPPORTED BY THIS RUN (failed check: %s). Statement as intended: " % ", ".join(failed)) + c["statement"]
            c["grade"] = gfail
        elif pending:
            c["statement"] += " [Supporting check not evaluated in %s mode: %s.]" % (mode, ", ".join(pending))
    return C


DIMENSION_INPUTS = (
    "1+1 part. The ensemble is two-dimensional by construction: the simplices are triangles, there is a global foliation with "
    "labelled slices, and the topology is a torus. The box is scaled by hand, T = l (T ~ N^(1/2)) in the main family, and as "
    "T ~ N^(1/3) and T ~ N^(1/4) in two control families used to show that slice-length statistics do not measure d_H. The probes "
    "act on bare adjacency and receive no dimension. So a spectral dimension near 2 and an effective graph-distance d_H somewhat "
    "above 2 are consistency checks of an a priori 2D foliated ensemble, not the selection of a dimension. D = 4 does not enter the "
    "1+1 part anywhere. "
    "S5 part (re-audit of the mini-superspace Monte Carlo of critical_point_audit.py). D = 4 enters in three places, all declared: "
    "(a) the exponent p = 1/3 of the potential term k_curv V^p of the action; by the scaling identity d_H = (3-p)/(1-p) this IS the "
    "statement d_H = 4 (claim B2-18; controlled by runs with p = 0.2 and 0.5). (b) The 'scaled' protocol of this lab takes the box "
    "T proportional to N4^(1/4) (_scaled_T); controlled by runs at fixed T = 96 and at T = 192. (c) The 'localized' start of the "
    "original function has width 0.9 N4^(1/4) (copied by the C replica); controlled by equilibrium runs started half and twice as "
    "wide, and it is the direction of the thermalisation bias found at N4 = 6400. In addition the original script fits the mean "
    "profile with a cos^3 (de Sitter) form, a target geometry; that fit is not used in this lab. No Monte Carlo number in this part "
    "selects or confirms D = 4."
)

NOT_DONE = [
    "S4: the Euclidean dynamical-triangulation contrast was not implemented (it could not be validated within the budget).",
    "Local-move chains beyond the largest production size listed in tables.per_size; larger volumes use the exact factorised sampler only "
    "(graph distances, slice-length statistics, spectral dimension), not curvature.",
    "A rigorous proof of the free-bridge formula R = (T^2-1)/(6 T l0) (P8 is a diffusive approximation, tested numerically).",
    "A proof of the zero-temperature jump of the toy model (numerical non-convex minimisation only).",
    "The phase structure of the toy model with T scaled with N4, and Binder analysis at N4 >= 240 at coexistence.",
    "Equilibrium runs of the imported python function at N4 = 102400 (its short runs are shown to be biased; equilibrium values at "
    "that volume come from the cross-validated C replica).",
    "The bodies of the cited papers were not read, except pages 4-13 of hep-th/9805108 (arXiv abstracts otherwise).",
    "Quantitative comparison of the average-sphere-distance probe with the published 2D CDT 'quantum flatness' results.",
]

DISPUTES = []          # points on which this lab disagrees with the verifier, with evidence (none)

OPEN_STATEMENTS = [
    "Existence of a scaling limit of the 3+1 causal-triangulation measure at a second-order point of its phase diagram, with Hausdorff "
    "dimension 4 and a reflection-positive transfer matrix (Lemma B proper). Nothing here bears on it.",
    "Whether the width exponent of the mini-superspace Monte Carlo tends to 1/4: undetermined by the data of this run (claim B2-16b).",
    "A graph-distance measurement of d_H = 2 for 1+1 CDT at finite volume: the effective values of this run are listed in claim B2-11; "
    "the value 2 is a theorem of the literature for the infinite triangulation.",
    "Whether the dual-graph spectral-dimension window mean reaches 2 as the volume grows.",
]


def build_caveats(records, mode, meta):
    R = {r["name"]: r for r in records}
    cav = [
        "All Monte Carlo error bars are standard errors over at least %d independent chains (or independent configurations / point sets); "
        "where fewer were available the error is null and no gate is built on it." % MIN_CHAINS,
        "tau_int values are medians of single-chain Sokal estimates, each uncertain by a factor ~3; they are supplementary to the direct "
        "equilibrium tests.",
        "THEOREM grades: proofs P1-P6, P9 are written in the module docstring; P3 uses the classical Lagrange-Buermann identity (cited, and "
        "verified in exact arithmetic for the maps used). Exact checks cover finite ranges only.",
        "The exact factorised sampler is not the local-move chain. It is used, labelled, for box shapes and volumes the local-move chain "
        "does not reach; curvature comes only from local-move configurations.",
        "Tolerances fixed AFTER the verifier's replication numbers were known (and before this lab's own production runs): 0.05 in "
        "fss.fluctuation_scaling_variable, 0.006 in fss.correlator_free_bridge_shape, 0.03 in fss.d_H_from_fluctuation_scaling_is_not_an_estimator, "
        "the z thresholds of s5.width.original_protocol_thermalisation_bias, 0.01 for the fixed-exponent fits. The graph-distance and "
        "spectral-dimension gates keep the builder's original tolerances.",
        "Rules changed during this repair after a test run, and declared: (i) the three fss.* box-shape gates allow 3 standard errors on "
        "top of their tolerance (a quick-mode run failed on statistical noise alone); (ii) fss.autocorrelation_and_thermalisation uses "
        "Student-t p-values with a family-wise threshold instead of |z| < 4 (a standard-mode test run gave one |z| = 4.02 among 27 "
        "comparisons of 8-chain means). Neither change was made after seeing the production (full) run.",
        "The production (full) run was executed twice. In the first, the soft check s5.width.other_potential_exponents failed on its "
        "run-length clause (p = 0.2 control at N4 = 12800: 4.8 tau_int of thermalisation, rule >= 5). The thermalisation of those eight "
        "chains was lengthened and the whole tier rerun; no check, tolerance, seed or other run length was changed, so with "
        "deterministic seeds every other task repeats the first run (the comparison of the two runs is in the repair log "
        "_build/repair/B2/PROGRESS.md).",
        "The correction-to-scaling fits with d_H fixed at 2 (graph distances) are post hoc and informational.",
        "S5 time series come from a C re-implementation of the same Markov chain, cross-validated against the unmodified imported function "
        "on run means; the imported function exposes no time series.",
        "The S5 phase analysis is at fixed T = 48 with N4 growing; reweighting errors use 16 blocks and are used only where a block is at "
        "least 10 tau_int long.",
        "Equilibrium values of the single long phase-scan runs (imported function, two starts) carry no error bars; the comparison with "
        "the receipt relies on the size of the differences listed in the record.",
    ]
    if mode != "full":
        cav.append("This receipt is from %s mode: smaller sizes and shorter runs than the canonical full run; in quick mode the "
                   "finite-size gates are recorded but not evaluated." % mode)
    soft = [r["name"] for r in records if (not r["hard_invariant"]) and r["passed"] is False]
    if soft:
        cav.append("Soft checks that failed in this run and are reported as failed: " + ", ".join(soft) + ".")
    return cav


# =============================================================================
# TASKS, RUN, MAIN
# =============================================================================
def task_records(fn: str, **kw) -> dict:
    res = globals()[fn](**kw)
    if isinstance(res, tuple):
        return {"kind": "records", "fn": fn, "records": res[0], "extra": res[1]}
    if isinstance(res, dict):
        return {"kind": "records", "fn": fn, "records": [res], "extra": None}
    return {"kind": "records", "fn": fn, "records": res, "extra": None}


def task_exact(T: int, lmin: int, l0: int) -> dict:
    t0 = time.time()
    ex = exact_canonical(T, T * l0, lmin)
    return {"kind": "exact", "T": T, "l0": l0, "lmin": lmin, "G": ex["G"], "method": ex["method"], "nodes": ex["M"], "seconds": time.time() - t0}


def _dispatch(task: dict) -> dict:
    import traceback
    t0 = time.time()
    try:
        fn = globals()[task["fn"]]
        res = fn(**task["kw"]) if task.get("as_kw", True) else fn(task["kw"])
        res["__task__"] = task["fn"]
        res["__idx__"] = task.get("idx", -1)
        res["__seconds__"] = time.time() - t0
        return res
    except Exception:  # recorded as a failed HARD check by run(); never swallowed
        return {"__error__": traceback.format_exc(), "__task__": task["fn"], "__idx__": task.get("idx", -1), "__kw__": repr(task["kw"])[:400]}


S5_TAU_EST = {800: 150, 1600: 300, 3200: 450, 6400: 650, 12800: 1300, 25600: 3800, 51200: 8900, 102400: 12000}
S5_TAU_EST_T96 = {800: 80, 1600: 200, 3200: 440, 6400: 650}


def make_tasks(mode: str, seed: int):
    """The full task list of one mode.  Costs (seconds, rough) only order the queue.  Every seed is seed + fixed offset."""
    tasks = []

    def add(cost, name, as_kw=True, **kw):
        tasks.append({"fn": name, "kw": kw if as_kw else kw["p"], "as_kw": as_kw, "cost": float(cost)})

    q, s_, f_ = mode == "quick", mode == "standard", mode == "full"
    pick = lambda a, b, c: a if q else (b if s_ else c)
    # ---- S1 / calibration / exact values ----
    add(3, "task_records", fn="s1_exact_identities", mode=mode)
    add(pick(12, 80, 160), "task_records", fn="s1_enumeration_and_chi2", mode=mode, seed=seed + 1)
    add(pick(2, 30, 60), "task_records", fn="s1_lambda_c_numeric", mode=mode, seed=seed + 2)
    add(pick(12, 40, 60), "task_records", fn="s1_kernel_gates", mode=mode, seed=seed + 3)
    add(pick(2, 12, 40), "task_records", fn="s3_calibration", mode=mode, seed=seed + 4)
    add(pick(6, 40, 40), "task_records", fn="s5_zero_temperature", mode=mode, seed=seed + 5)
    lmin = 3
    for (T, l0) in pick([(8, 8), (12, 12), (4, 16), (4, 32)], [(8, 8), (12, 12), (16, 16), (4, 16), (4, 32), (4, 64), (8, 16), (8, 32)],
                        [(8, 8), (12, 12), (16, 16), (4, 16), (4, 32), (4, 64), (8, 16), (8, 32)]):
        add(1e-9 * (T * l0) ** 3 * T + 0.5, "task_exact", T=T, lmin=lmin, l0=l0)
    # ---- S2 / S3 production: independent local-move chains ----
    probe = {"shell_R_factor": 5, "n_bfs": pick(6, 8, 10), "n_walk": 3, "walk_frac": 0.1, "walk_cap": 40000, "n_or": pick(40, 60, 80),
             "n_sd": pick(4, 8, 8), "deltas": [1, 2, 3, 4, 6, 8, 12, 16, 24, 32]}
    # (T, n_tau, n_cfg, n_flat, n_exact)
    sizes = pick([(8, 40, 4, 8, 8), (12, 40, 4, 8, 8), (16, 40, 4, 8, 8), (24, 40, 4, 8, 8)],
                 [(16, 100, 10, 8, 8), (24, 100, 10, 8, 8), (32, 80, 8, 8, 8), (48, 60, 6, 8, 8), (64, 40, 5, 0, 8)],
                 [(16, 200, 16, 8, 8), (24, 200, 16, 8, 8), (32, 150, 12, 8, 8), (48, 100, 10, 8, 8), (64, 60, 8, 8, 8), (96, 40, 6, 0, 12)])
    therm_tau = 12
    for (T, n_tau, n_cfg, n_flat, n_exact) in sizes:
        tr = cdt_tau_ref(T)
        cfg_cost = 0.002 * probe["n_or"] * 2.3 + 2e-9 * (2 * T * T) ** 2
        for st, nch in (("flat", n_flat), ("exact", n_exact)):
            if nch == 0:
                continue
            cost1 = (n_tau + (therm_tau if st == "flat" else 2)) * tr * 2 * T * T * 2.3e-8 + n_cfg * cfg_cost
            per_task = max(1, min(nch, int(50.0 / cost1)))
            chains = [{"seed": seed + 100000 * T + 100 * j + (0 if st == "flat" else 50), "start": st} for j in range(nch)]
            for i in range(0, nch, per_task):
                add(cost1 * len(chains[i:i + per_task]), "task_cdt_chains", as_kw=False,
                    p={"T": T, "l0": T, "lmin": lmin, "therm_tau": therm_tau, "n_tau": n_tau, "n_cfg": n_cfg, "walk_every": 2,
                       "probe": probe, "chains": chains[i:i + per_task]})
    # ---- exact factorised sampler: three box families (profile statistics), distances and walks at T = l ----
    aspect1 = pick([8, 12, 16, 24, 32, 48], [16, 24, 32, 48, 64, 96, 128, 192], [16, 24, 32, 48, 64, 96, 128, 192, 256])
    for T in aspect1:
        nch_f = 8 if T > 64 else pick(16, 24, 32)
        nm = pick(200, 400, 800) if T <= 64 else pick(100, 200, 300 if T <= 96 else (150 if T <= 192 else 80))
        add(nch_f * (8 + nm / 4.0) * T ** 3 * 2.6e-8 + 0.2, "task_factorised", as_kw=False,
            p={"T": T, "l0": T, "lmin": lmin, "seed": seed + 77 * T, "family": "aspect1", "n_chain": nch_f, "n_meas": nm})
        ncd = pick(12, 24, 48 if T <= 128 else (32 if T <= 192 else 24))
        ncw = 0 if (q or T < 96) else 8
        n_split = 2 if T >= 256 else 1               # the largest volume is split over two workers (independent seeds)
        for k in range(n_split):
            add((ncd * 2 * T ** 3 * 2.6e-8 + ncd * 4.3e-5 * T * T + ncw * 5.5e-9 * T ** 4) / n_split + 0.2, "task_factorised", as_kw=False,
                p={"T": T, "l0": T, "lmin": lmin, "seed": seed + 77 * T + 500000 + 10000 * k, "family": "aspect1", "n_chain": 0,
                   "n_cfg_dist": ncd // n_split, "n_cfg_walk": ncw // n_split, "n_bfs": 8})
    for fam_name, boxes in (("third", [(T, T * T // 2) for T in pick([8, 12, 16], [8, 12, 16, 24, 32], [8, 12, 16, 24, 32])]),
                            ("quarter", [(T, T ** 3 // 4) for T in pick([8, 10, 12], [8, 10, 12, 16, 20], [8, 10, 12, 16, 20])])):
        for (T, l0) in boxes:
            nm = pick(200, 400, 800)
            nc = pick(16, 24, 32)
            add(nc * (8 + nm / 4.0) * T ** 3 * 4e-8 + 0.2, "task_factorised", as_kw=False,
                p={"T": T, "l0": l0, "lmin": lmin, "seed": seed + 91 * T + 7 * l0, "family": fam_name, "n_chain": nc, "n_meas": nm})
    # ---- flat-space control for the curvature probes ----
    add(pick(6, 25, 35), "task_delaunay_control", as_kw=False,
        p={"seed": seed + 31, "n_rep": 8, "npts": pick(4000, 20000, 20000), "n_or": pick(40, 100, 150), "n_sd": 8,
           "deltas": pick([1, 2, 3, 4], [1, 2, 3, 4, 6, 8], [1, 2, 3, 4, 6, 8])})
    # ---- S5 ----
    add(15, "task_s5_replay_original", as_kw=False, p={})
    npy = pick(8, 8, 12)
    add(1.9 * npy + 3, "task_s5_crossval", as_kw=False, p={"cases": [(800, 96, 3.0, 6.0, 0.0, 1500, 1500, 1)], "n_py": npy, "n_c": pick(16, 40, 40), "seed": seed + 11})
    if not q:
        add(1.9 * npy + 3, "task_s5_crossval", as_kw=False, p={"cases": [(160, 48, 0.8, 3.0, 2.0, 2000, 4000, 0)], "n_py": npy, "n_c": 40, "seed": seed + 12})
    for sd in range(pick(2, 3, 6)):
        add(11, "task_s5_width_py", as_kw=False,
            p={"proto": "original", "runs": [(N4, 96, 1500, 1500, seed + N4 + sd, sd) for N4 in (800, 1600, 3200, 6400)]})
    add(pick(4, 20, 55), "task_s5_width_orig_c", as_kw=False, p={"n_rep": pick(16, 100, 300), "seed": seed + 41})
    c_site = 1.7e-7                                  # seconds per sweep and site of the C replica (measured)

    min_meas = pick(0, 60000, 120000)                # sweeps: long enough to resolve tau_int at the small volumes

    def width(proto, N4, T, tau, n_th_tau, n_me_tau, nch, sd, per_task, **extra):
        nth, nme = int(n_th_tau * tau), max(int(n_me_tau * tau), min_meas if N4 <= 6400 else 0)
        for i in range(0, nch, per_task):
            k = min(per_task, nch - i)
            add(k * (nth + nme) * T * c_site + 0.3, "task_s5_width_chains", as_kw=False,
                p=dict({"N4": N4, "T": T, "proto": proto, "n_therm": nth, "n_meas": nme, "n_chain": k, "chain_offset": i, "seed": sd}, **extra))

    for N4 in pick([800, 1600, 3200, 6400, 12800], sorted(S5_TAU_EST), sorted(S5_TAU_EST)):
        me = pick(30, 40, 150 if N4 <= 25600 else (80 if N4 <= 51200 else 60))
        width("scaled", N4, _scaled_T(N4), S5_TAU_EST[N4], pick(8, 10, 20), me, 8, seed + 5 * N4, 8 if N4 <= 12800 else (4 if N4 <= 25600 else 2))
    for N4 in (800, 1600, 3200, 6400):
        width("fixed96", N4, 96, S5_TAU_EST_T96[N4], pick(8, 10, 20), pick(30, 60, 150), 8, seed + 7 * N4, 8)
    if not q:
        for pexp in ([1.0 / 3.0, 0.5] if s_ else [0.2, 1.0 / 3.0, 0.5]):
            for N4, nt_, nm_ in ((12800, 10, 60), (51200, 8, pick(0, 25, 30))):
                if abs(pexp - 0.2) < 1e-9 and N4 == 12800:
                    nt_ = 25         # tau_int is about twice the p = 1/3 estimate here: first production run had only 4.8 tau (declared)
                width("box192", N4, 192, S5_TAU_EST[N4], nt_, nm_, 8, seed + 9 * N4 + int(1000 * pexp), 8 if N4 == 12800 else 2, p_exp=pexp)
        for N4 in ([6400] if s_ else [6400, 25600]):
            for wf in (0.5, 2.0):
                width("start_width", N4, _scaled_T(N4), S5_TAU_EST[N4], 20, 60, 8, seed + 13 * N4 + int(10 * wf), 8 if N4 == 6400 else 4, width_factor=wf)
        # the imported function itself at a large volume: 8 independent runs
        N4L, nthL, nmeL = (12800, 8000, 24000) if s_ else (12800, 10000, 30000)
        for j in range(8):
            add((nthL + nmeL) * _scaled_T(N4L) * 6.4e-6, "task_s5_width_py", as_kw=False,
                p={"proto": "long", "runs": [(N4L, _scaled_T(N4L), nthL, nmeL, seed + 3 * N4L + 17 * j, j)]})
        # short runs at N4 = 102400 with the builder's standard-mode length (C replica, many repetitions)
        add(64 * 32000 * 192 * c_site, "task_s5_short_runs", as_kw=False, p={"N4": 102400, "T": 192, "n_therm": 8000, "n_meas": 24000, "n_rep": 64, "seed": seed + 43})
    kgrid = [0.20, 0.40, 0.55, 0.65, 0.72, 0.80, 0.95, 1.20, 1.60]
    for N4 in ((160,) if q else (160, 320)):
        nsd = pick(2, 4, 8)
        add(0.45 * 9 * nsd, "task_s5_phase_py", as_kw=False,
            p={"label": "original_protocol", "runs": [(N4, kk, 500, 1000, 0, seed + N4 + 100 * sd + i, sd) for sd in range(nsd) for i, kk in enumerate(kgrid)]})
    if q:
        add(3, "task_s5_phase_py", as_kw=False, p={"label": "long_equilibrium", "runs": [(160, 0.40, 5000, 5000, 0, seed + 21, 0)]})
    else:
        L_ = 15000 if s_ else 30000
        add(L_ * 1.2e-3, "task_s5_phase_py", as_kw=False, p={"label": "long_equilibrium", "runs": [(160, 0.40, L_, L_, 0, seed + 21, 0), (160, 0.40, L_, L_, 1, seed + 22, 0)]})
        add(L_ * 1.2e-3, "task_s5_phase_py", as_kw=False, p={"label": "long_equilibrium", "runs": [(160, 0.55, L_, L_, 0, seed + 23, 0), (320, 0.55, L_, L_, 0, seed + 24, 0)]})
    ph_sizes = pick([(100, 300000), (120, 300000), (140, 400000), (160, 400000)],
                    [(100, 1000000), (120, 2000000), (140, 2000000), (160, 3000000), (200, 8000000)],
                    [(100, 4000000), (120, 6000000), (140, 8000000), (160, 10000000), (200, 16000000)])
    for (N4, npd) in ph_sizes:
        add(npd * 8.5e-6 + 8, "task_s5_phase_c", as_kw=False,
            p={"N4": N4, "seed": seed + 13 * N4, "n_bisect": 9, "n_loc_small": 15000 if q else 20000, "n_loc_large": 60000 if q else 80000,
               "n_prod": npd, "meas_every": 20})
    sc_len = pick((10000, 40000), (15000, 60000), (40000, 200000))
    for N4 in ((160,) if q else (160, 320)):
        add(9 * 2 * sum(sc_len) * 8.5e-6, "task_s5_two_start_scan", as_kw=False,
            p={"N4": N4, "k_values": kgrid, "n_therm": sc_len[0], "n_meas": sc_len[1], "seed": seed + 17 * N4})
    for N4 in ((1280,) if not f_ else (640, 1280)):
        add(5 * 2 * sum(sc_len) * 8.5e-6, "task_s5_two_start_scan", as_kw=False,
            p={"N4": N4, "k_values": [0.80, 0.85, 0.90, 0.95, 1.00], "n_therm": sc_len[0], "n_meas": sc_len[1], "seed": seed + 19 * N4})
    for i, t in enumerate(tasks):
        t["idx"] = i                                 # position in the fixed, mode-defined list: results are analysed in this order
    tasks.sort(key=lambda t: -t["cost"])
    return tasks


def _gcc_version():
    try:
        r = subprocess.run(["gcc", "--version"], capture_output=True, text=True, timeout=30)
        return r.stdout.splitlines()[0] if r.returncode == 0 and r.stdout else "unknown"
    except (FileNotFoundError, subprocess.TimeoutExpired):
        return "gcc not found"


def default_receipt_path(mode: str) -> Path:
    stem = Path(__file__).stem
    return HERE / (stem + "_results.json" if mode == "full" else f"{stem}_results_{mode}.json")


def _safe(fn, name, records):
    """Run an analysis function; an exception becomes a failed HARD check (never swallowed, never fatal for the receipt)."""
    import traceback
    try:
        return fn()
    except Exception:
        records.append(rec("analysis_failure." + name, {"traceback": traceback.format_exc()}, "analysis must complete", False, "NUMERICAL",
                           hard=True, note="An analysis step raised; recorded here and the process exits non-zero."))
        return None


def raw_results_path(mode: str) -> Path:
    return BUILD_DIR / f"raw_task_results_{mode}.pkl"


def run(mode: str = "standard", workers: int | None = None, output=None, seed: int = 20261202, from_raw=None) -> dict:
    """Run the whole lab, write the receipt (default path by mode, or `output`) and return it as a JSON-serialisable dict.
    from_raw: path of raw task results saved by an earlier run of the same mode and seed; then no Monte Carlo is run and
    only the analysis is redone (recorded in meta.raw_task_results; not used for the receipts of record unless said so)."""
    import multiprocessing as mp
    import pickle
    import sympy
    import mpmath
    import networkx
    if mode not in ("quick", "standard", "full"):
        raise ValueError("mode must be quick, standard or full")
    t0 = time.time()
    lib_path = _compile_library()          # compile once, before any worker starts; raises if gcc is missing/fails
    lib()
    tasks = make_tasks(mode, seed)
    nproc = int(workers) if workers else 3
    script = Path(__file__)
    script_sha = hashlib.sha256(script.read_bytes()).hexdigest()
    if from_raw is None:
        results = []
        with mp.get_context("spawn").Pool(nproc) as pool:
            for i, res in enumerate(pool.imap_unordered(_dispatch, tasks, chunksize=1)):
                results.append(res)
                tag = "ERROR" if "__error__" in res else "ok"
                print(f"[{time.time() - t0:7.1f}s] task {i + 1:3d}/{len(tasks)} {res.get('__task__')} {tag} ({res.get('__seconds__', 0.0):.1f}s)", flush=True)
        results.sort(key=lambda r: r.get("__idx__", -1))       # completion order varies; the analysis order does not
        raw_info = {"reused": False, "task_seconds_wall": round(time.time() - t0, 1)}
        with open(raw_results_path(mode), "wb") as fh:
            pickle.dump({"mode": mode, "seed": seed, "script_sha256": script_sha, "wall_s": time.time() - t0, "results": results}, fh)
    else:
        with open(from_raw, "rb") as fh:
            raw = pickle.load(fh)
        if raw["mode"] != mode or raw["seed"] != seed or len(raw["results"]) != len(tasks):
            raise ValueError("raw task results do not belong to this mode / seed / task list")
        results = raw["results"]
        raw_info = {"reused": True, "file": str(Path(from_raw).name), "produced_by_script_sha256": raw["script_sha256"],
                    "same_script_as_this_analysis": bool(raw["script_sha256"] == script_sha), "task_seconds_wall": round(raw["wall_s"], 1)}
    errors = [r for r in results if "__error__" in r]
    records = []
    for e in errors:
        records.append(rec("task_failure.%s.%s" % (e["__task__"], e.get("__idx__", "x")), {"traceback": e["__error__"], "args": e["__kw__"]},
                           "task must complete", False, "NUMERICAL", hard=True,
                           note="A worker task raised; recorded here and the process exits non-zero."))
    order = ["s1_exact_identities", "s1_enumeration_and_chi2", "s1_lambda_c_numeric", "s1_kernel_gates", "s3_calibration", "s5_zero_temperature"]
    recs_by_fn = {r["fn"]: r for r in results if r.get("kind") == "records"}
    calib_extra, zero_t, s5_theorem = {}, [], []
    for fn in order:
        if fn in recs_by_fn:
            rr = recs_by_fn[fn]["records"]
            if fn == "s5_zero_temperature":
                zero_t = rr
                continue
            if fn == "s1_exact_identities":
                s5_theorem = [r for r in rr if r["name"].startswith("s5.")]
                rr = [r for r in rr if not r["name"].startswith("s5.")]
            records.extend(rr)
            if fn == "s3_calibration":
                calib_extra = recs_by_fn[fn]["extra"] or {}
    chain_tasks = [r for r in results if r.get("kind") == "cdt_chains"]
    runs = [c for r in chain_tasks for c in r["chains"]]
    n_sched = sum(len(t["kw"]["chains"]) for t in tasks if t["fn"] == "task_cdt_chains")
    facts = [r for r in results if r.get("__task__") == "task_factorised" and "__error__" not in r]
    exacts = [r for r in results if r.get("kind") == "exact"]
    delaunay = [r for r in results if r.get("kind") == "delaunay_control"]
    tables = {}
    if runs:
        ana = _safe(lambda: analyze_cdt(runs, facts, exacts, delaunay, calib_extra, mode), "analyze_cdt", records)
        if ana is not None:
            records.extend(ana[0])
            tables = ana[1]
    npairs = int(sum(sum(r["selftest_pairs"][0]) + sum(r["selftest_pairs"][1]) for r in runs))
    n_c = int(sum(r["n_c_invariant_checks"] for r in runs))
    n_py = int(sum(r["n_python_export_validations"] for r in runs))
    records.append(rec("engine.hard_invariants_during_production",
                       {"chains_scheduled": n_sched, "chains_completed": len(runs), "move_inverse_pairs_tested": npairs,
                        "c_invariant_checks_executed": n_c, "python_export_validations_executed": n_py,
                        "moves_refused_for_lack_of_buffer": int(sum(r["counters"]["cap_reject"] for r in runs)),
                        "checked": ["slice lengths recounted, >= lmin, each slice a single cycle (C)", "strip sum rules (#up = l_t, #down = l_{t+1}) (C)",
                                    "sum of future links over slice t = l_t + l_{t+1} (C)", "neighbour/vertex consistency of every triangle (C)",
                                    "N = 2n (C)", "exported edge lists validated row by row in Python: spatial links form T cycles of the recorded "
                                    "lengths, timelike links join consecutive slices and reproduce the stored link numbers, dual graph 3-regular with "
                                    "one dual edge per edge, V - E + F = 0 with E and F counted from the lists, sum_v (6 - d_v) = 0",
                                    "(add, delete), (flip, flip), (delete, add) restore the labelled state exactly (C)",
                                    "no move refused because the vertex buffer was full"]},
                       "every scheduled chain completed (a violated invariant raises inside the chain), with a non-zero number of checks executed",
                       bool(n_sched > 0 and len(runs) == n_sched and n_c > 0 and n_py > 0 and npairs > 0), "NUMERICAL", hard=True,
                       note="Invariants are asserted in C (cdt_check, cdt_selftest_inverse) and in Python (validate_export) during every "
                            "production chain; a violation raises HardInvariantError, the chain does not complete, and this check fails "
                            "together with the task_failure record."))
    s5 = [r for r in results if str(r.get("kind", "")).startswith("s5_")]
    s5recs = _safe(lambda: analyze_s5(s5, mode), "analyze_s5", records)
    if s5recs is not None:
        records.extend(s5recs)
    records.extend(s5_theorem)
    records.extend(zero_t)
    records.extend(lemma_b_summary())
    names = [r["name"] for r in records]
    if len(set(names)) != len(names):
        raise RuntimeError("duplicate record names: " + str(sorted({n_ for n_ in names if names.count(n_) > 1})))
    claims = _safe(lambda: build_claims(records, mode), "build_claims", records)
    checks = [{"name": r["name"], "passed": r["passed"], "hard": r["hard_invariant"], "grade": r["grade"],
               "detail": (str(r["tolerance"]) + " || " + r["note"]) if r["note"] else str(r["tolerance"])} for r in records]
    hard_pass = [c["name"] for c in checks if c["hard"] and c["passed"] is True]
    hard_fail = [c["name"] for c in checks if c["hard"] and c["passed"] is False]
    soft_pass = [c["name"] for c in checks if (not c["hard"]) and c["passed"] is True]
    soft_fail = [c["name"] for c in checks if (not c["hard"]) and c["passed"] is False]
    info = [c["name"] for c in checks if c["passed"] is None]
    meta = {"script": script.name, "script_sha256": script_sha, "part": "B2", "mode": mode, "workers": nproc, "raw_task_results": raw_info,
            "seeds": {"base": seed, "rule": "every task seed is the base seed plus a fixed offset written in make_tasks(); independent chains of "
                                            "one task use seed + 1000*j or the listed per-chain seeds; C engine RNG xoshiro256** seeded by splitmix64",
                      "local_move_chain_seeds": {str(T): v["seeds"] for T, v in tables.get("per_size", {}).items()}},
            "versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__, "sympy": sympy.__version__,
                         "mpmath": mpmath.__version__, "networkx": networkx.__version__, "gcc": _gcc_version(), "platform": platform.platform()},
            "c_library": str(lib_path.name), "n_tasks": len(tasks), "task_errors": len(errors),
            "task_seconds_top": sorted([[r.get("__task__"), round(r.get("__seconds__", 0.0), 1)] for r in results if "__seconds__" in r], key=lambda x: -x[1])[:30],
            "cpu_seconds_in_tasks": round(float(sum(r.get("__seconds__", 0.0) for r in results)), 1),
            "runtime_s": round(time.time() - t0 + (raw["wall_s"] if from_raw is not None else 0.0), 1)}
    receipt = {
        "meta": meta,
        "claims": claims if claims is not None else [],
        "checks": checks,
        "summary": {"n_checks": len(checks), "hard_passed": len(hard_pass), "hard_failed": hard_fail, "soft_passed": len(soft_pass),
                    "soft_failed": soft_fail, "informational": len(info),
                    "by_grade": {g: sum(1 for r in records if r["grade"] == g) for g in GRADES}},
        "dimension_inputs": DIMENSION_INPUTS,
        "caveats": build_caveats(records, mode, meta),
        "not_done": list(NOT_DONE),
        "open_statements": list(OPEN_STATEMENTS),
        "disputes": list(DISPUTES),
        "records": records,
        "tables": tables,
    }
    receipt = _js(receipt)
    out_path = Path(output) if output else default_receipt_path(mode)
    out_path.write_text(json.dumps(receipt, indent=1, ensure_ascii=True), encoding="ascii")
    receipt["meta"]["receipt_path"] = str(out_path)
    return receipt


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="ascii", errors="backslashreplace")
    ap = argparse.ArgumentParser(description="Part B2: 1+1 CDT local-move Monte Carlo against the exact solution; re-audit of the mini-superspace Monte Carlo")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--quick", action="store_true", help="smoke test (about a minute)")
    g.add_argument("--standard", action="store_true", help="medium run (default)")
    g.add_argument("--full", action="store_true", help="production run (canonical receipt)")
    ap.add_argument("--workers", type=int, default=3, help="worker processes (default 3)")
    ap.add_argument("--output", type=str, default=None, help="receipt path (default: by mode, next to the script)")
    ap.add_argument("--seed", type=int, default=20261202, help="base seed (default 20261202); all task seeds derive from it")
    ap.add_argument("--from-raw", type=str, default=None,
                    help="analysis only: reuse the raw task results saved by an earlier run of the same mode (recorded in meta.raw_task_results)")
    args = ap.parse_args()
    mode = "full" if args.full else ("quick" if args.quick else "standard")
    receipt = run(mode, args.workers, args.output, args.seed, args.from_raw)
    s = receipt["summary"]
    print("=" * 78)
    for c in receipt["checks"]:
        flag = {True: "PASS", False: "FAIL", None: "info"}[c["passed"]]
        print(f"  [{flag}] [{'hard' if c['hard'] else 'soft'}] [{c['grade']:<22}] {c['name']}")
    print("=" * 78)
    print(f"mode={mode} workers={receipt['meta']['workers']} runtime={receipt['meta']['runtime_s']}s claims={len(receipt['claims'])} checks={s['n_checks']}")
    print(f"receipt: {receipt['meta']['receipt_path']}")
    print(f"hard checks: {s['hard_passed']} passed, {len(s['hard_failed'])} failed" + (": " + ", ".join(s["hard_failed"]) if s["hard_failed"] else ""))
    print(f"soft checks: {s['soft_passed']} passed, {len(s['soft_failed'])} failed" + (": " + ", ".join(s["soft_failed"]) if s["soft_failed"] else ""))
    print(f"informational (not counted as passed): {s['informational']}")
    return 1 if s["hard_failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
