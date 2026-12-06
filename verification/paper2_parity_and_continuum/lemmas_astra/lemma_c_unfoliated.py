"""Reversible named-poset experiment for Lemma C. Run this file with Python.

References for interval diagnostics and poset moves:
  https://dspace.mit.edu/entities/publication/b758cff4-ba2a-4488-b396-1f2fe203300e
  https://arxiv.org/abs/gr-qc/0207103
  https://doi.org/10.1080/10586458.2016.1158134

The target counts each partial order on a fixed set of names once. A shape
therefore has multiplicity N!/|Aut|. No linear extension, coordinates, or
dimension enter either the energy or the proposal probabilities. Reference
sprinklings use the existing coordinate-based control constructor only.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
import math
import os
from pathlib import Path
import sys

# Small dense matrices are faster with one BLAS thread per chain.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np
import scipy
from scipy.optimize import brentq
from scipy.special import gammaln

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exhaustiveness_audit import build_causal_tree, build_kr_poset, build_minkowski_diamond


SIZES = (24, 36, 48)
STARTS = ("KR", "slab", "tree", "antichain")
TIMES = (0.5, 1, 2, 4, 8, 16)
BINS = ((2, 3), (4, 7), (8, 15), (16, 31), (32, 255))
SOURCE_RECEIPT = Path(__file__).with_name("lemma_c_results.json")


def choose2(a):
    return a * (a - 1) * 0.5


def transverse_flags(links, loops_per_tip, common_tips):
    """Existence of two diamonds with different tips AND different branch pairs.

    Every diamond at x is indexed by its tip and unordered first branch pair.
    Subtract pairs colliding in either index. Distinct diamonds cannot collide
    in both. The branch collision count uses H_{xi} H_{xj} C(common_tips_{ij},2).
    All matrices contain small, exactly represented integer counts.
    """
    pairs = choose2(loops_per_tip.sum(axis=1)) - choose2(loops_per_tip).sum(axis=1)
    collisions = choose2(common_tips)
    np.fill_diagonal(collisions, 0)
    pairs -= 0.5 * ((links @ collisions) * links).sum(axis=1)
    if pairs.min() < 0:
        raise ArithmeticError("negative pair count")
    return pairs > 0


def features(rel, strength, *, diagnostics=False):
    links = ((rel > 0) & (rel @ rel == 0)).astype(float)
    incoming, outgoing = links.sum(axis=0), links.sum(axis=1)
    paths = links @ links
    overflow = np.square(np.maximum(0, incoming-3)).sum() + np.square(np.maximum(0, outgoing-3)).sum()
    tips = int((paths >= 2).sum())
    energy = 1.8 * overflow + 0.6 * links.sum() - 1.2 * tips + 0.8 * np.square(np.maximum(0, paths-2)).sum()
    faces = choose2(paths)
    if strength or diagnostics:
        forward = transverse_flags(links, faces, links @ links.T)
        backward = transverse_flags(links.T, faces.T, links.T @ links)
        active = int(forward.sum() + backward.sum())
        energy -= 0.75 * strength * active
    if diagnostics:
        return float(energy), links, int(faces.sum()), tips, active
    return float(energy)


def mask_lists(rel):
    def pack(matrix):
        return [sum(1 << int(j) for j in np.flatnonzero(row)) for row in matrix]
    return pack(rel), pack(rel.T)


def legal(future, past, x, y):
    """The transpose orientation is always a possible proposal, even across labels."""
    if future[y] & (1 << x):
        return False
    if future[x] & (1 << y):
        return not (future[x] & past[y])  # only a cover may be deleted
    return not (past[x] & ~past[y] or future[y] & ~future[x])


def is_order(rel):
    return not np.any(np.diag(rel)) and not np.any((rel @ rel > 0) & (rel == 0))


def slab(n):
    layer = np.arange(n) // 3
    return (layer[:, None] < layer[None, :]).astype(float)


def initial(n, start, rng):
    if start == "KR":
        rel = build_kr_poset(n, rng)
    elif start == "slab":
        rel = slab(n)
    elif start == "tree":
        rel = build_causal_tree(n)
    elif start == "antichain":
        rel = np.zeros((n, n))
    else:
        raise ValueError(start)
    perm = rng.permutation(n)
    return rel[np.ix_(perm, perm)].astype(float)


def mm_r(d):
    return math.exp(gammaln(d+1) + gammaln(d/2) - math.log(2) - gammaln(1.5*d))


def mm(r):
    if r == 0:
        return None  # infinite inverse, including antichain interiors
    if r == 1:
        return 1.0
    if not 0 < r < 1:
        raise ArithmeticError(f"invalid ordering fraction {r}")
    return brentq(lambda d: mm_r(d)-r, 1, 100)


def interval_counts(rel):
    """Interior only. Pool counts before inversion; overlapping intervals are dependent."""
    n = len(rel)
    interval_size = rel @ rel
    counts = np.zeros((len(BINS), 3), dtype=np.int64)
    for group, (lo, hi) in enumerate(BINS):
        for x, y in zip(*np.where((interval_size >= lo) & (interval_size <= hi))):
            mids = np.flatnonzero(rel[x] * rel[:, y])
            m = len(mids)
            if not 2 <= m < n:
                raise ArithmeticError("interior size outside valid range")
            counts[group] += (1, int(rel[np.ix_(mids, mids)].sum()), m*(m-1)//2)
    return counts


def interval_summary(counts):
    result = {}
    for (lo, hi), (number, pairs, possible) in zip(BINS, counts.tolist()):
        fraction = pairs / possible if possible else None
        result[f"{lo}-{hi}"] = dict(intervals=number, relations=pairs, possible=possible, R=fraction,
                                    d_MM=mm(fraction) if possible else None)
    return result


def observe(rel, strength):
    if not is_order(rel):
        raise AssertionError("chain left the partial-order state space")
    energy, h, faces, tips, active = features(rel, strength, diagnostics=True)
    pred_count = rel.sum(axis=0)
    level = np.ones(len(rel), dtype=int)
    # Strict predecessor count increases along each comparable pair.
    for v in np.argsort(pred_count):
        predecessors = np.flatnonzero(h[:, v])
        if len(predecessors):
            level[v] = level[predecessors].max()+1
    occupancy = np.bincount(level)[1:]
    adjacency = h + h.T
    degree = adjacency.sum(axis=1)
    inv_sqrt = 1/np.sqrt(np.maximum(1, degree))
    lap = np.diag((degree > 0).astype(float)) - inv_sqrt[:, None]*adjacency*inv_sqrt[None, :]
    spectrum = np.linalg.eigvalsh(lap)
    if spectrum.min() < -1e-10:
        raise ArithmeticError("negative normalized Laplacian eigenvalue")
    spectrum = np.maximum(0, spectrum)
    r = float(rel.sum()/math.comb(len(rel), 2))
    x, y = np.nonzero(h)
    metrics = dict(R=r, energy=energy, height=int(level.max()), max_layer=int(occupancy.max()),
                   Hasse_links=int(h.sum()), elementary_diamonds=faces, tips=tips,
                   transverse_fraction=active/(2*len(rel)), components=int((spectrum < 1e-9).sum()),
                   skipped_layer_link_fraction=float(np.mean(level[y]-level[x] > 1)) if len(x) else 0.0)
    for t in TIMES:
        weights = np.exp(-t*spectrum)
        metrics[f"dS_{t}"] = float(2*t*np.dot(spectrum, weights)/weights.sum())
    return metrics, interval_counts(rel), occupancy.tolist()


def invariants():
    """All 219 strict orders on four names, both directions and full detailed balance."""
    n = 4
    pairs = list(combinations(range(n), 2))
    states = {}
    for orientations in product((-1, 0, 1), repeat=len(pairs)):
        rel = np.zeros((n, n))
        for (x, y), sign in zip(pairs, orientations):
            if sign:
                i, j = (x, y) if sign > 0 else (y, x)
                rel[i, j] = 1
        if is_order(rel):
            states[rel.tobytes()] = rel
    if len(states) != 219:
        raise AssertionError("small-state enumeration failed")
    keys = list(states)
    index = {key: i for i, key in enumerate(keys)}
    energies = np.array([features(states[key], 2) for key in keys])
    transition = np.zeros((len(keys), len(keys)))
    for a, key in enumerate(keys):
        rel = states[key]
        future, past = mask_lists(rel)
        for x, y in product(range(n), repeat=2):
            if x == y:
                continue
            proposed = rel.copy()
            proposed[x, y] = 1-proposed[x, y]
            k = proposed.tobytes()
            if bool(legal(future, past, x, y)) != (k in states):
                raise AssertionError("proposal validity disagrees with exhaustive census")
            if k in index:
                b = index[k]
                transition[a, b] = min(1, math.exp(energies[a]-energies[b]))/(n*(n-1))
        transition[a, a] = 1-transition[a].sum()
    pi = np.exp(-energies)
    pi /= pi.sum()
    flux = pi[:, None]*transition
    balance = float(np.max(np.abs(flux-flux.T)))
    if balance > 1e-13 or np.max(abs(pi@transition-pi)) > 1e-13 or transition.min() < -1e-14:
        raise AssertionError("Metropolis detailed balance failed")
    # Count the old sampler's DAG preimages on one fixed linear extension.
    preimages = Counter()
    for edges in product((0, 1), repeat=len(pairs)):
        rel = np.zeros((n, n))
        for (x, y), edge in zip(pairs, edges):
            rel[x, y] = edge
        for x in range(n):
            rel = np.maximum(rel, rel[:, x, None]*rel[x, None, :])
        preimages[rel.tobytes()] += 1
    for key, count in preimages.items():
        rel = states[key]
        _, h, *_ = features(rel, 0, diagnostics=True)
        if count != 2**int(rel.sum()-h.sum()):
            raise AssertionError("old DAG representation multiplicity incorrect")
    slab_rows = []
    for n in (12, 24, 48, 96):
        rel = slab(n)
        _, _, _, _, active = features(rel, 2, diagnostics=True)
        # Check the incidence implementation against direct cycle enumeration on
        # two nontrivial orders and their time reversals.
        if n <= 24:
            oracle_rng = np.random.default_rng(317+n)
            for test in (rel, build_kr_poset(n, oracle_rng).astype(float)):
                _, h, _, _, measured = features(test, 2, diagnostics=True)
                total = 0
                for links in (h, h.T):
                    for x in range(n):
                        diamonds = [(z, branch) for z in range(n) for branch in
                                    combinations(np.flatnonzero(links[x]*links[:, z]), 2)]
                        total += any(a != c and b != d for (a, b), (c, d) in combinations(diamonds, 2))
                if total != measured:
                    raise AssertionError("transverse-count oracle mismatch")
                perm = oracle_rng.permutation(n)
                if abs(features(test[np.ix_(perm, perm)], 2)-features(test, 2)) > 1e-9:
                    raise AssertionError("energy changed under a relabeling")
        r = rel.sum()/math.comb(n, 2)
        if active != 2*(n-6) or abs(r-(1-2/(n-1))) > 1e-14:
            raise AssertionError("width-three slab identity failed")
        slab_rows.append(dict(N=n, height=n//3, R=r, d_MM=mm(r), transverse_fraction=active/(2*n)))
    return dict(named_orders_n4=len(keys), old_natural_orders_n4=len(preimages), max_flux_error=balance,
                width_three_slab=slab_rows)


def finite_gibbs_census(n):
    """Exhaust the small-N Gibbs target independently of the Monte Carlo.

    Every ordinally named order is generated by choosing an order ideal as the
    inclusive list of predecessors of each newly appended (maximal) event.
    Double-counting (named order, linear extension) pairs gives weight n!/e
    per naturally named order with e linear extensions. The total multiplicity
    for each permutation-invariant bin must be an integer.
    """
    def generate(pred):
        if len(pred) == n:
            yield pred
            return
        for ideal in range(1 << len(pred)):
            if all(not ((ideal >> i) & 1) or not (past & ~ideal) for i, past in enumerate(pred)):
                yield from generate((*pred, ideal))

    multiplicities = Counter()
    natural = 0
    for pred in generate(()):
        natural += 1
        @cache
        def extensions(remaining):
            if not remaining:
                return 1
            return sum(extensions(remaining ^ (1<<i)) for i,p in enumerate(pred)
                       if remaining & (1<<i) and not (p & remaining))

        rel = np.array([[(p>>i)&1 for p in pred] for i in range(n)], dtype=float)
        base, h, _, _, active = features(rel, 0, diagnostics=True)
        max_degree = max(h.sum(axis=0).max(), h.sum(axis=1).max())
        key = (round(5*base), int(rel.sum()), active, max_degree <= 3)
        multiplicities[key] += Fraction(math.factorial(n), extensions((1<<n)-1))
        extensions.cache_clear()
    counts = {key:int(weight) for key, weight in multiplicities.items()}
    if any(c != multiplicities[k] for k,c in counts.items()) or sum(counts.values()) != {6:130023,7:6129859}[n]:
        raise ArithmeticError("exact named-order multiplicity failed")
    rows = []
    for hard in (False, True):
        for nu in (0, 2):
            z = relations = flags = any_flag = 0.0
            for (base5, related, active, capped), count in counts.items():
                if hard and not capped:
                    continue
                weight = count*math.exp(-base5/5 + nu*0.75*active)
                z += weight
                relations += related*weight
                flags += active*weight
                any_flag += (active > 0)*weight
            rows.append(dict(hard_cap=hard, nu=nu, log_partition=math.log(z),
                             E_R=relations/z/math.comb(n,2), E_flag_fraction=flags/(2*n*z),
                             P_any_transverse_flag=any_flag/z))
    return dict(N=n, natural_orders=natural, named_orders=sum(counts.values()), ensemble_means=rows)


def run_chain(args):
    n, strength, start, seed, sweeps = args
    rng = np.random.default_rng(seed)
    rel = initial(n, start, rng)
    future, past = mask_lists(rel)
    energy = features(rel, strength)
    initial_metrics, _, _ = observe(rel, strength)
    trace, observations = [], []
    intervals = np.zeros((len(BINS), 3), dtype=np.int64)
    accepted = candidates = 0
    attempts = n*(n-1)
    burn = sweeps//2
    for sweep in range(sweeps):
        pairs = rng.integers(0, attempts, size=attempts)
        for pick in pairs.tolist():
            x, offset = divmod(pick, n-1)
            y = offset + int(offset >= x)
            if not legal(future, past, x, y):
                continue
            candidates += 1
            rel[x, y] = 1-rel[x, y]
            new_energy = features(rel, strength)
            if new_energy <= energy or rng.random() < math.exp(energy-new_energy):
                energy = new_energy
                future[x] ^= 1 << y
                past[y] ^= 1 << x
                accepted += 1
            else:
                rel[x, y] = 1-rel[x, y]
        trace.append(float(rel.sum()/math.comb(n, 2)))
        if sweep >= burn and (sweep-burn) % 4 == 0:
            obs, counts, layers = observe(rel, strength)
            observations.append(obs)
            intervals += counts
    if not observations or mask_lists(rel) != (future, past) or abs(energy-features(rel, strength)) > 1e-9:
        raise AssertionError("empty measurements or cached state inconsistent")
    means = {key: float(np.mean([obs[key] for obs in observations])) for key in observations[0]}
    means["d_MM"] = mm(means["R"])
    return dict(N=n, nu=strength, start=start, seed=seed, proposals=sweeps*attempts, valid=candidates,
                accepted=accepted, initial=initial_metrics, retained_configurations=len(observations),
                means=means, intervals=interval_summary(intervals), final_sampled_layers=layers,
                R_each_sweep=trace)


def summary(values):
    values = [v for v in values if v is not None]
    if not values:
        return dict(mean=None, sem=None, n=0)
    return dict(mean=float(np.mean(values)), sem=float(np.std(values, ddof=1)/math.sqrt(len(values))) if len(values)>1 else None, n=len(values))


def split_rhat(traces):
    half = len(traces[0])//2
    segments = np.array([block for row in traces for block in (row[:half], row[-half:])])
    within = np.mean(segments.var(axis=1, ddof=1))
    if within == 0:
        return None
    return float(math.sqrt((half-1)/half + segments.mean(axis=1).var(ddof=1)/within))


def summarize_chains(chains):
    result = []
    for n in sorted({r["N"] for r in chains}):
        for strength in (0, 2):
            group = [r for r in chains if (r["N"], r["nu"]) == (n, strength)]
            stats = {k: summary([r["means"][k] for r in group]) for k in group[0]["means"]}
            profile = {}
            for label in group[0]["intervals"]:
                entries = [r["intervals"][label] for r in group]
                numerator = sum(e["relations"] for e in entries)
                denominator = sum(e["possible"] for e in entries)
                profile[label] = dict(intervals=sum(e["intervals"] for e in entries),
                                      d_MM_pooled=mm(numerator/denominator) if denominator else None,
                                      d_MM_by_chain=summary([e["d_MM"] for e in entries]))
            traces = [r["R_each_sweep"][len(r["R_each_sweep"])//2:] for r in group]
            result.append(dict(N=n, nu=strength, by_independent_start=stats, interval_profile=profile,
                               R_split_Rhat=split_rhat(traces)))
    return result


def calibration():
    records = []
    for n in (*SIZES, 160):
        for dimension in (2, 3, 4):
            rng = np.random.default_rng(7700+10*n+dimension)
            sample = []
            all_counts = np.zeros((len(BINS), 3), dtype=np.int64)
            for _ in range(16):
                rel = build_minkowski_diamond(n, dimension, rng).astype(float)
                r = float(rel.sum()/math.comb(n, 2))
                counts = interval_counts(rel)
                sample.append((r, interval_summary(counts)))
                all_counts += counts
            profile = interval_summary(all_counts)
            for label, row in profile.items():
                row["R_over_independent_sprinklings"] = summary([item[label]["R"] for _, item in sample])
            observed = summary([r for r, _ in sample])
            records.append(dict(N=n, D=dimension, expected_R=mm_r(dimension), global_R=observed,
                                d_MM_of_mean_R=mm(observed["mean"]), interval_profile=profile))
    return records


def haar(rng, count):
    """Haar SU(2) is the normalized uniform sphere of unit quaternions."""
    q = rng.normal(size=(count, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    a, b, c, d = q.T
    return np.stack([a+1j*b, c+1j*d, -c+1j*d, a-1j*b], axis=-1).reshape(-1, 2, 2)


def decorated_cycles(h):
    """Precompute edge indices and all admissible pair weights for each orientation."""
    result = []
    for links in (h, h.T):
        paths = links @ links
        faces, first, second, weights = [], [], [], []
        for x in np.flatnonzero((paths >= 2).sum(axis=1) >= 2):
            face_options = []
            for z in np.flatnonzero(paths[x] >= 2):
                for a, b in combinations(np.flatnonzero(links[x]*links[:, z]), 2):
                    face_options.append((len(faces), z, a, b))
                    faces.append((x, z, a, b))
            local = [(p, q) for (p, z, a, b), (q, w, c, d) in combinations(face_options, 2)
                     if z != w and (a, b) != (c, d)]
            for p, q in local:
                first.append(p)
                second.append(q)
                weights.append(1/len(local))
        if first:
            result.append((np.array(faces).T, np.array(first), np.array(second), np.array(weights)))
        else:
            result.append(None)
    return result


def wilson_reward(gauge, cycles):
    """For SU(2), 1 - Re tr([A,B])/2 = 2 (|v_A|^2 |v_B|^2 - (v_A.v_B)^2)."""
    total = 0.0
    reverse = gauge.swapaxes(0, 1).conj().swapaxes(-1, -2)
    for fields, options in zip((gauge, reverse), cycles):
        if options is None:
            continue
        (x, z, a, b), first, second, weights = options
        via_a = fields[x, a] @ fields[a, z]
        via_b = fields[x, b] @ fields[b, z]
        w = via_a @ via_b.conj().swapaxes(-1, -2)
        # For the quaternion convention in haar(), these are b,c,d.
        v = np.stack([w[:, 0, 0].imag, w[:, 0, 1].real, w[:, 0, 1].imag], axis=1)
        cross = np.cross(v[first], v[second])
        total += 2*np.dot(weights, (cross**2).sum(axis=1))
    return float(total)


def gauge_checks():
    rng = np.random.default_rng(64203)
    n = 12
    rel = slab(n)
    _, h, _, _, active = features(rel, 2, diagnostics=True)
    cycles = decorated_cycles(h)
    x, y = np.nonzero(h)
    fields = np.zeros((n, n, 2, 2), dtype=complex)
    fields[x, y] = haar(rng, len(x))
    local = haar(rng, n)
    transformed = fields.copy()
    transformed[x, y] = local[x] @ fields[x, y] @ local[y].conj().swapaxes(-1, -2)
    gauge_error = abs(wilson_reward(fields, cycles)-wilson_reward(transformed, cycles))
    perm = rng.permutation(n)
    permuted = fields[np.ix_(perm, perm)]
    rename_error = abs(wilson_reward(fields, cycles)-wilson_reward(permuted, decorated_cycles(h[np.ix_(perm, perm)])))
    a, b = haar(rng, 40000), haar(rng, 40000)
    comm = a @ b @ a.conj().swapaxes(-1, -2) @ b.conj().swapaxes(-1, -2)
    deficit = 1-np.trace(comm, axis1=1, axis2=2).real/2
    va = np.stack([a[:, 0, 0].imag, a[:, 0, 1].real, a[:, 0, 1].imag], axis=1)
    vb = np.stack([b[:, 0, 0].imag, b[:, 0, 1].real, b[:, 0, 1].imag], axis=1)
    trace_error = float(np.max(np.abs(deficit-2*(np.cross(va, vb)**2).sum(axis=1))))
    if max(trace_error, gauge_error, rename_error) > 1e-10 or abs(deficit.mean()-0.75) > 5*deficit.std()/math.sqrt(len(a)):
        raise AssertionError("Wilson normalization or invariance failed")
    return dict(local_SU2_gauge_error=gauge_error, relabel_error=rename_error, quaternion_trace_error=trace_error, oriented_flags=active,
                haar_commutator_samples=len(a), haar_mean=float(deficit.mean()),
                haar_sem=float(deficit.std(ddof=1)/math.sqrt(len(a))))


def boundary_candidate(rel, h, rng):
    """Metropolis-Hastings component indexed by an event and a time orientation.

    A minimal event can be isolated without adding any covers among the other
    events. The reverse operation chooses its new outgoing covers as a uniform
    subset of k mutually incomparable events (reject comparable proposals).
    Only attachments of degree 1..3 are used. This connects every hard-capped
    poset to the antichain by iterated removal of nonisolated minimal events.
    """
    n = len(rel)
    x = int(rng.integers(n))
    reverse = bool(rng.integers(2))
    r, links = (rel.T, h.T) if reverse else (rel, h)
    if np.any(r[:, x]):
        return None
    k = int(links[x].sum())
    candidate = r.copy()
    if k:
        if k > 3:
            return None
        candidate[x] = 0
        log_mh = -math.log(3*math.comb(n-1,k))
    else:
        k = int(rng.integers(1,4))
        picks = rng.choice(n-1, size=k, replace=False)
        picks += picks >= x
        if np.any(r[np.ix_(picks,picks)]):
            return None
        candidate[x] = r[picks].any(axis=0)
        candidate[x, picks] = 1
        log_mh = math.log(3*math.comb(n-1,k))
    return (candidate.T if reverse else candidate), log_mh


def run_joint_gauge(args):
    """True dynamical fields with a hard or soft cap. Haar factors cancel in the MH ratio."""
    start, sweeps, hard = args
    n = 18
    seed = 584200+STARTS.index(start)+100*int(hard)
    rng = np.random.default_rng(seed)
    rel = initial(n, start, rng)
    future, past = mask_lists(rel)
    base, h, *_ = features(rel, 0, diagnostics=True)
    x, y = np.nonzero(h)
    if hard and max(h.sum(axis=0).max(), h.sum(axis=1).max()) > 3:
        raise ValueError("starting order violates hard cap")
    gauge = np.zeros((n, n, 2, 2), dtype=complex)
    gauge[x, y] = haar(rng, len(x))
    cycles = decorated_cycles(h)
    reward = wilson_reward(gauge, cycles)
    initial_metrics, _, _ = observe(rel, 0)
    accepted_graph = cap_rejections = gauge_attempts = accepted_gauge = 0
    accepted_boundary = 0
    trace, rows = [], []
    counts = np.zeros((len(BINS), 3), dtype=np.int64)
    attempts = n*(n-1)
    for sweep in range(sweeps):
        for pick in rng.integers(0, attempts, size=attempts).tolist():
            i, offset = divmod(pick, n-1)
            j = offset + int(offset >= i)
            if not legal(future, past, i, j):
                continue
            rel[i, j] = 1-rel[i, j]
            proposed_h = ((rel > 0) & (rel@rel == 0)).astype(float)
            if hard and max(proposed_h.sum(axis=0).max(), proposed_h.sum(axis=1).max()) > 3:
                cap_rejections += 1
                rel[i, j] = 1-rel[i, j]
                continue
            new_base = features(rel, 0)
            new_cycles = decorated_cycles(proposed_h)
            born = np.nonzero((proposed_h == 1) & (h == 0))
            # Inactive entries carry no action. Fresh Haar proposals on all new
            # covers, even when a formerly removed edge reappears.
            gauge[born] = haar(rng, len(born[0]))
            new_reward = wilson_reward(gauge, new_cycles)
            diff = new_base-base - 2*(new_reward-reward)
            if diff <= 0 or rng.random() < math.exp(-diff):
                base, reward, h, cycles = new_base, new_reward, proposed_h, new_cycles
                future[i] ^= 1 << j
                past[j] ^= 1 << i
                accepted_graph += 1
            else:
                rel[i, j] = 1-rel[i, j]
        for _ in range(n):
            proposal = boundary_candidate(rel, h, rng)
            if proposal is None:
                continue
            candidate, log_mh = proposal
            proposed_h = ((candidate > 0) & (candidate@candidate == 0)).astype(float)
            if hard and max(proposed_h.sum(axis=0).max(), proposed_h.sum(axis=1).max()) > 3:
                continue
            new_base = features(candidate, 0)
            new_cycles = decorated_cycles(proposed_h)
            born = np.nonzero((proposed_h == 1) & (h == 0))
            gauge[born] = haar(rng, len(born[0]))
            new_reward = wilson_reward(gauge, new_cycles)
            log_ratio = log_mh - (new_base-base) + 2*(new_reward-reward)
            if log_ratio >= 0 or rng.random() < math.exp(log_ratio):
                rel, base, reward, h, cycles = candidate, new_base, new_reward, proposed_h, new_cycles
                future, past = mask_lists(rel)
                accepted_boundary += 1
        x, y = np.nonzero(h)
        for k in rng.integers(0, len(x), size=n) if len(x) else ():
            i, j = x[k], y[k]
            old = gauge[i, j].copy()
            gauge[i, j] = haar(rng, 1)[0]
            new_reward = wilson_reward(gauge, cycles)
            diff = -2*(new_reward-reward)
            gauge_attempts += 1
            if diff <= 0 or rng.random() < math.exp(-diff):
                reward = new_reward
                accepted_gauge += 1
            else:
                gauge[i, j] = old
        trace.append(float(rel.sum()/math.comb(n, 2)))
        if sweep >= sweeps//2 and (sweep-sweeps//2) % 4 == 0:
            obs, sub, layers = observe(rel, 0)
            obs["energy"] = base-2*reward
            obs["Wilson_reward_per_event"] = reward/n
            rows.append(obs)
            counts += sub
    if mask_lists(rel) != (future, past) or abs(wilson_reward(gauge, cycles)-reward) > 1e-10:
        raise AssertionError("gauge or relation state inconsistent")
    means = {key: float(np.mean([row[key] for row in rows])) for key in rows[0]}
    means["d_MM"] = mm(means["R"])
    return dict(start=start, N=n, seed=seed, hard_cap=hard, sweeps=sweeps,
                initial=initial_metrics, means=means, R_each_sweep=trace, graph_attempts=attempts*sweeps,
                accepted_graph=accepted_graph, hard_cap_rejections=cap_rejections,
                boundary_attempts=n*sweeps, accepted_boundary=accepted_boundary,
                gauge_refresh_attempts=gauge_attempts, accepted_gauge=accepted_gauge,
                last_sampled_layers=layers, intervals=interval_summary(counts))


def soft_capacity_entropy_certificate(cap_cost=1.8, link_cost=0.6, cap=3, transverse_weight=2.0):
    """Block matchings certify the lower bound on Z used in LEMMAS_REPORT.md."""
    import itertools
    import math
    import numpy as np

    # Two groups of two bottom vertices and two groups of two top vertices.
    # Each of the four blocks is an independent permutation, hence two matchings.
    example_graphs = set()
    for flips in itertools.product((0, 1), repeat=4):
        strict = np.zeros((8, 8), dtype=bool)
        for i, j in itertools.product(range(2), repeat=2):
            for a in range(2):
                strict[2*i+a, 4+2*j+(a ^ flips[2*i+j])] = True
        if (np.any(strict @ strict) or
                not np.all(strict.sum(axis=0) + strict.sum(axis=1) == 2)):
            raise ArithmeticError("Matching construction lost height or degree")
        example_graphs.add(strict.tobytes())
    if len(example_graphs) != 16:
        raise ArithmeticError("Matching count is not injective")

    # The formula is valid whenever the positive soft capacity cost is a and
    # the global action has the lower bound in the report (checked there for a=1.8).
    if (cap_cost, link_cost, cap) != (1.8, 0.6, 3) or transverse_weight < 0:
        raise ValueError("Certificate assumes the recorded Phase II couplings")
    witnesses = []
    for n in (100, 10**4, 10**8, 10**16, 10**32):
        # The k maximizing our leading lower bound grows as (log N)/(4a).
        degree = max(1, math.floor(math.log(n) / (4 * cap_cost)))
        group_size = n // (2 * degree)
        used = 2 * degree * group_size
        log_count = degree**2 * math.lgamma(group_size + 1)
        action = used * (cap_cost * max(degree - cap, 0)**2 + link_cost * degree / 2)
        witnesses.append({"N": n, "degree": degree, "block_size": group_size,
                          "isolates": n-used, "log_count_via_lgamma": log_count,
                          "common_action": action,
                          "log_Z_lower_bound_over_N_logN_squared": (log_count - action) / (n * math.log(n)**2)})
    return {
        "measure": "All labelled N-event posets with counting measure and weight exp(-S), couplings fixed",
        "family": "k bottom and k top groups of floor(N/(2k)) vertices each, one matching per block; rest isolated",
        "number": "(floor(N/(2k))!)^(k^2)", "distinct_checked_at_N8_k2": len(example_graphs),
        "weighted_partition_liminf_logZ_over_N_logN_squared": 1 / (16 * cap_cost),
        "global_action_lower_bound_per_N": - (2 * cap_cost * cap**2 + 1.5 * transverse_weight),
        "consequence": "P(|H| <= c*N*log N) -> 0 for every c < 1/(16*1.8); generic exactly "
                       "flat-embeddable fixed-D Minkowski orders also have vanishing mass.",
        "upper_consequence": "S >= 3 |H|^2/N - 21 |H| - 1.5 nu N, hence P(|H| >= C*N*log N) -> 0 for every C>1/3. The matching lower bound and this counting upper bound give Theta(N log N) covers in probability.",
        "scope": "Fixed positive soft weights on all labelled orders. Other dimension estimators, "
                 "approximate/curved embeddings, and other measures require further arguments.",
        "finite_arithmetic_checks": witnesses,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--sweeps", type=int, default=240)
    parser.add_argument("--output", type=Path, default=SOURCE_RECEIPT)
    args = parser.parse_args()
    if args.sweeps < 16 or args.workers < 1:
        parser.error("at least 16 sweeps and one worker are required")
    checks = invariants()
    checks["mean_Haar_exact_small_N_Gibbs"] = [finite_gibbs_census(n) for n in (6, 7)]
    checks["gauge"] = gauge_checks()
    checks["soft_capacity_entropy"] = soft_capacity_entropy_certificate()
    jobs = [(n, nu, start, 1029000 + 100*n + 10*nu + i, args.sweeps)
            for n in SIZES for nu in (0, 2) for i, start in enumerate(STARTS)]
    joint_jobs = [(s, args.sweeps//2, hard) for hard in (True, False) for s in ("slab", "tree", "antichain")]
    if args.workers == 1:
        chains = list(map(run_chain, jobs))
        joint_chains = list(map(run_joint_gauge, joint_jobs))
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            chains = list(pool.map(run_chain, jobs))
            joint_chains = list(pool.map(run_joint_gauge, joint_jobs))
    result = dict(
        model="Named strict posets. Metropolis temperature 1. N!/|Aut| multiplicity per shape.",
        action="1.8 sum directional (degree-3)_+^2 + 0.6 links - 1.2 distinct reconvergence tips + 0.8 sum (H^2-2)_+^2 - 0.75 nu sum oriented transverse flags.",
        transport="For a flagged base, choose uniformly a qualifying pair of elementary Wilson loops. With independent Haar SU(2) link transports each loop has a private edge, hence both holonomies are independent Haar conditionally on the other links. Haar conjugation and character orthogonality give E[tr(ABA^-1 B^-1)/2]=1/4. The action uses their mean deficit 3/4, not the logarithm of a dynamical gauge partition function.",
        diagnostic="Intrinsic layers are longest-predecessor ranks, which exist for every finite poset. Hasse dS(t) is normalized undirected graph heat-trace slope 2t sum lambda exp(-t lambda)/sum exp(-t lambda). MM bins use strictly interior events, pool comparable/possible pairs before inversion. Missing d_MM means missing bin or R=0 (infinite inverse); interval and pair counts disambiguate.",
        sampling="One sweep is N(N-1) uniform ordered-pair attempts. Half discarded; every fourth retained sweep contributes observables. Summary SEM is spread of independent chain means divided by sqrt(4), descriptive when mixing fails. R_split_Rhat is classical split Rhat on all post-burn sweep values.",
        python=sys.version.split()[0], numpy=np.__version__, scipy=scipy.__version__, sweeps=args.sweeps,
        checks=checks, comparisons=summarize_chains(chains), individual_chains=chains,
        dynamical_gauge=dict(description="N=18, soft capacity or hard directed in/out degree <=3, product Haar per active edge. S=S0-2 sum_base(mean pair Wilson commutator deficits); both time orientations counted. Uniform relation toggles, extremal vertex detach/attach with Hastings correction, normalized product-Haar births on new covers, and single active-link Haar refresh. Each component kernel satisfies detailed balance. In the hard sector a sequence of extremal removals connects every graph to the antichain with positive probability; reverse insertions also have positive probability. This gives graph irreducibility but no mixing time bound.",
                             chains=joint_chains,
                             R_split_Rhat={str(hard):split_rhat([c['R_each_sweep'][c['sweeps']//2:] for c in joint_chains if c['hard_cap']==hard]) for hard in (True,False)}),
        minkowski_controls=calibration())
    payload = json.dumps(result, indent=2, allow_nan=False)+"\n"
    temporary = args.output.with_name(args.output.name+".tmp")
    temporary.write_text(payload, encoding="utf-8")
    temporary.replace(args.output)
    print(f"Wrote {len(chains)} chains and {len(result['minkowski_controls'])} calibration cells to {args.output}")


if __name__ == "__main__":
    main()
