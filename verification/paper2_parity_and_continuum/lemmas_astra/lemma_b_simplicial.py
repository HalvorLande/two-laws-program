"""Finite 3+1 foliated Regge lab. Run: python lemma_b_simplicial.py

Every edge of the periodic staircase triangulation fluctuates locally. Geometry
and foliation are inputs. The finite measure sums two squared lengths per edge.
The chi, Binder and correlation-length scans concern this restricted measure.
"""
from __future__ import annotations

import argparse
import json
import math
import os
from itertools import combinations, permutations
from pathlib import Path
from functools import lru_cache
from fractions import Fraction

# Dense spectra on these small complexes are fastest with one BLAS worker.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np
import scipy
from scipy import linalg, sparse, special
from scipy.sparse.csgraph import dijkstra
import sympy as sp
from mpmath import iv


EDGES = list(combinations(range(5), 2))
HINGES = list(combinations(range(5), 3))
FACETS = list(combinations(range(5), 4))
EPS = 0.06
SCAN = [0.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 96.0, 160.0]
SEED = 623701


def require(test, message):
    if not test:
        raise ValueError(message)


def gram(squared):
    return (squared[:, 0, 1:, None] + squared[:, 0, None, 1:] - squared[:, 1:, 1:]) / 2


def determinant_int(matrices):
    """Exact batch determinant for these small bounded integer matrices."""
    n = matrices.shape[1]
    result = np.zeros(len(matrices), dtype=np.int64)
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        result += (-1)**inversions * matrices[:, np.arange(n), list(p)].prod(axis=1)
    return result


@lru_cache(maxsize=1)
def certified_local_potential(qpattern):
    """Round a transcendental finite table to integers with a proved error.

    All determinants and cofactors here have at most four rows and entries
    of absolute value <=106. The sums/products fit signed int64. Products
    in cosine comparisons use Python integers. Endpoints of transcendental
    evaluations are computed by mpmath interval arithmetic (40 decimals).
    """
    scale = 10**10
    iv.dps = 40
    bits = (np.arange(1024)[:, None] >> np.arange(10)) & 1
    sq = np.zeros((1024, 5, 5), dtype=np.int64)
    for e, (i, j) in enumerate(EDGES):
        sq[:, i, j] = sq[:, j, i] = 47+6*bits[:, e]  # fifty times squared length
    g = sq[:, 0, 1:, None] + sq[:, 0, None, 1:] - sq[:, 1:, 1:]
    require(all(np.all(determinant_int(g[:, :n, :n]) > 0) for n in range(1, 5)), "exact Gram positivity")
    cofactors = np.empty_like(g)
    for i in range(4):
        for j in range(4):
            cofactors[:, i, j] = (-1)**(i+j)*determinant_int(np.delete(np.delete(g, i, axis=1), j, axis=2))
    bary = np.vstack((-np.ones(4, dtype=int), np.eye(4, dtype=int)))
    normals = bary @ cofactors @ bary.T
    @lru_cache(maxsize=None)
    def term(area_num, numerator, denom_sq, q):
        require(numerator > 0 and (100*numerator)**2 > 81*denom_sq and
                (8*numerator)**2 < 9*denom_sq, "cosine outside (9/100,3/8)")
        theta = iv.atan2(iv.sqrt(denom_sq-numerator**2), numerator)
        return iv.sqrt(area_num)/200 * (2*iv.pi/q-theta)
    values = []
    for mask in range(1024):
        potential = iv.mpf(0)
        for h, (i, j, k) in enumerate(HINGES):
            p, q = sorted(set(range(5)) - {i,j,k})
            a, b, c = (int(sq[mask, u, v]) for u, v in ((i,j),(i,k),(j,k)))
            n = -int(normals[mask, p, q])
            d = int(normals[mask, p, p])*int(normals[mask, q, q])
            potential += term(4*a*b-(a+b-c)**2, n, d, qpattern[h])
        scaled = potential*scale
        rounded = round(float(scaled.mid))
        require(scaled >= rounded-1 and scaled <= rounded+1, "outward interval rounding check")
        values.append(rounded)
    return np.array(values), scale


def finite_range_certificate(mesh):
    q = np.unique(mesh.order[mesh.simplex_hinges], axis=0)
    require(len(q) == 1, "unexpected incidence pattern")
    f, scale = certified_local_potential(tuple(int(v) for v in q[0]))
    require(np.max(np.abs(mesh.curv[0]-f/scale)) <= 1/scale, "simulation potential disagrees with interval certificate")
    index = np.arange(1024)
    lower = np.zeros(len(mesh.edges), dtype=np.int64)
    upper = lower.copy()
    mixed = np.zeros((10,10), dtype=np.int64)
    row = lower.copy()
    for i in range(10):
        zero = index[(index & (1 << i)) == 0]
        changes = f[zero^(1<<i)] - f[zero]
        np.add.at(lower, mesh.simplex_edges[:,i], changes.min()-2)
        np.add.at(upper, mesh.simplex_edges[:,i], changes.max()+2)
        for j in range(10):
            if j != i:
                contrasts = f-f[index^(1<<i)]-f[index^(1<<j)]+f[index^(1<<i)^(1<<j)]
                mixed[i,j] = np.abs(contrasts).max()+4
        np.add.at(row, mesh.simplex_edges[:,i], mixed[i].sum())
    require(np.all((lower>0) | (upper<0)), "an edge has ambiguous preferred length")
    require(np.all(mesh.state((lower>0).astype(int)) == np.argmax(f)), "ground state compatibility")
    # Spatial translations and a two-cell temporal period generate the
    # infinite tiling. For L>=3 periodic identification does not alter
    # a simplex star's incidence multiplicities. Each such star is counted.
    require(int(row.max()) * 100000 < 4328*4*scale, "influence coefficient exceeds 0.04328")
    require(int(f.max())+1 < -1999*scale//100000, "uniform negative curvature bound")
    classes = (lower > 0).astype(int)
    gaps = [Fraction(int((-upper[classes==0]).min()), scale), Fraction(int(lower[classes==1].min()), scale)]
    class_row = np.zeros((len(mesh.edges), 2), dtype=np.int64)
    for i in range(10):
        for j in range(10):
            np.add.at(class_row, (mesh.simplex_edges[:,i], classes[mesh.simplex_edges[:,j]]), mixed[i,j])
    D = [[Fraction(int(class_row[classes==a,b].max()), scale) for b in range(2)] for a in range(2)]
    def class_test(derivatives):
        m, n = [[x*deriv for x in r] for r, deriv in zip(D, derivatives)]
        # For a nonnegative 2 by 2 matrix this guarantees Perron radius < 1.
        require(m[0] < 1 and n[1] < 1 and (1-m[0])*(1-n[1]) > m[1]*n[0], "class influence bound")
    for k in range(64):
        # On [k,k+1], monotonicity of cosh and a lower Taylor polynomial
        # bound the conditional sigmoid derivative at fields of either sign.
        derivatives = []
        for gap in gaps:
            x = k*gap/2
            cosh_lower = 1+x**2/2+x**4/24+x**6/720
            derivatives.append((k+1)/(4*cosh_lower**2))
        class_test(derivatives)
    derivatives = []
    for gap in gaps:
        x = 512*gap
        require(x>1, "large-coupling monotonicity threshold")
        exp_lower = sum(x**j/math.factorial(j) for j in range(16))
        derivatives.append(512/exp_lower)  # k exp(-k*h) decreases here
    class_test(derivatives)
    return {
        "potential_rounding_scale": scale, "error_each_table_entry_in_integer_units": 1,
        "q_h_in_local_triangle_order": q[0].tolist(), "integer_potential_min_max": [int(f.min()),int(f.max())],
        "all_dihedral_cosines_strictly_between": ["9/100","3/8"],
        "uniform_negative_scalar_curvature": "For each simplex, f=sum A_h*(2*pi/q_h-theta_h)<-0.01999 by outward interval enumeration. C=sum f before rescaling. For a=1/L, a^2*C < -0.01999*a^2*N4 tends to -infinity at bounded physical volume. Thus even the total unrenormalized scalar-curvature measure fails to converge to that of a compact smooth metric.",
        "unique_maximizing_template_index": int(f.argmax()),
        "unique_zero_temperature_configuration": "For each edge the total change from short to long has a strict sign independently of surrounding edge values. Updating any disfavored bit thus strictly raises C. The resulting unique maximizer on the periodic complex uses the same optimal template in every simplex.",
        "Dobrushin_row_upper_fraction_per_abs_kappa": [int(row.max()), 4*scale],
        "Dobrushin_proof": "The conditional Bernoulli law on edge i has log odds kappa*Delta_i C. The logistic derivative is at most 1/4. Varying edge j changes the log odds by at most |kappa| times the sum over shared simplices of sup|Delta_i Delta_j f|. The code bounds these 90 contrasts with four integer rounding-error units and sums the exact local-star multiplicities. Periods are 1 in space and 2 in time and all edge stars occur in each L>=3 mesh. The row bound is <0.04328*|kappa| independently of box size, including the infinite periodic tiling. At |kappa|<=23 the row norm is <1. Finite range then gives uniqueness and exponential decay of bounded local correlations by the Dobrushin comparison theorem; the curvature susceptibility stays bounded and no diverging curvature correlation length can occur in this band. The bound is sufficient only.",
        "conditional_abs_field_lower_by_class_fraction": [str(v) for v in gaps],
        "row_bounds_by_source_target_class_fraction": [[str(v) for v in r] for r in D],
        "sharpened_uniqueness_region": "0 <= |kappa| <= 64 or |kappa| >= 512. Each edge has a fixed preferred sign of Delta_i C and all conditional fields stay at least h_i from zero along changes in a neighboring bit. Thus the heat-bath derivative in the row of source class i is bounded by |kappa|/[4 cosh^2(|kappa|h_i/2)]. Multiply each row of the class-pair influence bound by its derivative. Rational lower Taylor bounds for cosh and exp certify Perron radius <1 on every unit subinterval of [0,64] and throughout [512,infinity). The positive two-class vector furnished by (I-M)^(-1)1 gives a weighted Dobrushin contraction, hence exponential clustering. A transition in the intermediate band is not excluded by this check.",
    }


class Templates:
    def __init__(self):
        bits = (np.arange(1024)[:, None] >> np.arange(10)) & 1
        squared = np.zeros((1024, 5, 5))
        for e, (i, j) in enumerate(EDGES):
            squared[:, i, j] = squared[:, j, i] = 1 + EPS * (2 * bits[:, e] - 1)
        metrics = gram(squared)
        reference = np.minimum.outer(np.arange(1, 5), np.arange(1, 5))
        normalizer = linalg.inv(linalg.cholesky(reference, lower=True))
        relative_eig = linalg.eigvalsh(normalizer @ metrics @ normalizer.T)
        require(relative_eig.min() > 0, "a simplex is degenerate")
        self.volume = np.sqrt(np.linalg.det(metrics)) / 24
        gradients = np.vstack((-np.ones(4), np.eye(4)))
        normals = gradients @ np.linalg.inv(metrics) @ gradients.T
        self.area = np.empty((1024, 10))
        self.angle = np.empty((1024, 10))
        for h, triple in enumerate(HINGES):
            i, j, k = triple
            p, q = sorted(set(range(5)) - set(triple))
            a, b, c = squared[:, i, j], squared[:, i, k], squared[:, j, k]
            self.area[:, h] = np.sqrt(4*a*b - (a+b-c)**2) / 4
            self.angle[:, h] = np.arccos(-normals[:, p, q] / np.sqrt(normals[:, p, p]*normals[:, q, q]))
        require(np.allclose(self.angle[0], np.arccos(0.25)), "equilateral dihedral control")
        lorentzian_gaps = []
        for split in range(1, 5):
            signed = squared.copy()
            signed[:, :split, split:] *= -1
            signed[:, split:, :split] *= -1
            eigenvalues = linalg.eigvalsh(gram(signed))
            require(np.all(eigenvalues[:, 0] < 0) and np.all(eigenvalues[:, 1] > 0), "Lorentzian signature")
            lorentzian_gaps.append(float(np.abs(eigenvalues).min()))
        self.audit = {
            "squared_lengths": [1-EPS, 1+EPS], "simplex_templates": 1024,
            "area_min_max": [self.area.min(), self.area.max()],
            "volume_min_max": [self.volume.min(), self.volume.max()],
            "angle_min_max_radians": [self.angle.min(), self.angle.max()],
            "gram_eigenvalue_bounds_relative_to_unit_cubic_staircase": [relative_eig.min(), relative_eig.max()],
            "lorentzian_absolute_gram_eigenvalue_min_by_split_1_to_4": lorentzian_gaps,
            "signature_test": "Negating cross-slice squared lengths gives exactly one negative eigenvalue for each of 1024 patterns and each causal simplex split. Periodic Euclidean time is a trace regulator.",
        }


def subfaces(simplices, subsets):
    faces = np.sort(simplices[:, subsets], axis=2)
    flat = faces.reshape(-1, len(subsets[0]))
    keys, inverse, counts = np.unique(flat, axis=0, return_inverse=True, return_counts=True)
    return keys, inverse.reshape(len(simplices), -1), counts


class Mesh:
    def __init__(self, L, templates):
        self.L = L
        self.T = 2 * L
        shape = (self.T, L, L, L)
        self.coords = np.indices(shape).reshape(4, -1).T
        self.cells = len(self.coords)
        all_simplices = []
        for perm in permutations(range(4)):
            offsets = np.vstack((np.zeros(4, int), np.eye(4, dtype=int)[list(perm)].cumsum(axis=0)))
            vertices = self.coords[:, None, :] + offsets[None, :, :]
            # Reflect the local time coordinate on every odd elementary slab.
            odd = self.coords[:, 0] % 2 == 1
            vertices[odd, :, 0] = self.coords[odd, None, 0] + 1 - offsets[None, :, 0]
            all_simplices.append(np.ravel_multi_index(vertices.transpose(2, 0, 1), shape, mode="wrap"))
        self.simplices = np.stack(all_simplices, axis=1).reshape(-1, 5)
        self.n4 = len(self.simplices)
        self.edges, self.simplex_edges, _ = subfaces(self.simplices, EDGES)
        self.triangles, self.simplex_hinges, order = subfaces(self.simplices, HINGES)
        self.order = order
        _, _, facets = subfaces(self.simplices, FACETS)
        require(np.all(facets == 2), "nonclosed tetrahedral facet")
        euler = self.cells-len(self.edges)+len(order)-len(facets)+self.n4
        require(euler == 0, "Euler characteristic of torus")
        qpatterns, pattern = np.unique(order[self.simplex_hinges], axis=0, return_inverse=True)
        self.pattern = pattern.ravel()
        self.curv = 2*np.pi*((1/qpatterns) @ templates.area.T) - (templates.area*templates.angle).sum(axis=1)
        self.templates = templates
        # An edge changes a nonempty subset of axes. No simplex has two edges
        # of the same subset because its vertices form a staircase. Parallel
        # updates in each color therefore have disjoint simplex stars.
        directions = (self.coords[self.edges[:, 0]] != self.coords[self.edges[:, 1]]) @ (1 << np.arange(4))
        self.groups = []
        for d in range(1, 16):
            group = np.flatnonzero(directions == d)
            simplices, column = np.where(directions[self.simplex_edges] == d)
            require(len(simplices) == len(np.unique(simplices)), "overlapping simultaneous edge moves")
            edge_index = np.searchsorted(group, self.simplex_edges[simplices, column])
            self.groups.append((group, simplices, 1 << column, edge_index, self.pattern[simplices]))
        self.waves = np.exp(2j*np.pi*self.coords[:, 1:] / L)
        self.audit = {"L": L, "T": self.T, "vertices": self.cells, "edges": len(self.edges),
                      "triangles": len(order), "tetrahedral_facets": len(facets), "N4": self.n4,
                      "euler": int(euler), "max_facet_multiplicity": int(facets.max()),
                      "hinges_by_order": {str(q): int((order == q).sum()) for q in np.unique(order)}}
        amin, amax = templates.audit["angle_min_max_radians"]
        self.audit["absolute_deficit_lower_bound_by_order_radians"] = {
            str(q): max(0., 2*np.pi-q*amax, q*amin-2*np.pi) for q in np.unique(order)}

    def state(self, lengths):
        return lengths[self.simplex_edges] @ (1 << np.arange(10))

    def density(self, state):
        return self.curv[self.pattern, state].reshape(self.cells, 24).sum(axis=1)

    def defects(self, state):
        angle = self.templates.angle[state]
        delta = 2*np.pi - np.bincount(self.simplex_hinges.ravel(), weights=angle.ravel())
        area = np.bincount(self.simplex_hinges.ravel(), weights=self.templates.area[state].ravel()) / self.order
        return delta, area

    def sweep(self, lengths, state, kappa, rng):
        changes = 0
        for color in rng.permutation(15):
            group, simplex, mask, idx, pattern = self.groups[color]
            before = state[simplex]
            after = before ^ mask
            delta = np.bincount(idx, weights=self.curv[pattern, after]-self.curv[pattern, before], minlength=len(group))
            flip = rng.random(len(group)) < special.expit(kappa*delta)
            lengths[group] ^= flip
            state[simplex] ^= mask * flip[idx]
            changes += int(flip.sum())
        return changes / len(lengths)

    def check_gluing(self, state):
        delta, area = self.defects(state)
        exact = delta @ area
        cut = self.coords[self.triangles, 0]
        spatial = (cut == cut[:, :1]).all(axis=1)
        slab = np.repeat(self.coords[:, 0], 24)
        pieces = []
        for t in range(self.T):
            in_slab = slab == t
            h = self.simplex_hinges[in_slab].ravel()
            theta = np.bincount(h, weights=self.templates.angle[state[in_slab]].ravel(), minlength=len(area))
            included = np.bincount(h, minlength=len(area)) > 0
            target = np.where(spatial, np.pi, 2*np.pi)
            pieces.append(area[included] @ (target-theta)[included])
        residual = max(abs(exact-self.density(state).sum()), abs(exact-sum(pieces)))
        require(np.isclose(residual, 0, atol=1e-8), "Regge action or boundary gluing mismatch")
        return float(residual)


SIGMA = np.array([0.25, 0.5, 1., 2., 4., 8., 16., 32.])


def geometry_probe(mesh, lengths, state, rng):
    """Weighted primal graph diagnostics. This diffusion operator is a choice."""
    a, b = mesh.edges.T
    ell = np.sqrt(1+EPS*(2*lengths-1))
    def graph(weights):
        upper = sparse.csr_matrix((weights, (a, b)), shape=(mesh.cells, mesh.cells))
        return upper + upper.T
    conductance = graph(1/ell**2)
    degree = np.asarray(conductance.sum(axis=1)).ravel()
    inv_sqrt = sparse.diags(1/np.sqrt(degree))
    lap = sparse.eye(mesh.cells) - inv_sqrt @ conductance @ inv_sqrt
    spectrum = linalg.eigvalsh(lap.toarray(), check_finite=False)
    require(abs(spectrum[0]) < 1e-10 and spectrum[1] > 0, "diffusion zero mode")
    heat = np.exp(-SIGMA[:, None] * spectrum)
    ds = 2*SIGMA*(heat @ spectrum) / heat.sum(axis=1)
    roots = rng.choice(mesh.cells, min(64, mesh.cells), replace=False)
    dist = dijkstra(graph(ell), directed=False, indices=roots)
    # Graph-only Forman curvature with unit vertex weights and w_e=length.
    neigh = np.bincount(a, weights=1/np.sqrt(ell), minlength=mesh.cells)
    neigh += np.bincount(b, weights=1/np.sqrt(ell), minlength=mesh.cells)
    forman = 4 - np.sqrt(ell)*(neigh[a]+neigh[b])
    delta, _ = mesh.defects(state)
    return {"dS": ds.tolist(), "P": heat.mean(axis=1).tolist(), "mean_pair_distance": float(dist.mean()),
            "mean_ball_cardinality_r1p1_2p1_3p1": [(dist <= r).sum(axis=1).mean() for r in (1.1, 2.1, 3.1)],
            "Forman_mean": float(forman.mean()), "Forman_sd_edges": float(forman.std()),
            "hinge_deficit_rms": float(np.sqrt(np.mean(delta**2))), "simplex_volume_mean": mesh.templates.volume[state].mean()}


def run_chain(mesh, kappa, replica, burn, samples, probe):
    seed = [SEED, mesh.L, int(kappa), replica]
    rng = np.random.default_rng(seed)
    probe_rng = np.random.default_rng(seed + [101])
    init = ["short", "long", "random", "random"][replica % 4]
    lengths = (rng.integers(2, size=len(mesh.edges)) if init == "random" else
               np.full(len(mesh.edges), int(init == "long"), dtype=int))
    state = mesh.state(lengths)
    m, waves, accepted, probes, glue_errors = [], [], [], [], []
    for step in range(burn + samples):
        flips = mesh.sweep(lengths, state, kappa, rng)
        if step < burn:
            continue
        accepted.append(flips)
        density = mesh.density(state)
        m.append(float(density.sum()/mesh.n4))
        waves.append(density @ mesh.waves / math.sqrt(mesh.cells))
        if step-burn in (samples//2-1, samples-1):
            require(np.array_equal(mesh.state(lengths), state), "incremental edge map drift")
            glue_errors.append(mesh.check_gluing(state))
            if probe:
                probes.append(geometry_probe(mesh, lengths, state, probe_rng))
    waves = np.asarray(waves)
    return {"seed_entropy": seed, "start": init, "mean_flip_rate": float(np.mean(accepted)),
            "M": m, "spatial_kmin_real": waves.real.tolist(), "spatial_kmin_imag": waves.imag.tolist(),
            "max_abs_gluing_residual": max(glue_errors), "geometry_snapshots": probes}


def observables(chains, mesh):
    m = np.array([r["M"] for r in chains])
    q = np.array([r["spatial_kmin_real"] for r in chains])+1j*np.array([r["spatial_kmin_imag"] for r in chains])
    variance = m.var(ddof=1)
    s0 = mesh.n4**2/mesh.cells * variance
    sk = np.var(q.reshape(-1, 3), axis=0, ddof=1).mean()
    xi2 = (s0/sk-1)/(4*np.sin(np.pi/mesh.L)**2)
    return {"mean_M": m.mean(), "chi": mesh.n4*variance,
            "centered_Binder": 1-np.mean((m-m.mean())**4)/(3*np.mean((m-m.mean())**2)**2),
            "raw_Binder": 1-np.mean(m**4)/(3*np.mean(m**2)**2),
            "S0": s0, "Smin": sk, "xi2_signed": xi2}


def summarize(chains, mesh):
    full = observables(chains, mesh)
    n = len(chains)
    subs = [observables(chains[:i]+chains[i+1:], mesh) for i in range(n)]
    out = {}
    for key, value in full.items():
        jack = np.array([s[key] for s in subs])
        out[key] = {"estimate": float(value), "jackknife_se": float(math.sqrt((n-1)*np.var(jack)))}
    m = np.array([r["M"] for r in chains])
    m = m[:, :2*(m.shape[1]//2)].reshape(2*n, -1)
    w = np.mean(m.var(axis=1, ddof=1))
    out["split_Rhat_M_conventional"] = float(np.sqrt((m.shape[1]-1)/m.shape[1] + m.mean(axis=1).var(ddof=1)/w))
    out["xi_over_L"] = math.sqrt(full["xi2_signed"])/mesh.L if full["xi2_signed"] >= 0 else None
    out["xi_status"] = "real second-moment estimator" if full["xi2_signed"] >= 0 else "S0 < Smin: no real second-moment length"
    return out


def transfer_identity():
    # A finite binary boundary index, two internal channels, a spinor fiber.
    # Integer weights illustrate the exact identity, separate from Regge weights.
    eye, x, z = sp.eye(2), sp.I*sp.Matrix([[0, 1], [1, 0]]), sp.I*sp.diag(1, -1)
    B = (eye.row_join(2*x)).col_join((3*z).row_join(eye))
    measure = sp.diag(1, 1, 2, 2)
    T = B.H*measure*B
    require(T.is_hermitian and T.is_positive_definite and x*z != z*x, "exact transport Gram control")
    counter = sp.Matrix([[1, 2], [2, 1]])
    a, b = sp.symbols("a b", positive=True, real=True)
    diag_block = a*x+b*z
    require(diag_block.H == -diag_block and diag_block.det() == a*a+b*b, "primitive unitary-dressing counterexample")
    return {"exact_example_characteristic_polynomial": str(T.charpoly().as_expr()),
            "positive_leading_principal_minors": [int(T[:i, :i].det()) for i in range(1, 5)],
            "symmetric_positive_entries_counterexample": [[1, 2], [2, 1]],
            "counterexample_eigenvalues": sorted(int(v) for v in counter.eigenvals()),
            "model_specific_primitive_counterexample": "Work in a common spinor frame at a marked vertex on every boundary. Assign horizontal transport on a marked forward temporal edge to i*sigma_x when short, i*sigma_z when long, all spatial edges identity; reflected slabs reverse transports. Adjacent vertical edges can carry distinct matrices, giving nonidentity holonomy around the spatial-temporal rectangle. For equal boundary geometries x=x the primitive kernel block is a*i*sigma_x+b*i*sigma_z for positive sums of real Boltzmann weights a,b (both lengths are admissible). This block is anti-Hermitian with determinant a^2+b^2>0. Thus that raw one-slab spinor transfer is not self-adjoint. Two-slab Gram positivity holds. Boundary gauge projection or a different dressing defines a different question.",
            "proof": "A primitive slab has K(y,x)=sum_c exp[kappa*C_slab(c)] U(c), with fixed boundary lengths, counting measure on interior lengths, and any prescribed unitary fiber transport. Include pi*A at each boundary triangle, 2*pi*A on interior triangles, and subtract each simplex angle times area. The adjacent reflected slab reverses the transport and has the same real action, giving K-dagger. Independent interiors and positive matching boundary measure give T=K-dagger K (or K K-dagger at the other parity), so <v,Tv>=||Kv||^2. This is one step between even slices (two primitive spacings); repeated reflected halves give site-reflection positivity for the pure geometry and such adjoint-glued dressings. The geometry scan has U=identity. Noncommuting SU(2) transports above are an exact separate fiber check.",
            "limits": "Primitive one-slab positivity needs an additional half-slab factorization or PSD kernel. Unitarity of each transport and positive Boltzmann entries individually do not establish that property, or positivity for arbitrary cross-slice interactions. No dynamical gauge backreaction in the Regge scan."}


def crossings(size_results):
    results = []
    for small, large in zip(size_results, size_results[1:]):
        differences = []
        for a, b in zip(small["scan"], large["scan"]):
            u, v = [x["summary"]["centered_Binder"] for x in (a, b)]
            differences.append((u["estimate"]-v["estimate"], math.hypot(u["jackknife_se"], v["jackknife_se"])))
        intervals = []
        for j in range(len(SCAN)-1):
            (d,e), (d1,e1) = differences[j:j+2]
            if d*d1 < 0:
                intervals.append({"kappa_bracket": SCAN[j:j+2],
                                  "both_end_signs_exceed_2se": bool(abs(d)>2*e and abs(d1)>2*e1)})
        results.append({"sizes": [small["mesh"]["N4"], large["mesh"]["N4"]],
                        "differences_with_se": differences, "point_estimate_crossings": intervals})
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sizes", type=int, nargs="+", default=[3, 4, 5, 6])
    p.add_argument("--replicas", type=int, default=4)
    p.add_argument("--burn", type=int, default=24)
    p.add_argument("--samples", type=int, default=96)
    p.add_argument("--output", type=Path, default=Path(__file__).with_name("lemma_b_results.json"))
    args = p.parse_args()
    require(args.replicas >= 3 and args.samples >= 4 and args.burn >= 1, "need >=3 chains, >=4 samples, >=1 burn-in")
    require(min(args.sizes) >= 3 and sorted(set(args.sizes)) == args.sizes, "strictly increasing periodic sides >=3")
    templates = Templates()
    rows = []
    for L in args.sizes:
        mesh = Mesh(L, templates)
        mesh.audit["finite_range_certificate"] = finite_range_certificate(mesh)
        scans = []
        for k in SCAN:
            chains = [run_chain(mesh, k, i, args.burn, args.samples, probe=k == 4) for i in range(args.replicas)]
            s = summarize(chains, mesh)
            scans.append({"kappa": k, "summary": s, "chains": chains})
            print(f"L={L}, N4={mesh.n4}, kappa={k:g}, chi={s['chi']['estimate']:.6g}, Rhat={s['split_Rhat_M_conventional']:.4f}", flush=True)
        probes = [r["geometry_snapshots"] for r in scans[2]["chains"]]
        geometry = {}
        for key in probes[0][0]:
            means = np.asarray([[s[key] for s in chain] for chain in probes]).mean(axis=1)
            geometry[key] = {"mean": means.mean(axis=0).tolist(), "independent_chain_se": (means.std(axis=0, ddof=1)/np.sqrt(len(means))).tolist()}
        rows.append({"mesh": mesh.audit, "scan": scans, "geometry_kappa_4": geometry,
                     "peak_on_grid": SCAN[int(np.argmax([r["summary"]["chi"]["estimate"] for r in scans]))]})
    dh = None
    if len(rows) >= 2:
        vols = np.array([r["mesh"]["N4"] for r in rows])
        distances = np.array([[np.mean([t["mean_pair_distance"] for t in c["geometry_snapshots"]])
                               for c in r["scan"][2]["chains"]] for r in rows])
        rng = np.random.default_rng(SEED+1)
        boot = np.stack([row[rng.integers(len(row), size=(1000, len(row)))].mean(axis=1) for row in distances])
        slopes = np.polyfit(np.log(vols), np.log(boot), 1)[0]
        require(np.all(slopes > 0), "radius exponents invalid")
        dh = {"fit": float(1/np.polyfit(np.log(vols), np.log(distances.mean(axis=1)), 1)[0]),
              "replica_bootstrap_95pct": np.quantile(1/slopes, [0.025, 0.975]).tolist(),
              "estimand": "Finite-size slope of log mean edge-path distance versus log N4, inverted. Bootstrap includes replica variation only; UV discretization and finite-L bias can dominate."}
    receipt = {"model": "3+1 fixed-connectivity binary-length Regge gravity, periodic T^3 x S^1. Each of 2L*L^3 hypercubes splits into 24 4-simplices; alternate slabs reflect time. Every spatial and inter-slice edge fluctuates. Coordinates only specify connectivity, slab reflection and Fourier directions.",
               "measure_action": "Independent counting measure on l_e^2=1 +/- 0.06, weighted by exp(kappa*C), C=sum_triangle A*deficit; lattice units, cosmological coefficient zero. N4 counts simplices; physical volume fluctuates. No target metric or dimension selection claim.",
               "settings": {"sizes": args.sizes, "replicas": args.replicas, "burn_sweeps": args.burn,
                            "retained_sweeps": args.samples, "couplings": SCAN, "seed_base": SEED,
                            "diffusion_times": SIGMA.tolist(), "numpy": np.__version__, "scipy": scipy.__version__},
               "measurement": "M=C/N4, chi=N4 Var(M), centered Binder=1-<dM^4>/(3<dM^2>^2). S0 and Smin are connected curvature structure factors of the per-cell sum of hinge contributions, averaged over three spatial axes at kmin=2pi/L. Report signed xi2 without clipping; xi/L null means no real estimator. Delete-one-independent-chain errors allow within-chain correlation. Rhat is split traditional scale diagnostic. Heat trace and dS use normalized length-weighted primal graph Laplacian; defects use full 4-simplices. Forman is graph-only, with unit vertex weights and edge weights ell. Geometry snapshots are measured twice per independent chain at kappa=4.",
               "templates": templates.audit, "reflection_positivity": transfer_identity(), "volumes": rows,
               "adjacent_size_centered_Binder_comparisons": crossings(rows), "finite_size_distance_dimension": dh,
               "scope": "Positive lower and upper Gram bounds compare every continuously interpolated geometry to the same reference torus, uniformly in L. Rescale lengths by L^-1 for fixed physical box. Classical metric GH precompactness then follows by uniform covering numbers, but neither smooth curvature convergence nor Lorentzian causal convergence follows. KR connectivity, topology change and arbitrary crumpling are excluded by construction. Small box sizes or an isolated dS value do not identify a continuum critical point.",
               "sources": ["https://doi.org/10.1103/PhysRevD.45.507","https://arxiv.org/abs/hep-th/0105267",
                           "https://doi.org/10.1007/s00454-002-0743-x","https://doi.org/10.1088/0264-9381/21/4/007",
                           "https://arxiv.org/abs/1308.4117"]}
    encoded = json.dumps(receipt, ensure_ascii=True, allow_nan=False, indent=2)
    tmp = args.output.with_suffix(".tmp")
    tmp.write_text(encoded+"\n", encoding="utf-8")
    tmp.replace(args.output)


if __name__ == "__main__":
    main()
