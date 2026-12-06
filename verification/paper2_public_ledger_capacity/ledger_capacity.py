"""Analytic and numerical tools for the public-ledger capacity transition.

The analytic formulas are the maximally mixed, CRT-real specialization of the
Harlow-Usatyuk-Zhao (HUZ) second-Renyi purity calculation.  The public-ledger
interpretation is an additional bridge proposed in the accompanying report.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class CapacityPoint:
    """One analytic point on the transition curve."""

    k_bits: float
    pointer_bits: float
    gravity_bits: float
    leading_purity: float
    wick_purity: float
    leading_capacity_bits: float
    wick_capacity_bits: float
    continuous_efficiency: float
    discrete_efficiency: float | None


def _positive_dimension(bits: float, name: str) -> float:
    if not math.isfinite(bits) or bits < 0.0:
        raise ValueError(f"{name} must be a finite non-negative bit count")
    return 2.0**bits


def purity_to_capacity(purity: float) -> float:
    """Return the second-Renyi effective capacity, -log2(purity)."""

    if not math.isfinite(purity) or purity <= 0.0:
        raise ValueError("purity must be finite and positive")
    return -math.log2(purity)


def leading_huz_purity(k_bits: float, pointer_bits: float, gravity_bits: float) -> float:
    """Leading three-saddle HUZ purity: 2^-K + 2^-n_p + 2^-n_g."""

    _positive_dimension(k_bits, "k_bits")
    _positive_dimension(pointer_bits, "pointer_bits")
    _positive_dimension(gravity_bits, "gravity_bits")
    return 2.0 ** (-k_bits) + 2.0 ** (-pointer_bits) + 2.0 ** (-gravity_bits)


def structured_wick_purity(
    k_bits: float, pointer_bits: float, gravity_bits: float
) -> float:
    """Appendix-B real-Wick annealed purity including product contractions.

    With a=2^-K, b=2^-n_p, c=2^-n_g, this is
    a+b+c+ab+ac+bc+3abc.  It is a ratio of ensemble moments, not the
    expectation of a per-sample normalized purity at small dimensions.
    """

    _positive_dimension(k_bits, "k_bits")
    _positive_dimension(pointer_bits, "pointer_bits")
    _positive_dimension(gravity_bits, "gravity_bits")
    a = 2.0 ** (-k_bits)
    b = 2.0 ** (-pointer_bits)
    c = 2.0 ** (-gravity_bits)
    return a + b + c + a * b + a * c + b * c + 3.0 * a * b * c


def leading_capacity_limit(pointer_bits: float, gravity_bits: float) -> float:
    """Large-K capacity of the leading three-saddle model."""

    floor = 2.0 ** (-pointer_bits) + 2.0 ** (-gravity_bits)
    return -math.log2(floor)


def structured_capacity_limit(pointer_bits: float, gravity_bits: float) -> float:
    """Large-K capacity after the Appendix-B product contraction is retained."""

    b = 2.0 ** (-pointer_bits)
    c = 2.0 ** (-gravity_bits)
    return -math.log2(b + c + b * c)


def leading_continuous_efficiency(
    k_bits: float, pointer_bits: float, gravity_bits: float
) -> float:
    """dC/dK for the leading model; it equals 1/2 at the crossover."""

    floor = 2.0 ** (-pointer_bits) + 2.0 ** (-gravity_bits)
    signal = 2.0 ** (-k_bits)
    return signal / (signal + floor)


def leading_discrete_efficiency(
    k_bits: float, pointer_bits: float, gravity_bits: float
) -> float:
    """C(K)-C(K-1) for K>0 in the leading model."""

    if k_bits <= 0.0:
        raise ValueError("k_bits must be positive for a backward difference")
    p_now = leading_huz_purity(k_bits, pointer_bits, gravity_bits)
    p_previous = leading_huz_purity(k_bits - 1.0, pointer_bits, gravity_bits)
    return math.log2(p_previous / p_now)


def structured_crossover_bits(pointer_bits: float, gravity_bits: float) -> float:
    """Signal=floor crossover including the Appendix-B product contractions."""

    b = 2.0 ** (-pointer_bits)
    c = 2.0 ** (-gravity_bits)
    floor = b + c + b * c
    signal_coefficient = 1.0 + b + c + 3.0 * b * c
    return math.log2(signal_coefficient / floor)


def analytic_point(k_bits: float, pointer_bits: float, gravity_bits: float) -> CapacityPoint:
    leading_p = leading_huz_purity(k_bits, pointer_bits, gravity_bits)
    wick_p = structured_wick_purity(k_bits, pointer_bits, gravity_bits)
    return CapacityPoint(
        k_bits=k_bits,
        pointer_bits=pointer_bits,
        gravity_bits=gravity_bits,
        leading_purity=leading_p,
        wick_purity=wick_p,
        leading_capacity_bits=purity_to_capacity(leading_p),
        wick_capacity_bits=purity_to_capacity(wick_p),
        continuous_efficiency=leading_continuous_efficiency(
            k_bits, pointer_bits, gravity_bits
        ),
        discrete_efficiency=(
            leading_discrete_efficiency(k_bits, pointer_bits, gravity_bits)
            if k_bits > 0.0
            else None
        ),
    )


def exact_one_stage_page_purity(k_bits: int, pointer_bits: int) -> float:
    """Exact Haar-real mean purity for the one-stage HUZ code."""

    m = int(_positive_dimension(k_bits, "k_bits"))
    p = int(_positive_dimension(pointer_bits, "pointer_bits"))
    return (m + p + 1.0) / (m * p + 2.0)


def structured_rank_bound(k_bits: int, pointer_bits: int, gravity_bits: int) -> float:
    """Upper bound on equiprobable codeword discrimination success."""

    m = int(_positive_dimension(k_bits, "k_bits"))
    p = int(_positive_dimension(pointer_bits, "pointer_bits"))
    g = int(_positive_dimension(gravity_bits, "gravity_bits"))
    return min(1.0, min(p, g) / m)


def normalized_purity(matrix: np.ndarray) -> float:
    """Purity of either reduced state of normalized vec(matrix)."""

    if matrix.ndim != 2:
        raise ValueError("matrix must be two-dimensional")
    norm_sq = float(np.vdot(matrix, matrix).real)
    if not math.isfinite(norm_sq) or norm_sq <= 0.0:
        raise ValueError("matrix must have positive finite norm")
    rows, columns = matrix.shape
    gram = matrix @ matrix.T if rows <= columns else matrix.T @ matrix
    return float(np.vdot(gram, gram).real / (norm_sq * norm_sq))


def pgm_success(matrix: np.ndarray, eigenvalue_tolerance: float = 1.0e-12) -> float:
    """Pretty-good-measurement success for normalized equiprobable columns."""

    if matrix.ndim != 2 or matrix.shape[1] == 0:
        raise ValueError("matrix must contain at least one codeword column")
    norms = np.linalg.norm(matrix, axis=0)
    if np.any(norms <= 0.0) or not np.all(np.isfinite(norms)):
        raise ValueError("all codeword columns must have positive finite norm")
    psi = matrix / norms
    m = psi.shape[1]
    frame = (psi @ psi.T) / m
    eigenvalues, eigenvectors = np.linalg.eigh(frame)
    cutoff = eigenvalue_tolerance * float(eigenvalues[-1])
    inverse_roots = np.zeros_like(eigenvalues)
    keep = eigenvalues > cutoff
    inverse_roots[keep] = 1.0 / np.sqrt(eigenvalues[keep])
    inverse_sqrt = (eigenvectors * inverse_roots) @ eigenvectors.T
    q = np.einsum("ij,ji->i", psi.T @ inverse_sqrt, psi)
    success = float(np.mean(q * q) / m)
    # Roundoff can create excursions of a few ulps.
    return min(1.0, max(0.0, success))


def sample_one_stage(
    rng: np.random.Generator, k_bits: int, pointer_bits: int
) -> tuple[float, float]:
    """Sample the exact one-row Haar-real HUZ code."""

    m = 2**k_bits
    p = 2**pointer_bits
    matrix = rng.standard_normal((p, m))
    purity = normalized_purity(matrix)
    return purity, purity_to_capacity(purity)


def sample_structured_code(
    rng: np.random.Generator,
    k_bits: int,
    pointer_bits: int,
    gravity_bits: int,
    include_pgm: bool = True,
) -> tuple[float, float, float | None, float, float]:
    """Sample the real Gaussian A@B structured bottleneck code."""

    m = 2**k_bits
    p = 2**pointer_bits
    g = 2**gravity_bits
    observer_map = rng.standard_normal((p, g))
    record_map = rng.standard_normal((g, m))
    matrix = observer_map @ record_map
    norm_sq = float(np.vdot(matrix, matrix).real)
    gram = matrix @ matrix.T if p <= m else matrix.T @ matrix
    raw_fourth_moment = float(np.vdot(gram, gram).real)
    purity = raw_fourth_moment / (norm_sq * norm_sq)
    success = pgm_success(matrix) if include_pgm else None
    return purity, purity_to_capacity(purity), success, norm_sq, raw_fourth_moment
