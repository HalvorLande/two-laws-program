from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ledger_capacity import (  # noqa: E402
    exact_one_stage_page_purity,
    leading_capacity_limit,
    leading_continuous_efficiency,
    leading_discrete_efficiency,
    leading_huz_purity,
    normalized_purity,
    pgm_success,
    sample_one_stage,
    sample_structured_code,
    structured_capacity_limit,
    structured_crossover_bits,
    structured_rank_bound,
    structured_wick_purity,
)


class AnalyticTests(unittest.TestCase):
    def test_equal_floor_one_bit_soft_min(self) -> None:
        for n in (3, 5, 9, 16):
            self.assertAlmostEqual(leading_capacity_limit(n, n), n - 1.0, places=13)

    def test_continuous_efficiency_is_half_at_crossover(self) -> None:
        for pointer, gravity in ((5, 5), (6, 9), (12, 7)):
            crossover = leading_capacity_limit(pointer, gravity)
            self.assertAlmostEqual(
                leading_continuous_efficiency(crossover, pointer, gravity), 0.5
            )

    def test_discrete_efficiency_at_crossover(self) -> None:
        n = 8
        crossover = leading_capacity_limit(n, n)
        self.assertAlmostEqual(
            leading_discrete_efficiency(crossover, n, n), math.log2(1.5)
        )

    def test_capacity_is_monotone_and_efficiency_decreases(self) -> None:
        pointer, gravity = 8, 10
        purities = [leading_huz_purity(k, pointer, gravity) for k in range(1, 18)]
        capacities = [-math.log2(value) for value in purities]
        efficiencies = [
            leading_continuous_efficiency(k, pointer, gravity) for k in range(1, 18)
        ]
        self.assertTrue(all(b > a for a, b in zip(capacities, capacities[1:])))
        self.assertTrue(all(b < a for a, b in zip(efficiencies, efficiencies[1:])))
        self.assertLess(capacities[-1], leading_capacity_limit(pointer, gravity))

    def test_wick_formula_is_affine_in_record_purity(self) -> None:
        pointer, gravity = 6, 7
        b, c = 2.0**-pointer, 2.0**-gravity
        floor = b + c + b * c
        coefficient = 1.0 + b + c + 3.0 * b * c
        for k in (1, 4, 9):
            self.assertAlmostEqual(
                structured_wick_purity(k, pointer, gravity),
                floor + coefficient * 2.0**-k,
            )
        self.assertAlmostEqual(
            structured_capacity_limit(pointer, gravity), -math.log2(floor)
        )
        self.assertAlmostEqual(
            structured_crossover_bits(pointer, gravity), math.log2(coefficient / floor)
        )


class NumericalTests(unittest.TestCase):
    def test_normalized_purity_bounds(self) -> None:
        rng = np.random.Generator(np.random.PCG64DXSM(14))
        matrix = rng.standard_normal((8, 16))
        purity = normalized_purity(matrix)
        self.assertGreaterEqual(purity, 1.0 / 8.0)
        self.assertLessEqual(purity, 1.0)

    def test_pgm_orthogonal_and_duplicate_extremes(self) -> None:
        self.assertAlmostEqual(pgm_success(np.eye(8)), 1.0, places=13)
        duplicates = np.ones((1, 8))
        self.assertAlmostEqual(pgm_success(duplicates), 1.0 / 8.0, places=13)

    def test_rank_bound(self) -> None:
        self.assertEqual(structured_rank_bound(3, 5, 4), 1.0)
        self.assertEqual(structured_rank_bound(7, 5, 4), 0.125)

    def test_one_stage_monte_carlo_matches_exact_mean(self) -> None:
        rng = np.random.Generator(np.random.PCG64DXSM(250102359))
        samples = np.array([sample_one_stage(rng, 3, 3)[0] for _ in range(2500)])
        theory = exact_one_stage_page_purity(3, 3)
        standard_error = float(samples.std(ddof=1) / math.sqrt(samples.size))
        self.assertLess(abs(float(samples.mean()) - theory), 5.0 * standard_error)

    def test_structured_moment_ratio_matches_wick_formula(self) -> None:
        rng = np.random.Generator(np.random.PCG64DXSM(44018))
        norm_squares = []
        fourth_moments = []
        for _ in range(1800):
            _, _, _, norm_sq, raw_fourth = sample_structured_code(
                rng, 3, 3, 3, include_pgm=False
            )
            norm_squares.append(norm_sq)
            fourth_moments.append(raw_fourth)
        x = np.asarray(fourth_moments)
        y = np.asarray(norm_squares)
        mean_x, mean_y = float(x.mean()), float(y.mean())
        estimate = mean_x / mean_y**2
        influence = (x - mean_x) / mean_y**2 - 2.0 * mean_x * (y - mean_y) / mean_y**3
        standard_error = float(influence.std(ddof=1) / math.sqrt(x.size))
        theory = structured_wick_purity(3, 3, 3)
        self.assertLess(abs(estimate - theory), 5.0 * standard_error)

    def test_structured_pgm_respects_rank_bound(self) -> None:
        rng = np.random.Generator(np.random.PCG64DXSM(991))
        _, _, success, _, _ = sample_structured_code(rng, 5, 3, 3, include_pgm=True)
        self.assertIsNotNone(success)
        self.assertLessEqual(float(success), structured_rank_bound(5, 3, 3) + 1.0e-12)


if __name__ == "__main__":
    unittest.main()
