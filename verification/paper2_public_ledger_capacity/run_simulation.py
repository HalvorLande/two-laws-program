"""Run the public-ledger capacity simulation and write reproducible outputs."""

from __future__ import annotations

import argparse
import csv
import json
import math
import platform
from pathlib import Path
from statistics import NormalDist
from typing import Iterable, Sequence

import numpy as np

from ledger_capacity import (
    analytic_point,
    exact_one_stage_page_purity,
    leading_capacity_limit,
    leading_continuous_efficiency,
    leading_huz_purity,
    purity_to_capacity,
    sample_one_stage,
    sample_structured_code,
    structured_capacity_limit,
    structured_crossover_bits,
    structured_rank_bound,
    structured_wick_purity,
)


BASE_DIR = Path(__file__).resolve().parent
RESULTS_DIR = BASE_DIR / "results"


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Simulate the HUZ-derived public-ledger capacity transition."
    )
    parser.add_argument("--pointer-bits", type=int, default=5)
    parser.add_argument("--gravity-bits", type=int, default=5)
    parser.add_argument("--k-max", type=int, default=9)
    parser.add_argument("--analytic-k-max", type=int, default=16)
    parser.add_argument("--control-trials", type=int, default=800)
    parser.add_argument("--structured-trials", type=int, default=400)
    parser.add_argument("--seed", type=int, default=250102359)
    parser.add_argument(
        "--skip-pgm", action="store_true", help="Skip the operational PGM decoder."
    )
    return parser.parse_args()


def validate_args(args: argparse.Namespace) -> None:
    for name in ("pointer_bits", "gravity_bits"):
        if getattr(args, name) < 3:
            raise ValueError(f"--{name.replace('_', '-')} must be at least 3")
    if args.k_max < 1 or args.analytic_k_max < args.k_max:
        raise ValueError("require 1 <= k-max <= analytic-k-max")
    if args.control_trials < 2 or args.structured_trials < 2:
        raise ValueError("trial counts must be at least 2")


def mean_summary(samples: Sequence[float]) -> dict[str, float]:
    values = np.asarray(samples, dtype=float)
    mean = float(values.mean())
    standard_deviation = float(values.std(ddof=1))
    standard_error = standard_deviation / math.sqrt(values.size)
    return {
        "mean": mean,
        "standard_deviation": standard_deviation,
        "standard_error": standard_error,
    }


def ratio_of_moments_summary(
    fourth_moments: Sequence[float], norm_squares: Sequence[float]
) -> dict[str, float]:
    """Estimate E[X]/E[Y]^2 and its delta-method standard error."""

    x = np.asarray(fourth_moments, dtype=float)
    y = np.asarray(norm_squares, dtype=float)
    mean_x = float(x.mean())
    mean_y = float(y.mean())
    estimate = mean_x / (mean_y * mean_y)
    influence = (x - mean_x) / (mean_y * mean_y) - (
        2.0 * mean_x * (y - mean_y) / (mean_y**3)
    )
    standard_error = float(influence.std(ddof=1) / math.sqrt(x.size))
    return {"estimate": estimate, "standard_error": standard_error}


def analytic_rows(pointer_bits: int, gravity_bits: int, k_max: int) -> list[dict[str, float]]:
    rows: list[dict[str, float]] = []
    for k_bits in range(1, k_max + 1):
        point = analytic_point(k_bits, pointer_bits, gravity_bits)
        rows.append(
            {
                "k_bits": float(k_bits),
                "pointer_bits": float(pointer_bits),
                "gravity_bits": float(gravity_bits),
                "leading_purity": point.leading_purity,
                "wick_purity": point.wick_purity,
                "leading_capacity_bits": point.leading_capacity_bits,
                "wick_capacity_bits": point.wick_capacity_bits,
                "continuous_efficiency": point.continuous_efficiency,
                "discrete_efficiency": float(point.discrete_efficiency),
            }
        )
    return rows


def simulate_rows(args: argparse.Namespace) -> list[dict[str, float | int | str | None]]:
    seed_sequence = np.random.SeedSequence(args.seed)
    child_sequences = seed_sequence.spawn(2 * args.k_max)
    rows: list[dict[str, float | int | str | None]] = []

    for k_bits in range(1, args.k_max + 1):
        rng = np.random.Generator(np.random.PCG64DXSM(child_sequences[k_bits - 1]))
        purities: list[float] = []
        capacities: list[float] = []
        for _ in range(args.control_trials):
            purity, capacity = sample_one_stage(rng, k_bits, args.pointer_bits)
            purities.append(purity)
            capacities.append(capacity)
        p_summary = mean_summary(purities)
        c_summary = mean_summary(capacities)
        theory = exact_one_stage_page_purity(k_bits, args.pointer_bits)
        rows.append(
            {
                "model": "one_stage_real_haar_control",
                "k_bits": k_bits,
                "pointer_bits": args.pointer_bits,
                "gravity_bits": None,
                "trials": args.control_trials,
                "purity_mean": p_summary["mean"],
                "purity_standard_deviation": p_summary["standard_deviation"],
                "purity_standard_error": p_summary["standard_error"],
                "purity_prediction": theory,
                "purity_prediction_kind": "exact_mean_of_normalized_purity",
                "standardized_residual": (
                    (p_summary["mean"] - theory) / p_summary["standard_error"]
                    if p_summary["standard_error"] > 0.0
                    else 0.0
                ),
                "annealed_capacity_bits": purity_to_capacity(p_summary["mean"]),
                "quenched_capacity_mean_bits": c_summary["mean"],
                "quenched_capacity_standard_error": c_summary["standard_error"],
                "pgm_success_mean": None,
                "pgm_success_standard_error": None,
                "rank_success_bound": min(1.0, 2.0 ** (args.pointer_bits - k_bits)),
                "moment_ratio_estimate": None,
                "moment_ratio_standard_error": None,
                "moment_ratio_prediction": None,
                "moment_ratio_standardized_residual": None,
            }
        )

    for k_bits in range(1, args.k_max + 1):
        rng = np.random.Generator(
            np.random.PCG64DXSM(child_sequences[args.k_max + k_bits - 1])
        )
        purities = []
        capacities = []
        successes: list[float] = []
        norm_squares: list[float] = []
        fourth_moments: list[float] = []
        for _ in range(args.structured_trials):
            purity, capacity, success, norm_sq, raw_fourth = sample_structured_code(
                rng,
                k_bits,
                args.pointer_bits,
                args.gravity_bits,
                include_pgm=not args.skip_pgm,
            )
            purities.append(purity)
            capacities.append(capacity)
            norm_squares.append(norm_sq)
            fourth_moments.append(raw_fourth)
            if success is not None:
                successes.append(success)
        p_summary = mean_summary(purities)
        c_summary = mean_summary(capacities)
        pgm_summary = mean_summary(successes) if successes else None
        moment_summary = ratio_of_moments_summary(fourth_moments, norm_squares)
        prediction = structured_wick_purity(
            k_bits, args.pointer_bits, args.gravity_bits
        )
        rows.append(
            {
                "model": "structured_real_gaussian_bottleneck",
                "k_bits": k_bits,
                "pointer_bits": args.pointer_bits,
                "gravity_bits": args.gravity_bits,
                "trials": args.structured_trials,
                "purity_mean": p_summary["mean"],
                "purity_standard_deviation": p_summary["standard_deviation"],
                "purity_standard_error": p_summary["standard_error"],
                "purity_prediction": prediction,
                "purity_prediction_kind": "Appendix-B_ratio_of_ensemble_moments",
                "standardized_residual": (
                    (p_summary["mean"] - prediction) / p_summary["standard_error"]
                    if p_summary["standard_error"] > 0.0
                    else 0.0
                ),
                "annealed_capacity_bits": purity_to_capacity(p_summary["mean"]),
                "quenched_capacity_mean_bits": c_summary["mean"],
                "quenched_capacity_standard_error": c_summary["standard_error"],
                "pgm_success_mean": pgm_summary["mean"] if pgm_summary else None,
                "pgm_success_standard_error": (
                    pgm_summary["standard_error"] if pgm_summary else None
                ),
                "rank_success_bound": structured_rank_bound(
                    k_bits, args.pointer_bits, args.gravity_bits
                ),
                "moment_ratio_estimate": moment_summary["estimate"],
                "moment_ratio_standard_error": moment_summary["standard_error"],
                "moment_ratio_prediction": prediction,
                "moment_ratio_standardized_residual": (
                    (moment_summary["estimate"] - prediction)
                    / moment_summary["standard_error"]
                    if moment_summary["standard_error"] > 0.0
                    else 0.0
                ),
            }
        )
    return rows


def write_csv(path: Path, rows: Sequence[dict[str, object]]) -> None:
    if not rows:
        raise ValueError("cannot write an empty CSV")
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)


def svg_text(x: float, y: float, value: str, **attributes: object) -> str:
    attrs = " ".join(f'{name.replace("_", "-")}="{item}"' for name, item in attributes.items())
    return f'<text x="{x:.2f}" y="{y:.2f}" {attrs}>{value}</text>'


def polyline_path(points: Iterable[tuple[float, float]]) -> str:
    pairs = list(points)
    return " ".join(
        ("M" if index == 0 else "L") + f" {x:.2f} {y:.2f}"
        for index, (x, y) in enumerate(pairs)
    )


def write_capacity_svg(
    path: Path,
    analytic: Sequence[dict[str, float]],
    pointer_bits: int,
    gravity_bits: int,
) -> None:
    width, height = 1120, 720
    left, right = 82.0, 1078.0
    top1, bottom1 = 82.0, 388.0
    top2, bottom2 = 478.0, 650.0
    k_max = max(row["k_bits"] for row in analytic)
    c_max = max(pointer_bits, gravity_bits, max(row["leading_capacity_bits"] for row in analytic))
    c_max = math.ceil(c_max + 0.5)

    def x_map(k: float) -> float:
        return left + (k - 1.0) / max(1.0, k_max - 1.0) * (right - left)

    def y_capacity(value: float) -> float:
        return bottom1 - value / c_max * (bottom1 - top1)

    def y_efficiency(value: float) -> float:
        return bottom2 - value * (bottom2 - top2)

    leading_path = polyline_path(
        (x_map(row["k_bits"]), y_capacity(row["leading_capacity_bits"]))
        for row in analytic
    )
    wick_path = polyline_path(
        (x_map(row["k_bits"]), y_capacity(row["wick_capacity_bits"]))
        for row in analytic
    )
    envelope_path = polyline_path(
        (
            x_map(row["k_bits"]),
            y_capacity(min(row["k_bits"], leading_capacity_limit(pointer_bits, gravity_bits))),
        )
        for row in analytic
    )
    efficiency_path = polyline_path(
        (x_map(row["k_bits"]), y_efficiency(row["continuous_efficiency"]))
        for row in analytic
    )
    crossover = leading_capacity_limit(pointer_bits, gravity_bits)
    crossover_x = x_map(crossover)
    plateau = leading_capacity_limit(pointer_bits, gravity_bits)

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc">',
        '<title id="title">Public-ledger capacity transition</title>',
        '<desc id="desc">Second-Renyi capacity and marginal efficiency as the number of prospective record bits crosses observer and gravity limits.</desc>',
        '<rect width="1120" height="720" fill="#fbfaf7"/>',
        svg_text(56, 38, "Public-ledger capacity transition", fill="#17212b", font_size="24", font_weight="700"),
        svg_text(56, 62, f"HUZ leading and structured-Wick curves; n_p={pointer_bits}, n_g={gravity_bits}", fill="#53606c", font_size="14"),
    ]
    for top, bottom in ((top1, bottom1), (top2, bottom2)):
        parts.append(f'<rect x="{left}" y="{top}" width="{right-left}" height="{bottom-top}" rx="8" fill="#ffffff" stroke="#d8d4ca"/>')

    for tick in range(0, c_max + 1):
        y = y_capacity(float(tick))
        parts.append(f'<line x1="{left}" x2="{right}" y1="{y:.2f}" y2="{y:.2f}" stroke="#ece9e2"/>')
        parts.append(svg_text(left - 12, y + 5, str(tick), fill="#53606c", font_size="12", text_anchor="end"))
    for tick in (0.0, 0.25, 0.5, 0.75, 1.0):
        y = y_efficiency(tick)
        parts.append(f'<line x1="{left}" x2="{right}" y1="{y:.2f}" y2="{y:.2f}" stroke="#ece9e2"/>')
        parts.append(svg_text(left - 12, y + 5, f"{tick:.2g}", fill="#53606c", font_size="12", text_anchor="end"))
    for k in range(1, int(k_max) + 1):
        if k == 1 or k == int(k_max) or k % 2 == 0:
            x = x_map(float(k))
            parts.append(svg_text(x, bottom2 + 24, str(k), fill="#53606c", font_size="12", text_anchor="middle"))

    parts.extend(
        [
            svg_text(20, (top1 + bottom1) / 2, "capacity C2 (bits)", fill="#17212b", font_size="13", transform=f"rotate(-90 20 {(top1 + bottom1) / 2})", text_anchor="middle"),
            svg_text(20, (top2 + bottom2) / 2, "dC2 / dK", fill="#17212b", font_size="13", transform=f"rotate(-90 20 {(top2 + bottom2) / 2})", text_anchor="middle"),
            svg_text((left + right) / 2, 696, "prospective independent record bits K", fill="#17212b", font_size="14", text_anchor="middle"),
            f'<path d="{envelope_path}" fill="none" stroke="#9b9488" stroke-width="2" stroke-dasharray="7 6"/>',
            f'<path d="{leading_path}" fill="none" stroke="#276b9a" stroke-width="4" stroke-linejoin="round"/>',
            f'<path d="{wick_path}" fill="none" stroke="#d06b36" stroke-width="2.5" stroke-linejoin="round"/>',
            f'<path d="{efficiency_path}" fill="none" stroke="#27876a" stroke-width="4" stroke-linejoin="round"/>',
            f'<line x1="{crossover_x:.2f}" x2="{crossover_x:.2f}" y1="{top1}" y2="{bottom2}" stroke="#6e5aa3" stroke-width="2" stroke-dasharray="4 5"/>',
            svg_text(crossover_x + 8, top1 + 23, f"K_cap = {crossover:.3f}", fill="#6e5aa3", font_size="13", font_weight="700"),
            svg_text(right - 8, y_capacity(plateau) - 10, f"plateau = {plateau:.3f} bits", fill="#276b9a", font_size="13", text_anchor="end"),
            '<line x1="126" x2="162" y1="108" y2="108" stroke="#276b9a" stroke-width="4"/>',
            svg_text(170, 113, "leading three-saddle", fill="#17212b", font_size="13"),
            '<line x1="348" x2="384" y1="108" y2="108" stroke="#d06b36" stroke-width="3"/>',
            svg_text(392, 113, "structured Wick", fill="#17212b", font_size="13"),
            '<line x1="548" x2="584" y1="108" y2="108" stroke="#9b9488" stroke-width="2" stroke-dasharray="7 6"/>',
            svg_text(592, 113, "hard min approximation", fill="#17212b", font_size="13"),
            svg_text(right - 8, top2 + 25, "1/2 at the continuous crossover", fill="#27876a", font_size="13", text_anchor="end"),
            '</svg>',
        ]
    )
    path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def write_monte_carlo_svg(
    path: Path,
    rows: Sequence[dict[str, float | int | str | None]],
    pointer_bits: int,
    gravity_bits: int,
) -> None:
    structured = [row for row in rows if row["model"] == "structured_real_gaussian_bottleneck"]
    control = [row for row in rows if row["model"] == "one_stage_real_haar_control"]
    width, height = 1120, 690
    left, right = 82.0, 1078.0
    top1, bottom1 = 88.0, 370.0
    top2, bottom2 = 458.0, 620.0
    k_max = max(int(row["k_bits"]) for row in rows)
    c_max = max(pointer_bits, gravity_bits) + 0.5

    def x_map(k: float) -> float:
        return left + (k - 1.0) / max(1.0, k_max - 1.0) * (right - left)

    def y_capacity(value: float) -> float:
        return bottom1 - value / c_max * (bottom1 - top1)

    def y_probability(value: float) -> float:
        return bottom2 - value * (bottom2 - top2)

    control_theory = polyline_path(
        (
            x_map(float(row["k_bits"])),
            y_capacity(purity_to_capacity(float(row["purity_prediction"]))),
        )
        for row in control
    )
    wick_theory = polyline_path(
        (
            x_map(float(row["k_bits"])),
            y_capacity(purity_to_capacity(float(row["purity_prediction"]))),
        )
        for row in structured
    )
    pgm_points = [
        (x_map(float(row["k_bits"])), y_probability(float(row["pgm_success_mean"])))
        for row in structured
        if row["pgm_success_mean"] is not None
    ]
    rank_path = polyline_path(
        (x_map(float(row["k_bits"])), y_probability(float(row["rank_success_bound"])))
        for row in structured
    )

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc">',
        '<title id="title">Monte Carlo validation of the public-ledger capacity transition</title>',
        '<desc id="desc">Real random-code capacity measurements and pretty-good-measurement decoding success.</desc>',
        '<rect width="1120" height="690" fill="#fbfaf7"/>',
        svg_text(56, 38, "Monte Carlo: structured observer-gravity bottleneck", fill="#17212b", font_size="24", font_weight="700"),
        svg_text(56, 62, f"Real Gaussian codes; n_p={pointer_bits}, n_g={gravity_bits}; error bars are 95% normal intervals", fill="#53606c", font_size="14"),
        f'<rect x="{left}" y="{top1}" width="{right-left}" height="{bottom1-top1}" rx="8" fill="#ffffff" stroke="#d8d4ca"/>',
        f'<rect x="{left}" y="{top2}" width="{right-left}" height="{bottom2-top2}" rx="8" fill="#ffffff" stroke="#d8d4ca"/>',
    ]
    for tick in range(0, int(math.floor(c_max)) + 1):
        y = y_capacity(float(tick))
        parts.append(f'<line x1="{left}" x2="{right}" y1="{y:.2f}" y2="{y:.2f}" stroke="#ece9e2"/>')
        parts.append(svg_text(left - 12, y + 5, str(tick), fill="#53606c", font_size="12", text_anchor="end"))
    for tick in (0.0, 0.25, 0.5, 0.75, 1.0):
        y = y_probability(tick)
        parts.append(f'<line x1="{left}" x2="{right}" y1="{y:.2f}" y2="{y:.2f}" stroke="#ece9e2"/>')
        parts.append(svg_text(left - 12, y + 5, f"{tick:.2g}", fill="#53606c", font_size="12", text_anchor="end"))
    for k in range(1, k_max + 1):
        x = x_map(float(k))
        parts.append(svg_text(x, bottom2 + 24, str(k), fill="#53606c", font_size="12", text_anchor="middle"))

    parts.extend(
        [
            svg_text(20, (top1 + bottom1) / 2, "annealed C2 (bits)", fill="#17212b", font_size="13", transform=f"rotate(-90 20 {(top1 + bottom1) / 2})", text_anchor="middle"),
            svg_text(20, (top2 + bottom2) / 2, "decoding success", fill="#17212b", font_size="13", transform=f"rotate(-90 20 {(top2 + bottom2) / 2})", text_anchor="middle"),
            svg_text((left + right) / 2, 667, "prospective independent record bits K", fill="#17212b", font_size="14", text_anchor="middle"),
            f'<path d="{control_theory}" fill="none" stroke="#276b9a" stroke-width="2.5"/>',
            f'<path d="{wick_theory}" fill="none" stroke="#d06b36" stroke-width="2.5"/>',
            f'<path d="{rank_path}" fill="none" stroke="#9b9488" stroke-width="2" stroke-dasharray="7 6"/>',
        ]
    )

    for row in control:
        x = x_map(float(row["k_bits"]))
        value = float(row["annealed_capacity_bits"])
        se_p = float(row["purity_standard_error"])
        p_mean = float(row["purity_mean"])
        se_c = se_p / (p_mean * math.log(2.0))
        y, y_hi, y_lo = y_capacity(value), y_capacity(value + 1.96 * se_c), y_capacity(value - 1.96 * se_c)
        parts.append(f'<line x1="{x:.2f}" x2="{x:.2f}" y1="{y_hi:.2f}" y2="{y_lo:.2f}" stroke="#276b9a"/>')
        parts.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4.5" fill="#276b9a" stroke="#ffffff" stroke-width="1.5"/>')
    for row in structured:
        x = x_map(float(row["k_bits"]))
        value = float(row["annealed_capacity_bits"])
        se_p = float(row["purity_standard_error"])
        p_mean = float(row["purity_mean"])
        se_c = se_p / (p_mean * math.log(2.0))
        y, y_hi, y_lo = y_capacity(value), y_capacity(value + 1.96 * se_c), y_capacity(value - 1.96 * se_c)
        parts.append(f'<line x1="{x:.2f}" x2="{x:.2f}" y1="{y_hi:.2f}" y2="{y_lo:.2f}" stroke="#d06b36"/>')
        parts.append(f'<rect x="{x-4.5:.2f}" y="{y-4.5:.2f}" width="9" height="9" fill="#d06b36" stroke="#ffffff" stroke-width="1.5"/>')
    for (x, y), row in zip(pgm_points, [r for r in structured if r["pgm_success_mean"] is not None]):
        se = float(row["pgm_success_standard_error"])
        y_hi = y_probability(min(1.0, float(row["pgm_success_mean"]) + 1.96 * se))
        y_lo = y_probability(max(0.0, float(row["pgm_success_mean"]) - 1.96 * se))
        parts.append(f'<line x1="{x:.2f}" x2="{x:.2f}" y1="{y_hi:.2f}" y2="{y_lo:.2f}" stroke="#27876a"/>')
        parts.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4.5" fill="#27876a" stroke="#ffffff" stroke-width="1.5"/>')

    parts.extend(
        [
            '<circle cx="130" cy="112" r="5" fill="#276b9a"/>',
            svg_text(143, 117, "one-stage exact control", fill="#17212b", font_size="13"),
            '<rect x="350" y="107" width="10" height="10" fill="#d06b36"/>',
            svg_text(369, 117, "structured bottleneck", fill="#17212b", font_size="13"),
            '<circle cx="130" cy="482" r="5" fill="#27876a"/>',
            svg_text(143, 487, "PGM decoder", fill="#17212b", font_size="13"),
            '<line x1="350" x2="386" y1="482" y2="482" stroke="#9b9488" stroke-width="2" stroke-dasharray="7 6"/>',
            svg_text(394, 487, "rank upper bound", fill="#17212b", font_size="13"),
            '</svg>',
        ]
    )
    path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def main() -> None:
    args = parse_args()
    validate_args(args)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    analytic = analytic_rows(args.pointer_bits, args.gravity_bits, args.analytic_k_max)
    simulation = simulate_rows(args)
    write_csv(RESULTS_DIR / "analytic_curves.csv", analytic)
    write_csv(RESULTS_DIR / "monte_carlo_summary.csv", simulation)
    write_capacity_svg(
        RESULTS_DIR / "capacity_transition.svg",
        analytic,
        args.pointer_bits,
        args.gravity_bits,
    )
    write_monte_carlo_svg(
        RESULTS_DIR / "monte_carlo_validation.svg",
        simulation,
        args.pointer_bits,
        args.gravity_bits,
    )

    structured_rows = [
        row for row in simulation if row["model"] == "structured_real_gaussian_bottleneck"
    ]
    control_rows = [
        row for row in simulation if row["model"] == "one_stage_real_haar_control"
    ]
    normal_99 = NormalDist().inv_cdf(0.995)
    metadata = {
        "schema_version": 1,
        "seed": args.seed,
        "configuration": {
            "pointer_bits": args.pointer_bits,
            "gravity_bits": args.gravity_bits,
            "k_max": args.k_max,
            "analytic_k_max": args.analytic_k_max,
            "control_trials_per_k": args.control_trials,
            "structured_trials_per_k": args.structured_trials,
            "pgm_enabled": not args.skip_pgm,
        },
        "analytic": {
            "leading_capacity_limit_bits": leading_capacity_limit(
                args.pointer_bits, args.gravity_bits
            ),
            "structured_capacity_limit_bits": structured_capacity_limit(
                args.pointer_bits, args.gravity_bits
            ),
            "structured_crossover_bits": structured_crossover_bits(
                args.pointer_bits, args.gravity_bits
            ),
            "leading_equal_floor_one_bit_shift_applies": (
                args.pointer_bits == args.gravity_bits
            ),
        },
        "validation": {
            "one_stage_max_abs_standardized_residual": max(
                abs(float(row["standardized_residual"])) for row in control_rows
            ),
            "structured_max_abs_standardized_residual_vs_moment_ratio": max(
                abs(float(row["moment_ratio_standardized_residual"]))
                for row in structured_rows
            ),
            "all_pgm_means_respect_rank_bound": all(
                row["pgm_success_mean"] is None
                or float(row["pgm_success_mean"]) <= float(row["rank_success_bound"]) + 1.0e-10
                for row in structured_rows
            ),
            "normal_99_two_sided_multiplier": normal_99,
        },
        "runtime": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "bit_generator": "PCG64DXSM",
        },
        "interpretation": {
            "capacity": "minus log2 of annealed second-Renyi purity",
            "public_seal": "equiprobable codeword recoverability by a POVM",
            "gravity_simulation_status": "structured real-Gaussian large-d surrogate for the Appendix-B contractions",
        },
    }
    (RESULTS_DIR / "run_metadata.json").write_text(
        json.dumps(metadata, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )

    print(json.dumps(metadata["analytic"], indent=2, sort_keys=True))
    print(
        f"Wrote {len(analytic)} analytic rows and {len(simulation)} Monte Carlo rows to {RESULTS_DIR}"
    )


if __name__ == "__main__":
    main()
