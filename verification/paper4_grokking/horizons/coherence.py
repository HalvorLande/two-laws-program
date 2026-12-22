"""Post hoc sensitivity to fitting nested events with separate forecasters."""
import argparse
from pathlib import Path

import numpy as np
from scipy.optimize import isotonic_regression

from src.pipeline import read, unpack
from src.study import save
from .forecast import KEYS
from .pipeline import check_freeze
from .score import score


def project(values):
    """Closest nondecreasing probabilities in equal-weight squared distance."""
    if all(a <= b for a, b in zip(values, values[1:])):
        return list(values)
    return isotonic_regression(values).x.tolist()


def reconcile(predictions):
    # A forecast sees only its own four probabilities, never any outcomes.
    return {name: [dict(step=p["step"], **{k: project(p[k]) for k in KEYS}) for p in rows]
            for name, rows in predictions.items()}


def audit(folder):
    check_freeze(folder)
    original = unpack(folder/"predictions.gz")
    adjusted = reconcile(original)
    full = unpack(folder/"features.gz")
    traces = {k: full[k] for k in original}
    result = score(traces, adjusted, read(folder/"outcomes.json"))
    diagnostic = {}
    for model in KEYS:
        violations = []
        for name, rows in original.items():
            for row in rows[:result["runs"][name]["n"]]:
                p = row[model]
                gap = float(np.max(np.maximum.accumulate(p)-p))
                violations.append((gap, name, row["step"]))
        counts = {str(t): dict(windows=sum(g > t for g, _, _ in violations),
                               runs=len({k for g, k, _ in violations if g > t}))
                  for t in (.01, .05, .1, .5)}
        gap, name, step = max(violations)
        diagnostic[model] = dict(counts=counts, max_gap=gap, run=name, step=step)
    return dict(diagnostic=diagnostic, windows=result["windows"],
                loss=result["main"]["loss"], plus_rank=result["main"]["plus_rank"],
                benefit=result["main"]["benefit"], alerts=result["alerts"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    out = audit(args.folder)
    save(args.folder/"coherence.json", out)
    print({k: v for k, v in out.items() if k != "alerts"})
