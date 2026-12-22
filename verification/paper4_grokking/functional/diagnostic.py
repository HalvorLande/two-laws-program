"""Post hoc only. Does output rank add anything to diagnostic loss and its change?"""
import argparse
from pathlib import Path
from statistics import mean

import numpy as np
from scipy.special import expit

from src.forecast import design, fit_logit, label
from src.pipeline import event_times, read, unpack
from src.study import CFG, save
from .design import runs
from .forecast import MODELS, points
from .pipeline import check_freeze
from .score import interval


def compare(folder):
    check_freeze(folder)
    traces = unpack(folder/"features.gz")
    events = event_times(read(folder/"dev.json"))
    inputs, y = [], []
    for spec in runs("dev"):
        name = spec["run"]
        for p in points(spec, traces[name]):
            target = label(p["step"], events[name])
            if target is not None:
                inputs.append(p)
                y.append(target)
    keys = MODELS["diagnostic"] + ("C_functional",)
    fit = fit_logit(design(inputs, keys), np.array(y), CFG["ridge"])
    test = event_times(read(folder/"test.json"))
    original = unpack(folder/"predictions.gz")
    groups = {}
    for spec in runs("test"):
        name = spec["run"]
        rows = list(points(spec, traces[name]))
        if not rows:
            continue
        x = (design(rows, keys) - fit["mean"])/fit["std"]
        prediction = expit(fit["theta"][0]+np.einsum("ij,j->i", x, fit["theta"][1:]))
        pairs = []
        for p, a, b in zip(rows, original[name], prediction, strict=True):
            if a["step"] != p["step"]:
                raise ValueError("mismatched windows")
            target = label(p["step"], test[name])
            if target is not None:
                pairs.append(((a["diagnostic"]-target)**2, (float(b)-target)**2))
        if pairs:
            groups.setdefault(spec["cell"], []).append([mean(v) for v in zip(*pairs)])
    cells = {k: [mean(v) for v in zip(*rows)] for k, rows in groups.items()}
    baseline, augmented = [mean(v) for v in zip(*cells.values())]
    return dict(diagnostic=baseline, augmented=augmented, delta=baseline-augmented,
                interval=interval([[a-b for a,b in rows] for rows in groups.values()]),
                cells=cells, rank_coefficient=fit["theta"][-1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    result = compare(args.folder)
    save(args.folder/"posthoc.json", result)
    print(result)
