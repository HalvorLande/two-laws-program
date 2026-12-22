"""Replay the measurement audit, including the isolated effect on the forecast."""
import argparse
import math
from collections import defaultdict
from pathlib import Path
from statistics import mean, median

import numpy as np
from scipy.special import expit

from src.forecast import MODELS, design, features, fit_logit, label, onset
from src.pipeline import event_times, read, unpack, verify
from src.study import CFG, ROOT, cells, save

PILOT = ROOT / "results"
NAMES = ("raw", "rescaled", "standardized", "weighted", "contribution")
KEYS = MODELS["compression"]


def rank(row, name):
    if name == "rescaled":
        return row["transformed"]["raw"]
    return row["original"][name]


def changes(before, after):
    return {k: math.log(rank(before, k)) - math.log(rank(after, k)) for k in NAMES}


def flipped(c):
    a, b = c["raw"], c["rescaled"]
    return min(abs(a), abs(b)) > 1e-10 and a*b < 0


def counts(rows):
    return dict(n=len(rows), reversals=sum(flipped(c) for c in rows),
                falls_to_rises=sum(flipped(c) and c["raw"] > 0 for c in rows),
                median_abs_change=median(abs(c["raw"]-c["rescaled"]) for c in rows))


def aggregate(errors):
    groups = defaultdict(list)
    for run, losses in errors.items():
        if losses:
            groups[run[0]].append(mean(losses))
    per_cell = {k: mean(v) for k, v in groups.items()}
    return dict(overall=mean(per_cell.values()), cells=per_cell,
                without_L=mean(v for k, v in per_cell.items() if k != "L"))


def probabilities(model, points):
    x = (design(points, KEYS) - model["mean"]) / model["std"]
    return expit(model["theta"][0] + np.einsum("ij,j->i", x, model["theta"][1:]))


def timing(rows, base):
    fit = onset(base, "train_acc", CFG["fit"])
    if fit is None:
        return None
    dates = {}
    for k in NAMES[:2]:
        seq = [dict(step=r["step"], value=rank(r, k)) for r in rows]
        ref = seq[fit // CFG["interval"]]["value"]
        dates[k] = onset(seq, "value", ref*(1-CFG["drop"]), below=True, after=fit)
    return dates


def report(traces):
    verify(PILOT)
    base = unpack(PILOT/"features.json.gz")
    original = read(PILOT/"predictions.json")
    model = read(PILOT/"models.json")["compression"]
    if set(traces) != set(base):
        raise ValueError("run set mismatch")
    all_windows, controls, shifts = {}, {}, {}
    max_error = {k: 0. for k in NAMES[2:]}
    lag = CFG["lookback"] // CFG["interval"]
    for run, rows in traces.items():
        if [r["step"] for r in rows] != [r["step"] for r in base[run]]:
            raise ValueError("checkpoint mismatch")
        for row, old in zip(rows, base[run]):
            if abs(rank(row, "raw") - old["rank"]) > 1e-9:
                raise ValueError("rank mismatch")
            for k in max_error:
                error = abs(row["original"][k] - row["transformed"][k])
                max_error[k] = max(max_error[k], error)
        fixed = rows[1000 // CFG["interval"]]
        controls[run] = math.log(rank(fixed, "raw") / rank(fixed, "rescaled"))
        all_windows[run] = {row["step"]: changes(rows[i-lag], row)
                            for i, row in enumerate(rows) if i >= lag}
    if max(max_error.values()) > 1e-9:
        raise ValueError("invariance check failed")

    # Preserve every original feature except the trailing log rank decrease.
    def points(fold, name):
        by_run = {}
        for spec in cells(fold):
            run = spec["run"]
            by_run[run] = [dict(p, C=all_windows[run][p["step"]][name])
                           for p in features(spec, base[run])]
        return by_run

    dev_events = event_times(read(PILOT/"dev.json"))
    forecasts = {}
    for k in NAMES:
        training, y = [], []
        for run, rows in points("dev", k).items():
            for row in rows:
                target = label(row["step"], dev_events[run])
                if target is not None:
                    training.append(row)
                    y.append(target)
        fit = fit_logit(design(training, KEYS), np.array(y), CFG["ridge"])
        forecasts[k] = {}
        if k in NAMES[:2]:
            forecasts["frozen_"+k] = {}
        for run, rows in points("test", k).items():
            if [p["step"] for p in rows] != [p["step"] for p in original[run]]:
                raise ValueError("forecast windows changed")
            forecasts[k][run] = probabilities(fit, rows) if rows else []
            if k in NAMES[:2]:
                forecasts["frozen_"+k][run] = probabilities(model, rows) if rows else []

    events = event_times(read(PILOT/"test.json"))
    errors = {k: defaultdict(list) for k in ("joint", *forecasts)}
    eligible, crossings = {}, 0
    for run, rows in original.items():
        for i, row in enumerate(rows):
            step = row["step"]
            pred = {k: float(v[run][i]) for k, v in forecasts.items()}
            if abs(row["compression"] - pred["frozen_raw"]) > 1e-8:
                raise ValueError("frozen forecast mismatch")
            target = label(step, events[run])
            if target is None:
                continue
            pred["joint"] = row["joint"]
            for k, value in pred.items():
                errors[k][run].append((value-target)**2)
            a, b = pred["frozen_raw"], pred["frozen_rescaled"]
            eligible[run, step] = all_windows[run][step]
            shifts[run, step] = (a, b)
            crossings += int((a >= .5) != (b >= .5))

    groups = {"mlp": "ABCDHIJK", "transformer": "EFGLMN", "both": "ABCDEFGHIJKLMN"}
    summary = {}
    for arch, keys in groups.items():
        names = [n for n in traces if n[0] in keys]
        static = [controls[n] for n in names]
        valid = [v for (n, t), v in eligible.items() if n in names]
        summary[arch] = dict(runs=len(names), control_median_log=median(static),
            control_median_drop=median(1-math.exp(-x) for x in static),
            control_min_log=min(static), control_max_log=max(static),
            all=counts([v for n in names for v in all_windows[n].values()]),
            eligible=counts(valid),
            runs_with_reversal=sum(any(map(flipped, all_windows[n].values())) for n in names),
            eligible_runs_with_reversal=len({n for (n, t), v in eligible.items()
                                             if n in names and flipped(v)}))

    def example(key):
        return dict(run=key[0], step=key[1], C=eligible[key], probabilities=shifts[key])

    distances = {key: abs(a-b) for key, (a, b) in shifts.items()}
    dates = {n: timing(rows, base[n]) for n, rows in traces.items()}
    pilot_timing = read(PILOT/"summary.json")["timing"]
    if any((d and d["raw"]) != pilot_timing[n]["comp"] for n, d in dates.items()):
        raise ValueError("original compression onset mismatch")
    sensitivity = {}
    for eps in (.001, .005, .01, .02):
        subset = [c for c in eligible.values() if min(abs(c[k]) for k in NAMES[:2]) > eps]
        sensitivity[str(eps)] = dict(n=len(subset), reversals=sum(map(flipped, subset)))
    return dict(summary=summary, max_rank_error=max_error, timing=dates,
                sensitivity=sensitivity,
                scores={k: aggregate(e) for k, e in errors.items()},
                crossings=crossings, median_probability_change=median(distances.values()),
                max_probability_change=example(max(distances, key=distances.get)),
                strongest_reversal=example(max((k for k, c in eligible.items() if flipped(c)),
                    key=lambda k: min(abs(eligible[k][v]) for v in NAMES[:2])))
                    if any(map(flipped, eligible.values())) else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("traces", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    save(args.output, report(unpack(args.traces)))
