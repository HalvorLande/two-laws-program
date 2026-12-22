"""Paired forecast comparisons with whole runs nested in whole settings."""
from collections import Counter, defaultdict
from statistics import mean

import numpy as np

from src.forecast import label, onset
from src.pipeline import event_times
from src.study import CFG
from .design import runs
from .forecast import MODELS


def interval(groups):
    rng = np.random.default_rng(CFG["bootstrap_seed"])
    n, k = CFG["bootstrap"], len(groups)
    draw = rng.integers(k, size=(n, k))
    means = np.empty((n, k))
    for j, values in enumerate(groups):
        mask = draw == j
        means[mask] = rng.choice(values, size=(int(mask.sum()), len(values))).mean(1)
    return np.quantile(means.mean(1), [.025, .975]).tolist()


def average(records):
    return {k: mean(r[k] for r in records) for k in MODELS}


def score(traces, predictions, outcomes):
    events = event_times(outcomes)
    groups, details, arch = defaultdict(list), {}, {}
    for spec in runs("test"):
        n, cell = spec["run"], spec["cell"]
        arch[cell] = spec["arch"]
        fit = onset(traces[n], "train_acc", CFG["fit"])
        event = events[n]
        kind = ("no fit" if fit is None else "censored" if event is None else
                "delayed" if event-fit >= CFG["delay"] else "early")
        valid = [(r, label(r["step"], event)) for r in predictions[n]]
        valid = [(r, y) for r, y in valid if y is not None]
        details[n] = dict(fit=fit, event=event, kind=kind, windows=len(valid),
                          positives=sum(y for r, y in valid))
        if valid:
            losses = {k: mean((r[k]-y)**2 for r, y in valid) for k in MODELS}
            details[n]["loss"] = losses
            groups[cell].append(losses)
    cells = {c: average(g) for c, g in groups.items()}
    overall = average(cells.values())
    delta = overall["joint"] - overall["functional"]
    ci = interval([[r["joint"]-r["functional"] for r in g] for g in groups.values()])
    decision = ("supported" if ci[0] > CFG["delta"] else
                "below benchmark" if ci[1] < CFG["delta"] else "unresolved")
    loo = {c: mean(row["joint"]-row["functional"] for k, row in cells.items() if k != c)
           for c in cells if len(cells) > 1}
    by_arch = {a: average([v for c, v in cells.items() if arch[c] == a])
               for a in sorted({arch[c] for c in cells})}
    return dict(runs=details, cells=cells, overall=overall, by_arch=by_arch,
                delta=delta, interval=ci, decision=decision, leave_out=loo,
                counts=dict(Counter(r["kind"] for r in details.values())),
                scored_runs=sum("loss" in r for r in details.values()),
                windows=sum(r["windows"] for r in details.values()),
                positives=sum(r["positives"] for r in details.values()))
