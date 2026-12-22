"""Constant-forecast scores, and whether rank adds to loss plus elapsed time.

The early-window subset uses unseen accuracy and was chosen after scoring.
"""
import numpy as np
from scipy.special import expit

import functional.design as functional_design
from src.forecast import fit_logit
from src.study import CFG
from .common import crossing, fitted, load, panels

SETS = {"loss": [0, 1], "loss+rank": [0, 1, 4], "loss+time": [0, 1, 2, 3],
        "loss+time+rank": [0, 1, 2, 3, 4]}
ARCH = {s["run"]: s["arch"] for fold in ("dev", "test") for s in functional_design.runs(fold)}


def windows(traces, outcomes, loss, rank, horizon, last, early):
    """Yield (run, features, target) with full follow-up, before the event."""
    for run, rows in traces.items():
        if run not in outcomes:
            continue
        at, fit, event = {r["step"]: r for r in rows}, fitted(rows), crossing(outcomes[run])
        if fit is None:
            continue
        accuracy = {r["step"]: r["accuracy"] for r in outcomes[run]}
        for s in at:
            if s < max(fit, 500) or s+horizon > last or (event is not None and s >= event):
                continue
            now, old = at[s], at[s-500]
            if not (now.get(rank) and old.get(rank)):
                continue
            if early and any(a >= .02 for t, a in accuracy.items() if t <= s):
                continue
            x = [now[loss], now[loss]-old[loss], s/1000, (s-fit)/1000,
                 np.log(old[rank]/now[rank])]
            yield run, x, float(event is not None and event <= s+horizon)


def constant(name, predictions, outcomes, follow):
    """Brier score of always forecasting the average rate, weighted as in the studies."""
    cells = {}
    for run, rows in predictions.items():
        event, last = crossing(outcomes[run]), outcomes[run][-1]["step"]
        y = [event is not None and event <= r["step"]+1000 for r in rows
             if r["step"]+follow <= last and (event is None or r["step"] < event)]
        if y:
            cells.setdefault(run.split("-")[0] if "-" in run else run[0], []).append(np.mean(y))
    rate = np.mean([np.mean(v) for v in cells.values()])
    print(f"{name}: average rate {rate:.3f}, constant forecast scores {rate*(1-rate):.4f}")


if __name__ == "__main__":
    for name, folder, file, follow in (("pilot", "results", "predictions.json", 1000),
                                       ("functional", "functional/results", "predictions.gz", 1000),
                                       ("replication", "replication/results", "predictions.gz", 1000),
                                       ("horizons", "horizons/results", "predictions.gz", 3000)):
        out = "test.json" if name in ("pilot", "functional") else "outcomes.json"
        constant(name, load(f"{folder}/{file}"), load(f"{folder}/{out}"), follow)
    rng, data = np.random.default_rng(2), panels()
    for horizon in (2000, 3000):
        rows = list(windows(data["horizons"][0], load("horizons/results/dev.json"),
                            "loss", "rank", horizon, 8000, False))
        x, y = np.array([r[1] for r in rows]), np.array([r[2] for r in rows])
        models = {k: fit_logit(x[:, c], y, CFG["ridge"]) for k, c in SETS.items()}
        for name, (traces, outcomes, loss, rank, last) in data.items():
            test = list(windows(traces, outcomes, loss, rank, horizon, last, True))
            for arch in ("mlp", "transformer"):
                runs = {}
                for run, x, y in test:
                    if (ARCH.get(run) or run.split("-")[-1]) == arch:
                        runs.setdefault(run, []).append([
                            (expit(m["theta"][0]+((np.array(x)[SETS[k]]-m["mean"])/m["std"])
                                   @ np.array(m["theta"][1:]))-y)**2 for k, m in models.items()])
                cells = {}
                for run, v in runs.items():
                    cells.setdefault(run.split("-")[0], []).append(np.mean(v, 0))
                groups = [np.array(v) for v in cells.values()]
                score = np.mean([g.mean(0) for g in groups], 0)
                gains = [g[:, 2]-g[:, 3] for g in groups]
                boot = [np.mean([rng.choice(gains[i], len(gains[i])).mean()
                                 for i in rng.integers(len(gains), size=len(gains))])
                        for _ in range(3000)]
                low, high = np.quantile(boot, [.025, .975])
                print(f"{horizon} updates, {name}, {arch}: "
                      + ", ".join(f"{k} {v:.4f}" for k, v in zip(SETS, score, strict=True))
                      + f"; rank gain over loss+time {score[2]-score[3]:+.4f} [{low:+.4f}, {high:+.4f}]")
