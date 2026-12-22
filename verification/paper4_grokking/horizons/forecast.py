"""One risk set for all four horizons and both feature sets."""
import math

import numpy as np
from scipy.special import expit

from src.forecast import design, fit_logit
from src.pipeline import event_times
from src.study import CFG
from .design import HORIZONS, LAST, runs

KEYS = {"loss": ("loss", "change"), "plus_rank": ("loss", "change", "compression")}


def origins(trace):
    past = {}
    streak = 0
    fitted = False
    for i, row in enumerate(trace):
        t = row["step"]
        if t != i * CFG["interval"]:
            raise ValueError("missing or misordered observation")
        if t > LAST:
            break
        streak = streak + 1 if row["train_acc"] >= CFG["fit"] else 0
        fitted = fitted or streak >= CFG["confirm"]
        past[t] = row
        old = past.get(t-CFG["lookback"])
        if fitted and old is not None and old["rank"] and row["rank"]:
            yield dict(step=t, loss=row["loss"], change=row["loss"]-old["loss"],
                       compression=math.log(old["rank"])-math.log(row["rank"]))


def eligible(step, event):
    return step <= LAST and (event is None or step < event)


def targets(step, event):
    if not eligible(step, event):
        raise ValueError("unscorable window")
    return [int(event is not None and event <= step+h) for h in HORIZONS]


def fit(traces, dev_outcomes):
    names = {s["run"] for s in runs("dev")}
    if set(dev_outcomes) != names or set(traces) != names:
        raise ValueError("training accepts only the full development set")
    events = event_times(dev_outcomes)
    rows, y = [], []
    for name in sorted(names):
        for p in origins(traces[name]):
            if eligible(p["step"], events[name]):
                rows.append(p)
                y.append(targets(p["step"], events[name]))
    labels = np.asarray(y).T
    models = {}
    for k, keys in KEYS.items():
        x = design(rows, keys)
        models[k] = [fit_logit(x, col, CFG["ridge"]) for col in labels]
    return dict(models=models, n=len(rows), positives=labels.sum(1).tolist(),
                horizons=list(HORIZONS))


def predict(packet, trace):
    rows = list(origins(trace))
    if not rows:
        return []
    output = [dict(step=p["step"]) for p in rows]
    for k, keys in KEYS.items():
        x = design(rows, keys)
        probs = []
        for model in packet["models"][k]:
            z = (x-model["mean"])/model["std"]
            probs.append(expit(model["theta"][0]+np.einsum("ij,j->i", z, model["theta"][1:])))
        for p, values in zip(output, np.asarray(probs).T, strict=True):
            p[k] = values.tolist()
    return output
