"""Fit only on development labels. All probabilities precede test scoring."""
import math

import numpy as np
from scipy.special import expit

from src.forecast import JOINT, design, features, fit_logit, label
from src.pipeline import event_times
from src.study import CFG
from .design import RANKS, runs

REDUCED = tuple(k for k in JOINT if k.removeprefix("d_") not in ("norm", "gradient", "fourier"))
MODELS = {
    "joint": JOINT,
    **{k: JOINT + ("C_"+k,) for k in RANKS},
    "diagnostic": ("diagnostic", "d_diagnostic"),
    "reduced": REDUCED,
    "reduced_functional": REDUCED + ("C_functional",)
}


def points(spec, trace):
    """Hold the scoring sample constant across all rank variants."""
    for point in features(spec, trace):
        t = point["step"]
        before, now = (trace[s // CFG["interval"]] for s in (t-CFG["lookback"], t))
        if all(before[k] and now[k] for k in RANKS):
            for k in RANKS:
                point["C_"+k] = math.log(before[k])-math.log(now[k])
            yield point


def forecast(traces, development):
    events = event_times(development)
    rows, y = [], []
    for spec in runs("dev"):
        name = spec["run"]
        for point in points(spec, traces[name]):
            target = label(point["step"], events[name])
            if target is not None:
                rows.append(point)
                y.append(target)
    models = {k: fit_logit(design(rows, keys), np.array(y), CFG["ridge"])
              for k, keys in MODELS.items()}
    predictions = {}
    for spec in runs("test"):
        name = spec["run"]
        inputs = list(points(spec, traces[name]))
        records = [dict(step=p["step"]) for p in inputs]
        if inputs:
            for k, keys in MODELS.items():
                m = models[k]
                x = (design(inputs, keys)-m["mean"])/m["std"]
                prob = expit(m["theta"][0]+np.einsum("ij,j->i", x, m["theta"][1:]))
                for record, p in zip(records, prob):
                    record[k] = float(p)
        predictions[name] = records
    return models, predictions
