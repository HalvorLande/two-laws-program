"""Recover both forecasts from the previous development panel alone."""
import numpy as np
from scipy.special import expit

from functional.design import runs
from functional.forecast import MODELS, points
from functional.pipeline import check_freeze
from src.forecast import design, fit_logit, label
from src.pipeline import event_times, read, unpack
from src.study import CFG, ROOT

PREVIOUS = ROOT/"functional/results"
KEYS = {"loss": MODELS["diagnostic"], "plus_rank": MODELS["diagnostic"] + ("C_functional",)}


def recover():
    check_freeze(PREVIOUS)
    dev = event_times(read(PREVIOUS/"dev.json"))
    traces = unpack(PREVIOUS/"features.gz")
    inputs, y = [], []
    for spec in runs("dev"):
        name = spec["run"]
        for p in points(spec, traces[name]):
            target = label(p["step"], dev[name])
            if target is not None:
                inputs.append(p)
                y.append(target)
    models = {k: fit_logit(design(inputs, keys), np.array(y), CFG["ridge"])
              for k, keys in KEYS.items()}
    previous = read(PREVIOUS/"models.json")["diagnostic"]
    for key in ("mean", "std", "theta"):
        np.testing.assert_allclose(models["loss"][key], previous[key], atol=1e-6)
    models["loss"] = previous
    coefficient = read(PREVIOUS/"posthoc.json")["rank_coefficient"]
    np.testing.assert_allclose(models["plus_rank"]["theta"][-1], coefficient, atol=1e-6)
    return models


def predict(models, spec, trace):
    inputs = list(points(spec, trace))
    if not inputs:
        return []
    records = [dict(step=p["step"]) for p in inputs]
    for k, keys in KEYS.items():
        m = models[k]
        x = (design(inputs, keys)-m["mean"])/m["std"]
        prob = expit(m["theta"][0]+np.einsum("ij,j->i", x, m["theta"][1:]))
        for row, probability in zip(records, prob, strict=True):
            row[k] = float(probability)
    return records
