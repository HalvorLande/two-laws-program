"""Prospective prediction and delayed-event scoring, without PyTorch."""
from collections import defaultdict
import math

import numpy as np
from scipy.optimize import minimize
from scipy.special import expit

from .study import CFG

DYNAMIC = ("train_loss", "diagnostic", "norm", "gradient", "margin", "fourier")
JOINT = ("step", "age", "transformer", "width", "decay", "alpha") + DYNAMIC + tuple(
    "d_" + key for key in DYNAMIC)
# Signed gain and change are affine transforms of baseline diagnostic features.
COMPONENTS = JOINT + ("rank", "d_rank", "interaction")
MODELS = {"time": ("step", "age"),
          **{key: (key, "d_" + key) for key in DYNAMIC},
          "joint": JOINT, "compression": JOINT + ("C",),
          "rank": JOINT + ("rank",), "components": COMPONENTS,
          "ratio": COMPONENTS + ("ratio",)}


def onset(rows, key, threshold, *, below=False, after=-1, cfg=CFG):
    count = 0
    previous = None
    for row in rows:
        t, v = row["step"], row[key]
        if previous is not None and t != previous + cfg["interval"]:
            raise ValueError("checkpoint order or spacing")
        previous = t
        ok = v is not None and (v <= threshold if below else v >= threshold)
        count = count + 1 if ok and t > after else 0
        if count == cfg["confirm"]:
            return t
    return None


def features(run, rows, cfg=CFG):
    # This generator never receives O. Emit even after an unobserved event.
    past = {}
    fit = None
    streak = 0
    for i, row in enumerate(rows):
        t = row["step"]
        if t != i * cfg["interval"]:
            raise ValueError("unexpected checkpoint")
        streak = streak + 1 if row["train_acc"] >= cfg["fit"] else 0
        if fit is None and streak == cfg["confirm"]:
            fit = t
        old = past.get(t - cfg["lookback"])
        past[t] = row
        if fit is None or old is None or not old["rank"] or not row["rank"]:
            continue
        point = dict(step=t, age=t-fit, transformer=int(run["arch"] == "transformer"),
                     width=run["width"], decay=run["decay"], alpha=run["alpha"],
                     interaction=row["gain"] * row["rank"], ratio=row["ratio"],
                     C=math.log(old["rank"]) - math.log(row["rank"]))
        for key in DYNAMIC + ("rank",):
            point[key] = row[key]
            point["d_" + key] = row[key] - old[key]
        yield point


def label(t, event, cfg=CFG):
    if t + cfg["horizon"] > cfg["steps"] or (event is not None and event <= t):
        return None
    return int(event is not None and event <= t + cfg["horizon"])


def design(rows, keys):
    return np.array([[row[key] for key in keys] for row in rows], dtype=float)


def fit_logit(x, y, ridge):
    mean, std = x.mean(0), x.std(0)
    std[std < 1e-12] = 1
    x = (x - mean) / std

    def objective(theta):
        w = theta[1:]
        logit = theta[0] + np.einsum("ij,j->i", x, w)
        residual = expit(logit) - y
        loss = (np.logaddexp(0, logit) - y * logit).sum() + ridge * (w @ w) / 2
        return loss, np.r_[residual.sum(), np.einsum("ij,i->j", x, residual) + ridge * w]

    if len(np.unique(y)) < 2:
        raise ValueError("need both classes on development runs")
    fit = minimize(objective, np.zeros(x.shape[1]+1), method="L-BFGS-B", jac=True,
                   options={"maxiter": 1000, "ftol": 1e-12})
    if not fit.success:
        raise RuntimeError(fit.message)
    return dict(mean=mean.tolist(), std=std.tolist(), theta=fit.x.tolist())


def develop(dev, dev_events):
    x, y = [], []
    for name, rows in dev.items():
        for row in rows:
            target = label(row["step"], dev_events[name])
            if target is not None:
                x.append(row)
                y.append(target)
    return {model: fit_logit(design(x, keys), np.array(y), CFG["ridge"])
            for model, keys in MODELS.items()}


def predict(models, rows):
    records = [dict(step=p["step"]) for p in rows]
    if rows:
        for name, keys in MODELS.items():
            fit = models[name]
            x = (design(rows, keys) - fit["mean"]) / fit["std"]
            p = expit(fit["theta"][0] + np.einsum("ij,j->i", x, fit["theta"][1:]))
            for row, prob in zip(records, p):
                row[name] = float(prob)
    return records


def score(predictions, events, cfg=CFG):
    """Use windows paired across models. Preserve whole runs in resampling."""
    cells = defaultdict(list)
    by_run = {}
    for name, rows in predictions.items():
        valid = [(r, label(r["step"], events[name], cfg)) for r in rows]
        valid = [(r, y) for r, y in valid if y is not None]
        by_run[name] = dict(n=len(valid), positive=sum(y for r, y in valid))
        if not valid:
            continue
        brier = {m: float(np.mean([(r[m]-y)**2 for r, y in valid])) for m in MODELS}
        by_run[name]["brier"] = brier
        cells[name[0]].append(name)
    if not cells:
        raise ValueError("no eligible evaluation windows")
    by_cell = {c: {m: float(np.mean([by_run[r]["brier"][m] for r in runs]))
                   for m in MODELS} for c, runs in cells.items()}
    overall = {m: float(np.mean([cell[m] for cell in by_cell.values()])) for m in MODELS}
    rng = np.random.default_rng(cfg["bootstrap_seed"])
    n, k = cfg["bootstrap"], len(cells)
    # Each sampled slot has independent inner draws, including duplicate cells.
    indices = rng.integers(k, size=(n, k))
    samples = np.empty((n, k))
    for j, runs in enumerate(cells.values()):
        diffs = [by_run[r]["brier"]["joint"] - by_run[r]["brier"]["compression"]
                 for r in runs]
        mask = indices == j
        samples[mask] = rng.choice(diffs, size=(int(mask.sum()), len(runs))).mean(1)
    interval = np.quantile(samples.mean(1), [.025, .975])
    return dict(runs=by_run, cells=by_cell, brier=overall,
                delta=overall["joint"]-overall["compression"], interval=interval.tolist(),
                ratio_delta=overall["components"]-overall["ratio"])
