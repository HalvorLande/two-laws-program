"""Common-origin Brier scores, paired inference and first-alert timing."""
from collections import Counter, defaultdict
from statistics import median

import numpy as np

from src.forecast import onset
from src.pipeline import event_times
from src.study import CFG
from .design import ARCH, END, HORIZONS, runs
from .forecast import KEYS, eligible, origins, targets

METRICS = [str(h) for h in HORIZONS]+["long", "long_minus_short"]


def run_detail(trace, predictions, event):
    times = [p["step"] for p in origins(trace)]
    if [p["step"] for p in predictions] != times:
        raise ValueError("prediction origins do not match training history")
    fit = onset(trace, "train_acc", CFG["fit"])
    kind = ("no fit" if fit is None else "censored" if event is None else
            "delayed" if event-fit >= CFG["delay"] else "early")
    rows = [p for p in predictions if eligible(p["step"], event)]
    result = dict(fit=fit, event=event, kind=kind, n=len(rows))
    if not rows:
        return result
    y = np.array([targets(p["step"], event) for p in rows])
    result["positive"] = y.sum(0).tolist()
    result["alerts"] = {}
    for key in KEYS:
        probs = np.asarray([p[key] for p in rows])
        if probs.shape != y.shape or not ((probs >= 0) & (probs <= 1)).all():
            raise ValueError("invalid probabilities")
        result[key] = ((probs-y)**2).mean(0).tolist()
        alerts = []
        for j, column in enumerate(probs.T):
            hits = np.flatnonzero(column >= .5)
            if not len(hits):
                alerts.append(dict(status="none"))
                continue
            i = int(hits[0])
            t = rows[i]["step"]
            alerts.append(dict(step=t, status="hit" if y[i,j] else "false",
                               lead=None if event is None else event-t))
        result["alerts"][key] = alerts
    return result


def measures(gains):
    long = gains[..., 2:].mean(-1)
    difference = long-gains[..., :2].mean(-1)
    return np.concatenate([gains, long[..., None], difference[..., None]], axis=-1)


def bootstrap(groups):
    """Resample the same settings and seeds for all six paired statistics."""
    rng = np.random.default_rng(CFG["bootstrap_seed"])
    n, k = CFG["bootstrap"], len(groups)
    draw = rng.integers(k, size=(n, k))
    effects = np.empty((n, k, len(HORIZONS)))
    for j, seeds in enumerate(groups.values()):
        # Each seed contains one or two scorable runs. Preserve their counts.
        sizes = np.array([len(pair) for pair in seeds.values()])
        totals = np.array([np.sum(pair, axis=0) for pair in seeds.values()])
        mask = draw == j
        ids = rng.integers(len(sizes), size=(int(mask.sum()), len(sizes)))
        effects[mask] = totals[ids].sum(1) / sizes[ids].sum(1)[:, None]
    samples = measures(effects.mean(1))
    tail = .025/len(METRICS)
    bounds = np.quantile(samples, [tail, 1-tail], axis=0).T
    return dict(zip(METRICS, bounds.tolist(), strict=True))


def aggregate(rows):
    estimates = {key: np.mean([r[key] for r in rows], axis=0) for key in KEYS}
    gain = estimates["loss"] - estimates["plus_rank"]
    return dict(loss=estimates["loss"].tolist(), plus_rank=estimates["plus_rank"].tolist(),
                benefit=dict(zip(METRICS, measures(gain).tolist(), strict=True)))


def stratified(rows):
    groups = defaultdict(list)
    for r in rows:
        groups[r["cell"]].append(r)
    by_cell = {c: dict(n=len(rs), **aggregate(rs)) for c, rs in groups.items()}
    return dict(n=len(rows), cells=by_cell, **aggregate(list(by_cell.values()))) if rows else None


def alert_summary(rows):
    summary = {}
    for i, h in enumerate(HORIZONS):
        pairs = [(r["alerts"]["loss"][i], r["alerts"]["plus_rank"][i]) for r in rows]
        # Positive difference means the rank forecast warned earlier.
        diffs = [b["lead"]-a["lead"] for a, b in pairs if a["status"] == b["status"] == "hit"]
        details = {key: dict(Counter(pair[j]["status"] for pair in pairs))
                   for j, key in enumerate(KEYS)}
        details.update(both=len(diffs), earlier=sum(d > 0 for d in diffs),
                       later=sum(d < 0 for d in diffs), tied=diffs.count(0),
                       median_difference=median(diffs) if diffs else None)
        summary[str(h)] = details
    return summary


def score(traces, predictions, outcomes):
    specs = list(runs("test"))
    if not (set(traces) == set(predictions) == set(outcomes) == {s["run"] for s in specs}):
        raise ValueError("incomplete evaluation")
    expected = list(range(0, END+1, CFG["interval"]))
    for trace in [*traces.values(), *outcomes.values()]:
        if [r["step"] for r in trace] != expected:
            raise ValueError("incomplete follow-up")
    events = event_times(outcomes)
    details = {}
    for s in specs:
        name = s["run"]
        details[name] = dict(cell=s["cell"], seed=s["seed"], arch=s["arch"],
                             **run_detail(traces[name], predictions[name], events[name]))
    valid = [r for r in details.values() if r["n"]]
    if not valid:
        raise ValueError("no eligible forecast origins")
    groups = defaultdict(lambda: defaultdict(list))
    for r in valid:
        groups[r["cell"]][r["seed"]].append(np.subtract(r["loss"], r["plus_rank"]))
    main = stratified(valid)
    ci = bootstrap(groups)
    checks = {"long": CFG["delta"], "long_minus_short": 0}
    decision = ("supported" if all(ci[k][0] > v for k, v in checks.items()) else
                "against" if any(ci[k][1] < v for k, v in checks.items()) else "unresolved")
    complete = [r for r in valid if len(groups[r["cell"]][r["seed"]]) == len(ARCH)]
    omit = {c: aggregate([v for k, v in main["cells"].items() if k != c])["benefit"]
            for c in groups if len(groups) > 1}
    return dict(main=main, intervals=ci, decision=decision, runs=details,
                windows=sum(r["n"] for r in valid),
                positives=np.sum([r["positive"] for r in valid], axis=0).tolist(),
                kinds=dict(Counter(r["kind"] for r in details.values())),
                architectures={k: stratified([r for r in valid if r["arch"] == k]) for k in ARCH},
                complete=stratified(complete), omit=omit, alerts=alert_summary(valid))
