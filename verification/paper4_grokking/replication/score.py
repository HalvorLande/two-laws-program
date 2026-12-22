"""Paired setting and seed estimates without treating windows as independent."""
from collections import Counter, defaultdict
from statistics import mean

import numpy as np

from src.forecast import label, onset
from src.pipeline import event_times
from src.study import CFG
from .design import ARCH, panel


def run_scores(rows, trace, event):
    fit = onset(trace, "train_acc", CFG["fit"])
    kind = ("no fit" if fit is None else "censored" if event is None else
            "delayed" if event-fit >= CFG["delay"] else "early")
    valid = [(p, label(p["step"], event)) for p in rows]
    valid = [(p, y) for p, y in valid if y is not None]
    result = dict(fit=fit, event=event, kind=kind, n=len(valid),
                  positive=sum(y for p, y in valid))
    if not valid:
        return result
    for k in ("loss", "plus_rank"):
        result[k] = mean((p[k]-y)**2 for p, y in valid)
        result[k+"_wins"] = sum((p[k] >= .5) == bool(y)
                                for p, y in valid if (p["loss"] >= .5) != (p["plus_rank"] >= .5))
    result["gain"] = result["loss"]-result["plus_rank"]
    return result


def aggregate(rows):
    return {k: mean(r[k] for r in rows) for k in ("loss", "plus_rank", "gain")}


def bootstrap(groups):
    """Each row is [MLP gain, transformer gain] for one complete pair."""
    rng = np.random.default_rng(CFG["bootstrap_seed"])
    n, k = CFG["bootstrap"], len(groups)
    draw = rng.integers(k, size=(n, k))
    samples = np.empty((n, k, 2))
    for j, rows in enumerate(groups):
        mask = draw == j
        selected = rng.integers(len(rows), size=(int(mask.sum()), len(rows)))
        samples[mask] = np.asarray(rows)[selected].mean(1)
    mlp, transformer = samples.mean(1).T
    return {key: np.quantile(v, [.025, .975]).tolist() for key, v in
            dict(mlp=mlp, transformer=transformer, pooled=(mlp+transformer)/2,
                 contrast=transformer-mlp).items()}


def setting_means(groups):
    summary = {arch: aggregate([g[arch] for g in groups]) for arch in ARCH}
    summary["pooled"] = aggregate(list(summary.values()))
    summary["contrast"] = summary["transformer"]["gain"]-summary["mlp"]["gain"]
    return summary


def score(traces, predictions, outcomes):
    specs = list(panel())
    if not (set(traces) == set(predictions) == set(outcomes) == {s["run"] for s in specs}):
        raise ValueError("incomplete panel")
    events = event_times(outcomes)
    details, counts = {}, {}
    paired = defaultdict(lambda: defaultdict(dict))
    all_usable = {arch: defaultdict(list) for arch in ARCH}
    for spec in specs:
        n, arch, cell = spec["run"], spec["arch"], spec["cell"]
        row = run_scores(predictions[n], traces[n], events[n])
        details[n] = row
        if row["n"]:
            paired[cell][spec["seed"]][arch] = row
            all_usable[arch][cell].append(row)
    matched, gains, used = {}, [], []
    for cell, by_seed in paired.items():
        pairs = [p for p in by_seed.values() if set(p) == set(ARCH)]
        if not pairs:
            continue
        matched[cell] = setting_means(pairs)
        matched[cell]["pairs"] = len(pairs)
        gains.append([[p[a]["gain"] for a in ARCH] for p in pairs])
        used.extend(r for p in pairs for r in p.values())
    if not matched:
        raise ValueError("no complete scorable pair")
    overall = setting_means(list(matched.values()))
    ci = bootstrap(gains)
    lo, hi = ci["pooled"]
    decision = ("supported" if lo > CFG["delta"] else
                "below benchmark" if hi < CFG["delta"] else "unresolved")
    omit = {c: mean(x["pooled"]["gain"] for k, x in matched.items() if k != c)
            for c in matched if len(matched) > 1}
    sensitivity = {}
    for arch, cells in all_usable.items():
        groups = {c: aggregate(rows) for c, rows in cells.items()}
        sensitivity[arch] = dict(overall=aggregate(list(groups.values())), cells=groups)
        rows = [details[s["run"]] for s in specs if s["arch"] == arch]
        counts[arch] = dict(Counter(r["kind"] for r in rows),
                            scored=sum(r["n"] > 0 for r in rows),
                            windows=sum(r["n"] for r in rows))
    totals = {k: sum(r[k] for r in used)
              for k in ("n", "positive", "loss_wins", "plus_rank_wins")}
    return dict(overall=overall, intervals=ci, decision=decision, matched=matched,
                pairs=len(used)//2, counts=counts, windows=totals, omit=omit,
                all_usable=sensitivity, runs=details)
