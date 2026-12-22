"""Retrospective pilot checks and controlled hidden-unit removal."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from statistics import mean

import torch

from src.data import labels
from src.forecast import onset
from src.model import Addition, P
from src.probes import accuracy
from src.study import CFG as PILOT, ROOT, RUNS, cells

from .metrics import ranks
from .rules import CFG, CONFIG, deterministic, digest, save_new

PLAN = CFG["surgery"]


def masks(h, weight, y, seed):
    """Selection is entirely on diagnostic probe-fit examples."""
    n = h.size(1)
    k = round(n * PLAN["fraction"])
    centered = h - h.mean(0)
    energy = centered.square().sum(0)
    alignment = (centered * (weight[y] - weight.mean(0))).mean(0)
    target = alignment.topk(k).indices
    g = torch.Generator().manual_seed(seed)
    random = torch.rand(PLAN["draws"], n, generator=g).topk(k, dim=1).indices
    target_energy = energy[target].sum()
    errors = (energy[random].sum(1) / target_energy - 1).abs()
    take = errors.topk(PLAN["matched"], largest=False).indices
    return target, random[take], errors[take]


def remove_and_restore(head, h, center, target, controls, y):
    logits = head(h)
    intact = accuracy(logits, y)
    saved = h[:, target].clone()
    h[:, target] = center[target]
    removed = accuracy(head(h), y)
    h[:, target] = saved
    restored = head(h)
    if not torch.equal(logits, restored):
        raise ValueError("restored logits differ")
    scores = []
    for subset in controls:
        copy = h.clone()
        copy[:, subset] = center[subset]
        scores.append(accuracy(head(copy), y))
    return dict(intact=intact, removed=removed, restored=accuracy(restored, y),
                controls=scores, excess=mean(scores) - removed)


def surgery(model, data, step, seed):
    fit = data["fit"]
    h = model.hidden(fit)
    target, controls, errors = masks(h, model.head.weight, labels(fit), seed)
    center = h.mean(0)
    result = dict(step=step, seed=seed, units=target.tolist(),
                  errors=errors.tolist(), matched=bool(errors.max() <= PLAN["tolerance"]))
    for key in ("train", "outcome"):
        x = data[key]
        result[key] = remove_and_restore(model.head, model.hidden(x), center, target,
                                         controls, labels(x))
    return result


def rescale(model, unit, grid, score):
    """Mutates this checkpoint only. The caller reloads weights at each step."""
    before = model(grid)
    hidden = model.hidden(score)
    w = model.head.weight
    weighted = hidden * w.norm(dim=0)
    original = ranks(hidden, w)
    model.ff[0].weight[unit] *= 1024
    model.ff[0].bias[unit] *= 1024
    w[:, unit] /= 1024
    if not torch.equal(before, model(grid)):
        raise ValueError("function changed under rescaling")
    changed = model.hidden(score)
    if not torch.equal(weighted, changed * w.norm(dim=0)):
        raise ValueError("weighted features changed")
    measured = ranks(changed, w)
    for key in ("weighted", "standardized", "contribution"):
        if abs(original[key] - measured[key]) > 1e-9:
            raise ValueError(f"rescaling moved {key} rank")
    return dict(**original, rescaled=measured["raw"])


@torch.no_grad()
def audit(run):
    name = run["run"]
    path = RUNS / name
    data = torch.load(path / "split.pt", weights_only=True)
    fit = json.loads((ROOT / "results/summary.json").read_text())["timing"][name]["fit"]
    times = {fit + offset for offset in PLAN["offsets_from_fit"]} | {PLAN["end"]}
    model = Addition("mlp", run["width"]).double().eval()
    grid = torch.cartesian_prod(torch.arange(P), torch.arange(P))
    rows, interventions = [], []
    for t in range(fit, PILOT["steps"] + 1, PILOT["interval"]):
        model.load_state_dict(torch.load(path / f"model-{t}.pt", weights_only=True))
        if t == fit:
            unit = int(model.hidden(data["score"]).std(0).argmax())
        if run["cell"] in PLAN["cells"] and t in times:
            seed = PLAN["seed"] + run["seed"] * 10000 + t
            interventions.append(surgery(model, data, t, seed))
        rows.append(dict(step=t, **rescale(model, unit, grid, data["score"])))
    onsets = {k: onset(rows, k, (1-PILOT["drop"])*rows[0][k], below=True, after=fit)
              for k in rows[0] if k != "step"}
    return name, dict(fit=fit, unit=unit, onsets=onsets, trace=rows, surgery=interventions)


def summarize(records):
    points = [p for run in records.values() for p in run["surgery"]]
    final = [p for p in points if p["step"] == PLAN["end"]]
    valid = [p for p in final if p["matched"]]
    result = dict(total=len(points), matched=sum(p["matched"] for p in points),
                  final=len(final), final_matched=len(valid),
                  reversions=sum(p["train"]["removed"] >= .99 and
                                 p["outcome"]["removed"] <= .1 and
                                 p["outcome"]["intact"] >= .9 for p in final))
    if valid:
        for key in ("train", "outcome"):
            result[key] = {k: mean(p[key][k] for p in valid)
                           for k in ("intact", "removed", "restored", "excess")}
        result["selectivity"] = result["outcome"]["excess"] - result["train"]["excess"]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    runs = [r for r in cells("dev") if r["arch"] == "mlp"]
    with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
        records = dict(pool.map(audit, runs))
    summary = summarize(records)
    save_new(args.folder / "interventions.json", dict(config=digest(CONFIG), runs=records,
                                                      summary=summary))
    print(summary)
