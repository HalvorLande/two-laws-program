"""Check the AdamW rescaling identity using all 160 paired initializations."""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import torch
from torch import nn

from .pairs import SCALES, rescaled
from .rules import CFG, deterministic, digest, save_new, task


def optimizer(net, scale):
    groups = []
    for params, s in ((list(net[0].parameters()), scale),
                      ([net[2].weight], 1/scale), ([net[2].bias], 1.)):
        groups.append(dict(params=params, lr=CFG["lr"]*s,
                           weight_decay=CFG["decay"]/s, eps=1e-8/s))
    return torch.optim.AdamW(groups, betas=CFG["betas"])


def comparison(x, a, b, trial, steps):
    torch.manual_seed(trial["seed"])
    initial = nn.Sequential(nn.Linear(CFG["bits"], CFG["hidden"]), nn.ReLU(), nn.Linear(CFG["hidden"], 1))
    models = {k: rescaled(initial, s) for k, s in SCALES.items()}
    opts = {k: optimizer(net, SCALES[k]) for k, net in models.items()}
    same = a == b
    train = x[same]
    target = (1+a[same])/2
    differences = 0
    worst = 0.
    for t in range(steps+1):
        outputs = {k: model(train if t < steps else x).flatten() for k, model in models.items()}
        with torch.no_grad():
            for k in ("small", "large"):
                if not torch.equal(outputs["base"], outputs[k]):
                    differences += 1
                    worst = max(worst, float((outputs["base"]-outputs[k]).abs().max()))
        if t < steps:
            for k, opt in opts.items():
                opt.zero_grad(set_to_none=True)
                nn.functional.binary_cross_entropy_with_logits(outputs[k], target).backward()
                opt.step()
    with torch.no_grad():
        shares = {k: float(((1+out[~same].sign()*a[~same])/2).mean()) for k, out in outputs.items()}
    return dict(seed=trial["seed"], different_comparisons=differences, max_error=worst,
                shares=shares)


def run(cell):
    spec = cell["setting"]
    data = task(spec)
    rows = []
    for trial in cell["trials"]:
        row = comparison(*data, trial, CFG["updates"])
        if row["shares"]["base"] != trial["base"]["share"]:
            raise ValueError("baseline failed to replicate")
        rows.append(row)
    return dict(setting=spec, trials=rows)


def summarize(cells):
    rows = [r for cell in cells for r in cell["trials"]]
    return dict(triples=len(rows), comparisons=2*len(rows)*(1+CFG["updates"]),
                different=sum(r["different_comparisons"] for r in rows),
                max_error=max(r["max_error"] for r in rows),
                unequal_final_shares=sum(len(set(r["shares"].values())) > 1 for r in rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    path = args.folder / "pairs.json"
    pairs = json.loads(path.read_text())
    with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
        cells = list(pool.map(run, pairs["cells"]))
    result = summarize(cells)
    save_new(args.folder / "compensation.json", dict(pairs=digest(path), cells=cells,
                                                     summary=result))
    print(result)
