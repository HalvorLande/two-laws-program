"""Test whether two equivalent starting networks learn different extensions."""
import argparse
import copy
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from statistics import mean

import torch
from torch import nn

from .disagreement import selected
from .rules import CFG, HERE, deterministic, digest, save_new, task

SCALES = {"small": .125, "base": 1., "large": 8.}


def minimum_squared_norm(net):
    """Infimum under positive, independent per-unit rescaling."""
    incoming = torch.column_stack((net[0].weight, net[0].bias)).double().norm(dim=1)
    outgoing = net[2].weight.double().norm(dim=0)
    return float(2 * (incoming * outgoing).sum() + net[2].bias.double().square().sum())


@torch.no_grad()
def rescaled(net, c):
    if c <= 0:
        raise ValueError("ReLU requires positive scaling")
    other = copy.deepcopy(net)
    other[0].weight.mul_(c)
    other[0].bias.mul_(c)
    other[2].weight.div_(c)
    return other


def fit(net, x, y):
    opt = torch.optim.AdamW(net.parameters(), lr=CFG["lr"], betas=CFG["betas"],
                            weight_decay=CFG["decay"])
    target = (1+y)/2
    for _ in range(CFG["updates"]):
        opt.zero_grad(set_to_none=True)
        nn.functional.binary_cross_entropy_with_logits(net(x).flatten(), target).backward()
        opt.step()


def run(spec):
    x, a, b = task(spec)
    same = a == b
    n = CFG["seeds_per_cell"]
    start = 10000 + n * spec["index"]
    trials = []
    for seed in range(start, start+n):
        torch.manual_seed(seed)
        initial = nn.Sequential(nn.Linear(CFG["bits"], CFG["hidden"]), nn.ReLU(),
                                nn.Linear(CFG["hidden"], 1))
        with torch.no_grad():
            expected = initial(x)
            minimum = minimum_squared_norm(initial)
        trial = dict(seed=seed, minimum=minimum)
        for arm, c in SCALES.items():
            net = rescaled(initial, c)
            with torch.no_grad():
                if not torch.equal(expected, net(x)):
                    raise ValueError("unequal initial logits")
                if abs(minimum_squared_norm(net)-minimum) > 1e-10:
                    raise ValueError("orbit cost changed")
            fit(net, x[same], a[same])
            with torch.no_grad():
                pred = net(x).flatten().sign()
                trial[arm] = dict(fit=float((pred[same] == a[same]).double().mean()),
                                  share=float(((1+pred[~same]*a[~same])/2).mean()))
        trials.append(trial)
    return dict(setting=spec, trials=trials)


def flip(trial):
    pair = [trial[k] for k in ("small", "large")]
    low, high = sorted(x["share"] for x in pair)
    return all(x["fit"] == 1. for x in pair) and low <= .1 and high >= .9


def summarize(cells):
    rows = []
    for cell in cells:
        trials = cell["trials"]
        shares = {k: mean(t[k]["share"] for t in trials) for k in SCALES}
        rows.append(dict(**cell["setting"], **shares, flips=sum(map(flip, trials)),
                         failures=sum(t[k]["fit"] < 1 for t in trials for k in SCALES)))
    return dict(cells=rows, flips=sum(c["flips"] for c in rows),
                failures=sum(c["failures"] for c in rows),
                shifts=sum(abs(c["small"] - c["large"]) >= .25 for c in rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    path = args.folder / "screen.json"
    specs = [r["setting"] for r in selected(json.loads(path.read_text())["cells"])]
    with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
        cells = list(pool.map(run, specs))
    summary = summarize(cells)
    save_new(args.folder / "pairs.json", dict(screen=digest(path), plan=digest(HERE/"PAIRS.md"),
                                             cells=cells, summary=summary))
    print(summary)
