"""Predict which extension a learner chooses before running that learner."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from statistics import mean, median

import torch
from torch import nn

from .metrics import ranks

HERE = Path(__file__).resolve().parent
CONFIG = HERE / "config.json"
CFG = json.loads(CONFIG.read_text())
PROXIES = ("contribution", "raw", "standardized", "weighted", "norm", "speed")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def save_new(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    raw = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)
    with path.open("x") as f:
        f.write(raw + "\n")


def settings():
    for i, ((a, b), scale) in enumerate(product(CFG["orders"], CFG["scales"])):
        yield dict(index=i, a=a, b=b, scale=scale)


def task(spec):
    bits = torch.tensor(list(product((-1., 1.), repeat=CFG["bits"])))
    a, b = spec["a"], spec["b"]
    left = bits[:, :a].prod(1)
    right = bits[:, a:a+b].prod(1)
    bits[:, a:a+b] *= spec["scale"]
    return bits, left, right


def learn(x, y, seed):
    torch.manual_seed(seed)
    net = nn.Sequential(nn.Linear(x.size(1), CFG["hidden"]), nn.ReLU(),
                        nn.Linear(CFG["hidden"], 1))
    opt = torch.optim.AdamW(net.parameters(), lr=CFG["lr"], betas=CFG["betas"],
                            weight_decay=CFG["decay"])
    target = (1 + y) / 2
    first = None
    for t in range(CFG["updates"]):
        logits = net(x).flatten()
        if first is None and (logits.detach().sign() == y).all():
            first = t
        opt.zero_grad(set_to_none=True)
        nn.functional.binary_cross_entropy_with_logits(logits, target).backward()
        opt.step()
    with torch.no_grad():
        correct = int((net(x).flatten().sign() == y).sum())
        if first is None and correct == len(y):
            first = CFG["updates"]
    return net, correct / len(y), first


def choice(left, right):
    if left is None or right is None:
        return .5
    if abs(left-right) <= CFG["tie_fraction"] * max(left, right):
        return .5
    return float(left < right)


def reference(spec):
    x, a, b = task(spec)
    train = x[a == b]
    fits = []
    for y in (a, b):
        side = []
        for seed in CFG["reference_seeds"]:
            net, fit, first = learn(x, y, seed)
            with torch.no_grad():
                burden = ranks(net[:2](train), net[2].weight)
                norm = float(torch.cat([p.flatten() for p in net.parameters()]).norm())
            side.append(dict(seed=seed, fit=fit, speed=first, norm=norm, **burden))
        fits.append(side)
    valid = all(r["fit"] == 1 for side in fits for r in side)
    pred = dict(order=choice(spec["a"], spec["b"]), scale=choice(spec["scale"], 1),
                indifferent=.5)
    for k in PROXIES:
        if valid and all(r[k] is not None for side in fits for r in side):
            pred[k] = choice(*(median(r[k] for r in side) for side in fits))
        else:
            pred[k] = .5
    table = torch.column_stack((x, a, b)).numpy().astype("<f4").tobytes()
    return dict(setting=spec, dataset=sha256(table).hexdigest(), valid=valid,
                forecasts=pred, references=fits)


def blind(spec):
    x, a, b = task(spec)
    same = a == b
    start = CFG["first_blind_seed"] + CFG["seeds_per_cell"] * spec["index"]
    runs = []
    for seed in range(start, start + CFG["seeds_per_cell"]):
        net, fit, first = learn(x[same], a[same], seed)
        with torch.no_grad():
            logits = net(x[~same]).flatten()
            share = float(((logits.sign() * a[~same] + 1) / 2).mean())
        runs.append(dict(seed=seed, fit=fit, first=first, share=share))
    return dict(setting=spec, runs=runs)


def score(frozen, results):
    if len(frozen) != len(results) or not results:
        raise ValueError("missing settings")
    cells = []
    for ref, obs in zip(frozen, results):
        if ref["setting"] != obs["setting"] or len(obs["runs"]) != CFG["seeds_per_cell"]:
            raise ValueError("mismatched settings or missing seeds")
        share = mean(r["share"] for r in obs["runs"])
        errors = {key: abs(pred-share) for key, pred in ref["forecasts"].items()}
        cells.append(dict(**ref["setting"], share=share, errors=errors,
                          mixed=sum(.1 < r["share"] < .9 for r in obs["runs"]),
                          failures=sum(r["fit"] < 1 for r in obs["runs"])))
    mae = {k: mean(c["errors"][k] for c in cells) for k in cells[0]["errors"]}
    differing = [c for c, r in zip(cells, frozen)
                 if r["forecasts"]["contribution"] != r["forecasts"]["order"]]
    edge = (mean(c["errors"]["order"] - c["errors"]["contribution"] for c in differing)
            if differing else None)
    win = (edge is not None and edge > 0 and
           mae["contribution"] + .05 <= min(v for k, v in mae.items() if k != "contribution"))
    return dict(cells=cells, mae=mae, primary_win=win, separating=len(differing),
                advantage_on_separating=edge)


def deterministic():
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)


def provenance():
    return {n: digest(HERE / n) for n in ("config.json", "PLAN.md", "metrics.py", "rules.py")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("freeze", "evaluate", "replay"))
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    forecast = args.folder / "frozen.json"
    outcome = args.folder / "observations.json"
    if args.stage == "freeze":
        with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
            refs = list(pool.map(reference, settings()))
        save_new(forecast, dict(files=provenance(), torch=torch.__version__, cells=refs))
        print("Frozen", digest(forecast))
        return
    packet = json.loads(forecast.read_text())
    if packet["files"] != provenance() or [r["setting"] for r in packet["cells"]] != list(settings()):
        raise ValueError("protocol or settings changed")
    if args.stage == "evaluate":
        with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
            obs = list(pool.map(blind, settings()))
        save_new(outcome, dict(frozen=digest(forecast), torch=torch.__version__, cells=obs))
    trials = json.loads(outcome.read_text())
    if trials["frozen"] != digest(forecast):
        raise ValueError("prediction hash mismatch")
    result = score(packet["cells"], trials["cells"])
    if args.stage == "evaluate":
        save_new(args.folder / "scores.json", result)
    if result != json.loads((args.folder / "scores.json").read_text()):
        raise ValueError("score mismatch")
    print({k: v for k, v in result.items() if k != "cells"})


if __name__ == "__main__":
    main()
