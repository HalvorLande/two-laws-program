"""Secondary, energy-matched controls for the original final-checkpoint masks."""
import argparse
import json
from pathlib import Path

import numpy as np
import torch

from src.data import labels
from src.model import Addition
from src.study import RUNS
from .interventions import PLAN, masks, remove_and_restore, summarize
from .rules import HERE, deterministic, digest, save_new


def match(energy, target, seed):
    """Random starts followed by randomized swaps. No class or outcome data."""
    rng = np.random.default_rng(seed)
    goal = energy[target].sum()
    if goal <= 0:
        raise ValueError("zero target energy")
    seen = {tuple(sorted(target))}
    accepted = []
    for _ in range(256):
        keep = np.zeros(len(energy), dtype=bool)
        keep[rng.choice(len(energy), len(target), replace=False)] = True
        for _ in range(256):
            gap = goal - energy[keep].sum()
            if abs(gap) <= .005 * goal:
                break
            inside, outside = np.flatnonzero(keep), np.flatnonzero(~keep)
            diff = abs(gap + energy[inside, None] - energy[outside])
            better = np.flatnonzero(diff < abs(gap))
            if not len(better):
                break
            if len(better) > 32:
                better = better[np.argpartition(diff.ravel()[better], 31)[:32]]
            i, j = np.unravel_index(rng.choice(better), diff.shape)
            keep[inside[i]], keep[outside[j]] = False, True
        key = tuple(np.flatnonzero(keep))
        if key not in seen and abs(energy[keep].sum()/goal-1) <= PLAN["tolerance"]:
            seen.add(key)
            accepted.append(key)
            if len(accepted) == PLAN["matched"]:
                break
    return torch.tensor(accepted, dtype=torch.long).reshape(-1, len(target))


@torch.no_grad()
def check(name, initial):
    folder = RUNS / name
    data = torch.load(folder / "split.pt", weights_only=True)
    m = Addition("mlp", 64).double().eval()
    step = PLAN["end"]
    m.load_state_dict(torch.load(folder / f"model-{step}.pt", weights_only=True))
    h = m.hidden(data["fit"])
    center = h.mean(0)
    energy = (h-center).square().sum(0)
    target, _, _ = masks(h, m.head.weight, labels(data["fit"]), initial["seed"])
    if target.tolist() != initial["units"]:
        raise ValueError("target not reproduced")
    controls = match(energy.numpy(), target.numpy(), initial["seed"])
    errors = (energy[controls].sum(1) / energy[target].sum() - 1).abs()
    ok = len(controls) == PLAN["matched"] and float(errors.max()) <= PLAN["tolerance"]
    result = dict(step=step, matched=ok, units=target.tolist(), errors=errors.tolist(),
                  masks=controls.tolist(), overlap=torch.isin(controls, target).double().mean(1).tolist())
    for key in ("train", "outcome"):
        if ok:
            x = data[key]
            result[key] = remove_and_restore(m.head, m.hidden(x), center, target, controls, labels(x))
            if any(result[key][k] != initial[key][k] for k in ("intact", "removed", "restored")):
                raise ValueError("ablation changed")
        else:
            result[key] = {k: initial[key][k] for k in ("intact", "removed", "restored")}
    return dict(surgery=[result])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    deterministic()
    path = args.folder / "interventions.json"
    original = json.loads(path.read_text())["runs"]
    runs = {name: check(name, r["surgery"][-1]) for name, r in original.items() if r["surgery"]}
    summary = summarize(runs)
    save_new(args.folder / "matched.json", dict(original=digest(path), plan=digest(HERE/"FOLLOWUP.md"),
                                               runs=runs, summary=summary))
    print(summary)
