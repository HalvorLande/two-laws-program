"""Retrain 18 networks from their seeds and compare with the saved histories."""
from concurrent.futures import ProcessPoolExecutor

import torch

import horizons.design as horizons
import replication.design as replication
from src.data import labels, split
from src.probes import accuracy
from src.study import CFG
from src.train import setup, update
from .common import crossing, load


def train(job):
    panel, spec, last = job
    data = split(spec["seed"], spec["alpha"])
    model, opt, rng = setup(spec, CFG)
    rows = []
    for t in range(last+1):
        if t % CFG["interval"] == 0:
            with torch.no_grad():
                rows.append(dict(step=t, accuracy=accuracy(model(data["outcome"]),
                                                           labels(data["outcome"]))))
        if t < last:
            update(model, opt, rng, data["train"], CFG["batch"])
    return panel, spec["run"], rows


if __name__ == "__main__":
    jobs = [("replication", s, 5000) for s in list(replication.panel())[::11][:10]]
    jobs += [("horizons", s, 8000) for s in list(horizons.runs("test"))[::13][:8]]
    saved = {p: load(f"{p}/results/outcomes.json") for p in ("replication", "horizons")}
    print(f"torch {torch.__version__}; generalization step, saved then retrained")
    with ProcessPoolExecutor(4) as pool:
        for panel, run, rows in pool.map(train, jobs):
            old = saved[panel][run]
            gap = max(abs(a["accuracy"]-b["accuracy"]) for a, b in zip(rows, old, strict=True))
            print(f"{panel} {run}: {crossing(old)} then {crossing(rows)}, "
                  f"largest accuracy difference {gap:.3f}", flush=True)
