"""Exploratory paired interventions on development runs only."""
import argparse
import copy
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import torch

from .data import labels
from .forecast import onset
from .pipeline import read
from .probes import accuracy, rank
from .study import CFG, ROOT, RUNS, cells, digest, save
from .train import setup, update

PLAN = ROOT / "configs/paired-pilot.json"


def branch(run, fork, decay):
    folder = RUNS / run["run"]
    m, opt, rng = setup(run, CFG)
    m.load_state_dict(torch.load(folder / f"model-{fork}.pt", weights_only=True))
    state, stream = torch.load(folder / f"opt-{fork}.pt", weights_only=True)
    opt.load_state_dict(state)
    rng.set_state(stream)
    opt.param_groups[0]["weight_decay"] = decay
    data = torch.load(folder / "split.pt", weights_only=True)
    checkpoints = {}
    for t in range(fork, CFG["steps"]+1):
        if t % CFG["interval"] == 0:
            checkpoints[t] = copy.deepcopy(m.state_dict())
        if t < CFG["steps"]:
            update(m, opt, rng, data["train"], CFG["batch"])
    if decay == run["decay"]:
        saved = torch.load(folder / f"model-{CFG['steps']}.pt", weights_only=True)
        if any(not torch.equal(saved[k], v) for k, v in m.state_dict().items()):
            raise ValueError("control replay failed")
    trace = []
    with torch.no_grad():
        for step, snapshot in checkpoints.items():
            m.load_state_dict(snapshot)
            trace.append(dict(step=step, rank=rank(m.hidden(data["score"])),
                              train=accuracy(m(data["train"]), labels(data["train"])),
                              accuracy=accuracy(m(data["outcome"]), labels(data["outcome"]))))
    return dict(decay=decay, trace=trace, event=onset(trace, "accuracy", CFG["event"]))


def paired(task):
    run, plan = task
    control = branch(run, plan["step"], run["decay"])
    switched = branch(run, plan["step"], plan["switch_to"])
    if control["trace"][0] != switched["trace"][0]:
        raise ValueError("fork mismatch")
    diff = switched["trace"][-1]["accuracy"] - control["trace"][-1]["accuracy"]
    print(run["run"], round(diff, 5), flush=True)
    return run["run"], dict(control=control, switched=switched, change=diff)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, nargs="?", default=ROOT / "replay")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    tasks = [(r, p) for p in read(PLAN)["pairs"] for r in cells("dev") if r["cell"] == p["cell"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        receipt = dict(pool.map(paired, tasks))
    save(args.destination / "switch.json", dict(pairs=receipt, plan=digest(PLAN.read_bytes())))
