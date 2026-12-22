"""Train without outcome examples and save model states for later evaluation."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import platform

import torch

from functional.train import functional_rank
from src.data import labels, split
from src.pipeline import pack
from src.probes import accuracy, bits
from src.study import CFG, ROOT, digest, save
from src.train import setup, update
from .design import END, LAST, check_design, runs


def sources():
    files = ("horizons/PLAN.md", "horizons/design.py", "horizons/train.py",
             "functional/train.py", "configs/pilot.json", "configs/pilot-amendment-1.json",
             "src/study.py", "src/train.py", "src/model.py", "src/probes.py",
             "src/forecast.py", "src/data.py", "src/pipeline.py")
    return {f: digest((ROOT/f).read_bytes()) for f in files}


def train(job):
    spec, root = job
    folder = root/spec["run"]
    folder.mkdir()
    data = split(spec["seed"], spec["alpha"])
    del data["outcome"]
    x, probe = data["train"], data["score"]
    y, target = labels(x), labels(probe)
    model, opt, rng = setup(spec, CFG)
    states, trace = {}, []
    for t in range(END+1):
        if t % CFG["interval"] == 0:
            with torch.no_grad():
                row = dict(step=t, train_acc=accuracy(model(x), y))
                if t <= LAST:
                    z = model(probe)
                    row.update(loss=bits(z, target), rank=functional_rank(z))
                trace.append(row)
                states[t] = {k: v.clone() for k, v in model.state_dict().items()}
        if t < END:
            update(model, opt, rng, x, CFG["batch"])
    torch.save(states, folder/"states.pt")
    pack(folder/"trace.gz", trace)
    save(folder/"manifest.json", dict(spec=spec, states=digest((folder/"states.pt").read_bytes()),
        trace=digest((folder/"trace.gz").read_bytes())))
    print(spec["run"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--jobs", type=int, default=5)
    args = parser.parse_args()
    check_design()
    args.root.mkdir()
    specs = [*runs("dev"), *runs("test")]
    save(args.root/"plan.json", dict(files=sources(), runs=specs, torch=str(torch.__version__),
                                    python=platform.python_version()))
    with ProcessPoolExecutor(args.jobs) as workers:
        list(workers.map(train, [(s, args.root) for s in specs]))
