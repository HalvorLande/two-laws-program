"""Train both folds and measure features without evaluating outcome examples."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import platform

import torch

from selection.metrics import representations
from src.data import split
from src.pipeline import pack
from src.probes import measure, rank
from src.study import CFG, ROOT, digest, save
from src.train import setup, update
from .design import runs


def functional_rank(logits):
    z = logits.double()
    return rank(z - z.mean(1, keepdim=True))


@torch.no_grad()
def extra(model, probe):
    h = model.hidden(probe)
    matrices = representations(h, model.head.weight)
    return dict(functional=functional_rank(model.head(h)),
                **{k: rank(v) for k, v in matrices.items() if k != "raw"})


def hashes():
    paths = ["functional/PLAN.md", "functional/design.py", "functional/train.py",
             "configs/pilot.json", "configs/pilot-amendment-1.json", "protocol.md",
             "selection/metrics.py"] + [f"src/{name}.py" for name in
             ("study", "train", "model", "data", "probes", "forecast", "pipeline")]
    return {p: digest((ROOT/p).read_bytes()) for p in paths}


def run(job):
    spec, dest = job
    folder = dest/spec["run"]
    folder.mkdir()
    data = split(spec["seed"], spec["alpha"])
    del data["outcome"]
    model, opt, rng = setup(spec, CFG)
    trace, states = [], {}
    for t in range(CFG["steps"]+1):
        if t % CFG["interval"] == 0:
            trace.append(dict(step=t, **measure(model, data, CFG),
                              **extra(model, data["score"])))
            states[t] = {k: v.clone() for k, v in model.state_dict().items()}
        if t < CFG["steps"]:
            update(model, opt, rng, data["train"], CFG["batch"])
    torch.save(states, folder/"states.pt")
    pack(folder/"trace.gz", trace)
    save(folder/"manifest.json", dict(spec=spec, states=digest((folder/"states.pt").read_bytes()),
                                      trace=digest((folder/"trace.gz").read_bytes())))
    print(spec["run"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    args.dest.mkdir()
    specs = [*runs("dev"), *runs("test")]
    save(args.dest/"plan.json", dict(files=hashes(), runs=specs, torch=str(torch.__version__),
                                    python=platform.python_version()))
    with ProcessPoolExecutor(args.jobs) as pool:
        list(pool.map(run, [(s, args.dest) for s in specs]))
