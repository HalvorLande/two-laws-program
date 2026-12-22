"""Repeat the original coordinate intervention on fresh diagnostic inputs."""
import argparse
from pathlib import Path

import torch

from invariance.audit import change_coordinates, factors
from src.data import split
from src.model import Addition
from src.pipeline import unpack
from src.probes import rank
from src.study import save
from .design import runs
from .train import functional_rank


@torch.no_grad()
def verify_states(folder, spec):
    name = spec["run"]
    probe = split(spec["seed"], spec["alpha"])["score"]
    model = Addition(spec["arch"], spec["width"]).eval()
    states = torch.load(folder/name/"states.pt", weights_only=True, map_location="cpu")
    trace = unpack(folder/name/"trace.gz")
    results = []
    for row in trace:
        model.load_state_dict(states[row["step"]])
        logits = model(probe)
        change_coordinates(model, factors(model))
        transformed = model(probe)
        if not torch.equal(logits, transformed):
            raise ValueError(f"changed logits in {name}")
        new_rank = functional_rank(transformed)
        if abs(row["functional"]-new_rank) > 1e-9:
            raise ValueError(f"rank changed in {name}")
        results.append(dict(step=row["step"], rank=rank(model.hidden(probe)),
                            error=abs(new_rank-row["functional"])))
    return results


if __name__ == "__main__":
    from src.pipeline import pack
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    if args.output.exists():
        parser.error("choose a new output filename")
    traces = {s["run"]: verify_states(args.folder, s)
              for fold in ("dev", "test") for s in runs(fold)}
    pack(args.output, traces)
    print(len(traces), max(r["error"] for t in traces.values() for r in t))
