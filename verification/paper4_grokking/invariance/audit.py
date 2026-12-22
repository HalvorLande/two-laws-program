"""Audit the Paper 4 compression feature under one fixed change of coordinates."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import torch

from selection.metrics import ranks
from src.data import split
from src.model import Addition, P
from src.pipeline import pack, read, unpack, verify
from src.study import CFG, ROOT, RUNS, cells

PILOT = ROOT / "results"
ALTERNATIVES = ("standardized", "weighted", "contribution")


def factors(model):
    d = model.head.weight.new_full((model.head.in_features,), 1/8)
    d[::16] = 8
    return d


@torch.no_grad()
def change_coordinates(model, d):
    """Apply a positive diagonal map in place to the inputs of the head."""
    if d.shape != (model.head.in_features,) or not (torch.isfinite(d) & (d > 0)).all():
        raise ValueError("expected one finite positive scale per hidden coordinate")
    if model.arch == "mlp":
        model.ff[0].weight.mul_(d[:, None])
        model.ff[0].bias.mul_(d)
    else:
        model.final.weight.mul_(d)
        model.final.bias.mul_(d)
    model.head.weight.div_(d)


@torch.no_grad()
def check(model, probe, inputs):
    z = model.hidden(probe)
    original = ranks(z, model.head.weight)
    logits = model(inputs)
    d = factors(model)
    change_coordinates(model, d)
    shifted = model.hidden(probe)
    if not torch.equal(z*d, shifted):
        raise ValueError("hidden vector did not transform as expected")
    if not torch.isfinite(logits).all() or not torch.equal(logits, model(inputs)):
        raise ValueError("logits changed or were nonfinite")
    transformed = ranks(shifted, model.head.weight)
    if any(v is None for v in (*original.values(), *transformed.values())):
        raise ValueError("rank undefined")
    for k in ALTERNATIVES:
        if abs(original[k] - transformed[k]) > 1e-9:
            raise ValueError(f"{k} failed the invariance check")
    return dict(original=original, transformed=transformed)


def audit_run(job):
    spec, folder, records = job
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    model = Addition(spec["arch"], spec["width"]).eval()
    probe = split(spec["seed"], spec["alpha"])["score"]
    inputs = torch.cartesian_prod(torch.arange(P), torch.arange(P))
    if read(folder/"features.json") != records:
        raise ValueError(f"pilot features differ for {folder.name}")
    trace = []
    for row in records:
        step = row["step"]
        model.load_state_dict(torch.load(folder/f"model-{step}.pt", weights_only=True))
        result = check(model, probe, inputs)
        if abs(result["original"]["raw"] - row["rank"]) > 1e-9:
            raise ValueError(f"pilot rank mismatch at {folder.name}, step {step}")
        trace.append(dict(step=step, **result))
    print(folder.name, len(trace), flush=True)
    return spec["run"], trace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--runs", type=Path, default=RUNS)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a new output filename")
    verify(PILOT)
    baseline = unpack(PILOT/"features.json.gz")
    jobs = [(s, args.runs/s["run"], baseline[s["run"]])
            for fold in ("dev", "test") for s in cells(fold)]
    with ProcessPoolExecutor(args.jobs) as pool:
        traces = dict(pool.map(audit_run, jobs))
    expected = list(range(0, CFG["steps"]+1, CFG["interval"]))
    if set(traces) != set(baseline) or any(
            [r["step"] for r in rows] != expected for rows in traces.values()):
        raise ValueError("incomplete panel")
    pack(args.output, traces)


if __name__ == "__main__":
    main()
