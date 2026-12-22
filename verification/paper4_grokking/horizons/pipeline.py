"""Fit on development data, freeze test forecasts, then evaluate in a new process."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from src.pipeline import pack, read, unpack
from src.study import CFG, ROOT, digest, save
from .design import END, runs
from .forecast import fit, predict
from .score import score

FORECASTS = ("plan.json", "manifests.json", "features.gz", "dev.json", "models.json", "predictions.gz")
SCORES = ("freeze.json", "outcomes.json", "summary.json")


def hashes(folder, files):
    return {p: digest((folder/p).read_bytes()) for p in files}


def check_freeze(folder):
    if read(folder/"freeze.json") != hashes(folder, FORECASTS):
        raise ValueError("forecast packet changed")


def collect(job):
    import torch
    from src.data import labels, split
    from src.model import Addition
    from src.probes import accuracy

    root, meta = job
    spec = meta["spec"]
    folder = root/spec["run"]
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    path = folder/"states.pt"
    if digest(path.read_bytes()) != meta["states"]:
        raise ValueError("checkpoint hash mismatch")
    states = torch.load(path, map_location="cpu", weights_only=True)
    x = split(spec["seed"], spec["alpha"])["outcome"]
    y = labels(x)
    model = Addition(spec["arch"], spec["width"]).eval()
    rows = []
    with torch.no_grad():
        for t in range(0, END+1, CFG["interval"]):
            model.load_state_dict(states[t])
            rows.append(dict(step=t, accuracy=accuracy(model(x), y)))
    return spec["run"], rows


def evaluate(fold, root, folder, jobs):
    if fold == "test":
        check_freeze(folder)
    metas = read(folder/"manifests.json")
    inputs = []
    for s in runs(fold):
        meta = metas[s["run"]]
        if s != meta["spec"]:
            raise ValueError("wrong model requested")
        inputs.append((root, meta))
    with ProcessPoolExecutor(jobs) as pool:
        return dict(pool.map(collect, inputs))


def freeze(root, folder, jobs):
    from .train import sources
    plan = read(root/"plan.json")
    if sources() != plan["files"] or plan["runs"] != [*runs("dev"), *runs("test")]:
        raise ValueError("training plan or sources changed")
    plan["analysis"] = hashes(ROOT/"horizons", ["pipeline.py", "forecast.py", "score.py"])
    manifests, traces = {}, {}
    for s in plan["runs"]:
        n = s["run"]
        manifests[n] = read(root/n/"manifest.json")
        path = root/n/"trace.gz"
        if manifests[n]["spec"] != s or digest(path.read_bytes()) != manifests[n]["trace"]:
            raise ValueError("training record mismatch")
        traces[n] = unpack(path)
        if [r["step"] for r in traces[n]] != list(range(0, END+1, CFG["interval"])):
            raise ValueError("missing checkpoints")
    folder.mkdir()
    save(folder/"plan.json", plan)
    save(folder/"manifests.json", manifests)
    pack(folder/"features.gz", traces)
    dev = evaluate("dev", root, folder, jobs)
    save(folder/"dev.json", dev)
    models = fit({k: traces[k] for k in dev}, dev)
    save(folder/"models.json", models)
    probabilities = {s["run"]: predict(models, traces[s["run"]]) for s in runs("test")}
    pack(folder/"predictions.gz", probabilities)
    frozen = hashes(folder, FORECASTS)
    save(folder/"freeze.json", frozen)
    print("Frozen predictions SHA-256", frozen["predictions.gz"], flush=True)


def replay(folder):
    check_freeze(folder)
    predictions = unpack(folder/"predictions.gz")
    traces = unpack(folder/"features.gz")
    return score({k: traces[k] for k in predictions}, predictions, read(folder/"outcomes.json"))


def score_test(root, folder, jobs):
    from .train import sources
    check_freeze(folder)
    plan = read(folder/"plan.json")
    if plan["analysis"] != hashes(ROOT/"horizons", plan["analysis"]) or plan["files"] != sources():
        raise ValueError("sources changed after freeze")
    if (folder/"outcomes.json").exists():
        raise FileExistsError("use replay on an evaluated panel")
    save(folder/"outcomes.json", evaluate("test", root, folder, jobs))
    save(folder/"summary.json", replay(folder))
    save(folder/"scores.json", hashes(folder, SCORES))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("freeze", "evaluate", "replay"))
    parser.add_argument("folder", type=Path)
    parser.add_argument("--runs", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.stage != "replay" and not args.runs:
        parser.error("--runs is required for freeze and evaluate")
    if args.stage == "freeze":
        freeze(args.runs, args.folder, args.jobs)
        return
    if args.stage == "evaluate":
        score_test(args.runs, args.folder, args.jobs)
    if read(args.folder/"scores.json") != hashes(args.folder, SCORES):
        raise ValueError("outcome packet changed")
    summary = replay(args.folder)
    if summary != read(args.folder/"summary.json"):
        raise ValueError("score replay failed")
    print({k: summary[k] for k in ("windows","positives","kinds","decision","intervals")})
    print({k: v for k, v in summary["main"].items() if k != "cells"})


if __name__ == "__main__":
    main()
