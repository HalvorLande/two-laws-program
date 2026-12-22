"""Freeze all forecasts, then evaluate test outcomes in a separate process."""
import argparse
from pathlib import Path

from functional.pipeline import sha
from src.pipeline import pack, read, unpack
from src.study import CFG, ROOT, save
from .design import panel
from .forecast import PREVIOUS, predict, recover
from .score import score

# Use the original evaluator. The earlier development set remains in its own folder.
FROZEN = ("plan.json", "manifest.json", "features.gz", "models.json", "predictions.gz")


def verify(folder):
    if read(folder/"freeze.json") != {p: sha(folder/p) for p in FROZEN}:
        raise ValueError("forecast packet changed")


def freeze(root, folder):
    from .train import sources
    plan = read(root/"plan.json")
    if plan["files"] != sources() or plan["runs"] != list(panel()):
        raise ValueError("plan changed during training")
    plan["analysis"] = {p: sha(ROOT/"replication"/p)
                        for p in ("forecast.py", "score.py", "pipeline.py")}
    plan["previous"] = {p: sha(PREVIOUS/p) for p in ("freeze.json", "posthoc.json")}
    models = recover()
    manifests, traces, predictions = {}, {}, {}
    expected = list(range(0, CFG["steps"]+1, CFG["interval"]))
    for spec in panel():
        name = spec["run"]
        src = root/name
        meta = read(src/"manifest.json")
        if meta["spec"] != spec or sha(src/"trace.gz") != meta["trace"]:
            raise ValueError(f"wrong run or features for {name}")
        trace = unpack(src/"trace.gz")
        if [p["step"] for p in trace] != expected:
            raise ValueError("incomplete training")
        manifests[name] = meta
        traces[name] = trace
        predictions[name] = predict(models, spec, trace)
    folder.mkdir()
    save(folder/"plan.json", plan)
    save(folder/"models.json", models)
    save(folder/"manifest.json", manifests)
    pack(folder/"features.gz", traces)
    pack(folder/"predictions.gz", predictions)
    save(folder/"freeze.json", {p: sha(folder/p) for p in FROZEN})
    print("Saved forecast SHA-256", sha(folder/"predictions.gz"))


def evaluate_panel(root, folder, jobs):
    from concurrent.futures import ProcessPoolExecutor
    from functional.pipeline import evaluate
    from .train import sources

    verify(folder)
    plan = read(folder/"plan.json")
    if plan["files"] != sources() or plan["runs"] != list(panel()):
        raise ValueError("source or design changed")
    for name, expected in plan["analysis"].items():
        if sha(ROOT/"replication"/name) != expected:
            raise ValueError("analysis code changed since freeze")
    if (folder/"outcomes.json").exists():
        raise FileExistsError("use replay for a scored panel")
    manifest = read(folder/"manifest.json")
    inputs = [(root, s, manifest[s["run"]]) for s in panel()]
    with ProcessPoolExecutor(jobs) as pool:
        observed = dict(pool.map(evaluate, inputs))
    save(folder/"outcomes.json", observed)
    save(folder/"summary.json", replay(folder))
    save(folder/"scores.json", {p: sha(folder/p) for p in
                               ("freeze.json", "outcomes.json", "summary.json")})


def replay(folder):
    verify(folder)
    return score(unpack(folder/"features.gz"), unpack(folder/"predictions.gz"),
                 read(folder/"outcomes.json"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("freeze", "evaluate", "replay"))
    parser.add_argument("folder", type=Path)
    parser.add_argument("--runs", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.stage != "replay" and not args.runs:
        parser.error("--runs is required for freeze or evaluate")
    if args.stage == "freeze":
        freeze(args.runs, args.folder)
    else:
        if args.stage == "evaluate":
            evaluate_panel(args.runs, args.folder, args.jobs)
        for name, expected in read(args.folder/"scores.json").items():
            if sha(args.folder/name) != expected:
                raise ValueError(f"scored packet changed at {name}")
        report = replay(args.folder)
        if report != read(args.folder/"summary.json"):
            raise ValueError("score replay mismatch")
        print({k: v for k, v in report.items() if k not in ("runs", "matched", "all_usable")})
