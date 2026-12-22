"""Keep development, prediction freeze, test evaluation and replay separate."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from src.pipeline import pack, read, unpack
from src.study import CFG, ROOT, digest, save
from .design import runs
from .forecast import forecast
from .score import score

FROZEN = ("plan.json", "manifest.json", "features.gz", "dev.json", "models.json",
          "predictions.gz")


def sha(path):
    return digest(path.read_bytes())


def check_freeze(folder):
    if {name: sha(folder/name) for name in FROZEN} != read(folder/"freeze.json"):
        raise ValueError("forecast packet changed")


def evaluate(job):
    import torch
    from src.data import labels, split
    from src.model import Addition
    from src.probes import accuracy

    root, spec, manifest = job
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    path = root/spec["run"]/"states.pt"
    if manifest["spec"] != spec or sha(path) != manifest["states"]:
        raise ValueError("mismatched model checkpoints")
    states = torch.load(path, weights_only=True, map_location="cpu")
    x = split(spec["seed"], spec["alpha"])["outcome"]
    y = labels(x)
    model = Addition(spec["arch"], spec["width"]).eval()
    with torch.no_grad():
        trace = []
        for step in range(0, CFG["steps"]+1, CFG["interval"]):
            model.load_state_dict(states[step])
            trace.append(dict(step=step, accuracy=accuracy(model(x), y)))
    return spec["run"], trace


def outcomes(fold, root, folder, jobs):
    if fold == "test":
        check_freeze(folder)
    manifest = read(folder/"manifest.json")
    inputs = [(root, s, manifest[s["run"]]) for s in runs(fold)]
    with ProcessPoolExecutor(jobs) as pool:
        return dict(pool.map(evaluate, inputs))


def freeze(root, folder, jobs):
    from .train import hashes
    plan = read(root/"plan.json")
    if plan["files"] != hashes() or plan["runs"] != [*runs("dev"), *runs("test")]:
        raise ValueError("plan or training sources changed")
    plan["analysis"] = {p: sha(ROOT/"functional"/p)
                        for p in ("forecast.py", "score.py", "pipeline.py")}
    traces, manifests = {}, {}
    expected = list(range(0, CFG["steps"]+1, CFG["interval"]))
    for spec in plan["runs"]:
        name = spec["run"]
        trace = root/name/"trace.gz"
        meta = read(root/name/"manifest.json")
        if meta["trace"] != sha(trace) or meta["spec"] != spec:
            raise ValueError("wrong run or trace")
        traces[name] = unpack(trace)
        if [r["step"] for r in traces[name]] != expected:
            raise ValueError("incomplete trace")
        manifests[name] = meta
    folder.mkdir()
    save(folder/"plan.json", plan)
    save(folder/"manifest.json", manifests)
    pack(folder/"features.gz", traces)
    dev = outcomes("dev", root, folder, jobs)
    save(folder/"dev.json", dev)
    models, probabilities = forecast(traces, dev)
    save(folder/"models.json", models)
    pack(folder/"predictions.gz", probabilities)
    save(folder/"freeze.json", {p: sha(folder/p) for p in FROZEN})
    print("Frozen predictions", sha(folder/"predictions.gz"), flush=True)


def replay(folder):
    check_freeze(folder)
    return score(unpack(folder/"features.gz"), unpack(folder/"predictions.gz"),
                 read(folder/"test.json"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("freeze", "evaluate", "replay"))
    parser.add_argument("folder", type=Path)
    parser.add_argument("--runs", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    dest = args.folder
    if args.stage != "replay" and not args.runs:
        parser.error("--runs is required for freeze and evaluate")
    if args.stage == "freeze":
        freeze(args.runs, dest, args.jobs)
        return
    if args.stage == "evaluate":
        if (dest/"test.json").exists():
            raise FileExistsError("test outcomes already recorded")
        check_freeze(dest)
        plan = read(dest/"plan.json")
        for path, expected in plan["analysis"].items():
            if sha(ROOT/"functional"/path) != expected:
                raise ValueError("analysis code changed since freeze")
        save(dest/"test.json", outcomes("test", args.runs, dest, args.jobs))
        save(dest/"summary.json", replay(dest))
        save(dest/"scores.json", {p: sha(dest/p) for p in
                                  ("freeze.json", "test.json", "summary.json")})
    for p, expected in read(dest/"scores.json").items():
        if sha(dest/p) != expected:
            raise ValueError(f"scoring packet changed at {p}")
    result = replay(dest)
    if result != read(dest/"summary.json"):
        raise ValueError("score replay differs")
    print({k: v for k, v in result.items() if k not in ("cells", "runs")})


if __name__ == "__main__":
    main()
