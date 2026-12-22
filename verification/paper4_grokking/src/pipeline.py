"""Keep prediction and outcome scoring in distinct processes."""
import argparse
import gzip
import json
from pathlib import Path

from .forecast import develop, features, onset, predict, score
from .study import CFG, ROOT, RUNS, cells, digest, save


def read(path):
    return json.loads(path.read_bytes())


def pack(path, obj):
    raw = json.dumps(obj, sort_keys=True, allow_nan=False).encode()
    path.write_bytes(gzip.compress(raw, mtime=0))


def unpack(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def records(fold):
    for spec in cells(fold):
        folder = RUNS / spec["run"]
        manifest = read(folder / "manifest.json")
        if manifest["status"] != "complete":
            yield manifest, []
            continue
        rows = read(folder / "features.json")
        if [r["step"] for r in rows] != list(range(0, CFG["steps"]+1, CFG["interval"])):
            raise ValueError("incomplete run")
        yield manifest, rows


def outcomes(fold):
    import torch
    from .data import labels
    from .model import Addition
    from .probes import accuracy

    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    out = {}
    with torch.no_grad():
        for run, rows in records(fold):
            if not rows:
                continue
            folder = RUNS / run["run"]
            x = torch.load(folder / "split.pt", weights_only=True)["outcome"]
            y = labels(x)
            m = Addition(run["arch"], run["width"]).eval()
            trace = []
            for row in rows:
                path = folder / f"model-{row['step']}.pt"
                m.load_state_dict(torch.load(path, weights_only=True))
                trace.append(dict(step=row["step"], accuracy=accuracy(m(x), y)))
            out[run["run"]] = trace
    return out


def event_times(traces):
    return {name: onset(rows, "accuracy", CFG["event"]) for name, rows in traces.items()}


def freeze(destination):
    destination.mkdir(parents=True, exist_ok=True)
    if (destination / "freeze.json").exists():
        raise FileExistsError("Use a fresh output directory for a new forecast.")
    features_by_fold = {}
    manifests, diagnostics = {}, {}
    for fold in ("dev", "test"):
        points = {}
        for run, rows in records(fold):
            name = run["run"]
            manifests[name] = run
            if rows:
                diagnostics[name] = rows
                points[name] = list(features(run, rows))
        features_by_fold[fold] = points
    dev = outcomes("dev")
    models = develop(features_by_fold["dev"], event_times(dev))
    predictions = {name: predict(models, rows)
                   for name, rows in features_by_fold["test"].items()}
    save(destination / "manifests.json", manifests)
    pack(destination / "features.json.gz", diagnostics)
    save(destination / "models.json", models)
    save(destination / "dev.json", dev)
    save(destination / "predictions.json", predictions)
    save(destination / "freeze.json", {p.name: digest(p.read_bytes())
                                      for p in destination.iterdir() if p.is_file()})


def verify(destination):
    for name, sha in read(destination / "freeze.json").items():
        if digest((destination / name).read_bytes()) != sha:
            raise ValueError(f"forecast packet changed: {name}")


def summarize(destination):
    verify(destination)
    predictions = read(destination / "predictions.json")
    outcomes_test = read(destination / "test.json")
    result = score(predictions, event_times(outcomes_test))
    traces = {**read(destination / "dev.json"), **outcomes_test}
    rows_by_run = unpack(destination / "features.json.gz")
    timing = {}
    for name, rows in rows_by_run.items():
        fit = onset(rows, "train_acc", CFG["fit"])
        event = onset(traces[name], "accuracy", CFG["event"])
        comp = None
        if fit is not None:
            ref = rows[fit // CFG["interval"]]["rank"]
            if ref:
                comp = onset(rows, "rank", (1-CFG["drop"])*ref, below=True, after=fit)
        if fit is None:
            kind = "no fit"
        elif event is None:
            kind = "censored"
        elif event - fit >= CFG["delay"]:
            kind = "delayed"
        else:
            kind = "early"
        timing[name] = dict(fit=fit, event=event, comp=comp, kind=kind,
                            half=onset(traces[name], "accuracy", CFG["secondary"]),
                            access=onset(rows, "native", CFG["event"]),
                            probe=onset(rows, "probe", CFG["event"]))
    result["timing"] = timing
    result["interrupted"] = [n for n, r in read(destination / "manifests.json").items()
                             if r["status"] != "complete"]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["freeze", "score", "replay"])
    parser.add_argument("destination", type=Path, nargs="?", default=ROOT / "replay")
    args = parser.parse_args()
    dest = args.destination
    if args.stage == "freeze":
        freeze(dest)
    else:
        if args.stage == "score":
            verify(dest)
            save(dest / "test.json", outcomes("test"))
            save(dest / "summary.json", summarize(dest))
        result = summarize(dest)
        if result != read(dest / "summary.json"):
            raise ValueError("summary mismatch")
        print(result["brier"], result["delta"], result["interval"])
