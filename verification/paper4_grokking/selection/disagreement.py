"""Fresh settings chosen by frozen forecast disagreement alone."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import json
from pathlib import Path
from statistics import mean

from .rules import HERE, blind, deterministic, digest, provenance, reference, save_new, score

ORDERS = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4)]
SCALES = [1.25, 1.5, 1.75, 2.5, 3, 5, 6]


def grid():
    for i, ((a, b), scale) in enumerate(product(ORDERS, SCALES), 100):
        yield dict(index=i, a=a, b=b, scale=scale)


def difference(r):
    return abs(r["forecasts"]["weighted"] - r["forecasts"]["norm"])


def selected(refs):
    return [r for r in refs if r["valid"] and difference(r) > 0]


def compare(refs, observations):
    subset = selected(refs)
    if not subset:
        return dict(count=0)
    results = score(subset, observations)["cells"]
    table = []
    for r, c in zip(subset, results):
        table.append(dict(index=c["index"], share=c["share"], mixed=c["mixed"],
                          failures=c["failures"], strict=difference(r) == 1,
                          norm=c["errors"]["norm"], weighted=c["errors"]["weighted"]))
    summary = dict(cells=table)
    for name, rows in (("all", table), ("opposite", [c for c in table if c["strict"]])):
        summary[name] = dict(count=len(rows))
        if rows:
            summary[name].update(norm=mean(c["norm"] for c in rows),
                                 weighted=mean(c["weighted"] for c in rows),
                                 improvement=mean(c["norm"]-c["weighted"] for c in rows))
    return summary


def sources():
    return dict(provenance(), followup=digest(HERE / "FOLLOWUP.md"), code=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("freeze", "evaluate", "replay"))
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    screen = args.folder / "screen.json"
    receipt = args.folder / "followup.json"
    if args.stage == "freeze":
        with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
            refs = list(pool.map(reference, grid()))
        save_new(screen, dict(files=sources(), cells=refs))
        print(len(selected(refs)), "selected,", sum(difference(r) == 1 for r in selected(refs)),
              "strictly opposed")
    else:
        packet = json.loads(screen.read_text())
        if packet["files"] != sources() or [r["setting"] for r in packet["cells"]] != list(grid()):
            raise ValueError("screen changed")
        refs = packet["cells"]
        if args.stage == "evaluate":
            with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
                trials = list(pool.map(blind, [r["setting"] for r in selected(refs)]))
            save_new(receipt, dict(screen=digest(screen), runs=trials, result=compare(refs, trials)))
        saved = json.loads(receipt.read_text())
        if saved["screen"] != digest(screen) or saved["result"] != compare(refs, saved["runs"]):
            raise ValueError("replication mismatch")
        print({k: v for k, v in saved["result"].items() if k != "cells"})
