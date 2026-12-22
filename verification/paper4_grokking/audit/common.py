"""Shared loading and event timing for the audit. Written apart from the study code."""
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    raw = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith("gz") else raw)


def third(steps, passed):
    """Step of the third consecutive qualifying checkpoint, or None."""
    streak = 0
    for step, ok in zip(steps, passed, strict=True):
        streak = streak+1 if ok else 0
        if streak == 3:
            return step
    return None


def crossing(rows, level=.9):
    return third([r["step"] for r in rows], [r["accuracy"] >= level for r in rows])


def fitted(rows):
    return third([r["step"] for r in rows], [r["train_acc"] >= .99 for r in rows])


def panels():
    """Feature traces, unseen accuracies, loss key, output-rank key and final step."""
    functional = {**load("functional/results/dev.json"), **load("functional/results/test.json")}
    return dict(
        horizons=(load("horizons/results/features.gz"), load("horizons/results/outcomes.json"),
                  "loss", "rank", 8000),
        replication=(load("replication/results/features.gz"),
                     load("replication/results/outcomes.json"), "diagnostic", "functional", 5000),
        functional=(load("functional/results/features.gz"), functional,
                    "diagnostic", "functional", 5000))
