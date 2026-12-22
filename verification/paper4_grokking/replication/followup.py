"""Descriptive continuation of one influential forecast after the fixed test."""
import argparse
from pathlib import Path

import torch

from functional.pipeline import sha
from src.data import labels, split
from src.forecast import onset
from src.pipeline import read, unpack
from src.probes import accuracy
from src.study import CFG, save
from src.train import setup, update
from .design import panel
from .pipeline import verify

NAME = "S05-4-transformer"
END = 8000


def continue_case(dest, root):
    verify(dest)
    spec = next(r for r in panel() if r["run"] == NAME)
    checkpoint = root/NAME/"states.pt"
    if sha(checkpoint) != read(dest/"manifest.json")[NAME]["states"]:
        raise ValueError("checkpoint hash changed")
    original = torch.load(checkpoint, weights_only=True, map_location="cpu")
    model, opt, rng = setup(spec, CFG)
    data = split(spec["seed"], spec["alpha"])
    outcome = data["outcome"]
    y = labels(outcome)
    observed = read(dest/"outcomes.json")[NAME]
    extension = []
    # Recover AdamW state and the batch stream by replaying the entire run.
    for step in range(END+1):
        if step % CFG["interval"] == 0:
            if step <= CFG["steps"]:
                if any(not torch.equal(w, original[step][k]) for k,w in model.state_dict().items()):
                    raise ValueError(f"original trajectory mismatch at {step}")
            else:
                with torch.no_grad():
                    extension.append(dict(step=step, accuracy=accuracy(model(outcome), y)))
        if step < END:
            update(model, opt, rng, data["train"], CFG["batch"])
    record = dict(run=NAME, forecast=unpack(dest/"predictions.gz")[NAME][0],
                  original_end=observed[-1], extra=extension,
                  confirmed=onset(observed+extension, "accuracy", CFG["event"]))
    save(dest/"followup.json", record)
    print(record["confirmed"], extension[-1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--runs", type=Path, required=True)
    args = parser.parse_args()
    continue_case(args.dest, args.runs)
