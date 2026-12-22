"""Probe controls for the two illustrated runs."""
import argparse
from pathlib import Path

import torch
from torch.nn.functional import one_hot

from .data import labels
from .model import Addition, P
from .pipeline import read
from .probes import accuracy, decoder
from .study import CFG, ROOT, RUNS, save


@torch.no_grad()
def controls(name):
    folder = RUNS / name
    run = read(folder / "manifest.json")
    m = Addition(run["arch"], run["width"]).eval()
    data = torch.load(folder / "split.pt", weights_only=True)
    f, s = data["fit"], data["score"]
    subset = data["train"][:len(f)]
    yf, ys = labels(f), labels(s)
    rng = torch.Generator().manual_seed(run["seed"]+20000)
    shuffled = yf[torch.randperm(len(yf), generator=rng)]

    def test(x, y, z):
        fit, probe = decoder(x, y, z, CFG)
        return dict(fit=accuracy(fit, y), score=accuracy(probe, ys))

    raw = test(one_hot(f, P).float().sum(1), yf, one_hot(s, P).float().sum(1))
    lookup = dict(zip(map(tuple, f.tolist()), yf.tolist()))
    guesses = torch.tensor([lookup.get(tuple(pair), 0) for pair in s.tolist()])
    table = dict(fit=1., score=float((guesses == ys).double().mean()))
    trace = []
    for t in range(0, CFG["steps"]+1, CFG["interval"]):
        m.load_state_dict(torch.load(folder / f"model-{t}.pt", weights_only=True))
        h, z = m.hidden(f), m.hidden(s)
        if t == 0:
            untrained = test(h, yf, z)
        trace.append(dict(step=t, shuffled=test(h, shuffled, z),
                          training=test(m.hidden(subset), labels(subset), z)))
    return dict(untrained=untrained, lookup=table, raw=raw, trace=trace)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, nargs="?", default=ROOT / "replay")
    args = parser.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    save(args.destination / "controls.json", {n: controls(n) for n in CFG["illustrations"]})
