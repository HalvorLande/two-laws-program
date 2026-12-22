"""Group reversals, then stratify by modular sum."""
import numpy as np
import torch
from .model import P


def split(seed, alpha):
    rng = np.random.default_rng(seed)
    sizes = np.array([alpha, (1-alpha)/4, (1-alpha)/4, (1-alpha)/2])
    if not 0 < alpha < 1:
        raise ValueError("alpha outside (0, 1)")
    groups = [[] for _ in sizes]
    # Each target has one singleton and 48 off-diagonal pairs. Use cumulative
    # largest deficits to distribute rounding errors over targets.
    totals = np.zeros(len(sizes))
    for n, y in enumerate(rng.permutation(P), 1):
        pairs = [(a, (y-a) % P) for a in range(P) if a < (y-a) % P]
        rng.shuffle(pairs)
        diag = int(y * pow(2, -1, P) % P)
        want = sizes * (n * P) - totals
        counts = np.floor(sizes * len(pairs)).astype(int)
        for i in range(len(pairs) - counts.sum()):
            counts[np.argmax(want - 2*counts)] += 1
        singleton = np.argmax(want - 2*counts)
        groups[singleton].append((diag, diag))
        totals[singleton] += 1
        for g, k in enumerate(counts):
            for _ in range(k):
                a, b = pairs.pop()
                groups[g].extend(((a, b), (b, a)))
        totals += 2*counts
    for g in groups:
        rng.shuffle(g)
    return dict(zip(("train", "fit", "score", "outcome"),
                    [torch.tensor(g, dtype=torch.long) for g in groups]))


def labels(x):
    return x.sum(1) % P
