"""A fully crossed panel with matched data and batch order."""
from itertools import product

from functional.design import runs as previous
from src.study import cells

GRID = tuple(product((48, 64), (.40, .475, .55), (.55, .92)))
ARCH = ("mlp", "transformer")


def panel():
    for i, (width, alpha, decay) in enumerate(GRID):
        cell = f"S{i+1:02d}"
        for j in range(5):
            for arch in ARCH:
                yield dict(run=f"{cell}-{j}-{arch}", cell=cell, fold="test", arch=arch,
                           seed=93000+10*i+j, width=width, alpha=alpha, decay=decay)


def check_design():
    old = [r for f in ("dev", "test") for gen in (previous, cells) for r in gen(f)]
    settings = {(s["width"], s["alpha"], s["decay"]) for s in old}
    seeds = {r["seed"] for r in panel()}
    if settings.intersection(GRID) or seeds.intersection(r["seed"] for r in old):
        raise ValueError("panel overlaps earlier data")
    if len(seeds) != 60 or len(set(GRID)) != 12:
        raise ValueError("unexpected grid")
