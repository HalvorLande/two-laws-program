"""Fresh width, training fraction and decay settings for horizon forecasts."""
from itertools import product

from functional.design import runs as prior
from replication.design import ARCH, panel
from src.study import cells

HORIZONS = (500, 1000, 2000, 3000)
END = 8000
LAST = END - max(HORIZONS)
DEV = ((48, .39, .50), (64, .39, .95), (48, .46, .87),
       (64, .46, .52), (48, .54, .58), (64, .54, .91))
TEST = tuple(product((48, 64), (.375, .45, .525), (.62, .88)))


def runs(fold):
    settings, count, start = {"dev": (DEV, 3, 101000), "test": (TEST, 5, 102000)}[fold]
    for i, (width, alpha, decay) in enumerate(settings):
        cell = f"{fold[0].upper()}{i+1:02d}"
        for j in range(count):
            for arch in ARCH:
                yield dict(run=f"{cell}-{j}-{arch}", arch=arch, seed=start+10*i+j,
                           width=width, alpha=alpha, decay=decay, cell=cell, fold=fold)


def check_design():
    old = list(panel()) + [r for f in ("dev", "test") for gen in (cells, prior) for r in gen(f)]
    new = [*runs("dev"), *runs("test")]
    if len(set(DEV+TEST)) != 18 or len({s["seed"] for s in new}) != 78:
        raise ValueError("overlap within panel")
    if set(DEV+TEST).intersection((s["width"], s["alpha"], s["decay"]) for s in old):
        raise ValueError("setting reused")
    if {s["seed"] for s in new}.intersection(s["seed"] for s in old):
        raise ValueError("seed reused")
