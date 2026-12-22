"""Fixed out-of-setting splits and metric definitions for the new panel."""
from src.study import CFG

# Each row gives architecture, width, training fraction and AdamW decay.
DEV = [
    ("mlp", 48, .40, .10), ("mlp", 64, .45, .65),
    ("mlp", 48, .55, .95), ("mlp", 64, .35, 1.10),
    ("transformer", 32, .45, .95), ("transformer", 48, .55, .75),
    ("transformer", 48, .35, .40), ("transformer", 64, .50, .50),
]
TEST = [
    ("mlp", 48, .35, .55), ("mlp", 64, .40, .90),
    ("mlp", 48, .45, .85), ("mlp", 64, .50, .45),
    ("mlp", 48, .55, .70), ("mlp", 64, .55, 1.05),
    ("transformer", 32, .40, .85), ("transformer", 48, .45, .60),
    ("transformer", 64, .45, 1.00), ("transformer", 32, .50, .65),
    ("transformer", 48, .50, .95), ("transformer", 64, .55, .80),
]
RANKS = ("functional", "rank", "standardized", "weighted", "contribution")


def runs(fold):
    settings, start = {"dev": (DEV, 81000), "test": (TEST, 82000)}[fold]
    for i, (arch, width, alpha, decay) in enumerate(settings):
        cell = f"{fold[0].upper()}{i+1:02d}"
        for j in range(CFG["n_seeds"]):
            yield dict(run=f"{cell}-{j}", fold=fold, cell=cell, arch=arch,
                       width=width, alpha=alpha, decay=decay, seed=start+10*i+j)
