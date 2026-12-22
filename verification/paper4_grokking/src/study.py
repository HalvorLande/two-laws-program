"""Frozen pilot cells, reproducible seeds and manifests."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "configs/pilot.json"
CFG = json.loads(CONFIG.read_text())
AMENDMENT = ROOT / "configs/pilot-amendment-1.json"
CFG["test"].update(json.loads(AMENDMENT.read_text())["test"])
RUNS = ROOT / "runs"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, sort_keys=True, allow_nan=False) + "\n")
    tmp.replace(path)


def cells(fold):
    for name, (arch, width, alpha, decay, start) in CFG[fold].items():
        for seed in range(start, start + CFG["n_seeds"]):
            yield dict(run=f"{name}{seed}", cell=name, fold=fold, arch=arch,
                       width=width, alpha=alpha, decay=decay, seed=seed)
