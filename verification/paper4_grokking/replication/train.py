"""Lock the plan, then train the new panel without scoring outcome examples."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import platform

import torch

from functional.train import hashes, run
from src.study import ROOT, digest, save
from .design import check_design, panel


def sources():
    extra = ("replication/PLAN.md", "replication/train.py", "replication/design.py",
             "functional/forecast.py", "functional/diagnostic.py", "functional/pipeline.py")
    return {**hashes(), **{p: digest((ROOT/p).read_bytes()) for p in extra}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--jobs", type=int, default=5)
    args = parser.parse_args()
    check_design()
    args.dest.mkdir()
    specs = list(panel())
    save(args.dest/"plan.json", dict(files=sources(), runs=specs, torch=str(torch.__version__),
                                    python=platform.python_version()))
    with ProcessPoolExecutor(args.jobs) as pool:
        list(pool.map(run, [(s, args.dest) for s in specs]))
