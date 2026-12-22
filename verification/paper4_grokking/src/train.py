"""Run one fold without evaluating outcomes. python -m src.train dev 4"""
import argparse
import platform
import time
from concurrent.futures import ProcessPoolExecutor

import torch
from torch.nn import functional as F

from .data import labels, split
from .model import Addition
from .probes import measure
from .study import AMENDMENT, CFG, CONFIG, ROOT, RUNS, cells, digest, save


def setup(run, cfg):
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(run["seed"])
    m = Addition(run["arch"], run["width"])
    opt = torch.optim.AdamW(m.parameters(), lr=cfg["lr"], betas=cfg["betas"],
                            weight_decay=run["decay"])
    rng = torch.Generator().manual_seed(run["seed"] + 10000)
    return m, opt, rng


def update(m, opt, rng, x, size):
    z = x[torch.randint(len(x), (size,), generator=rng)]
    opt.zero_grad(set_to_none=True)
    F.cross_entropy(m(z), labels(z)).backward()
    opt.step()


def train(run, root=RUNS, cfg=CFG):
    start = time.perf_counter()
    folder = root / run["run"]
    folder.mkdir(parents=True, exist_ok=False)
    manifest = dict(**run, status="interrupted", torch=torch.__version__,
                    python=platform.python_version(), hardware=platform.machine(),
                    amendment_sha256=digest(AMENDMENT.read_bytes()),
                    config_sha256=digest(CONFIG.read_bytes()),
                    protocol_sha256=digest((ROOT / "protocol.md").read_bytes()))
    save(folder / "manifest.json", manifest)
    data = split(run["seed"], run["alpha"])
    manifest["splits"] = {
        key: dict(n=len(x), sha256=digest(x.numpy().astype("<i8").tobytes()),
                  coverage=len(labels(x).unique())) for key, x in data.items()}
    torch.save(data, folder / "split.pt")
    del data["outcome"]
    m, opt, rng = setup(run, cfg)
    rows = []
    for t in range(cfg["steps"] + 1):
        if t % cfg["interval"] == 0:
            rows.append(dict(step=t, **measure(m, data, cfg)))
            torch.save(m.state_dict(), folder / f"model-{t}.pt")
            if t % 1000 == 0 or t == cfg["steps"]:
                torch.save((opt.state_dict(), rng.get_state()), folder / f"opt-{t}.pt")
        if t < cfg["steps"]:
            update(m, opt, rng, data["train"], cfg["batch"])
    save(folder / "features.json", rows)
    manifest.update(status="complete", seconds=time.perf_counter()-start,
                    bytes=sum(f.stat().st_size for f in folder.glob("*.pt")))
    save(folder / "manifest.json", manifest)
    print(run["run"], round(manifest["seconds"], 2), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fold", choices=["dev", "test"])
    parser.add_argument("jobs", type=int, default=1, nargs="?")
    args = parser.parse_args()
    with ProcessPoolExecutor(args.jobs) as pool:
        list(pool.map(train, cells(args.fold)))
