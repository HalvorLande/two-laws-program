"""One flat table of MLP and Transformer forecast windows from the three saved panels."""
import os
import sys
from pathlib import Path

for k in ("OMP", "OPENBLAS", "VECLIB_MAXIMUM", "MKL"):
    os.environ[k+"_NUM_THREADS"] = "1"  # shared machine

import numpy as np

HERE = Path(__file__).resolve().parents[1]
P4 = HERE.parents[1]/"paper4_grokking"
sys.path.insert(0, str(P4))
import functional.design as fd  # noqa: E402
import horizons.design as hd  # noqa: E402
import replication.design as rd  # noqa: E402
from audit.common import crossing, fitted, load, panels  # noqa: E402

UNIFORM = float(np.log2(97))


def specs():
    out = {}
    for name, rows in (("horizons", [*hd.runs("dev"), *hd.runs("test")]), ("replication", list(rd.panel())),
                       ("functional", [*fd.runs("dev"), *fd.runs("test")])):
        for s in rows:
            out[name, s["run"]] = s
    return out


def windows(horizon=3000, arch="mlp"):
    spec, rows = specs(), []
    data = panels()
    dev = load("horizons/results/dev.json")
    for panel, (traces, outcomes, loss, rank, last) in data.items():
        outcomes = {**outcomes, **dev} if panel == "horizons" else outcomes
        for run, trace in traces.items():
            s = spec[panel, run]
            if arch and s["arch"] != arch:
                continue
            at, fit, event = {r["step"]: r for r in trace}, fitted(trace), crossing(outcomes[run])
            if fit is None:
                continue
            acc = {r["step"]: r["accuracy"] for r in outcomes[run]}
            L = {t: r[loss] for t, r in at.items() if loss in r}
            K = {t: r[rank] for t, r in at.items() if rank in r}
            for t in sorted(at):
                if t < max(fit, 500) or t+horizon > last or (event is not None and t >= event):
                    continue
                if not (K.get(t) and K.get(t-500)):
                    continue
                w = [L[u] for u in range(t-500, t+1, 100)]
                past = [L[u] for u in range(0, t+1, 100)]
                r = at[t]
                rows.append(dict(
                    panel=panel, dev=s["fold"] == "dev", run=f"{panel}/{run}", seed=s["seed"], arch=s["arch"],
                    cell=f"{panel}/{s['cell']}", width=s["width"], alpha=s["alpha"], decay=s["decay"],
                    t=t, age=t-fit, fit=fit, event=event, y=float(event is not None and event <= t+horizon),
                    loss=L[t], change=L[t]-L[t-500], c100=L[t]-L[t-100], c200=L[t]-L[t-200], c300=L[t]-L[t-300],
                    slope=np.polyfit(range(6), w, 1)[0], curve=np.polyfit(range(6), w, 2)[0],
                    peak=max(past)-L[t], first=L[t]-L[min(500, t)],
                    C=np.log(K[t-500]/K[t]), logK=np.log(K[t]), C200=np.log(K[t-200]/K[t]),
                    norm=r.get("norm", np.nan), dnorm=r["norm"]-at[t-500]["norm"] if "norm" in r else np.nan,
                    grad=np.log(r["gradient"]) if r.get("gradient") else np.nan,
                    native=r.get("native", np.nan), hrank=np.log(at[t-500]["rank"]/r["rank"]) if "norm" in r else np.nan,
                    unseen=max(a for u, a in acc.items() if u <= t),
                    lowloss=min(L[u] for u in range(500, t+1, 100)),
                    maxnative=max((at[u]["native"] for u in range(0, t+1, 100)), default=0) if "native" in r else np.nan))
    return rows


if __name__ == "__main__":
    W = windows()
    for p in ("horizons", "replication", "functional"):
        R = [w for w in W if w["panel"] == p]
        for n, f in (("all", lambda w: True), ("unseen<2%", lambda w: w["unseen"] < .02), ("F", lambda w: w["lowloss"] >= UNIFORM),
                     ("loss now", lambda w: w["loss"] >= UNIFORM), ("native<2%", lambda w: w["maxnative"] < .02)):
            S = [w for w in R if f(w)]
            both = sum(w["unseen"] < .02 for w in S)
            print(p, n, "windows", len(S), "unseen<2%", both, "runs", len({w["run"] for w in S}), "cells", len({w["cell"] for w in S}),
                  "rate %.2f" % np.mean([w["y"] for w in S]) if S else "")
