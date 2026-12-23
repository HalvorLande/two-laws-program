"""Does the early MLP rank gain survive a forecast-time filter, MLP-only fits and stronger baselines? Exploratory."""
import json
from pathlib import Path

from table import UNIFORM, windows  # first: it limits threads

import numpy as np
from scipy.special import expit

from src.forecast import fit_logit

SETTINGS = ["width", "alpha", "decay"]
B0 = ["loss", "change", "t", "age"]
SETS = {"L": ["loss", "change"], "T": ["t", "age"], "B0": B0, "B1": B0+SETTINGS,
        "H": B0+["c100", "c200", "c300", "slope", "curve", "peak", "first"],
        "B2": B0+SETTINGS+["c100", "c200", "c300", "slope", "curve", "peak", "first", "t*loss", "age*loss", "t*change", "t*t", "loss*loss"],
        "I": B0+SETTINGS+["t*decay", "t*alpha", "t*width", "decay*alpha"]}
FILTERS = {"none": lambda w: True, "F": lambda w: w["lowloss"] >= UNIFORM, "now": lambda w: w["loss"] >= UNIFORM,
           "native<2%": lambda w: w["maxnative"] < .02, "unseen<2% (original)": lambda w: w["unseen"] < .02}


def matrix(rows, keys):
    cols = []
    for k in keys:
        v = np.ones(len(rows))
        for part in k.split("*"):
            v = v*np.array([w[part] for w in rows], float)
        cols.append(v)
    return np.array(cols).T


def prob(m, x):
    return expit(m["theta"][0]+((x-m["mean"])/m["std"]) @ np.array(m["theta"][1:]))


def fold_probs(rows, keys, fit_ok, group="cell"):
    """Out-of-setting probability for every row; fitting uses rows passing fit_ok."""
    x, y, p = matrix(rows, keys), np.array([w["y"] for w in rows]), np.empty(len(rows))
    g, ok = np.array([w[group] for w in rows]), np.array([fit_ok(w) for w in rows])
    for c in np.unique(g):
        p[g == c] = prob(fit_logit(x[(g != c) & ok], y[(g != c) & ok], 1.0), x[g == c])
    return p


def per_run(rows, *losses):
    """Mean loss per run, then grouped by setting."""
    runs = {}
    for i, w in enumerate(rows):
        runs.setdefault((w["cell"], w["run"]), []).append([v[i] for v in losses])
    cells = {}
    for (c, _), v in runs.items():
        cells.setdefault(c, []).append(np.mean(v, 0))
    return {c: np.array(v) for c, v in cells.items()}


def boot(cells, draws=5000, seed=7):
    rng, G = np.random.default_rng(seed), list(cells)
    n = len(G)
    pick, tot = rng.integers(n, size=(draws, n)), np.zeros((draws, n))
    for j, c in enumerate(G):
        m = pick == j
        tot[m] = rng.choice(cells[c], size=(m.sum(), len(cells[c]))).mean(1)
    return np.quantile(tot.mean(1), [.025, .975]).tolist()


def compare(rows, keep, a, b, y):
    """Errors and gain with settings weighted equally, by panel and pooled."""
    out, idx = {}, [i for i, w in enumerate(rows) if keep(w)]
    for p in ("horizons", "replication", "functional", "pooled"):
        sub = [i for i in idx if p in ("pooled", rows[i]["panel"])]
        if not sub:
            continue
        cells = per_run([rows[i] for i in sub], (a[sub]-y[sub])**2, (b[sub]-y[sub])**2)
        e = np.mean([v.mean(0) for v in cells.values()], 0)
        g = {c: v[:, 0]-v[:, 1] for c, v in cells.items()}
        out[p] = dict(base=e[0], rank=e[1], gain=e[0]-e[1], ci=boot(g), settings=len(cells),
                      positive=int(sum(v.mean() > 0 for v in g.values())))
    return out


def line(tag, r):
    print(tag.ljust(34), "  ".join(f"{p[:4]} {v['base']:.4f} {v['gain']:+.4f} [{v['ci'][0]:+.4f},{v['ci'][1]:+.4f}] {v['positive']}/{v['settings']}" for p, v in r.items()))


if __name__ == "__main__":
    save, W = {}, windows()
    y = np.array([w["y"] for w in W])
    print("panel: error without rank, gain from rank, 95% interval, settings with a gain\n")
    print("ORIGINAL FIT: horizon development runs. Settings of the test panels.")
    both = windows(arch=None)
    for tag, src in (("both archs", both), ("MLPs only", W)):
        tr = [w for w in src if w["panel"] == "horizons" and w["dev"]]
        te = [w for w in W if not (w["panel"] == "horizons" and w["dev"])]
        yt = np.array([w["y"] for w in te])
        for b in ("B0", "B1", "B2"):
            a, c = (prob(fit_logit(matrix(tr, k), np.array([w["y"] for w in tr]), 1.0), matrix(te, k)) for k in (SETS[b], SETS[b]+["C"]))
            for f in ("unseen<2% (original)", "F", "none"):
                r = save[f"original {tag} {b} {f}"] = compare(te, FILTERS[f], a, c, yt)
                line(f"{tag} {b} {f}", r)
    for fitname in ("none", "F"):
        print(f"\nLEAVE ONE SETTING OUT, MLPs only, fitted on filter: {fitname}")
        for b in SETS:
            a, c = (fold_probs(W, k, FILTERS[fitname]) for k in (SETS[b], SETS[b]+["C"]))
            for f in (FILTERS if b in ("B0", "B2") else ("F",)):
                r = save[f"loso fit={fitname} {b} {f}"] = compare(W, FILTERS[f], a, c, y)
                line(f"{b} {f}", r)
    print("\nLEAVE ONE SETTING OUT, both architectures fitted together, scored on MLPs")
    yb = np.array([w["y"] for w in both])
    for b in ("B0", "B2"):
        a, c = (fold_probs(both, k, FILTERS["none"]) for k in (SETS[b], SETS[b]+["C"]))
        r = save[f"loso joint {b}"] = compare(both, lambda w: w["arch"] == "mlp" and FILTERS["F"](w), a, c, yb)
        line(f"joint {b} F", r)
    print("\nPANELS WITH NORM AND GRADIENT (replication, functional), LEAVE ONE SETTING OUT")
    N = [w for w in W if w["panel"] != "horizons"]
    yn = np.array([w["y"] for w in N])
    for tag, k in (("B0", SETS["B0"]), ("B2", SETS["B2"]), ("B0+norm", B0+["norm", "dnorm"]), ("B3", SETS["B2"]+["norm", "dnorm", "grad"]),
                   ("B1+norm", SETS["B1"]+["norm", "dnorm"])):
        a, c = (fold_probs(N, q, FILTERS["none"]) for q in (k, k+["C"]))
        r = save[f"norm panels {tag}"] = compare(N, FILTERS["F"], a, c, yn)
        line(tag, r)
    (Path(__file__).parent/"stress.json").write_text(json.dumps(save, indent=1))
