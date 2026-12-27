"""The test in PLAN.md. `run` trains each part once and saves it, `score` recomputes the verdicts from the saved files.
`rehearse` runs a tiny version on pilot seeds into rehearsal/ and scores it."""
import json
import sys
import time
from pathlib import Path

import numpy as np
import torch

from model import accuracy, factors, initial, rescale, train

HERE = Path(__file__).resolve().parent
DEVICE = "mps" if torch.backends.mps.is_available() else "cpu"
SCHEDULE = 4000
layer = {1: lambda c: (c, 1), 2: lambda c: (1, c), 12: lambda c: (c, c)}
# name: (sigma of layer 2, factors of the two layers, compensated)
ARMS = {"base": (.01, (1, 1), False), "layer 1": (.01, (2.5, 1), False), "layer 2": (.01, (1, 2.5), False), "both": (.01, (2.5, 2.5), False),
        "layer 1 comp": (.01, (2.5, 1), True), "layer 2 comp": (.01, (1, 2.5), True), "larger layer 2": (.013, (1, 1), False),
        "layer 1 x1.5": (.01, (1.5, 1), False), "layer 2 x1.5": (.01, (1, 1.5), False)}
MAIN = ("base", "layer 1", "layer 2")
# part: arms, seeds, values, updates, updates at which networks are measured, networks per arm in one batch
PARTS = {"A": (tuple(ARMS), range(100000, 100064), 128, 400, (400,), 16),
         "B": (MAIN, range(100000, 100024), 128, 4000, (400, 4000), 24),
         "C": (MAIN, range(101000, 101032), 256, 800, (800,), 32)}


def run(part, out, spec):
    arms, seeds, vocab, updates, looks, group = spec
    path = out/f"confirm_{part}.json"
    if path.exists():
        sys.exit(f"{path} exists: this part has been run")
    t, rows = time.time(), []
    for g in range(0, len(seeds), group):
        some = list(seeds[g:g+group])
        S = len(some)
        nets = [rescale(initial(some, vocab, 32, (.01, ARMS[a][0])), factors(ARMS[a][1], ARMS[a][1])) for a in arms]
        comp = {k: torch.tensor([float(factors(ARMS[a][1], ARMS[a][1])[k]) if ARMS[a][2] else 1. for a in arms for _ in some]) for k in factors()}

        def watch(step, p):
            if step not in looks:
                return
            kw = dict(vocab=vocab, seeds=S)
            full, cut = accuracy(p, size=1024, seed=1, **kw)[1], accuracy(p, size=1024, seed=1, drop=(1,), **kw)[1]
            long = accuracy(p, size=128, seed=2, length=64, **kw)[0]
            rows.extend(dict(arm=a, seed=s, step=step, seq=full[i*S+j], cut=cut[i*S+j], long=long[i*S+j])
                        for i, a in enumerate(arms) for j, s in enumerate(some))

        train({k: torch.cat([q[k] for q in nets]).to(DEVICE) for k in nets[0]}, updates, SCHEDULE, size=256, vocab=vocab, comp=comp,
              seeds=S, seed=some[0], watch=watch, every=min(looks))
        print(part, g+S, "of", len(seeds), "seeds", round(time.time()-t), "s", flush=True)
    path.write_text(json.dumps(rows)+"\n")


def interval(values, draws=10000):
    """Mean over seeds and its 95% bootstrap interval. values: one number per seed."""
    v = np.asarray(values, float)
    m = v[np.random.default_rng(0).integers(len(v), size=(draws, len(v)))].mean(1)
    return [round(float(q), 3) for q in (v.mean(), *np.quantile(m, (.025, .975)))]


def score(out, parts):
    data, res = {}, {}
    for part in parts:
        for r in json.loads((out/f"confirm_{part}.json").read_text()):
            data[part, r["arm"], r["seed"], r["step"]] = r
    two = {k: float(r["cut"] < .5*r["seq"]) for k, r in data.items()}
    arms, seeds, _, _, (step,), _ = parts["A"]
    A = {a: np.array([two["A", a, s, step] for s in seeds]) for a in arms}
    res["two-stage share"] = {a: interval(v) for a, v in A.items()}
    res["layer 2 minus layer 1"] = interval(A["layer 2"]-A["layer 1"])
    res["layer 2 minus layer 1, c = 1.5"] = interval(A["layer 2 x1.5"]-A["layer 1 x1.5"])
    res["minus baseline"] = {a: interval(v-A["base"]) for a, v in A.items() if a != "base"}
    res["seeds that change type"] = {a: int((v != A["base"]).sum()) for a, v in A.items() if a != "base"}
    _, seeds, _, _, (early, late), _ = parts["B"]
    kept = [np.mean([two["B", a, s, early] == two["B", a, s, late] for a in MAIN]) for s in seeds]
    res["B kept type"] = interval(kept)
    res["B share at the end"] = {a: interval([two["B", a, s, late] for s in seeds]) for a in MAIN}
    kind = np.array([[two["B", a, s, late] for a in MAIN] for s in seeds])
    long, seq = [np.array([[data["B", a, s, late][k] for a in MAIN] for s in seeds]) for k in ("long", "seq")]
    i = np.random.default_rng(0).integers(len(seeds), size=(10000, len(seeds)))
    with np.errstate(invalid="ignore"):
        gap = lambda K, L: (K*L).sum((-1, -2))/K.sum((-1, -2))-((1-K)*L).sum((-1, -2))/(1-K).sum((-1, -2))
        res["B list of 64, two-stage minus one-stage"] = [round(float(v), 3) for v in (gap(kind, long), *np.nanquantile(gap(kind[i], long[i]), (.025, .975)))]
        res["B list of 64, two-stage and one-stage"] = [round(float((K*long).sum()/K.sum()), 3) for K in (kind, 1-kind)]
    res["B sequence accuracy at the end"] = round(float(seq.mean()), 3)
    _, seeds, _, _, (step,), _ = parts["C"]
    C = {a: np.array([two["C", a, s, step] for s in seeds]) for a in MAIN}
    res["C share"] = {a: interval(v) for a, v in C.items()}
    res["C layer 2 minus layer 1"] = interval(C["layer 2"]-C["layer 1"])
    res["accuracy below .2"] = {p: sum(r["seq"] < .2 for k, r in data.items() if k[0] == p) for p in parts}
    d, b, n = res["layer 2 minus layer 1"], res["minus baseline"], len(parts["A"][1])
    res["verdicts"] = {
        "1 primary": d[0] >= .3 and d[1] > .1,
        "2 both sides": b["layer 1"][2] < 0 < b["layer 2"][1],
        "3 compensation": all(res["seeds that change type"][a] <= .1*n for a in ("layer 1 comp", "layer 2 comp")),
        "4 both layers": abs(b["both"][0]) <= .15,
        "5 lasts": res["B kept type"][0] >= .9,
        "6 other vocabulary": res["C layer 2 minus layer 1"][1] > 0,
        "7 longer lists": res["B list of 64, two-stage minus one-stage"][1] > 0,
        "control": b["larger layer 2"][1] > 0}
    return res


if __name__ == "__main__":
    what = sys.argv[1]
    parts, out = PARTS, HERE
    if what == "rehearse":
        out = HERE/"rehearsal"
        out.mkdir(exist_ok=True)
        parts = {"A": (tuple(ARMS), range(99000, 99004), 128, 200, (200,), 2), "B": (MAIN, range(99000, 99004), 128, 300, (100, 300), 4),
                 "C": (MAIN, range(99000, 99004), 256, 200, (200,), 4)}
    if what != "score":
        for part in parts:
            run(part, out, parts[part])
    result = score(out, parts)
    (out/"verdicts.json").write_text(json.dumps(result, indent=1)+"\n")
    print(json.dumps(result, indent=1))
