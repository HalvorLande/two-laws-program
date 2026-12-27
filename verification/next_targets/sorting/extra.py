"""Exploratory, after the frozen test: threshold, direction of changes, and the direct effect of rescaling on longer lists."""
import json
import numpy as np
from confirm import ARMS, HERE, MAIN, PARTS, interval
D = {(p, r["arm"], r["seed"], r["step"]): r for p in "ABC" for r in json.loads((HERE/f"confirm_{p}.json").read_text())}
S = PARTS["A"][1]
ratio = {a: np.array([D["A", a, s, 400]["cut"]/D["A", a, s, 400]["seq"] for s in S]) for a in ARMS}
for th in (.2, .35, .5, .65, .8):
    print("threshold", th, {a: int((ratio[a] < th).sum()) for a in ("base", "layer 1", "layer 2", "both", "layer 1 comp", "layer 2 comp")}, "of 64 | layer 2 minus layer 1", interval((ratio["layer 2"] < th)*1.-(ratio["layer 1"] < th)))
print("ratio between .35 and .65:", {a: int(((v > .35) & (v < .65)).sum()) for a, v in ratio.items()})
two = {a: v < .5 for a, v in ratio.items()}
for a in ("layer 1", "layer 2", "both", "layer 1 x1.5", "layer 2 x1.5", "larger layer 2", "layer 1 comp", "layer 2 comp"):
    print(a, "| became two-stage", int((two[a] & ~two["base"]).sum()), "became one-stage", int((~two[a] & two["base"]).sum()))
print("one seed, opposite types under layer 1 and layer 2:", int((two["layer 1"] != two["layer 2"]).sum()), "of 64")
B = {k: {a: np.array([D["B", a, s, 4000][k] for s in PARTS["B"][1]]) for a in MAIN} for k in ("seq", "cut", "long")}
print("lists of 64, by arm", {a: round(float(v.mean()), 3) for a, v in B["long"].items()}, "| layer 2 minus layer 1", interval(B["long"]["layer 2"]-B["long"]["layer 1"]))
print("lists of 16, by arm", {a: round(float(v.mean()), 3) for a, v in B["seq"].items()})
for a in MAIN:
    k = B["cut"][a] < .5*B["seq"][a]
    print(a, "two-stage", int(k.sum()), "long: two-stage", round(float(B["long"][a][k].mean()), 3), "one-stage", round(float(B["long"][a][~k].mean()), 3))
r = json.loads((HERE/"recheck.json").read_text())
t = {(s, a): c < .5*q for s, a, q, c in r}; seeds = sorted({s for s, _ in t})
print("separate code, 24 seeds: layer 2 minus layer 1", interval([float(t[s, "two"])-float(t[s, "one"]) for s in seeds]), {a: sum(t[s, a] for s in seeds) for a in ("base", "one", "two")})
