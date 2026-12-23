"""Reads results_p1.json and results_p2.json, prints every registered test, writes summary.json."""
import json, os, numpy as np
from sklearn.isotonic import IsotonicRegression
rng = np.random.default_rng(0); OUT = {}
def ci(x): return [round(float(v), 3) for v in np.nanpercentile(x, [2.5, 97.5])]
def cross(ms, p, lvl=.5):
    y = IsotonicRegression().fit_transform(range(len(ms)), p); L = np.log(ms)
    if y[-1] < lvl: return np.inf
    i = int(np.argmax(y >= lvl))
    return float(ms[0]) if i == 0 else float(np.exp(L[i - 1] + (lvl - y[i - 1]) / (y[i] - y[i - 1]) * (L[i] - L[i - 1])))
def m50(rows, key, B=1000):
    ms = sorted({r["m_req"] for r in rows}); X = [np.array([float(r[key]) for r in rows if r["m_req"] == m]) for m in ms]
    return cross(ms, [x.mean() for x in X]), np.array([cross(ms, [rng.choice(x, len(x)).mean() for x in X]) for _ in range(B)])
def clean(v):
    if isinstance(v, dict): return {str(k): clean(x) for k, x in v.items()}
    if isinstance(v, (list, tuple)): return [clean(x) for x in v]
    return v.item() if isinstance(v, np.generic) else v
def show(k, v): OUT[k] = clean(v); print(k, OUT[k])
def boot(f, *arrs, B=2000):
    return ci([f(*[a[rng.integers(0, len(a), len(a))] for a in arrs]) for _ in range(B)])
def wilson(k, n):
    z = 1.96; p = k / n; d = 1 + z*z/n; c = (p + z*z/2/n) / d; h = z*np.sqrt(p*(1-p)/n + z*z/4/n/n) / d; return [round(max(0, c-h), 4), round(c+h, 4)]

if os.path.exists("results_p1.json"):
    R = json.load(open("results_p1.json")); short = [r for r in R if not r["long"]]
    print("rows", len(R), "short runs that never fitted training:", {l: sum(r["t_fit"] < 0 for r in short if r["learner"] == l) for l in ("mlp", "linear", "select", "lookup")})
    rig = [r for r in short if r["arm"] == "rigid"]; T = {}
    for K in range(4, 11):
        q = [r for r in rig if r["K"] == K and r["learner"] != "lookup" and r["m_req"] <= 96 and not (r["learner"] == "mlp" and 2**K // 2 == r["m_req"] and K > 7)]
        T["bayes", K] = m50([r for r in q if r["learner"] == "select"], "bayes")
        for l in ("mlp", "linear", "select"): T[l, K] = m50([r for r in q if r["learner"] == l], "exact")
        show(f"1a K={K} m50", {l: [round(T[l, K][0], 1), ci(T[l, K][1])] for l in ("bayes", "select", "linear", "mlp")})
    sl = lambda l, j=None: np.polyfit(np.log(range(5, 11)), np.log([T[l, K][0] if j is None else T[l, K][1][j] for K in range(5, 11)]), 1)[0]
    for l in ("bayes", "select", "linear", "mlp"): show(f"1a slope {l}", [round(sl(l), 2), ci([sl(l, j) for j in range(1000)])])
    show("1a select/bayes", {K: round(T["select", K][0] / T["bayes", K][0], 2) for K in range(4, 11)})
    show("1a mlp/bayes K=10", [round(T["mlp", 10][0] / T["bayes", 10][0], 2), ci(T["mlp", 10][1] / T["bayes", 10][1])])
    one = [r for r in R if r["arm"] in ("one", "random") and r["a_in"] != r["b_in"]]
    for nm, q in (("arm one, short", [r for r in one if r["arm"] == "one" and not r["long"]]), ("arm random", [r for r in one if r["arm"] == "random"]), ("one, 20000 steps", [r for r in one if r["long"]])):
        k = sum(r["hid_swap"] == 1 for r in q); show(f"1b completion {nm}", [k, len(q), wilson(k, len(q)), "rule answer instead", round(float(np.mean([r["hid_rule"] for r in q])), 3)])
    for m in (8, 24, 48):
        q = [r for r in R if r["arm"] == "many" and r["m_req"] == m]; show(f"1b many, {m} full pairs", [round(float(np.mean([r["hid_swap"] for r in q])), 4), "of", 8 * len(q), "hidden partners; rule answer", round(float(np.mean([r["hid_rule"] for r in q])), 3)])
    ordn = [r for r in short if r["learner"] == "mlp"]
    for K in range(5, 10):
        d = {}
        for arm in ("random", "aware"):
            p, b = m50([r for r in short if r["arm"] == arm and r["K"] == K], "exact"); b = np.where(np.isinf(b), np.nan, b); d[arm] = [round(p / 2**K, 3), ci(b / 2**K)]
            if arm == "random": ratio = p / T["mlp", K][0]
        show(f"1c K={K} m50/2^K (floor 0.707, optimum 0.293)", {**d, "swap/rigid": round(ratio, 1), "bayes ratio": round(.293 * 2**K / T["bayes", K][0], 1)})
    def err(q, d):
        n = np.array([r["err_by_dist"][d - 1][0] for r in q]); e = np.array([n[i] * (r["err_by_dist"][d - 1][1] or 0) for i, r in enumerate(q)])
        Z = np.stack([e, n], 1); return [round(e.sum() / max(1, n.sum()), 4), boot(lambda z: z[:, 0].sum() / max(1, z[:, 1].sum()), Z)]
    for K in range(5, 10):
        for f in (.5, .8):
            q = [r for r in short if r["arm"] == "one" and r["K"] == K and r["m_req"] == round(2**K * f)]; show(f"1d K={K} m={f}n error at distance 1..4", [err(q, d) for d in (1, 2, 3, 4)])
        q = [r for r in rig if r["K"] == K and r["learner"] == "mlp" and r["m_req"] == 2**K // 2]; show(f"1d K={K} rigid control", [err(q, d)[0] for d in (1, 2, 3, 4)])
    g = lambda r: r["at_fit"] < .5 and r["t_gen"] >= 0 and r["t_gen"] >= 5 * max(r["t_fit"], 10)
    q = [r for r in rig if r["learner"] == "mlp" and r["m_req"] <= 96]; k = sum(map(g, q)); show("1e strong grokking, short", [k, len(q), wilson(k, len(q))])
    q = [r for r in R if r["arm"] == "rigid" and r["long"]]; k = sum(map(g, q)); show("1e strong grokking, 20000 steps near threshold", [k, len(q), wilson(k, len(q))])
    show("1e by m (20000 steps): exact, unseen, at fit, median t_fit, t_gen", {m: [round(float(np.mean([r[c] for r in q if r["m_req"] == m])), 2) for c in ("exact", "unseen", "at_fit")] + [float(np.median([r[c] for r in q if r["m_req"] == m])) for c in ("t_fit", "t_gen")] for m in sorted({r["m_req"] for r in q})})
    show("long 'one' arm unseen accuracy", {f"K={K}": round(float(np.mean([r["unseen"] for r in R if r["arm"] == "one" and r["long"] and r["K"] == K])), 3) for K in (6, 7)})
    show("controls: lookup unseen, untrained exact-match", [round(float(np.mean([r["unseen"] for r in rig if r["learner"] == "lookup"])), 4), round(float(np.mean([r["untrained"] for r in rig if r["learner"] == "mlp" and r["K"] == 7])), 4)])

if os.path.exists("results_p2.json"):
    R = json.load(open("results_p2.json")); D = [r for r in R if "S" in r]; N = [r for r in R if "S" not in r]
    CE = {("keep", 24): "half", ("break", 24): "half", ("keep", 48): "double", ("break", 48): "all"}
    def ws(kind, K, st, fm, H, lvl=.99):
        q = [r for r in N if r["kind"] == kind and r["K"] == K and r["set"] == st and r["frames"] == fm and r["H"] == H and r["w"] < (15 if kind == "bit" else 11)]
        top = max(r["w"] for r in q) + 1
        return np.array([min([r["w"] for r in q if r["s"] == s and r["acc"] >= lvl], default=top) for s in sorted({r["s"] for r in q})], float)
    def contrasts(X, tag):   # X[size, sym, classes] -> per-relabelling values
        A = {k: v for k, v in X.items()}; ks = list(A); f = {
            "classes": lambda z: np.mean([z[s, y, 48].mean() - z[s, y, 24].mean() for s in SZ for y in ("keep", "break")]),
            "symmetry": lambda z: np.mean([z[s, "break", c].mean() - z[s, "keep", c].mean() for s in SZ for c in (24, 48)]),
            "group size": lambda z: np.mean([z["large", y, c].mean() - z["small", y, c].mean() for y in ("keep", "break") for c in (24, 48)]) if len(SZ) > 1 else np.nan}
        SZ = sorted({k[0] for k in ks})
        for nm, g in f.items():
            if np.isnan(g(A)): continue
            bs = []
            for _ in range(2000):
                ix = {sz: rng.integers(0, len(next(v for k, v in A.items() if k[0] == sz)), len(next(iter(A.values())))) for sz in SZ}
                bs.append(g({k: v[ix[k[0]]] for k, v in A.items()}))
            show(f"{tag} effect of {nm}", [round(float(g(A)), 3), ci(bs)])
    for kind, H, tag in (("real", 32, "2a w*"), ("bit", 64, "2b bits*")):
        X = {(sz, sy, c): ws(kind, 3, f"{sz} {sy}", CE[sy, c], H) for sz in ("small", "large") for sy in ("keep", "break") for c in (24, 48)}
        for k, v in X.items(): show(f"{tag} {k}", ["mean", round(v.mean(), 2), "median", float(np.median(v)), "range", v.min(), v.max()])
        contrasts(X, tag)
        for K in (3, 2):
            for st in ("base+antipodal", "base+edge"): v = ws(kind, K, st, "all", H if K == 3 else 32); show(f"{tag} natural K={K} {st}", ["mean", round(v.mean(), 2), "median", float(np.median(v))])
    # Post hoc: about one random relabelling in nine leaves another hidden symmetry, so its 48 frames have only 24 classes. Drop those relabellings.
    bad = {r["s"] for r in N if r["K"] == 3 and r["set"] == "small break" and r["frames"] == "all" and r["classes"] != 48} | {r["s"] for r in N if r["K"] == 3 and r["set"] == "small break" and r["frames"] == "half" and r["classes"] != 24}
    show("post hoc: dropped relabellings", sorted(bad))
    for kind, H, tag in (("real", 32, "post hoc w*"), ("bit", 64, "post hoc bits*")):
        X = {(sz, sy, c): np.delete(v, [b for b in bad if b < len(v)]) for sz in ("small", "large") for sy in ("keep", "break") for c in (24, 48) for v in [ws(kind, 3, f"{sz} {sy}", CE[sy, c], H)]}
        contrasts(X, tag)
        for c in (24, 48):
            f = lambda i: np.mean([X[z, "break", c][i].mean() - X[z, "keep", c][i].mean() for z in ("small", "large")]); m = len(X["small", "keep", c])
            show(f"{tag} symmetry effect at {c} classes", [round(float(f(np.arange(m))), 2), ci([f(rng.integers(0, m, m)) for _ in range(2000)])])
    W = [r for r in N if r["K"] == 3 and r["w"] == 16]
    for c in ("hid_erank", "hid_pr", "out_erank", "target_rank"):
        X = {(sz, sy, k): np.log([r[c] for r in sorted((r for r in W if r["set"] == f"{sz} {sy}" and r["frames"] == CE[sy, k]), key=lambda r: r["s"])]) for sz in ("small", "large") for sy in ("keep", "break") for k in (24, 48)}
        contrasts(X, f"2c log {c}")
    show("2c min accuracy at w=16", min(r["acc"] for r in W))
    X = {("small", sy, c): np.array([r["acc"] for r in sorted((r for r in N if r["K"] == 4 and r["set"] == f"small {sy}" and r["frames"] == CE[sy, c]), key=lambda r: r["s"])]) for sy in ("keep", "break") for c in (24, 48)}
    for k, v in X.items(): show(f"2d K=4 {k[1]} classes {k[2] * 8}", round(v.mean(), 3))
    contrasts(X, "2d accuracy")
    show("untrained accuracy K=3", round(float(np.mean([r["acc0"] for r in N if r["K"] == 3])), 3))
    E50 = {}
    for l in sorted({r["l2"] for r in D}):
        es = sorted({r["eps"] for r in D if r["l2"] == l}); Z = np.array([[r["S"] for r in D if r["l2"] == l and r["eps"] == e] for e in es])
        show(f"2e lambda={l} eps", [round(e, 4) for e in es]); show(f"2e lambda={l} mean S", [round(x, 2) for x in Z.mean(1)]); show(f"2e lambda={l} sign accuracy", [round(float(np.mean([r["sign_acc"] for r in D if r["l2"] == l and r["eps"] == e])), 2) for e in es])
        show(f"2e lambda={l} largest step, within-cell sd", [round(float(np.diff(Z.mean(1)).max()), 2), round(float(Z.std(1).max()), 2)])
        E50[l] = np.array([cross(es, z, .25) for z in [Z.mean(1)] + [Z[:, rng.integers(0, Z.shape[1], Z.shape[1])].mean(1) for _ in range(1000)]]); show(f"2e lambda={l} eps at S=.25", [round(E50[l][0], 4), ci(E50[l][1:])])
    b = [np.polyfit(np.log(list(E50)), np.log([E50[l][j] for l in E50]), 1)[0] for j in range(1001)]; show("2e exponent", [round(b[0], 2), ci(b[1:])]); show("2e min accuracy on other generators", min(r["base_acc"] for r in D))
json.dump(OUT, open("summary.json", "w"), indent=0, default=float)
