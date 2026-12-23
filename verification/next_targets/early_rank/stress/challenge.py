"""Attempts to overturn the null, and to explain why the original fit showed a gain. Exploratory."""
import contextlib
import io
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from table import windows  # first: it limits threads

import numpy as np
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler

from stress import B0, FILTERS, SETS, boot, compare, fold_probs, line, matrix, prob
from src.forecast import fit_logit

save, W, both = {}, windows(), windows(arch=None)
F, orig = FILTERS["F"], FILTERS["unseen<2% (original)"]
y, cell = np.array([w["y"] for w in W]), np.array([w["cell"] for w in W])
for w in W:
    w["mlp"] = 1.
for w in both:
    w["mlp"] = float(w["arch"] == "mlp")
    for k in B0+["C"]:
        w["m_"+k] = w["mlp"]*w[k]


def show(tag, r):
    save[tag] = r
    line(tag, r)


def loso(keys, tag, keep=F, base=None):
    show(tag, compare(W, keep, fold_probs(W, base or SETS["B2"], FILTERS["none"]), fold_probs(W, keys, FILTERS["none"]), y))


def section1():
    print("1. WHY THE ORIGINAL FIT GAINED. Horizon development fit, both architectures, original filter")
    tr = [w for w in both if w["panel"] == "horizons" and w["dev"]]
    te = [w for w in both if w["arch"] == "mlp" and not (w["panel"] == "horizons" and w["dev"])]
    ytr, yte = (np.array([w["y"] for w in r]) for r in (tr, te))
    fit = lambda k: prob(fit_logit(matrix(tr, k), ytr, 1.0), matrix(te, k))
    mix = ["mlp"]+["m_"+k for k in B0]
    show("as published", compare(te, orig, fit(B0), fit(B0+["C"]), yte))
    show("+ architecture indicator", compare(te, orig, fit(B0+["mlp"]), fit(B0+["mlp", "C"]), yte))
    show("+ slopes by arch, one for rank", compare(te, orig, fit(B0+mix), fit(B0+mix+["C"]), yte))
    show("+ slopes by arch, also rank", compare(te, orig, fit(B0+mix), fit(B0+mix+["C", "m_C"]), yte))
    show("arch slopes vs published rank", compare(te, orig, fit(B0+["C"]), fit(B0+mix), yte))


def section2():
    print("\n2. LUCK OF THE FITTING PANEL. Fit on 6 random settings (all their runs, both archs or MLPs only), B0, scored on other MLPs, original filter")
    rng = np.random.default_rng(11)
    key = lambda w: (w["width"], w["alpha"], w["decay"])
    for tag, src, B in (("both archs", both, B0), ("both archs + indicator", both, B0+["mlp"]), ("MLPs only", W, B0)):
        rng = np.random.default_rng(11)
        # Only settings run with both architectures, so the two versions see the same settings.
        S = sorted({key(w) for w in both if w["panel"] != "functional"})
        gains, skipped = [], 0
        for _ in range(200):
            pick = {S[i] for i in rng.choice(len(S), 6, replace=False)}
            a = [w for w in src if key(w) in pick]
            b = [w for w in W if key(w) not in pick]
            ya, yb = (np.array([w["y"] for w in r]) for r in (a, b))
            if len(set(ya)) < 2:
                skipped += 1
                continue
            p, q = (prob(fit_logit(matrix(a, k), ya, 1.0), matrix(b, k)) for k in (B, B+["C"]))
            cells = {}
            for i, w in enumerate(b):
                if orig(w):
                    cells.setdefault(w["cell"], {}).setdefault(w["run"], []).append((p[i]-yb[i])**2-(q[i]-yb[i])**2)
            gains.append(np.mean([np.mean([np.mean(v) for v in c.values()]) for c in cells.values()]))
        q = np.quantile(gains, [.05, .25, .5, .75, .95])
        save[f"random panels {tag}"] = dict(quantiles=q.tolist(), share_positive=float(np.mean(np.array(gains) > 0)), skipped=skipped, above_published=float(np.mean(np.array(gains) >= .0150)))
        print(tag, "gain quantiles 5/25/50/75/95:", np.round(q, 4), "share positive %.2f, share at least +0.0150 %.2f" % (np.mean(np.array(gains) > 0), np.mean(np.array(gains) >= .015)), "one-class panels skipped", skipped)


def section3():
    print("\n3. OTHER WAYS TO USE RANK. MLP only, leave one setting out, filter F, against B2")
    for tag, extra in (("level", ["logK"]), ("level+fall", ["logK", "C"]), ("fall over 200", ["C200"]), ("fall x time, x loss", ["C", "C*t", "C*loss"]),
                       ("all output-rank terms", ["logK", "C", "C200", "C*t", "C*loss", "logK*t", "logK*loss", "logK*logK"])):
        loso(SETS["B2"]+extra, tag)
    for b in ("B0", "B1"):
        show(f"level against {b}", compare(W, F, fold_probs(W, SETS[b], FILTERS["none"]), fold_probs(W, SETS[b]+["C", "logK"], FILTERS["none"]), y))


def section4():
    print("\n4. LEAVE ONE PANEL OUT, MLP only")
    panel = lambda k: fold_probs(W, k, FILTERS["none"], "panel")
    for b in ("B0", "B1", "B2"):
        show(f"panel out {b}", compare(W, F, panel(SETS[b]), panel(SETS[b]+["C"]), y))


def trees(keys):
    x, p = matrix(W, keys), np.zeros(len(W))
    for c in np.unique(cell):
        m = cell != c
        for s in range(5):
            p[~m] += HistGradientBoostingClassifier(max_iter=100, learning_rate=.05, max_leaf_nodes=8, min_samples_leaf=40, max_features=.5, random_state=s).fit(x[m], y[m]).predict_proba(x[~m])[:, 1]/5
    return p


def section5(b):
    k = [q for q in SETS[b] if "*" not in q]
    base = trees(k)
    show(f"trees {b} + C", compare(W, F, base, trees(k+["C"]), y))
    show(f"trees {b} + C, level", compare(W, F, base, trees(k+["C", "logK"]), y))


def section6():
    print("\n6. INDEPENDENT REFIT with scikit-learn, and stronger ridge")
    def sk(keys, c):
        x, p = matrix(W, keys), np.empty(len(W))
        for g in np.unique(cell):
            m = cell != g
            p[~m] = make_pipeline(StandardScaler(), LogisticRegression(C=c, max_iter=5000)).fit(x[m], y[m]).predict_proba(x[~m])[:, 1]
        return p
    for c in (1, .1, .01):
        for b in ("B0", "B2"):
            show(f"sklearn ridge {1/c:g} {b}", compare(W, F, sk(SETS[b], c), sk(SETS[b]+["C"], c), y))


def section7():
    print("\n7. CAN THIS ANALYSIS SEE A REAL GAIN? Planted feature = noise + d x (outcome - baseline probability); and rank shuffled between runs")
    base, rng = fold_probs(W, SETS["B2"], FILTERS["none"]), np.random.default_rng(3)
    for d in (0, .5, 1, 1.5, 2, 3):
        gs = []
        for _ in range(5):
            # One noise draw per run plus one per window, so windows of a run are correlated as real features are.
            run = {r: rng.normal() for r in {w["run"] for w in W}}
            for i, w in enumerate(W):
                w["plant"] = .7*run[w["run"]]+.7*rng.normal()+d*(y[i]-base[i])
            gs.append(compare(W, F, base, fold_probs(W, SETS["B2"]+["plant"], FILTERS["none"]), y)["pooled"])
        save[f"plant {d}"] = gs
        print(f"d={d}: mean gain {np.mean([g['gain'] for g in gs]):+.4f}, intervals above zero {sum(g['ci'][0] > 0 for g in gs)}/5, below zero {sum(g['ci'][1] < 0 for g in gs)}/5")


def shuffled():
    base, rng = fold_probs(W, SETS["B2"], FILTERS["none"]), np.random.default_rng(4)
    runs = {}
    for w in W:
        runs.setdefault(w["run"], {})[w["t"]] = w["C"]
    gs = []
    for _ in range(20):
        names = list(runs)
        donor = dict(zip(names, rng.permutation(names)))
        for w in W:
            v = runs[donor[w["run"]]]
            w["shuf"] = v[min(v, key=lambda t: abs(t-w["t"]))]
        gs.append(compare(W, F, base, fold_probs(W, SETS["B2"]+["shuf"], FILTERS["none"]), y)["pooled"])
    save["shuffled"] = gs
    print(f"shuffled rank, 20 draws: mean gain {np.mean([g['gain'] for g in gs]):+.5f}, intervals above zero {sum(g['ci'][0] > 0 for g in gs)}/20")


def section8():
    print("\n8. OTHER HORIZONS, MLP only, leave one setting out, filter F (forecasts to 1,000 and 2,000)")
    for h in (1000, 2000):
        V = windows(h)
        yv = np.array([w["y"] for w in V])
        for b in ("B0", "B2"):
            a, c = (fold_probs(V, k, FILTERS["none"]) for k in (SETS[b], SETS[b]+["C"]))
            show(f"{h} {b}", compare(V, F, a, c, yv))


def job(j):
    """One independent section. Returns its printout and results."""
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        globals()[j[0]](*j[1:])
    return buffer.getvalue(), save


if __name__ == "__main__":
    jobs = [("section1",), ("section2",), ("section3",), ("section4",), ("section5", "B0"), ("section5", "B1"), ("section5", "B2"),
            ("section6",), ("section7",), ("shuffled",), ("section8",)]
    slow_first = sorted(range(len(jobs)), key=lambda i: jobs[i][0] not in ("section5", "section7"))
    texts, results = {}, {}
    with ProcessPoolExecutor(3) as pool:
        for i, f in [(i, pool.submit(job, jobs[i])) for i in slow_first]:
            texts[i], r = f.result()
            results.update(r)
    print("".join(("\n5. BOOSTED TREES, leave one setting out, mean of 5 seeds\n" if jobs[i] == ("section5", "B0") else "")+texts[i] for i in sorted(texts)))
    (Path(__file__).parent/"challenge.json").write_text(json.dumps(results, indent=1))
