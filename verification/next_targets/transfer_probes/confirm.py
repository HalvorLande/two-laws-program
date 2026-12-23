"""Confirmatory runs. python3 confirm.py p1 | p2   (three single-thread workers). Raw rows go to results_p1.json / results_p2.json."""
import json, sys, time
from multiprocessing import Pool
import torch
BASE = 320000 * 100000

def run1(a):
    from p1_lib import make_task, make_many, close_swap, bayes_rigid, train
    kind, K, ms, learner, kw, block = a; tasks = []; meta = []
    for i, m in enumerate(ms):
        for s in range(24):
            g = torch.Generator().manual_seed(BASE + block * 10**7 + K * 10**5 + i * 1000 + s)
            if kind == "many": t = make_many(K, m, 8, .7, g)
            elif kind == "aware": t = close_swap(make_task(K, m, "random", g))
            else: t = make_task(K, m, kind, g)
            tasks.append(t); meta.append((m, s))
    kw = dict(kw)
    if learner == "linear" or learner == "select": kw.update(lr=3e-2, wd=0.)
    o, _ = train(K, tasks, learner, seed=BASE + block * 10**7 + K, **kw)
    for r, (m, s), t in zip(o, meta, tasks):
        r.update(arm=kind, m_req=m, s=s, long=kw.get("steps", 3000) > 3000)
        if kind == "rigid": r["bayes"] = bayes_rigid(K, t["mask"])
    return o

def jobs1():
    J = []
    for K in range(4, 11):
        ms = sorted({m for m in [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 64, 80, 96] if m < 2**K and m <= 12 * K})
        ev = dict(every=10) if K < 9 else dict(every=50)
        J += [("rigid", K, ms[i::2], l, ev, 1) for l in ("mlp", "linear", "select") for i in (0, 1)]   # split only for speed
    J.append(("rigid", 7, [64, 115], "lookup", {}, 1))
    for K in range(5, 10):
        n = 2**K; fr = [.2, .3, .4, .5, .6, .7, .75, .8, .85, .9, .95]
        J += [(arm, K, [round(n * f) for f in fr[i::3]], "mlp", dict(every=100), 2 + i) for arm in ("random", "aware") for i in range(3)]
        J += [("one", K, [round(n * .5), round(n * .8)], "mlp", dict(every=100), 5), ("rigid", K, [round(n * .5)], "mlp", dict(every=100), 5)]
    J += [("many", 7, [8, 24, 48], "mlp", dict(every=100), 6)]
    J += [("one", K, [round(2**K * .7)], "mlp", dict(steps=20000, wd=w, every=200), 7) for K in (6, 7) for w in (.1, 1.)]
    J += [("rigid", 7, [16, 20, 24, 28], "mlp", dict(steps=20000, wd=1., every=20), 8)]
    return J

CELLS = [("small keep", "half"), ("small break", "half"), ("small keep", "double"), ("small break", "all"),
         ("large keep", "half"), ("large break", "half"), ("large keep", "double"), ("large break", "all")]

def run2(a):
    from p2_lib import make_set, train2, target_rank, dial
    if a[0] == "dial": return dial(a[1], a[2], 8, BASE + 9 * 10**7 + a[3], steps=6000)
    kind, w, K, H, batch, cells, seeds = a; As = []; tag = []
    for c in cells:
        for s in range(seeds):
            A, cl = make_set(K, c[0], c[1], BASE + K * 10**6 + s); As.append(A); tag.append((c, s, cl))
    o, _ = train2(As, w, kind, H=H, seed=BASE + 10**6 * K + 1000 * w + (kind == "bit"), batch=batch, every=1000)
    for r, (c, s, cl), A in zip(o, tag, As):
        r.update(K=K, H=H, set=c[0], frames=c[1], s=s, classes=cl, target_rank=target_rank(A) if K < 4 and w == 16 else None)
    return o

def jobs2():
    N = [("base+antipodal", "all"), ("base+edge", "all")]; J = []
    for part in (CELLS[0:2] + CELLS[4:6], CELLS[2:4] + CELLS[6:8]):   # a batch must have one frame count
        J += [("real", w, 3, 32, 1536, part, 16) for w in range(1, 11)]
        J += [("bit", w, 3, 64, 1536, part, 8) for w in range(5, 15)]
        J += [("real", 16, 3, 64, 1536, part, 16)]
    J += [("real", w, 3, 32, 1536, N, 16) for w in range(1, 11)] + [("bit", w, 3, 64, 1536, N, 8) for w in range(5, 15)] + [("real", 16, 3, 64, 1536, N, 16)]
    J += [(k, w, 2, 32, 1536, N, 16) for k in ("real", "bit") for w in range(1, 7)]
    J += [("real", 10, 4, 128, 3072, [c], 8) for c in CELLS[:4]]
    for j, l in enumerate((1e-5, 3e-5, 1e-4)):
        E = [l * 100 * 10 ** (i / 4) for i in range(9)]; J += [("dial", l, E[i::3], j * 10 + i) for i in range(3)]
    return J

if __name__ == "__main__":
    which = sys.argv[1]; J, f = (jobs1(), run1) if which == "p1" else (jobs2(), run2); t0 = time.time(); rows = []
    with Pool(3) as p:
        for i, r in enumerate(p.imap(f, J, chunksize=1)):
            rows += r; print(f"{i + 1}/{len(J)} {time.time() - t0:.0f}s", flush=True)
    json.dump([{k: (round(v, 5) if isinstance(v, float) else v) for k, v in r.items()} for r in rows], open(f"results_{which}.json", "w"))
