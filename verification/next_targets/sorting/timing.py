"""Seconds per update on this Mac's GPU for R networks at once and batch size B (N = 128, K = 16, width 64)."""
import sys, time, torch
from model import initial, train
for R, B in [tuple(map(int, a.split("x"))) for a in sys.argv[1:]]:
    p = {k: q.to("mps") for k, q in initial(range(R), 128, 64).items()}
    train(p, 3, 1000, size=B); torch.mps.synchronize()
    n = max(4, 40960//(R*B)); t = time.time(); train(p, n, 1000, size=B); torch.mps.synchronize()
    s = (time.time()-t)/n
    print(f"R={R} B={B}: {s*1000:.1f} ms per update, {s*1000/R:.1f} ms per network, 10k updates per network {s*1e4/R/60:.1f} min", flush=True)
