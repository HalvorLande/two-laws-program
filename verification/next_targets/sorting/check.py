"""Exactness of the rescaling: same function, same path once compensated, different path when not. Float64 on the CPU, small network."""
import torch
from model import accuracy, batch, factors, forward, initial, rescale, train

torch.set_default_dtype(torch.float64)
torch.set_num_threads(3)
V, K, D = 16, 6, 16
p = initial([0, 1], V, D)
p = {k: q.double() for k, q in p.items()}
x, y = batch(torch.Generator().manual_seed(5), 2, 64, V, K, "cpu")
gap = lambda a, b: float((forward(a, x)-forward(b, x)).abs().max())
kw = dict(steps=300, total=600, size=64, vocab=V, length=K, warm=20)
base = train(p, **kw)[0]
for name, s in {"QK layer 1 x8": factors(qk=(8, 1)), "VO layer 2 x8": factors(vo=(1, 8)), "all x1/8": factors((1/8, 1/8), (1/8, 1/8))}.items():
    r = rescale(p, s)
    print(name, "| start", gap(p, r), "| after 300 updates: compensated", gap(base, train(r, comp=s, **kw)[0]), "plain", gap(base, train(r, **kw)[0]))
# SGD: the compensation is s^2.
sg = dict(kw, opt="sgd", peak=1., decay=0.)
s = factors(qk=(4, 1), vo=(1, 4))
b, r = train(p, **sg)[0], rescale(p, s)
print("sgd | compensated", gap(b, train(r, comp=s, **sg)[0]), "plain", gap(b, train(r, **sg)[0]))
