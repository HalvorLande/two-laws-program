"""Independent check with separate code: a plain PyTorch module, torch.optim.AdamW, one network at a time, on the CPU, new seeds and new data.
Usage: recheck.py SEEDS [WORKERS]. Prints how many networks lose over half their accuracy without the second attention layer."""
import json
import math
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import torch
from torch import nn

N, K, D = 128, 16, 32


class Block(nn.Module):
    def __init__(self):
        super().__init__()
        self.n, self.m = nn.LayerNorm(D, bias=False), nn.LayerNorm(D, bias=False)
        self.q, self.k, self.v, self.o = [nn.Linear(D, D, bias=False) for _ in range(4)]
        self.up, self.down = nn.Linear(D, 4*D, bias=False), nn.Linear(4*D, D, bias=False)

    def forward(self, x, off=False):
        if not off:
            h = self.n(x)
            w = self.q(h)@self.k(h).transpose(1, 2)/math.sqrt(D)
            w = w.masked_fill(torch.ones(x.shape[1], x.shape[1], dtype=torch.bool).triu(1), -math.inf).softmax(-1)
            x = x+self.o(w@self.v(h))
        return x+self.down(nn.functional.gelu(self.up(self.m(x))))


class Net(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb, self.one, self.two = nn.Embedding(N+1, D), Block(), Block()
        self.norm, self.head = nn.LayerNorm(D, bias=False), nn.Linear(D, N, bias=False)
        for q in self.parameters():
            if q.dim() == 2:
                nn.init.normal_(q, std=.01)

    def forward(self, t, off=False):
        return self.head(self.norm(self.two(self.one(self.emb(t)), off)))[:, -K:]


def data(size, g):
    x = torch.stack([torch.randperm(N, generator=g)[:K] for _ in range(size)])
    y = x.sort(1).values
    return torch.cat([x, torch.full((size, 1), N), y[:, :-1]], 1), y


def one(job):
    seed, arm = job
    torch.set_num_threads(1)
    torch.manual_seed(seed)
    net, c = Net(), 2.5
    if arm in ("one", "two"):
        with torch.no_grad():
            b = getattr(net, arm)
            for w, s in ((b.q, c), (b.k, 1/c), (b.v, c), (b.o, 1/c)):
                w.weight.mul_(s)
    opt = torch.optim.AdamW([dict(params=[q for q in net.parameters() if q.dim() == 2], weight_decay=.1),
                             dict(params=[q for q in net.parameters() if q.dim() == 1], weight_decay=0.)], lr=.03, betas=(.9, .95))
    g = torch.Generator().manual_seed(seed+7)
    for t in range(400):
        for h in opt.param_groups:
            h["lr"] = .03*min(1, (t+1)/200)*.5*(1+math.cos(math.pi*t/4000))
        x, y = data(256, g)
        opt.zero_grad()
        nn.functional.cross_entropy(net(x).flatten(0, 1), y.flatten()).backward()
        opt.step()
    x, y = data(1024, torch.Generator().manual_seed(3))
    with torch.no_grad():
        return [float((net(x, off).argmax(-1) == y).all(1).float().mean()) for off in (False, True)]


if __name__ == "__main__":
    seeds, workers = int(sys.argv[1]), int((sys.argv+["3"])[2])
    jobs = [(s, a) for s in range(102000, 102000+seeds) for a in ("base", "one", "two")]
    with ProcessPoolExecutor(workers) as pool:
        res = dict(zip(jobs, pool.map(one, jobs)))
    two = {a: [res[s, a][1] < .5*res[s, a][0] for s in range(102000, 102000+seeds)] for a in ("base", "one", "two")}
    print("two-stage of", seeds, {a: sum(v) for a, v in two.items()}, "| mean sequence accuracy", round(sum(r[0] for r in res.values())/len(res), 3))
    Path(__file__).with_name("recheck.json").write_text(json.dumps([[*k, *v] for k, v in res.items()])+"\n")
