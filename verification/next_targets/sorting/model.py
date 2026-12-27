"""The two-layer sorting transformer of Gatmiry et al. (arXiv 2610.26974), trained as a batch of R independent networks at once.

Published: one head per layer, no positions, pre-LayerNorm nanoGPT blocks with an MLP, AdamW at .03, cosine schedule, N = 128 values,
16 of them per sequence without repeats, then SEP and the sorted list. Not published, so assumed here (nanoGPT defaults): width 64, GELU MLP of
4x width, no biases, untied unembedding, weight decay .1 on matrices only, betas .9 and .95, clipping off.

Exact rescaling (Kim, arXiv 2610.18085). In layer l, query weights * q, key weights / q, value weights * v, attention output weights / v.
The function is unchanged. AdamW on the rescaled network equals AdamW on the original one with that block's rate multiplied by 1/s, its decay by s and
its epsilon by s, where s is the block's factor, so the decay per update (rate * decay) stays the same.
"""
import math

import torch
import torch.nn.functional as F

BLOCKS = ("q", "k", "v", "o", "up", "down")


def initial(seeds, vocab, width, sigma=(.01, .01), layers=2):
    """Dict of parameters with a leading run dimension. Drawn on the CPU so that a seed means the same on every device."""
    runs = []
    for s in seeds:
        g = torch.Generator().manual_seed(s)
        n = lambda a, b, sd: torch.randn(a, b, generator=g)*sd
        p = {"emb": n(vocab+1, width, .01), "head": n(width, vocab, .01)}
        for l in range(layers):
            for k in ("q", "k", "v", "o"):
                p[f"{k}{l}"] = n(width, width, sigma[l])
            p[f"up{l}"], p[f"down{l}"] = n(width, 4*width, sigma[l]), n(4*width, width, sigma[l])
            p[f"n{l}"], p[f"m{l}"] = torch.ones(width), torch.ones(width)
        p["nf"] = torch.ones(width)
        runs.append(p)
    return {k: torch.stack([r[k] for r in runs]) for k in runs[0]}


def factors(qk=(1., 1.), vo=(1., 1.)):
    """Block name to scale factor s, for per-layer query-key and value-output rescaling."""
    out = {}
    for l, (q, v) in enumerate(zip(qk, vo)):
        out |= {f"q{l}": q, f"k{l}": 1/q, f"v{l}": v, f"o{l}": 1/v}
    return out


def rescale(p, s):
    """s maps block name to a float or an (R,) tensor."""
    return {k: q*torch.as_tensor(s[k], dtype=q.dtype, device=q.device).reshape(-1, *[1]*(q.dim()-1)) if k in s else q.clone() for k, q in p.items()}


def norm(x, gain):
    return F.layer_norm(x, x.shape[-1:])*gain[:, None]


def forward(p, tokens, layers=2, drop=(), last=None):
    """tokens (R,B,T). Layers in `drop` lose their attention. Returns logits (R,B,T',V) for the last `last` positions."""
    R, B, T = tokens.shape
    x = torch.stack([p["emb"][r][tokens[r]] for r in range(R)]) if R > 1 else p["emb"][0][tokens[0]][None]
    d = x.shape[-1]
    x = x.reshape(R, B*T, d)
    mask = torch.ones(T, T, dtype=torch.bool, device=x.device).tril()
    for l in range(layers):
        if l not in drop:
            h = norm(x, p[f"n{l}"])
            q, k, v = [(h@p[f"{b}{l}"]).reshape(R*B, 1, T, d) for b in "qkv"]
            a = F.scaled_dot_product_attention(q, k, v, attn_mask=mask)
            x = x+a.reshape(R, B*T, d)@p[f"o{l}"]
        x = x+F.gelu(norm(x, p[f"m{l}"])@p[f"up{l}"])@p[f"down{l}"]
    if last:
        x = x.reshape(R, B, T, d)[:, :, -last:].reshape(R, B*last, d)
    return (norm(x, p["nf"])@p["head"]).reshape(R, B, last or T, -1)


def batch(gen, runs, size, vocab, length, device):
    """Input x, SEP, sorted x without its last value; targets are the sorted values. All runs get their own data."""
    x = torch.rand(runs, size, vocab, generator=gen, device=device).argsort(-1)[..., :length]
    y = x.sort(-1).values
    sep = torch.full_like(x[..., :1], vocab)
    return torch.cat([x, sep, y[..., :-1]], -1), y


def rate(t, total, peak=.03, warm=200):
    return peak*min(1, (t+1)/warm)*.5*(1+math.cos(math.pi*min(1, t/total)))


def train(p, steps, total, size=1024, vocab=128, length=16, peak=.03, warm=200, decay=.1, eps=1e-8, betas=(.9, .95), comp=None, seed=0,
          opt="adamw", watch=None, every=250, layers=2, seeds=None):
    """`comp` maps block name to the factor s whose effect it undoes: rate*s, decay/s, eps/s. Adam's update for one block is per element,
    so runs in a batch do not interact. Loss is summed over runs. With `seeds`, run j gets the data of run j modulo seeds: every arm sees the same batches."""
    dev = p["emb"].device
    p = {k: q.clone().requires_grad_() for k, q in p.items()}
    m, w = {k: torch.zeros_like(q) for k, q in p.items()}, {k: torch.zeros_like(q) for k, q in p.items()}
    gen = torch.Generator(device=dev).manual_seed(seed)
    R, (b1, b2) = len(p["emb"]), betas
    comp = {k: torch.as_tensor(s, dtype=p["emb"].dtype, device=dev).reshape(-1, 1, 1) for k, s in (comp or {}).items()}
    log = []
    for t in range(steps):
        x, y = [q.repeat(R//(seeds or R), 1, 1) for q in batch(gen, seeds or R, size, vocab, length, dev)]
        logits = forward(p, x, layers, last=length)
        loss = F.cross_entropy(logits.reshape(-1, vocab), y.reshape(-1), reduction="sum")/(size*length)
        grads = torch.autograd.grad(loss, list(p.values()))
        lr = rate(t, total, peak, warm)
        with torch.no_grad():
            for (k, q), g in zip(p.items(), grads):
                s = comp.get(k, 1.)
                shrink = 1-lr*decay if q.dim() == 3 else 1.       # rate*s times decay/s
                if opt == "sgd":
                    q.mul_(shrink).sub_(lr*s*s*g)
                    continue
                m[k].mul_(b1).add_(g, alpha=1-b1)
                w[k].mul_(b2).addcmul_(g, g, value=1-b2)
                q.mul_(shrink).sub_(lr*s*(m[k]/(1-b1**(t+1)))/((w[k]/(1-b2**(t+1))).sqrt()+eps/s))
            if watch and (t+1) % every == 0:
                log.append(watch(t+1, p))
    return {k: q.detach() for k, q in p.items()}, log


@torch.no_grad()
def accuracy(p, vocab=128, length=16, drop=(), size=512, seed=1, layers=2, seeds=None):
    """Per run: share of tokens right, and share of sequences with every token right (true prefix given)."""
    dev = p["emb"].device
    R = len(p["emb"])
    x, y = [q.repeat(R//(seeds or R), 1, 1) for q in batch(torch.Generator(device=dev).manual_seed(seed), seeds or R, size, vocab, length, dev)]
    ok = forward(p, x, layers, drop, last=length).argmax(-1) == y
    return ok.float().mean((1, 2)).tolist(), ok.all(-1).float().mean(1).tolist()
