"""Diagnostic measurements. No outcome arguments or model updates."""
import math

import torch
from torch.nn import functional as F

from .data import labels
from .model import P


def rank(h):
    h = h.double()
    s = torch.linalg.svdvals(h - h.mean(0))
    if not s.sum():
        return None
    q = s[s > 0] / s.sum()
    return float(torch.exp(-(q * q.log()).sum()))


def accuracy(logits, y):
    return float((logits.argmax(1) == y).double().mean())


def bits(logits, y):
    return float(F.cross_entropy(logits, y)) / math.log(2)


def decoder(x, y, z, cfg):
    """Fixed-budget multinomial logistic regression from zero, full batch."""
    x, z = x.detach(), z.detach()
    center = x.mean(0)
    scale = (x - center).square().mean().sqrt().clamp_min(1e-8)
    x, z = (x - center) / scale, (z - center) / scale
    w = x.new_zeros(x.size(1), P)
    b = x.new_zeros(P)
    target = F.one_hot(y, P)
    for _ in range(cfg["probe_steps"]):
        residual = ((x @ w + b).softmax(1) - target) / len(y)
        w -= cfg["probe_lr"] * (x.T @ residual + cfg["probe_l2"] * w)
        b -= cfg["probe_lr"] * residual.sum(0)
    return x @ w + b, z @ w + b


def spectrum(embedding, k):
    energy = torch.fft.rfft(embedding, dim=0).abs().square().sum(1)[1:]
    top, indices = energy.topk(k)
    return indices + 1, float(top.sum() / energy.sum().clamp_min(1e-20))


def restrict(logits, indices):
    """Project class logits onto conjugate pairs of selected frequencies."""
    z = torch.fft.rfft(logits, dim=1)
    part = torch.zeros_like(z)
    part[:, indices] = z[:, indices]
    kept = torch.fft.irfft(part, n=logits.size(1), dim=1)
    return kept, logits - kept


def vector_norm(tensors):
    return float(torch.linalg.vector_norm(torch.cat([x.flatten() for x in tensors])))


def measure(m, data, cfg):
    x, f, s = (data[k] for k in ("train", "fit", "score"))
    y, yf, ys = map(labels, (x, f, s))
    train = m(x)
    loss = F.cross_entropy(train, y)
    grad = torch.autograd.grad(loss, tuple(m.parameters()))
    with torch.no_grad():
        h, z = m.hidden(f), m.hidden(s)
        logits = m.head(z)
        k = rank(z)
        diagnostic = bits(logits, ys)
        gain = math.log2(P) - diagnostic
        modes, concentration = spectrum(m.embed.weight[:P], cfg["fourier_k"])
        kept, excluded = restrict(logits, modes)
        _, residual = restrict(train, modes)
        hit = train.gather(1, y[:, None]).flatten()
        other = train.masked_fill(F.one_hot(y, P).bool(), -torch.inf).amax(1)
        fit_logits, probe = decoder(h, yf, z, cfg)
        return dict(train_acc=accuracy(train, y), train_loss=float(loss)/math.log(2),
                    native=accuracy(logits, ys), diagnostic=diagnostic,
                    margin=float((hit-other).mean()), gradient=vector_norm(grad),
                    norm=vector_norm(m.parameters()), fourier=concentration,
                    modes=modes.tolist(), restricted=bits(kept, ys),
                    excluded=bits(excluded, ys), excluded_train=bits(residual, y),
                    rank=k, gain=gain, ratio=gain/k if k else None,
                    probe=accuracy(probe, ys), probe_fit=accuracy(fit_logits, yf))
