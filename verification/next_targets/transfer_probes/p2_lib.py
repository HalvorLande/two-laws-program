"""Probe 2: a network reads a hidden frame through a bottleneck of width w and answers queries (generator, state).
Real bottleneck: w real numbers per frame. Bit bottleneck: w bits per frame (hard sign, straight-through gradient)."""
import math, random, torch
from p2_groups import *
torch.set_num_threads(1)

def wreath_frame(K, rng): return rand_h(K, rng, True)

def make_set(K, name, frames_mode, seed):
    """answers tensor [frames, 4 generators, n states]. frames_mode:
    all     every signed permutation (2^K K! frames)
    half    one of each pair {pi, pi c}: complement-breaking sets then have no extra latent state
    double  half, plus as many new complement-commuting frames, so symmetric sets have twice as many latent states"""
    rng = random.Random(seed); G = gens(K, name, rng); fr = signed(K); n = 2 ** K
    c = tuple(n - 1 - s for s in range(n))
    if frames_mode != "all":
        half = []; seen = set()
        rng.shuffle(fr)
        for p in fr:
            if p not in seen: half.append(p); seen.add(p); seen.add(comp(p, c))
        fr = half
        if frames_mode == "double":
            key = lambda p: tuple(comp(comp(p, g), inv(p)) for g in G); ks = {key(p) for p in fr}; N = 2 * len(fr)
            while len(fr) < N:
                p = wreath_frame(K, rng); k = key(p)
                if k not in ks: ks.add(k); fr.append(p)
    A = table(fr, G); cl = len({tuple(t) for t in A})
    return torch.tensor(A), cl

def target_rank(A):
    """rank of the correct answers as a matrix frames x (query, answer), after centring: fixed by the task, not learned"""
    n = A.shape[-1]; M = torch.nn.functional.one_hot(A, n).double().reshape(len(A), -1); M = M - M.mean(0)
    return int(torch.linalg.matrix_rank(M))

def erank(M):  # entropy effective rank and participation ratio of a centred matrix
    s = torch.linalg.svdvals(M - M.mean(-2, keepdim=True)) ** 2; p = s / s.sum(-1, keepdim=True)
    ent = torch.exp(-(p * torch.log(p.clamp(min=1e-30))).sum(-1)); return ent, 1 / (p ** 2).sum(-1)

def train2(As, w, kind="real", H=64, steps=3000, lr=5e-3, wd=0.01, seed=0, batch=1536, every=250, qweight=None, l2=0.):
    """As: list of answer tensors of equal shape, one network each."""
    g = torch.Generator().manual_seed(seed); A = torch.stack(As); B, F, Q, n = A.shape
    Y = A.reshape(B, F, Q * n); q = Q * n
    U = lambda *s, f: (torch.rand(*s, generator=g) * 2 - 1) / math.sqrt(f)
    E = torch.randn(B, F, w, generator=g); W = U(B, w, H, f=w + 2) * 1.0; D = U(B, q, H, f=w + 2)
    V = U(B, H, n, f=H); b = torch.zeros(B, q, n) * 1.0; P = [E, W, D, V, b]
    for p in P: p.requires_grad_(True)
    opt = torch.optim.AdamW(P, lr=lr, weight_decay=wd); bi = torch.arange(B)[:, None]
    qw = torch.ones(B, q) if qweight is None else qweight     # per network, per query
    l2 = torch.as_tensor(l2, dtype=torch.float32).expand(B)
    def code(soft):
        if kind == "real": return E
        t = torch.tanh(E * 1.0); return t if soft else torch.where(E > 0, 1., -1.) + t - t.detach()
    def logits(z, fi, qi):  # one row index set shared by all networks
        h = torch.relu(torch.bmm(z, W)[:, fi] + D[:, qi]); return torch.baddbmm(b[:, qi], h, V)
    allf = torch.arange(F).repeat_interleave(q); allq = torch.arange(q).repeat(F)
    def full():
        with torch.no_grad():
            z = code(False); L = []
            for s in range(0, F * q, 8192): L.append(logits(z, allf[s:s + 8192], allq[s:s + 8192]))
            return torch.cat(L, 1)
    R = F * q; first = torch.full((B,), -1); acc0 = None
    for s in range(steps + 1):
        if s % every == 0:
            acc = (full().argmax(-1) == Y.reshape(B, -1)).float().mean(1); acc0 = acc if acc0 is None else acc0
            first[(first < 0) & (acc >= .99)] = s
            if s == steps: break
        for gr in opt.param_groups: gr["lr"] = lr * min(1, 2 * (1 - s / steps) + .02)
        if R <= batch: fi, qi = allf, allq
        else: r = torch.randint(0, R, (batch,), generator=g); fi, qi = allf[r], allq[r]
        L = logits(code(False), fi, qi); y = Y[:, fi, qi]
        ce = torch.nn.functional.cross_entropy(L.reshape(-1, n), y.reshape(-1), reduction="none").view(B, -1)
        loss = (ce * qw[:, qi]).mean(1).sum()
        if l2.any(): loss = loss + (l2 * sum((p ** 2).flatten(1).sum(1) for p in P[:4])).sum()
        opt.zero_grad(set_to_none=True); loss.backward(); opt.step()
    with torch.no_grad():
        z = code(False); C = torch.bmm(z, W) * V.norm(dim=2)[:, None]   # unchanged when a hidden unit is rescaled or z is remapped
        he, hp = erank(C); L = full(); pr = torch.softmax(L, -1).view(B, F, -1); oe, op = erank(pr)
    return [dict(w=w, kind=kind, acc=float(acc[i]), acc0=float(acc0[i]), first99=int(first[i]), hid_erank=float(he[i]), hid_pr=float(hp[i]),
                 out_erank=float(oe[i]), out_pr=float(op[i])) for i in range(B)], L.view(B, F, Q, n, n)

def dial(l2, eps, seeds, seed, K=3, w=4, H=64, steps=4000):
    """base set plus the complement-breaking edge swap, whose queries carry loss weight eps, under an explicit L2 price.
    S = mean over sign-dependent queries of P(right answer) - P(answer that is right for the complementary frame).
    S = 0 exactly when the code ignores the sign bit, 1 when it uses it with certainty."""
    A, _ = make_set(K, "base+edge", "all", 0); n = 2 ** K; tag = [e for e in eps for _ in range(seeds)]
    qw = torch.ones(len(tag), 4 * n); qw[:, 3 * n:] = torch.tensor(tag)[:, None]
    _, L = train2([A] * len(tag), w, "real", H=H, seed=seed, steps=steps, wd=0., l2=l2, qweight=qw, every=steps)
    fr = signed(K); ix = {p: i for i, p in enumerate(fr)}; c = tuple(n - 1 - s for s in range(n))
    par = torch.tensor([ix[comp(p, c)] for p in fr]); Y = A[:, 3]; dep = Y != Y[par]
    P = torch.softmax(L, -1)[:, :, 3]; g = lambda T: P.gather(-1, T[None, :, :, None].expand(len(tag), -1, -1, 1))[..., 0][:, dep]
    S = g(Y) - g(Y[par]); base = (L[:, :, :3].argmax(-1) == A[None, :, :3]).float().mean((1, 2, 3))
    return [dict(l2=l2, eps=tag[i], S=float(S[i].mean()), S_q=torch.quantile(S[i], torch.tensor([.1, .5, .9])).tolist(),
                 sign_acc=float((L[i, :, 3].argmax(-1) == Y)[dep].float().mean()), base_acc=float(base[i])) for i in range(len(tag))]
