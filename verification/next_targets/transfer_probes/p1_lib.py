"""Probe 1: rigid signed permutations versus a rule with one swapped pair. Many networks trained at once.

Networks train on their own rows only; every `every` steps they are scored on the whole domain {-1,1}^K. Learners:
  mlp       one hidden ReLU layer on the K input bits
  lookup    the same MLP on one-hot inputs (cannot share anything between inputs except output bias)
  linear    logistic linear map (right functional form, no sparsity)
  select    each output softly selects one of the 2K literals (the signed-permutation symmetry built in)
"""
import math, torch
torch.set_num_threads(1)  # callers run at most three single-thread processes

def domain(K):
    x = torch.arange(2 ** K)
    return 1.0 - 2.0 * ((x[:, None] >> torch.arange(K)) & 1).float()

def make_task(K, m, arm, gen):
    """arm: rigid | none | one | both | random  -> target (n,K), train mask, a, b.
    none/one/both: a rule with one swapped pair, of which 0/1/2 inputs are in training. random: pair may fall anywhere."""
    n = 2 ** K; X = domain(K)
    perm = torch.randperm(K, generator=gen); sg = 1.0 - 2.0 * torch.randint(0, 2, (K,), generator=gen).float()
    Y = X[:, perm] * sg
    ab = torch.randperm(n, generator=gen)[:2]; a, b = int(ab[0]), int(ab[1])
    order = torch.randperm(n, generator=gen)
    mask = torch.zeros(n)
    if arm in ("rigid", "random"):
        mask[order[:m]] = 1
    else:
        rest = order[(order != a) & (order != b)]
        k = {"none": 0, "one": 1, "both": 2}[arm]
        mask[rest[: min(m - k, n - 2)]] = 1
        if k >= 1: mask[a] = 1
        if k == 2: mask[b] = 1
    T = Y.clone()
    if arm != "rigid": T[a], T[b] = Y[b].clone(), Y[a].clone()
    return dict(rule=Y, target=T, mask=mask, a=a, b=b)

def make_many(K, full, half, frac, gen):
    """a rule with `full` swapped pairs shown completely, `half` pairs with one side hidden, and frac of ordinary inputs shown.
    Here the training data itself is evidence that exceptions come in swaps."""
    n = 2 ** K; t = make_task(K, 2, "rigid", gen); Y = t["rule"]; T = Y.clone(); mask = torch.zeros(n)
    o = torch.randperm(n, generator=gen); r = full + half; A, B, rest = o[:r], o[r:2 * r], o[2 * r:]
    T[A], T[B] = Y[B].clone(), Y[A].clone()
    mask[A] = 1; mask[B[:full]] = 1; mask[rest[: round(frac * len(rest))]] = 1
    return dict(rule=Y, target=T, mask=mask, a=int(A[-1]), b=int(B[-1]))

def close_swap(t):
    """swap-aware learner: whenever one side of the pair is in training, add the other side (what a learner that knows the
    rule and knows that exceptions are swaps could work out)."""
    if t["mask"][t["a"]] + t["mask"][t["b"]] > 0: t["mask"][t["a"]] = t["mask"][t["b"]] = 1
    return t

def bayes_rigid(K, mask):
    """Best possible chance of exact recovery of a signed permutation from these rows: 1 / (number of consistent rules)."""
    X = domain(K)[mask.bool()]
    if len(X) == 0: return 1 / (2 ** K * math.factorial(K))
    Z = X * X[:1]  # columns modulo complement, given the first row fixes every sign
    cols = {}
    for j in range(K): cols[tuple((X[:, j] * X[0, j]).tolist())] = cols.get(tuple((X[:, j] * X[0, j]).tolist()), 0) + 1
    v = 1
    for c in cols.values(): v *= math.factorial(c)
    return 1 / v

def train(K, tasks, learner="mlp", H=128, steps=3000, lr=3e-3, wd=0.1, seed=0, init=1.0, every=20):
    g = torch.Generator().manual_seed(seed)
    B, n = len(tasks), 2 ** K
    X = torch.eye(n) if learner == "lookup" else domain(K)
    d = X.shape[1]
    T = torch.stack([t["target"] for t in tasks]); R = torch.stack([t["rule"] for t in tasks]); M = torch.stack([t["mask"] for t in tasks])
    a = torch.tensor([t["a"] for t in tasks]); b = torch.tensor([t["b"] for t in tasks])
    U = lambda *s, f: (torch.rand(*s, generator=g) * 2 - 1) * (init / math.sqrt(f))
    if learner in ("mlp", "lookup"):
        P = [U(B, d, H, f=d), U(B, 1, H, f=d), U(B, H, K, f=H), torch.zeros(B, 1, K)]
        f = lambda Z: torch.baddbmm(P[3], torch.relu(torch.baddbmm(P[1], Z, P[0])), P[2])
    elif learner == "linear":
        P = [U(B, d, K, f=d), torch.zeros(B, 1, K)]
        f = lambda Z: torch.baddbmm(P[1], Z, P[0])
    else:
        P = [0.01 * torch.randn(B, 2 * K, K, generator=g)]
        f = lambda Z: 5 * torch.bmm(torch.cat([Z, -Z], 2), torch.softmax(P[0], 1))
    for p in P: p.requires_grad_(True)
    opt = torch.optim.AdamW(P, lr=lr, weight_decay=wd)
    mm = int(M.sum(1).max())
    idx = torch.argsort(-M, dim=1, stable=True)[:, :mm]              # training rows first, then padding with zero weight
    w = torch.gather(M / M.sum(1, keepdim=True), 1, idx)
    Xt = X[idx]; Tt = torch.gather(T, 1, idx[:, :, None].expand(-1, -1, K)); XB = X.expand(B, n, d)
    # ordinary unseen inputs: not in training and not part of the swapped pair (all unseen inputs for rigid tasks)
    ex = (T != R).any(-1).float()
    O = (1 - M) * (1 - ex); nO = O.sum(1)
    t_fit = torch.full((B,), -1); t_gen = torch.full((B,), -1); at_fit = torch.full((B,), float("nan"))
    curve = []
    i = torch.arange(B)
    for s in range(steps + 1):
        if s % every == 0 or s == steps:
            with torch.no_grad():
                L = f(XB)
                ok = ((L > 0) == (T > 0)).all(-1).float()
                tr = (ok * M).sum(1) / M.sum(1); un = torch.where(nO > 0, (ok * O).sum(1) / nO.clamp(min=1), torch.ones(B))
                new = (t_fit < 0) & (tr == 1); at_fit[new] = un[new]; t_fit[new] = s
                t_gen[(t_gen < 0) & (un >= .95)] = s
                if s == 0: un0 = un.clone()
                if s % (every * 10) == 0: curve.append(un.clone())
        if s == steps: break
        loss = (torch.nn.functional.softplus(-f(Xt) * Tt).mean(-1) * w).sum()
        opt.zero_grad(set_to_none=True); loss.backward(); opt.step()
    with torch.no_grad():
        okr = ((L > 0) == (R > 0)).all(-1).float()
        dist = ((K - domain(K)[a] @ domain(K).T) / 2).round().long()
        out = []
        for j in range(B):
            r = dict(K=K, m=int(M[j].sum()), learner=learner, t_fit=int(t_fit[j]), t_gen=int(t_gen[j]), at_fit=float(at_fit[j]),
                     train=float(tr[j]), unseen=float(un[j]), untrained=float(un0[j]), exact=bool(ok[j].all()), rule_all=bool((okr[j] + ex[j] > 0).all()),
                     a_ok=bool(ok[j, a[j]]), b_ok=bool(ok[j, b[j]]), b_rule=bool(okr[j, b[j]]), a_rule=bool(okr[j, a[j]]), a_in=bool(M[j, a[j]]), b_in=bool(M[j, b[j]]))
            h = (M[j] == 0) & (ex[j] > 0)   # hidden exceptional inputs: does the network give the swapped answer, or the rule's?
            r["hid_n"] = int(h.sum()); r["hid_swap"] = float(ok[j][h].mean()) if h.any() else None; r["hid_rule"] = float(okr[j][h].mean()) if h.any() else None
            e = []
            for dd in range(1, 5):
                q = O[j].bool() & (dist[j] == dd); e.append([int(q.sum()), float(1 - ok[j][q].mean()) if q.any() else None])
            r["err_by_dist"] = e
            out.append(r)
    return out, torch.stack(curve)
