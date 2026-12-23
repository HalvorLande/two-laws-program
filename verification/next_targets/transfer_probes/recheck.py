"""Independent recomputation with none of the shared code: scikit-learn for probe 1, plain nn.Module networks for probe 2."""
import numpy as np, itertools, torch, warnings
from sklearn.neural_network import MLPClassifier
warnings.filterwarnings("ignore"); torch.set_num_threads(1); rng = np.random.default_rng(320999)
K = 7; X = np.array(list(itertools.product([-1, 1], repeat=K))); n = len(X); comp = rule = near = nn = 0; N = 20
for _ in range(N):
    p = rng.permutation(K); s = rng.choice([-1, 1], K); Y = (X[:, p] * s > 0).astype(int); a, b = rng.choice(n, 2, replace=False)
    T = Y.copy(); T[a], T[b] = Y[b], Y[a]; o = [i for i in rng.permutation(n) if i not in (a, b)]; tr = o[:n // 2 - 1] + [a]
    f = MLPClassifier((128,), alpha=1e-3, learning_rate_init=3e-3, max_iter=1500, tol=0, n_iter_no_change=5000, batch_size=len(tr), random_state=int(rng.integers(1e9))).fit(X[tr], T[tr])
    P = f.predict(X); comp += (P[b] == T[b]).all(); rule += (P[b] == Y[b]).all()
    q = [i for i in o[n // 2 - 1:] if (X[i] != X[a]).sum() == 1]; near += sum((P[i] != T[i]).any() for i in q); nn += len(q)
print(f"probe 1, K=7, half the domain: completed {comp}/{N}, rule's answer {rule}/{N}, error next to the exception {near}/{nn}")
K = 3; S = list(itertools.product([0, 1], repeat=K)); ix = {s: i for i, s in enumerate(S)}
fr = [np.array([ix[tuple(s[p[i]] ^ f[i] for i in range(K))] for s in S]) for p in itertools.permutations(range(K)) for f in S]
c = np.array([ix[tuple(1 - v for v in s)] for s in S]); G = [fr[1], fr[13], fr[29]]
def relabel(keep):
    if not keep: return rng.permutation(8)
    h = np.zeros(8, int); r = rng.permutation(4)
    for i in range(4): v = r[i] if rng.random() < .5 else c[r[i]]; h[i] = v; h[c[i]] = c[v]
    return h
def table(keep, frames):
    h = relabel(keep); hi = np.argsort(h); H = [h[g[hi]] for g in G]; return np.array([[p[g[np.argsort(p)]] for g in H] for p in frames])
half = []; seen = set()
for p in fr:
    if tuple(p) not in seen: half.append(p); seen |= {tuple(p), tuple(p[c])}
def fit(A, w):
    F, g, m = A.shape; f, q = [torch.tensor(v.ravel()) for v in np.indices((F, g * m))]; y = torch.tensor(A.reshape(F, -1)[f, q])
    E = torch.nn.Embedding(F, w); D = torch.nn.Embedding(g * m, 32); L = torch.nn.Linear(w, 32); O = torch.nn.Linear(32, m); ps = [*E.parameters(), *D.parameters(), *L.parameters(), *O.parameters()]
    opt = torch.optim.Adam(ps, 1e-2); sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, 2500)
    for _ in range(2500):
        z = O(torch.relu(L(E(f)) + D(q))); l = torch.nn.functional.cross_entropy(z, y); opt.zero_grad(); l.backward(); opt.step(); sch.step()
    return float((O(torch.relu(L(E(f)) + D(q))).argmax(1) == y).float().mean())
for w in (2, 3):
    for nm, keep, frm in (("keep, 24 frames", True, half), ("break, 24 frames", False, half), ("break, 48 frames", False, fr)):
        A = [table(keep, frm) for _ in range(4)]; print(f"probe 2, w={w}, {nm}: distinct {[len({t.tobytes() for t in a}) for a in A]}, accuracy {[round(fit(a, w), 3) for a in A]}", flush=True)
