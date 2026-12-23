"""Sprint 2, turn 21. Break one clause of the three laws and keep the others.

Part 1  Can all clauses hold at once? Exactly: no. As far as a finite viewpoint can tell: yes.
Part 2  "What does not touch shares nothing" does not follow from the others.
Part 3  One thing: worlds that break exactly one clause.
Part 4  Places, moments and speeds: worlds that break exactly one clause.
Part 5  The whole: worlds that break exactly one clause. And one clause that is not needed.
Part 6  Old black holes: how many ways can a hole be, seen from outside?

Run:  python -B -X utf8 -W error s2_t021_one_clause_at_a_time.py [seed]
"""
import sys
from itertools import combinations

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 21
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def table(names, worlds, expected):
    """Print which clauses hold in which world. True if each world breaks exactly the expected one."""
    ok = True
    for w, row in worlds.items():
        broken = [n for n, r in zip(names, row) if not r]
        ok &= broken == expected[w]
        print(f"         {w:34s} breaks: {', '.join(broken) or 'nothing'}")
    return ok


def entropy(p):
    p = p[p > 1e-14]
    return float(-(p * np.log2(p)).sum())


print("--- 1. All at once?")
D, a = 200, .05
size = np.diag(np.exp(a * np.arange(D)))                           # sizes from the smallest to the whole room
stretch = np.roll(np.eye(D), 1, axis=0)                            # one small change of speed: every size grows by the same factor
exact = np.linalg.norm(stretch @ size @ stretch.T - np.exp(-a) * size) / np.linalg.norm(size)
state = np.exp(-(np.arange(D) - D / 2) ** 2 / (2 * 5. ** 2))
state /= np.linalg.norm(state)
seen = {}
for s in (1, 40, 60, 100, 120):
    out = np.linalg.matrix_power(stretch, s) @ state
    seen[s] = abs(out @ size @ out / (state @ size @ state) / np.exp(a * s) - 1)
same_trace = abs(np.trace(stretch @ size @ stretch.T) / np.trace(size) - 1)
check("In a finite room no change of speed can stretch all sizes alike", exact > .1 and same_trace < 1e-12, "the sum of all sizes cannot change")
check("But a viewpoint far from both ends cannot tell, until it has been stretched to the size of the room",
      seen[1] < 1e-9 and seen[40] < 1e-9 and seen[60] < 1e-9 and seen[100] > .3 and seen[120] > .9,
      ", ".join(f"after {k}: {v:.0e}" for k, v in seen.items()))

print("--- 2. Not touching")
n = 10
psi = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
psi /= np.linalg.norm(psi)


def S(sites, v=psi, dims=(2,) * n):
    sites = list(sites)
    if not sites or len(sites) == len(dims):
        return 0.
    m = np.moveaxis(v.reshape(dims), sites, range(len(sites))).reshape(int(np.prod([dims[i] for i in sites])), -1)
    return entropy(np.linalg.svd(m, compute_uv=False) ** 2)


one = [S([i]) for i in range(n)]
two = [S([i]) + S([j]) - S([i, j]) for i, j in combinations(range(n), 2)]
half = [S([0, *c]) + S([1, *c]) - S(c) - S([0, 1, *c]) for c in combinations(range(2, n), 4)]
grow = [S(range(k)) for k in range(n + 1)]
check("A settled whole can leave every place and every two places completely open, neighbours or not, and still share by volume",
      min(one) > .98 and max(two) < .05 and all(abs(grow[k] - min(k, n - k)) < .8 for k in range(n + 1)) and all(abs(grow[k] - grow[n - k]) < 1 for k in range(n + 1)),
      "entropy of 0 to 10 places: " + ", ".join(f"{g:.1f}" for g in grow))
check("In that world two places share a lot as soon as enough is known about the rest. So contact must be a clause of its own", min(half) > .8, f"at least {min(half):.2f} bits, against at most {max(two):.2f} when nothing is known")

print("--- 3. One thing")


def traceless(ms):
    n = len(ms[0])
    return [m - np.trace(m) / n * np.eye(n) for m in ms]


def basis(ms, tol=1e-9):
    M = np.array([np.r_[m.real.ravel(), m.imag.ravel()] for m in ms])
    _, s, vh = np.linalg.svd(M, full_matrices=False)
    k = ms[0].size
    return [(v[:k] + 1j * v[k:]).reshape(ms[0].shape) for v in vh[s > tol]]


def natural(gens, V):
    """Number of linear maps from states to small changes that look the same however described."""
    co = lambda B, m: np.array([np.vdot(b, m).real for b in B])
    onV = [np.array([co(V, x @ b - b @ x) for b in V]).T for x in gens]
    onG = [np.array([co(gens, x @ y - y @ x) for y in gens]).T for x in gens]
    rows = [np.kron(np.eye(len(gens)), g.T) - np.kron(h, np.eye(len(V))) for g, h in zip(onV, onG)]
    s = np.linalg.svd(np.vstack(rows), compute_uv=False)
    return len(gens) * len(V) - int((s > 1e-9).sum())


def ray(v):
    v = v / np.linalg.norm(v)
    return np.outer(v, v.conj())


def cvec(n, real=False):
    return rng.normal(size=n) + (0 if real else 1j * rng.normal(size=n))


def orbit(gens, ms):
    """In how many directions a state, or a pair of states, can be moved."""
    return int(np.linalg.matrix_rank(np.array([np.concatenate([np.r_[(x @ m - m @ x).real.ravel(), (x @ m - m @ x).imag.ravel()] for m in ms]) for x in gens]), tol=1e-9))


J = np.fliplr(np.diag([1., 1, -1, -1]))


def twin(v):
    v = v / np.linalg.norm(v)
    t = J @ v.conj()
    return np.outer(v, v.conj()) - np.outer(t, t.conj())


def blocks(v):
    return np.pad(ray(v), (0, 1)).astype(complex)


flag = np.diag([0, 0, 1.]).astype(complex)


def frame(n, real=False):
    return np.linalg.qr(np.array([cvec(n, real) for _ in range(n)]).T)[0].T


things = {}
for name in ("complex, 3 levels", "one yes or no beside a label", "ten dimensions, some questions banned", "real, 3 levels"):
    if name.startswith("complex"):
        pure = [ray(cvec(3)) for _ in range(30)]
        pairs = [(ray(f[0]), ray(f[1])) for f in (frame(3) for _ in range(8))]
    elif name.startswith("real"):
        pure = [ray(cvec(3, True)).astype(complex) for _ in range(30)]
        pairs = [(ray(f[0]).astype(complex), ray(f[1]).astype(complex)) for f in (frame(3, True) for _ in range(8))]
    elif name.startswith("one"):
        pure = [blocks(cvec(2)) for _ in range(30)] + [flag]
        pairs = [(blocks(f[0]), blocks(f[1])) for f in (frame(2) for _ in range(8))] + [(blocks(cvec(2)), flag)]
    else:
        pure = [twin(cvec(4)) for _ in range(40)]
        pairs = [(twin(v), twin(J @ v.conj())) for v in (cvec(4) for _ in range(8))]
    V = basis(traceless(pure))
    if name.startswith("real"):
        gens = [m / 2 ** .5 for m in (np.eye(3)[:, [i]] @ np.eye(3)[[j]] - np.eye(3)[:, [j]] @ np.eye(3)[[i]] for i, j in combinations(range(3), 2))]
    else:
        gens = [1j * b for b in V]
    kinds = {(orbit(gens, p), round(np.vdot(*p).real, 6)) for p in pairs}
    single = {orbit(gens, [p]) for p in pure}
    # is there a consistent clear question that the states themselves do not supply?
    banned = False
    if name.startswith("ten"):
        q = np.diag([1., -1, 1, -1])
        inside = np.linalg.norm(q - sum(np.vdot(b, q).real * b for b in V)) < 1e-9
        top = max(abs(np.vdot(q, twin(cvec(4))).real) for _ in range(400))
        e = np.eye(4)
        yes, no = twin(e[0]), twin(e[1])
        own = np.vdot(yes, twin(J @ e[0])).real
        banned = inside and top <= 2 + 1e-9 and abs(np.vdot(q, yes).real - 2) < 1e-9 and abs(np.vdot(q, no).real + 2) < 1e-9 and abs(np.vdot(yes, no).real - own) > 1
    things[name] = (len(kinds) == 1 and len(single) == 1, not banned, natural(gens, V) > 0)
check("One thing: each clause can be broken alone",
      table(["nothing preferred", "nothing ruled out", "two are enough"], things,
            {"complex, 3 levels": [], "one yes or no beside a label": ["nothing preferred"],
             "ten dimensions, some questions banned": ["nothing ruled out"], "real, 3 levels": ["two are enough"]}))
c = np.exp(2j * np.pi * np.arange(5) / 5)
moves = [lambda z, k=k, m=m: (np.conj(z) if m else z) * np.exp(2j * np.pi * k / 5) for k in range(5) for m in (0, 1)]
swap = lambda x, y: (y, x)
fair = max(abs(np.subtract(swap(g(x), g(y)), [g(z) for z in swap(x, y)])).max() for g in moves for x in c for y in c)
gap = min(abs(g(c[0]) - c[0]) for g in moves if abs(g(c[0]) - c[0]) > 1e-9)
check("A pentagon lets two alike things trade places, but in jumps only. So 'two are enough' must say 'little by little'", fair < 1e-12 and gap > 1, f"smallest move {gap:.2f}")

print("--- 4. Places, moments and speeds")
sigma = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5])]
kick = {"light cone": [[0, 1], [1, 0]], "Newton": [[0, 0], [1, 0]], "Carroll": [[0, 1], [0, 0]]}


def kinematics(kind, mark=None, turns=sigma, times=1):
    """Which clauses hold. Vectors are (time, place). mark: a direction in spacetime that is singled out."""
    B = expm(.3 * np.array(kick[kind], float))
    path = [np.array([1., 0])]
    for _ in range(60):
        path.append(B @ path[-1])
    speed = np.array([p[1] / p[0] for p in path])
    metric = np.diag([-1.] * times + [1.] * (5 - times))           # curved versions: time runs round if there are two
    X = np.zeros((5, 5))
    X[0, 1], X[1, 0] = 1, -metric[0, 0] * metric[1, 1]
    X = X if times == 2 else np.abs(X)
    assert abs(X.T @ metric + metric @ X).max() < 1e-12
    round_trip = abs(expm(2 * np.pi * X) - np.eye(5)).max() < 1e-9
    rho = ray(cvec(2))
    shows = bool(turns) and all(abs(t @ rho - rho @ t).max() > 1e-6 for t in turns)
    plain = mark is None or np.allclose(B @ mark, mark)
    return (bool(speed[-1] / speed[10] < 1.1) if speed[1] else True, bool(abs(speed[1]) > 1e-9), shows, plain,
            not round_trip and all(p[0] > 0 for p in path))


spaces = {"light cone": kinematics("light cone"), "Newton": kinematics("Newton"), "Carroll": kinematics("Carroll"),
          "points without spin, 5 dimensions": kinematics("light cone", turns=[]), "ether": kinematics("light cone", mark=np.array([1., 0])),
          "time that runs in a circle": kinematics("light cone", times=2)}
check("Places, moments and speeds: each clause can be broken alone",
      table(["finite reach", "can move", "faces some way", "nothing preferred", "stays settled"], spaces,
            {"light cone": [], "Newton": ["finite reach"], "Carroll": ["can move"], "points without spin, 5 dimensions": ["faces some way"],
             "ether": ["nothing preferred"], "time that runs in a circle": ["stays settled"]}))

print("--- 5. The whole")
half_turn = np.array([[0, 1.], [-1, 0]]) / 2 ** .5                 # the pair that prefers no direction
random_u = np.linalg.qr(np.array([cvec(2), cvec(2)]))[0]
random_u = random_u / np.sqrt(np.linalg.det(random_u))
ring, far = [(0, 1), (1, 2), (2, 3), (3, 0)], [(0, 2), (0, 2), (1, 3), (1, 3)]


def net(links, pair, g, mixed=False):
    """Four places, two ends each. Returns which clauses hold."""
    d = len(pair)
    v, where, at = np.ones(1), [], []
    for i, (p, q) in enumerate(links):
        v = np.kron(v, pair.ravel())
        at += [p, q]
    dims = (d,) * 8
    ends = lambda places: [i for i, p in enumerate(at) if p in places]
    if mixed:
        ent = lambda places: len(ends(places)) * np.log2(d)
    else:
        ent = lambda places: S(ends(places), v, dims)
    w = v.reshape(dims).astype(complex)
    for i in range(8):
        w = np.moveaxis(np.tensordot(g, w, (1, i)), 0, i)
    same = mixed or abs(np.vdot(w.ravel(), v)) > 1 - 1e-9
    room = 2 * np.log2(d)
    share = max(abs(ent({0, *c}) + ent({2, *c}) - ent(set(c)) - ent({0, 2, *c})) for c in ((), (1,), (3,), (1, 3)))
    return (mixed is False, same, ent({0}) > .1, abs(ent({0}) - room) < 1e-6, share < 1e-6)


label = np.zeros((3, 3))
label[0, 0], label[1:, 1:] = np.sqrt(.7), np.sqrt(.3) * half_turn
bigger = np.eye(3, dtype=complex)
bigger[1:, 1:] = random_u
wholes = {"neighbours in pairs": net(ring, half_turn, random_u), "nothing settled at all": net(ring, half_turn, random_u, mixed=True),
          "pairs that point somewhere": net(ring, np.eye(2) / 2 ** .5, random_u), "nothing to choose": net(ring, np.eye(1), np.eye(1)),
          "loaded pairs": net(ring, label, bigger), "pairs with places far away": net(far, half_turn, random_u)}
check("The whole: each clause can be broken alone",
      table(["settled", "nothing outside", "really open", "nothing preferred", "at hand"], wholes,
            {"neighbours in pairs": [], "nothing settled at all": ["settled"], "pairs that point somewhere": ["nothing outside"],
             "nothing to choose": ["really open"], "loaded pairs": ["nothing preferred"], "pairs with places far away": ["at hand"]}))
P = np.outer(half_turn.ravel(), half_turn.ravel())
AB, BC = np.kron(P, np.eye(2)), np.kron(np.eye(2), P)
part = [np.trace(P.reshape(2, 2, 2, 2), axis1=0, axis2=2), np.trace(P.reshape(2, 2, 2, 2), axis1=1, axis2=3)]
check("Accounts can fit together two by two without there being one whole. The other way round it is automatic",
      np.allclose(part[0], part[1]) and np.linalg.eigvalsh(AB + BC)[-1] < 1.6, f"both can be certain at once only if this reaches 2: {np.linalg.eigvalsh(AB + BC)[-1]:.2f}")

print("--- 6. Old holes")
N1, N2 = 12, 30
U = np.linalg.qr(rng.normal(size=(N1 + N2,) * 2) + 1j * rng.normal(size=(N1 + N2,) * 2))[0]
flow = abs(U) ** 2
out_, in_ = flow[N1:, :N1].sum() / N1, flow[:N1, N1:].sum() / N2
check("If nothing is preferred, the odds of going there and of coming back are as the numbers of ways", abs(out_ / in_ - N2 / N1) < 1e-12,
      f"{out_ / in_:.3f}, which is {N2} / {N1}")
edge = lambda M, Q: M + np.sqrt(M * M - Q * Q)


def ways(path, wrong=False):
    """Add up energy / heat along a path in mass and charge: the change of log(number of ways)."""
    total = 0
    for (M0, Q0), (M1, Q1) in zip(path[:-1], path[1:]):
        M, Q = (M0 + M1) / 2, (Q0 + Q1) / 2
        r = edge(M, Q)
        heat = 1 / (8 * np.pi * M) if wrong else (2 * r - 2 * M) / (4 * np.pi * r * r)
        total += (M1 - M0 - Q / r * (Q1 - Q0)) / heat
    return total


def road():
    t = np.linspace(0, 1, 4001)
    b1, b2 = rng.uniform(-.4, .4, 2)
    return list(zip(1 + 2 * t + b1 * np.sin(np.pi * t), 1.5 * t + b2 * np.sin(np.pi * t)))


roads = [road() for _ in range(4)]
target = np.pi * (edge(3, 1.5) ** 2 - edge(1, 0) ** 2)
sums, bad = [ways(r) for r in roads], [ways(r, True) for r in roads]
check("From outside, the number of ways of a hole goes with its area, whatever road it took", max(abs(s / target - 1) for s in sums) < 1e-5 and np.ptp(bad) / target > 1e-3,
      f"log ways {sums[0]:.3f}, area / 4 {target:.3f}")
total = 12
v = rng.normal(size=2 ** total) + 1j * rng.normal(size=2 ** total)
v /= np.linalg.norm(v)
page = [S(range(k), v, (2,) * total) for k in range(total + 1)]
left = [total - k for k in range(total + 1)]
check("With a settled whole the radiation can never be more open than the hole has ways left",
      all(p <= l + 1e-9 for p, l in zip(page, left)) and page[6] > 5 and page[-1] < 1e-9 and any(k > l for k, l in zip(range(total + 1), left)),
      "entropy of the radiation: " + ", ".join(f"{p:.1f}" for p in page))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
