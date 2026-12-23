"""Sprint 4, turn 9. A hostile reading of the second half of the chain.

Part 1  Einstein's equation without an action: which equations let relabelled ripples be nothing?
Part 2  Third order, and a number that ripples act on.
Part 3  The argument "odd, so negative for one sign": what it misses, and how to mend it.
Part 4  A circle that was hidden: is it used, above step 5, that energy is never negative?
Part 5  The chain, with step 6 read off from the cone.
Part 6  Numbers for steps 15 and 16, which had no proof page.

All tensors are written with time components times i, so that indices are summed without signs.
"""
import contextlib
import io
import itertools
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
from s3_pages import SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def rnd(*shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


sym = lambda x: (x + np.swapaxes(x, -1, -2)) / 2
one = np.eye(4)
eps = np.zeros((4,) * 4)
for p in itertools.permutations(range(4)):
    eps[p] = np.linalg.det(one[list(p)])


def null(n):
    v = rnd(n, 3)
    return np.concatenate([v, 1j * np.sqrt(np.einsum("na,na->n", v, v))[:, None]], 1)


def relabelling(k):
    return 2 * sym(np.einsum("na,nb->nab", k, rnd(len(k), 4)))


def swing(k):
    """A ripple across its direction, without trace. k is lightlike."""
    out = []
    for kk in k:
        ns = np.linalg.svd(kk[None])[2][1:].conj().T
        a, b = (sym(np.outer(ns @ rnd(3), ns @ rnd(3))) for _ in range(2))
        out.append(a - b * np.trace(a) / np.trace(b))
    return np.array(out)


def wave(kind, n):
    """r: a free ripple, with some relabelling in it. g: a relabelling alone, of any wave length. s: a number."""
    if kind == "s":
        return rnd(n), null(n)
    k = null(n) if kind == "r" else rnd(n, 4)
    return (swing(k) + relabelling(k) if kind == "r" else relabelling(k)), k


def einstein(h, k):
    """The equation of first order."""
    k2, t, kh = np.einsum("na,na->n", k, k), np.einsum("naa->n", h), np.einsum("na,nab->nb", k, h)
    R = 0.5 * (-k2[:, None, None] * h - t[:, None, None] * np.einsum("na,nb->nab", k, k) + 2 * sym(np.einsum("na,nb->nab", k, kh)))
    return R - 0.5 * np.einsum("naa->n", R)[:, None, None] * one


def matchings(items):
    if not items:
        yield ()
        return
    for i in range(1, len(items)):
        for rest in matchings(items[1:i] + items[i + 1:]):
            yield ((items[0], items[i]),) + rest


def patterns(ranks, free, mirror=False):
    """All ways to tie the slots of the given tensors, with `free` slots left open. mirror: with one mirror tensor."""
    slots = [("free", i) for i in range(free)] + [(t, i) for t, r in enumerate(ranks) for i in range(r)]
    if not mirror:
        return [(None, m) for m in matchings(tuple(slots))]
    return [(f, m) for f in itertools.combinations(slots, 4) for m in matchings(tuple(s for s in slots if s not in f))]


def value(pattern, tensors, free):
    turned, pairs = pattern
    name, letters = {}, iter("abcdefghijklm")
    extra = []
    for x, y in pairs:
        if x[0] == "free" and y[0] == "free":
            name[x], name[y] = next(letters), next(letters)
            extra.append((name[x] + name[y], one))
        else:
            name[x] = name[y] = next(letters)
    if turned:
        for s in turned:
            name[s] = next(letters)
        extra.append(("".join(name[s] for s in turned), eps))
    parts = [("n" + "".join(name[(t, i)] for i in range(x.ndim - 1)), x) for t, x in enumerate(tensors)] + extra
    out = np.einsum(",".join(p for p, _ in parts) + "->n" + "".join(name[("free", i)] for i in range(free)), *[x for _, x in parts], optimize="greedy" if len(parts) > 3 else False)
    return sym(out) if free == 2 else out


def laws(waves, free=2, mirror=False):
    """Every term with two slopes, made symmetric in the waves. waves: list of (tensor, momentum)."""
    n, count = len(waves[0][1]), len(waves)
    fields = [h for h, _ in waves]
    alike = [p for p in itertools.permutations(range(count)) if all(fields[i].ndim == fields[p[i]].ndim for i in range(count))]
    ranks = [f.ndim - 1 for f in fields]
    table = {}
    for i, j in itertools.combinations_with_replacement(range(count), 2):
        for turned, pairs in patterns(ranks + [1, 1], free, mirror):
            table[(i, j, turned, pairs)] = value((turned, pairs), fields + [waves[i][1], waves[j][1]], free)
    columns, seen = [], set()

    def moved(key, p):
        i, j, turned, pairs = key
        a, b = p[i], p[j]
        flip = a > b
        go = lambda s: s if s[0] == "free" else (p[s[0]], s[1]) if s[0] < count else (count + ((s[0] - count) ^ int(flip)), s[1])
        order = lambda s: (-1, s[1]) if s[0] == "free" else s
        pairs = tuple(sorted((tuple(sorted((go(x), go(y)), key=order)) for x, y in pairs), key=lambda q: order(q[0])))
        return (min(a, b), max(a, b), turned, pairs), go

    for key in table:
        if key in seen:
            continue
        i, j, turned, pairs = key
        total = 0
        for p in alike:
            if mirror:                                                                     # the sign of the mirror tensor: evaluate directly
                total = total + value((turned, pairs), [fields[p[t]] for t in range(count)] + [waves[p[i]][1], waves[p[j]][1]], free)
            else:
                other = moved(key, p)[0]
                seen.add(other)
                total = total + table[other]
        columns.append(total.reshape(-1))
    return np.array(columns).T.reshape(n, -1, len(columns))


def flat(x):
    return x.reshape(-1, x.shape[-1])


def scaled(x):
    size = np.linalg.norm(x, axis=1, keepdims=True)
    return np.where(size > 1e-8 * max(size.max(), 1e-30), x / np.where(size > 0, size, 1), 0)


def rank(x, tol=1e-8):
    s = np.linalg.svd(x, compute_uv=False) if x.size else np.zeros(1)
    return int((s > tol * s[0]).sum()) if s[0] > 1e-9 else 0


class Count:
    """How many laws there are on free waves, and how many of them meet the demands."""

    def __init__(self, seen, names):
        size = np.linalg.norm(seen, axis=1, keepdims=True)
        size = np.where(size > 1e-9 * size.max(), size, np.inf)
        U, s, V = np.linalg.svd(seen / size, full_matrices=False)
        self.n = int((s > 1e-9 * s[0]).sum())
        self.U, self.s, self.V = U[:, :self.n], s[:self.n], V[:self.n]
        self.names = self.U.conj().T @ (names / size) if names is not None else np.zeros((self.n, 1))
        self.outside = np.linalg.norm(names / size - self.U @ self.names) if names is not None else 0

    def blind(self, *demands):
        """The laws that give zero in every demand. Returns coordinates on the free waves."""
        M = np.concatenate([scaled(flat(d)) for d in demands]) @ self.V.conj().T
        s = np.linalg.svd(M)
        d = int((s[1] > 1e-9 * s[1][0]).sum()) if s[1][0] > 1e-9 else 0
        return s[2][d:].conj().T

    def tell(self, *demands):
        y = self.blind(*demands)
        x = self.s[:, None] * y
        both = np.concatenate([x / max(np.linalg.norm(x), 1e-30), self.names / max(np.linalg.norm(self.names), 1e-30)], 1)
        return y.shape[1], rank(both) if both.any() else 0


kept = lambda L, waves: np.einsum("na,nabc->nbc", sum(k for _, k in waves), L.reshape(len(L), 4, 4, -1))
sets_off = lambda L, K: np.einsum("nab,nabc->nc", swing(K), L.reshape(len(L), 4, 4, -1))


def meeting(n, *others):
    """Free waves and one relabelling, such that all together have the momentum of light."""
    rest = [wave(o, n) for o in others]
    K = null(n)
    q = K - sum(k for _, k in rest)
    return rest + [(relabelling(q), q)], K



print("--- 1. Einstein's equation without an action")
n, found = 30, {}
for mirror in (False, True):
    P = [[wave(a, n), wave(b, n)] for a, b in ("rr", "rg", "gg")]
    L = [laws(w, mirror=mirror) for w in P]
    N = None if mirror else np.concatenate([np.array([einstein(value(p, [h1, h2], 2) + value(p, [h2, h1], 2), k1 + k2).reshape(-1) for p in patterns([2, 2], 2)]).T for (h1, k1), (h2, k2) in P])
    c = Count(np.concatenate([flat(x) for x in L]), N)
    k = [kept(x, y) for x, y in zip(L, P)]
    off = np.concatenate([sets_off(laws(w, mirror=mirror), K) for w, K in (meeting(n, "r"), meeting(n, "g"))])
    if not mirror:                                                                              # two mirror tensors, two slopes on the product of two ripples
        double = np.concatenate([np.einsum("aceg,bdfh,nc,nd,nef,ngh->nab", eps, eps, w[0][1] + w[1][1], w[0][1] + w[1][1], w[0][0], w[1][0], optimize="greedy").reshape(-1, 1) for w in P])
        plain = Count(np.concatenate([flat(x) for x in L]), double)
        extra = (plain.outside < 1e-9, plain.tell(*k), plain.tell(*k, off))
    found[mirror] = (c.n, rank(c.names) if not mirror else 0, c.tell(*k), c.tell(off), c.tell(*k, off), c.outside)
total, names, only_kept, only_off, both, outside = found[False]
check("Two ripples act on a third, no length, no action assumed: 28 equations differ on free waves, 4 of them are other names for no action at all", (total, names) == (28, 4) and outside < 1e-9, f"names lie among them up to {outside:.0e}")
check("Demand that energy is kept, and that a ripple that is only a relabelling sets nothing off (1a). 5 are left, and 4 are names. So there is one: Einstein's. An action is not needed", both == (5, 5), f"left {both[0]}, together with the names {both[1]}")
check("Keeping energy is not enough: one more equation passes. In it, relabelled ripples set off real ones", only_kept == (6, 6) and only_off[0] > both[0] and extra == (True, (6, 6), (5, 6)), f"only kept: {only_kept[0]}, only 'sets nothing off': {only_off[0]}. The extra one is two slopes on two ripples, tied by two mirror tensors")
total, names, only_kept, only_off, both, _ = found[True]
check("Equations that tell left from right: 8, and none passes both demands", total == 8 and both == (0, 0), f"only kept: {only_kept[0]}, only 'sets nothing off': {only_off[0]}")

print("--- 2. The next order, and numbers")
P = [[wave(a, 8) for a in s] for s in ("rrr", "rrg", "rgg", "ggg")]
L = [laws(w) for w in P]
N = np.concatenate([np.array([einstein(sum(value(p, [w[i][0] for i in q], 2) for q in itertools.permutations(range(3))), sum(k for _, k in w)).reshape(-1) for p in patterns([2, 2, 2], 2)]).T for w in P])
c = Count(np.concatenate([flat(x) for x in L]), N)
D = [kept(x, y) for x, y in zip(L, P)]
for s in ("rr", "rg", "gg"):
    w, K = meeting(60, *s)
    D.append(sets_off(laws(w), K))
third, third_kept = c.tell(*D), c.tell(*D[:4])
check("Three ripples act on a fourth: if the order before is Einstein's, what may still be added are other names and nothing else", third == (rank(c.names),) * 2 and c.outside < 1e-9,
      f"{c.n} equations, {rank(c.names)} names, {third[0]} pass. With energy kept alone {third_kept[0]}")

light = lambda k: np.einsum("na,na->n", k, k)
free_number = {}
P = [[wave("r", n), wave("s", n)], [wave("g", n), wave("s", n)]]                              # ripple and number -> ripple
L = [laws(w) for w in P]
N = np.concatenate([np.array([einstein(value(p, [h, f], 2), k + q).reshape(-1) for p in patterns([2, 0], 2)]).T for (h, k), (f, q) in P])
c = Count(np.concatenate([flat(x) for x in L]), N)
other, K = meeting(n, "s")
free_number["ripple + number -> ripple"] = (c.n, rank(c.names), *c.tell(*[kept(x, w) for x, w in zip(L, P)], sets_off(laws(other[::-1]), K)))
P = [[wave("s", n), wave("s", n)]]                                                            # two numbers -> ripple
L = [laws(w) for w in P]
N = np.array([einstein(value(p, [P[0][0][0], P[0][1][0]], 2), P[0][0][1] + P[0][1][1]).reshape(-1) for p in patterns([0, 0], 2)]).T
c = Count(flat(L[0]), N)
free_number["two numbers -> ripple"] = (c.n, rank(c.names), *c.tell(kept(L[0], P[0])))
for title, kinds, other in (("two ripples -> number", ("rr", "rg", "gg"), "r"), ("ripple + number -> number", ("rs", "gs"), "s")):
    P = [[wave(a, n) for a in s] for s in kinds]
    L = [laws(w, free=0) for w in P]
    N = np.concatenate([np.array([light(w[0][1] + w[1][1]) * (value(p, [w[0][0], w[1][0]], 0)) for p in patterns([2, 2 if other == "r" else 0], 0)]).T for w in P])
    if other == "r":
        N = np.concatenate([np.array([light(w[0][1] + w[1][1]) * (value(p, [w[0][0], w[1][0]], 0) + value(p, [w[1][0], w[0][0]], 0)) for p in patterns([2, 2], 0)]).T for w in P])
    c = Count(np.concatenate([flat(x) for x in L]), N)
    meet = [meeting(n, "s")[0][::-1]] if other == "s" else [meeting(n, "r")[0], meeting(n, "g")[0]]
    free_number[title] = (c.n, rank(c.names), *c.tell(*[laws(w, free=0) for w in meet]))
beyond = {k: v[3] - v[1] for k, v in free_number.items()}
check("With a number as well, only two ways to act are more than names: ripples act on the number, and its energy acts on ripples. Both have the strength f of the cone",
      list(beyond.values()) == [0, 1, 0, 1] and all(v[2] == v[3] for v in free_number.values()), "; ".join(f"{k}: {v[0]} equations, {v[1]} names, {v[2]} pass" for k, v in free_number.items()))

print("--- 3. 'Odd, so negative for one sign'")
source = (Path(__file__).parent / "s4_t007_einstein_without_scattering.py").read_text(encoding="utf-8").split('print("--- 2. Several')[0]
old, argv = {"__file__": __file__, "__name__": "turn7"}, sys.argv
sys.argv = [argv[0], str(SEED)]
with contextlib.redirect_stdout(io.StringIO()):
    exec(source, old)
sys.argv = argv
values, basis, solutions, m = old["values"], old["basis"], old["solutions"], 80
start = rng.normal(size=(1, 4))
E = np.repeat(np.array([[0, 0, 0, 1.]]), m, 0)
real = lambda *s: rng.normal(size=s)
name = lambda k, x: 2 * sym(np.einsum("na,nb->nab", k, x))


def slopes_in_time(background):
    """The motion that a relabelling gets on a weak background, ordered by powers of its frequency: 4, 3, 2, 1, 0."""
    x, y, p, k = real(m, 4), real(m, 4), real(m, 4), real(m, 4)
    if background == "even":
        k, back = 0 * k, sym(real(m, 4, 4))
    elif background == "names":
        back = name(k, real(m, 4))
    else:
        k, _, _ = old["null_pair"](m)
        back = old["free_wave"](k)
    w = np.array([-2, -1, 0, 1, 2.])
    V = np.array([values([name(f * E + p, x), name(-f * E - p - k, y), back], [f * E + p, -f * E - p - k, k]) @ basis for f in w])
    return np.einsum("ij,jnk->ink", np.linalg.inv(np.vander(w, 5)), V)


def silent(*rows):
    x = np.concatenate([r for r in rows if np.abs(r).max() > 1e-9])
    s = np.linalg.svd(x, compute_uv=False)
    return basis.shape[1] - int((s > 1e-9 * s[0]).sum())


back = {b: slopes_in_time(b) for b in ("even", "names", "ripple")}
size = max(np.abs(x).max() for x in back.values())
even_only = silent(*back["even"] / size)
mended = silent(*(back[b][i] / size for b in ("names", "ripple") for i in range(3)))
check("Gemini's argument on an even background: 8 laws give relabellings no motion there, but only 5 are consistent. Three slip through", even_only == 8 and solutions.shape[1] == 5, f"{basis.shape[1]} laws, silent on an even background {even_only}, consistent {solutions.shape[1]}")
check("With ripples and relabellings as background, every law that is not consistent gives relabellings a motion with two time slopes or more. It is odd, so its energy is negative for one sign. The argument is mended", mended == 5, f"silent {mended}")

print("--- 4. Is 'energy is never negative' used above step 5?")
metric = np.diag([-1., 1, 1, 1])
gens = []
for a, b in itertools.combinations(range(4), 2):
    g = np.zeros((4, 4)); g[a, b], g[b, a] = 1, -1
    gens.append(g @ metric)


def keepers(p):
    """The turns and boosts that leave p alone."""
    M = np.array([g @ p for g in gens]).T
    return [sum(c * g for c, g in zip(v, gens)) for v in np.linalg.svd(M)[2][3:]]


pairs_ = [(a, b) for a in range(4) for b in range(a, 4)]
def on_tensors(g):
    """Action on symmetric tensors, written in an ordinary orthonormal basis."""
    B = [sym(np.outer(one[a], one[b])) * (1 if a == b else np.sqrt(2)) for a, b in pairs_]
    return np.array([[np.sum(x * (g @ y + y @ g.T)) for y in B] for x in B])


def on_split(g):
    """Action on the property that splits light: spin 2 of turns, where a boost acts as i times a turn."""
    lift = {(1, 2): 3, (1, 3): 2, (2, 3): 1}
    coeff = {ab: (g @ metric)[ab] for ab in itertools.combinations(range(4), 2)}
    turn = np.zeros((3, 3), complex)
    three = lambda a, b: np.array([[(i == a) * (j == b) - (i == b) * (j == a) for j in range(3)] for i in range(3)], float)
    for (a, b), x in coeff.items():
        if a:
            turn += x * three(a - 1, b - 1)
        else:
            c, d = [i for i in range(3) if i != b - 1]
            sign = np.linalg.det(np.eye(3)[[b - 1, c, d]])
            turn += SPLIT_SIGN * 1j * x * sign * three(c, d)
    B = [np.outer(np.eye(3)[a], np.eye(3)[b]) for a in range(3) for b in range(3)]
    act = np.array([[np.sum(x * (turn @ y + y @ turn.T)) for y in B] for x in B])
    flat_ = np.array([sym(np.outer(np.eye(3)[a], np.eye(3)[b])).ravel() for a in range(3) for b in range(a, 3)])
    q = np.linalg.svd(flat_ - np.outer(flat_ @ np.eye(3).ravel(), np.eye(3).ravel()) / 3)[2][:5]
    return q @ act @ q.T


def fair_forms(p, action):
    """For each part that the keepers do not mix: its size, and how many + and - its odds have (None if there are no odds)."""
    D = [action(g) for g in keepers(p)]
    d = len(D[0])
    M = np.concatenate([np.kron(x.conj().T, np.eye(d)) + np.kron(np.eye(d), x.T) for x in D])
    s = np.linalg.svd(M)
    forms = [v.conj().reshape(d, d) for v in s[2][int((s[1] > 1e-9 * s[1][0]).sum()):]]
    parts = []
    mix = sum(rng.normal() * (f + f.conj().T) + 1j * rng.normal() * (f - f.conj().T) for f in forms)
    other = sum(rng.normal() * (f + f.conj().T) + 1j * rng.normal() * (f - f.conj().T) for f in forms)
    lam, vec = np.linalg.eig(np.linalg.solve(mix, other))
    left = list(range(d))
    while left:
        group = [i for i in left if abs(lam[i] - lam[left[0]]) < 1e-6]
        left = [i for i in left if i not in group]
        q = np.linalg.qr(vec[:, group])[0]
        e = np.linalg.eigvalsh(q.conj().T @ (mix + mix.conj().T) / 2 @ q)
        parts.append((len(group), int((e > 1e-9).sum()), int((e < -1e-9).sum())))
    return sorted(parts)


for SPLIT_SIGN in (1, -1):                                                                    # the sign for which the six generators close
    a, b = on_split(gens[0]), on_split(gens[1])
    if np.allclose(a @ b - b @ a, on_split(gens[0] @ gens[1] - gens[1] @ gens[0])):
        break
slow, fast = np.array([np.sqrt(1 + 3 * .49), .7, .7, .7]), np.array([.4, .9, -.3, 1.1])
forms = {(who, what): fair_forms(p, act) for who, p in (("slower than light", slow), ("faster than light", fast)) for what, act in (("tensor", on_tensors), ("split", on_split))}
fair = lambda parts: [size_ for size_, plus, minus in parts if not (plus and minus)]
check("What rel and odds alone allow. For waves slower than light every part of a property can have fair odds. For waves faster than light only parts with one single value can, and nothing that splits light",
      fair(forms["slower than light", "tensor"]) == [1, 1, 3, 5] and fair(forms["slower than light", "split"]) == [5] and set(fair(forms["faster than light", "tensor"])) == {1} and fair(forms["faster than light", "split"]) == [],
      "; ".join(f"{a}, {b}: {v}" for (a, b), v in forms.items()))


def turn_round(p):
    """A move, made of boosts and turns, that takes p to -p. It exists only for waves faster than light."""
    if p @ metric @ p <= 0:
        return None
    axis = p[1:] / np.linalg.norm(p[1:])
    v = p[0] / np.linalg.norm(p[1:])
    g = 1 / np.sqrt(1 - v * v)
    B = np.eye(4); B[0, 0] = g; B[0, 1:] = B[1:, 0] = -g * v * axis; B[1:, 1:] += (g - 1) * np.outer(axis, axis)
    side = np.linalg.svd(axis[None])[2][1]
    half = np.eye(4); half[1:, 1:] = 2 * np.outer(side, side) - np.eye(3)
    return np.linalg.inv(B) @ half @ B


R = turn_round(fast)
signs = set()
for _ in range(200):
    g = sum(rng.normal() * x for x in gens)
    lam, vec = np.linalg.eig(g)
    signs.add(np.sign(((vec * np.exp(lam)) @ np.linalg.inv(vec)).real @ slow)[0])
check("A move takes a wave faster than light to its opposite, so in every influence the two cancel. Slower waves never change the sign of their energy. So every influence is a sum over masses, also if energy could be negative. The cone does not use step 6",
      np.allclose(R @ fast, -fast) and np.allclose(R.T @ metric @ R, metric) and np.isclose(np.linalg.det(R), 1) and R[0, 0] > 0 and signs == {1.0} and turn_round(slow) is None, f"signs seen for slow waves: {sorted(float(x) for x in signs)}")

print("--- 5. The chain")
text = (SPRINT3 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0]
cells = [[c.strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|")]
rows3 = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in cells if len(r) == 7 and r[0] != "Id" and not r[0].startswith("-")}


def turn7():
    new = {}
    for key, (laws_, rests, under) in rows3.items():
        if key in ("10", "11"):
            continue
        if "(B)" in under:
            rests, under = rests + ["cone"], [c for c in under if c != "(B)"]
        if key == "8":
            laws_, rests, under = [], ["rel", "H", "6"], []
        elif key == "7b":
            laws_, rests, under = ["1a"], ["7", "rel", "cone", "C", "J2", "P"], ["(L)"]
        elif "11" in rests:
            rests = [r for r in rests if r not in ("10", "11")] + ["rel"] + (["flow"] if key in ("9", "13", "16") else [])
        new[key] = (laws_, rests, under)
        if key == "H":
            new["rel"] = (["2a", "1b"], ["C", "H", "moves"], ["(E)"])
        if key == "S":
            new["cone"] = (["1a"], ["rel", "S", "P", "C"], ["(L)"])
        if key == "7":
            new["flow"] = ([], ["rel", "C", "P", "S", "5", "7"], [])
    return new


def follow(rows):
    needs, depth, todo = {}, {}, dict(rows)
    while todo:
        ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
        assert ready, f"a circle among {sorted(todo)}"
        for k in ready:
            laws_, rests, under = todo.pop(k)
            needs[k] = set(laws_) | set(under) | set().union(*(needs[r] for r in rests))
            depth[k] = 1 + max((depth[r] for r in rests), default=0)
    inputs = set().union(*needs.values())
    return {"rows": len(rows), "inputs": len(inputs), "longest": max(depth.values()), "(E)": sum("(E)" in x for x in needs.values()), "(L)": sum("(L)" in x for x in needs.values())}, needs


before = turn7()
now = dict(before)
now["cone"] = (["0c", "1a"], ["rel", "S", "P", "C"], ["(L)"])
now["6"] = ([], ["C", "H", "5", "cone"], [])
now["reach"] = (["0c", "0e"], ["C", "H", "rel", "6"], ["(E)"])
now["7b"] = (["1a", "2c"], before["7b"][1], ["(L)"])
now["hole"] = (before["hole"][0], before["hole"][1] + ["flow"], before["hole"][2])
now["15"] = (["2b"], ["6", "7", "flow"], [])
now["16"] = ([], ["C", "cone", "J", "5", "7", "rel", "flow"], [])
(a, needs7), (b, needs9) = follow(before), follow(now)
users = lambda rows, k: sorted(x for x, (_, rests, _) in rows.items() if k in rests)
check("Without the flash of light in step 6: 40 rows, no circle, 14 inputs", b["rows"] == 40 and b["inputs"] == 14, f"before {a}, now {b}")
check("Nothing rests on T or on step 8 any more. They are results, not steps", users(before, "T") == ["6"] and users(now, "T") == [] and users(now, "8") == [], f"T was used by {users(before, 'T')}, 8 by {users(before, '8')}")
check("The row for holes had lost an arrow: that the edge of a hole is warm is 'flow', and flow was no longer above it", "flow" not in before["hole"][1] and not any("flow" in before[r][1] for r in before["hole"][1]) and "flow" in now["hole"][1])
circle = dict(now)
circle["cone"] = (now["cone"][0], now["cone"][1] + ["6"], now["cone"][2])
try:
    follow(circle)
    closed = False
except AssertionError:
    closed = True
check("Had the cone needed step 6, the chain would have been a circle. So part 4 is needed", closed)

print("--- 6. Two rows without a proof page: 15 and 16")
hbar_c, dark, room, ell2 = 3.16e-26, 5.3e-10, 1.37e26, 2.61e-70                               # J m, J/m^3, m, m^2
radiation = 2.9e9                                                                             # openness of today's radiation and neutrinos, per m^3
debt = lambda s: hbar_c / (2 * np.pi) * 3 * s / room                                          # how far energy + pressure can be below zero, if the openness s thins out with the room
needed = .1 * dark / debt(1.) * 4 / 3 * np.pi * room ** 3
edge = np.pi * room ** 2 / ell2
check("15: a part of the world as open as today's radiation cannot be below w = -1 by more than about 10^-33. To be below by a tenth, it would need more than a hundredth of the openness of the whole edge of the room",
      1e-34 < debt(radiation) / dark < 1e-32 and .01 < needed / edge < .1, f"radiation: {debt(radiation) / dark:.0e}. For a tenth: {needed:.0e}, edge {edge:.0e}")
worst = 0
for _ in range(500):
    m_, w_ = rng.exponential(2, 40), rng.exponential(1, 40) ** 3
    worst = max(worst, w_[m_ < 1].sum() / (w_ * np.exp(-m_)).sum())
tight = (1. * (.999999 < 1)) / np.exp(-.999999)
check("16: whatever masses carry gravity, the noise at a frequency is at most e times what the strength of gravity at that distance allows", worst < np.e and abs(tight - np.e) < 1e-3, f"largest in 500 random mixtures {worst:.2f}, limit {tight:.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
