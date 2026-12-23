"""Sprint 4, turn 3. One light cone where space is bent, without collisions and without pieces.

Part 1  What a far-reaching influence of spin 2 tells far away: the sum of f x energy, and its centre. Exactly, at any distance.
Part 2  So nothing that is asked inside may disturb these. What can then still be asked inside?
Part 3  Matter without any pieces: what nobody inside can disturb is a function of the common shift. And no light that splits.
Part 4  Forces and a smallest length: what leaks into long waves, and how much.
Part 5  The chain.

Run:  python -B -X utf8 -W error s4_t003_no_collisions.py [seed]
"""
import re
import sys

import numpy as np

from s3_pages import SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 67
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. What can be read far away")
z, wz = np.polynomial.legendre.leggauss(40)
ph = 2 * np.pi * np.arange(80) / 80
n = np.array([[np.sqrt(1 - a * a) * np.cos(b), np.sqrt(1 - a * a) * np.sin(b), a] for a in z for b in ph])
dn = np.repeat(wz, 80) * 2 * np.pi / 80
bodies = 5
energy, f, place = rng.uniform(.5, 2, bodies), rng.uniform(.2, 3, bodies), rng.uniform(-.5, .5, (bodies, 3))


def tide(x):
    """The curvature in empty space around bodies at rest, first order: what stretches and squeezes. Each body counts with f x energy."""
    out = np.zeros((len(x), 3, 3))
    for e, s, y in zip(energy, f, place):
        d = x - y
        r = np.linalg.norm(d, axis=1)[:, None, None]
        out += e * s * (np.eye(3) / r ** 3 - 3 * d[:, :, None] * d[:, None, :] / r ** 5)
    return out


reads = []
for R in (2., 5., 40.):
    x = R * n
    flux = np.einsum("kij,kj->ki", tide(x), n) * (dn * R * R)[:, None]              # through a sphere around everything
    total = -np.einsum("ki,ki->", flux, x) / (8 * np.pi)
    # for the centre: weights that grow with the square of the place, one for each direction a: 2 x_a x - x^2 e_a
    centre = np.array([-np.einsum("ki,ki->", flux, 2 * x[:, [a]] * x - (x * x).sum(1)[:, None] * np.eye(3)[a]) for a in range(3)]) / (8 * np.pi)
    reads.append(np.r_[total, centre])
truth = np.r_[(energy * f).sum(), 2 * (energy * f) @ place]
check("Outside, at any distance, the curvature on a sphere tells the sum of f x energy and the centre of it, exactly. It does not tell the sum of the energies",
      max(abs(r - truth).max() for r in reads) < 1e-9 and abs(truth[0] - energy.sum()) > .05, f"read {reads[0][0]:.6f}, {reads[2][0]:.6f}; sum of f x energy {truth[0]:.6f}, sum of energy {energy.sum():.3f}")
M_, R_ = 1e-3, 7.
F_ = lambda r: 1 - 2 * M_ / r - r * r / R_ ** 2
bend = [(F_(r + 1e-3) + F_(r - 1e-3) - 2 * F_(r)) / 1e-6 / 2 + 1 / R_ ** 2 for r in (.5, 1., 3.)]
check("The same in a finite room with dark energy: apart from the even curvature of the room, the pull of a mass is 2M/r^3 at every distance. No endless space is needed",
      all(abs(b * r ** 3 / (-2 * M_) - 1) < 1e-4 for b, r in zip(bend, (.5, 1., 3.))))

print("--- 2. What can be asked inside")
N = 7                                                # places on a ring
hop = np.roll(np.eye(N), 1, 0)
one = np.eye(N)
power = np.linalg.matrix_power


def left_over(question, *generators, order=N):
    """What is left of a question when everything has to stay the same under the given changes: the average over all of them."""
    q = question.astype(complex)
    for g in generators:
        q = sum(power(g, a) @ q @ power(g, a).conj().T for a in range(order)) / order
    return q


together = np.diag([float(a == b) for a in range(N) for b in range(N)])            # "the two are at the same place"
shift = lambda f1, f2: np.kron(power(hop, f1), power(hop, f2))
told = {(f1, f2): left_over(together, shift(1, 1), shift(f1, f2)) for f1, f2 in ((1, 1), (3, 3), (1, 2), (2, 5))}
informs = lambda q: np.linalg.norm(q - np.trace(q) / len(q) * np.eye(len(q))) / np.linalg.norm(q)
check("If two things have the same f, someone inside can ask whether they are at the same place, and nobody outside notices. If the f differ, nothing is left of the question: the answer is the same whatever is the case",
      all(np.allclose(told[k], together) for k in ((1, 1), (3, 3))) and all(informs(told[k]) < 1e-12 for k in ((1, 2), (2, 5))),
      ", ".join(f"f = {a} and {b}: {informs(q):.2f}" for (a, b), q in told.items()))
d = np.array([[min((a - b) % N, (b - a) % N) for b in range(N)] for a in range(N)])
force = np.diag(1. / (1 + d.ravel()))
check("The same for a force that depends on how far apart they are. With different f no such force is possible. So things with different f never act on each other",
      np.allclose(left_over(force, shift(1, 1), shift(2, 2)), force) and informs(left_over(force, shift(1, 1), shift(1, 2))) < 1e-12)

clock = np.diag(np.exp(2j * np.pi * np.arange(N) / N))
swing = np.array([[1, 1], [1, 1]]) / 2                                             # "does it swing up and down?", a question that joins right and left
turns_apart = lambda fr, fl: np.kron(power(hop, fr), np.diag([1, 0])) + np.kron(power(hop, fl), np.diag([0, 1]))
straight = np.kron(one, swing)
wave = np.array([[np.exp(2j * np.pi * a * b / N) for b in range(N)] for a in range(N)]) / np.sqrt(N)
light = np.kron(wave[:, 1:], np.eye(2))                                            # light that carries momentum: every wave but the flat one
asked = lambda q: light.conj().T @ q @ light
check("Light that swings right and left: if the two had different f, nobody could ask whether light swings up and down. But one can. So they have the same f, and light does not split",
      np.allclose(left_over(straight, turns_apart(2, 2)), straight) and informs(asked(left_over(straight, turns_apart(1, 2)))) < 1e-12 and informs(asked(straight)) > .5)

mom = np.arange(N) - N // 2
by_speed = wave @ np.diag(np.exp(2j * np.pi * np.arange(N) ** 2 / N)) @ wave.conj().T  # spin 3: a shift that is larger for faster things
two_alike = []
for a in range(N):
    for b in range(a, N):
        v = np.kron(wave[:, a], wave[:, b]) + np.kron(wave[:, b], wave[:, a])
        two_alike.append(v / np.linalg.norm(v))
two_alike = np.array(two_alike).T
inside = lambda q: two_alike.conj().T @ q @ two_alike
about_place = lambda q: np.linalg.norm(q - np.diag(np.diag(q)))                        # what is not a statement about the momenta alone
spin2, spin3 = (inside(left_over(together, shift(1, 1), g)) for g in (shift(3, 3), np.kron(by_speed, by_speed)))
check("Spin 3 would shift fast things more than slow ones. Then two things of the same kind, even if they never act on each other, could not be asked whether they are at the same place. With spin 2 they can",
      about_place(spin2) > .5 and about_place(spin3) < 1e-12, f"left of the question: spin 2 {about_place(spin2):.2f}, spin 3 {about_place(spin3):.0e}")

print("--- 3. Matter without pieces")
L = 4                                                # a ring of linked yes-or-no things, where nothing is a piece
size = 2 ** L
T = np.zeros((size, size))
for s in range(size):
    T[((s << 1) | (s >> (L - 1))) & (size - 1), s] = 1


def relative():
    """Any question about how things lie relative to each other: it does not change when everything is moved."""
    a = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    return left_over(a + a.conj().T, T, order=L)


def undisturbed(questions):
    """All that commutes with every given question."""
    rows = np.concatenate([np.kron(q, np.eye(size)) - np.kron(np.eye(size), q.T) for q in questions])
    _, s, v = np.linalg.svd(rows.conj().T @ rows)
    return v[s < 1e-9 * s[0]].conj()


calm = undisturbed([relative() for _ in range(3)])
moves_ = np.array([power(T, a).ravel() for a in range(L)])
same_span = np.linalg.matrix_rank(np.concatenate([calm, moves_]), 1e-8) == len(calm) == L
check("Matter in which everything is linked and nothing is a piece: whatever leaves all relative questions alone is a function of the common shift, and nothing else",
      same_span, f"{len(calm)} independent ones, and {L} powers of the shift")

metric = np.diag([1., -1, -1, -1])


def additive(rank_, tries=60):
    """Functions g(P^2) P...P that add up when two bodies are taken together. g is a polynomial in the mass squared, up to degree 3."""
    rows, sizes = [], []
    for _ in range(tries):
        a, b = (np.r_[np.sqrt(m * m + v @ v), v] for m, v in ((rng.uniform(.5, 2), rng.normal(size=3)), (rng.uniform(.5, 2), rng.normal(size=3))))
        parts = []
        for p in (a + b, a, b):
            shapes = [p] if rank_ == 1 else [np.outer(p, p).ravel(), metric.ravel()]
            parts.append(np.array([s * (p @ metric @ p) ** k for s in shapes for k in range(4)]).T)
        rows.append(parts[0] - parts[1] - parts[2])
        sizes.append(sum(abs(x) for x in parts))
    s = np.linalg.svd(np.concatenate(rows) / np.concatenate(sizes).max(0), compute_uv=False)
    return int((s < 1e-9).sum())


check("It must also add up over bodies that are far apart. For spin 2 that leaves f x (energy and momentum), with one number f for all bodies. For spin 3 it leaves nothing",
      (additive(1), additive(2)) == (1, 0), "ways left for spin 2 and 3: 1 and 0")



def double_commutant():
    """What commutes with everything that commutes with given charges P: only functions of P. For any charges, any matter."""
    n = 6
    labels = rng.integers(0, 3, (n, 2))                                                # values of two charges on n states
    u = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
    free = np.array([[(labels[a] == labels[b]).all() for b in range(n)] for a in range(n)])
    basis = [u @ np.outer(np.eye(n)[a], np.eye(n)[b]) @ u.conj().T for a in range(n) for b in range(n) if free[a, b]]
    rows = np.concatenate([np.kron(q, np.eye(n)) - np.kron(np.eye(n), q.T) for q in basis])
    s = np.linalg.svd(rows, compute_uv=False)
    return int((s < 1e-9).sum()), len({tuple(x) for x in labels})


pairs = [double_commutant() for _ in range(8)]
check("That is a known theorem and holds for any matter: what is left alone by all questions that leave the total alone, is a function of the total", all(a == b for a, b in pairs), f"{pairs}")


def weight(kind, m):
    """How large the largest component of a field gets for a quantum of mass m and energy 1, squared and summed over its states."""
    p = np.array([1., 0, 0, np.sqrt(1 - m * m)])
    if kind == "scalar":
        return 1.
    if kind == "split":                                                                # (2,0): both ways to swing apart. Four boosts of a half spin
        return ((1 + p[3]) / m) ** 4
    low_ = p * [1, -1, -1, -1]
    pi = metric - np.outer(low_, low_) / m ** 2                                        # symmetric tensor without trace, spin 2 part
    along = np.array([1., 0, 0, -1.])                                                  # the component that grows
    return (along @ pi @ along) ** 2 * (1 - 1 / 3)


ms = np.array([1e-2, 1e-3])
grows = {kind: -np.diff(np.log([weight(kind, m) for m in ms]))[0] / np.diff(np.log(ms))[0] / 2 for kind in ("scalar", "tensor", "split")}
least = {kind: 1 + g for kind, g in grows.items()}                                     # sum over m^2 of m^(2 (d - 2)) x weight must be finite: d > 1 + g
check("Without particles: a property of matter that could split light, or give it a cone of its own, has at least 3 powers of 1/length, since odds are never negative. To couple without a length it would need 2. Only a plain number can have 2",
      abs(least["split"] - 3) < 1e-3 and abs(least["tensor"] - 3) < 1e-3 and least["scalar"] == 1, ", ".join(f"{k}: at least {v:.2f}" for k, v in least.items()))

kk = rng.normal(size=4)
hh = rng.normal(size=(4, 4))
hh = hh + hh.T
k_up = metric @ kk
riem = lambda a, b, c, e: -.5 * (kk[b] * kk[c] * hh[a, e] + kk[a] * kk[e] * hh[b, c] - kk[a] * kk[c] * hh[b, e] - kk[b] * kk[e] * hh[a, c])
scalar_curv = sum(metric[a, a] * metric[b, b] * riem(a, b, a, b) for a in range(4) for b in range(4))
by_number = k_up @ hh @ k_up - (kk @ k_up) * np.trace(metric @ hh)
check("And a plain number couples only to the part of the curvature that is zero where there is no matter. So it changes nothing in empty space",
      abs(abs(scalar_curv) - abs(by_number)) < 1e-9 * abs(by_number) + 1e-12)

print("--- 4. Forces and a smallest length")
gx, gw = np.polynomial.legendre.leggauss(200)
on = lambda a, b: ((b - a) / 2 * gx + (a + b) / 2, (b - a) / 2 * gw)


def leak(p):
    """A thing of speed 1 acts on another by a loop. Waves are cut smoothly at length 1, in one frame. Difference between a wave in space and one in time, over p^2."""
    k, wk = on(0, 9 + p)
    t, wt = on(-1, 1)
    cut = lambda k2: np.exp(-k2)
    first_x = (wk[:, None] * wt * k[:, None] * cut(k[:, None] ** 2 - k[:, None] * p * t + p * p / 4)).sum() / (8 * np.pi ** 2)
    first_t = (wk * k * cut(k ** 2)).sum() / (4 * np.pi ** 2)
    u, wu = on(0, np.log(1 + 18 / p))                                              # sigma = e^u, so d sigma / sigma = du
    second_x = (wu[:, None] * wt * cut(p * p * (np.exp(2 * u)[:, None] + t * t - 1) / 4)).sum() / (16 * np.pi ** 2)
    y, wy = on(np.log(p * 1e-7), np.log(9))
    second_t = (wy * np.exp(2 * y) * cut(np.exp(2 * y)) / (4 * np.exp(2 * y) + p * p)).sum() / (2 * np.pi ** 2)
    return -4 * ((first_x - first_t) - p * p / 2 * (second_x - second_t)) / p ** 2


waves = np.array([.4, .2, .1, .05, .025, .0125])
leaks = 4 * np.pi ** 2 * np.array([leak(p) for p in waves])
rest = (abs(leaks) - 1 / 6) / waves ** 2                                               # what is left when the fixed share is taken away, over p^2
per_fold = np.diff(rest) / np.diff(np.log(waves))
check("Gemini is right: with forces, a smooth cut that knows who is at rest changes the top speed of a thing by a fixed share, however long the waves are",
      abs(abs(leaks[-1]) - 1 / 6) < 1e-3, f"4 pi^2 x leak: {abs(leaks[0]):.4f} ... {abs(leaks[-1]):.4f}, limit 1/6 = {1 / 6:.4f}")
check("That share is one number for each kind of thing, and theorem H needs it to be zero already. When it is, the rest falls like (least length / wave length)^2, times a logarithm",
      abs(per_fold[-1] - 1 / 12) < 1e-3, f"the logarithm comes with {per_fold[-1]:.4f} (1/12 = {1 / 12:.4f})")
need = {a: (1.6e-35 / a, (1 + np.log(a / 1.6e-35) / 12) * (1.6e-35 / a) ** 2 / 4 / np.pi ** 2) for a in (1e-18, 1., 1e6)}
check("What counts here is how much a body shows outside, to first order: (least length / size). The rest of the leak is smaller than that by about the same factor once more",
      all(got < 1e-15 * want for want, got in need.values()), "; ".join(f"{a:.0e} m: need below {w:.0e}, leak {g:.0e}" for a, (w, g) in need.items()))



def fair_room(shells, k=1.):
    """Two things in a finite room with a pull that is the same for all who move. How much do two moving viewpoints differ about it, for a smooth and a sharp lump?"""
    m = np.arange(shells)
    raise_ = np.diag(np.sqrt(m[1:] * (m[1:] - 1 + 2 * k)), -1)
    both = lambda A: np.kron(A, np.eye(shells)) + np.kron(np.eye(shells), A)
    E, U = both(np.diag(m + k)), both(raise_)
    v, w = np.linalg.eigh(E @ E - (U @ U.T + U.T @ U) / 2)                              # how fast the two move past each other
    pull = (w * np.exp(-v / 9)) @ w.T
    boost_ = 1j * (U - U.T) / 2
    out = []
    for lump in (np.kron(np.exp(-1.6 * m), np.exp(-1.3 * m) * (-1.) ** m), np.kron(1. * (m == shells - 1), 1. * (m == 0))):
        lump = lump / np.linalg.norm(lump)
        out.append(np.linalg.norm((boost_ @ pull - pull @ boost_) @ lump) / np.linalg.norm(boost_ @ (pull @ lump)))
    return out


rooms = {s: fair_room(s) for s in (6, 9, 12, 15, 18)}
smooth = [v[0] for v in rooms.values()]
check("A finite room with a pull in it can be as alike as one wants. The misfit sits in the last shell and falls by a fixed factor for each new shell, for smooth lumps. In the last shell itself it stays",
      all(b < a / 10 for a, b in zip(smooth, smooth[1:])) and rooms[18][1] > 1e-3, "; ".join(f"{s} shells: {v[0]:.0e}" for s, v in rooms.items()) + f"; in the last shell {rooms[18][1]:.0e}")

print("--- 5. The chain")
text = (SPRINT3 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0]
cells = [[c.strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|")]
chain = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in cells if len(r) == 7 and r[0] != "Id" and not r[0].startswith("-")}
new = {}
for key, (laws, rests, under) in chain.items():
    if "(B)" in under:
        rests, under = rests + ["cone"], [c for c in under if c != "(B)"]
    new[key] = (laws, rests, under)
    if key == "H":
        new["rel"] = (["2a", "1b"], ["C", "H", "moves"], ["(E)"])
    if key == "S":
        new["cone"] = (["1a"], ["rel", "S", "P", "C"], ["(L)"])
done = {}
for key, (laws, rests, under) in new.items():
    assert all(r in done for r in rests), (key, rests)
    done[key] = set(laws) | set(under) | set().union(*(done[r] for r in rests))
inputs = set().union(*done.values())
up = lambda key: set(new[key][1]).union(*(up(r) for r in new[key][1])) if new[key][1] else set()
check("The new proof of 'cone' also uses S. Still no circle, and 14 inputs if both rows hold",
      len(inputs) == 14 and up("cone") == {"C", "H", "P", "S", "U", "X", "edge", "moves", "odds", "rel"}, " ".join(sorted(up("cone"))))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
