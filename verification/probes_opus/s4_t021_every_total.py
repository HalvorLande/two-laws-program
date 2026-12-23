"""Sprint 4, turn 21. One argument against every total with a direction, whatever the thing is that carries it.

Gemini (turn 20) says that things without mass have no table of own spin. That is right for one helicity, and wrong for a pair of
helicities +1/2 and -1/2: there is one, and it passes lines 2, 4, 5 and 6 of 'flow'. So a list of cases is not safe.
The general argument: a trade that keeps the total and loses no inner state keeps the mean square of the reading. The mean square
is a table made from one speed. Only constants and the speed itself add up in a trade, and a constant one cannot be positive.

Run:  python -B -X utf8 -W error s4_t021_every_total.py [seed]
"""
import itertools
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Without mass")
g = np.diag([-1., 1, 1, 1])
eps = np.zeros((4,) * 4)
for perm in itertools.permutations(range(4)):
    eps[perm] = np.linalg.det(np.eye(4)[list(perm)])


def spin(j):
    m = np.arange(j, -j - 1, -1)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return np.array([(up + up.T) / 2, (up - up.T) / 2j, np.diag(m)])


def boost(u):
    """The straight boost that takes rest to the four-velocity u."""
    w = u[1:]
    b = np.eye(4)
    b[0, 0], b[0, 1:], b[1:, 0] = u[0], w, w
    b[1:, 1:] += np.outer(w, w) / (1 + u[0])
    return b


def speed(size=1.5):
    w = rng.normal(size=3) * size
    return np.concatenate([[np.sqrt(1 + w @ w)], w])


def own_spin(u, j):
    """z^{mu nu} = eps^{mu nu rho sigma} u_rho s_sigma, with s the spin carried along by the straight boost. A matrix for each mu nu."""
    s = np.einsum("mi,iab->mab", boost(u)[:, 1:], spin(j))
    return np.einsum("mnrs,r,sab->mnab", eps, g @ u, np.einsum("mn,nab->mab", g, s))


def turn(R, j):
    """The turn R of space, acting on the spin."""
    axis = np.array([R[2, 1] - R[1, 2], R[0, 2] - R[2, 0], R[1, 0] - R[0, 1]]) / 2
    angle = np.arctan2(np.linalg.norm(axis), (np.trace(R) - 1) / 2)
    if angle > np.pi - 1e-6:                                                            # a half turn: the axis is the direction that stays
        axis = np.linalg.eigh((R + R.T) / 2)[1][:, -1]
    axis = axis / max(np.linalg.norm(axis), 1e-300)
    e, v = np.linalg.eigh(np.einsum("i,iab->ab", axis, spin(j)))
    return v @ np.diag(np.exp(-1j * angle * e)) @ v.conj().T


def moved(lam, u, j):
    """How far z is from going along with the move lam: D z(u) D^+ against lam^-1 lam^-1 z(lam u)."""
    v = lam @ u
    small = np.linalg.inv(boost(v)) @ lam @ boost(u)
    D = turn(small[1:, 1:], j)
    here = np.einsum("ab,mnbc,cd->mnad", D, own_spin(u, j), D.conj().T)
    back = np.linalg.inv(lam)
    there = np.einsum("mr,ns,rsab->mnab", back, back, own_spin(v, j))
    return abs(here - there).max()



half_y, half_z = np.diag([1., -1, 1, -1]), np.diag([1., -1, -1, 1])
UP = [(m, n) for m in range(4) for n in range(m)]
pauli = 2 * spin(.5)
one2, nil = np.eye(2), np.zeros((2, 2))
gam = [np.block([[nil, one2], [one2, nil]])] + [np.block([[nil, x], [-x, nil]]) for x in pauli]
sigma = np.array([[.5j * (gam[m] @ gam[n] - gam[n] @ gam[m]) for n in range(4)] for m in range(4)])


def light(size=1.):
    w = rng.normal(size=3) * size
    return np.concatenate([[np.linalg.norm(w)], w])


def waves(p):
    """The two waves with energy p0 and helicity -1/2 and +1/2 of a thing without mass."""
    v = np.linalg.eigh(np.einsum("i,iab->ab", p[1:] / p[0], pauli))[1]
    return np.sqrt(2 * p[0]) * np.array([np.r_[v[:, 0], 0, 0], np.r_[0, 0, v[:, 1]]]).T


def table0(p):
    w = waves(p)
    return np.einsum("ax,ab,mnbc,cy->mnxy", w.conj(), gam[0], sigma, w)


def spectrum_misfit(lam, p):
    """The table at the moved speed must be the moved table, up to a change of inner states: compare all mean squares."""
    here = np.einsum("mr,ns,rsab->mnab", lam, lam, table0(p))
    there = table0(lam @ p)
    return abs(np.einsum("mnab,rsba->mnrs", here, here) - np.einsum("mnab,rsba->mnrs", there, there)).max() / abs(there).max() ** 2


p = light()
misfit = max(spectrum_misfit(L, light()) for L in (half_y, half_z, boost(speed(.5)), boost(speed(.5))) for _ in range(5))
sizes = [abs(np.trace(table0(p)[m, n])) for m, n in UP]
single = max(abs(table0(p)[m, n, k, k]) for m, n in UP for k in (0, 1))
check("A thing without mass that has both helicities +1/2 and -1/2 does have a table with two directions, and it goes along with every move. For one helicity alone it is zero, as Gemini says",
      misfit < 1e-9 and abs(table0(p)).max() > .1 * p[0] and single < 1e-12, f"misfit {misfit:.0e}, size {abs(table0(p)).max() / p[0]:.2f} x energy, one helicity {single:.0e}")

def room_for(readings, u, v):
    """How many ways are left to join the speeds u and v, if all these readings must stay as they are."""
    rows = [np.kron(np.eye(len(a)), a) - np.kron(b.T, np.eye(len(b))) for a, b in readings(u, v)]
    s = np.linalg.svd(np.concatenate(rows), compute_uv=False)
    return int((s < 1e-9).sum())



def joins(kind, make):
    return {room_for(lambda u, v: [(kind(u)[m, n], kind(v)[m, n]) for m, n in UP], make(), make()) for _ in range(20)}


def along_x():
    x = rng.uniform(.2, 3)
    return np.array([x, x, 0, 0])


def mixed_spin(u):
    """Two things of equal mass, without spin and with spin one, seen as one thing with four inner states."""
    out = np.zeros((4, 4, 4, 4))
    e = boost(u)[:, 1:]
    for i in range(3):
        swap = np.zeros((4, 4))
        swap[0, i + 1] = swap[i + 1, 0] = 1
        out += np.einsum("mn,ab->mnab", np.outer(u, e[:, i]) - np.outer(e[:, i], u), swap)
    return out


def dual(u):
    return np.einsum("mnrs,rsab->mnab", eps, np.einsum("rm,sn,mnab->rsab", g, g, own_spin(u, .5)))


def straight():
    x = rng.uniform(-2, 2)
    return np.array([np.cosh(x), np.sinh(x), 0, 0])


left = {"no mass": joins(table0, light), "no mass, one line": joins(table0, along_x), "spin 0 with spin 1": joins(mixed_spin, speed), "mirror table": joins(dual, speed),
        "own spin, one line": joins(lambda u: own_spin(u, .5), straight)}
single_cut = {room_for(lambda u, v: [(own_spin(u, .5)[0, 1], own_spin(v, .5)[0, 1])], straight(), straight()) for _ in range(5)}
check("None of them leaves a way to join two speeds, not even along one line, if cuts that face every way are read. With one cut only, all ways along the line are left (Gemini)",
      all(v == {0} for v in left.values()) and single_cut == {4}, f"{left}; one cut {single_cut}")

print("--- 2. All at once")
def bounce():
    """Speeds of two equal things before and after they bounce off each other."""
    u, v = speed(), speed()
    P = u + v
    M = np.sqrt(-(P @ g @ P))
    rest = boost(P / M)
    a = rng.normal(size=3)
    a *= np.sqrt(M ** 2 / 4 - 1) / np.linalg.norm(a)
    x, y = rest @ np.concatenate([[M / 2], a]), rest @ np.concatenate([[M / 2], -a])
    assert abs(x + y - P).max() < 1e-9 and all(abs(w @ g @ w + 1) < 1e-8 for w in (x, y))
    return (u, v), (x, y)




def bounce0():
    """The same without mass."""
    p, q = light(), light()
    P = p + q
    M = np.sqrt(-(P @ g @ P))
    rest = boost(P / M)
    a = rng.normal(size=3)
    a *= M / 2 / np.linalg.norm(a)
    x, y = rest @ np.r_[M / 2, a], rest @ np.r_[M / 2, -a]
    assert abs(x + y - P).max() < 1e-9 and max(abs(w @ g @ w) for w in (x, y)) < 1e-9
    return (p, q), (x, y)


def kept_in_trades(make, functions, trades=40):
    """Which mixtures of these functions of one speed add up to the same before and after every trade."""
    rows = []
    for _ in range(trades):
        (a, b), (c, d) = make()
        rows.append(np.array([f(a) + f(b) - f(c) - f(d) for f in functions]).reshape(len(functions), -1).T)
    s = np.linalg.svd(np.concatenate(rows), compute_uv=False)
    return int((s < 1e-9 * s[0]).sum())


powers = [lambda u, e=e: np.array([np.prod(u ** np.array(e))]) for e in itertools.product(range(4), repeat=4) if sum(e) <= 3 and e[0] <= 1]
n_kept = {name: kept_in_trades(make, powers, 200) for name, make in (("mass", bounce), ("no mass", bounce0))}
check("Of all functions of one speed up to the third power, a trade keeps five only: a constant, and the four numbers of the speed. This is energy, momentum and charge",
      n_kept == {"mass": 5, "no mass": 5}, f"{len(powers)} functions, kept {n_kept}")

ginv = g
G4 = np.einsum("mr,ns->mnrs", ginv, ginv) - np.einsum("ms,nr->mnrs", ginv, ginv)


def U4(u):
    x = np.einsum("m,r,ns->mnrs", u, u, ginv)
    x = x - x.transpose(1, 0, 2, 3)
    return x - x.transpose(0, 1, 3, 2)


def square(z):
    return np.einsum("mnab,rsba->mnrs", z, z).real / z.shape[-1]


def flat(t):
    return np.array([[t[m, n, r, s] for r, s in UP] for m, n in UP])


def fit(kind, make):
    worst = 0
    share = None
    A = lambda u: np.stack([flat(x).ravel() for x in (G4, eps, U4(u))], 1)
    pts = [make() for _ in range(6)]
    X, y = np.concatenate([A(u) for u in pts]), np.concatenate([flat(square(kind(u))).ravel() for u in pts])
    share = np.linalg.lstsq(X, y, rcond=None)[0]
    return share, abs(X @ share - y).max() / abs(y).max()


fits = {"own spin 1/2": fit(lambda u: own_spin(u, .5), speed), "own spin 1": fit(lambda u: own_spin(u, 1), speed), "mirror table": fit(dual, speed), "spin 0 with 1": fit(mixed_spin, speed), "no mass": fit(table0, light)}
check("The mean square of each of these tables is made of three pieces: two that are constant and one with the speed squared",
      all(bad < 1e-9 for _, bad in fits.values()) and all(abs(c[2]) > 1e-3 for c, _ in fits.values()), ", ".join(f"{k} {np.round(c, 2)}" for k, (c, _) in fits.items()))
constant = kept_in_trades(bounce, [lambda u: G4, lambda u: eps, U4]), kept_in_trades(bounce0, [lambda u: G4, lambda u: eps, U4])
lowest = [np.linalg.eigvalsh(flat(np.cos(t) * G4 + np.sin(t) * eps)) for t in np.linspace(0, 2 * np.pi, 73)]
check("A trade keeps the constant pieces only. And no mixture of these is a mean square: three of its six values are always negative. So the mean square is zero, and the table with it",
      constant == (2, 2) and all((e > .1).sum() == 3 and (e < -.1).sum() == 3 for e in lowest), "73 mixtures")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
