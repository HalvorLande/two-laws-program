"""Sprint 3, turn 3. Another road to the full equation of gravity, and what is left of (v) and (E).

Part 1  Ripples of gravity must weigh what everything else weighs. This is the heart of the known
        theorem that leads from first order to Einstein's full equation, without any pasting.
Part 2  (v) follows from (E): with nothing settled there is one state, it is neutral, and nothing
        that is possible has odds zero.
Part 3  Theorem G does not need (E): the price law holds around whatever has been settled.
Part 4  (E) cannot be derived: a world with a settled ether obeys the clauses.
Part 5  The chain with these changes.

Run:  python -B -X utf8 -W error s3_t003_empty_room.py [seed]
"""
import sys

import numpy as np
from scipy.linalg import block_diag, expm

from s3_pages import SPRINT2

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 33
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def rand(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


print("--- 1. Gravity weighs itself")


def angle(a, b):
    return a[0] * b[1] - a[1] * b[0]


def matter(a, b, q):
    """Two pieces of matter (no spin, no mass) and one ripple q. Strength 1."""
    return (angle(a, q) * angle(b, q) / angle(a, b)) ** 2


def ripples(a, b, c):
    """Three ripples, a and b swinging one way and c the other. Strength 1."""
    return (angle(a, b) ** 3 / (angle(b, c) * angle(c, a))) ** 2


def scattering(L, T):
    """Shape that relativity leaves for: matter 1 and 2 meet ripples 3 and 4, times each of the three denominators."""
    s, t, u = [angle(L[0], L[j]) * angle(T[0], T[j]) for j in (2, 1, 3)]
    return (angle(L[2], L[0]) * angle(T[0], T[3])) ** 4, s, t, u


def through_matter():
    """Ripple 3 is swallowed by 1 and ripple 4 by 2. In between runs matter."""
    l1, l3, t2, t4 = rand(4, 2)
    a, b, c, d = rand(4)
    lp, tp = -(c * l1 + d * l3), a * t2 + b * t4
    L, T = [l1, a * lp, l3, b * lp], [c * tp, t2, d * tp, t4]
    shape, s, t, u = scattering(L, T)
    return matter(l1, lp, l3) * matter(t2, tp, t4) / (shape / (t * u)), abs(sum(map(np.outer, L, T))).max() + abs(s)


def through_ripple():
    """1 and 2 make a ripple, and that ripple meets 3 and 4. Here gravity pulls on gravity."""
    l1, l2, t3, t4 = rand(4, 2)
    a, b, c, d = rand(4)
    lp, tp = -(c * l1 + d * l2), a * t3 + b * t4
    L, T = [l1, l2, a * lp, b * lp], [c * tp, d * tp, t3, t4]
    shape, s, t, u = scattering(L, T)
    return matter(l1, l2, lp) * ripples(tp, t4, t3) / (shape / (s * u)), abs(sum(map(np.outer, L, T))).max() + abs(t)


mm = [through_matter() for _ in range(20)]
mr = [through_ripple() for _ in range(20)]
check("Energy and momentum are kept in all 40 trials", max(v[1] for v in mm + mr) < 1e-8)
first, second = np.array([v[0] for v in mm]), np.array([v[0] for v in mr])
check("Both ways to the same result need the same number: (matter's weight)^2 = matter's weight x gravity's own weight",
      np.ptp(first.real) < 1e-6 and abs(first.imag).max() < 1e-6 and abs(first.mean() - second.mean()) < 1e-6 and abs(first.mean()) > .5 and np.ptp(second.real) < 1e-6,
      f"{first.mean().real:.6f} and {second.mean().real:.6f}")
l = rand(3, 2)
new_kind = lambda k: abs((angle(k * l[0], k * l[1]) * angle(k * l[1], k * l[2]) * angle(k * l[2], k * l[0])) ** 2)
usual = lambda k: abs(ripples(*(k * l)))
power = lambda f: np.log(f(3.) / f(1.)) / np.log(3) / 2          # momentum goes like k^2
check("The only other way three ripples can meet has four more powers of momentum, so it comes with a length to the fourth power, and (L) removes it",
      abs(power(new_kind) - power(usual) - 4) < 1e-9, f"powers {power(usual):.0f} and {power(new_kind):.0f}")

print("--- 2. (v) from (E)")


def unitary(n):
    q, r = np.linalg.qr(rand(n, n))
    return q * (np.diag(r) / abs(np.diag(r)))


# what is seen comes in groups: energy, charge, number of clear states seen, ways left on the edge
groups = [(0, 0, 1, 24), (1, 1, 2, 9), (1, -1, 2, 9), (2, 0, 3, 3), (2, 2, 1, 3), (2, -2, 1, 3), (3, 1, 1, 1), (3, -1, 1, 1)]
D = sum(s * w for _, _, s, w in groups)
starts = np.cumsum([0] + [s * w for _, _, s, w in groups])


def seen(rho):
    """What is left of a state when the edge is not looked at: one matrix for each group."""
    return [np.trace(rho[i:j, i:j].reshape(s, w, s, w), axis1=1, axis2=3) for (_, _, s, w), i, j in zip(groups, starts, starts[1:])]


empty = np.eye(D) / D
odds = np.concatenate([np.linalg.eigvalsh(b) for b in seen(empty)])
check("With nothing settled, no question about what is seen has odds zero: the least is at least 1/D", odds.min() >= 1 / D - 1e-15 and np.ptp(odds) > .01, f"least {odds.min():.4f}, 1/D = {1 / D:.4f}")
psi = rand(D)
psi /= np.linalg.norm(psi)
hard = np.outer(psi, psi.conj())
shift, phase = np.roll(np.eye(D), 1, axis=0), np.diag(np.exp(2j * np.pi * np.arange(D) / D))
moved = np.zeros((D, D), complex)
for a in range(D):
    x = np.linalg.matrix_power(shift, a) @ hard @ np.linalg.matrix_power(shift, a).T
    for b in range(D):
        z = np.diag(phase) ** b
        moved += (z[:, None] * x) * z.conj()
check("There is only one such state: average any state over moves, and it is the even one", abs(moved / D ** 2 - empty).max() < 1e-12)
charge = np.concatenate([np.full(s * w, float(q)) for _, q, s, w in groups])
whole = np.eye(D) / D ** .5                                         # the room and the rest, settled together
turn = np.exp(.7j * charge)
U = unitary(D)
check("The whole is neutral: turning the inner phase of the room and turning the rest back does nothing. The same for every other move",
      abs(turn[:, None] * whole * turn.conj() - whole).max() < 1e-12 and abs(U @ whole @ U.conj().T - whole).max() < 1e-12)
check("The charge of the room by itself is open, with zero on average", abs(charge.mean()) < 1e-12 and charge.std() > .3, f"spread {charge.std():.2f}")
known = np.array([0 if q < 0 else 1 for _, q, _, _ in groups])       # someone has settled: no negative charge
settled = np.concatenate([np.full(s * w, float(k)) for (_, _, s, w), k in zip(groups, known)])
bad = np.concatenate([np.linalg.eigvalsh(b) for b in seen(np.diag(settled / settled.sum()))])
check("If something about charge is settled, (v) fails: some odds are zero and the room is not neutral on average",
      bad.min() < 1e-15 and settled @ charge / settled.sum() > .1)

print("--- 3. The price law around whatever has been settled")


def price(rho, area):
    """Visible entropy + average of eta x area."""
    out = 0
    for b, a in zip(seen(rho), area):
        p = np.linalg.eigvalsh(b)
        p = p[p > 1e-15]
        out += -(p * np.log(p)).sum() + p.sum() * a
    return out


def slopes(rho, keep, area, eps=1e-3):
    """First and second derivative of the price for a random small change that leaves the settled part alone."""
    b = rand(D, D)
    b = keep @ (b + b.conj().T) @ keep
    b = b - keep * np.trace(b @ rho).real / np.trace(keep @ rho).real
    b /= np.linalg.norm(b, 2)
    step = lambda e: (rho + e * (rho @ b + b @ rho) / 2)
    up, mid, down = (price(step(e), area) for e in (eps, 0, -eps))
    return (up - down) / (2 * eps), (up + down - 2 * mid) / eps ** 2


area = [np.log(w) for *_, w in groups]
worst, curved = 0, []
for trial in range(12):
    blocks = []
    for _, _, s, w in groups:                                       # settle something about what is seen, in a random direction
        k = rng.integers(0, s + 1) if trial else s
        v = unitary(s)[:, :k]
        blocks.append(np.kron(v @ v.conj().T, np.eye(w)))
    keep = block_diag(*blocks)
    if np.trace(keep).real < 5:
        continue
    for _ in range(4):
        one, two = slopes(keep / np.trace(keep).real, keep, area)
        worst = max(worst, abs(one))
        curved.append(two)
check("Whatever has been settled about what is seen: no small change moves the price at first order, and it can only fall at second",
      worst < 1e-6 and max(curved) < 0 and len(curved) > 20, f"{len(curved)} changes, slope at most {worst:.0e}")
stiff = [np.mean(area)] * len(groups)
check("On a fixed net, whose area does not answer, it does move", max(abs(slopes(empty, np.eye(D), stiff)[0]) for _ in range(6)) > 1e-3)
half = block_diag(*[np.kron(np.eye(s), np.diag([1.] * (w - w // 2 if i % 2 else w) + [0.] * (w // 2 if i % 2 else 0))) for i, (_, _, s, w) in enumerate(groups)])
check("If something about the edge itself could be settled, area would no longer be the right count",
      max(abs(slopes(half / np.trace(half), half, area)[0]) for _ in range(6)) > 1e-3)

print("--- 4. A settled ether")
up, sx, sz, sy = np.diag([1., 0]), np.array([[0, 1], [1, 0]]), np.diag([1., -1]), np.array([[0, -1j], [1j, 0]])


def on(op, i, n):
    out = np.eye(1)
    for k in range(n):
        out = np.kron(out, op if k == i else np.eye(2))
    return out


most_up = np.diag([1. if bin(i).count("1") <= 1 else 0 for i in range(8)])    # in a cell of three, most point up
P = np.kron(most_up, most_up)                                                   # two such cells touch
rho = P / np.trace(P)
exchange = np.zeros((64, 64))
for i in range(8):
    for j in range(8):
        exchange[8 * j + i, 8 * i + j] = 1
law = expm(-.4j * exchange)                                                     # like acts on like, little by little
S = lambda r: float(-sum(p * np.log(p) for p in np.linalg.eigvalsh(r) if p > 1e-14))
cell = lambda r, a: np.trace(r.reshape(8, 8, 8, 8), axis1=1, axis2=3) if a == 0 else np.trace(r.reshape(8, 8, 8, 8), axis1=0, axis2=2)
rows, cols = np.nonzero(P)
inside = np.zeros((64, 64), complex)
inside[np.ix_(rows, rows)] = unitary(len(rows))                                  # any move that keeps what is settled
turned = expm(-.5j * sum(on(sx, i, 3) for i in range(3)))
clauses = {
    "0a 0b the whole is settled, and the room is a part of it": abs(np.linalg.norm(P / np.trace(P) ** .5) - 1) < 1e-12 and S(rho) > 2,
    "0c finitely many alternatives": np.trace(P) == 16,
    "0d 0i two alike cells change each other, little by little": abs(law @ law.conj().T - np.eye(64)).max() < 1e-12 and abs(law - np.eye(64)).max() > .1,
    "0e facing shows": abs(turned @ most_up @ turned.conj().T - most_up).max() > .1,
    "0f places are alike": abs(exchange @ rho @ exchange - rho).max() < 1e-12,
    "0g something is open": .1 < np.trace(rho @ on(up, 0, 6)) < .9,
    "0h 2d something is settled, and it stays": abs(law @ P @ law.conj().T - P).max() < 1e-12,
    "2a all that is not settled is alike": abs(inside @ rho @ inside.conj().T - rho).max() < 1e-12,
    "2c cells share nothing": abs(S(cell(rho, 0)) + S(cell(rho, 1)) - S(rho)) < 1e-12,
}
check("The clauses that a small world can show all hold", all(clauses.values()), ", ".join(k[:5] for k, v in clauses.items() if not v) or f"{len(clauses)} tests")
lean = [np.trace(rho @ on(up, i, 6)) for i in range(6)]
side = [np.trace(rho @ (np.eye(64) + on(sx, i, 6)) / 2) for i in range(6)]
check("And yet every cell prefers one direction. So (E) fails, and with it the light cone for all", min(lean) > .6 and max(abs(v - .5) for v in side) < 1e-12, f"up {lean[0]:.2f}, sideways {side[0]:.2f}")
loss = [np.log(8 ** n) - n * np.log(np.trace(most_up)) for n in (1, 2, 10)]
check("An ether takes the same share of the room in every cell, a stone does not. The laws do not forbid either", np.allclose(np.array(loss) / np.array([1, 2, 10]), loss[0]) and loss[0] > .5, f"{loss[0]:.2f} for each cell")

print("--- 5. The chain")
rows = [[c.strip() for c in line.strip("|").split("|")] for line in (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0].splitlines()
        if line.startswith("|")][2:]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in rows}
new = {k: (list(a), list(b), [x for x in c if x not in ("(A)", "(v)")]) for k, (a, b, c) in old.items()}
new["G"] = (["0a", "0b", "0c", "0e", "1a", "2a", "2c"], ["C", "H", "J2"], ["(w)"])
new["7b"] = ([], ["7", "8", "11", "C", "J2", "P"], ["(L)", "(m)"])


def roots(ch, k, path=()):
    assert k not in path, "circle"
    out = set(ch[k][0]) | set(ch[k][2])
    for above in ch[k][1]:
        out |= roots(ch, above, path + (k,))
    return out


was, now = {k: roots(old, k) for k in old}, {k: roots(new, k) for k in new}
codes = lambda t: sorted({c for v in t.values() for c in v if c[0] == "("})
check("No circles, and 9 conditions instead of 12", (len(codes(was)), len(codes(now))) == (12, 9) and set(codes(was)) - set(codes(now)) == {"(A)", "(b)", "(v)"})
check("Everything that used (v) rests on (E)", all("(E)" in now[k] for k in old if "(v)" in was[k]) and sum("(v)" in was[k] for k in old) == 16)
worse = {k: now[k] - was[k] for k in old if now[k] - was[k]}
check("The price of the new road: five results now need (k) as well", {k for k in worse} == {"7b", "dark", "hole", "17", "18"} and all(v == {"(k)"} for v in worse.values()))
print("       " + ", ".join(f"{c} {sum(c in v for v in now.values())}" for c in codes(now)))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
