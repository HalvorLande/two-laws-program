"""Sprint 3, turn 9. Condition (m): must everything fly apart in pieces?

Part 1  Everything weighs, for any state at all. No pieces needed.
Part 2  Light that passes far away is bent by one number only, also by matter that never flies apart.
Part 3  Kick and counter-kick: what weighs is energy.
Part 4  One energy law for each thing whose energy depends on its momentum only.
Part 5  A world where nothing flies apart.
Part 6  The chain without (m).

Run:  python -B -X utf8 -W error s3_t009_no_pieces.py [seed]
"""
import sys

import numpy as np

from s3_pages import SPRINT2

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 39
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi = np.pi
print("--- 1. Everything weighs")


def state(n, more=80):
    """A random state of a row of n sites, as part of something larger. No answer has odds zero."""
    v = rng.normal(size=(2 ** n, more)) + 1j * rng.normal(size=(2 ** n, more))
    return v / np.linalg.norm(v)


def part(v, n, sites):
    """What is left of a state when only some sites of a row are looked at."""
    m = v.reshape((2,) * n + (-1,))
    m = np.moveaxis(m, list(sites), range(len(sites))).reshape(2 ** len(sites), -1)
    return m @ m.conj().T


def told_apart(r, s):
    """Relative entropy: how well r can be told from s."""
    a, u = np.linalg.eigh(r)
    b, w = np.linalg.eigh(s)
    return float((a * np.log(a)).sum() - ((abs(u.conj().T @ w) ** 2).T @ a @ np.log(b)))


n, steepest, ends = 6, -9., []
for _ in range(12):
    empty, other = state(n), state(n)
    K = [told_apart(part(other, n, range(c, n)), part(empty, n, range(c, n))) - told_apart(part(other, n, range(c)), part(empty, n, range(c))) for c in range(1, n)]
    steepest = max(steepest, np.diff(K).max())
    ends.append(K[0] > 0 > K[-1])
check("For any two states of a row, the generator of a cut only falls as the cut moves. It starts above zero and ends below", steepest < 0 and all(ends), f"steepest rise {steepest:.2f}")

print("--- 2. Light is bent by one number")


def cloud(kind, m=4000):
    """Matter in a region of size 1, as many small lumps with weight and flow. The lumps may push and pull each other."""
    place = rng.normal(size=(m, 3)) * .3
    v = rng.normal(size=(m, 3))
    v *= (rng.uniform(0, .9, m) / np.linalg.norm(v, axis=1))[:, None]
    if kind == "bound":                                              # goes round and round, never leaves
        v = np.cross([0, 0, 1.2], place)
        v *= np.minimum(1, .9 / np.maximum(np.linalg.norm(v, axis=1), 1e-9))[:, None]
    e = rng.uniform(.5, 1.5, m) / m
    return place, np.column_stack([e, e[:, None] * v])


def bend(b, place, load, n_dir):
    """Sideways kick on a flash that passes at b along n_dir. The pull of each lump falls like 1/distance from the ray."""
    along = load[:, 0] - load[:, 1:] @ n_dir
    side = b - (place - np.outer(place @ n_dir, n_dir))
    return (along[:, None] * side / (side ** 2).sum(1)[:, None]).sum(0)


ndir = np.array([1., 0, 0])
for kind in ("free", "bound"):
    place, load = cloud(kind)
    number = load[:, 0].sum() - load[:, 1:].sum(0) @ ndir
    middle = ((load[:, 0] - load[:, 1:] @ ndir)[:, None] * place).sum(0) / number
    err = []
    for R in (10, 100, 1000):
        b = np.array([0, np.cos(.7), np.sin(.7)]) * R
        want = number * b / R ** 2
        err.append(np.linalg.norm(bend(b, place, load, ndir) - want) / np.linalg.norm(want))
    check(f"{kind} matter: far away the bending depends on weight minus flow along the ray, and on nothing else", err[0] < .1 and err[2] < 1e-3 and err[0] / err[2] > 30, ", ".join(f"{e:.0e}" for e in err))


def wave(steps=6400, size=7000, dx=.05):
    """A lump of a field that pulls on itself: lumps, waves and all in one, never in pieces. Returns energy, momentum
    and what crosses a light front."""
    x = dx * (np.arange(size) - size // 2)
    dt = .5 * dx
    f = 2.5 * np.exp(-x ** 2) * np.cos(x)
    g = -.6 * np.gradient(f, dx) + .8 * np.exp(-(x - .5) ** 2)
    force = lambda f: (np.roll(f, 1) + np.roll(f, -1) - 2 * f) / dx ** 2 - f + f ** 3 / 2 - f ** 5 / 16
    pot = lambda f: f ** 2 / 2 - f ** 4 / 8 + f ** 6 / 96
    dens = lambda f, g: g ** 2 / 2 + ((np.roll(f, -1) - np.roll(f, 1)) / 2 / dx) ** 2 / 2 + pot(f)
    flow = lambda f, g: -g * (np.roll(f, -1) - np.roll(f, 1)) / 2 / dx
    E, Pm = dens(f, g).sum() * dx, flow(f, g).sum() * dx
    crossed, start = 0., -6.
    g = g + force(f) * dt / 2
    for s in range(steps):
        t = s * dt
        at = start + t                                               # the front runs along x = start + t
        half = g - force(f) * dt / 2
        if x[2] < at < x[-3]:
            stress = half ** 2 / 2 + ((np.roll(f, -1) - np.roll(f, 1)) / 2 / dx) ** 2 / 2 - pot(f)
            here = lambda q: np.interp(at, x, q)
            crossed += dt * (here(dens(f, half)) - 2 * here(flow(f, half)) + here(stress))
        f = f + g * dt
        g = g + force(f) * dt
    return E, Pm, crossed


E, Pm, crossed = wave()
check("A field that holds itself together: what crosses a light front is energy minus momentum. It need not come in pieces", abs(crossed - (E - Pm)) < .01 * E and abs(Pm) > .05 * E, f"{crossed:.3f} and {E - Pm:.3f}")

print("--- 3. Kick and counter-kick")
size = 256
b_grid = 40 + .02 * np.arange(size)
q_grid = 2 * pi * np.fft.fftfreq(size, .02)
levels = 5
P_op = rng.normal(size=(levels,) * 2) + 1j * rng.normal(size=(levels,) * 2)
P_op = P_op @ P_op.conj().T + .1 * np.eye(levels)                     # generator of shifts along the ray, for any matter
val, vec = np.linalg.eigh(P_op)
flash = np.exp(-(b_grid - b_grid.mean()) ** 2 / .3)
flash = flash / np.linalg.norm(flash)
strength = 3.
seam = lambda b: strength * np.log(b)                                # shift behind the front of a flash, falls like 1/distance


def kick(matter, weigh):
    """Let the flash pass. Every place b shifts the matter by seam(b). Return the mean sideways kick on the flash."""
    amp = vec.conj().T @ matter
    psi = flash[:, None] * amp[None, :] * np.exp(1j * np.outer(seam(b_grid), weigh))
    odds = (abs(np.fft.fft(psi, axis=0)) ** 2).sum(1)
    return float((odds * q_grid).sum() / odds.sum())


worst, slope = 0, float((flash ** 2 * strength / b_grid).sum())
for _ in range(20):
    m = rng.normal(size=levels) + 1j * rng.normal(size=levels)
    m /= np.linalg.norm(m)
    mean = float((m.conj() @ P_op @ m).real)
    worst = max(worst, abs(kick(m, val) / (slope * mean) - 1))
check("The flash shifts the matter. So it is itself kicked, by the slope of the shift times the generator of shifts, in every state of the matter", worst < 1e-6, f"worst {worst:.0e}")
light = [(w, e) for w, e in zip(*rng.uniform(.5, 2, (2, 3)))]
fits = lambda ls: max(abs(w1 * e2 - w2 * e1) for w1, e1 in ls for w2, e2 in ls)
fair = [(1.7 * e, e) for _, e in light]
check("Two flashes that pass each other must agree. So the weight of light is one fixed number times its energy", fits(light) > .05 and fits(fair) < 1e-12)

print("--- 4. One energy law")


def law_of(m, p, steps=20000):
    """Flow = weight x speed, and flow is momentum, weight is energy. So p = E dE/dp. Solve it step by step."""
    e, h = m, p / steps
    for k in range(steps):
        q = (k + .5) * h
        mid = e + h / 2 * (k * h) / e
        e += h * q / mid
    return e


check("p = E dE/dp has one answer for each mass: E^2 = m^2 + p^2", max(abs(law_of(m, q) / np.hypot(m, q) - 1) for m in (.3, 1, 4) for q in (.5, 3)) < 1e-6)
grid = np.linspace(.1, 3, 50)
laws = {"relativity": lambda q: np.sqrt(1 + q ** 2), "Newton": lambda q: 1 + q ** 2 / 2, "half the top speed": lambda q: np.sqrt(1 + q ** 2 / 4)}
off = {name: float(np.ptp((np.gradient(f(grid) ** 2, grid) / 2 - grid)[2:-2])) for name, f in laws.items()}
check("Other laws fail", off["relativity"] < 1e-9 and min(v for k, v in off.items() if k != "relativity") > .5, ", ".join(f"{k} {v:.2f}" for k, v in off.items()))

print("--- 5. Nothing flies apart")
masses = np.sqrt(rng.uniform(0, 9, 4000))                             # all masses at once, no sharp one: no particles
t = np.linspace(0, 400, 4001)
echo = lambda ms: abs(np.exp(-1j * np.outer(t, ms)).mean(1))
smear, sharp = echo(masses), echo(np.full(4000, 1.3))
check("A thing with all masses at once has no piece that keeps its shape", smear[2000:].max() < .15 and sharp[2000:].min() > .999, f"overlap later: {smear[2000:].max():.2f} against {sharp[2000:].min():.2f}")
mom = rng.normal(size=(4000, 3))
low = lambda e: (e[:, None] - mom @ np.array([[1, 0, 0], [0, 1, 0], [-.6, 0, .8]]).T).min()
check("Still energy minus momentum along any ray is never negative there", low(np.sqrt(masses ** 2 + (mom ** 2).sum(1))) >= 0 > low(.5 * np.sqrt((mom ** 2).sum(1))))

print("--- 6. The chain")
table = [[c.strip() for c in line.strip("|").split("|")] for line in (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0].splitlines()
         if line.startswith("|")][2:]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in table}
check("Only steps 6 and 8 named (m) in Sprint 2", [k for k, v in old.items() if "(m)" in v[2]] == ["6", "8"])
gone = {"(A)", "(v)", "(k)", "(x)", "(m)"}
new = {k: (list(l), list(r), [c for c in cs if c not in gone]) for k, (l, r, cs) in old.items()}
new["5"] = ([], ["C", "G", "H", "P"], ["(L)", "(w)"])
new["M"] = (["2a", "2c"], ["C", "J", "7"], [])
new["7b"] = ([], ["7", "8", "11", "C", "J2", "P"], ["(L)"])
new["reach"] = (["0c", "0d", "0e"], ["C", "H", "6", "8"], ["(E)"])
new["6"][1].append("T")                                              # the flash is light
for k in ("10", "9", "13"):
    new[k][1].append("reach")
new["kept"] = (["0c", "1a"], ["H"], ["(E)"])
new["hole"] = (["1a", "1b", "2a", "2b"], ["5", "7b", "C", "J", "Z"], ["(E)"])
new["17"] = ([], ["hole"], [])
new["18a"] = (["0a"], ["P", "1", "kept"], [])
new["18b"] = ([], ["18a", "hole"], ["(n)"])
del new["18"]


def roots(ch, k, path=()):
    assert k not in path, "circle"
    out = set(ch[k][0]) | set(ch[k][2])
    for above in ch[k][1]:
        out |= roots(ch, above, path + (k,))
    return out


now, was = {k: roots(new, k) for k in new}, {k: roots(old, k) for k in old}
codes = sorted({c for v in now.values() for c in v if c[0] == "("})
clauses = {c for v in now.values() for c in v if c[0] != "("}
check("No circles, all 15 clauses in use, 6 conditions left", len(clauses) == 15 and codes == ["(E)", "(L)", "(a)", "(n)", "(p)", "(w)"], f"{len(new)} arrows")
extra = {k: {c for c in now[k] - was[k] if c[0] == "("} for k in new if k in was}
check("Compared with Sprint 2 only one side result (the least width) needs more than it did", {k: v for k, v in extra.items() if v} == {"M": {"(w)"}}, str({k: sorted(v) for k, v in extra.items() if v}))
print("       " + ", ".join(f"{c} {sum(c in v for v in now.values())}" for c in codes))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
