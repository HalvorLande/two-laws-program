"""Sprint 5, turn 15. Why is there a next step, and how fast does a room grow?

Part 1  A world that grows by the same rule at every step, and a fixed world that comes into view little by little, are the same.
Part 2  No push is needed. From one way to be there is only up, and at every later step up is favoured by counting.
Part 3  What may happen, and has the same chance at every moment, does happen. So a room that could grow did not wait for ever.
Part 4  How fast: with Einstein's equation the room grows by what leaves it, and the pace is a pure number between 0 and 3.

Run:  python -B -X utf8 -W error s5_t015_the_next_step.py [seed]
"""
import sys

import numpy as np
from scipy.integrate import quad, solve_ivp

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def openness(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-14]
    return float(-(p * np.log(p)).sum())


# ---------------------------------------------------------------- 1
print("--- 1. Growing, or coming into view")
M, STEPS = 10, 7                                                               # the fixed world: a ring of places with one bit each, and the viewpoint's own bit
W = turn(8)                                                                    # the one rule: the viewpoint, the place that comes, and the one that came just before


def apply(op, state, where):
    k = len(where)
    n = state.ndim
    out = np.tensordot(op.reshape((2,) * (2 * k)), state, (range(k, 2 * k), where))
    return np.moveaxis(out, range(k), where)


def fixed_world(fresh):
    """The whole never changes its size, and the same law acts at every tick: shift the ring by one place, then W."""
    state = fresh
    seen = []
    for _ in range(STEPS):
        state = np.moveaxis(state, 1, M)                                       # the ring moves on by one place
        state = apply(W, state, (0, M, M - 1))
        seen.append(state)
    return seen


def room(state, t):
    """All that has reached the viewpoint after t ticks: its own bit, the t places that came, and the one that was at hand at the start."""
    keep = [0] + list(range(M - t, M + 1))
    rest = [i for i in range(M + 1) if i not in keep]
    a = np.transpose(state, keep + rest).reshape(2 ** len(keep), -1)
    return a @ dag(a)


blank = np.zeros((2,) * (M + 1), complex)
blank[(0,) * (M + 1)] = 1
fixed = fixed_world(blank)
grown = np.zeros((2, 2), complex)
grown[0, 0] = 1                                                                # viewpoint, and the place at hand. Nothing else is there
far = []
for t in range(1, STEPS + 1):
    grown = np.stack([grown, np.zeros_like(grown)], -1)                        # the world grows: one new place, settled
    grown = apply(W, grown, (0, t + 1, t))
    g = grown.reshape(-1)
    far.append(abs(room(fixed[t - 1], t) - np.outer(g, g.conj())).max())
check("A world that grows by one rule, and a fixed world with one law that comes into view, give the same odds for everything, at every step", max(far) < 1e-12, f"{STEPS} steps, largest difference {max(far):.0e}")
other = blank.copy()
other[(0, 1, 1) + (0,) * (M - 2)] = 1
other /= norm(other)
left = [openness(room(s, t + 1)) for t, s in enumerate(fixed_world(other))]
check("What can be told is only whether the places that come are settled. If one comes that shares with another, the room is open until that one comes too", left[0] > .5 and left[1] < 1e-9, ", ".join(f"{x:.2f}" for x in left[:3]) + " nats")

# ---------------------------------------------------------------- 2
print("--- 2. Up is favoured by counting")
sizes = np.array([1, 3, 12, 50])
edges = np.concatenate([[0], np.cumsum(sizes)])
total = edges[-1]
part = [slice(a, b) for a, b in zip(edges, edges[1:])]
H = rng.normal(size=(total, total)) + 1j * rng.normal(size=(total, total))
e, V = np.linalg.eigh((H + dag(H)) / np.sqrt(8 * total))


def chances(t):
    U = (V * np.exp(-1j * t * e)) @ dag(V)
    return np.array([[norm(U[b, a]) ** 2 / (a.stop - a.start) for b in part] for a in part])


bound, back, averages = [], [], []
for t in (.1, .5, 2., 8.):
    P, Q = chances(t), chances(-t)
    bound.append((P / np.minimum(1, sizes[None, :] / sizes[:, None])).max())
    back.append(abs(P * sizes[:, None] - (Q * sizes[:, None]).T).max())
    for _ in range(20):
        p = rng.dirichlet(np.ones(4) * .4)
        q = p @ P
        S = lambda x: float(-(x[x > 0] * np.log(x[x > 0])).sum())
        averages.append(q @ np.log(sizes) + S(q) - p @ np.log(sizes) - S(p))
check("The chance from a room into another is never more than (its ways) / (ways of the first), and forth and back differ by just this ratio", max(bound) < 1 + 1e-12 and max(back) < 1e-10, f"largest share of the bound {max(bound):.2f}")
check("So the size of the room, on average, never goes down by more than what becomes open about which room it is", min(averages) > -1e-12, f"smallest gain {min(averages):.1e}")
P = chances(8.)
check("From one way to be there is only up. Later, down is rare", P[0, 1:].sum() > .5 and P[3, 0] < 1 / 50 and P[0, 3] > 5 * P[3, 0], f"from 1 way to 50: {P[0, 3]:.2f}, back: {P[3, 0]:.3f}")

# ---------------------------------------------------------------- 3
print("--- 3. What may happen does happen")
n = 1200
levels = np.linspace(-3, 3, n)
g = .012
wide = np.diag(np.concatenate([[0.], levels]))
wide[0, 1:] = wide[1:, 0] = g * (1 + .2 * rng.uniform(-1, 1, n))
w, A = np.linalg.eigh(wide)
here = lambda t: abs(A[0] ** 2 @ np.exp(-1j * w * t)) ** 2                     # odds that the small room is still there
times = np.linspace(3, 20, 60)
stays = np.array([here(t) for t in times])
slope, start = np.polyfit(times, np.log(stays), 1)
off = abs(np.log(stays) - slope * times - start).max()
broad = pi * g ** 2 * n / 6                                                    # the couplings to the ways at hand count, each with its nearness in energy
rate = 2 * float((wide[0, 1:] ** 2 * broad / (levels ** 2 + broad ** 2)).sum())
at_hand = 2 * broad / (6 / n)                                                  # so many ways are at hand. With so few, the chance is only sharp to 1 / root of this
check("A small room, that can go over into a large one with one fixed law, has the same chance to do so at every moment", off < .15 and abs(-slope / rate - 1) < at_hand ** -.5, f"chance {-slope:.3f} for each unit of time, expected {rate:.3f} give or take {rate * at_hand ** -.5:.3f}; largest error in ln(odds to be there still) {off:.2f}")
late = max(here(t) for t in np.linspace(60, 600, 200))
check("After a long time it is no longer there. It comes back only as often as counting says", late < .03 and stays[-1] < .05, f"odds {stays[-1]:.2f} after 20, never above {late:.3f} from 60 to 600")
wide[0, 1:] = wide[1:, 0] = 0
w0, A0 = np.linalg.eigh(wide)
check("If the step is ruled out, the room stays for ever. That needs a ground (2b)", min(abs(A0[0] ** 2 @ np.exp(-1j * w0 * t)) ** 2 for t in (20, 100, 600)) > 1 - 1e-9)

# ---------------------------------------------------------------- 4
print("--- 4. How fast")


def radius(w_of, t_end, r0=1.):
    """Radius of the room (1/H, light speed 1) against time, for matter with pressure = w x density. Einstein's equation, flat room."""
    def rhs(t, y):
        r, lna = y
        return [1.5 * (1 + w_of(lna)), 1 / r]
    return solve_ivp(rhs, (0, t_end), [r0, 0.], rtol=1e-10, atol=1e-12, dense_output=True).sol


pace = {}
for name, w_ in (("empty room", -1.), ("dust", 0.), ("quanta without mass", 1 / 3), ("sound as fast as light", 1.)):
    s = radius(lambda x: w_, 100)
    pace[name] = (s(100)[0] - s(50)[0]) / 50
check("The pace of a room, growth of its radius / way of light, is 3/2 (1 + w): a pure number between 0 and 3", np.allclose(list(pace.values()), [0, 1.5, 2, 3]), ", ".join(f"{k} {v:.2f}" for k, v in pace.items()))


def answer(m, sign):
    """Pressure / density of warm quanta with mass m at temperature 1."""
    f = lambda k: k * k / (np.exp(np.hypot(k, m)) + sign)
    rho = quad(lambda k: f(k) * np.hypot(k, m), 1e-9, 60)[0]
    return quad(lambda k: f(k) * k * k / np.hypot(k, m) / 3, 1e-9, 60)[0] / rho


massless = [answer(0, s) for s in (1, -1)]
heavy = [answer(m, 1) for m in (.1, 1, 5, 20)]
check("Quanta without a length of their own press with 1/3 of their density, at any warmth. So the pace is 2, and no number is free", np.allclose(massless, 1 / 3))
check("With a mass there is a length, and the pace changes on the way from 2 to 3/2", all(b < a for a, b in zip(heavy, heavy[1:])) and heavy[0] > .33 and heavy[-1] < .06, ", ".join(f"{1.5 * (1 + x):.2f}" for x in heavy))
paid = []
for w_ in rng.uniform(-1, 1, 6):
    r = rng.uniform(5, 500)
    density = 3 / (8 * pi * r * r)
    leaves = 4 * pi * r * r * density * (1 + w_)                               # what goes out through the edge in one unit of time
    warmth = 1 / (2 * pi * r)
    paid.append(abs(leaves / warmth - 2 * pi * r * 1.5 * (1 + w_)) / (2 * pi * r))
check("The room grows by just what leaves it: new ways = (what goes out through the edge) / (warmth of the edge). An empty room does not grow", max(paid) < 1e-12, f"{max(paid):.0e}")
mix = lambda lna: (1 / 3 * 1e-4 * np.exp(-4 * lna) - .69 + 0) / (1e-4 * np.exp(-4 * lna) + .31 * np.exp(-3 * lna) + .69)
now = [1.5 * (1 + mix(x)) for x in (-14, -5, 0, 3)]
ROOM = 1.372e26 / 1.616e-35
gain = 2 * pi * now[2] * ROOM
check("Our own room: pace 2 when it was hot, 3/2 when dust took over, 0.47 now, and on the way to 0", abs(now[0] - 2) < .02 and abs(now[1] - 1.5) < .05 and abs(now[2] - .465) < .01 and now[3] < 1e-3, ", ".join(f"{x:.2f}" for x in now) + f". Now it gains {gain / np.log(2):.0e} bits in each Planck time")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
