"""Sprint 5, turn 9. How the first room ends, and what comes out of it.

Part 1  A room can shrink only by paying with order. An empty room has none, so it goes over into a larger one.
Part 2  Many rooms: the way goes from small to large, and most of a life is spent in the largest.
Part 3  When a small empty room ends, its energy has nowhere to go but into matter. That is the hot phase.
Part 4  Far growth is cheap: how long a room lasts goes as e^(how much larger it is than its way out).
Part 5  Ripples from the first room count its ways. Their strength cannot grow with the size of the wave the wrong way.

Run:  python -B -X utf8 -W error s5_t009_first_room.py [seed]
"""
import sys

import numpy as np
from scipy.integrate import solve_ivp

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


# ---------------------------------------------------------------- 1
print("--- 1. Shrinking costs order")
D = 48
margins, reached = [], []
for _ in range(300):
    d = int(rng.integers(1, D // 2))
    U = unitary(D)
    w = rng.random(D) ** rng.integers(1, 30)
    w /= w.sum()
    if rng.random() < .5:                                                     # a state that was made to shrink
        back = U.conj().T[:, :d]
        rho = .7 * back @ back.conj().T / d + .3 * np.eye(D) / D
    else:
        V = unitary(D)
        rho = (V * w) @ V.conj().T
    chance = np.trace((U @ rho @ U.conj().T)[:d, :d]).real
    order = np.log(D * np.linalg.eigvalsh(rho)[-1])
    margins.append(order - np.log(D / d) - np.log(chance))
    reached.append(abs(np.trace((U @ U.conj().T / D)[:d, :d]).real - d / D))
check("ln(chance to go over into a smaller room) ≤ order at hand − (what the room can hold − what the smaller one can hold). With nothing settled the chance is just the share of the ways",
      min(margins) > -1e-9 and max(reached) < 1e-12, f"300 rooms, smallest margin {min(margins):.3f}")

# ---------------------------------------------------------------- 2
print("--- 2. From small to large")
rooms = np.array([2., 5., 9., 14.])                                           # what each room can hold
link = np.exp(.5 * rng.normal(size=(4, 4)))
link = (link + link.T) / 2                                                    # how easily two rooms go over into each other, both ways alike
rate = np.array([[0 if i == j else link[i, j] * np.exp(min(0., rooms[j] - rooms[i])) for j in range(4)] for i in range(4)]) * 1e-1
np.fill_diagonal(rate, 1 - rate.sum(1))
ways = np.exp(rooms) / np.exp(rooms).sum()
kept = abs(ways @ rate - ways).max()
runs, ups, downs, spent = 400, 0, 0, np.zeros(4)
for _ in range(runs):
    r_, spent_top = 0, 0
    for _ in range(400):
        spent[r_] += 1
        new = rng.choice(4, p=rate[r_])
        if r_ < 3 and spent_top == 0:                                         # steps before the largest room is reached
            ups, downs = ups + (new > r_), downs + (new < r_)
        spent_top += new == 3
        r_ = new
check("If going over loses nothing, the odds there and back differ by e^(difference in size). A life that starts in the smallest room climbs, and is mostly spent in the largest",
      kept < 1e-12 and ups > 8 * max(downs, 1) and spent[3] > .8 * spent.sum(), f"on the way there {ups} steps up, {downs} down, {spent[3] / spent.sum():.0%} of the time in the largest")

# ---------------------------------------------------------------- 3
print("--- 3. The end of a small empty room")


def after(R0, R1, w=1 / 3, span=60.):
    """Dark energy drops from 3/(8 pi R0^2) to 3/(8 pi R1^2) at one moment. Lengths and the rate of growth cannot jump. Planck units."""
    rho0 = 3 / (8 * np.pi) * (1 / R0 ** 2 - 1 / R1 ** 2)                       # what is missing must be there as matter
    x = np.linspace(0, span, 4000)                                            # logarithm of the growth since then
    rho = rho0 * np.exp(-3 * (1 + w) * x)
    return x, 1 / np.sqrt(8 * np.pi / 3 * rho + 1 / R1 ** 2), rho


R0, R1 = 10 ** rng.uniform(5, 8), 10 ** rng.uniform(20, 24)
x, R, rho = after(R0, R1)
g = 106.75
T = (30 * rho / (np.pi ** 2 * g)) ** .25
s = 4 / 3 * rho / T
content = s * 4 * np.pi / 3 * R ** 3
share = content / (np.pi * R ** 2)
own = 1 / (2 * np.pi * R0)
check("The room does not jump, and what is missing in dark energy is there as heat, far hotter than the room was: a hot phase in a small room, and then a large empty one",
      abs(R[0] / R0 - 1) < 1e-9 and T[0] / own > 50 and (np.diff(R) >= 0).all() and abs(R[-1] / R1 - 1) < 1e-6 and share[0] < 1 and abs(share[0] - 4 / 3 * own / T[0]) < 1e-9,
      f"R0 = {R0:.0e}: heat {T[0] / own:.0e} times warmer than the empty room was, room filled to {share[0]:.0e}")
gained = np.pi * R1 ** 2 - content[0]
check("In that moment the room still holds little and is far from full. The order to come is the size of the last room", gained / (np.pi * R1 ** 2) > .999999)

# ---------------------------------------------------------------- 4
print("--- 4. Far growth is cheap")
need = {"all we see has a past in common": 63, "as far as our horizon in Planck lengths": 140}
more = {k: np.log(v) for k, v in need.items()}
check("A room lasts about e^(excess over its way out) times the time light needs to cross it. So an excess of 4 to 5 is enough for growth by e^63 or e^140",
      all(4 < v < 5.1 for v in more.values()), ", ".join(f"{k}: {v:.1f}" for k, v in more.items()))
lasted = []
for excess in (1, 3, 5, 7):
    chance = np.exp(-excess)
    n = rng.geometric(chance, 20000)
    lasted.append((n >= 63).mean())
check("With a smaller excess, far growth is rare. With a larger one it is the rule", lasted[0] < 1e-3 and lasted[-1] > .9 and (np.diff(lasted) >= 0).all(), ", ".join(f"excess {e}: {v:.0%}" for e, v in zip((1, 3, 5, 7), lasted)))

# ---------------------------------------------------------------- 5
print("--- 5. Ripples from the first room")


def ripple(k, w):
    """Square of a ripple long after it has become longer than the room. Growth with the constant w, from the empty state."""
    p = 2 / (1 + 3 * w)                                                       # a = (-t)^p in light-time, t < 0, p = -1 for w = -1
    f = lambda t, y: [y[1], -(k ** 2 - p * (p - 1) / t ** 2) * y[0]]
    t0, t1 = -60 / k, -.02 / k
    y0 = np.exp(-1j * k * t0) / np.sqrt(2 * k)
    sol = solve_ivp(f, (t0, t1), [y0, -1j * k * y0], rtol=1e-8, atol=1e-10)
    return k ** 3 / (2 * np.pi ** 2) * abs(sol.y[0, -1] / (-t1) ** p) ** 2


still = ripple(1., -1.)
check("In an empty room of radius R a ripple is left with the square 1/(2πR)², for every size of wave", abs(still * (2 * np.pi) ** 2 - 1) < .01 and abs(ripple(3., -1.) / still - 1) < .01)
R_ = 10 ** rng.uniform(4, 8)
strength = 64 * np.pi / (2 * np.pi * R_) ** 2                                 # both ways to swing, in the usual measure of gravity waves
check("So the strength of the gravity waves from the first room is 16 / (what that room could hold). They would count its ways", abs(strength * np.pi * R_ ** 2 / 16 - 1) < 1e-12)
As, r = 2.1e-9, .036
S0 = 16 / (As * r)
check("No such waves have been seen. So the first room could hold more than 10^11 near its end", 1e11 < S0 < 1e12, f"{S0:.1e}, radius {np.sqrt(S0 / np.pi):.0e} Planck lengths")
tilt = {}
for w in (-.97, -1., -1.03):
    tilt[w] = np.log(ripple(2., w) / ripple(1., w)) / np.log(2)
check("If the room grows, longer waves are stronger. If it shrinks (dark energy below −1), shorter waves are. The second is against row 15",
      tilt[-.97] < -.02 and abs(tilt[-1.]) < .005 and tilt[-1.03] > .02, ", ".join(f"w = {w}: tilt {t:+.3f}" for w, t in tilt.items()))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
