"""Sprint 23, turn 1 (Opus). P3: numbers. When does the first growth never end, what must the rule know about the end, and two histories without a first room.

Part 1  Growth by chance with n units per crossing and three directions: it ends as a whole if n > 12. This is the known border of slow-roll inflation, said in units of size.
Part 2  The way out. What 'ends at the size X' asks of the rule, counted in doors.
Part 3  One number may do both: n = S (S/S*)^(a-1). What the sky says about such a rule.
Part 4  A world that is hot from its first steps.
Part 5  One jump into a large cold room.

Numbers of the sky are from memory or from the papers of this project: spots 2.1e-9, r < 0.036, tilt 0.035 +- 0.004 or 0.026 +- 0.003 depending on who counts.
Run:  python -B -X utf8 -W error s23_t001_sky_and_rivals.py [seed]
"""
import sys

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- 1
print("--- 1. Does it ever end?")


def last(n, size, cells=600):
    """How fast the odds fall that a room has not yet reached the end, per crossing: growth n, squared spread 2n, walls at 0 (turned back) and at `size` (ended). Lowest eigenvalue."""
    h = size / cells
    up, down = n / h ** 2 + n / (2 * h), n / h ** 2 - n / (2 * h)                            # drift n, spread^2 2n
    main = np.full(cells, up + down)
    main[0] = up
    off = np.full(cells - 1, -np.sqrt(up * down))
    return np.linalg.eigvalsh(np.diag(main) + np.diag(off, 1) + np.diag(off, -1))[0]


rates = {n: last(n, 80.) for n in (4., 12., 40.)}
check("The odds to be still growing fall like e^(-n/4) per crossing, if growth is n and its squared spread 2n", all(abs(v / (n / 4) - 1) < .02 for n, v in rates.items()), ", ".join(f"n={n:g}: {v:.3f}" for n, v in rates.items()))
phi = 10 ** rng.uniform(-3, 1)                                                                # (rate of the field)^2 / H^4, one ordinary field, 8 pi G = 1
H = 10 ** rng.uniform(-6, -3)
eps = phi * H ** 4 / (2 * H ** 2)
n = 2 * eps * 8 * np.pi ** 2 / H ** 2                                                         # S = 8 pi^2/H^2 falls behind H by 2 eps per crossing
check("For one ordinary field n = 8 pi^2 (rate)^2/H^4, and the strength of the spots is 2/n", abs(n / (8 * np.pi ** 2 * phi) - 1) < 1e-12 and abs(2 / n / (H ** 2 / (8 * np.pi ** 2 * eps)) - 1) < 1e-12)
check("So n = 12 is (rate)^2/H^4 = 3/(2 pi^2), the border that Creminelli and others found in 2008 (from memory). Spots would then have the strength 1/6", abs(12 / (8 * np.pi ** 2) - 3 / (2 * np.pi ** 2)) < 1e-15, f"ours: {2 / 2.1e-9:.1e}, that is {2 / 2.1e-9 / 12:.0e} times the border")
tau, m = 57., 2 / 2.1e-9
check("If places are weighed by their volume, the end moves by 3 x (squared spread of the end). For us that is nothing", 3 * 2 / m * tau < 1e-6, f"{3 * 2 / m * tau:.0e} crossings. So n > 12 at every moment is all that is asked for. A room that can hold less than 6 units never has it, since n < 2S")

# ---------------------------------------------------------------- 2
print("--- 2. The way out")
grow, wide = 400., 30.
S = np.linspace(-60, 10, 200001) * wide                                                       # size below X. Share that ends per crossing: (n/w) e^((S - X)/w)
hazard = np.exp(S / wide) / wide
gone = 1 - np.exp(-np.concatenate([[0], np.cumsum((hazard[1:] + hazard[:-1]) / 2 * np.diff(S))]))
mean = np.trapezoid(S * np.gradient(gone, S), S)
sd = np.sqrt(np.trapezoid((S - mean) ** 2 * np.gradient(gone, S), S))
check("If the way out opens like e^((size - X)/w), the end scatters by (pi/root 6) w/n crossings", abs(sd / (np.pi / 6 ** .5 * wide) - 1) < 1e-3, f"{sd / wide:.4f} w/n, pi/root 6 = {np.pi / 6 ** .5:.4f}")
doors = 16
chance = [doors / 2 ** x for x in range(4, 12)]
check("With a fixed number of doors, the odds to leave are (doors)/(ways). They fall as the room grows: small rooms end first. So counting alone gives the wrong kind of clock", all(a > b for a, b in zip(chance, chance[1:])), "to wait for the size X the doors must become more numerous faster than the ways, up to X")
seen_at = lambda t: np.exp(3 * (57 - t))                                                       # patches in our sky that part when t crossings are left
need = brentq(lambda w: quad(lambda t: np.exp(-t / w) / w * seen_at(t), 50, 57)[0] - 1, .1, 20)
check("Our sky shows no early ends at its large scales. That asks for a way out that opens within some two crossings before X, and not for a sharp one", 1.5 < need < 4, f"w up to {need:.1f} crossings of growth, for scales down to 7 crossings below the largest. For an end that is even to a tenth of a crossing: w < {.1 / (np.pi / 6 ** .5):.2f}")
apart = rng.exponential(60., (2, 200000))
check("Without any such dependence on size, places end some 40 crossings apart", abs(np.median(abs(apart[0] - apart[1])) / (60 * np.log(2)) - 1) < .03, "as in Sprint 6")

# ---------------------------------------------------------------- 3
print("--- 3. One number for the growth and for the end")


def one_number(a, left):
    """n = S (S/S*)^(a-1). Start `left` crossings before S = S*. Gives n/S and the fall of 2/n per crossing."""
    way = solve_ivp(lambda t, y: [-np.exp((a - 1) * y[0])], (0, left), [0.], rtol=1e-10, atol=1e-12)   # y = ln(S/S*), backward
    share = np.exp((a - 1) * way.y[0, -1])
    return share, a * share


ok = []
for a in (1.5, 2., 4., 8.):
    share, tilt = one_number(a, 57.)
    ok.append(abs(share * ((a - 1) * 57 + 1) - 1) < 1e-6)
check("Then the room runs away and ends at S*, about. n/S = 1/((a-1) t + 1) when t crossings are left", all(ok))
lines = []
for t in (50., 57., 60.):
    a = brentq(lambda a: 8 * one_number(a, t)[0] - .036, 1.5, 40)
    lines.append((t, a, one_number(a, t)[1]))
    more = one_number(20., t)
check("If gravity waves are weaker than r = 0.036, such a rule needs a > 4.6 or so, and then the spots get weaker by at most 0.025 per crossing", all(4 < l[1] < 6.5 and l[2] < .0255 for l in lines), "; ".join(f"{t:.0f} left: a > {a:.1f}, tilt < {x:.4f}" for t, a, x in lines))
best = max(l[2] for l in lines)
check("That is too little if the sky says 0.035 +- 0.004, and fits if it says 0.026 +- 0.003", (.035 - best) / .0042 > 2.4 and (.026 - best) / .003 < 1, f"off by {(.035 - best) / .0042:.1f} and {(.026 - best) / .003:.1f} standard errors")
Sstar = 2 / 2.1e-9 * ((5 - 1) * 57 + 1) ** (5 / 4)
check("The one number would be the size of the first room at its end", 1e11 < Sstar < 1e13, f"a = 5: S* = {Sstar:.0e}, radius {np.sqrt(Sstar / np.pi):.0e} Planck lengths. It is put in. No clause gives it")

# ---------------------------------------------------------------- 4
print("--- 4. Hot from the first steps")
g = 106.75


def hot(t):
    """Flat room ruled by heat, Planck units. What it can hold, what the heat has, and the share."""
    rho = 3 / (32 * np.pi * t ** 2)
    T = (30 * rho / (np.pi ** 2 * g)) ** .25
    R = 2 * t
    return np.pi * R ** 2, 4 * rho / (3 * T) * 4 * np.pi / 3 * R ** 3, T, R


rows = [(t, *hot(t)) for t in (1., 1e3, 1e6, 1e12)]
check("At one Planck time such a room would be more than half full, and it empties as it grows, like t^(-1/2). So here, too, order place by place comes from growth, and no clause is broken by it", .5 < rows[0][2] / rows[0][1] < .75 and all(abs(r[2] / r[1] / (rows[0][2] / rows[0][1]) * r[0] ** .5 - 1) < 1e-9 for r in rows),
      ", ".join(f"t={r[0]:.0e}: {r[2] / r[1]:.1e}" for r in rows) + f". (4/3) T_empty/T = {4 / 3 / (2 * np.pi * rows[0][4]) / rows[0][3]:.2f} at the start")
Om, Or, OL = .315, 9.2e-5, .685
eta = lambda a0, a1: quad(lambda a: 1 / np.sqrt(Or + Om * a + OL * a ** 4), a0, a1)[0]
angle = eta(0, 1 / 1090) / eta(1 / 1090, 1)
patches = 4 / angle ** 2
check("Then our sky is made of some ten thousand patches that had not met when the light was set free. Whatever they share, they must have brought with them from their start", 5e3 < patches < 2e4, f"one patch is {np.degrees(angle):.1f} degrees in radius, {patches:.0f} patches")

# ---------------------------------------------------------------- 5
print("--- 5. One jump into a large cold room")
N, D = 12, 2 ** 12
psi = rng.normal(size=D) + 1j * rng.normal(size=D)
psi /= np.linalg.norm(psi)
rows = []
for m in (2, 4, 6, 8, 10, 12):
    a = psi.reshape(2 ** m, -1)
    p = np.linalg.svd(a, compute_uv=False) ** 2
    p = p[p > 1e-15]
    rows.append((m, m * np.log(2) + (p * np.log(p)).sum(), np.log(2 ** m * p.max())))
check("After a jump that knows no places, whoever reaches less than half of the room has next to no order at hand, and by row *price* no trace to trust. Whoever reaches more than half has", rows[1][1] < .05 and rows[4][1] > 5 and rows[1][2] < .7,
      "order at hand with 2, 4, ... 12 of 12 places: " + ", ".join(f"{r[1]:.2f}" for r in rows))
check("So this rival breaks no clause, but a true trace in it asks the jump to lay order within reach. That is Problem 3 again", rows[-1][1] > 8.3)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
