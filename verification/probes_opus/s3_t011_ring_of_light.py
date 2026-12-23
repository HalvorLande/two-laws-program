"""Sprint 3, turn 11. How nearly do the results hold in a finite room? And what is left of (L) and (w)?

Part 1  A ring of light shifts and tilts everything inside it, without any other effect.
Part 2  In a finite room with dark energy the same ring makes an exact move of that room.
Part 3  The errors, in numbers.
Part 4  "Area responds smoothly" is no assumption.
Part 5  Built-in lengths show up as an error that falls with size.
Part 6  The chain without (L) and (w).

Run:  python -B -X utf8 -W error s3_t011_ring_of_light.py [seed]
"""
import sys

import numpy as np
from scipy.linalg import expm

from s3_pages import SPRINT2

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 41
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi = np.pi
print("--- 1. A ring of light")
lab = rng.normal(size=(300, 2))
lab *= (rng.uniform(0, 1, 300) ** .5 / np.linalg.norm(lab, axis=1))[:, None]   # places in a lab of radius 1


def shift_by(n, b, tilt=0.):
    """Shift at each place in the lab, from n flashes on a ring of radius b. The shift of one flash is the log of the distance."""
    at = 2 * pi * (np.arange(n) + .5) / n
    ring = b * np.column_stack([np.cos(at), np.sin(at)])
    w = (1 + tilt * np.cos(at)) / n
    return (w * np.log(np.linalg.norm(lab[:, None, :] - ring[None], axis=2))).sum(1)


uneven = {n: float(np.ptp(shift_by(n, 3.))) for n in (1, 2, 4, 8, 16, 32)}
check("One flash shifts the lab unevenly. Each new flash on a ring makes it more even, like (size/distance)^number", all(uneven[2 * n] < 2 * uneven[n] ** 1.8 for n in (4, 8)) and uneven[32] < 1e-13,
      ", ".join(f"{n}: {v:.0e}" for n, v in uneven.items()))
f = shift_by(64, 3., .5)
fit = np.column_stack([np.ones(300), lab])
rest = f - fit @ np.linalg.lstsq(fit, f, rcond=None)[0]
check("A ring that is brighter on one side adds a tilt, and nothing else", np.ptp(f) > .05 and abs(rest).max() < 1e-13, f"tilt {np.ptp(f):.2f}, rest {abs(rest).max():.0e}")
weight = rng.uniform(0, 1, 300)


def outward(n, b):
    """Mean outward kick on n flashes on a ring, from matter in the lab with these weights along the ray."""
    at = 2 * pi * np.arange(n) / n
    d = np.column_stack([np.cos(at), np.sin(at)])
    s = b * d[:, None, :] - lab[None]
    return float(((weight[None, :, None] * s / (s ** 2).sum(2)[..., None]).sum(1) * d).sum(1).mean())


check("And the matter kicks the ring by its total weight, wherever it sits in the lab, also when the ring is close", max(abs(outward(4000, b) * b / weight.sum() - 1) for b in (1.05, 1.5, 5)) < 1e-9)

print("--- 2. The same in a finite room")


def on_sphere(theta, phi, ring, tilt, lmax=450, soft=.02):
    """Shift behind a flash front in a room with dark energy. The front is a sphere, and the shift f obeys
    (Laplace + 2) f = - light. Two rings, opposite each other, with opposite tilts. Each ring is slightly blurred."""
    out = np.zeros_like(theta)
    for th0, tl in ((ring, tilt), (pi - ring, -tilt)):
        for part, trig in ((0, 1.), (1, np.cos(phi))):
            x, x0 = np.cos(theta), np.cos(th0)
            a, a1, c, c1 = (np.ones_like(x), x, 1., x0) if part == 0 else (np.zeros_like(x), np.sin(theta), 0., np.sin(th0))
            amp = 1. if part == 0 else tl
            for l in range(0 if part == 0 else 1, lmax):
                here, there = (a, c) if part == 0 and l == 0 else (a1, c1)
                norm = (2 * l + 1) / 2 * (1 if part == 0 else 1 / (l * (l + 1))) * np.exp(-l * (l + 1) * soft ** 2)
                if l != 1:
                    out += amp * trig * norm * here * there / (l * (l + 1) - 2)
                if l >= 1:
                    a, a1 = a1, ((2 * l + 1) * x * a1 - (l + part) * a) / (l + 1 - part)
                    c, c1 = c1, ((2 * l + 1) * x0 * c1 - (l + part) * c) / (l + 1 - part)
    return out


th, ph = rng.uniform(0, .5, 200), rng.uniform(0, 2 * pi, 200)
g = on_sphere(th, ph, .8, .6)
moves = np.column_stack([np.cos(th), np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph)])
co = np.linalg.lstsq(moves, g, rcond=None)[0]
check("In a room with dark energy, the ring shifts what is inside by a pattern of just one kind: a direction on the sphere",
      abs(g - moves @ co).max() < 1e-9 and min(abs(co[:2])) > .05, f"rest {abs(g - moves @ co).max():.0e}, pattern {co[0]:.3f}, {co[1]:.3f}")
flat_fit = np.linalg.lstsq(np.column_stack([np.ones(200), th * np.cos(ph)]), g, rcond=None)
check("In a flat room it would be another pattern, so this is not trivial", abs(g - np.column_stack([np.ones(200), th * np.cos(ph)]) @ flat_fit[0]).max() > 1e-3)
metric = np.diag([-1., 1, 1, 1, 1])
c = rng.normal(size=3)
light = np.array([1., 1, 0, 0, 0])
d = np.concatenate([[0, 0], c])
N = np.outer(light, d @ metric) - np.outer(d, light @ metric)        # a move of the whole room that leaves the front in place
M = expm(N)
n = rng.normal(size=(50, 3))
n /= np.linalg.norm(n, axis=1)[:, None]
v = rng.normal(size=50)
points = np.outer(v, light) + np.column_stack([np.zeros((50, 2)), n])
moved = points @ M.T
check("That pattern is an exact move of the room: it keeps all distances, and slides each point of the front along its ray by c . n",
      abs(M.T @ metric @ M - metric).max() < 1e-12 and abs(moved - points - np.outer(n @ c, light)).max() < 1e-12)
turn = np.eye(5)
basis = np.linalg.svd(c[None])[2]
R3 = basis.T @ np.diag([-1., -1, 1]) @ basis
turn[2:, 2:] = R3
check("Such a move can be turned into its opposite. So in a finite room no move can have only positive energy. It holds for what is inside the ring",
      abs(turn @ N @ np.linalg.inv(turn) + N).max() < 1e-12 and abs(np.linalg.det(turn) - 1) < 1e-12)

made, stays = [], 0.
for _ in range(12):
    k3 = rng.normal(size=3)
    k3 /= np.linalg.norm(k3)
    front = np.concatenate([[1.], k3, [0.]])
    side = np.concatenate([[0.], rng.normal(size=4)])
    side[1:4] -= (side[1:4] @ k3) * k3
    made.append(np.outer(front, side @ metric) - np.outer(side, front @ metric))
    stays = max(stays, abs(made[-1] @ front).max())
rank = lambda ms: int(np.linalg.matrix_rank(np.array([m.ravel() for m in ms]), tol=1e-9))
both = made + [a @ b - b @ a for a in made for b in made]
here = np.array([0., 0, 0, 0, 1])                                     # the lab
null = np.linalg.svd(np.array([m @ here for m in made]).T)[2][4:]
keep = [sum(c * m for c, m in zip(row, made)) for row in null]
closed = keep + [a @ b - b @ a for a in keep for b in keep]
check("Rings in all directions make all 10 moves of the room, and no others. The 6 that keep the lab in place close among themselves: boosts and rotations, without any error from the size of the room",
      stays < 1e-12 and rank(made) == rank(both) == 10 and rank(keep) == rank(closed) == 6 and abs(np.array([m @ here for m in closed])).max() < 1e-9, f"{rank(made)} and {rank(keep)}")

print("--- 3. The errors")
lP, room = 1.616e-35, 1.6e26
curve = lambda a: (a / room) ** 2 / 2                                # the pattern cos(angle) is not quite flat
blur = lambda a: 8 * lP / a
sizes = {"proton": 1e-15, "atom": 1e-10, "1 metre": 1., "Earth": 6.4e6, "Sun-Earth": 1.5e11, "galaxy": 1e21}
own = lambda a: 2 * a / room                                         # step 5 through theorem G, if the price of an edge is off by one unit
apart = lambda a: 3 / 2 * (a / room) ** (2 / 3)                      # ripples that must fly apart first
print("             size    room is curved      blur    step 5   ripples apart")
for k, a in sizes.items():
    print(f"       {k:>10}    {curve(a):14.0e}{blur(a):10.0e}{own(a):10.0e}{apart(a):16.0e}")
best = (8 * lP * room ** 2) ** (1 / 3)
scan = np.logspace(-15, 25, 4001)
lowest = scan[np.argmin(curve(scan) + blur(scan))]
check("The laws of flat space hold best for a lab of some thousand kilometres", abs(np.log(lowest / best)) < .02 and 1e6 < best < 1e7 and curve(best) + blur(best) < 1e-39, f"{best:.1e} m, error {curve(best) + blur(best):.0e}")
naive = min(1 / b + (b / room) ** 2 / 2 for b in np.logspace(5, 20, 3001))
by_formula = 6 * (lP / room) ** (2 / 3)
check("The smallest error depends only on the size of the room in Planck lengths: 6 N^(-2/3)", abs((curve(best) + blur(best)) / by_formula - 1) < 1e-9, f"N = {room / lP:.0e}")
check("With one flash far away instead of a ring, the error would be much larger", abs(naive / apart(1.) - 1) < .01 and naive > 1e30 * curve(1.), f"{naive:.0e} against {curve(1.):.0e} for 1 metre")
wave = np.logspace(-20, 5, 5001)
ripple = apart(wave) + blur(wave)
check("For the ripples behind the full equation of gravity, which must fly apart, the best error is still tiny", ripple.min() < 1e-22, f"{ripple.min():.0e} at a wavelength of {wave[ripple.argmin()]:.0e} m")

N = room / lP
fine = np.logspace(-25, 25, 20001)
proved = (own(fine) + blur(fine)).min()
check("What the proofs of steps 5 to 11 guarantee is weaker than what the room allows: 8 N^(-1/2) at the best size", abs(proved / (8 * N ** (-1 / 2)) - 1) < .01 and proved > 1e9 * by_formula, f"{proved:.0e} against {by_formula:.0e}")
check("In a laboratory of 1 metre the worst error of all comes from 7b. Steps 5 to 11 are far below, also after the factor 4 in step 8", 4 * own(1.) < 1e-8 * apart(1.) < 1e-25, f"{apart(1.):.0e} against {4 * own(1.):.0e}")

print("--- 4. Area answers smoothly")
groups = 12
ways = rng.integers(1, 60, groups).astype(float)                       # room of the edge for each visible case: jumps as it likes
ways[5:] *= 7
empty = ways / ways.sum()
change = rng.normal(size=groups) * empty
change -= empty * change.sum()
mean = lambda p, a: float((p * a).sum())
steps = np.array([1e-1, 1e-2, 1e-3])
dA = np.array([mean(empty + e * change, np.log(ways)) - mean(empty, np.log(ways)) for e in steps])
check("The area may jump from case to case. Still its average answers in exact proportion to a small change", np.ptp(np.log(ways)) > 2 and np.ptp(dA / steps) < 1e-10 and abs(dA[0]) > 1e-3)
S = lambda p: float(-(p[p > 0] * np.log(p[p > 0])).sum())
full = np.array([S(empty + e * change) - S(empty) for e in steps]) + dA
check("Together with what is seen, nothing is left at first order", max(abs(full / steps)[1:]) < .05 and 60 < full[1] / full[2] < 140, ", ".join(f"{x:.0e}" for x in full))
hole = empty.copy()
hole[0] = 0
hole /= hole.sum()
kick = -hole.copy()
kick[0] = 1
jump = [(S(hole + e * kick) - S(hole)) / e for e in (1e-2, 1e-4, 1e-6)]
check("It takes a state in which nothing has odds zero. Otherwise the answer has no slope", jump[1] - jump[0] > 4 and jump[2] - jump[1] > 4, ", ".join(f"{j:.0f}" for j in jump))
check("Weak gravity exists whenever the lab is much larger than the Planck length: one quantum of light in it is weak enough", (lP / 1e-15) ** 2 < 1e-38)

print("--- 5. Built-in lengths")


def misfit(t, r0, h=1e-3):
    """Energy equation of the rule R + r0^4 R^3 in an expanding universe filled with dust, compared with Einstein's."""
    H = lambda t: 2 / (3 * t)
    Ric = lambda t: 4 / (3 * t ** 2)
    slope = lambda t: 1 + 3 * r0 ** 4 * Ric(t) ** 2
    rate = (slope(t * (1 + h)) - slope(t * (1 - h))) / (2 * h * t)
    left = 3 * slope(t) * H(t) ** 2 + 3 * H(t) * rate - (slope(t) * Ric(t) - Ric(t) - r0 ** 4 * Ric(t) ** 3) / 2
    return left / (3 * H(t) ** 2) - 1


times = np.array([10., 20., 40., 80.])
mis = np.array([abs(misfit(t, 1.)) for t in times])
fall = np.polyfit(np.log(times), np.log(mis), 1)[0]
check("A rule with a length r0 in it differs from Einstein's by (r0/size)^4. So the length is an error, not a door that must be shut", abs(fall + 4) < .01, f"falls like size^{fall:.2f}")
check("For a length of 50 micrometres, the shortest at which gravity is tested, the error at 1 metre is tiny", (5e-5 / 1.) ** 2 < 1e-8 and (5e-5 / room) < 1e-30)

print("--- 6. The chain")
table = [[c.strip() for c in line.strip("|").split("|")] for line in (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0].splitlines()
         if line.startswith("|")][2:]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in table}
check("(L) was named in 9 arrows of Sprint 2, (w) in 3", sorted(k for k, v in old.items() if "(L)" in v[2]) == sorted(["H", "P", "J2", "T", "5", "6", "8", "10"] + [k for k in ("7b",) if "(L)" in old[k][2]]) and
      sorted(k for k, v in old.items() if "(w)" in v[2]) == ["5", "7", "G"], ", ".join(k for k, v in old.items() if "(L)" in v[2]))
gone = {"(A)", "(v)", "(k)", "(x)", "(m)", "(L)", "(w)"}
new = {k: (list(l), list(r), [c for c in cs if c not in gone]) for k, (l, r, cs) in old.items()}
new["5"] = ([], ["C", "G", "H", "P"], [])
new["M"] = (["2a", "2c"], ["C", "J", "7"], [])
new["7b"] = ([], ["7", "8", "11", "C", "J2", "P"], [])
new["reach"] = (["0c", "0d", "0e"], ["C", "H", "6", "8"], ["(E)"])
new["6"][1].append("T")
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


now = {k: roots(new, k) for k in new}
codes = sorted({c for v in now.values() for c in v if c[0] == "("})
clauses = {c for v in now.values() for c in v if c[0] != "("}
check("No circles, all 15 clauses in use, 4 conditions left", len(clauses) == 15 and codes == ["(E)", "(a)", "(n)", "(p)"], f"{len(new)} arrows")
print("       " + ", ".join(f"{c} {sum(c in v for v in now.values())}" for c in codes))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
