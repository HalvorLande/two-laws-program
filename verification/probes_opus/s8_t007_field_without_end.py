"""Sprint 8, turn 7. Why the field of a kept number has no end inside the room (row *force*).

Part 1  A hole with a load inside, and a field of spin 1 that ends at a length L. How fast does the outside forget the load?
Part 2  Which holes live long enough for that, and how much they can have swallowed.
Part 3  A known way round: a number that is kept only in very large bunches.

Lengths in part 1 are in radii of the hole. Run:  python -B -X utf8 -W error s8_t007_field_without_end.py
"""
import math
import sys

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Forgetting")


def radius(x):
    """r from x = r + ln(r - 1), by halving."""
    lo, hi = np.full_like(x, -800.), np.log(np.maximum(x, 1.) + 1.)                  # for ln(r - 1)
    for _ in range(80):
        mid = (lo + hi) / 2
        above = 1 + np.exp(mid) + mid > x
        lo, hi = np.where(above, lo, mid), np.where(above, mid, hi)
    return 1 + np.exp(lo), np.exp(lo)


def forget(mu, n=6000):
    """The flux through a sphere obeys  q'' = r^2 d(r^-2 dq) - f mu^2 q  along x. What falls in does not come back."""
    x = np.linspace(-60, 12 / mu, n)
    h, dt = x[1] - x[0], .5 * (x[1] - x[0])
    r, over = radius(x)
    f, near = over / r, np.argmin(abs(r - 1.5))
    q = (1 + mu * r) * np.exp(-mu * r)
    q /= q[0]
    old, between, times, seen = q.copy(), ((r[1:] + r[:-1]) / 2) ** -2, [], []
    for step in range(int(2.5 / mu ** 2 / dt)):
        flow = between * np.diff(q) / h
        new = 2 * q - old - dt * dt * f * mu * mu * q
        new[1:-1] += dt * dt * r[1:-1] ** 2 * np.diff(flow) / h
        new[0], new[-1] = q[1] + (dt - h) / (dt + h) * (new[1] - q[0]), 0
        old, q = q, new
        times.append(step * dt)
        seen.append(q[near])
    times, seen = np.array(times), np.array(seen)
    part = (times > .75 / mu ** 2) & (times < 2.25 / mu ** 2)
    return -np.polyfit(times[part], np.log(np.abs(seen[part])), 1)[0], seen[-1]


found = {mu: forget(mu) for mu in (.05, .1, .2, .3)}
ratio = {mu: rate / mu ** 2 for mu, (rate, _) in found.items()}
check("What is seen of the load dies away, and nothing stays", all(left < .2 for _, left in found.values()))
check("The rate goes to R/L^2 for a hole that is small against the end of the field", all(abs(x - (1 - mu)) < .04 for mu, x in ratio.items()), "  ".join(f"R/L = {mu}: {x:.2f} R/L^2" for mu, x in ratio.items()))
check("Half the steps give the same", abs(forget(.2, 3000)[0] / found[.2][0] - 1) < .02)

print("--- 2. Long enough")
G, c, planck, nucleon = 6.674e-11, 2.998e8, 2.176e-8, 1.673e-27
mass = 1e11 * 1.988e30                                                                # a hole of 10^11 suns
R = 2 * G * mass / c ** 2
life = 8.66e-27 * (mass * 1e3) ** 3                                                   # Page 1976, for light, ripples and neutrinos
end_at = 1e26                                                                         # about the size of our room
gone = end_at ** 2 / (R * c)
check("A hole of 10^11 suns forgets a field that ends only at the edge of our room in 10^29 seconds, and lives 10^107", 1e28 < gone < 1e30 and 1e106 < life < 1e108, f"radius {R:.0e} m, forgets in {gone:.0e} s, lives {life:.0e} s")
gently = mass / planck * (nucleon / planck) * 137.036                                 # until things that push like electricity are no longer pulled in
check("Even things that push each other as hard as electricity does can be fed to it: 10^32 at a time, and after it has forgotten, again", 1e30 < gently < 1e32 and gently * life / gone > 1e100, f"{gently:.0e} at a time, {life / gone:.0e} times")
smallest = {b: 2 * math.sqrt(math.log(gently) / (b * math.pi)) for b in (1, 12, 48)}
check("Those of one time are already too many for holes below 10 Planck lengths by the bold count, and below 2.8 to 1.4 by careful ones", [round(x, 1) for x in smallest.values()] == [9.7, 2.8, 1.4], str({b: round(x, 1) for b, x in smallest.items()}))
warm = 1.0546e-34 * c ** 3 / (8 * math.pi * G * mass * 1.381e-23)
check("It is too cold to give nucleons back", warm < 1e-15, f"{warm:.0e} K")

print("--- 3. The way round")
phase = np.sort(np.arange(1, 2001) / math.sqrt(2) % 1)
check("If empty space is a sea of a load of root 2, a string tells every number of things with load 1 from every other, though none is kept in bunches (second fresh reader)", np.diff(phase).min() > 1e-4, f"least gap among 2000 numbers {np.diff(phase).min():.1e} of a turn")
check("A number that is kept in bunches of n has n values. To be too many for a hole of 6 Planck lengths by the bold count, n is above 10^12", 1e12 < math.exp(math.pi * 9) < 3e12, f"{math.exp(math.pi * 9):.1e}")

ten = math.log(10)
small, L = 3., 1e3                                                                    # the smallest hole (mass 3, radius 6), and the end of the field
examples = {"bold": (1, 13., -11.), "bold, but one own way only": (5, 62., -60.), "careful": (12, 148., -146.)}    # the count b, the load of the sea and the strength of the field in powers of ten
fine, seen = True, []
for name, (b, n, g) in examples.items():
    room = lambda M: b * math.pi * M ** 2 / ten
    carried = lambda M: min(n, .5 * math.log10(2 * math.pi) - g) if 2 * M < L else n  # a hole smaller than the end of the field has the field around it, and loads cost energy
    fine &= n > room(small) and all(carried(M) < room(M) for M in np.geomspace(small, 1e6, 400)) and math.sqrt(2 * math.pi) < 10 ** (n + g) < L
    seen.append(f"{name}: loads of 10^{n:.0f}, strength 10^{g:.0f}, room 10^{room(small):.1f}")
check("The way round is still open: each count has an example in which no hole carries too many values, and yet the number has more than the smallest hole has room for (one example for all counts was wrong, fourth fresh reader)", fine, "; ".join(seen))
check("In each of them the things of the sea pull on each other strongly, and are wider than holes but not wider than the field", fine and 82 * math.sqrt(4 * math.pi / 137.036) > 20, f"for a nucleus of lead load times strength is {82 * math.sqrt(4 * math.pi / 137.036):.0f}")
number = np.arange(1, 1_000_001)
for name, load, g in (("root 2", math.sqrt(2), .3), ("71 root 2", 71 * math.sqrt(2), 1.)):
    rest = np.abs(number - load * np.round(number / load))
    cheap = [np.mean(rest[:k] * g < math.sqrt(2 * math.pi) / 2) for k in (10_000, 1_000_000)]
    check(f"A small hole can take in loads of the sea as well. If each is {name}, a fixed share of all numbers costs little, so there are too many values again", min(cheap) > .02 and abs(cheap[0] / cheap[1] - 1) < .05, f"share {cheap[1]:.3f}")

print("--- 4. What comes back late (row 18b, asked by Gemini in turn 12)")
values, given_off = 41, 400                                                           # a small hole with 41 values, that gives off 400 things or antithings
odds = np.zeros((values, 2 * given_off + values))
odds[np.arange(values), given_off + np.arange(values)] = 1
for p in np.linspace(.5, .6, given_off):                                              # more of one sort than of the other, but the same for every number held
    odds = p * np.roll(odds, 1, axis=1) + (1 - p) * np.roll(odds, -1, axis=1)
mean = odds @ np.arange(odds.shape[1])
held = odds.mean(axis=0)                                                              # what is still held, if each number was as likely at first
as_many = math.exp(-np.sum(held[held > 0] * np.log(held[held > 0])))
check("If each number goes with equally many ways, what is given off is the same for all, and as many values stay in, though it gives off more of one sort", np.allclose(np.diff(mean), 1) and abs(mean[0] - given_off) > 30 and as_many >= values, f"{values} values before, as many as {as_many:.0f} after, and the mean has moved by {mean[0] - given_off:.0f}")
planck, nucleon, sun = 1.2209e19, .9383, 1.2e57                                       # GeV, GeV, and the baryons in a sun
most = planck ** 2 / (8 * math.pi * nucleon ** 2)
check("For things with mass energy alone sets a limit: a hole is hot enough for nucleons only at the end, and then has energy left for few of them", most < 1e-19 * sun, f"{most:.1e} nucleons, and a sun has {sun:.1e}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
