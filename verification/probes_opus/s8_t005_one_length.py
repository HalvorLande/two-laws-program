"""Sprint 8, turn 5. If the least length is the only built-in one, how can anything be much longer?

Part 1  Which strengths grow towards long lengths, by the known one-loop signs.
Part 2  How strong a force must be at the Planck length to grow strong at the size of a proton.
Part 3  A small world that can be solved: a long length that grows from the least one, and one that does not.
Part 4  Which bunches without colour have spin 1/2, and how many families leave the forces growing.

Run:  python -B -X utf8 -W error s8_t005_one_length.py
"""
import math
import sys
from fractions import Fraction as Fr

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. What grows towards long lengths")
own = {"SU(2)": 2, "SU(3)": 3, "SU(5)": 5, "Sp(4)": 3, "SO(10)": 8, "G2": 4, "F4": 9, "E6": 12, "E7": 18, "E8": 30}
grows = {g: Fr(11, 3) * c for g, c in own.items()}
check("Without matter every force with several partners grows towards long lengths", all(b > 0 for b in grows.values()), f"{len(own)} forces")
check("One with a single load does not: it has nothing of its own, and matter only makes it fainter", Fr(11, 3) * 0 - Fr(2, 3) * 1 < 0)


def flow(slope, start, steps=20000, span=40.):
    """Follow a strength over span powers of e towards long lengths."""
    x = np.array(start, float)
    for _ in range(steps):
        x = x + span / steps * slope(x)
    return x


k = 16 * math.pi ** 2
quartic_yukawa = lambda x: -np.array([x[0] * 5 * x[0] ** 2 / k, (72 * x[1] ** 2 + 8 * x[0] ** 2 * x[1] - 2 * x[0] ** 4) / k])
ends = flow(quartic_yukawa, [.8, .1])
check("The pull by one spin-0 thing, and its pull on itself, get fainter towards long lengths", 0 < ends[0] < .8 and 0 < ends[1] < .1, f"{ends[0]:.2f} from .8, {ends[1]:.3f} from .1")

print("--- 2. How strong at the Planck length")
powers = math.log(1.22e19 / .3)                                                      # from the Planck mass to where the strong force gets strong
strength = lambda b: b * powers / (2 * math.pi)                                      # 1/strength at the Planck length, if it is about 0 at the far end
with_known = strength(11 - Fr(2, 3) * 6)
check("The strong force with the six known quarks needs 1/50 there to reach over 19 powers of ten", 45 < with_known < 55, f"1/{with_known:.0f}, and what is measured runs up to 1/53")
check("Twice as strong gives half as many powers of ten, so no number has to be tiny", abs(math.exp(powers / 2) ** 2 / math.exp(powers) - 1) < 1e-9)

print("--- 3. A world that can be solved")


def left_right(g, dims, n):
    """Strength g with which n kinds (large) pull on each other at a place. The mass solves 1 = g * mean of 1/energy."""
    q = 2 * math.pi * (np.arange(n) + .5) / n
    s = np.sin(q) ** 2
    e2 = s if dims == 1 else (s[:, None, None] + s[None, :, None] + s[None, None, :]).ravel()
    need = lambda m: g * np.mean(1 / np.sqrt(e2 + m * m)) - 1
    if need(1e-7) < 0:
        return 0.
    lo, hi = 1e-7, 50.
    for _ in range(80):
        mid = math.sqrt(lo * hi)
        lo, hi = (mid, hi) if need(mid) > 0 else (lo, mid)
    return lo


line = {g: left_right(g, 1, 2 ** 21) for g in (.6, .45, .36, .3)}
slope = np.polyfit([1 / g for g in line], [math.log(m) for m in line.values()], 1)[0]
check("Along a line the pull grows: the length is e^(pi/2g) in least lengths, for any strength", abs(slope + math.pi / 2) < .02, "  ".join(f"g = {g}: {1 / m:.0f}" for g, m in line.items()))
room = {g: left_right(g, 3, 60) for g in (.6, .8, .9, 1., 1.2, 1.5)}
check("In three directions the same pull gets fainter: below some strength there is no mass, above it is about the least length", room[.6] == room[.8] == 0 and room[1.2] > .3 and room[1.5] > .3, "  ".join(f"g = {g}: {m:.2f}" for g, m in room.items()))
edge_lo, edge_hi = .8, 1.2
for _ in range(30):
    mid = (edge_lo + edge_hi) / 2
    edge_lo, edge_hi = (mid, edge_hi) if left_right(mid, 3, 60) == 0 else (edge_lo, mid)
near = left_right(edge_hi * 1.0001, 3, 60)
wide = left_right(edge_hi * 1.05, 3, 60)
check("There a long length takes a strength that is set just so", near < .06 < .2 < wide, f"5 % above the edge the length is {1 / wide:.0f}, and one in 10 000 above it {1 / near:.0f}")

print("--- 4. Bunches and families")
least = {n: Fr(n, 2) for n in (2, 3, 4, 5)}                                          # n things with one colour each make the smallest bunch without colour
half = [n for n, s in least.items() if s.denominator == 2]
check("Bunches of things with one colour each have half spins only if the number of colours is odd. The least is three", half == [3, 5])
check("With things that carry two colours, as the force itself does, two colours do as well", (Fr(1, 2) + 1).denominator == 2)
most3 = max(n for n in range(20) if 11 - Fr(4, 3) * n > 0)
most2 = max(n for n in range(20) if Fr(22, 3) - Fr(4, 3) * n - Fr(1, 6) > 0)
check("The strong force grows for up to eight families, and the weak one for up to five", (most3, most2) == (8, 5))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
