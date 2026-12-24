"""Sprint 5, turn 33. What a clock costs that lets a nearly empty room end everywhere at once (Gemini, turn 32), worked out anew.

The clock is something in the room that goes down slowly. Planck units, G = 1. x is its value, V(x) what it adds to dark energy.
  7b     growth^2 = 8 pi/3 (x'^2/2 + V)          J  the room can hold pi R^2, R = 1/growth          flow  the warmth is 1/(2 pi R)
Part 1  n, the new ways per crossing, from the full motion of the clock. It is 2 x pace x (what the room can hold).
Part 2  The clock wobbles by the warmth of the room, 1/(2 pi R), once per crossing. So it is wrong by sqrt(2/n) crossings.
Part 3  Many places that run by it: with n far above 2 they end together, with n near 2 they do not.
Part 4  Our own sky.

Run:  python -B -X utf8 -W error s5_t033_a_clock_in_the_first_room.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. New ways per crossing")


def roll(power, height, x, span=8., h=1e-3):
    """Follow the clock through `span` crossings. Returns radius, speed per crossing, and the count of crossings."""
    V = lambda x: height * x ** power
    dV = lambda x: height * power * x ** (power - 1)

    def f(y):
        x, u = y                                                                  # u = dx/d(crossing)
        g2 = V(x) / (3 / (8 * np.pi) - u * u / 2)                                 # growth^2, from 7b
        pace = 4 * np.pi * u * u
        return np.array([u, -(3 - pace) * u - dV(x) / g2])

    y, out = np.array([x, -dV(x) / V(x) / (8 * np.pi)]), []
    for i in range(int(span / h)):
        g2 = V(y[0]) / (3 / (8 * np.pi) - y[1] ** 2 / 2)
        out.append((i * h, g2 ** -.5, y[1]))
        a = f(y)
        b = f(y + h / 2 * a)
        c = f(y + h / 2 * b)
        y = y + h / 6 * (a + 2 * b + 2 * c + f(y + h * c))
    return np.array(out).T


off, wrong, paces = 0., 0., []
for power, height, x in ((2, 1e-12, 3.), (4, 1e-14, 4.5), (1, 1e-12, 2.), (2, 1e-6, 2.5)):
    t, R, u = roll(power, height, x)
    keep = t > 3                                                                  # when the start is forgotten
    hold = np.pi * R ** 2
    n = np.gradient(hold, t)
    pace = np.gradient(np.log(R), t)
    off = max(off, abs(n / (2 * pace * hold) - 1)[keep][1:-1].max(), abs(pace / (4 * np.pi * u * u) - 1)[keep][1:-1].max())
    wobble = 1 / (2 * np.pi * R)                                                  # by how much the value of the clock is uncertain per crossing
    late = wobble / abs(u)                                                        # and by how many crossings the clock is then wrong
    wrong = max(wrong, abs(late / np.sqrt(2 / n) - 1)[keep][1:-1].max())
    paces.append(pace[keep].mean())
check("The room gets n = 2 x pace x (what it can hold) new ways per crossing", off < 1e-3, "paces " + ", ".join(f"{p:.3f}" for p in paces))
check("The clock is wrong by sqrt(2/n) crossings, whatever makes it go down", wrong < 1e-3, f"off by at most {wrong:.0e}")

print("--- 2. Many places that run by it")
spread = {}
for n in (.5, 2., 200., 2e4):
    left, when, step = np.full(4000, 10.5), np.zeros(4000), 0
    while (left > 0).any() and step < 4000:                                       # ten crossings to go, and a wobble at each
        going = left > 0
        when[going] += 1
        left[going] -= 1 + np.sqrt(2 / n) * rng.normal(size=going.sum())
        step += 1
    spread[n] = when.std()
check("With n far above 2 all places end together. With n of 2 or less they end many crossings apart", spread[2e4] < .1 and spread[200.] < .5 and spread[2.] > 2 and spread[.5] > 5, ", ".join(f"n = {n:g}: {s:.2f}" for n, s in spread.items()) + " crossings apart")

print("--- 3. Our own sky")
uneven = 2.1e-9                                                                    # square of the unevenness in crossings, measured. From memory
n = 2 / uneven
S0 = 16 / 8e-11                                                                  # from the bound on gravity waves (page 6, section 7)
check("Our sky: about 10^9 new ways per crossing, at most about one part in 200 of what the room could hold", 9e8 < n < 1e9 and 1 / 250 < n / S0 < 1 / 180, f"n = {n:.2e}, 1 part in {S0 / n:.0f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
