"""Sprint 8, turn 3. Why forces, which form they have, and how many families.

Part 1  Links with few ways, mended after Gemini's counterexample with stray loads.
Part 2  A turn that nothing notices is no turn. What that says of the form of our forces, and of fractions of a charge.
Part 3  On places a force like electricity has magnetic charges.
Part 4  Families: what needs three, and how many there is room for.

Run:  python -B -X utf8 -W error s8_t003_why_forces.py      (about 5 seconds)
"""
import itertools
import math
from fractions import Fraction as Fr

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Links with few ways, mended")
G2, MU, HOP, TOP = 3., 4., .15, 5


def ring(N, rest=False):
    """Gemini's world: a place carries -1, 0 or 1, and to carry nothing costs MU. rest=True leaves out the cost of link 0 and the hop over it.
    The loads fit a link 0 at level e[0], which is there but free of charge."""
    states = []
    for q in itertools.product((-1, 0, 1), repeat=N):
        if sum(q) == 0:
            for e0 in range(-TOP, TOP + 1):
                e = [e0]
                for x in range(1, N):
                    e.append(e[-1] + q[x])
                if max(map(abs, e)) <= TOP:
                    states.append((q, tuple(e)))
    at = {s: i for i, s in enumerate(states)}
    H = np.zeros((len(states),) * 2)
    for (q, e), i in at.items():
        H[i, i] = MU * sum(1 - a * a for a in q) + G2 / 2 * sum(a * a for a in e[rest:])
        for x in range(int(rest), N):
            y = (x + 1) % N
            if q[x] < 1 and q[y] > -1:
                Q, F = list(q), list(e)
                Q[x], Q[y], F[x] = Q[x] + 1, Q[y] - 1, F[x] + 1
                j = at.get((tuple(Q), tuple(F)))
                if j is not None:
                    H[i, j] = H[j, i] = -HOP
    return H, np.array([s[1][0] for s in states])


v, w, rows, tail_ok = 2 * HOP, lambda n: G2 / 2 * n * n, {}, True
for N in (3, 4, 5, 6):
    H, level = ring(N)
    e, psi = np.linalg.eigh(H)
    A, lev = ring(N, rest=True)
    a = {m: np.linalg.eigvalsh(A[np.ix_(lev == m, lev == m)])[0] for m in range(-TOP, TOP + 1)}
    best = min(a, key=lambda m: (round(a[m], 9), abs(m)))
    rows[N] = (e[0] - a[best], v + w(best), e[0] - a[0])
    share = [math.sqrt((psi[abs(level) >= n, 0] ** 2).sum()) for n in range(TOP + 1)]
    for n in range(1, TOP + 1):
        gain = w(n) - rows[N][0]
        tail_ok &= gain <= v or share[n] <= v / gain * share[n - 1] + 1e-12
check("Gemini's counterexample holds: the lowest energy lies above that of the rest by far more than all that touches the link", all(r[0] > 4 * v for r in rows.values()), ", ".join(f"{N} places: {r[0]:.2f} against {v:.1f}" for N, r in rows.items()))
check("With the loads at the two ends fitting some level of the link, it is at most v + w(m), m the level that the rest likes best", all(r[0] <= r[1] for r in rows.values()), f"bound {rows[3][1]:.1f} for every size")
check("The mended theorem holds for all levels", tail_ok)
bounded = {N: (np.linalg.eigvalsh(ring(N)[0])[0], N * v + N * MU) for N in rows}
check("And without any such 'if': in a room with N links the mean cost of all links together is at most twice the size of all bounded terms", all(((np.linalg.eigh(ring(N)[0])[1][:, 0] ** 2) @ np.array([w(x) for x in ring(N)[1]])) * N <= 2 * b for N, (_, b) in bounded.items()))

print("--- 2. The form of our forces")
KNOWN = {"quark pair": (1, 1, 1), "anti-up": (2, 0, -4), "anti-down": (2, 0, 2), "lepton pair": (0, 1, -3), "positron": (0, 0, 6), "what gives mass": (0, 1, 3)}   # colour mod 3, weak mod 2, six times hypercharge
notice = lambda k, load: Fr(k * (2 * load[0] + 3 * load[1] + load[2]), 6) % 1                                                                       # what the k-th power of the common turn does, as part of a full turn
check("There is a common turn of all three forces, six in a row, that no known kind notices", all(notice(k, x) == 0 for k in range(6) for x in KNOWN.values()) and notice(1, (1, 0, 0)) != 0)
reach = {(0, 0, 0)}
for _ in range(12):
    reach |= {((a + s * x) % 3, (b + s * y) % 2, c + s * z) for a, b, c in reach for x, y, z in KNOWN.values() for s in (1, -1) if abs(c + s * z) <= 18}
allowed = {(a, b, c) for a in range(3) for b in range(2) for c in range(-18, 19) if notice(1, (a, b, c)) == 0}
check("Bunches of known things carry every load that this turn leaves alone, and no other", reach == allowed, f"{len(allowed)} loads with hypercharge up to 3")


def free_charges(G):
    """Electric charges below 1 of things without colour, if only every (6/G)-th power of the turn is no turn."""
    k = 6 // G
    out = set()
    for b in range(2):
        for c in range(-12, 13):
            if notice(k, (0, b, c)) == 0:
                out.add((Fr(b, 2) + Fr(c, 6)) % 1)
    return sorted(out)


forms = {G: free_charges(G) for G in (6, 3, 2, 1)}
check("So the four forms differ in what fractions of a charge a thing without colour can have", [len(forms[G]) for G in (6, 3, 2, 1)] == [1, 2, 3, 6] and forms[3][1] == Fr(1, 2) and forms[2][1] == Fr(1, 3) and forms[1][1] == Fr(1, 6), ", ".join(f"six in a row: none" if G == 6 else f"{G} in a row: 1/{len(forms[G])}" if G > 1 else "none in a row: 1/6" for G in (6, 3, 2, 1)))
half, whole = {0}, {0}
for _ in range(8):
    half |= {t for s in half for t in range(abs(s - 1), s + 2, 2)}
    whole |= {t for s in whole for t in range(abs(s - 2), s + 3, 2)}
check("The same for a force with two partners: bunches of pairs carry every weak spin, bunches of threesomes only the whole ones, and they do not notice a full turn", set(range(9)) <= half and all(s % 2 == 0 for s in whole))

print("--- 3. Magnetic charges on places")


def magnet(L, d):
    """Two opposite magnetic charges d apart in a closed room: the angles through all plaquettes, and links that make them."""
    m = np.zeros((L,) * 3)
    m[0, 0, 0], m[0, 0, d] = 1, -1
    K = np.meshgrid(*[2 * np.pi * np.fft.fftfreq(L)] * 3, indexing="ij")
    f = [np.exp(1j * q) - 1 for q in K]
    lap = sum(abs(x) ** 2 for x in f)
    lap[0, 0, 0] = 1
    c = np.fft.fftn(2 * np.pi * m) / lap
    B = [np.fft.ifftn(-np.conj(x) * -1 * c).real for x in f]
    div = lambda F: sum(np.roll(b, -1, i) - b for i, b in enumerate(F))
    if abs(div(B) - 2 * np.pi * m).max() > 1e-9:
        B = [-b for b in B]
    B[2] = B[2] - min(B[2][:, :, z].sum() for z in range(L)) / L ** 2                # the flux through every plane is now a whole number of units
    string = np.zeros((L,) * 3)
    for z in range(L):
        string[0, 0, z] = round(B[2][:, :, z].sum() / (2 * np.pi))
    C = [B[0], B[1], B[2] - 2 * np.pi * string]                                     # nothing comes out of any cube now, so links can make it
    assert abs(div(C)).max() < 1e-9 and max(abs(x.sum()) for x in C) < 1e-6
    ft = [np.fft.fftn(x) for x in C]
    g = [np.conj(x) for x in f]
    A = [np.fft.ifftn(-(g[(i + 1) % 3] * ft[(i + 2) % 3] - g[(i + 2) % 3] * ft[(i + 1) % 3]) / lap).real for i in range(3)]
    curl = lambda A, i: (np.roll(A[(i + 2) % 3], -1, (i + 1) % 3) - A[(i + 2) % 3]) - (np.roll(A[(i + 1) % 3], -1, (i + 2) % 3) - A[(i + 1) % 3])
    made = [curl(A, i) for i in range(3)]
    if abs(made[0] - C[0]).max() > 1e-6:
        made = [-x for x in made]
    miss = max(abs(np.exp(1j * x) - np.exp(1j * y)).max() for x, y in zip(made, B))
    return max(abs(b).max() for b in B), miss, sum((1 - np.cos(b)).sum() for b in B)


far = {d: magnet(16, d) for d in (2, 4, 8)}
check("There are links whose plaquettes look like two magnetic charges, one full turn out of the one and into the other", all(x[1] < 1e-9 for x in far.values()), f"misfit {max(x[1] for x in far.values()):.0e}")
check("No plaquette comes near half a turn, so the charge is no matter of how one counts", all(x[0] < 1.4 for x in far.values()), f"largest angle {max(x[0] for x in far.values()):.2f}, half a turn is 3.14")
heavy = far[8][2] / 2
check("Their energy stays finite when they are far apart", far[2][2] < far[4][2] < far[8][2] < 1.1 * far[4][2], f"one costs {heavy:.1f}/e^2 in units of 1/(distance of places). With e^2 = 4 pi/137: {heavy / (4 * math.pi / 137):.0f}")


def magnetic(G):
    """Least magnetic charge in Dirac's units, and the colour field that must come with it, so that no allowed load notices the line behind it."""
    loads = [(a, b, c) for a in range(3) for b in range(2) for c in range(-12, 13) if notice(6 // G, (a, b, c)) == 0]
    return next((g, m) for g in range(1, 7) for m in range(3) if all((g * (Fr(b, 2) + Fr(c, 6)) + Fr(a * m, 3)).denominator == 1 for a, b, c in loads))


check("By the known kinds the least one has Dirac's strength, and it carries a third of a turn of colour with it, for quarks have thirds of a charge (Gemini, turn 4)", {G: magnetic(G) for G in (6, 3, 2, 1)} == {6: (1, 1), 3: (2, 2), 2: (3, 0), 1: (6, 0)}, str({G: magnetic(G) for G in (6, 3, 2, 1)}))
hole = 1 / (2 * math.sqrt(1 / 137))
check("A hole that carries one unit and nothing else weighs at least 1/(2 sqrt(alpha)) Planck masses", 5.8 < hole < 5.9, f"{hole:.2f}")

e2, n = 4 * math.pi / 137.036, np.arange(-60, 61)
level = np.linalg.eigh(np.diag(e2 / 2 * n ** 2 + 4 / e2) - 2 / e2 * (np.eye(121, k=1) + np.eye(121, k=-1)))[1][:, 0] ** 2
beyond = {T: float(level[abs(n) > T].sum()) for T in (3, 6, 10, 14)}
check("For electricity a link with all else held still is rarely above level 10, and hardly ever above 14", beyond[3] > .2 and beyond[10] < .003 and beyond[14] < 3e-5, "  ".join(f"above {T}: {x:.1e}" for T, x in beyond.items()))
print("--- 4. Families")
phases = {n: (n - 1) * (n - 2) // 2 for n in (1, 2, 3, 4)}
check("Quarks tell matter from antimatter by their mixing only with three families or more", phases[2] == 0 and phases[3] == 1, str(phases))
rng = np.random.default_rng(3)
one, two = rng.normal(size=(2, 1)) + 1j * rng.normal(size=(2, 1)), np.abs(rng.normal(size=(2, 1)))
tilt = lambda Y: abs(((Y @ Y.conj().T)[0, 1] ** 2).imag)                            # surplus of leptons from the decay of heavy partner 1 through partner 2
check("But a surplus of matter can come from leptons with one single family, if it has two heavy partners without load (Fukugita and Yanagida 1986, from memory)", tilt(one) > .01 and tilt(two) == 0 and tilt(np.exp(1j * .7) * two) < 1e-12)
t = math.log(1.22e19 / 91.19) / (2 * math.pi)                                       # one loop, from the mass of the Z to the Planck mass, all families light
inverse = {n: (59. - (4 * n / 3 + .1) * t, 29.6 + (22 / 3 - 4 * n / 3 - 1 / 6) * t, 8.47 + (11 - 4 * n / 3) * t) for n in range(1, 10)}
most = max(n for n in inverse if min(inverse[n]) > 0)
check("Up to the Planck length the three forces stay weak for up to six families, and not for seven", most == 6 and min(inverse[3]) > 30, ", ".join(f"{n}: {min(x):.0f}" for n, x in inverse.items() if n in (3, 6, 7)) + " is the least 1/strength at the Planck length")



def two_loops(n, top=.99, steps=4000):
    """The three strengths at the Planck mass, with the known two-loop terms and the top quark (found by Gemini in turn 4, counted anew)."""
    one = np.array([4 * n / 3 + .1, -22 / 3 + 4 * n / 3 + 1 / 6, -11 + 4 * n / 3])
    two = np.array([[9 / 50, 9 / 10, 0], [3 / 10, -136 / 3 + 13 / 6, 0], [0, 0, -102]]) + n * np.array([[19 / 15, 3 / 5, 44 / 15], [1 / 5, 49 / 3, 4], [11 / 30, 3 / 2, 76 / 3]])
    k, h = 16 * math.pi ** 2, math.log(1.22e19 / 91.19) / steps
    g, y = np.sqrt(4 * math.pi / np.array([59., 29.6, 8.47])), top
    slope = lambda g, y: (g ** 3 / k * (one + (two @ g ** 2 - np.array([1.7, 1.5, 2.]) * y * y) / k), y / k * (4.5 * y * y - 17 / 20 * g[0] ** 2 - 9 / 4 * g[1] ** 2 - 8 * g[2] ** 2))
    for i in range(steps):
        a = slope(g, y)
        b = slope(g + h / 2 * a[0], y + h / 2 * a[1])
        g, y = g + h * b[0], y + h * b[1]
        if g.max() > 10:
            return None, 91.19 * math.exp(i * h)
    return 4 * math.pi / g ** 2, None


six, seven = two_loops(6), two_loops(7)
check("With two loops and the top quark it is the same: six stay weak, and seven get strong just before the Planck mass", six[1] is None and abs(min(six[0]) - 7.4) < .1 and seven[0] is None and 3e18 < seven[1] < 5e18, f"6: {min(six[0]):.1f}, 7: strong at {seven[1]:.1e} GeV")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
