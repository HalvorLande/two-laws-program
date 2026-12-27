"""Sprint 23, turn 4 (Opus). P2: does any clause prefer a smooth start?

Not by itself. But one rule for all places (2a), together with the open premise of Problem 3 (new places come in settled, one by one), does most of it.

Part 1  2a alone is not enough: a state without a preferred place whose every outcome is one big lump.
Part 2  Lumps need openness that the places share. A bound for every state.
Part 3  Settled places with one and the same energy, stirred without loss: the unevenness at long waves falls like k^2. If the energy of each place is open: like k^0.
Part 4  Places that split by one common act show order place by place (turn 1), and yet they are uneven like k^0 or worse.
Part 5  What this means for a world that is hot from its first steps: smooth enough comes free, spots do not.

Run:  python -B -X utf8 -W error s23_t004_settled_places_are_smooth.py [seed]
"""
import sys
from itertools import product
from math import exp, log, pi, sqrt

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- 1
print("--- 1. Nothing preferred, and yet a lump")
L = 12
psi = np.zeros(1 << L)
lump = (1 << L // 2) - 1
turn = lambda s: ((s << 1) | (s >> (L - 1))) & ((1 << L) - 1)
s = lump
for _ in range(L):
    psi[s] = L ** -.5
    s = turn(s)
moved = np.zeros_like(psi)
moved[[turn(i) for i in range(1 << L)]] = psi
bit = np.array([[(i >> j) & 1 for j in range(L)] for i in range(1 << L)], float)
p = psi ** 2
mean = p @ bit
half = np.abs([bit[:, [(a + j) % L for j in range(L // 2)]].mean(1) for a in range(L)] - np.array(.5)).max(0)
check("One settled state of the whole, the same after every shift along the ring, every place filled to 1/2 in the mean. And whoever looks finds all matter in one half", np.allclose(moved, psi) and np.allclose(mean, .5) and abs(p @ half - .5) < 1e-12, "so 2a makes the odds alike for all places, not the outcome")

# ---------------------------------------------------------------- 2
print("--- 2. Lumps need shared openness")
# For places with energies between 0 and r, all odds p, single-place odds q_i, I = D(p | q_1 x q_2 x ...) = what the places share (in these questions):
#    P(mean off by eps or more) <= (I + ln 2) / (2 m eps^2/r^2 - ln 2)
m = 14
states = np.array(list(product((0, 1), repeat=m)), float)
mean_of = states.mean(1)
ok, worst, rows = True, 0, []
for J in (0, .2, .6, 1.2, 3., -.5):
    z = 2 * states - 1
    w = np.exp(J * (z[:, 1:] * z[:, :-1]).sum(1) + .1 * z.sum(1))
    w /= w.sum()
    one = w @ states
    q = np.prod(np.where(states == 1, one, 1 - one), 1)
    share = (w * np.log(w / q)).sum()
    for eps in (.25, .3, .4, .45):
        odds = w[np.abs(mean_of - one.mean()) >= eps - 1e-12].sum()
        top = 2 * m * eps ** 2 - log(2)
        limit = (share + log(2)) / top if top > 0 else 1
        ok &= odds <= limit + 1e-12
        worst = max(worst, odds / limit)
    rows.append(f"{share / m:.2f}: {w[np.abs(mean_of - one.mean()) >= .4 - 1e-12].sum():.3f}")
check("Odds of a lump <= (what the places share + ln 2) / (2 m eps^2 - ln 2), for chains with every strength of tie", ok, f"at most {worst:.2f} of the bound. Shared per place: odds to be off by 0.4: " + "; ".join(rows))
share_lump = (p[p > 0] * np.log(p[p > 0] / .5 ** L)).sum()
assert abs(share_lump - (L * log(2) - log(L))) < 1e-12
check("The lump of part 1 has the sharing it needs: ln 2 per place, but for ln L", share_lump / L > .45, f"{share_lump / L:.2f} per place, of at most {log(2):.2f}")

# ---------------------------------------------------------------- 3
print("--- 3. One and the same settled energy")
# Free particles that hop along a ring. A place is a pair of sites with one particle: settled, all alike. The particle number stands for the energy: stirring moves it and loses none.
def spectrum(L, t, full):
    k = 2 * pi * np.arange(L) / L
    F = np.exp(1j * np.outer(np.arange(L), k)) / sqrt(L)
    U = F @ np.diag(np.exp(2j * np.cos(k) * t)) @ F.conj().T
    C = U @ np.diag(full).astype(complex) @ U.conj().T
    cov = np.diag(np.diag(C)) - np.abs(C) ** 2                                              # covariance of the particle numbers
    x = np.arange(L)
    return np.array([np.real(np.exp(1j * q * x) @ cov @ np.exp(-1j * q * x)) / L for q in k[1:9]]), k[1:9]


pairs = lambda L: (np.arange(L) % 2).astype(float)
table = []
for L in (200, 400, 800):
    S, k = spectrum(L, 6., pairs(L))
    table.append((S[0] / k[0] ** 2, S[0]))
check("Settled pairs: the unevenness at the longest wave falls like k^2", abs(table[2][0] / table[1][0] - 1) < .01 and table[2][1] < table[0][1] / 15, ", ".join(f"{L} sites: {b:.1e} = {a:.1f} k^2" for L, (a, b) in zip((200, 400, 800), table)))
S, k = spectrum(400, 6., np.full(400, .5))
check("Pairs whose number is open: no fall at all, however long the wave", np.allclose(S, .25), f"{S[0]:.3f} at every wave length")
age = [spectrum(800, t, pairs(800))[0][0] / (2 * pi / 800) ** 2 for t in (2., 4., 8.)]
check("The proof: what a wave k holds changes only by k times the flow, and the flows are tied only as far as the news has run. So the share of k^2 is bounded by (flow)^2 x (age)^2 x (reach)", all(a <= 4 * t ** 2 * (2 * 2 * t + 2) for a, t in zip(age, (2., 4., 8.))), ", ".join(f"age {t:.0f}: {a:.1f}" for a, t in zip(age, (2., 4., 8.))))


# the same with places that do act on each other: one random gate that keeps the number, used for all pairs and all layers
def ring(L, gate, layers):
    v = np.zeros((2,) * L, complex)
    v[tuple(i % 2 for i in range(L))] = 1
    for g in range(layers):
        for i in range(g % 2, L, 2):
            j = (i + 1) % L
            w = np.moveaxis(v, (i, j), (0, 1)).reshape(4, -1)
            v = np.moveaxis((gate @ w).reshape((2, 2) + (2,) * (L - 2)), (0, 1), (i, j))
    prob = np.abs(v.reshape(-1)) ** 2
    n = np.array([(np.arange(1 << L) >> (L - 1 - i)) & 1 for i in range(L)], float)
    c = (n * prob) @ n.T - np.outer(n @ prob, n @ prob)
    e = np.exp(2j * pi * np.arange(L) / L)
    return np.real(e @ c @ e.conj()) / L / (2 * pi / L) ** 2


def keeps_number():
    z = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    q = np.linalg.qr(z)[0]
    u = np.zeros((4, 4), complex)
    u[0, 0], u[3, 3] = np.exp(2j * pi * rng.random(2))
    u[1:3, 1:3] = q
    return u


found = []
for _ in range(4):
    g = keeps_number()
    found.append([ring(L, g, 2) for L in (8, 12, 16)])
check("The same for places that act on each other, one gate for all: (unevenness)/k^2 stays bounded as the ring grows", all(max(f) < 2 and f[2] < 1.6 * f[1] for f in found), "; ".join("/".join(f"{x:.2f}" for x in f) for f in found) + " for 8/12/16 sites")

# ---------------------------------------------------------------- 4
print("--- 4. Places that split")


def split():
    z = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    return np.linalg.qr(z)[0][:, :2]


one, Z = np.eye(2), np.diag([1., -1.]).astype(complex)
slope = []
for _ in range(300):
    V = split()
    O, Q, var = Z.copy(), np.eye(2, dtype=complex), []
    for _ in range(24):
        O, Q = V.conj().T @ (np.kron(O, one) + np.kron(one, O)) @ V, V.conj().T @ (np.kron(Q, one) + np.kron(one, Q) + 2 * np.kron(O, O)) @ V
        var.append(np.real(Q[0, 0]) - np.real(O[0, 0]) ** 2)
    slope.append((log(var[23] / var[17]) / log(64), var[23] / 2 ** 24))
slope = np.array(slope)
check("One random split used everywhere: the squared scatter of the sum over m places grows at least like m. Order in sight place by place is not yet smoothness", slope[:, 0].min() > .97 and slope[:, 1].min() > 1e-3, f"power of m between {slope[:, 0].min():.2f} and {slope[:, 0].max():.2f}; above 1.05 in {(slope[:, 0] > 1.05).mean():.0%} of 300 splits")

# ---------------------------------------------------------------- 5
print("--- 5. Hot from the first steps")
T0, Tfull, MP = 2.348e-4, .2754, 1.2209e28                                                   # eV, Planck units, eV
R0 = 1.37e26 / 1.616e-35                                                                     # radius of our edge in Planck lengths, h = 0.675
shrink = T0 / (Tfull * MP) * (3.91 / 106.75) ** (1 / 3)
Ri = sqrt(45 / (4 * pi ** 3 * 106.75)) / Tfull ** 2
X = R0 * shrink / Ri
check("Followed back to the moment when heat filled the room, what we see was about 10^29 edges wide: 10^88 rooms that had never touched", 1e29 < X < 1e30, f"{X:.1e} wide, {X ** 3:.0e} rooms")
T1s = .86e6                                                                                   # eV, one second, 10.75 kinds
wide1 = 1.37e26 * T0 / T1s * (3.91 / 10.75) ** (1 / 3) / (2 * 2.998e8)
check("At one second it was still 10^22 to 10^23 rooms that had never touched", 1e22 < wide1 ** 3 < 2e23, f"{wide1 ** 3:.0e}")
# a ball of L edges with the share d more energy at equal pace has the curvature d (L/R)^2 in units of 1/L^2: exact for an even ball
a = np.geomspace(1, 1e3, 7)
d0 = 1e-9
dens = 1 / a ** 4 * (1 + d0)
curv = d0 / a ** 2
delta = curv / (dens - curv)                                                                 # excess over a flat room with the same pace H
check("Such an excess grows like a^2 until light has crossed the ball, so what counts is d (L/R)^2, which stays", np.allclose(delta / (d0 * a ** 2), 1, rtol=2e-3), "even ball, exact")
white, moved_only = X ** (2 - 1.5), X ** (2 - 2.5)
check("If the energy of each new place is open, the ball of our size would be off by 10^14: it would have closed in on itself at once", white > 1e14, f"(L/R)^(1/2) = {white:.0e}")
check("If each comes in with the same settled energy, it is off by 10^-15. That is far smoother than our sky, 10^10 times too smooth for galaxies", moved_only < 1e-14 and 4.6e-5 / moved_only > 1e10, f"(L/R)^(-1/2) = {moved_only:.0e} against 4.6e-5 measured")
print("      Colour: the squared unevenness goes like k^3 (k^0 or k^2) / k^4, so like k^-1 or k^+1. Measured over a factor 10^4 in length: like k^-0.035. Neither fits")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
