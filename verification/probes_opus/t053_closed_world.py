"""Turn 53 (Opus). A world without an outside.

A. With the sharpened C-short a closed world as a whole has only one state.
B. What a viewpoint inside sees, if its own settled records count as given (rule of Harlow, Usatyuk and Zhao, toy version).
C. One single state that never changes can contain a whole history with open choices.
D. Lambda > 0: horizon entropy, the largest viewpoint, and exact symmetry.
E. Turn 41 with the sharpened C-short: are flat cuts enough? Does a Bell pair without energy exist?

Units: hbar = c = G = k_B = 1 unless stated.

Run: python -B -X utf8 -W error verification/probes_opus/t053_closed_world.py
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(53)

# ---------------------------------------------------------------- A
print("A. Nobody outside can hold information about a closed world")
radius, density = 1e6, 1e-8                                  # Planck units; thin gas, correlated with a notebook outside


def notebook(area, rest):
    """Entropy of the notebook: least value of area / 4 + entropy of the gas left over, over all balls counted with the notebook."""
    values = [area(x) / 4 + density * rest(x) for x in np.linspace(0, 1, 401)]
    return min(values), values


ball = lambda x: 4 * math.pi * radius**3 * (x * math.pi / 2 - math.sin(2 * x * math.pi) / 4)
shells = quad(lambda y: 4 * math.pi * radius**3 * math.sin(y)**2, 0, 1.0)[0]
check("volumes in the closed world: shells add up to the ball", abs(ball(1 / math.pi) / shells - 1) < 1e-9 and abs(ball(1) / (2 * math.pi**2 * radius**3) - 1) < 1e-12)
closed, along = notebook(lambda x: 4 * math.pi * (radius * math.sin(x * math.pi))**2, lambda x: ball(1) - ball(x))
flat = lambda x: 4 * math.pi / 3 * (x * radius)**3
edged, _ = notebook(lambda x: 4 * math.pi * (x * radius)**2, lambda x: flat(1) - flat(x))
gas = density * flat(1)
check("closed world: the smallest cut is no cut, so the entropy of the notebook is zero", closed < 1e-9 * along[0] and max(along) > 10 * along[0], f"visible {along[0]:.1e}, true {closed:.0e}")
check("the same gas in a world with an edge: the notebook keeps its full entropy", abs(edged / gas - 1) < 1e-12, f"{edged:.1e}")

# ---------------------------------------------------------------- B
print("\nB. With a viewpoint inside")


def seen(K, M):
    """M different contents of the world as they appear to a viewpoint with K settled states. K = 1: no viewpoint."""
    code = rng.normal(size=(K, M)) / math.sqrt(K)
    return code / np.linalg.norm(code, axis=0)


overlap = np.abs(seen(1, 40).T @ seen(1, 40))
check("without a viewpoint all contents of the world are one and the same state", np.linalg.matrix_rank(seen(1, 40)) == 1 and np.allclose(overlap, 1))
ranks = {K: np.linalg.matrix_rank(seen(K, 40)) for K in (8, 32, 256)}
check("a viewpoint with K states can tell apart at most K contents", ranks == {8: 8, 32: 32, 256: 40}, ", ".join(f"{K}: {r}" for K, r in ranks.items()))
blur = []
for K in (64, 256, 1024):
    gram = seen(K, 400)
    gram = (gram.T @ gram)**2
    blur.append(K * (gram.sum() - 400) / (400 * 399))
check("different contents still overlap with probability 1 / K", all(abs(b - 1) < 0.05 for b in blur), ", ".join(f"{b:.3f}/K" for b in blur))


def born(K, p, runs=20000):
    """Chance of the first outcome as the viewpoint finds it, for two outcomes with quantum chances p and 1 - p."""
    first = p * rng.chisquare(K, size=runs) / K
    second = (1 - p) * rng.chisquare(K, size=runs) / K
    return np.std(first / (first + second)), abs(np.mean(first / (first + second)) - p)


spread = {(K, p): born(K, p) for K in (100, 1000, 10000) for p in (0.5, 0.2)}
rule = lambda K, p: 2 * p * (1 - p) / math.sqrt(K)
check("it finds the usual quantum chances, blurred by 2 p (1 - p) / sqrt(K)", all(abs(s / rule(*key) - 1) < 0.03 and bias < 4 * s / math.sqrt(20000) + 1 / key[0] for key, (s, bias) in spread.items()),
      ", ".join(f"{s:.4f}" for s, _ in spread.values()))
bits = math.log2((2 * 0.25 / 0.01)**2)
check("a world sharp to one per cent needs a viewpoint of about eleven yes-no records", 11 < bits < 12, f"{bits:.1f}")

# ---------------------------------------------------------------- C
print("\nC. One state, and yet a history")
steps, records = 3, 3
hadamard, flip = np.array([[1, 1], [1, -1]]) / math.sqrt(2), np.array([[0, 1], [1, 0]])


def on(gates):
    """Operator on particle x records; gates: position -> matrix."""
    out = np.eye(1)
    for i in range(1 + records):
        out = np.kron(out, gates.get(i, np.eye(2)))
    return out


up, down = np.diag([1.0, 0.0]), np.diag([0.0, 1.0])
moves = [(on({0: up}) + on({0: down, r + 1: flip})) @ on({0: hadamard}) for r in range(steps)]
size = 2**(1 + records)
hand = lambda a, b_: np.outer(np.eye(steps + 1)[a], np.eye(steps + 1)[b_])
start = np.eye(size)[0]
rule_of_world = np.kron(hand(0, 0), np.eye(size) - np.outer(start, start))
for t, U in enumerate(moves):
    rule_of_world += 0.5 * (np.kron(hand(t, t) + hand(t + 1, t + 1), np.eye(size)) - np.kron(hand(t + 1, t), U) - np.kron(hand(t, t + 1), U.T))
levels, vectors = np.linalg.eigh(rule_of_world)
check("the rule of this toy world allows exactly one state", np.allclose(rule_of_world, rule_of_world.T) and abs(levels[0]) < 1e-12 and levels[1] > 0.01, f"next level {levels[1]:.3f}")
whole = vectors[:, 0].reshape(steps + 1, size)
patterns, first_record = [], []
for t in range(steps + 1):
    now = whole[t] / np.linalg.norm(whole[t])
    chance = (now.reshape(2, -1)**2).sum(axis=0)
    patterns.append((int(np.sum(chance > 1e-12)), float(chance.max())))
    first_record.append(float(chance.reshape(2, -1).sum(axis=1)[1]))
check("read by its inner clock, it holds 1, 2, 4, 8 equally likely records: open choices", all(n == 2**t and abs(p * 2**t - 1) < 1e-9 for t, (n, p) in enumerate(patterns)), str([n for n, _ in patterns]))
keeper = on({1: down})
check("a record once made is never changed", first_record[0] < 1e-12 and all(abs(x - 0.5) < 1e-12 for x in first_record[1:]) and all(np.allclose(keeper @ U, U @ keeper) for U in moves[1:]) and not np.allclose(keeper @ moves[0], moves[0] @ keeper))

# ---------------------------------------------------------------- D
print("\nD. Lambda > 0")
ell = 2.99792458e8 / (67.4e3 / 3.0857e22 * math.sqrt(0.685))
S_now = math.pi * (ell / 1.616255e-35)**2
check("our horizon has room for about 10^122 choices at most", 1e122 < S_now / math.log(2) < 1e123, f"{S_now / math.log(2):.1e}")


def horizons(M):
    """Black hole and cosmic horizon for mass M, with de Sitter radius 1."""
    r = np.roots([-1, 0, 1, -2 * M])
    r = np.sort(r.real[(r.real > 0) & (abs(r.imag) < 1e-6)])
    return r[0], r[-1]


rate = [(math.pi * (1 - horizons(M)[1]**2)) / (2 * math.pi * M) for M in (1e-3, 1e-4)]
check("a viewpoint with energy E makes the horizon smaller by E / T", abs(rate[1] - 1) < 1e-3 and abs(rate[0] - 1) < 1e-2, f"{rate[0]:.4f}, {rate[1]:.5f}")
masses = np.linspace(1e-4, (1 - 1e-9) / math.sqrt(27), 400)
total = [sum(r * r for r in horizons(M)) for M in masses]
check("empty space has the most entropy; a hole, however large, holds at most one third of it", all(b < a for a, b in zip(total, total[1:])) and total[0] < 1 and abs(horizons(masses[-1])[0]**2 - 1 / 3) < 1e-4,
      f"{horizons(masses[-1])[0]**2:.4f}")
trace = []
for dim in range(2, 9):
    j = (dim - 1) / 2
    m = np.arange(j, -j - 1, -1)
    raising = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    turn, push1, push2 = -1j * np.diag(m), (raising + raising.T) / 2, (raising - raising.T) / 2j
    bracket = lambda a, b_: a @ b_ - b_ @ a
    fits = np.allclose(bracket(push1, push2), -turn) and np.allclose(bracket(turn, push1), push2) and np.allclose(bracket(turn, push2), -push1)
    trace.append(fits and abs(np.trace(push2 @ push2) + np.trace(turn @ turn)) < 1e-9 and np.trace(turn @ turn).real < 0)
check("finitely many states: rotations and pushes cannot both keep probabilities, so exact symmetry of this space is impossible", all(trace), "dimensions 2 to 8, and by a trace identity in all")

# ---------------------------------------------------------------- E
print("\nE. The sharpened C-short and turn 41")
g = np.diag([-1.0, 1, 1, 1])


def null():
    n = rng.normal(size=3)
    return np.concatenate([[1.0], n / np.linalg.norm(n)])


worst, rows = [], []
for _ in range(20):
    p = rng.normal(size=4)
    for _ in range(12):
        k = null()
        other = p - (p @ g @ p) / (2 * p @ g @ k) * k        # the second light-like direction of the cut
        across = np.linalg.svd(np.array([k @ g, other @ g]))[2][2:]
        worst.append(max(abs(other @ g @ other), np.abs(across @ g @ p).max()) / (1 + other @ other))
        rows.append(np.outer(k, k)[np.triu_indices(4)] * np.where(np.equal(*np.triu_indices(4)), 1, 2))
    if len(rows) == 12:
        single = np.array(rows)
check("for every wave and almost every light direction there is a flat cut along which the wave is constant", max(worst) < 1e-9)
left = np.linalg.svd(single)[2][-1]
sing = np.linalg.svd(single)[1]
matrix = np.zeros((4, 4))
matrix[np.triu_indices(4)] = left
check("so flat cuts alone fix R_ab - 8 pi G T_ab up to a multiple of the metric: Einstein's equation, first order", sing[8] > 1e-3 and sing[9] < 1e-12 and np.allclose(matrix / matrix[1, 1], g), f"{int(np.sum(sing > 1e-9))} of 10 components")
energy = 2 * math.pi * np.arange(400) * 0.05                 # one vibration behind a cut, generator in units of 1
weight = np.exp(-energy) / np.exp(-energy).sum()
entropy = lambda q: -np.sum(q[q > 0] * np.log(q[q > 0]))
gain = []
for _ in range(3000):
    q = weight * np.exp(rng.normal(size=400) * rng.uniform(0, 3))
    q /= q.sum()
    gain.append((entropy(q) - entropy(weight)) - (q - weight) @ energy)
check("entropy behind a cut never grows without its price in energy", max(gain) < 0)


def warm(scale):
    q = np.exp(-energy * scale)
    return q / q.sum()


cheapest = brentq(lambda x: entropy(warm(x)) - entropy(weight) - math.log(2), 0.1, 1)
price = (warm(cheapest) - weight) @ energy
check("so a Bell pair across a cut (entropy ln 2) cannot be had for zero energy", price > math.log(2), f"one vibration: {price:.2f}, never below {math.log(2):.2f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
