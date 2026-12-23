"""Turn 77 (Opus). Do facts (Law 0) and spacetime (C1, C2, C3, V1 to V3) imply each other? No, in both directions.

A. A world with facts, but without gravity and without an exact light cone. No finite price of area can be right there.
B. The same laws, the state at rest: everything that is said about laws still holds, and nothing is ever settled.
C. What Law 0 does demand: a start away from equilibrium, by at least one bit for every further copy of a fact.
D. A hot, even start is at equilibrium without gravity, and far from it with gravity.
E. Two times: excluded by Law 0, but also by the spacetime strand alone.
F. Bookkeeping.

Run: python -B -X utf8 -W error verification/probes_opus/t077_two_strands.py
"""
import itertools
import math

import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(77)

# ---------------------------------------------------------------- A
print("A. Facts without spacetime: a choice, and a crystal of coupled oscillators around it")
SIZE, GAP = 401, 0.3
spring = (2 + GAP**2) * np.eye(SIZE) - np.eye(SIZE, k=1) - np.eye(SIZE, k=-1)
squares, modes = np.linalg.eigh(spring)
freq = np.sqrt(squares)
place, speed = (modes / (2 * freq)) @ modes.T, (modes * freq / 2) @ modes.T    # quantum blur of positions and momenta at rest
MIDDLE = SIZE // 2
near = lambda side: np.arange(MIDDLE + side * 60, MIDDLE + side * 100, side)
left, right = near(-1), near(1)


def wave(t, kick):
    """The choice pushes the middle oscillator one way or the other. Mean positions and momenta afterwards."""
    return kick * modes @ (np.sin(freq * t) / freq * modes[MIDDLE]), kick * modes @ (np.cos(freq * t) * modes[MIDDLE])


def signal(window, t, kick):
    """Distance between the two outcomes as seen by a reader in this window, in units of the blur there."""
    x, v = wave(t, 2 * kick)
    block = np.ix_(window, window)
    return math.sqrt(x[window] @ np.linalg.solve(place[block], x[window]) + v[window] @ np.linalg.solve(speed[block], v[window]))


check("the blur is that of the crystal at rest: it does not change in time, and no state has less", np.allclose(spring @ place, speed) and np.allclose(place @ speed, np.eye(SIZE) / 4))
KICK = 6.0
times = np.arange(0, 121, 10)
seen = {name: [signal(w, t, KICK) for t in times] for name, w in (("left", left), ("right", right))}
settled = {name: next(t for t, s in zip(times, values) if s > 5) for name, values in seen.items()}
check("two readers, far from the choice and from each other, see the result well above their own blur after finite time", seen["left"][0] < 1e-6 and settled["left"] == settled["right"] < 120, f"after {settled['left']} units, {max(seen['left']):.0f} times the blur")
velocity = lambda k: np.sin(k) / np.sqrt(GAP**2 + 2 - 2 * np.cos(k))
ks = np.linspace(0.01, 3.1, 400)
ahead = abs(wave(20.0, 1.0)[0][MIDDLE + 24])
check("there is no exact light cone: waves of different length run at different speeds, and a little arrives early", np.ptp(velocity(ks)) > 0.5 and 1e-12 < ahead < 1e-2 and np.max(velocity(ks)) * 20 < 24, f"speeds {velocity(ks).min():.2f} to {velocity(ks).max():.2f}, early part {ahead:.0e}")
pairs = lambda r: 4 / 3 * math.pi * r**3 * math.log(2)                         # one Bell pair per unit volume between a ball and a thin shell around it
smallest = {eta: next((r for r in range(1, 100_000) if pairs(r) > eta * 4 * math.pi * (r + 1) ** 2), math.inf) for eta in (1, 10, 100, 1000)}
check("no finite price of area can satisfy C2 there: for every price some ball holds more entropy than the edge around it may cost", all(smallest[a] < smallest[b] for a, b in itertools.pairwise(smallest)), ", ".join(f"{eta}: radius {r}" for eta, r in smallest.items()))

# ---------------------------------------------------------------- B
print("\nB. The same laws, two states")
QUBITS = 8
Z = np.diag([1.0, -1.0])
X = np.array([[0, 1.0], [1.0, 0]])
Y = np.array([[0, -1j], [1j, 0]])


def on(op, *sites):
    out = np.eye(1)
    for k in range(QUBITS):
        out = np.kron(out, op[sites.index(k)] if k in sites else np.eye(2))
    return out


def reduced(rho, keep):
    keep = sorted(keep)
    t = rho.reshape((2,) * (2 * QUBITS))
    rest = [k for k in range(QUBITS) if k not in keep]
    t = np.transpose(t, keep + rest + [QUBITS + k for k in keep] + [QUBITS + k for k in rest])
    d, e = 2 ** len(keep), 2 ** len(rest)
    return np.einsum("ajbj->ab", t.reshape(d, e, d, e))


def entropy(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-14]
    return float(-np.sum(w * np.log(w)))


H = sum(rng.normal() * on([a, a], k, k + 1) for k in range(QUBITS - 1) for a in (X, Y, Z)) + sum(rng.normal() * on([a], k) for k in range(QUBITS) for a in (X, Z))
levels, states = np.linalg.eigh(H)
move = lambda t: (states * np.exp(-1j * levels * t)) @ states.conj().T
lowest = np.outer(states[:, 0], states[:, 0].conj())
warm = (states * (np.exp(-levels) / np.sum(np.exp(-levels)))) @ states.conj().T
lively = np.zeros((2**QUBITS,) * 2, dtype=complex)
lively[0, 0] = 1
drift = lambda rho: max(np.max(np.abs(reduced(move(t) @ rho @ move(t).conj().T, [k, k + 1]) - reduced(rho, [k, k + 1]))) for t in (0.7, 3.0, 11.0) for k in range(QUBITS - 1))
check("in the lowest state, and in any equilibrium, nothing that anyone can see ever changes", max(drift(lowest), drift(warm)) < 1e-10, f"{max(drift(lowest), drift(warm)):.0e}")
check("the same laws with another state do let things happen", drift(lively) > 0.1, f"{drift(lively):.2f}")

# ---------------------------------------------------------------- C
print("\nC. What Law 0 does demand")
energy = sum(on([(np.eye(2) - Z) / 2], k) for k in range(QUBITS))              # exchange of energy is allowed, its total is kept
blocks = [np.flatnonzero(np.isclose(np.diag(energy), e)) for e in range(QUBITS + 1)]


def shuffle():
    u = np.zeros((2**QUBITS,) * 2, dtype=complex)
    for b in blocks:
        q, r = np.linalg.qr(rng.normal(size=(len(b),) * 2) + 1j * rng.normal(size=(len(b),) * 2))
        u[np.ix_(b, b)] = q * (np.diag(r) / np.abs(np.diag(r)))
    return u


def distance(rho, beta):
    """Relative entropy to equilibrium: how far the state is from the one in which nothing happens."""
    log_z = QUBITS * math.log(1 + math.exp(-beta))
    return -entropy(rho) + beta * np.trace(rho @ energy).real + log_z


groups = [[0, 1], [2, 3], [4, 5, 6]]
shared = lambda rho: sum(entropy(reduced(rho, g)) for g in groups) - entropy(reduced(rho, sum(groups, [])))
margins, constant, at_rest = [], [], []
for _ in range(25):
    beta, purity = rng.uniform(0.2, 2), rng.uniform(0, 1)
    vector = rng.normal(size=2**QUBITS) + 1j * rng.normal(size=2**QUBITS)
    vector /= np.linalg.norm(vector)
    equilibrium = np.diag(np.exp(-beta * np.diag(energy)) / (1 + math.exp(-beta)) ** QUBITS).astype(complex)
    start = purity * np.outer(vector, vector.conj()) + (1 - purity) * equilibrium
    at_rest.append(abs(distance(equilibrium, beta)))
    u = shuffle()
    later = u @ start @ u.conj().T
    constant.append(abs(distance(later, beta) - distance(start, beta)))
    margins.append(distance(start, beta) - shared(later))
check("the distance from equilibrium is zero at equilibrium, never changes, and limits what far-apart places can have in common", max(at_rest + constant) < 1e-9 and min(margins) > -1e-9, f"smallest margin {min(margins):.3f}")
copies, used = {}, {}
for m in range(1, QUBITS):                                                     # one choice, m blank records, copied by reversible steps, energies equal
    state = np.zeros(2**QUBITS)
    chosen = sum(1 << (QUBITS - 1 - k) for k in range(m + 1))
    state[0] = state[chosen] = math.sqrt(0.5)
    rho = 0.5 * np.outer(np.eye(2**QUBITS)[0], np.eye(2**QUBITS)[0]) + 0.5 * np.outer(np.eye(2**QUBITS)[chosen], np.eye(2**QUBITS)[chosen])
    total = sum(entropy(reduced(rho, [k])) for k in range(m + 1)) - entropy(reduced(rho, list(range(m + 1))))
    copies[m] = total / math.log(2)
    written = reduced(rho, list(range(m + 1)))                                  # the other places are at equilibrium
    used[m] = distance(np.kron(written, np.eye(2 ** (QUBITS - m - 1)) / 2 ** (QUBITS - m - 1)), 0) / math.log(2)
check("each further copy of a fact costs one blank bit, and the best way of copying needs no more", all(abs(v - m) < 1e-9 and abs(used[m] - m) < 1e-9 for m, v in copies.items()), ", ".join(f"{m}: {v:.0f}" for m, v in copies.items()))
wrong = lambda p: math.log(2) + p * math.log(p) + (1 - p) * math.log(1 - p)
check("records that are sometimes wrong cost less, but never nothing", 0 < wrong(0.4) < wrong(0.1) < wrong(0.001) < math.log(2))

# ---------------------------------------------------------------- D
print("\nD. A hot, even start")
CELLS = 256
x = np.arange(CELLS) / CELLS


def entropy_gain(waves, pull):
    """Entropy gained by an uneven gas in a box of length 1 (density, temperature and particle mass 1), once the energy that falling together frees has become heat."""
    small = 1e-3
    bump = small * np.cos(2 * np.pi * waves * x)
    dense = 1 + bump
    k = 2 * np.pi * np.fft.fftfreq(CELLS, 1 / CELLS)
    field = np.zeros(CELLS, dtype=complex)
    field[1:] = -4 * np.pi * pull * np.fft.fft(bump)[1:] / k[1:] ** 2
    freed = -0.5 * np.mean(bump * np.fft.ifft(field).real)
    return (-np.mean(dense * np.log(dense)) + freed) / small**2


check("without gravity the even gas is at equilibrium: every unevenness lowers the entropy", all(entropy_gain(n, 0.0) < 0 for n in range(1, 9)))
PULL = 40.0
turning = math.sqrt(4 * np.pi * PULL) / (2 * np.pi)
gains = [entropy_gain(n, PULL) for n in range(1, 9)]
check("with gravity it is not: unevenness beyond a certain length raises the entropy", all((g > 0) == (n < turning) for n, g in enumerate(gains, 1)) and gains[0] > 0 > gains[-1], f"turning point at {turning:.2f} waves per box (Jeans)")

# ---------------------------------------------------------------- E
print("\nE. Two times")


def light(times_, space, many=4000):
    t, s = rng.normal(size=(many, times_)), rng.normal(size=(many, space))
    return np.hstack([t / np.linalg.norm(t, axis=1, keepdims=True), s / np.linalg.norm(s, axis=1, keepdims=True)])


def most_energy(times_, space):
    """Largest energy (first component, at most 1) if the vacuum gives no work along any light direction that can be turned into the forward one."""
    k = light(times_, space)
    if times_ == 1:
        k = k * np.sign(k[:, :1])                                              # one time: forward and backward stay apart. A backward direction is a forward one, reversed
    best = linprog(-np.eye(times_ + space)[0], A_ub=-k, b_ub=np.zeros(len(k)), bounds=[(-1, 1)] * (times_ + space))
    return -best.fun


check("one time: matter may carry energy. Two times: forward can be turned into backward, so energy would be zero for everything", abs(most_energy(1, 3) - 1) < 1e-9 and abs(most_energy(2, 3)) < 1e-9)


def scalings(times_, space=1):
    """Every light direction off a cut must keep its direction under the flow of that side. How many such flows are there, and are forward and backward scaled oppositely?"""
    angles = np.linspace(0, 2 * np.pi, 12, endpoint=False) if times_ == 2 else np.array([0, np.pi])
    ks_ = [np.concatenate([[math.cos(a), math.sin(a)][:times_], [1.0]]) for a in angles]
    n = times_ + space
    rows = []
    for k in ks_:                                                              # A k parallel to k
        for a, b in itertools.combinations(range(n), 2):
            row = np.zeros((n, n))
            row[a] += k[b] * k
            row[b] -= k[a] * k
            rows.append(row.reshape(-1))
    _, s, basis = np.linalg.svd(np.array(rows))
    return basis[np.sum(s > 1e-9):].reshape(-1, n, n)


one, two = scalings(1), scalings(2)
check("two times: the flow of a side can only scale all directions alike, so no side has a boost", len(one) == 2 and len(two) == 1 and np.allclose(two[0], two[0][0, 0] * np.eye(3)))

# ---------------------------------------------------------------- F
print("\nF. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "C3", "V1", "V2", "V3"]
main = {
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["L0", "V1"], "Agda"),
    5: (["Q", "C1", "C3", "V1", "V2", "V3", "weak", "vac"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([11, "V3", "short", "parts"], "theorem"), 10: ([5, 8, "V1", "vac"], "paper"), 11: ([10, "V1", "V3"], "paper"),
    12: ([7, 8], "estimate"), 13: ([11, 12, "C1", "V3", "short", "parts"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"), 20: ([13, "V3", "alpha"], "estimate"),
}
second = dict(main)
second[5] = (["Q", "C1", "C2", "V1", "V2", "V3", "weak", "vac", "room", "two", "cheap"], "paper")
second[7] = ([5, 6], "paper")
second[10] = ([5, 7, 8, "V1", "vac", "parts", "lift"], "paper")
second[4] = ([6, "V1", "mass"], "paper")


def roots(k, table, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in table else set().union(*(roots(q, table, seen + (k,)) for q in table[k][0]))


routes = [{k: roots(k, table) for k in table} for table in (main, second)]
falls = lambda *gone: [k for k in main if all(set(gone) & r[k] for r in routes)]
for name in premises:
    print(f"      without {name:2s}: {len(falls(name)):2d} of {len(main)} fall: {', '.join(map(str, falls(name)))}")
check("without Law 0 only four steps fall now: 2, 3, 14 and 19", falls("L0") == [2, 3, 14, 19])
spacetime = {"C1", "C2", "C3", "V1", "V2", "V3"}
mixed = [k for k in main if all("L0" in r[k] and spacetime & r[k] for r in routes)]
check("only two steps need both strands: 14 (at most four dimensions) and 19 (closed world)", mixed == [14, 19])

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
