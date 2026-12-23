"""Turn 59 (Opus). How exact is exact relativity, now that the two sides of a cut are only nearly independent?

Two cuts, the second moved by b along a light ray. Each side alone obeys: a larger region tells two states apart at least as well.
Adding both sides gives   2 pi b (H - v P) >= -(mismatch between the entropies of the two sides) - (blur).
With exact independence the mismatch is zero. Here we ask how large it can be, and what that allows.

A. The two-cut inequality, with and without shared properties, on small quantum systems.
B. From the inequality to the speed: how much can a top speed differ?
C. Gravity between the sides: a delay, not another speed. In which dimensions?
D. What does it mean for kill switch 3 and for energy-dependent speeds?
E. Audit of turn 58.

Run: python -B -X utf8 -W error verification/probes_opus/t059_how_exact.py
"""
import itertools
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize, minimize_scalar

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(59)
planck = 1.616e-35                                            # m
planck_energy = 1.221e28                                      # eV
horizon = 1.6e26                                              # m, final radius
blur = 1.1 * planck                                           # turn 39

# ---------------------------------------------------------------- A
print("A. Two cuts")


def reduced(psi, keep, grain=0.0):
    """Density matrix of the kept factors of a pure state. `grain` mixes in a little noise: small systems need it, as a pure state
    of finitely many levels cannot be full rank on both sides. Noise and leaving out factors commute, so every inequality survives."""
    rest = [i for i in range(psi.ndim) if i not in keep]
    m = np.transpose(psi, list(keep) + rest).reshape(math.prod(psi.shape[i] for i in keep), -1)
    rho = m @ m.conj().T
    return (1 - grain) * rho + grain * np.eye(len(rho)) / len(rho)


def log_of(rho):
    w, u = np.linalg.eigh(rho)
    return u @ np.diag(np.log(np.maximum(w, 1e-300))) @ u.conj().T


def entropy(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-14]
    return float(-(w * np.log(w)).sum())


def cut(psi, vacuum, right, left):
    """Generator (right minus left), entropy mismatch, and how well each side tells psi from the vacuum."""
    out = []
    for side in (right, left):
        r, s = reduced(psi, side, 1e-3), reduced(vacuum, side, 1e-3)
        weight = -np.trace((r - s) @ log_of(s)).real
        gain = entropy(r) - entropy(s)
        out.append((weight, gain, weight - gain))
    return out[0][0] - out[1][0], out[0][1] - out[1][1], out[0][2], out[1][2]


def pure(shape):
    psi = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return psi / np.linalg.norm(psi)


# factors: 0 left, 1 between the cuts, 2 right, 3 shared by both sides
def two_cuts(psi, vacuum, shared):
    q = [3] if shared else []
    return cut(psi, vacuum, [1, 2] + q, [0] + q), cut(psi, vacuum, [2] + q, [0, 1] + q)


worst, honest, slack = math.inf, True, 0
for _ in range(300):
    first, second = two_cuts(pure((3, 2, 3, 1)), pure((3, 2, 3, 1)), False)
    honest &= first[2] >= second[2] - 1e-9 and second[3] >= first[3] - 1e-9
    worst = min(worst, first[0] - second[0])
    slack = max(slack, abs(first[1]), abs(second[1]))
check("each side alone: the larger region tells two states apart at least as well", honest)
check("independent sides: the entropies agree, and moving the cut never raises the generator", worst > 0 and slack < 0.02, f"300 random pairs, smallest drop {worst:.2f}, mismatch below {slack:.3f} from the added noise")

sample = pure((3, 2, 3, 1))
fine = reduced(sample, [0, 1], 1e-3)
check("every side has total chance one, and leaving out a part and adding noise can be swapped",
      abs(np.trace(fine) - 1) < 1e-12 and np.abs(np.trace(fine.reshape(3, 2, 3, 2), axis1=1, axis2=3) - reduced(sample, [0], 1e-3)).max() < 1e-12)

size, shape = 2, (2, 2, 2, 2)


def unpack(x):
    x = x.reshape((4,) + shape)
    psi, vacuum = x[0] + 1j * x[1], x[2] + 1j * x[3]
    return two_cuts(psi / np.linalg.norm(psi), vacuum / np.linalg.norm(vacuum), True)


def score(x):
    first, second = unpack(x)
    return first[0] - second[0]


runs = [minimize(score, rng.normal(size=4 * math.prod(shape)), method="L-BFGS-B", options={"maxiter": 150, "maxfun": 40000}) for _ in range(4)]
lowest = min(runs, key=lambda r: r.fun)
first, second = unpack(lowest.x)
check("a qubit shared by both sides: now the generator can rise", lowest.fun < -0.05, f"by up to {-lowest.fun:.2f}")
least = min(a[1] - b[1] for a, b in (two_cuts(pure(shape), pure(shape), True) for _ in range(300)))
bell = np.zeros(shape)
for m in range(2):
    bell[0, m, 0, m] = 1 / math.sqrt(2)
free = np.zeros(shape)
free[0, 0, 0, 0] = 1
extreme = two_cuts(bell, free, True)
check("but by no more than the entropy mismatch, and that is at most 2 ln(size of the shared part). The limit is reached",
      lowest.fun >= first[1] - second[1] - 1e-6 and least > -2 * math.log(size) - 0.02 and abs(extreme[0][1] - extreme[1][1] + 2 * math.log(size)) < 0.03, f"limit {2 * math.log(size):.2f}")


def by_charge(parts, chances, label_right, label_left):
    """Pure state in every charge sector. Entropies of the two sides, with or without access to the charge."""
    out = []
    for keep, label in (([1], label_right), ([0], label_left)):
        blocks = [p * reduced(s, keep) for p, s in zip(chances, parts)]
        out.append(sum(entropy_raw(b) for b in blocks) if label else entropy_raw(sum(blocks)))
    return out


def entropy_raw(m):
    w = np.linalg.eigvalsh(m)
    w = w[w > 1e-14]
    return float(-(w * np.log(w)).sum())


both, one = [], []
for _ in range(200):
    chances = rng.dirichlet(np.ones(5))
    parts = [pure((6, 6)) for _ in range(5)]
    s = by_charge(parts, chances, True, True)
    both.append(abs(s[0] - s[1]))
    s = by_charge(parts, chances, True, False)
    one.append((s[0] - s[1]) / -(chances * np.log(chances)).sum())
check("a total charge that both sides can read costs nothing: the two entropies agree exactly", max(both) < 1e-12)
check("if only one side can read it, they differ by at most the uncertainty of the charge", 0.01 < max(one) <= 1 and min(one) >= 0, f"up to {max(one):.0%} of it")

# ---------------------------------------------------------------- B
print("\nB. How much can a top speed differ?")


def allowed(b, energy=None, curvature=math.inf):
    """Largest relative speed difference that the argument still allows in a region of size b (metres). Energy in Planck units."""
    x = b / planck

    def total(e):
        shared = 2 * 7 * math.log(max(e * x, math.e)) / (2 * math.pi * e * x)       # energy, momentum, spin: 7 numbers, each with about E b values
        delay = 4 * e * math.log(x) / x                                               # gravity of the test beam itself
        return 3 * blur / b + shared + delay + (b / curvature)**2

    if energy is not None:
        return total(energy)
    return total(math.exp(minimize_scalar(lambda y: total(math.exp(y)), bounds=(-20, 20), method="bounded", options={"xatol": 1e-10}).x))


def best_beam(b):
    return math.exp(minimize_scalar(lambda y: allowed(b, math.exp(y)), bounds=(-20, 20), method="bounded", options={"xatol": 1e-10}).x)


rule = lambda b: (3 * blur + 4 * math.sqrt(7 / math.pi) * planck * math.log(b / planck)) / b
rooms = {"atom": 1e-10, "metre": 1.0, "Earth": 1.3e7, "horizon": horizon}
table = {k: allowed(b) for k, b in rooms.items()}
check("the best test beam has about three quarters of a Planck energy in total, whatever the size of the region", all(0.7 < best_beam(b) < 0.8 for b in rooms.values()), ", ".join(f"{best_beam(b):.2f}" for b in rooms.values()))
check("then: difference < (3 blurs + 6 Planck lengths x ln(b / Planck length)) / b", all(abs(table[k] / rule(b) - 1) < 0.02 for k, b in rooms.items()), ", ".join(f"{k} {v:.0e}" for k, v in table.items()))
check("a smaller beam does not help, a larger one neither", allowed(1.0, 1e-3) > 100 * table["metre"] and allowed(1.0, 1e3) > 100 * table["metre"])
overlap = lambda x: math.exp(-math.pi * x * x / 2) * math.pi * x * x
check("leftover overlap of the two sides: irrelevant beyond 3 Planck lengths, even with 1 / sqrt(N) instead of 1 / N", all(overlap(x) < 0.02 * 3 * 1.1 / x for x in np.linspace(3, 60, 200)), f"at 3 Planck lengths {overlap(3):.0e}")

# massless particles: E(p) >= v p, slope <= v, E(0) = 0
p = np.linspace(0, 1, 2001)
laws = {"straight": p, "slower when fast": p - 0.1 * p**3, "faster when fast": p + 0.1 * p**3, "dip": p - 0.05 * np.sin(3 * p)**2}
fits = {k: bool((e >= p - 1e-12).all() and (np.diff(e) <= np.diff(p) + 1e-12).all()) for k, e in laws.items()}
check("massless: 'energy at least v p' and 'never faster than v' leave only energy = v p", fits == {"straight": True, "slower when fast": False, "faster when fast": False, "dip": False})
massive = {"relativistic": np.sqrt(0.3**2 + p**2), "other": 0.3 + p - 0.29 * p / (p + 0.3)}
check("with a mass they leave more: this step does need Borchers' theorem", all((e >= p).all() and (np.diff(e) <= np.diff(p) + 1e-12).all() for e in massive.values()) and max(abs(massive["relativistic"] - massive["other"])) > 0.03)

# ---------------------------------------------------------------- C
print("\nC. Gravity between the two sides")


def delay(b, d, near=1.0):
    """Delay by a mass that is passed at distance `near`, on a path of length b, in d space dimensions."""
    return 2 * quad(lambda y: math.exp(y) * (math.exp(2 * y) + near**2)**(-(d - 2) / 2), -20, math.log(b / 2), limit=400)[0]


rates = {d: [delay(b, d) / b for b in (1e2, 1e4, 1e6)] for d in (2, 3, 4, 5)}
check("three or more space dimensions: the delay per distance dies out", all(rates[d][2] < 1e-4 * 0.35 for d in (3, 4, 5)), ", ".join(f"d = {d}: {rates[d][2]:.0e}" for d in (3, 4, 5)))
check("d = 3 is the border case: the delay itself still grows, but only like a logarithm", abs(delay(1e6, 3) - delay(1e4, 3) - 2 * math.log(100)) < 1e-3 and abs(delay(1e6, 4) - delay(1e4, 4)) < 1e-3)
check("two space dimensions: it does not die out", abs(rates[2][2] - rates[2][0]) < 1e-6 and rates[2][2] > 0.9)

mass = lambda a, b: a[0] * b[0] - a[1] * b[1]                 # invariant product of two momenta (E, p)
boost = lambda a, y: (math.cosh(y) * a[0] + math.sinh(y) * a[1], math.sinh(y) * a[0] + math.cosh(y) * a[1])
light = lambda e: (e, e)
heavy = (5.0, 0.0)


def shift(phase, e):
    """How far the arrival of a light pulse moves: derivative of the phase by its energy."""
    return (phase(light(e * 1.0001), heavy) - phase(light(e * 0.9999), heavy)) / (0.0002 * e)


frame = lambda a, b: a[0]**2 * b[0]                           # a phase that knows a preferred frame
check("the phase of gravitational scattering is the same in every frame", abs(mass(boost(light(2.0), 1.3), boost(heavy, 1.3)) - mass(light(2.0), heavy)) < 1e-9)
check("it delays light of every energy equally. A phase with a preferred frame does not", abs(shift(mass, 1.0) - shift(mass, 50.0)) < 1e-6 and abs(shift(frame, 1.0) / shift(frame, 50.0) - 0.02) < 1e-6)

# ---------------------------------------------------------------- D
print("\nD. What it means")
kill = 4e-23
need = brentq(lambda y: math.log(allowed(math.exp(y)) / kill), math.log(1e-14), math.log(1.0))
need = math.exp(need)
check("kill switch 3 (4e-23) already follows if the premises hold in regions the size of a small molecule", 1e-10 < need < 2e-10, f"{need:.1e} m")
# m, radius of curvature at the surface of the Earth
curved = math.sqrt(2.998e8**2 * 6.371e6**3 / (6.674e-11 * 5.972e24))
earth = min((allowed(b, curvature=curved), b) for b in np.geomspace(1e-8, 1e4, 200))
space = min((allowed(b, curvature=horizon), b) for b in np.geomspace(1e-2, 1e20, 400))
check("even if all curvature counts as an error: far below 4e-23", abs(curved / 2.4e11 - 1) < 0.02 and earth[0] < kill / 1e5 and space[0] < 1e-37, f"on Earth {earth[0]:.0e} at {earth[1] * 1000:.1f} mm, in empty space {space[0]:.0e}")
tev = 1e12
quadratic = (tev / planck_energy)**2
path = 2e25                                                   # m, a gamma-ray burst at about two billion light years
check("speeds that change with energy at the Planck scale are excluded, linear and quadratic", quadratic > 1e20 * allowed(path) and tev / planck_energy > quadratic, f"quadratic at 1 TeV: {quadratic:.0e}, allowed: {allowed(path):.0e}")
check("a speed difference that nobody could ever notice in our world is below 1e-57", 1e-60 < table["horizon"] < 1e-57, f"{table['horizon']:.0e}")

# ---------------------------------------------------------------- E
print("\nE. Audit of turn 58")
I2, X, Y, Z = np.eye(2), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)
bits = [(0, 0), (1, 0), (1, 1), (0, 1)]
paulis = [I2, X, Y, Z]


def three(u):
    out = np.eye(3, dtype=complex)
    out[:2, :2] = u
    return out


def lift(ops):
    out = np.eye(1)
    for o in ops:
        out = np.kron(out, o)
    return out


def chain(friend, leak, twirl):
    """A, B qubits; two friends with a third level each. Returns <X_A X_B> after recording and undoing."""
    psi = np.kron(np.array([1, 0, 0, 1]) / math.sqrt(2), np.kron(friend, friend))
    rho = np.outer(psi, psi).astype(complex)
    proj = lambda k: np.diag([1.0 * (k == 0), 1.0 * (k == 1)])
    proj3 = lambda k: np.diag([1.0 * (k != 1), 1.0 * (k == 1), 0]) if k else np.diag([1.0, 0, 1.0])
    gates = {1: lift([proj(0), I2, np.eye(3), np.eye(3)]) + lift([proj(1), I2, three(X), np.eye(3)]),
             2: lift([I2, I2, proj3(0), np.eye(3)]) + lift([I2, I2, proj3(1), three(X)])}
    k0, k1 = np.diag([1, math.sqrt(1 - leak), 1]), np.zeros((3, 3))
    k1[2, 1] = math.sqrt(leak)
    for g in (1, 2, 2, 1):
        kraus = [lift([I2, I2, k, np.eye(3)]) if g == 1 else lift([I2, I2, a, b]) for k in (k0, k1) for a, b in ([(k, None)] if g == 1 else [(k, k0), (k, k1)])]
        total = 0
        words = list(itertools.product(range(4), repeat=2)) if twirl else [(0, 0)]
        for i, j in words:
            (xc, zc), (xt, zt) = bits[i], bits[j]
            after = bits.index((xc, zc ^ zt)), bits.index((xt ^ xc, zt))
            put = (lambda a, b: lift([paulis[a], I2, three(paulis[b]), np.eye(3)])) if g == 1 else (lambda a, b: lift([I2, I2, three(paulis[a]), three(paulis[b])]))
            whole = [put(*after) @ k @ gates[g] @ put(i, j) for k in kraus]
            total = total + sum(w @ rho @ w.conj().T for w in whole)
        rho = total / len(words)
    assert abs(np.trace(rho) - 1) < 1e-10
    return np.trace(rho @ lift([X, X, np.eye(3), np.eye(3)])).real


zero, plus = np.array([1, 0, 0]), np.array([1, 1, 0]) / math.sqrt(2)
check("the simulated random flips change nothing when the gates are perfect", all(abs(chain(f, 0.0, True) - 1) < 1e-12 for f in (zero, plus)))
pairs = {t: (chain(zero, 0.1, t), chain(plus, 0.1, t)) for t in (False, True)}
check("leakage with a chain of two friends: without random flips run and control differ, with them they agree", abs(pairs[False][0] / pairs[False][1] - 1) > 0.02 and abs(pairs[True][0] - pairs[True][1]) < 1e-12,
      f"{pairs[False][0]:.3f} / {pairs[False][1]:.3f} and {pairs[True][0]:.3f} / {pairs[True][1]:.3f}")


def chsh(n, per_gate, pair_gate, reading=0.005):
    r = (1 - 2 * reading)**2 * per_gate**pair_gate
    return 2 * math.hypot(r * per_gate**n, r * per_gate**(2 * n))


theirs, mine = chsh(17, 1 - 16 / 15 * 0.003, 0), chsh(17, 1 - 4 / 3 * 0.003, 1)
scatter = 2 * math.sqrt(2 / 1e5)
check("the table of turn 58 is too optimistic: 99.7 % fidelity means a loss of 0.4 % per gate, not 0.32 %", abs(theirs - 2.556) < 1e-3 and theirs - mine > 5 * scatter, f"17 qubits: S = {theirs:.3f} should be {mine:.3f}, scatter below {scatter:.3f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
