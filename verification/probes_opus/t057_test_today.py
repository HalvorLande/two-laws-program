"""Turn 57 (Opus). A test one can do now: a friend made of qubits.

Pair A-B. The friend (n qubits) copies A by a chain of CNOT gates. Optional: a leak qubit E that learns the result partly.
  Reading: ask the friend (Z).   Undoing: run the chain backwards, then measure A (X).   B is measured along x or z.
  S = 2 sqrt(z^2 + x^2), z = <Z_friend Z_B>, x = <X_A X_B> after undoing, D = <Z_friend M_E>.
  Rule: (S / 2)^2 + D^2 <= 2.

Control: "the friend looks away". The same gates, but the friend's qubits start in |+> instead of |0>. Then CNOT writes nothing.

A. The circuit gives the whole curve.
B. The control loses exactly as much to noise as the real run, for every noise made of random flips, and for any noise at all in the
   waiting time if random flips are put around it. So a difference between the two cannot be noise.
C. What the control cannot do.
D. How accurate must a machine be, and how many repetitions are needed?

Run: python -B -X utf8 -W error verification/probes_opus/t057_test_today.py
"""
import itertools
import math

import numpy as np
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(57)
one, X, Y, Z = np.eye(2), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)
PAULI = [one, X, Y, Z]
CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], complex)
plus, zero = np.array([1, 1]) / math.sqrt(2), np.array([1, 0])


def act(op, qubits, rho, n):
    """op on the given qubits of an n-qubit density matrix."""
    k = len(qubits)
    op = np.asarray(op, complex).reshape((2,) * (2 * k))
    rho = rho.reshape((2,) * (2 * n))
    rho = np.moveaxis(np.tensordot(op, rho, (range(k, 2 * k), qubits)), range(k), qubits)
    right = [n + q for q in qubits]
    rho = np.moveaxis(np.tensordot(op.conj(), rho, (range(k, 2 * k), right)), range(k), right)
    return rho.reshape(2**n, 2**n)


def mean(ops, rho, n):
    """Expectation of a product of one-qubit operators, given as {qubit: operator}."""
    full = np.eye(1)
    for q in range(n):
        full = np.kron(full, ops.get(q, one))
    return np.trace(full @ rho).real


def noise_of(kind, qubits):
    """A list of Kraus operators on these qubits."""
    if kind is None:
        return None
    if kind == "flips":                                       # random Pauli errors, all strengths different, correlated within the gate
        w = rng.dirichlet(np.ones(4**len(qubits)) * 0.3) * 0.15
        ops = [math.sqrt(p) * (np.kron(PAULI[i], PAULI[j]) if len(qubits) == 2 else PAULI[i]) for p, (i, j) in zip(w, itertools.product(range(4), repeat=2))]
        ops[0] = math.sqrt(1 - w[1:].sum()) * np.eye(2**len(qubits))
        return ops
    return [np.sqrt(1 - 16 / 15 * kind + kind / 15) * np.eye(4)] + [math.sqrt(kind / 15) * np.kron(PAULI[i], PAULI[j]) for i, j in itertools.product(range(4), repeat=2) if i + j]


drift = []


def experiment(friends, looks=True, leak=1.0, gate_noise=None, waiting=None, undo=True, seed=0):
    """Qubits: 0 = A, 1 = B, 2.. = friend, last = E. Returns the density matrix before the measurements."""
    global rng
    rng = np.random.default_rng(seed)                         # the same noise for run and control
    n = friends + 3
    psi = np.zeros(4)
    psi[0] = psi[3] = 1 / math.sqrt(2)
    for _ in range(friends):
        psi = np.kron(psi, zero if looks else plus)
    psi = np.kron(psi, zero)
    rho = np.outer(psi, psi).astype(complex)

    def gate(op, qubits):
        nonlocal rho
        rho = act(op, qubits, rho, n)
        errors = noise_of(gate_noise, qubits)
        if errors:
            rho = sum(act(K, qubits, rho, n) for K in errors)

    chain = [0] + list(range(2, 2 + friends))
    links = list(zip(chain, chain[1:]))
    for link in links:
        gate(CNOT, link)
    if leak < 1:
        turn = np.array([[leak, -math.sqrt(1 - leak**2)], [math.sqrt(1 - leak**2), leak]])
        rho = act(np.kron(np.diag([1, 0]), one) + np.kron(np.diag([0, 1]), turn), (0, n - 1), rho, n)
    if waiting:
        rho = waiting(rho, chain, n)
    if undo:
        for link in reversed(links):
            gate(CNOT, link)
    drift.append(abs(np.trace(rho) - 1))
    return rho


def results(friends, **options):
    """z, x and D."""
    n, V = friends + 3, options.get("leak", 1.0)
    asked = experiment(friends, undo=False, **options)
    z = mean({2: Z, 1: Z}, asked, n)
    half = math.acos(V) / 2                                   # best question to E: halfway between its two states
    best = math.sin(2 * half) * Z + math.cos(2 * half) * -X
    return z, mean({0: X, 1: X}, experiment(friends, **options), n), mean({2: Z, n - 1: best}, asked, n)


# ---------------------------------------------------------------- A
print("A. The whole curve from one circuit")
leaks = (1.0, 0.9, 0.7, 0.4, 0.0)
ideal = [results(2, leak=V) for V in leaks]
check("without noise: z = 1, x = V, D = sqrt(1 - V^2), so (S / 2)^2 + D^2 = 2 at every point",
      all(abs(z - 1) < 1e-12 and abs(x - V) < 1e-12 and abs(D - math.sqrt(1 - V * V)) < 1e-12 for V, (z, x, D) in zip(leaks, ideal)),
      "S = " + ", ".join(f"{2 * math.hypot(z, x):.2f}" for z, x, _ in ideal))
noisy = [results(2, leak=V, gate_noise="flips", seed=3) for V in leaks]
x0, d0 = noisy[0][1], noisy[-1][2]
check("with noise: the sum drops below 2, never above", all(z * z + x * x + D * D < 2 for z, x, D in noisy), ", ".join(f"{z * z + x * x + D * D:.2f}" for z, x, D in noisy))
check("divided by the values at the two ends, the points still lie on a circle: (x / x0)^2 + (D / D0)^2 = 1", all(abs((x / x0)**2 + (D / d0)**2 - 1) < 1e-9 for _, x, D in noisy))

# ---------------------------------------------------------------- B
print("\nB. The control: the friend looks away")
blind = results(3, looks=False)
check("the control writes nothing: the friend's qubit is unrelated to B, and undoing works perfectly", abs(blind[0]) < 1e-12 and abs(blind[1] - 1) < 1e-12)
ratio = [results(3, gate_noise="flips", seed=s)[1] / results(3, looks=False, gate_noise="flips", seed=s)[1] for s in range(6)]
check("random flips after every gate: run and control lose exactly the same", all(abs(r - 1) < 1e-10 for r in ratio), f"x falls to {results(3, gate_noise='flips', seed=1)[1]:.2f} in both")


def decay(rho, chain, n):
    for q, g in zip(chain, (0.05, 0.2, 0.1, 0.3)):
        rho = act(np.diag([1, math.sqrt(1 - g)]), (q,), rho, n) + act(np.array([[0, math.sqrt(g)], [0, 0]]), (q,), rho, n)
    return rho


lost = [results(3, looks=k, waiting=decay)[1] for k in (True, False)]
check("energy loss of the qubits while waiting: the same", abs(lost[0] - lost[1]) < 1e-12 and lost[0] < 0.9, f"{lost[0]:.3f}")
raw = rng.normal(size=(3, 8, 8)) + 1j * rng.normal(size=(3, 8, 8))
strange = [0.4 * np.eye(8) + 0.15 * k for k in raw]           # an arbitrary disturbance of three qubits together
values, basis = np.linalg.eigh(sum(k.conj().T @ k for k in strange))
strange = [k @ basis @ np.diag(values**-0.5) @ basis.conj().T for k in strange]


def bare(rho, chain, n):
    return sum(act(k, chain, rho, n) for k in strange)


def flipped(rho, chain, n):
    total = 0
    for word in itertools.product(range(4), repeat=len(chain)):
        turn = PAULI[word[0]]
        for w in word[1:]:
            turn = np.kron(turn, PAULI[w])
        total = total + act(turn, chain, bare(act(turn, chain, rho, n), chain, n), n)
    return total / 4**len(chain)


rough = [results(2, looks=k, waiting=bare)[1] for k in (True, False)]
fair = [results(2, looks=k, waiting=flipped)[1] for k in (True, False)]
check("an arbitrary joint disturbance can treat them differently", abs(rough[0] - rough[1]) > 0.01, f"{rough[0]:.3f} against {rough[1]:.3f}")
check("with random flips before and after it, never: the same to all digits", abs(fair[0] - fair[1]) < 1e-12 and abs(fair[0]) > 0.05, f"{fair[0]:.3f} and {fair[1]:.3f}")

# ---------------------------------------------------------------- C
print("\nC. What the control cannot do")


def collapse(rho, chain, n):                                  # the friend's memory itself is forced into a definite state
    for q in chain[1:]:
        rho = (rho + act(Z, (q,), rho, n)) / 2
    return rho


memory = [results(2, looks=k, waiting=collapse)[1] for k in (True, False)]
check("if the friend's memory itself collapses, run and control die together. That looks like ordinary noise", max(abs(m) for m in memory) < 1e-12)
partly = 0.3                                                  # share of runs in which recording as such creates an absolute fact
after = (1 - partly) * results(2, gate_noise="flips", seed=5)[1] + partly * 0
check("if recording as such creates a fact in a share q of the runs, the ratio is 1 - q, whatever the noise", abs(after / results(2, looks=False, gate_noise="flips", seed=5)[1] - (1 - partly)) < 1e-10)

# ---------------------------------------------------------------- D
print("\nD. What is needed?")
error = 0.01                                                  # strong enough to see, Pauli error per gate
steps = [results(n, gate_noise=error)[1] for n in (1, 2, 3)]
loss = 1 - 16 / 15 * error
check("equal errors: each gate costs a factor 1 - 16 p / 15, two gates per friend qubit", all(abs(x - loss**(2 * n)) < 1e-10 for n, x in zip((1, 2, 3), steps)), ", ".join(f"{x:.4f}" for x in steps))
asked = [results(n, gate_noise=error)[0] for n in (1, 2, 3)]
check("asking the friend costs at most as much", all(z >= x for z, x in zip(asked, steps)), ", ".join(f"{z:.4f}" for z in asked))


def largest(infidelity, reading):
    """Largest friend for S > 2. infidelity per two-qubit gate, error of reading one qubit. One gate more for the pair."""
    per_gate = 1 - 4 / 3 * infidelity                         # Pauli error = 5 / 4 of the average infidelity
    read = (1 - 2 * reading)**2

    def surplus(n):
        return (read * per_gate**(n + 1))**2 + (read * per_gate**(2 * n + 1))**2 - 1

    return math.floor(brentq(surplus, 0, 1e5)) if surplus(0) > 0 else 0


sizes = {(f, r): largest(f, r) for f in (3e-3, 7.9e-4, 1e-4) for r in (5e-3, 1e-3)}
check("without waiting errors: about 50 qubits at 99.7 %, about 200 at 99.92 %, over 1500 at 99.99 %", 40 <= sizes[(3e-3, 5e-3)] <= 60 and 180 <= sizes[(7.9e-4, 5e-3)] <= 230 and sizes[(1e-4, 5e-3)] > 1500,
      ", ".join(f"{f:.2%}/{r:.1%}: {n}" for (f, r), n in sizes.items()))


def spread(x_true, share, runs, tests=4000):
    """Scatter of the ratio run / control from counting alone, share = true ratio."""
    a = 2 * rng.binomial(runs, (1 + share * x_true) / 2, size=tests) / runs - 1
    b = 2 * rng.binomial(runs, (1 + x_true) / 2, size=tests) / runs - 1
    return np.std(a / b)


formula = lambda x, runs: math.sqrt((2 - 2 * x * x) / runs) / x
check("scatter of the ratio: sqrt(2 (1 - x^2) / N) / x", all(abs(spread(x, 1, 20000) / formula(x, 20000) - 1) < 0.05 for x in (0.3, 0.6, 0.9)))
runs = 100000
check("100,000 runs each find a share of absolute facts of 3 % at five sigma, even if noise leaves only x = 0.6", 0.025 < 5 * formula(0.6, runs) < 0.03, f"five sigma: {5 * formula(0.6, runs):.2%}")

# ---------------------------------------------------------------- E
print("\nE. Do two escaped copies protect a fact? (audit of turn 56)")


def erased(copies, measured):
    """Escaped copies; `measured` of them are asked along x far away, and the answers are sent by radio. Returns x after the correction."""
    n, total = 2 + copies, 0
    psi = np.zeros(2**n)
    psi[0] = psi[-1] = 1 / math.sqrt(2)
    rho = np.outer(psi, psi).astype(complex)
    for answers in itertools.product((1, -1), repeat=measured):
        part = rho
        for q, answer in enumerate(answers):
            part = act((one + answer * X) / 2, (2 + q,), part, n)
        if math.prod(answers) < 0:
            part = act(Z, (0,), part, n)
        total += mean({0: X, 1: X}, part, n)
    return total


check("one of two copies erased: the fact stands. Both erased, two radio signals: it is undone", abs(erased(2, 1)) < 1e-12 and abs(erased(2, 2) - 1) < 1e-12 and abs(erased(5, 5) - 1) < 1e-12 and abs(erased(5, 4)) < 1e-12,
      f"{erased(2, 1):.0f}, {erased(2, 2):.0f}; five copies the same")

check("in all simulated runs the chances add up to one", max(drift) < 1e-10 and len(drift) > 60, f"{len(drift)} runs")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
