"""Turn 55 (Opus). Several viewpoints, one world.

A. Two viewpoints in a closed world (toy code of turn 53): do their facts agree?
B. Wigner's friend: a fact that was seen can still be undone. How far? As far as no copy is left.
C. Lambda > 0: after which time can even a mirror no longer bring a copy back?
D. Consistent histories in a world with one state (audit of turn 54).

Run: python -B -X utf8 -W error verification/probes_opus/t055_many_viewpoints.py
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(55)

# ---------------------------------------------------------------- A
print("A. Two viewpoints compare")
X = np.array([[0, 1], [1, 0]])


def copy(state, source, target):
    """The record in register `target` flips if register `source` holds 1."""
    state = np.moveaxis(state, (source, target), (0, 1)).copy()
    state[1] = state[1][::-1].copy()
    return np.moveaxis(state, (0, 1), (source, target))


p = 0.3
KA, KB = 16, 16
# registers: 0 particle, 1 record of B, 2 what B told A, 3 what A saw, 4 inner state of A, 5 inner state of B
state = np.zeros((2, 2, 2, 2, KA, KB))
state[0, 0, 0, 0], state[1, 0, 0, 0] = math.sqrt(p / (KA * KB)), math.sqrt((1 - p) / (KA * KB))
for source, target in ((0, 1), (1, 2), (0, 3)):
    state = copy(state, source, target)
code = rng.normal(size=state.shape)
as_A = np.einsum("sbtoxy,sbtoxy->tox", code, state)           # A's records count as given, everything else goes through the code
as_A = (as_A**2).sum(axis=2) / (as_A**2).sum()
check("what B reports and what A sees never differ, although the code of the world is random", as_A[0, 1] + as_A[1, 0] < 1e-30 and abs(as_A.sum() - 1) < 1e-12 and abs(as_A[0, 0] - p) < 4 * 2 * p * (1 - p) / math.sqrt(KA), f"{as_A[0, 0]:.2f} and {as_A[1, 1]:.2f}, differing {as_A[0, 1] + as_A[1, 0]:.0f}")


def chances(KA, KB, p, runs):
    """Chance of the first outcome as found by A, by B and by both together. One random code for all three."""
    out = []
    for _ in range(runs):
        code = rng.normal(size=(2, KA, KB))
        a = np.array([p, 1 - p]) * (code.sum(axis=2)**2).sum(axis=1)
        b = np.array([p, 1 - p]) * (code.sum(axis=1)**2).sum(axis=1)
        both = np.array([p, 1 - p]) * (code**2).sum(axis=(1, 2))
        out.append((a[0] / a.sum(), b[0] / b.sum(), both[0] / both.sum()))
    return np.array(out)


found = {(KA, KB): chances(KA, KB, 0.4, 3000) for KA, KB in ((64, 64), (32, 512))}
gap = [np.std(f[:, 0] - f[:, 1]) / (2 * 0.24 * math.sqrt(1 / KA + 1 / KB)) for (KA, KB), f in found.items()]
check("the chances they assign differ by 2 p (1 - p) sqrt(1 / K_A + 1 / K_B)", all(abs(x - 1) < 0.06 for x in gap), ", ".join(f"{x:.3f}" for x in gap))
joint = [np.std(f[:, 2]) / (2 * 0.24 / math.sqrt(KA * KB)) for (KA, KB), f in found.items()]
check("taken together they are one larger viewpoint with K_A K_B states", all(abs(x - 1) < 0.06 for x in joint), ", ".join(f"{x:.3f}" for x in joint))
noise = lambda K: 0.5 / math.sqrt(math.log2(K))              # frequency of an outcome, from at most log2 K records
blur = lambda K: 0.5 / math.sqrt(K)
sizes = np.geomspace(2, 1e30, 2000)
check("neither can notice: with log2 K records the noise of counting is always larger than the blur", all(noise(K) > 1.3 * blur(K) for K in sizes), f"at least {min(noise(K) / blur(K) for K in sizes):.2f} times")
tiny = np.sort(chances(2, 256, 0.5, 6000)[:, 0])
check("a friend made of a single qubit has no sharp facts: for an even choice it finds any chance between 0 and 1, all equally likely", np.max(abs(tiny - np.linspace(0, 1, 6000))) < 0.025,
      ", ".join(f"{tiny[int(6000 * q)]:.2f}" for q in (0.1, 0.5, 0.9)))

# ---------------------------------------------------------------- B
print("\nB. Wigner's friend")
pauli = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]


def friend(e0, e1, kept):
    """Pair, one half measured by the friend. e0, e1: what has leaked, with two parts, the first of size `kept` still held by someone.
    Returns the best S of Wigner (either read the friend, or undo and measure) and how well the kept part tells the result."""
    psi = np.zeros((2, 2, e0.size), complex)
    psi[0, 0], psi[1, 1] = e0 / math.sqrt(2), e1 / math.sqrt(2)
    rho = np.einsum("abe,cde->abcd", psi, psi.conj()).reshape(4, 4)
    T = np.array([[np.trace(rho @ np.kron(s, t)).real for t in pauli] for s in pauli])
    best = max(2 * math.sqrt(np.sum(T[2]**2) + np.sum((math.cos(w) * T[0] + math.sin(w) * T[1])**2)) for w in np.linspace(0, math.pi, 181))
    parts = [e.reshape(kept, -1) for e in (e0, e1)]
    held = parts[0] @ parts[0].conj().T - parts[1] @ parts[1].conj().T
    return best, np.abs(np.linalg.eigvalsh(held)).sum() / 2


exact = []
for V in (0, 0.2, 0.5, 0.8, 1):
    S, D = friend(np.array([1, 0], complex), np.array([V, math.sqrt(1 - V * V)], complex), 2)
    exact.append(((S / 2)**2 + D**2, abs(S - 2 * math.sqrt(1 + V * V))))
check("(S / 2)^2 + D^2 = 2: S is Wigner's result, D how well the leaked copy still tells the fact", all(abs(x - 2) < 1e-9 and y < 1e-9 for x, y in exact))
some = []
for _ in range(300):
    e = rng.normal(size=(2, 6)) + 1j * rng.normal(size=(2, 6))
    e[1] += rng.uniform(0, 4) * e[0]
    e /= np.linalg.norm(e, axis=1, keepdims=True)
    S, D = friend(e[0], e[1], int(rng.choice([2, 3])))
    some.append(((S / 2)**2 + D**2, S))
check("if only part of the leak is held by someone, the sum stays below 2", max(x for x, _ in some) < 2 + 1e-3 and min(x for x, _ in some) < 1.9 and max(s for _, s in some) > 2.5, f"from {min(x for x, _ in some):.2f} to {max(x for x, _ in some):.2f}")
sure = friend(np.array([1, 0], complex), np.array([0, 1], complex), 2)
gone = friend(np.array([1, 0], complex), np.array([1, 0], complex), 2)
check("one perfect copy anywhere: S = 2, the fact stands. No copy left: S = 2.83, and nobody can tell what it was", abs(sure[0] - 2) < 1e-9 and abs(sure[1] - 1) < 1e-9 and abs(gone[0] - 2 * math.sqrt(2)) < 1e-9 and gone[1] < 1e-9)

# ---------------------------------------------------------------- C
print("\nC. When is a copy out of reach for good?")
matter, radiation = 0.315, 9.2e-5
dark = 1 - matter - radiation
year = 3.15576e7
hubble = 3.0857e22 / 67.4e3 / year / 1e9                     # 1 / H0 in billion years
E = lambda a, L: math.sqrt(matter / a**3 + radiation / a**4 + L)
way = lambda a1, a2: hubble * quad(lambda x: math.exp(-x) / E(math.exp(x), dark), math.log(a1), math.log(a2) if a2 < math.inf else 60)[0]
ahead = way(1, math.inf)
edge = brentq(lambda z: way(1 / (1 + z), 1) - ahead, 0.1, 10)
check("light sent today never reaches galaxies beyond redshift 1.8 (known value)", 1.7 < edge < 1.9, f"{edge:.2f}, distance {ahead:.1f} billion light years")
late = brentq(lambda a: way(1, a) - ahead / 2, 1, 10)
wait = hubble * quad(lambda x: 1 / E(math.exp(x), dark), 0, math.log(late))[0]
check("a mirror could bring it back here only during the next twelve billion years", 11.5 < wait < 12.5, f"{wait:.1f}")
slowing = lambda a: hubble * quad(lambda x: math.exp(-x) / math.sqrt(matter * math.exp(-3 * x) + (1 - matter) * math.exp(-2 * x)), 0, math.log(a))[0]
growth = [slowing(10.0**(k + 5)) - slowing(10.0**k) for k in (5, 10, 15)]
check("without Lambda there would be no such deadline: the reach grows without end", all(abs(g / growth[0] - 1) < 0.01 for g in growth) and growth[0] > 100)

# ---------------------------------------------------------------- D
print("\nD. Consistent histories with one state")
angle = rng.uniform(0.2, 1.3, size=200)
first = np.cos(angle)**2 + 1j * np.sin(angle) * np.cos(angle)
second = 1 - first
check("complex numbers, weak condition: two histories with chances cos^2 and sin^2 do survive",
      np.all(abs((first.conj() * second).real) < 1e-12) and np.allclose(abs(first)**2, np.cos(angle)**2) and np.allclose(abs(second)**2, np.sin(angle)**2) and min(abs(first)**2) > 0.05)


def crossing(n, real):
    """Smallest possible sum of squared interference between n histories of equal weight, one number each."""
    best = math.inf
    for _ in range(400):
        c = rng.choice([-1.0, 1.0], size=n) if real else np.exp(1j * rng.uniform(0, 2 * math.pi, size=n))
        for _ in range(0 if real else 60):
            for i in range(n):                                # turn one number so that it interferes least with the others
                rest = np.delete(c, i)
                c[i] = np.exp(0.5j * (np.angle(np.sum(rest**2)) + math.pi))
        G = np.real(np.outer(c.conj(), c))
        best = min(best, (np.sum(G**2) - n) / 2)
    return best


check("three do not, and with real numbers not even two. A closed world is real, so one history remains", crossing(2, False) < 1e-9 and crossing(3, False) > 0.7 and crossing(2, True) > 0.99,
      f"{crossing(2, False):.2f}, {crossing(3, False):.2f}, {crossing(2, True):.2f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
