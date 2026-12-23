"""Turn 5 (Opus): do facts still glue when weak gravity is switched on?

A. Linearized constraints: a localized source can be dressed inside a finite region
   except for the conserved charges, (d+1)(d+2)/2 of them (10 in d = 3).
B. The two branches of a mass superposition, with and without the recoil of the lab.
C. Size of the failure to commute when a test does change the energy.
D. Two labs with facts and lost copies, coupled by gravity-like interactions.
E. Field inside the light cone of outgoing light, for several dimensions.
F. Soft gravitons: which dimensions let gravity itself seal an outcome.
G. Audit numbers for Gemini's turn 4.

Run: python -B -X utf8 verification/probes_opus/t005_gravity_gluing.py
"""
import itertools
import math

import numpy as np
import sympy as sp
from scipy.linalg import expm
from scipy.special import erfc

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


G, HBAR, C = 6.67430e-11, 1.054571817e-34, 2.99792458e8
E_PL = math.sqrt(HBAR * C**5 / G)
T_PL = math.sqrt(HBAR * G / C**5)

# ---------------------------------------------------------------- A
print("A. What stops a gravitational field from being kept inside a finite region?")


class Constraints:
    """Lattice version of d_i d_j h_ij - lap h = source and d_i pi_ij = source_j,
    with h and pi symmetric and nonzero only on n^d points."""

    def __init__(self, d, n):
        self.d, self.n, self.N = d, n, n + 2
        N, e = self.N, np.eye(d, dtype=int)
        pairs = [(i, j) for i in range(d) for j in range(i, d)]
        self.H = np.zeros((N**d, len(pairs) * n**d))
        self.P = np.zeros((d * N**d, len(pairs) * n**d))
        for a, (i, j) in enumerate(pairs):
            for m, p in enumerate(itertools.product(range(n), repeat=d)):
                c, p = a * n**d + m, np.array(p)

                def second(k, l, coef):
                    for s, t in itertools.product((0, 1), repeat=2):
                        self.H[self.at(p + s * e[k] + t * e[l]), c] += coef * (-1) ** (s + t)

                second(i, j, 1 if i == j else 2)
                if i == j:
                    for k in range(d):
                        second(k, k, -1)
                for s in (0, 1):
                    self.P[self.at(p + s * e[i]) + j * N**d, c] += (-1) ** s
                    if i != j:
                        self.P[self.at(p + s * e[j]) + i * N**d, c] += (-1) ** s

    def at(self, p):
        return sum(int(c) * self.N**i for i, c in enumerate(p))

    def obstructions(self, inner):
        lo = (self.N - inner) // 2
        src = [self.at(np.array(q) + lo) for q in itertools.product(range(inner), repeat=self.d)]
        out = []
        for L, S in ((self.H, src), (self.P, [s + j * self.N**self.d for j in range(self.d) for s in src])):
            E = np.zeros((L.shape[0], len(S)))
            E[S, range(len(S))] = 1
            rank = lambda M: np.linalg.matrix_rank(M, tol=1e-9)
            out.append(rank(np.hstack([L, E])) - rank(L))
        return out


two, three = Constraints(2, 6), Constraints(3, 5)
o2, o3 = two.obstructions(4), three.obstructions(3)
check("d = 2: 3 + 3 = 6 obstructions", o2 == [3, 3], f"{o2[0]} + {o2[1]}")
check("d = 3: 4 + 6 = 10 obstructions, the number of conserved charges", o3 == [4, 6], f"{o3[0]} + {o3[1]}")

# ---------------------------------------------------------------- B
print("B. Mass moved left or right: can the difference of the two fields stay in the lab?")


def leftover(cons, source):
    b = np.zeros(cons.H.shape[0])
    for p, m in source.items():
        b[cons.at(p)] += m
    x = np.linalg.lstsq(cons.H, b, rcond=None)[0]
    return np.linalg.norm(cons.H @ x - b) / np.linalg.norm(b)


# test mass 1 at z = 2 or z = 4 (centre 3); lab mass 1 recoils the other way along a parallel rail
with_recoil = {(3, 3, 4): 1, (3, 3, 2): -1, (2, 3, 2): 1, (2, 3, 4): -1}
no_recoil = {(3, 3, 4): 1, (3, 3, 2): -1}
r1, r0 = leftover(three, with_recoil), leftover(three, no_recoil)
check("with recoil: the outside field is the same in both branches", r1 < 1e-9, f"residual {r1:.1e}")
check("control: without recoil it cannot be", r0 > 1e-2, f"residual {r0:.2f}")

# ---------------------------------------------------------------- C
print("C. Tests that do change energy: size of the failure to commute")
SX, NUM, I2 = np.array([[0, 1], [1, 0]], complex), np.diag([0, 1]).astype(complex), np.eye(2)


def commutator(phase_rate, tau, A, B, wP=0.7, wQ=1.1):
    H = np.kron(wP * NUM, I2) + np.kron(I2, wQ * NUM) - phase_rate * np.kron(NUM, NUM)
    U = expm(-1j * H * tau)
    a, b = np.kron(A, I2), U.conj().T @ np.kron(I2, B) @ U
    return np.linalg.norm(a @ b - b @ a, 2)


errs = [abs(commutator(g, t, SX, SX) - 2 * abs(math.sin(g * t / 2))) for g in (0.1, 0.9) for t in (0.3, 2.0)]
check("size is 2|sin(phi/2)|, phi = G dE_P dE_Q tau / (hbar c^4 r)", max(errs) < 1e-12)
check("a record that lasts (diagonal in energy) commutes exactly", commutator(0.9, 2.0, NUM, SX) < 1e-12)
for label, T in (("1 microsecond", 1e-6), ("1 nanosecond", 1e-9), ("1 femtosecond", 1e-15)):
    print(f"      tests lasting {label:14s}: at most {(T_PL / T) ** 2:.1e}")
print(f"      order one needs dE of about {E_PL:.2e} J = {E_PL / C**2 * 1e9:.0f} micrograms on both sides")
check("microsecond tests: below 1e-74", (T_PL / 1e-6) ** 2 < 1e-74)

# ---------------------------------------------------------------- D
print("D. Two labs (system, record, lost copy each) with gravity between everything")
rng = np.random.default_rng(5)
PROJ = [np.diag([1, 0]).astype(complex), np.diag([0, 1]).astype(complex)]


def embed(op, sites, n=6):
    k = len(sites)
    t = np.kron(op, np.eye(2 ** (n - k))).reshape([2] * (2 * n))
    order = list(sites) + [q for q in range(n) if q not in sites]
    inv = list(np.argsort(order))
    return t.transpose(inv + [n + i for i in inv]).reshape(2**n, 2**n)


def ghz(p):
    v = np.zeros(8, complex)
    v[0], v[7] = math.sqrt(p), math.sqrt(1 - p) * np.exp(0.4j)
    return v


psi = np.kron(ghz(0.3), ghz(0.55))
phases = np.exp(1j * rng.uniform(0, 2 * np.pi, 64))


def histories(U):
    """Test P, let U act, test Q; compare with reading the lost copies at the end."""
    gap, vecs = 0.0, {}
    for j, k in itertools.product((0, 1), repeat=2):
        step = embed(PROJ[k], [3]) @ U @ embed(PROJ[j], [0]) @ psi
        late = embed(PROJ[j], [2]) @ embed(PROJ[k], [5]) @ U @ psi
        gap = max(gap, np.linalg.norm(step - late))
        vecs[j, k] = step
    X = rng.normal(size=(16, 16))
    X = embed((X + X.T) / np.linalg.norm(X + X.T, 2), [0, 1, 3, 4])   # everything but the copies
    cross = max(abs(np.vdot(vecs[a], X @ vecs[b])) for a in vecs for b in vecs if a != b)
    return gap, cross, [np.linalg.norm(vecs[h]) ** 2 for h in sorted(vecs)]


gap, cross, probs = histories(np.diag(phases))
expect = [0.3 * 0.55, 0.3 * 0.45, 0.7 * 0.55, 0.7 * 0.45]
check("any energy-diagonal coupling, however strong: histories glue exactly", gap < 1e-12 and cross < 1e-12)
check("and their probabilities do not change", np.allclose(probs, expect))
flip = np.kron(SX, SX)
rows = []
for eps in (1e-1, 1e-2, 1e-3):
    g_, _, _ = histories(expm(-1j * eps * embed(flip, [2, 5])))
    rows.append((eps, g_))
    print(f"      copies disturbed with strength {eps:.0e}: defect {g_:.1e}")
check("control: a coupling that flips the copies spoils it in proportion", all(0.1 < g_ / e < 3 for e, g_ in rows))

# ---------------------------------------------------------------- E
print("E. Matter turns into light along +-z or along +-x: field left inside the light cone")


def interior_curvature(D):
    """Largest linearized Riemann component of the difference of the two histories at one
    interior point. D = spacetime dimension. In even D > 4 the potential itself vanishes inside."""
    x = sp.symbols(f"x0:{D}", real=True)
    s2 = x[0] ** 2 - sum(c**2 for c in x[1:])
    h = sp.zeros(D, D)
    for axis, sign in ((1, 1), (2, -1)):
        for s in (1, -1):
            k = [-1] + [0] * (D - 1)
            k[axis] = s
            f = s2 ** sp.Rational(4 - D, 2) / (x[0] - s * x[axis])
            h += sign * sp.Matrix(D, D, lambda m, n: k[m] * k[n] * f)
    pt = dict(zip(x, [sp.Integer(5)] + [sp.Rational(1, i + 2) for i in range(D - 1)]))
    eta = [-1] + [1] * (D - 1)
    gauge = max(abs(sum(eta[m] * sp.diff(h[m, n], x[m]) for m in range(D)).subs(pt)) for n in range(D))
    top = 0.0
    for m, n, r, s in itertools.product(range(D), repeat=4):
        if m < n and r < s:
            v = (sp.diff(h[m, s], x[n], x[r]) + sp.diff(h[n, r], x[m], x[s])
                 - sp.diff(h[m, r], x[n], x[s]) - sp.diff(h[n, s], x[m], x[r])) / 2
            top = max(top, abs(float(v.subs(pt))))
    return top, float(gauge)


curv = {D: interior_curvature(D) for D in (4, 5, 7)}
print("      " + ", ".join(f"d = {D - 1}: {v[0]:.1e}" for D, v in curv.items()) + "  (d = 5: zero, the potential vanishes)")
check("the fields satisfy the gauge condition (sources conserved)", all(v[1] < 1e-12 for v in curv.values()))
check("d = 3: nothing is left, so the light's direction is not readable inside", curv[4][0] == 0.0)
check("even d: a trace of the direction remains inside", curv[5][0] > 1e-4 and curv[7][0] > 1e-5)

# ---------------------------------------------------------------- F
print("F. Soft gravitons emitted by an outcome that redirects energy")
mu, wt = np.polynomial.legendre.leggauss(400)
ph = (np.arange(400) + 0.5) * 2 * np.pi / 400
MU, PH = np.meshgrid(mu, ph, indexing="ij")
SIN = np.sqrt(1 - MU**2)
NHAT = np.stack([np.ones_like(MU), SIN * np.cos(PH), SIN * np.sin(PH), MU])
WEIGHT = wt[:, None] * (2 * np.pi / 400)
ETA = np.diag([-1.0, 1, 1, 1])


def soft_coefficient(legs):
    """Number of soft gravitons per e-fold of frequency, in units G/(hbar c^5) * energy^2.
    legs: list of (sign, four-momentum)."""
    S = sum(s * np.einsum("a,b,xy->abxy", p, p, 1 / (p[0] - np.einsum("a,axy->xy", p[1:], NHAT[1:]))) for s, p in legs)
    low = np.einsum("ac,bd,cdxy->abxy", ETA, ETA, S)
    trace = np.einsum("ab,abxy->xy", ETA, S)
    return float((WEIGHT * ((S * low).sum((0, 1)) - trace**2 / 2)).sum() / (2 * np.pi**2))


def weinberg(legs):
    total = 0.0
    for (s, p), (t, q) in itertools.product(legs, repeat=2):
        m, n = (math.sqrt(max(v[0] ** 2 - v[1:] @ v[1:], 0)) for v in (p, q))
        gamma = (p[0] * q[0] - p[1:] @ q[1:]) / (m * n)
        b = math.sqrt(max(1 - 1 / gamma**2, 0))
        term = 2.0 if b < 1e-6 else (1 + b * b) / (b * math.sqrt(1 - b * b)) * math.log((1 + b) / (1 - b))
        total += s * t * m * n * term
    return total / (2 * math.pi)


def pair(axis, v):
    out = []
    for s in (1, -1):
        p = np.zeros(4)
        p[0], p[axis] = 1.0, s * v
        out.append((1, p))
    return out


legs = pair(3, 0.6) + [(-1, np.array([2.0, 0, 0, 0]))]
a, b = soft_coefficient(legs), weinberg(legs)
check("coefficient agrees with Weinberg's 1965 formula", abs(a / b - 1) < 1e-6, f"{a:.6f} vs {b:.6f}")


def between(v):
    return soft_coefficient(pair(3, v) + [(-s, p) for s, p in pair(1, v)])


light = between(1 - 1e-12)
slow = between(0.01) / 0.01**4
print(f"      two bodies of energy E each, along z or along x: {light:.2f} (E/E_Pl)^2 per e-fold for light")
print(f"      slow bodies of mass m, speed v:                 {slow:.2f} (m v^2/E_Pl)^2 per e-fold")
check("slow bodies: the number scales as (m v^2)^2", abs(between(0.02) / 0.02**4 / slow - 1) < 1e-2)


def number(d, T):
    """Integral of k^(d-4) from 1/T to 1."""
    return math.log(T) if d == 3 else (1 - T ** (3 - d)) / (d - 3)


growth = {d: number(d, 1e40) / number(d, 1e20) for d in (3, 4, 5, 6)}
print("      soft quanta when the waiting time goes from 1e20 to 1e40: " + ", ".join(f"d = {d}: x{g:.2f}" for d, g in growth.items()))
check("d = 3: the number grows without limit; d >= 4: it stops", abs(growth[3] - 2) < 1e-9 and all(abs(growth[d] - 1) < 1e-9 for d in (4, 5, 6)))
eV, hubble = 1.602176634e-19, 4.35e17
seal = light * (eV / E_PL) ** 2 * math.log(hubble / 1e-15)
print(f"      1 eV light, waiting the age of the universe: {seal:.1e} soft gravitons")
half = E_PL * math.sqrt(1 / (slow * math.log(1e10)))
print(f"      one distinguishing graviton within 1e10 oscillation times needs m v^2 of about {half:.1e} J")
bmv = G * (1e-14) ** 2 * (2.5e-4) ** 4 / (HBAR * C**5 * 1.0**4)
print(f"      closed tabletop interferometer (1e-14 kg, 250 micron, 1 s): about {bmv:.0e} gravitons")
check("gravity alone never seals tabletop outcomes in practice", seal < 1e-50 and bmv < 1e-50)

# ---------------------------------------------------------------- G
print("G. Audit numbers")
A = np.diag([1.0, 1.0, -2.0, 0.0])                       # order q1, q2, p1, p2
J = np.block([[np.zeros((2, 2)), np.eye(2)], [-np.eye(2), np.zeros((2, 2))]])
M = expm(A)
check("a flow can preserve volume without coming from any action", abs(np.linalg.det(M) - 1) < 1e-12 and np.linalg.norm(M.T @ J @ M - J) > 1)
w, eps = 1.5, 0.1
H4 = np.array([[w * w, 0, 0, 0], [0, -1, 1, 0], [0, 1, 0, 0], [0, 0, 0, -1 / eps]])
M4 = expm(0.3 * J @ H4)
check("the fourth-order theory preserves volume too, so that test does not exclude it",
      abs(np.linalg.det(M4) - 1) < 1e-9 and np.linalg.norm(M4.T @ J @ M4 - J) < 1e-9)
bits = lambda dchi2: dchi2 / (2 * math.log(2))
cost = lambda area, s0, sa, rho=-0.85: math.log2(area / (2 * math.pi * s0 * sa * math.sqrt(1 - rho**2)))
pan = [bits(10.7) - cost(area, 0.055, 0.22) for area in (15.5, 7.5)]
print(f"      Pantheon+: net {pan[0]:+.2f} bits with prior area 15.5, {pan[1]:+.2f} with 7.5")
check("the sign of the Pantheon+ verdict depends on the prior", pan[0] < 0 < pan[1])
sigma = lambda dchi2: _root(lambda s: erfc(s / math.sqrt(2)) - math.exp(-dchi2 / 2))


def _root(f, lo=0.0, hi=10.0):
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo


check("3.2 and 4.2 sigma match chi^2 = 13.5 and 21.0 for two parameters",
      abs(sigma(13.5) - 3.2) < 0.06 and abs(sigma(21.0) - 4.2) < 0.06, f"{sigma(13.5):.2f}, {sigma(21.0):.2f}")
old = bits(21.0) - cost(15.5, 0.057, 0.23)
new = [bits(13.5) - cost(area, 0.054, 0.21) for area in (15.5, 7.5)]
print(f"      DES supernovae: old {old:+.2f} bits; recalibrated {new[0]:+.2f} (15.5) or {new[1]:+.2f} (7.5); "
      f"published odds 5:1 = {math.log2(5):+.2f}")
check("recalibration removes most of the DES margin", old > 6 and new[0] < 2)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
