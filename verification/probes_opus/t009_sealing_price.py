"""Turn 9 (Opus): the price of sealing, the area law and Einstein's equation.

Units hbar = c = 1 unless stated. Entropies in nats, measured relative to the vacuum.

A. Same energy, same horizon: area growth against vacuum modular energy, for any cut.
B. How much can be sealed? Bound, how closely it can be approached, and a loophole.
C. From an inequality to an equation: a second law with a finite area price fixes the coupling.
D. The same statement for a small ball: the area deficit of einstein.md.
E. Numbers for our universe.
F. Audit of the S^1 compression count in Gemini's turn 8.

Run: python -B -X utf8 verification/probes_opus/t009_sealing_price.py
"""
import itertools
import math

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

rng = np.random.default_rng(9)
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. Energy crossing a horizon after a cut")
BUMPS = [(1.0, 2.0, 0.3), (-0.4, 3.5, 0.4), (0.7, 5.0, 0.5)]          # height, place, width


def flux(lam):
    """T_kk along one generator; the middle pulse carries negative energy."""
    return sum(h * math.exp(-((lam - c) / w) ** 2) for h, c, w in BUMPS)


def area_growth(cut, amp, G=1.0, end=9.0):
    """Exact Raychaudhuri for a = sqrt(area element), a'' = -4 pi G T a, settling to a = 1."""
    sol = solve_ivp(lambda l, y: [y[1], -4 * math.pi * G * amp * flux(l) * y[0]], (end, cut), [1.0, 0.0],
                    rtol=1e-11, atol=1e-14, max_step=0.05)
    return 1.0 - sol.y[0, -1] ** 2


def modular(cut, amp, end=9.0):
    return 2 * math.pi * amp * quad(lambda l: (l - cut) * flux(l), cut, end, limit=400, epsabs=1e-12)[0]


ratios = {}
for amp in (1e-3, 1e-4, 1e-5):
    ratios[amp] = [area_growth(c, amp) / 4 / modular(c, amp) for c in (0.0, 1.0, 2.2, 4.2)]
    print(f"      strength {amp:.0e}: (area growth / 4G) / (modular energy) = " + ", ".join(f"{r:.5f}" for r in ratios[amp]))
check("they agree for every cut, up to a relative error proportional to the energy",
      max(abs(r - 1) for r in ratios[1e-5]) < 2e-3 and
      all(abs((a - 1) / (b - 1) / 10 - 1) < 0.05 for a, b in zip(ratios[1e-4], ratios[1e-5])))
pulse = lambda x, c, w: math.exp(-((x - c) / w) ** 2)
left, right = (lambda x: pulse(x, 3, 0.4)), (lambda x: 0.9 * pulse(x, 4, 0.5))       # movers in a 1+1 wedge
slice_energy = quad(lambda x: x * (left(x) + right(x)), 0, 12, limit=400)[0]
horizon_energy = quad(lambda s: s * 4 * left(2 * s), 0, 8, limit=400)[0]             # crossing x = t at (s, s)
escaped = quad(lambda x: x * right(x), 0, 12, limit=400)[0]
check("boost energy on a time slice = what crosses the horizon + what escapes", abs(slice_energy - horizon_energy - escaped) < 1e-8,
      f"{slice_energy:.4f} = {horizon_energy:.4f} + {escaped:.4f}")

# ---------------------------------------------------------------- B
print("B. How much information can go with it? One horizon mode, omega / T = 1")
w = 1.0
n0 = 1 / math.expm1(w)
g = lambda n: 0.0 if n <= 0 else (n + 1) * math.log(n + 1) - n * math.log(n)
share = {}
for N in (1, 10, 100, 1000):
    share[N] = N * (g(n0 + 1 / N) - g(n0)) / w
print("      message sent with one unit of energy spread over N modes, as a share of the limit: "
      + ", ".join(f"N = {N}: {s:.4f}" for N, s in share.items()))
check("the limit is approached but never reached", all(s < 1 for s in share.values()) and share[1000] > 0.999)


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-14]
    return float(-(p * np.log(p)).sum())


def haar(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def sealed(states, probs, K, sigma):
    """Holevo information of the sealed copies and mean change of modular energy."""
    mean = sum(p * r for p, r in zip(probs, states))
    assert all(abs(np.trace(r) - 1) < 1e-9 for r in states), "states must be normalized"
    chi = entropy(mean) - sum(p * entropy(r) for p, r in zip(probs, states))
    return chi, float(np.trace((mean - sigma) @ K).real)


DIM, slack, plain = 6, [], []
for _ in range(300):
    K = np.diag(rng.uniform(0, 3, DIM))
    K = K + np.eye(DIM) * math.log(np.exp(-np.diag(K)).sum())
    sigma = np.diag(np.exp(-np.diag(K)))
    probs = rng.dirichlet(np.ones(3))
    out, taken = [], 0.0
    for p in probs:                                   # emitter (dimension 3, pure) meets the field
        U = haar(3 * DIM)
        e0 = np.zeros((3, 3))
        e0[0, 0] = 1
        full = (U @ np.kron(e0, sigma) @ U.conj().T).reshape(3, DIM, 3, DIM)
        out.append(np.einsum("iaib->ab", full))
        taken += p * entropy(np.einsum("iaja->ij", full))
    chi, dK = sealed(out, probs, K, sigma)
    slack.append(dK + taken - chi)
    kicked = [V @ sigma @ V.conj().T for V in (haar(DIM) for _ in probs)]
    chi, dK = sealed(kicked, probs, K, sigma)
    plain.append(dK - chi)
check("copies written by acting on the field: information <= modular energy", min(plain) > -1e-12, "300 random cases")
check("general case: information <= modular energy + entropy taken up by the emitter", min(slack) > -1e-12, "300 random cases")
p = np.exp(-w * np.arange(60))
p /= p.sum()
chi, dK = sealed([np.diag(np.eye(60)[j]) for j in range(60)], p, np.diag(-np.log(p)), np.diag(p))
check("loophole: reading the horizon's own noise seals copies at no cost in energy", chi > 0.5 and abs(dK) < 1e-12,
      f"{chi:.3f} nats for {abs(dK):.0e}")

# ---------------------------------------------------------------- C
print("C. A second law with a finite price: entropy crossing <= eta * area growth, for every state")
grid = np.concatenate([n0 * np.linspace(0, 3, 6001), [n0]])


def worst(f):
    """Smallest value of (f * modular energy - entropy) when a sector couples with f times 1/(4 eta)."""
    v = [f * w * (n - n0) - (g(n) - g(n0)) for n in grid]
    i = int(np.argmin(v))
    return v[i], grid[i] / n0


res = {f: worst(f) for f in (0.0, 0.9, 1.0, 1.1)}
for f, (v, n) in res.items():
    print(f"      coupling {f:.1f}: worst balance {v:+.5f} nats, at {n:.2f} times the vacuum occupation")
check("too weak a coupling, or none, breaks the law by heating", res[0.0][0] < 0 and res[0.9][0] < 0 and min(res[0.0][1], res[0.9][1]) > 1)
check("too strong a coupling breaks it by cooling", res[1.1][0] < 0 and res[1.1][1] < 1)
check("only one value survives, and it touches zero at the vacuum", abs(res[1.0][0]) < 1e-12 and res[1.0][1] == 1)
half = min(1.1 * w * (n - n0) - (g(n) - g(n0)) for n in grid if n >= n0)
check("if the law is only asked for growing areas, stronger couplings survive too", half >= 0)


def random_state(sigma, eps):
    X = rng.normal(size=(DIM, DIM)) + 1j * rng.normal(size=(DIM, DIM))
    X = X + X.conj().T
    X -= np.eye(DIM) * np.trace(X).real / DIM
    return sigma + eps * X / np.linalg.norm(X)


sigma = np.diag(np.exp(-np.diag(K)))
broken = 0
for _ in range(100):                                  # any linear price M other than K + constant
    D = random_state(np.zeros((DIM, DIM)), 0.05)
    M = K + D
    broken += any(np.trace(M @ (s * 1e-4 * D)).real - (entropy(sigma + s * 1e-4 * D) - entropy(sigma)) < 0 for s in (1, -1))
good = min(np.trace(K @ (r - sigma)).real - (entropy(r) - entropy(sigma)) for r in (random_state(sigma, 1e-3) for _ in range(300)))
check("any other linear response of the area is violated by some state", broken == 100 and good > -1e-13)


def undetermined(D):
    """Symmetric tensors that vanish on every null direction in D spacetime dimensions."""
    idx = [(a, b) for a in range(D) for b in range(a, D)]
    ks = [np.array([1.0, *(v / np.linalg.norm(v))]) for v in rng.normal(size=(80, D - 1))]
    return len(idx) - np.linalg.matrix_rank(np.array([[k[a] * k[b] for a, b in idx] for k in ks]))


check("agreement on all null directions fixes the tensor equation up to one multiple of the metric",
      [undetermined(D) for D in (3, 4, 5)] == [1, 1, 1])

# ---------------------------------------------------------------- D
print("D. Small ball at fixed volume: entropy limit against missing area")


def missing_area(d, curv, vol_radius=1.0):
    """Relative area deficit of a ball in a d-sphere of sectional curvature curv, same volume as a flat unit ball."""
    s = math.sqrt(curv)
    volume = lambda r: quad(lambda x: (math.sin(s * x) / s) ** (d - 1), 0, r, epsabs=1e-14, epsrel=1e-13)[0]
    r = brentq(lambda r: volume(r) - 1 / d, 0.5, 1.5, xtol=1e-14)
    return 1 - (math.sin(s * r) / s) ** (d - 1)


ok = True
for d in (2, 3, 4, 5):
    G00 = d * (d - 1) * 1e-4 / 2                          # half the scalar curvature
    deficit = missing_area(d, 1e-4) / G00
    boost = quad(lambda r: (1 - r * r) / 2 * r ** (d - 1), 0, 1)[0]
    ok &= abs(deficit * d * (d + 2) - 1) < 1e-3 and abs(boost * d * (d + 2) - 1) < 1e-12
    print(f"      d = {d}: deficit / G_00 = {deficit:.6f}, boost weight = {boost:.6f}, 1/(d(d+2)) = {1 / (d * (d + 2)):.6f}")
check("both carry the same weight, so limit = eta * deficit gives G_00 = (2 pi / eta) T_00 in every d", ok)

# ---------------------------------------------------------------- E
print("E. Numbers")
G, HBAR, C, KB = 6.67430e-11, 1.054571817e-34, 2.99792458e8, 1.380649e-23
LP2 = HBAR * G / C**3
GLY, H0, OM = 9.4607e24, 67.4e3 / 3.0857e22, 0.315
print(f"      one sealed bit costs at least {4 * math.log(2) * LP2:.1e} m^2 of area")
hubble = lambda a: H0 * math.sqrt(OM / a**3 + 1 - OM)
now = quad(lambda a: C / (a * a * hubble(a)), 1, math.inf)[0]
final = C / (H0 * math.sqrt(1 - OM))
budget = math.pi * (final**2 - now**2) / LP2
print(f"      our event horizon: radius {now / GLY:.1f} now, {final / GLY:.1f} billion light-years finally")
print(f"      room left for sealing: {budget:.1e} nats out of {math.pi * final**2 / LP2:.1e}")
T = HBAR * H0 * math.sqrt(1 - OM) / (2 * math.pi * KB)
print(f"      lowest energy per bit at that horizon: {KB * T * math.log(2):.1e} J, at {T:.1e} K")
check("the budget is finite and positive", 1e120 < budget < 1e122)

# ---------------------------------------------------------------- F
print("F. Audit: cost of storing alignments of M = 1024 marks")
M = 1024
lg = lambda n: math.lgamma(n + 1) / math.log(2)
order, one, table = lg(M - 1), math.log2(M), lg(M)
print(f"      arbitrary permutation {table:.0f} bits; naming the cyclic order {order:.0f} bits, then {one:.0f} bits per rotation")
check("for a single alignment the cyclic description saves nothing", abs(order + one - table) < 1e-6)
check("from the second alignment on it saves almost everything", order + 2 * one < 0.51 * 2 * table)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
