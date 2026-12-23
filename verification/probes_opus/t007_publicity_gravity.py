"""Turn 7 (Opus): does "no hidden energy" (S_pub) force gravity?

S_pub, made precise: every process that changes where energy goes can also emit an
extra, arbitrarily soft massless quantum with an amplitude that has a 1/omega pole.
Such a trace depends only on "before" and "after" and survives however gently the
process is carried out. The quanta of the field itself are not exempt.

A. Which couplings does Lorentz invariance allow for helicity 1 to 4?
B. A massless scalar leaves no such trace of light.
C. Spin 1 can be blinded: opposite charges moving together.
D. What exactly does each field make public?
E. Attraction, bending of light, and the case d = 2.
F. Why the pole matters, and how large the trace is in practice.

Run: python -B -X utf8 verification/probes_opus/t007_publicity_gravity.py
"""
import itertools
import math

import numpy as np

rng = np.random.default_rng(7)
ETA = np.diag([-1.0, 1, 1, 1])
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


def dot(a, b):
    return a @ ETA @ b


def direction():
    v = rng.normal(size=3)
    return v / np.linalg.norm(v)


def momentum(m, p):
    return np.array([math.sqrt(m * m + p @ p), *p])


def boost(p, v):
    g, v2 = 1 / math.sqrt(1 - v @ v), v @ v
    b = v @ p[1:]
    return np.array([g * (p[0] + b), *(p[1:] + ((g - 1) * b / v2 + g * p[0]) * v)])


def two_to_two(m1, m2, m3, m4):
    """Random momenta for 1 + 2 -> 3 + 4."""
    E = max(m1 + m2, m3 + m4) + rng.uniform(0.5, 3)
    k = lambda a, b: math.sqrt((E**2 - (a + b) ** 2) * (E**2 - (a - b) ** 2)) / (2 * E)
    n, u, v = direction(), direction(), 0.5 * direction()
    ps = [momentum(m1, k(m1, m2) * n), momentum(m2, -k(m1, m2) * n),
          momentum(m3, k(m3, m4) * u), momentum(m4, -k(m3, m4) * u)]
    return [boost(p, v) for p in ps]


# ---------------------------------------------------------------- A
print("A. Couplings allowed by Lorentz invariance (Weinberg's condition)")
MASS = {"e": 1.0, "mu": 2.0, "light": 0.0, "dark": 1.5}
NAMES = list(MASS)


def allowed(h, processes):
    """Dimension and basis of couplings g with sum(+-) g_a p_a^(h-1) = 0 in every process.
    A process is ((in, in), (out, out)); a bar marks an antiparticle, whose coupling is (-1)^h g."""
    rows = []
    for (a, b), (c, d) in processes:
        for _ in range(4):
            ps = two_to_two(*(MASS[x.strip("~")] for x in (a, b, c, d)))
            T = np.zeros((4 ** (h - 1), len(NAMES)))
            for sign, x, p in zip((-1, -1, 1, 1), (a, b, c, d), ps):
                t = np.ones(1)
                for _ in range(h - 1):
                    t = np.kron(t, p)
                T[:, NAMES.index(x.strip("~"))] += sign * ((-1) ** h if "~" in x else 1) * t
            rows.append(T)
    M = np.vstack(rows)
    s, vt = np.linalg.svd(M)[1:]
    return vt[np.sum(s > 1e-9 * max(1, s[0])):]


elastic = lambda a, b: ((a, b), (a, b))
visible = [elastic("e", "mu"), elastic("e", "light"), elastic("mu", "light"), (("e", "e~"), ("light", "light"))]
linked = visible + [elastic("dark", "e")]
sizes = {h: len(allowed(h, linked)) for h in (1, 2, 3, 4)}
print("      free couplings when all four species can meet:", ", ".join(f"spin {h}: {n}" for h, n in sizes.items()))
check("spin 1: charges are free, but light has none", sizes[1] == 3 and np.allclose(allowed(1, linked)[:, NAMES.index("light")], 0))
g2 = allowed(2, linked)
check("spin 2: one coupling, the same for every species", sizes[2] == 1 and np.ptp(g2[0]) < 1e-9)
check("spin 3 and 4: no coupling at all", sizes[3] == 0 and sizes[4] == 0)
split = allowed(2, visible)
check("a sector that never meets the others may keep its own value, even zero", len(split) == 2)
check("control: one process linking it, such as graviton exchange, removes that freedom", len(allowed(2, visible + [elastic("light", "dark")])) == 1)

# ---------------------------------------------------------------- B
print("B. Extra soft scalar emitted by an outgoing particle: does the amplitude have a 1/omega pole?")
GAMMA = [np.kron(np.diag([1, -1]), np.eye(2)).astype(complex)]
for s in (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])):
    GAMMA.append(np.kron(np.array([[0, 1], [-1, 0]]), s))
slash = lambda p: p[0] * GAMMA[0] - sum(p[i] * GAMMA[i] for i in (1, 2, 3))   # metric (+,-,-,-)
NQ, NP = direction(), direction()


def scalar_leg(omega, m):
    p, q = momentum(m, 2 * NP), omega * np.array([1, *NQ])
    return 1 / (-2 * dot(p, q))


def light_leg(omega):
    """phi F F vertex, photon propagator, then an arbitrary conserved source."""
    k, q = 2 * np.array([1, *NP]), omega * np.array([1, *NQ])
    kk = k + q
    e = np.cross(NP, [0.3, -0.5, 0.8])
    e = np.array([0, *(e / np.linalg.norm(e))])
    src = np.array([0.0, 0.7, -0.2, 0.5])
    src = src + np.array([(src[1:] @ kk[1:]) / kk[0], 0, 0, 0])                # makes kk . src = 0
    return (dot(k, kk) * dot(e, src) - dot(k, src) * dot(kk, e)) / dot(kk, kk)


def fermion_leg(omega, m):
    p, q = momentum(m, 2 * NP), omega * np.array([1, *NQ])
    u = (slash(p) + m * np.eye(4)) @ np.array([1, 0.3, 0.2, -0.5])
    ubar = u.conj() @ GAMMA[0]
    return np.linalg.norm(ubar @ (slash(p + q) + m * np.eye(4)) / (-2 * dot(p, q)))


power = lambda f: math.log(abs(f(1e-5)) / abs(f(1e-4))) / math.log(0.1)
P = {"massive scalar particle": power(lambda w: scalar_leg(w, 1.0)), "massive fermion": power(lambda w: fermion_leg(w, 1.0)),
     "massless fermion": power(lambda w: fermion_leg(w, 0.0)), "light": power(light_leg)}
print("      amplitude ~ omega^n: " + ", ".join(f"{k}: n = {v:+.2f}" for k, v in P.items()))
check("massive particles: pole", abs(P["massive scalar particle"] + 1) < 1e-2 and abs(P["massive fermion"] + 1) < 1e-2)
check("light and massless fermions: no pole", abs(P["light"]) < 1e-2 and abs(P["massless fermion"]) < 1e-2)
c3 = rng.normal(size=(3, 3, 3))
c3 = sum(np.transpose(c3, s) for s in itertools.permutations(range(3))) / 6
lowest = min(np.einsum("ijk,i,j,k", c3, n, n, n) for n in (direction() for _ in range(2000)))
check("cubic couplings among massless scalars always make the vacuum unstable", lowest < 0)

# ---------------------------------------------------------------- C
print("C. Two pairs fly apart along +-z and are turned to +-x; each pair holds charge +1 and -1")
mu_, w_ = np.polynomial.legendre.leggauss(80)
ph_ = (np.arange(80) + 0.5) * 2 * np.pi / 80
MU, PH = (x.ravel() for x in np.meshgrid(mu_, ph_, indexing="ij"))
SI = np.sqrt(1 - MU**2)
N = np.stack([np.ones_like(MU), SI * np.cos(PH), SI * np.sin(PH), MU])
W = np.repeat(w_, 80) * 2 * np.pi / 80


def trace_strength(h, legs):
    """Angular integral of the squared soft factor. legs: (sign * coupling, momentum)."""
    if h == 1:
        S = sum(c * p[:, None] / (p[0] - p[1:] @ N[1:]) for c, p in legs)
        return float(W @ (S[1:] ** 2).sum(0) - W @ S[0] ** 2)
    S = sum(c * np.einsum("a,b,x->abx", p, p, 1 / (p[0] - p[1:] @ N[1:])) for c, p in legs)
    low = np.einsum("ac,bd,cdx->abx", ETA, ETA, S)
    return float(W @ ((S * low).sum((0, 1)) - np.einsum("ab,abx->x", ETA, S) ** 2 / 2))


def pair_legs(theta, charges):
    v, out, total = 0.9, [], np.zeros(4)
    for (axis, sign), way in itertools.product(((3, -1), (1, 1)), (1, -1)):
        for half, q in zip((theta / 2, -theta / 2), charges):
            d = np.zeros(3)
            d[axis - 1], d[1] = way * math.cos(half), math.sin(half)
            p = np.array([1, *(v * d)])
            out.append((sign * q, p))
            total += sign * p
    assert np.allclose(total, 0), "momentum must be conserved"
    return out


# two unit-energy bodies at speed 0.6 made from one at rest; 0.099160 is Weinberg's formula (see t005)
known = [(1, np.array([1, 0, 0, 0.6])), (1, np.array([1, 0, 0, -0.6])), (-1, np.array([2.0, 0, 0, 0]))]
check("spin-2 trace agrees with Weinberg's formula", abs(trace_strength(2, known) / (2 * math.pi**2) - 0.099160) < 1e-6)
rows = [(t, trace_strength(1, pair_legs(t, (1, -1))), trace_strength(2, pair_legs(t, (1, 1)))) for t in (0.1, 0.01, 0.001)]
for t, a, b in rows:
    print(f"      opening angle {t:5.3f}: spin-1 trace {a:.1e}, spin-2 trace {b:.3f}")
seen = trace_strength(1, pair_legs(0.001, (1, 1)))
print(f"      for comparison, equal charges at 0.001: spin-1 trace {seen:.1f}")
check("spin 1: the trace falls as the angle squared, so it can be made as small as you like",
      all(abs(rows[i][1] / rows[i + 1][1] / 100 - 1) < 0.05 for i in (0, 1)) and rows[2][1] < 1e-4 * seen)
check("spin 2: the trace does not change", abs(rows[2][2] / rows[0][2] - 1) < 0.02 and rows[2][2] > 1)
check("control: equal charges are visible to spin 1", seen > 1)

# ---------------------------------------------------------------- D
print("D. Which changes leave no trace at all?")


def trace_matrix(h, ps):
    """Helicity-h soft factor of each momentum in 600 directions."""
    rows = []
    for _ in range(600):
        n = direction()
        a = np.cross(n, direction())
        a /= np.linalg.norm(a)
        eps = (a + 1j * np.cross(n, a)) / math.sqrt(2)
        assert abs(eps @ n) < 1e-12 and abs(eps @ eps) < 1e-12, "polarization must be transverse and circular"
        rows.append([(eps @ p[1:]) ** h / (p[0] - n @ p[1:]) for p in ps])
    M = np.array(rows)
    return np.vstack([M.real, M.imag])


def blind(h, ps):
    """Dimension of the changes c (respecting the conservation law) with zero trace."""
    law = np.ones((1, len(ps))) if h == 1 else np.array(ps).T
    s, vt = np.linalg.svd(law)[1:]
    free = vt[np.sum(s > 1e-10):].T
    s = np.linalg.svd(trace_matrix(h, ps) @ free, compute_uv=False)
    return int(np.sum(s < 1e-9 * s[0]))


ps = [momentum(rng.uniform(0.5, 2), rng.uniform(0.3, 2) * direction()) for _ in range(8)]
ps += [momentum(0.0, rng.uniform(0.3, 2) * direction()) for _ in range(4)]
check("spin 2, twelve different velocities: nothing is hidden", blind(2, ps) == 0)
check("spin 2: only a reshuffle within one velocity is hidden", blind(2, ps + [1.7 * ps[0]]) == 1 and blind(2, ps + [0.6 * ps[9]]) == 1)
check("spin 1 likewise shows charge per velocity, not energy", blind(1, ps) == 0 and blind(1, ps + [1.7 * ps[0]]) == 1)

# ---------------------------------------------------------------- E
print("E. Force between two bodies from one exchanged quantum (energy per product of energies)")


def static_force(h, p1, p2, D=4):
    """Sign convention: negative = attraction. Unit couplings (mass for the scalar)."""
    m1, m2 = (max(-dot(p, p), 0) for p in (p1, p2))
    top = {0: -m1 * m2 if h == 0 else 0, 1: -dot(p1, p2), 2: -(dot(p1, p2) ** 2 - m1 * m2 / (D - 2))}[h]
    return top / (p1[0] * p2[0])


rest, ray = np.array([1.0, 0, 0, 0]), np.array([1.0, 1.0, 0, 0])
F = {h: static_force(h, rest, rest) for h in (0, 1, 2)}
check("like attracts like for spin 0 and 2, repels for spin 1", F[0] < 0 < F[1] and F[2] < 0)
check("light is ignored by the scalar and bent twice the Newtonian amount by spin 2",
      static_force(0, rest, ray) == 0 and abs(static_force(2, rest, ray) / F[2] - 2) < 1e-12)
check("d = 2: spin 2 gives no force between bodies at rest", static_force(2, rest, rest, D=3) == 0)

# ---------------------------------------------------------------- F
print("F. Doing it gently, and the size of the trace")


def quanta(n, slow, wait):
    """Integral of omega^(2n+1) from 1/wait to 1/slow."""
    return math.log(wait / slow) if n == -1 else (slow ** -(2 * n + 2) - wait ** -(2 * n + 2)) / (2 * n + 2)


with_pole = [quanta(-1, s, 1e6 * s) for s in (1, 1e3)]
without = [quanta(0, s, 1e6 * s) for s in (1, 1e3)]
check("with a pole, going slowly does not help; without one, the trace disappears", with_pole[0] == with_pole[1] and without[1] < 1e-5 * without[0])
E_PL_EV = 1.220890e28
per_efold = 3.53 / E_PL_EV**2
print(f"      1 eV of light: {per_efold:.1e} gravitons per e-fold of waiting; one graviton needs a wait of e^({1 / per_efold:.0e})")
check("one graviton from 1 eV light needs more than 1e55 e-folds", 1e55 < 1 / per_efold < 1e56)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
