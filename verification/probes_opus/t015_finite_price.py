"""Turn 15 (Opus): does Law 0 force a finite entropy price eta, that is G > 0?

A. A free field without gravity: a sharp cut has infinite entropy, but everything a viewpoint with finite
   energy and finite resolution can find is finite.
B. Which constraint tames the entropy (gives the algebra a trace)? Only one that generates the vacuum's own
   thermal flow. Gravity does not appear in the calculation.
C. The strengthened Law 0 needs ever larger holdings. How many rounds fit into a de Sitter horizon, and which
   futures leave room? (Machine-checked counterpart: proofs/agda/Opus/HorizonGrowth.agda.)

Run: python -B -X utf8 verification/probes_opus/t015_finite_price.py
"""
import math

import mpmath as mp
import numpy as np
from scipy.integrate import quad

rng = np.random.default_rng(15)
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. Free field on a ring of length 20, mass 0.2, no gravity")
RING, MASS = 20.0, 0.2


def vacuum(n):
    """Vacuum correlations <qq> and <pp> on n sites; the spacing is RING / n."""
    eps = RING / n
    k = 2 * np.pi * np.arange(n // 2 + 1) / n
    om = np.sqrt((2 * np.sin(k / 2) / eps) ** 2 + MASS**2)
    return eps, np.fft.irfft(0.5 / om, n), np.fft.irfft(0.5 * om, n)


def entropy(X, P):
    L = np.linalg.cholesky(X)
    nu = np.sqrt(np.maximum(np.linalg.eigvalsh(L.T @ P @ L), 0.25))
    lo = np.maximum(nu - 0.5, 1e-300)
    return float(((nu + 0.5) * np.log(nu + 0.5) - (nu - 0.5) * np.log(lo)).sum())


def region(n, *spans):
    eps, x, p = vacuum(n)
    s = np.concatenate([np.arange(round(a / eps), round(b / eps)) for a, b in spans])
    d = np.abs(s[:, None] - s[None, :])
    return (s + 0.5) * eps, x[d], p[d], eps


def bump(x, strength=0.5):
    return math.sqrt(strength) * np.exp(-(((x - 1.5) / 0.4) ** 2))


sizes = (200, 400, 800, 1600)
sharp, extra, shared = [], [], []
for n in sizes:
    x, X, P, eps = region(n, (0, 10))
    f = bump(x) * math.sqrt(eps)
    S0 = entropy(X, P)
    sharp.append(S0)
    extra.append(entropy(X + np.outer(f, f), P) - S0)                        # field shifted by random multiples of f
    A, B = (0, 3), (3.4, 6.4)
    shared.append(sum(entropy(*region(n, s)[1:3]) for s in (A, B)) - entropy(*region(n, A, B)[1:3]))
grad = lambda x: (bump(x + 1e-5) - bump(x - 1e-5)) / 2e-5
cost = 2 * math.pi * quad(lambda x: x * 0.5 * (grad(x) ** 2 + MASS**2 * bump(x) ** 2), 0, 10)[0]
print("      spacing                                  " + "".join(f"{RING / n:>10.4f}" for n in sizes))
print("      entropy of a sharp cut                   " + "".join(f"{v:>10.4f}" for v in sharp))
print("      extra entropy of an excitation           " + "".join(f"{v:>10.4f}" for v in extra))
print("      information shared across a gap of 0.4   " + "".join(f"{v:>10.4f}" for v in shared))
steps = np.diff(sharp)
check("a sharp cut has no finite entropy: each halving of the spacing adds (1/3) ln 2", np.all(np.abs(steps - math.log(2) / 3) < 2e-3),
      ", ".join(f"{v:.4f}" for v in steps))
check("the extra entropy of a finite-energy excitation settles", abs(extra[-1] - extra[-2]) < 1e-3 * extra[-1])
check("and stays below its boost-energy cost, with no G anywhere", 0 < extra[-1] < cost, f"{extra[-1]:.3f} < {cost:.3f} nats")


def exact_cost(n=100, digits=300):
    """Cost of a unit bump from the region's own vacuum Hamiltonian (Casini-Huerta), in high precision, and the
    extra entropy per unit strength of a bump so weak that both must agree."""
    mp.mp.dps = digits
    eps, half = mp.mpf(RING) / n, n // 2
    om = [mp.sqrt((2 * mp.sin(mp.pi * k / n) / eps) ** 2 + mp.mpf(MASS) ** 2) for k in range(n)]
    cos = [mp.cos(2 * mp.pi * k / n) for k in range(n)]
    xv = [sum(cos[k * d % n] / om[k] for k in range(n)) / (2 * n) for d in range(half)]
    pv = [sum(cos[k * d % n] * om[k] for k in range(n)) / (2 * n) for d in range(half)]
    X, P = (mp.matrix(half, half) for _ in range(2))
    for a in range(half):
        for b in range(half):
            X[a, b], P[a, b] = xv[abs(a - b)], pv[abs(a - b)]
    f = mp.matrix([mp.sqrt(mp.mpf("0.5") * eps) * mp.exp(-(((a + mp.mpf("0.5")) * eps - mp.mpf("1.5")) / mp.mpf("0.4")) ** 2) for a in range(half)])

    def modes(X):
        L = mp.cholesky(X)
        w, U = mp.eigsy(L.T * P * L)
        return L, [mp.sqrt(v) for v in w], U

    S = lambda nus: sum((v + 0.5) * mp.log(v + 0.5) - (v - 0.5) * mp.log(v - 0.5) for v in nus)
    L, nu, U = modes(X)
    y = U.T * mp.lu_solve(L, f)
    K = sum(nu[a] / 2 * mp.log((nu[a] + 0.5) / (nu[a] - 0.5)) * y[a] ** 2 for a in range(half))
    tiny = mp.mpf(10) ** (-digits // 2 - 5)
    return float(K), float((S(modes(X + tiny * (f * f.T))[1]) - S(nu)) / tiny)


R = RING / (2 * math.pi)                                                # for half of a ring the weight x becomes R sin(x / R)
inner = 2 * math.pi * quad(lambda x: R * math.sin(x / R) * 0.5 * (grad(x) ** 2 + MASS**2 * bump(x) ** 2), 0, 10)[0]
(exact, weak), (finer, _) = exact_cost(), exact_cost(160)
check("control: for a very weak excitation the extra entropy equals the exact cost", abs(weak / exact - 1) < 1e-3, f"{weak:.4f} and {exact:.4f}")
check("control: the exact cost approaches the boost-energy formula as the spacing shrinks",
      abs(finer / inner - 1) < 0.03 and abs(finer / inner - 1) < 0.6 * abs(exact / inner - 1), f"{exact:.2f}, {finer:.2f} towards {inner:.2f}")
check("information across a finite gap settles too", abs(shared[-1] - shared[-2]) < 5e-3 * shared[-1])
wide = [sum(entropy(*region(800, s)[1:3]) for s in ((0, 3), (3 + g, 6 + g))) - entropy(*region(800, (0, 3), (3 + g, 6 + g))[1:3]) for g in (0.8, 0.4, 0.2, 0.1)]
check("control: it grows without limit as the gap closes", np.all(np.diff(wide) > 0.1), ", ".join(f"{v:.2f}" for v in wide))

# ---------------------------------------------------------------- B
print("B. Observables that respect a constraint 'charge of the region + clock reading = fixed'")
energy, charge, clock = np.array([1, 1, 2]), np.array([1, -1, 0]), np.arange(9)
bits = np.array([[i >> j & 1 for j in range(3)] for i in range(8)])
E, Q = bits @ energy, bits @ charge


def failure(generator, weight, trials=20):
    """Largest |t(ab) - t(ba)| / scale for random a, b that commute with generator + clock, t(a) = Tr(weight a)."""
    total = (generator[:, None] + clock[None, :]).ravel()
    keep = total[:, None] == total[None, :]
    worst = 0.0
    for _ in range(trials):
        a, b = (np.where(keep, rng.normal(size=keep.shape), 0) for _ in range(2))
        ab, ba = np.trace(weight[:, None] * (a @ b)), np.trace(weight[:, None] * (b @ a))
        worst = max(worst, abs(ab - ba) / np.sqrt(np.trace(weight[:, None] * (a @ a.T)) * np.trace(weight[:, None] * (b @ b.T))))
    return worst


vac = np.exp(-E) / np.exp(-E).sum()                                    # vacuum seen by the region: thermal in the boost energy
boost = failure(E, (vac[:, None] * np.exp(-clock)[None, :]).ravel())
gauge = min(failure(Q, (vac[:, None] * np.exp(-c * clock)[None, :]).ravel()) for c in np.linspace(-3, 3, 61))
check("boost energy + clock: the vacuum gives a trace, so entropies are defined", boost < 1e-12, f"{boost:.0e}")
check("electric charge + clock: it does not, for any clock temperature", gauge > 1e-2, f"at best {gauge:.2f}")
mixed = failure(E + 2 * Q, (vac[:, None] * np.exp(-clock)[None, :]).ravel())
check("control: adding charge to the boost energy spoils it", mixed > 1e-2, f"{mixed:.2f}")

# ---------------------------------------------------------------- C
print("C. Room for the holdings that the strengthened Law 0 demands")
H0, OL = 67.4e3 / 3.0857e22, 0.685
PLANCK_T = 5.391247e-44
nats = math.pi / (H0 * PLANCK_T) ** 2 / OL                              # final horizon entropy, 3 pi / Lambda
radius = 2.99792458e8 / (H0 * math.sqrt(OL))
check("control: the horizon entropy equals area / (4 G hbar / c^3)",
      abs(4 * math.pi * radius**2 / (4 * 6.67430e-11 * 1.054571817e-34 / 2.99792458e8**3) / nats - 1) < 1e-3)
print(f"      final de Sitter horizon for today's Lambda: {nats:.2e} nats")
need = [0.0]                                                           # bits to name one member: 0, 1, 2, 4, 16, 65536, 2^65536
for _ in range(6):
    need.append(2.0 ** need[-1] if need[-1] < 1000 else math.inf)
need[0:7] = [0, 1, 2, 4, 16, 65536, None]
fit = [n for n in need if n is not None and n * math.log(2) < nats]
log10_next = 65536 * math.log10(2)                                    # log10 of the bits for the next type
print(f"      bits needed, round by round: {', '.join(str(n) for n in need[:6])}, then 10^{log10_next:.0f}")
check("six rounds fit into that horizon, the seventh never does", len(fit) == 6 and log10_next > math.log10(nats / math.log(2)))
check("doubling or halving the horizon a hundred times over changes nothing", 65536 * math.log(2) < nats / 2**100 and log10_next > math.log10(nats * 2.0**100))
print(f"      without a final horizon (area ~ t^2) the seventh round needs t of order 10^{log10_next / 2:.0f} Planck times")


def event_horizon(a, w):
    """Area of the event horizon relative to c^2/H0^2 (flat, matter 0.315, dark energy with constant w)."""
    f = lambda u: 1 / math.sqrt(0.315 * math.exp(-3 * u) + 0.685 * math.exp(-3 * (1 + w) * u)) * math.exp(-u)
    u0 = math.log(a)
    r = math.exp(u0) * quad(f, u0, u0 + 60 / max(0.2, -(1 + 3 * w) / 2), limit=500)[0]
    return 4 * math.pi * r * r


stages = (1.0, 1e2, 1e4, 1e6)
print("      event-horizon area at scale factor 1, 10^2, 10^4, 10^6:")
rows = {w: [event_horizon(a, w) for a in stages] for w in (-1.0, -0.99, -0.95, -0.8)}
for w, v in rows.items():
    print(f"        w = {w:5.2f}: " + ", ".join(f"{x:.3g}" for x in v))
check("control: with w = -1 it approaches 4 pi / 0.685", abs(rows[-1.0][-1] / (4 * math.pi / 0.685) - 1) < 1e-6)
check("with w = -1 it stops growing", abs(rows[-1.0][-1] / rows[-1.0][-2] - 1) < 1e-6)
check("with any constant w above -1 it grows without limit, as a^(3 (1 + w))",
      all(abs(math.log(rows[w][-1] / rows[w][-2]) / math.log(100) / (3 * (1 + w)) - 1) < 0.02 for w in rows if w > -1))
turn = lambda lam, om=0.315: (om / lam) ** (1 / 3)
life = 2 * quad(lambda s: 2 * s * turn(0.1) / math.sqrt(0.315 / (turn(0.1) * (1 - s * s)) - 0.1 * (turn(0.1) * (1 - s * s)) ** 2), 0, 1)[0]
check("a negative cosmological constant ends the universe in finite time", abs(life / (2 * math.pi / (3 * math.sqrt(0.1))) - 1) < 1e-6,
      f"{life:.2f} Hubble times for -0.1")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
