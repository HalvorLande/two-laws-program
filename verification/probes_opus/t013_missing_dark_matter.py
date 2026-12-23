"""Turn 13 (Opus): is 5-10% missing dark matter already excluded by growth and lensing data?

A. How much dark matter must go, and when: decay, or particles that get lighter (coupling beta).
B. What that does to CMB lensing, galaxy velocities and weak lensing.
C. Comparison with published measurements, with one shared CMB amplitude, and what still fits.

Linear theory, smooth dark energy, expansion history fixed to DESI's w0-wa posterior means.
Run: python -B -X utf8 verification/probes_opus/t013_missing_dark_matter.py
"""
import math

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.special import iv, ivp, kv, kvp

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


# DESI DR2 posterior means (arXiv:2503.14738) and the recalibrated DES sample (arXiv:2511.07517, Omega_m by hand).
FITS = {"DESI+CMB": (-0.42, -1.75, 0.353), "+Pantheon+": (-0.838, -0.62, 0.311), "+Union3": (-0.667, -1.09, 0.328),
        "+DESY5 (old)": (-0.752, -0.86, 0.319), "+DES recalibrated": (-0.803, -0.72, 0.315)}
LCDM = (-1.0, 0.0, 0.315)
WM, WB, WR = 0.1424, 0.0224, 4.18e-5                # physical densities today, shared by all models (set by the CMB)
Z0 = 1100.0


def background(fit):
    """All densities in units of (100 km/s/Mpc)^2 * 3 / (8 pi G)."""
    w0, wa, om = fit
    h2 = WM / om
    lam = h2 - WM - WR

    def f(N):
        a = np.exp(N)
        de = lam * a ** (-3 * (1 + w0 + wa)) * np.exp(-3 * wa * (1 - a))
        w = w0 + wa * (1 - a)
        b, d, r = WB * a**-3, (WM - WB) * a**-3, WR * a**-4
        E2 = b + d + r + de
        return a, b, d, de, w, E2, -0.5 * (3 * (b + d) + 4 * r + 3 * (1 + w) * de) / E2
    return f


GRID = np.linspace(-math.log(1 + Z0), 0, 6001)


def decay(fit):
    """Least loss: the true dark energy sits at rho + p = 0 while the fit is phantom, and nothing flows back."""
    a, b, d, de, w, E2, hp = background(fit)(GRID)
    return np.minimum.accumulate(1 + np.minimum((1 + w) * de, 0) / d)


def steady(fit):
    """Dark matter decaying at one constant rate, the smallest that never falls short of the least loss."""
    E = np.sqrt(background(fit)(GRID)[5])
    t = np.concatenate([[0], np.cumsum(np.diff(GRID) * 0.5 * (1 / E[1:] + 1 / E[:-1]))])
    late = GRID > -math.log(20)
    rate = np.max(-np.log(decay(fit)[late]) / t[late])
    return np.exp(-rate * t), 9.778 / rate                     # share left, lifetime in 10^9 years


def lighter(fit, beta, zi):
    """Dark-matter mass falls as exp(-beta * field). The field has just the kinetic energy that keeps the
    expansion history: (d field / dN)^2 = 3 X, X = [(1 + w) de + d (1 - F)] / E2. It starts to roll at zi.
    A field at rest feels a changing push from thinning dark matter, so it can rest only while beta = 0. Hence two
    consistent cases: beta constant with zi at recombination ("always on"), or beta switched on at zi ("late").
    Returns F on the grid, or None if X turns negative (no healthy field)."""
    f = background(fit)

    def X(N, F):
        a, b, d, de, w, E2, hp = f(N)
        return ((1 + w) * de + d * (1 - F)) / E2

    Ni = -math.log(1 + zi)
    a, b, d, *_, E2, hp = f(Ni)
    N1 = Ni + 0.02
    F1 = 1 - 0.75 * beta**2 * d / E2 * 0.02**2
    if X(N1, F1) <= 0:
        return None
    stop = lambda N, y: X(N, y[0])
    stop.terminal = True
    s = solve_ivp(lambda N, y: [-beta * y[0] * math.sqrt(3 * max(X(N, y[0]), 0))], (N1, 0), [F1], events=stop,
                  rtol=1e-8, atol=1e-11, max_step=0.02, dense_output=True)
    if s.status == 1:
        return None
    return np.where(GRID < N1, 1.0, s.sol(np.maximum(GRID, N1))[0])


def latest_start(fit, beta):
    if lighter(fit, beta, EARLY) is None:
        return None
    lo, hi = 0.3, EARLY
    for _ in range(30):
        mid = math.sqrt(lo * hi)
        lo, hi = (lo, mid) if lighter(fit, beta, mid) is not None else (mid, hi)
    return hi


EARLY = Z0 * 0.97


def weakest_coupling(fit):
    lo, hi = 1e-3, 1.0
    for _ in range(22):
        mid = math.sqrt(lo * hi)
        lo, hi = (lo, mid) if lighter(fit, mid, EARLY) is not None else (mid, hi)
    return hi


class Model:
    """Growth of baryons and dark matter; frac = share of dark matter left; coupling beta, on since redshift zi,
    adds force and drag."""

    def __init__(self, fit, frac=None, beta=0.0, zi=Z0):
        self.fit, self.f = fit, background(fit)
        frac = np.ones_like(GRID) if frac is None else frac
        slope = np.gradient(np.log(frac), GRID)
        self.F = lambda N: np.interp(N, GRID, frac)
        pull, on = 1 + 2 * beta**2, -math.log(1 + zi)

        def rhs(N, y):
            a, b, d, de, w, E2, hp = self.f(N)
            src_b, src_d = b / E2 * y[0], d * self.F(N) / E2 * y[2]
            drag = np.interp(N, GRID, slope) if beta else 0.0
            return [y[1], -(2 + hp) * y[1] + 1.5 * (src_b + src_d), y[3], -(2 + hp + drag) * y[3] + 1.5 * (src_b + (pull if N >= on else 1.0) * src_d)]

        a0, aeq = 1 / (1 + Z0), WR / WM
        start = [a0 + 2 * aeq / 3, a0] * 2
        self.y = solve_ivp(rhs, (GRID[0], 0), start, rtol=1e-8, atol=1e-12, max_step=0.02, dense_output=True).sol
        z = np.concatenate([np.linspace(0, 5, 1500), np.geomspace(5.01, 1089, 900)])
        rate = np.sqrt(self.f(-np.log(1 + z))[5])
        steps = np.diff(z) * 0.5 * (1 / rate[1:] + 1 / rate[:-1]) * 2997.92
        self.z, self.chi = z, np.concatenate([[0], np.cumsum(steps)])                                # Mpc

    def clump(self, z):
        """a^3 times the clumped matter density: what lensing sees."""
        N = -np.log(1 + np.asarray(z, float))
        y = self.y(N)
        return WB * y[0] + (WM - WB) * self.F(N) * y[2]

    def velocity(self, z):
        """Growth rate times amplitude of the total matter: what redshift-space distortions see."""
        N = -np.log(1 + np.asarray(z, float))
        y = self.y(N)
        d = (WM - WB) * self.F(N)
        return (WB * y[1] + d * y[3]) / (WB + d)

    def lensing(self, ell, weight):
        """Limber convergence power in linear theory; weight(z, chi) = lensing efficiency."""
        z, chi = self.z[1:], self.chi[1:]
        g = self.clump(z) * (1 + z) * chi * weight(z, chi, self)
        return np.array([np.trapezoid(g**2 * power(l / chi) / chi**2, chi) for l in ell])


def power(k):
    """Shape of the linear matter power spectrum (Eisenstein-Hu, no wiggles), k in 1/Mpc."""
    s = 44.5 * math.log(9.83 / WM) / math.sqrt(1 + 10 * WB**0.75)
    al = 1 - 0.328 * math.log(431 * WM) * WB / WM + 0.38 * math.log(22.3 * WM) * (WB / WM) ** 2
    q = k * (2.7255 / 2.7) ** 2 / (WM * (al + (1 - al) / (1 + (0.43 * k * s) ** 4)))
    L = np.log(2 * math.e + 1.8 * q)
    return k**0.965 * (L / (L + (14.2 + 731 / (1 + 62.5 * q)) * q * q)) ** 2


ref = Model(LCDM)
cmb_eff = lambda z, chi, m: 1 - chi / m.chi[-1]


def sigma8():
    """Absolute check of the machinery: amplitude 2.1e-9 at k = 0.05 / Mpc should give sigma8 near 0.81."""
    h, unit = math.sqrt(WM / LCDM[2]), (100 / 299792.458) ** 2
    grow = float(ref.clump(0.0)) / WM
    amp = lambda k: 2 * math.pi**2 / k**3 * 2.1e-9 * (0.4 * k * k / (WM * unit) * grow) ** 2 * power(k) / k**0.965 * (k / 0.05) ** -0.035
    window = lambda x: 3 * (math.sin(x) - x * math.cos(x)) / x**3
    return math.sqrt(quad(lambda u: math.exp(3 * u) * amp(math.exp(u)) * window(math.exp(u) * 8 / h) ** 2 / (2 * math.pi**2), -9, 2.5, limit=400)[0])


s8 = sigma8()
check("control: sigma8 of standard cosmology comes out right", abs(s8 / 0.81 - 1) < 0.03, f"{s8:.3f}")
grow_int = lambda a: 1 / (a * math.sqrt(0.315 / a**3 + 0.685 - 9.2e-5 + 9.2e-5 / a**4)) ** 3
exact = 2.5 * 0.315 * quad(grow_int, 1e-9, 1)[0]
check("control: growth of standard cosmology matches the integral formula", abs(float(ref.clump(0.0)) / WM / exact - 1) < 0.005)
star = [Model(f).chi[-1] for f in FITS.values()]
check("control: every fit keeps the distance to the CMB", max(abs(s / ref.chi[-1] - 1) for s in star) < 0.006,
      ", ".join(f"{100 * (s / ref.chi[-1] - 1):+.2f}%" for s in star))



def bessel_control(slope=-0.15, beta=0.3, span=4.0):
    """Matter-only universe whose dark matter gets lighter as exp(slope N): the growth equation
    y'' + (1/2 + slope) y' = 1.5 (1 + 2 beta^2) exp(slope N) y has a Bessel-function solution."""
    global WB, WR, GRID
    keep = WB, WR, GRID
    WB, WR, GRID = 1e-12, 1e-12, np.linspace(-math.log(1 + Z0), 0, 6001)
    x = GRID - GRID[0]
    m = Model((-1.0, 0.0, 1 - 1e-9), np.exp(slope * x), beta)
    got = float(m.y(GRID[0] + span)[2] / m.y(GRID[0])[2])
    WB, WR, GRID = keep
    A, B, nu = 0.5 + slope, 1.5 * (1 + 2 * beta**2), (0.5 + slope) / abs(slope)
    u = lambda n: 2 / abs(slope) * math.sqrt(B) * math.exp(slope * n / 2)
    val = lambda fn, n: math.exp(-A * n / 2) * fn(nu, u(n))
    der = lambda fn, dfn, n: math.exp(-A * n / 2) * (-A / 2 * fn(nu, u(n)) + dfn(nu, u(n)) * u(n) * slope / 2)
    c = np.linalg.solve([[val(iv, 0), val(kv, 0)], [der(iv, ivp, 0), der(kv, kvp, 0)]], [1.0, 1.0])
    return got / (c[0] * val(iv, span) + c[1] * val(kv, span)) - 1


off = bessel_control()
check("control: loss, drag and extra force reproduce an exact solution", abs(off) < 1e-4, f"{off:.0e}")
seen = ref.z[1:][np.searchsorted(np.cumsum(np.gradient(ref.chi[1:]) * (ref.clump(ref.z[1:]) * (1 + ref.z[1:]) * cmb_eff(0, ref.chi[1:], ref)) ** 2
                 * power(200 / ref.chi[1:])) / np.sum(np.gradient(ref.chi[1:]) * (ref.clump(ref.z[1:]) * (1 + ref.z[1:]) * cmb_eff(0, ref.chi[1:], ref)) ** 2
                 * power(200 / ref.chi[1:])), 0.5)]
check("control: half of the CMB lensing signal comes from beyond z = 1 to 3", 1 < seen < 3, f"median z = {seen:.1f}")

# ---------------------------------------------------------------- A
print("A. Dark matter that must go")
rate0 = float(ref.velocity(0.0) / (ref.clump(0.0) / WM))
check("control: growth rate of standard cosmology is close to Omega_m^0.55", abs(rate0 / 0.315**0.55 - 1) < 0.01, f"{rate0:.3f}")
check("control: a constant decay rate never loses less than the minimum",
      all(np.max((steady(f)[0] - decay(f))[GRID > -math.log(20)]) < 1e-9 for f in FITS.values()))
loss, soft = {}, {}
for name, fit in FITS.items():
    loss[name] = decay(fit)
    b0 = weakest_coupling(fit)
    soft[name] = {}
    for b in (1.02 * b0, 0.1, 0.15, 0.2):
        soft[name][b, "always"] = lighter(fit, b, EARLY), EARLY
        zi = latest_start(fit, b)
        soft[name][b, "late"] = lighter(fit, b, zi), zi
    at = lambda F, z: 100 * (1 - np.interp(-math.log(1 + z), GRID, F))
    print(f"      {name:20s} decay: {at(loss[name], 0.8):4.1f}% at z = 0.8, {at(loss[name], 0):4.1f}% today | lighter particles need beta >= {b0:.3f}; "
          "loss today " + ", ".join(f"{b:.2f} {c}: {at(F, 0):.1f}%" for (b, c), (F, zi) in soft[name].items()))
    F, life = steady(fit)
    print(f"      {'':20s} at one constant rate: lifetime {life:.0f} billion years, {at(F, 0.8):.1f}% at z = 0.8, {at(F, 0):.1f}% today")
weakest = {k: min(v)[0] / 1.02 for k, v in soft.items()}
check("a changing mass always costs at least as much dark matter as decay", all(F[-1] <= loss[k][-1] + 1e-6 for k in FITS for F, zi in soft[k].values()))
check("the mass-changing version needs a coupling of at least 0.03", min(weakest.values()) > 0.03)

# ---------------------------------------------------------------- B
print("B. Effects, relative to standard cosmology with the same CMB")
CMB_ELL, WL_ELL = np.array([60, 100, 200, 300, 400]), np.array([100, 200, 400, 800])


def galaxies(z, chi, m):
    """Source galaxies with n(z) ~ z^2 exp(-(z / 0.55)^1.5), mean redshift about 0.8."""
    n = z**2 * np.exp(-((z / 0.55) ** 1.5))
    n = n / np.trapezoid(n, z)
    tail = lambda v: np.concatenate([np.cumsum((0.5 * (v[1:] + v[:-1]) * np.diff(z))[::-1])[::-1], [0]])
    return tail(n) - chi * tail(n / chi)


zz, cc = ref.z[1:], ref.chi[1:]
nz = zz**2 * np.exp(-((zz / 0.55) ** 1.5))
direct = np.trapezoid(np.where(zz >= 0.5, nz * (1 - np.interp(0.5, zz, cc) / cc), 0), zz) / np.trapezoid(nz, zz)
check("control: the weak-lensing kernel matches a direct integral at z = 0.5", abs(np.interp(0.5, zz, galaxies(zz, cc, ref)) / direct - 1) < 0.01,
      f"{direct:.3f}")


def effects(m):
    cmb = np.mean(m.lensing(CMB_ELL, cmb_eff) / ref.lensing(CMB_ELL, cmb_eff))
    wl = math.sqrt(np.mean(m.lensing(WL_ELL, galaxies) / ref.lensing(WL_ELL, galaxies)))
    return cmb, wl, m.velocity(ZG) / ref.velocity(ZG)


# DESI DR1 growth rate relative to the fiducial model (arXiv:2411.12021, table 9), errors symmetrized
ZG = np.array([0.295, 0.510, 0.706, 0.930, 1.317, 1.491])
RSD, RSD_ERR = np.array([0.80, 1.09, 1.05, 0.96, 0.95, 1.16]), np.array([0.20, 0.13, 0.12, 0.105, 0.095, 0.12])
runs = {}
print("      data                 version                 CMB lensing power | weak-lensing amplitude | galaxy velocities at z = 0.5")
for name, fit in FITS.items():
    versions = {"nothing lost": Model(fit), "decay": Model(fit, loss[name]), "steady decay": Model(fit, steady(fit)[0])}
    for (b, c), (F, zi) in soft[name].items():
        versions[f"beta {b:.2f} {c}"] = Model(fit, F, b, zi)
    runs[name] = {v: effects(m) for v, m in versions.items()}
    for v, (c, w, g) in runs[name].items():
        print(f"      {name:20s} {v:22s} {100 * (c - 1):+13.1f}%    | {100 * (w - 1):+14.1f}%        | {100 * (g[1] - 1):+10.1f}%")
check("control: standard cosmology against itself gives no effect", np.allclose(np.hstack(effects(Model(LCDM))), 1))
check("decay lowers CMB lensing and weak lensing in every fit",
      all(r["decay"][0] < r["nothing lost"][0] and r["decay"][1] < r["nothing lost"][1] for r in runs.values()))

# ---------------------------------------------------------------- C
print("C. Comparison with data")
# CMB lensing: 1.025 +- 0.017 of the prediction (arXiv:2504.20038). Weak lensing: S8 from DES Y6 (arXiv:2601.14559) and
# KiDS-Legacy (arXiv:2503.19441). The CMB predicts S8 = 0.832 (Planck 2018) with a shared amplitude error of 1.3%.
S8_CMB, AMP = 0.832, 0.013


def chi2(effect, weak=None, growth=True, lens=(1.025, 0.017)):
    """Minimum over the shared amplitude x (relative, prior 1 +- AMP), by a fine scan."""
    c, w, g = effect
    x = np.linspace(0.9, 1.1, 4001)
    total = ((x - 1) / AMP) ** 2
    if lens:
        total = total + ((lens[0] - c * x**2) / lens[1]) ** 2
    if growth:
        total = total + (((RSD[:, None] - np.outer(g, x)) / RSD_ERR[:, None]) ** 2).sum(0)
    if weak:
        total = total + ((weak[0] - S8_CMB * w * x) / weak[1]) ** 2
    return total.min()


DES, KIDS = (0.789, 0.012), (0.815, 0.0185)
SETS = {"CMB lensing": dict(growth=False), "velocities": dict(lens=False), "both": {}, "both + KiDS": dict(weak=KIDS), "both + DES": dict(weak=DES)}
print("      change in chi^2 compared with standard cosmology (positive = worse)")
print("      " + " " * 43 + "".join(f"{s:>13s}" for s in SETS))
base = {s: chi2(effects(ref), **o) for s, o in SETS.items()}
delta = {n: {v: {s: chi2(e, **o) - base[s] for s, o in SETS.items()} for v, e in r.items()} for n, r in runs.items()}
for n, r in delta.items():
    for v, row in r.items():
        print(f"      {n:20s} {v:22s}" + "".join(f"{x:+13.1f}" for x in row.values()))
print("      chi^2 of standard cosmology: " + ", ".join(f"{s} {x:.1f}" for s, x in base.items()))
cost = {n: r["decay"]["both"] - r["nothing lost"]["both"] for n, r in delta.items()}
soft_lens = {n: chi2(r["decay"], lens=(1.010, 0.016)) - chi2(r["nothing lost"], lens=(1.010, 0.016)) for n, r in runs.items()}
steady_cost = {n: r["steady decay"]["both"] - r["nothing lost"]["both"] for n, r in delta.items()}
with_des = {n: r["decay"]["both + DES"] - r["nothing lost"]["both + DES"] for n, r in delta.items()}
line = lambda d: ", ".join(f"{n} {x:+.1f}" for n, x in d.items())
print("      cost of decay against the same expansion with nothing lost: " + line(cost))
print("      same for decay at one constant rate:                          " + line(steady_cost))
print("      least-loss decay, lensing measured against Planck alone (1.010 +- 0.016): " + line(soft_lens))
print("      least-loss decay, with DES weak lensing added:                " + line(with_des))
check("decay is disfavoured by CMB lensing and velocities, but only at 1.5 to 3 sigma", all(1.5**2 < x < 9 for x in cost.values()))
check("adding DES weak lensing removes that preference for the supernova fits", all(with_des[n] < 0 for n in FITS if n != "DESI+CMB"))
check("velocities alone cannot tell", all(abs(r["decay"]["velocities"]) < 1 for r in delta.values()))

print("      particles that get lighter: couplings within chi^2 < best + 4 (CMB lensing + velocities)")
window = {}
for name, fit in FITS.items():
    for case in ("always", "late"):
        rows = []
        for b in np.linspace(1.02 * weakest[name], 0.40, 45):
            zi = EARLY if case == "always" else latest_start(fit, b)
            F = lighter(fit, b, zi)
            e = effects(Model(fit, F, b, zi))
            rows.append((b, chi2(e) - base["both"], 100 * (1 - F[-1]), 100 * (1 - np.interp(-math.log(1.8), GRID, F)), zi, 100 * (e[1] - 1)))
        rows = np.array(rows)
        best = rows[rows[:, 1].argmin()]
        ok = rows[rows[:, 1] < best[1] + 4]
        window[name, case] = (ok[0, 0], ok[-1, 0], best, ok[:, 5].max(), ok[:, 5].min())
        print(f"      {name:20s} {case:7s} beta {ok[0, 0]:.3f} to {ok[-1, 0]:.3f}, best {best[0]:.3f}: change in chi^2 {best[1]:+.1f}, extra force on "
              f"dark matter {200 * best[0]**2:.1f}% of gravity, loss {best[3]:.1f}% at z = 0.8, {best[2]:.1f}% today, starts at z = {best[4]:.0f}")
check("a coupling that is always on is ruled out for these expansion histories", min(window[n, "always"][2][1] for n in FITS) > 12)
check("one that switches on late hides the loss", max(window[n, "late"][2][1] for n in FITS) < 4)
span = [200 * f(window[n, "late"][i] for n in FITS) ** 2 for f, i in ((min, 0), (max, 1))]
check("it then needs an extra force on dark matter of at least 1% of gravity", span[0] > 1, f"{span[0]:.1f}% to {span[1]:.1f}%")
check("control: the scan does not stop at its upper edge", max(w[1] for w in window.values()) < 0.39)

highest = {n: max(100 * (runs[n]["decay"][1] - 1), window[n, "late"][3]) for n in FITS}
kept = {n: 100 * (runs[n]["nothing lost"][1] - 1) for n in FITS}
print("      highest weak-lensing amplitude in any version that still fits, against nothing lost: "
      + ", ".join(f"{n} {highest[n]:+.1f}% / {kept[n]:+.1f}%" for n in FITS))
print(f"      as S8: at most {S8_CMB * (1 + max(highest.values()) / 100):.3f}, against {S8_CMB * (1 + min(kept.values()) / 100):.3f} or more with nothing lost")
# A first version demanded 3% in every fit; DESI+CMB without supernovae reaches only 2.2%.
check("with supernovae, every version that still fits lowers weak lensing by at least 3%", all(highest[n] < -3 for n in FITS if n != "DESI+CMB"))
check("DESI+CMB alone allows less, about 2%", -3 < highest["DESI+CMB"] < -2)
check("in every fit that is at least one point below nothing lost", all(highest[n] < kept[n] - 1 for n in FITS))
check("with nothing lost it falls by less than 2%", min(kept.values()) > -2)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
