"""Sprint 14, turn 1 (Opus). D1: what a slowly rolling field does to Physics I's gravity chain, and to row J2.

Part 1  Which of the 79 rows rest on rel, and which on J2 (read from the frozen chain).
Part 2  Minimal coupling: the field is matter. R_kk = 8 pi G phidot^2 exactly. Sizes for 1 m and 1 AU.
Part 3  How far is the room from empty, by our own measure? Relative entropy of a rolling field in a ball, on a grid.
Part 4  Where a rest frame can leak: three kinds of coupling, three different powers of L.
Part 5  J2: price of area, omega, gamma, Gdot. Every factor of two, by algebra and by integration.
Part 6  Bounds, and what they leave for growth and slip.

Units hbar = c = k = 1 where nothing else is said. M = reduced Planck mass, 1/M^2 = 8 pi G.
IMPORTED numbers are marked. Cosmology: H0 = 67.4 km/s/Mpc, Omega_DE = 0.69, 1 + w = 0.1 (a DESI-like size, not a fit).

Run:  python -B -X utf8 -W error s14_t001_rolling_gravity.py
"""
import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


C, HBARC, YEAR = 299792458., 1.973269804e-7, 3.15576e7                 # m/s, eV m, s
H0 = 67.4e3 / 3.0856775814913673e22                                    # 1/s
ODE, ONEW = .69, .1
M = 2.435323e27                                                        # eV
H0eV = H0 * 6.582119569e-16
AU = 1.495978707e11

print("--- 1. What rests on what")
text = (Path(__file__).resolve().parents[2] / "docs/toe_sprint8_2026_12/frozen_s8/1_chain.md").read_text(encoding="utf8")
rows = {}
for line in text.splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("|") and len(c) >= 7 and re.fullmatch(r"[A-Za-z0-9]+( \*)?", c[0]) and c[0] != "Id":
        rows[c[0].replace(" *", "")] = (c[3].split(), c[4])
known = set(rows)
up = {}


def above(r):
    if r not in up:
        up[r] = set()
        for q in rows[r][0]:
            if q in known:
                up[r] |= {q} | above(q)
    return up[r]


for r in rows:
    above(r)
E = {r for r in rows if "(E)" in rows[r][1] or any("(E)" in rows[q][1] for q in up[r])}
on = {k: {r for r in rows if k in up[r]} for k in ("rel", "J2", "7b")}
check("The frozen chain is read: 79 rows, 48 of them need (E)", len(rows) == 79 and len(E) == 48, f"{len(rows)}, {len(E)}")
check("rel carries 35 rows and J2 carries 36, as Physics IV prints", len(on["rel"]) == 35 and len(on["J2"]) == 36, f"{len(on['rel'])}, {len(on['J2'])}")
free = E - on["rel"] - on["J2"] - {"rel", "J2"}
check("Rows that need (E) but neither rel nor J2 are few", len(free) < 15, f"{len(free)}: {' '.join(sorted(free))}")

print("--- 2. Minimal coupling: the field is matter")
t, x, y, z, G, v = sp.symbols("t x y z G v")
a, ph = sp.Function("a")(t), sp.Function("phi")(t)
V = sp.Function("V")
X4 = [t, x, y, z]
g = sp.diag(-1, a**2, a**2, a**2)
gi = g.inv()
Gam = [[[sum(gi[i, l] * (sp.diff(g[l, j], X4[k]) + sp.diff(g[l, k], X4[j]) - sp.diff(g[j, k], X4[l])) for l in range(4)) / 2 for k in range(4)] for j in range(4)] for i in range(4)]
Ric = sp.Matrix(4, 4, lambda j, k: sp.simplify(sum(sp.diff(Gam[i][j][k], X4[i]) - sp.diff(Gam[i][j][i], X4[k]) + sum(Gam[i][i][l] * Gam[l][j][k] - Gam[i][k][l] * Gam[l][j][i] for l in range(4)) for i in range(4))))
k = sp.Matrix([1, 1 / a, 0, 0])
Hs = sp.diff(a, t) / a
Rkk = sp.simplify((k.T * Ric * k)[0])
check("R_kk = -2 Hdot for a light ray with k^t = 1", sp.simplify(Rkk + 2 * sp.diff(Hs, t)) == 0)
f = sp.symbols("f", positive=True)
rho, p = f**2 / 2 + sp.Symbol("U"), f**2 / 2 - sp.Symbol("U")
T = sp.diag(rho, p, p, p)
Bst = sp.Matrix([[1, v, 0, 0], [v, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]) / sp.sqrt(1 - v**2)
Tm = sp.simplify(Bst * T * Bst.T)
check("T_kk = phidot^2 = (1+w) rho. A moving viewpoint sees an energy stream v phidot^2/(1-v^2): the field has a rest frame", sp.simplify(rho + p - f**2) == 0 and sp.simplify(Tm[0, 1] - v * f**2 / (1 - v**2)) == 0)
bend = lambda L: 3 * ONEW * ODE * (H0 * L / C)**2                       # 8 pi G phidot^2 L^2
print(f"     8 pi G phidot^2 L^2 = 3 (1+w) Omega (H0 L/c)^2:  {bend(1.):.2e} at 1 m,  {bend(AU):.2e} at 1 AU")
rhoc = 3 * H0**2 / (8 * math.pi * 6.6743e-11)
own = ONEW * ODE * rhoc
print(f"     (1+w) rho_DE = {own:.1e} kg/m^3. Dark matter near us 6e-22 (IMPORTED), oldest light 4/3 rho = {4 / 3 * 4.64e-31:.1e}, air 1.2")
check("1 m: 1e-53. 1 AU: 2.5e-31. The rolling field focuses light a million times less than the dark matter around us", 5e-54 < bend(1.) < 2e-53 and 1e-31 < bend(AU) < 5e-31 and 3e5 < 6e-22 / own < 3e6)
R = C / H0
check("The room itself costs more: price of a cut 8 L/R (row 5, errata 8), at 1 m 5e-26, whatever w is", 8 / R > 1e26 * bend(1.), f"{8 / R:.1e}")

print("--- 3. How far from empty is the room?")
mp.mp.dps = 120


def entropy(n):
    """free massless field, ball of n steps, s-wave chain (chi = r phi, end fixed). State: phi = 0, phidot = 1 everywhere. S(state | empty)"""
    odd = [mp.mpf(0)]
    for m in range(1, 2 * n + 1):
        odd.append(odd[-1] + 1 / (mp.mpf(m) - mp.mpf(1) / 2))
    X = mp.matrix(n, n)
    P = mp.matrix(n, n)
    q = mp.mpf(1) / 4
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            d, s = abs(i - j), i + j
            X[i - 1, j - 1] = (odd[s] - odd[d]) / (2 * mp.pi)
            P[i - 1, j - 1] = (1 / (s * s - q) - 1 / (d * d - q)) / (2 * mp.pi)
    e, Q = mp.eigsy(X)
    root = Q * mp.diag([mp.sqrt(u) for u in e]) * Q.T
    nu2, W = mp.eigsy(root * P * root)
    nu = [mp.sqrt(u) for u in nu2]
    B = root * W
    d = mp.matrix([mp.sqrt(4 * mp.pi) * i for i in range(1, n + 1)])
    c = B.T * d
    return sum(c[i]**2 * mp.log((nu[i] + .5) / (nu[i] - .5)) / (2 * nu[i]) for i in range(n)), min(nu)


exact = 4 * mp.pi**2 / 15
ratio = [float(entropy(n)[0] / (exact * mp.mpf(n + .5)**4)) for n in (8, 14, 20)]
check("S(rolling | empty) for a ball of radius R is (4 pi^2/15) phidot^2 R^4. A grid agrees better and better", all(abs(q - 1) < .03 for q in ratio) and abs(ratio[2] - 1) < abs(ratio[0] - 1), ", ".join(f"{q:.4f}" for q in ratio))
fdot2 = 3 * ONEW * ODE * (M * H0eV)**2                                  # eV^4
S1 = 4 * math.pi**2 / 15 * fdot2 * (1 / HBARC)**4
Rone = HBARC * (15 / (4 * math.pi**2 * fdot2))**.25
check("In a ball of radius 1 m the rolling field is 4e15 nats away from empty space. One nat at a tenth of a millimetre", 1e15 < S1 < 1e17 and 5e-5 < Rone < 3e-4, f"phidot = {math.sqrt(fdot2):.2e} eV^2, S = {S1:.1e}, one nat at {Rone * 1e3:.2f} mm")
SH = 4 * math.pi**2 / 15 * 3 * ONEW * ODE * M**2 / H0eV**2 / (8 * math.pi**2 * M**2 / H0eV**2)
check("For the whole room it is a fixed share of the edge: (1+w) Omega/10, up to the bend of the room", abs(SH - ONEW * ODE / 10) < 1e-12, f"{SH:.4f}")

print("--- 4. Where a rest frame can leak")
B = sp.Symbol("B")
gt = sp.diag(-1 + B * f**2, 1, 1, 1)                                    # matter feels g + B dphi dphi
speed2 = -gt[0, 0] / gt[1, 1]
check("Matter that feels g + B dphi dphi has top speed^2 = 1 - B phidot^2. The laws do not bound B, once u is a settled ground", sp.simplify(speed2 - 1 + B * f**2) == 0)
lam = (fdot2 / 2 / 3e-15)**.25                                          # |dc/c| = B phidot^2/2 with B = 1/Lambda^4
print(f"     GW170817, |dc/c| < 3e-15 (IMPORTED): Lambda > {lam:.1f} eV only")
dim8 = {"Lambda = 1 TeV": fdot2 / 2 / 1e48, "Lambda = M": fdot2 / 2 / M**4}
print("     dimension 8, dc/c = phidot^2/(2 Lambda^4), the same at every L: " + ", ".join(f"{k} {q:.1e}" for k, q in dim8.items()))
lin = lambda L: math.sqrt(3 * ONEW * ODE) * H0 * L / C                  # phidot L/M
print(f"     dimension 5 with strength 1/M, phidot L/M = sqrt(3(1+w)Omega) H0 L/c: {lin(1.):.1e} at 1 m, {lin(AU):.1e} at 1 AU")
check("So with one coupling of Planck strength the error is the ROOT of the 1e-53, not 1e-53", abs(lin(1.)**2 / bend(1.) - 1) < 1e-12 and 1e-27 < lin(1.) < 1e-26)
check("It is still below what the size of the room costs at 1 m", lin(1.) < 8 / R, f"{lin(1.) / (8 / R):.2f} of it")

print("--- 5. J2: factors of two")
al, F, Z = sp.symbols("alpha F Z", positive=True)                       # alpha = M F'/F = M eta'/eta with the Jordan field, kinetic term Z/2
om = Z * F / (al * F)**2                                                # omega/Phi (dPhi)^2 with Phi = F: omega = Z F/(M F')^2
be2 = al**2 / (Z / F + sp.Rational(3, 2) * al**2)                       # beta = M dln eta/dphi_E, field that is canonical after rescaling
check("omega = Z/(F alpha^2), and exactly omega = 1/beta^2 - 3/2", sp.simplify(om - (1 / be2 - sp.Rational(3, 2))) == 0)
b = sp.Symbol("beta", positive=True)
w_ = 1 / b**2 - sp.Rational(3, 2)
gam = (1 + w_) / (2 + w_)
check("gamma - 1 = -beta^2/(1 + beta^2/2), so beta^2 = 2(1-gamma)/(1+gamma)", sp.simplify(gam - 1 + b**2 / (1 + b**2 / 2)) == 0 and sp.simplify(2 * (1 - gam) / (1 + gam) - b**2) == 0)
check("The kickoff's omega = 1/(2 alpha^2) holds for alpha = dlnA/dphi of Damour and Esposito-Farese, beta^2 = 2 alpha^2. For M eta'/eta it is 1/alpha^2", sp.simplify((2 * w_ + 3) - 2 / b**2) == 0)
share = sp.simplify((2 * w_ + 4) / (2 * w_ + 3) - 1)
check("Two masses feel G = (1 + beta^2/2)/(4 hbar eta), not 1/(4 hbar eta): the field pulls, too", sp.simplify(share - b**2 / 2) == 0)


def world(beta, slope, Om=.31, start=-7.):
    """rescaled frame, M = 1, F = exp(beta phi), V = V0 exp(-slope phi). V0 is set so that Omega_m = Om today."""
    def run(V0):
        def rhs(N, u):
            q, d = u                                                    # phi, dphi/dN
            rm = 3 * Om * math.exp(-beta * q / 2 - 3 * N)
            Vq = V0 * math.exp(-slope * q)
            H2 = (rm + Vq) / (3 - d * d / 2)
            return [d, -(3 - d * d / 2) * d + d * rm / (2 * H2) + (slope * Vq + beta / 2 * rm) / H2]
        return solve_ivp(rhs, (start, 0), [0., beta], rtol=1e-11, atol=1e-13, dense_output=True)
    lo, hi = .1, 40.
    for _ in range(60):
        V0 = math.sqrt(lo * hi)
        q, d = run(V0).y[:, -1]
        H2 = (3 * Om * math.exp(-beta * q / 2) + V0 * math.exp(-slope * q)) / (3 - d * d / 2)
        share = 3 * Om * math.exp(-beta * q / 2) / (3 * H2)
        lo, hi = (V0, hi) if share > Om else (lo, V0)
    return run(V0), V0


worst = 0
for beta in (5e-3, -5e-3, 2e-2):
    s, V0 = world(beta, .7)
    q, d = s.y[:, -1]
    H2 = (3 * .31 * math.exp(-beta * q / 2) + V0 * math.exp(-.7 * q)) / (3 - d * d / 2)
    rf = d * d * H2 / 2 + V0 * math.exp(-.7 * q)
    onew, Of = d * d * H2 / rf, rf / (3 * H2)
    h = 1e-4                                                            # G ~ 1/F(phi), time and H of the frame of matter
    drift = -beta * (s.sol(0)[0] - s.sol(-h)[0]) / h / (1 - beta * d / 2)
    form = abs(beta) * math.sqrt(3 * onew * Of)
    worst = max(worst, abs(abs(drift) / form - 1))
check("By integration: |Gdot/G| = |beta| H sqrt(3 (1+w) Omega), up to a share of order beta", worst < .02, f"off by {worst:.1e}, 1+w = {onew:.3f}")
rng = np.random.default_rng(0)
ok = True
for _ in range(2000):
    n = rng.integers(1, 5)
    A = rng.normal(size=(n, n))
    metric = A @ A.T + 1e-3 * np.eye(n)
    grad, vel = rng.normal(size=(2, n))                                 # dln eta, dphi/dt
    ok &= (grad @ vel)**2 <= (grad @ np.linalg.solve(metric, grad)) * (vel @ metric @ vel) * (1 + 1e-9)
check("Several fields: (Gdot/G)^2 <= 6 (1+w) Omega H^2 (1-gamma)/(1+gamma), equality for one field (Cauchy-Schwarz, no ghosts)", ok)

print("--- 6. Bounds (IMPORTED: Cassini omega > 40000, LLR as in the charter 1e-13/yr, and -5.0 +- 9.6 e-15/yr of arXiv:2012.12032)")
bC = 1 / math.sqrt(40000 + 1.5)
HY = H0 * YEAR
roll = math.sqrt(3 * ONEW * ODE)
bL = 1e-13 / (HY * roll)
bB = (5.0 + 2 * 9.6) * 1e-15 / (HY * roll)
check("Cassini: |M eta'/eta| < 5.0e-3", abs(bC - 5e-3) < 2e-5, f"{bC:.2e}")
check("With it, Gdot/G is at most 1.6e-13 a year for 1+w = 0.1", 1.4e-13 < bC * HY * roll < 1.7e-13, f"{bC * HY * roll:.2e}")
check("LLR then does better than Cassini: 3.2e-3 for 1e-13/yr, 8e-4 for the 2021 value (mean + 2 sigma)", bL < bC and bB < bL, f"{bL:.1e}, {bB:.1e}")
cross = [(q / (HY * bC))**2 / (3 * ODE) for q in (1e-13, 24.2e-15)]
print(f"     LLR beats Cassini when 1+w > {cross[0]:.3f} (1e-13/yr) or {cross[1]:.4f} (2021)")
s, V0 = world(bC, .7)
Nz = -math.log(2.)
dphi = s.y[0, -1] - s.sol(Nz)[0]
grow = lambda beta: abs(math.expm1(beta * dphi))
slip = lambda beta: beta**2 / (1 + beta**2 / 2)
print(f"     The field moves {dphi:.2f} M between z = 1 and today. G(z=1)/G(0) - 1: {grow(bC):.1e} (Cassini), {grow(bB):.1e} (LLR 2021). Slip 1 - gamma: {slip(bC):.1e}, {slip(bB):.1e}")
check("Without screening and with constant beta, growth is off by less than 0.2 % and slip by less than 3e-5", grow(bC) < 2e-3 and slip(bC) < 3e-5)
aDEF = bC / math.sqrt(2)
print(f"     MICROSCOPE (IMPORTED, 2.7e-15): a pure eta(phi) gives none. At Cassini's limit the pulls on Ti and Pt may differ by {2.7e-15 / aDEF:.0e} at most")
check("Horizon price and measured G agree to 1.3e-5 at Cassini's limit", bC**2 / 2 < 1.3e-5, f"{bC**2 / 2:.2e}")

print(f"\n{sum(results)}/{len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
