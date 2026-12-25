"""Sprint 14, turn 4 (Opus). D2b: can a price eta(phi) with ANY coupling beta(phi) give DESI's dip and pass Cassini, LLR and the early gate?

Method: take H(a) of a DESI fit as given, in the frame of matter. Look for f = ln F(y), F = eta/eta0, y = ln(1+z) = -N.
The field equation -2F Hdot = rho_m + (4/3)rho_r + K + Fddot - H Fdot gives the field's speed without choosing a model:
    X^2 = (dx/dN)^2 = 3P + S(1 - e^-f) - f_yy - (1-h) f_y + f_y^2/2,   3P = 3(1+w)Omega_DE, S = 3 Omega_m + 4 Omega_r, h = H'/H < 0.
x is the field that is canonical where the price is constant. X^2 >= 0 is "no ghost", and also row 15 in that frame. beta = f_y/X up to sign.
Quasi-static, unscreened: mu = G_eff F0/G = (1 + beta^2/2)/F, slip Phi/Psi = (1-q)/(1+q), q = beta^2/2. Lensing: Sigma = mu(1+slip)/2 = 1/F, exactly.

Part 1  The formula, by algebra.
Part 2  The least shift of F that a dip forces (linear programs, repeated).
Part 3  An explicit model, integrated forward from z = 1100 with its F(x) and V(x).
Part 4  Its gates, growth, slip, lensing, late light.
Part 5  How special is today?

H(a) is IMPORTED (central values of the fits of DR2, arXiv:2503.14738, and arXiv:2511.07517). No fit to data is made here.
Run:  python -B -X utf8 -W error s14_t004_variable_beta_j2.py
"""
import math

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import linprog

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


FITS = {"no stars": (.353, -.42, -1.75), "Pantheon+": (.3114, -.838, -.62), "Union3": (.3275, -.667, -1.09), "DES Y5": (.3191, -.752, -.86), "Dovekie": (.313, -.803, -.72)}
OR, YEND = 9e-5, math.log(1101.)
HY = 67.4e3 / 3.0856775814913673e22 * 3.15576e7                         # H0 per year
LLR, CASS = 1.5e-14 / HY, 5e-3                                          # Gemini's gates


def sky(fit, y):
    Om, w0, wa = fit
    a = np.exp(-y)
    de = (1 - Om - OR) * np.exp(3 * y * (1 + w0 + wa) - 3 * wa * (1 - a))
    w = w0 + wa * (1 - a)
    m, r = Om * np.exp(3 * y), OR * np.exp(4 * y)
    E = m + r + de
    return m / E, r / E, (1 + w) * de / E, -(3 * m + 4 * r + 3 * (1 + w) * de) / (2 * E), E


print("--- 1. The formula")
N = sp.Symbol("N")
F, Hh = sp.Function("F")(N), sp.Function("H")(N)
rm, rr, K = sp.symbols("rho_m rho_r K")
Fd, Hd = Hh * F.diff(N), Hh * Hh.diff(N)
Fdd = Hh * Fd.diff(N)
Kin = -2 * F * Hd - rm - sp.Rational(4, 3) * rr - Fdd + Hh * Fd         # Jordan field equation solved for the kinetic term
X2 = (Kin + sp.Rational(3, 2) * Fd**2 / F) / (F * Hh**2)                # kinetic term of the canonical field
ff = sp.Function("f")(N)
h = Hh.diff(N) / Hh
want = -2 * h - (3 * rm + 4 * rr) / (3 * Hh**2) * sp.exp(-ff) - ff.diff(N, 2) + (1 - h) * ff.diff(N) + ff.diff(N)**2 / 2
check("X^2 is as written, for every F and H", sp.simplify(X2.subs(F, sp.exp(ff)).doit() - want) == 0)
q = sp.Symbol("q", positive=True)
check("Sigma = mu (1 + slip)/2 = 1/F: the pull of the field does not bend light", sp.simplify((1 + q) * (1 + (1 - q) / (1 + q)) / 2 - 1) == 0)

print("--- 2. The least shift")


def grid(n1, n2):
    return np.concatenate([np.linspace(0, 2, n1), np.linspace(2, YEND, n2)[1:]])


def least(fit, goal="sup", still=True, early=.03, flat=0., n=(161, 101), start=0.):
    """least sup|f| (or least f at z = 1) with f(0) = 0, X^2 >= 0, |f| <= early at z = 1100. still: f'(0) = 0. flat: f = 0 up to y = flat"""
    y = grid(*n)
    k = len(y)
    m, r, P, h, _ = sky(fit, y)
    S = 3 * m + 4 * r
    D1, D2 = np.zeros((k, k)), np.zeros((k, k))
    for i in range(1, k - 1):
        a, b = y[i] - y[i - 1], y[i + 1] - y[i]
        D1[i, i - 1:i + 2] = [-b / a / (a + b), (b - a) / a / b, a / b / (a + b)]
        D2[i, i - 1:i + 2] = [2 / a / (a + b), -2 / a / b, 2 / b / (a + b)]
    f = start * np.tanh(y)
    one = np.exp(-y * 0) * np.interp(math.log(2), y, np.arange(k))
    j = int(one[0])
    for _ in range(25):
        fy = D1 @ f
        A = (D2 + ((1 - h) - fy)[:, None] * D1 - np.diag(S * np.exp(-f)))[1:-1]
        b = (3 * P + S * (1 - np.exp(-f)) - S * np.exp(-f) * f - fy**2 / 2)[1:-1]
        I, o = np.eye(k), np.ones((k, 1))
        c = np.zeros(k + 1)
        c[-1 if goal == "sup" else j] = 1
        bounds = [(-1, 1)] * k + [(0, 2)]
        bounds[0] = (0, 0)
        if still:
            bounds[1] = (-1e-7, 1e-7)
        for i in range(k):
            if y[i] <= flat:
                bounds[i] = (-1e-7, 1e-7)
        bounds[k - 1] = (-early, early)
        s = linprog(c, np.vstack([np.hstack([A, 0 * o[1:-1]]), np.hstack([I, -o]), np.hstack([-I, -o])]), np.concatenate([b, np.zeros(2 * k)]), bounds=bounds, method="highs")
        if s.status != 0:
            return None
        gap = np.abs(s.x[:k] - f).max()
        f = s.x[:k]
        if gap < 1e-8:
            break
    return (s.x[-1] if goal == "sup" else f[j]), y, f


low, atone = {}, {}
print("     fit          least sup|ln F|: Cassini+LLR today | screened today (slope free) | F = 1 early | least ln F at z = 1")
for name, fit in FITS.items():
    r = [least(fit)[0], least(fit, still=False)[0], least(fit, early=0.)[0], least(fit, goal="one")[0]]
    low[name], atone[name] = r[0], r[3]
    print(f"     {name:10s}   {r[0]:.4f}                               {r[1]:.4f}                       {r[2]:.4f}        {r[3]:.4f}")
    assert abs(r[1] / r[0] - 1) < .03 and abs(r[2] / r[0] - 1) < .03
check("Every fit allows a coupling without ghosts that stands still today and is back early. The shift of F is only 1 to 2 %", all(.008 < q < .02 for q in low.values()))
check("And at least that much is forced, whether or not the Sun hides the field: at z = 1 F is above 1 by 0.9 % or more", min(atone.values()) > .009, ", ".join(f"{q:.4f}" for q in atone.values()))
fine = [least(FITS["DES Y5"], n=k)[0] for k in ((81, 51), (161, 101), (281, 161))]
again = [least(FITS["DES Y5"], start=q)[0] for q in (-.1, .1, .3)]
check("The number does not hang on the grid or on where the search starts", np.ptp(fine) < 3e-4 and np.ptp(again) < 1e-5, ", ".join(f"{q:.5f}" for q in fine))
flats = {}
for name, fit in FITS.items():
    a, b = 0., 1.
    for _ in range(9):
        c = (a + b) / 2
        a, b = (c, b) if least(fit, flat=c, n=(121, 61)) else (a, c)
    flats[name] = a
print("     longest stretch back from today with F exactly constant (y): " + ", ".join(f"{k} {v:.2f}" for k, v in flats.items()))
none = least(FITS["DES Y5"], flat=1.2)
check("F may be flat for a while before today, but not back to z = 2.3. Without any change of F the fit has no field", none is None and min(flats.values()) > .02 and max(flats.values()) < .6)

print("--- 3. An explicit model")
NAME = "DES Y5"
FIT = FITS[NAME]


def shape(y, top, b, back, k):
    return top * np.tanh(y / b)**2 / (1 + np.exp(k * (y - back)))


yy = np.linspace(0, YEND, 14001)


def speed2(f, y=yy, fit=FIT):
    m, r, P, h, _ = sky(fit, y)
    c = CubicSpline(y, f)
    return 3 * P + (3 * m + 4 * r) * (1 - np.exp(-f)) - c(y, 2) - (1 - h) * c(y, 1) + c(y, 1)**2 / 2, c


best, y5 = None, np.linspace(0, YEND, 1401)
for k in (1., 1.5, 2., 2.5):
    for back in np.arange(.3, 1.6, .1):
        for b in np.arange(.2, .81, .1):
            for top in np.arange(.016, .08, .004):
                x2, c_ = speed2(shape(y5, top, b, back, k), y5)
                if x2.min() > 0:
                    worst = np.abs(c_(y5, 1) / np.sqrt(x2)).max()
                    if best is None or worst < best[0]:
                        best = (float(worst), float(top), float(b), float(back), k)
check("A smooth ln F = c tanh^2(y/b)/(1+e^(k(y-y1))) works for DES Y5. Of a small family, the one with the weakest coupling", best is not None, f"max beta, c, b, y1, k = {best}")
_, top, b, back, k = best
f = shape(yy, top, b, back, k)
x2, cs = speed2(f)
X = np.sqrt(x2)
m, r, P, h, E = sky(FIT, yy)
fy = cs(yy, 1)
beta = fy / X                                                     # d ln F/dx with x growing towards the past
x = np.concatenate([[0], np.cumsum((X[1:] + X[:-1]) / 2 * np.diff(yy))])
kin = np.exp(f) * (x2 - 1.5 * fy**2)
VJ = np.exp(f) * (3 - 3 * fy) - (3 * m + 3 * r) - kin / 2               # V/H^2 in the frame of matter, M = 1
check("Its potential is positive all the way", VJ.min() > 0, f"V/3H^2 from {(VJ / 3).min():.1e} to {(VJ / 3).max():.2f}")
VE = VJ * E * np.exp(-2 * f)                                            # units H0 = 1
lnF, lnV = CubicSpline(x, f), CubicSpline(x, np.log(VE))
aE = -yy + f / 2                                                        # ln a in the frame of constant price
dN = 1 - fy / 2                                                         # dN_E/dN
Om = FIT[0]


def price(q):
    """ln F and its slope. Beyond today's point F is continued as an even function"""
    s = 1. if q >= 0 else -1.
    u = min(abs(q), x[-1])
    return float(lnF(u)), (s * float(lnF(u, 1)) if abs(q) < x[-1] else 0.)


def slope(q):
    u = min(max(q, 0.), x[-1])
    return float(lnV(u)) + float(lnV(u, 1)) * (q - u), float(lnV(u, 1))


def forward(dx=0., dv=0., rtol=1e-11):
    """start at z = 1100 on the model's own path (plus an error) and integrate the ordinary field equation"""
    def rhs(n, u):
        q, v = u
        (l1, d1), (l2, d2) = price(q), slope(q)
        F_, V_ = math.exp(l1), math.exp(l2)
        rm = 3 * Om * math.exp(-3 * n) / math.sqrt(F_)
        rr = 3 * OR * math.exp(-4 * n)
        H2 = (rm + rr + V_) / (3 - v * v / 2)
        return [v, -(3 - v * v / 2) * v + v * (rm + 4 / 3 * rr) / (2 * H2) + (-V_ * d2 + d1 / 2 * rm) / H2]
    s = solve_ivp(rhs, (aE[-1], .0), [x[-1] + dx, -X[-1] / dN[-1] * (1 + dv)], rtol=rtol, atol=1e-13, method="DOP853", dense_output=True)
    n = np.linspace(aE[-1], 0, 4001)
    q, v = s.sol(n)
    F_ = np.exp([price(u)[0] for u in q])
    H2 = (3 * Om * np.exp(-3 * n) / np.sqrt(F_) + 3 * OR * np.exp(-4 * n) + np.exp([slope(u)[0] for u in q])) / (3 - v * v / 2)
    bq = np.array([price(u)[1] for u in q])
    return n - np.log(F_) / 2, np.sqrt(H2 * F_) * (1 - bq * v / 2), q, v, bq


Nj, HJ, q_, v_, b_ = forward()
off = np.abs(HJ / np.sqrt(np.interp(-Nj, yy, E)) - 1).max()
check("Forward integration of the usual field equation from z = 1100 gives back DESI's H(z)", off < 2e-3, f"off by at most {off:.1e}, field today {q_[-1]:.1e}, coupling today {b_[-1]:.1e}")

print("--- 4. Its gates")
i1 = [int(np.argmin(np.abs(yy - math.log1p(z)))) for z in (.5, 1., 1.5)]
q = beta**2 / 2
mu, slip, Sig = np.exp(-f) * (1 + q), (1 - q) / (1 + q), np.exp(-f)
cav = CubicSpline(yy, np.log(mu))
band = (yy >= math.log(1.5)) & (yy <= math.log(2.5))
dip = float(P[band].mean())
w0 = FIT[1]
check("Cassini and LLR hold today", abs(beta[0]) < CASS and abs(float(cav(0, 1))) < LLR, f"beta = {abs(beta[0]):.1e}, |dlnG/dN| = {abs(float(cav(0, 1))):.1e} < {LLR:.1e}")
check("The early gate holds: F(1100) = 1 to better than 0.2 % (IMPORTED: < 3 %, arXiv:2111.09168; one-sided 0.2 %, arXiv:1702.00742)", abs(f[-1]) < 2e-3, f"{f[-1]:.1e}")
check("DESI's gate holds by construction", -.05 < dip < -.028 and -.85 < w0 < -.70, f"mean (1+w)Omega = {dip:.3f}, w0 = {w0}")


def growth(mu_, fit=FIT):
    c = CubicSpline(yy, mu_)
    def rhs(n, u):
        m, r, P, h, _ = sky(fit, np.array([-n]))
        return [u[1], -(2 + h[0]) * u[1] + 1.5 * m[0] * float(c(-n)) * u[0]]
    s = solve_ivp(rhs, (-math.log(1 + 200.), 0), [1., 1.], rtol=1e-9, atol=1e-11, dense_output=True)
    return s.sol


g1, g0 = growth(mu), growth(np.ones_like(yy))
print("     z      F-1       beta    G_eff/G-1    slip-1     Sigma-1   f sigma8 against same H(z) with G constant")
for z, i in zip((.5, 1., 1.5), i1):
    n = -math.log1p(z)
    print(f"     {z:.1f}   {math.expm1(f[i]):+.4f}   {beta[i]:.3f}   {mu[i] - 1:+.4f}     {slip[i] - 1:+.4f}    {Sig[i] - 1:+.4f}    {g1(n)[1] / g0(n)[1] - 1:+.4f}")
D1, D0 = g1(0.)[0], g0(0.)[0]
print(f"     sigma8 today against the same with G constant: {D1 / D0 - 1:+.4f}")
nn = np.linspace(-math.log(11.), 0, 400)
W1 = g1(nn)[0] * np.exp(-nn) * np.interp(-nn, yy, Sig)
W0 = g0(nn)[0] * np.exp(-nn)
i0 = lambda W: float(W[-1] / W[0] - 1)
print(f"     Fall of the lensing potential since z = 10: {i0(W1):+.4f}, with G constant {i0(W0):+.4f}. So the late light (ISW) changes by {100 * (i0(W1) / i0(W0) - 1):+.1f} %")
check("Growth, slip and late light change by per cent or less in growth and slip. Nothing here is excluded today", max(abs(mu[band] - 1).max(), abs(slip[band] - 1).max()) < .05 and abs(i0(W1) / i0(W0) - 1) < .2)

print("--- 5. How special is today?")
near = yy < .3
okL = np.abs(cav(yy, 1)) < LLR
okC = np.abs(beta) < CASS
tL, tC = yy[near][np.argmin(okL[near])] / HY / 1e6, yy[near][np.argmin(okC[near])] / HY / 1e6
check("In this model LLR's limit holds only for some millions of years, Cassini's for some tens", tL < 60 and tC < 300, f"{tL:.0f} and {tC:.0f} million years back")
print(f"     The field moves {x[-1]:.2f} M since z = 1100, {np.interp(1.5, yy, x):.2f} M of it since z = 3.5. d beta/dx today = {lnF(0., 2):.2f}")
bad = []
for e in (-1e-4, -1e-3, -1e-2):
    n2, H2, q2, v2, b2 = forward(dx=e, rtol=1e-9)
    bad.append(abs(b2[-1]))
    print(f"     Start at z = 1100 shifted by {e:.0e} M: coupling today {b2[-1]:+.1e} (limit {CASS:.0e})")
check("Cassini needs the start right to better than about 1/100 M. That is tuning, though not a wild one", bad[0] < CASS and bad[2] > CASS)
curv = (lnV(x, 2) + lnV(x, 1)**2) * VE * np.exp(f) / E                  # V''/H^2, F included
check("The field is light: V'' is far below (k/aH)^2 for waves of 100 Mpc, so the quasi-static formulas apply", np.abs(curv[band]).max() < 1e-2 * 300**2, f"max |V''|/H^2 = {np.abs(curv[band]).max():.0f}, (k/aH)^2 about 10^4 to 10^5")
print("     A flatter F near today lengthens that window. Part 2 gives the longest: y = " + f"{flats[NAME]:.2f}, {flats[NAME] / HY / 1e9:.1f} billion years for {NAME}")

print(f"\n{sum(results)}/{len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
