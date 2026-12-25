"""Sprint 12, turn 1 (Opus). The seam: what the row 'jitter' fixes. The area term of matter, its log term, or neither?

Part 1  The row itself: a mass in a room with dark energy (Schwarzschild-de Sitter). Spread^2 of K = S.
Part 2  Matter on a fixed cone adds a term that is second order in (angle - 1). It drops out when the room may answer.
Part 3  The same in numbers, with strong bending and several cuts.
Part 4  The log term: what is left, and how large. A first look at the case where the room answers.

Run:  python -B -X utf8 -W error s12_t001_seam.py [seed]
"""
import sys

import numpy as np
import sympy as sp
from scipy.optimize import brentq

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. The row")
x, G, R, M, r = sp.symbols("x G R M r", positive=True)
S0 = sp.pi * R ** 2 / G
# r = R rho, 1 - 2GM/r - r^2/R^2 = 0, and x = 2 pi M R / S0 = 2GM/R. So rho^3 - rho + x = 0, largest root.
c1, c2, c3 = sp.symbols("c1 c2 c3")
rho = 1 + c1 * x + c2 * x ** 2 + c3 * x ** 3
eq = sp.Poly(sp.expand(rho ** 3 - rho + x), x)
sol = sp.solve([eq.coeff_monomial(x ** k) for k in (1, 2, 3)], [c1, c2, c3], dict=True)[0]
area = sp.series(sp.expand(rho.subs(sol) ** 2), x, 0, 4).removeO()
check("Area / area of the empty room = 1 - x - x^2/2 - ...", [area.coeff(x, k) for k in range(3)] == [1, -1, -sp.Rational(1, 2)], str(area))
S = sp.symbols("S", positive=True)
y = sp.symbols("y", real=True)                                                     # y = 2 pi R M, so x = y / S
odds = sp.expand(S * (1 - y / S - y ** 2 / (2 * S ** 2)) + y)
check("ln odds = S - y^2/(2S): a bell curve with spread^2 of K = 2 pi R M equal to S. The only inputs are A(M), G and the warmth", sp.simplify(odds - (S - y ** 2 / (2 * S))) == 0)

print("--- 2. The compensation lemma")
b, eta, m = sp.symbols("b eta m", real=True)
W = S + b * y - y ** 2 / (2 * S) + eta * S / 2 * (b - y / S) ** 2                  # beta = beta0 (1+b); angle - 1 = b - y/S; matter on a fixed cone has C = eta S
ystar = sp.solve(sp.diff(W, y), y)[0]
onshell = sp.simplify(W.subs(y, ystar))
check("On a fixed room the second derivative is eta S. When the room answers it is S, for every eta", sp.simplify(sp.diff(W, b, 2) - eta * S) == 0 and sp.simplify(sp.diff(onshell, b, 2) - S) == 0)
SM, AM, H, bc = [sp.Function(k) for k in ("s", "a", "g", "bc")]                      # h(z) = (z - 1)^2 g(z), any g
beta = sp.symbols("beta", positive=True)
full = SM(m) + beta * m + AM(m) * (beta / bc(m) - 1) ** 2 * H(beta / bc(m))
grad = sp.diff(full, m).subs(beta, bc(m)).doit()
check("Exactly, and not only for small changes: any extra term of second order in (angle - 1) leaves the smooth room a solution, and ln Z(beta) as it was",
      sp.simplify(grad - sp.diff(SM(m), m) - bc(m)) == 0 and sp.simplify(full.subs(beta, bc(m)) - SM(m) - bc(m) * m) == 0)
bend = sp.simplify(sp.diff(W, y, 2) * S)
check("But the bend of ln Z in the mass is -(1 - eta)/S. For eta > 1 the smooth room is a lowest point and not a highest one", sp.simplify(bend + 1 - eta) == 0, "eta = C on a fixed cone over the WHOLE S. Weak spot")

print("--- 3. In numbers")
# Units: S0 = 1. mu = 2GM/R. Off the smooth solution: ln Z = s(mu) + beta mu / 2 ..., with s = rho^2, beta in units of 2 pi R.
size = lambda mu: max(np.roots([1, 0, -1, mu]).real)
warm = lambda mu: 2 * size(mu) / (3 * size(mu) ** 2 - 1)                           # -ds/dmu
mu_try = rng.uniform(.02, .3)
check("beta(M) = - dS/dM along the family", abs((size(mu_try - 1e-5) ** 2 - size(mu_try + 1e-5) ** 2) / 2e-5 / warm(mu_try) - 1) < 1e-7)
cuts = {"heat kernel (C/S = 1)": lambda t: (1 - t) ** 2 / (2 * t), "wall by volume (3)": lambda t: (t ** -3 + 3 * t - 4) / 4,
        "left-handed on H3 (18/11)": lambda t: (7 * t ** -3 + 30 / t + 51 * t - 88) / 88, "none (0)": lambda t: 0.}
second = lambda f, at, h=1e-3: (f(at + h) - 2 * f(at) + f(at - h)) / h ** 2
fixed = {k: second(h, 1.) for k, h in cuts.items()}


def answer(h, bt, share):
    """Stationary value of ln Z over the mass, near the smooth solution. `share`: how much of the area term is matter's."""
    lnZ = lambda mu: size(mu) ** 2 + bt * mu + share * size(mu) ** 2 * h(bt / warm(mu))
    slope = lambda mu: (lnZ(mu + 1e-5) - lnZ(mu - 1e-5)) / 2e-5
    start = brentq(lambda mu: warm(mu) - bt, -.2, .3)
    left, right = start - 1e-3, start + 1e-3
    assert slope(left) * slope(right) < 0
    return lnZ(brentq(slope, left, right, xtol=1e-13))


print("      C/S on a fixed cone:", ", ".join(f"{k} -> {v:.3f}" for k, v in fixed.items()))
check("On a fixed cone the cuts differ", max(fixed.values()) - min(fixed.values()) > 2.9)
worst, far = 0., 0.
for share in (.1, .25, .5, .95):
    free = lambda t: answer(cuts["none (0)"], t, share)
    for k, h in cuts.items():
        eta_ = share * fixed[k]
        if abs(eta_ - 1) < .1:                                                     # the bend is nearly zero: the search for the solution fails. Said, not hidden
            print(f"      left out: {k} at share {share}, bend too small ({1 - eta_:.2f})")
            continue
        f = lambda t: answer(h, t, share)
        v = second(f, 1., 5e-3)
        worst, far = max(worst, abs(v - 1)), max(far, abs(f(1.1) - free(1.1)))
        print(f"      matter's share {share}: {k} -> C/S = {v:.4f}, smooth room is a {'highest' if eta_ < 1 else 'LOWEST'} point")
check("When the room answers they all give one, whatever part of the area term is matter's", worst < 2e-3)
check("Also ten percent away from the empty room ln Z is the same for all", far < 1e-9)

print("--- 4. The log term")
a, c, n, V, w = sp.symbols("a c n V w", positive=True)
a_sm, c_sm = 1991 / 720, 1698 / 720
ln = np.log(1.7e26 / 1.6e-35)                                                      # radius of our room over the Planck length
S_room = np.pi * (1.7e26 / 1.616e-35) ** 2
print(f"      S = {S_room:.1e}, ln = {ln:.0f}. C - S from the logs on a fixed ball: {-4 * (c_sm - a_sm) * ln:.0f}")
check("If the log terms of the known kinds do not match, the factor one is off by 1 part in 10^120", 1e-121 < abs(4 * (c_sm - a_sm) * ln) / S_room < 1e-119, f"{abs(4 * (c_sm - a_sm) * ln) / S_room:.0e}")
# First look: conformal matter in a room of negative dark energy, split by an edge H2. f = r^2 - 1 - 2 mu / r, smooth at r_h. Trace anomaly (c W^2 - a E4) / 16 pi^2.
rh = sp.symbols("r_h", positive=True)
mu = (rh ** 3 - rh) / 2
bt = 4 * sp.pi / (3 * rh - 1 / rh)
f = r ** 2 - 1 - 2 * mu / r
W2 = sp.simplify((sp.diff(f, r, 2) - 2 * sp.diff(f, r) / r + 2 * (f + 1) / r ** 2) ** 2 / 3)       # Weyl^2 for ds^2 = f dt^2 + dr^2/f + r^2 dH2
E4 = sp.simplify(sp.diff(2 * (f + 1) * sp.diff(f, r) * 2, r) / r ** 2)                             # sqrt(g) E4 = d/dr [ 4 (f + 1) f' ]
check("Weyl^2 = 48 mu^2 / r^6", sp.simplify(W2 - 48 * mu ** 2 / r ** 6) == 0)
intW = sp.simplify(bt * V * sp.integrate(sp.expand(48 * mu ** 2 * r ** -4), (r, rh, sp.oo)))
edge = sp.simplify(-bt * V * (4 * (f + 1) * sp.diff(f, r)).subs(r, rh))                            # the end at the horizon. The far end: next check
check("The Euler term from the edge does not change with the temperature: -16 pi V", sp.simplify(edge + 16 * sp.pi * V) == 0, f"{edge}")
lnZ0 = sp.simplify(V * rh ** 2 - bt * V * mu / sp.pi)                              # 4G ln Z = area - beta E, with dE = dS/beta
check("First law for this room", sp.simplify(sp.diff(V * rh ** 2, rh) - bt * sp.diff(V * mu / sp.pi, rh)) == 0)
vol = -2 * sp.pi / 3 * lnZ0                                                        # volume with its counterterms, from ln Z = -6 vol / (16 pi G)
check("Weyl^2 + 24 volume = the edge term. So the far end drops out with the usual counterterms", sp.simplify(intW + 24 * vol - edge) == 0)
nb = 2 / (3 * rh - 1 / rh)                                                                         # beta / 2 pi
dW = sp.simplify(sp.diff(sp.diff(intW, rh) / sp.diff(nb, rh), rh) / sp.diff(nb, rh)).subs(rh, 1)
C_log = sp.simplify(c * dW / (16 * sp.pi ** 2))
S_log = sp.simplify(-a * edge / (16 * sp.pi ** 2))
slope = lambda ex: sp.diff(ex, rh) / sp.diff(nb, rh)
C0, Sv = sp.simplify(slope(slope(lnZ0)).subs(rh, 1)), sp.simplify((lnZ0 - slope(lnZ0)).subs(rh, 1))
check("Einstein's equation gives C = S here too. So a log times the volume changes both alike, and only c - a is left over", sp.simplify(C0 - Sv) == 0 and Sv == V)
print(f"      room answers, conformal matter: S_log = {S_log}, C_log = {C_log}")
check("Here too C_log / S_log = c/a: a from Euler's number, c from Weyl^2, which is second order in the change of temperature", sp.simplify(C_log / S_log - c / a) == 0)

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
