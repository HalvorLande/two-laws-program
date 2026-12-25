"""Sprint 12, turn 1 (Opus). Target J1: exact identities, and the universal log term on a ball in four dimensions.

Part 1  Capacity C = spread^2 of K = -log rho, against the Renyi numbers. Factor 2 and sign.
Part 2  The warm gas on S1 x H3 (= Rindler = ball). Spin 0, 1/2, 1. C/S and the log terms.
Part 3  C_log = -4c for every conformal theory in 4D, from <TT> alone. No map, no replica.
Part 4  The covariant cut (heat kernel on a cone): spin 0, 1/2, 1, contact terms, and where C stops being defined.

Run:  python -B -X utf8 -W error s12_t001_identities_and_log.py [seed]
"""
import sys

import numpy as np
import sympy as sp
from scipy.integrate import quad

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Identities")
n, e = sp.symbols("n epsilon", positive=True)
S, C, k3, k4 = sp.symbols("S C k3 k4")
lnZ = -S * e + C * e ** 2 / 2 - k3 * e ** 3 / 6 + k4 * e ** 4 / 24                # ln tr rho^(1+e) = cumulants of -K
renyi = sp.expand(lnZ / -e)
at_one = lambda f, order: sp.simplify(sp.diff(f, e, order).subs(e, 0))
refined = sp.simplify((1 + e) ** 2 * sp.diff(e / (1 + e) * renyi, e))             # Dong: n^2 d/dn ((n-1)/n S_n)
check("C = -2 dS_n/dn at n = 1. The charter's '-dS_n/dn' is C/2", at_one(renyi, 1) == -C / 2)
check("C = - d(refined S_n)/dn at n = 1. Here there is no 2", at_one(refined, 1) == -C and at_one(refined, 0) == S)
p = rng.dirichlet(np.ones(7) * .4)
K = -np.log(p)
S_, C_ = p @ K, p @ K ** 2 - (p @ K) ** 2
Sn = lambda m: np.log((p ** m).sum()) / (1 - m)
h = 1e-4
slope = (Sn(1 + h) - Sn(1 - h)) / 2 / h
check("The same with random odds", abs(-2 * slope / C_ - 1) < 1e-5 and abs(-slope / C_ - .5) < 1e-5, f"C = {C_:.6f}, -2 S' = {-2 * slope:.6f}, -S' = {-slope:.6f}")

print("--- 2. The warm gas on H3, temperature 1/(2 pi n)")
lam, b = sp.symbols("lambda beta", positive=True)
# Plancherel density per volume = g (lam^2 + s^2) / (2 pi^2), energy = lam (all conformal)
bose = lambda q: {0: sp.pi ** 2 / (6 * b), 2: sp.pi ** 4 / (45 * b ** 3)}[q]       # int lam^q (-ln(1 - e^-b lam))
fermi = lambda q: {0: sp.pi ** 2 / (12 * b), 2: 7 * sp.pi ** 4 / (360 * b ** 3)}[q]
num = lambda q, f: quad(f, 0, 60)[0]
ok = all(abs(num(q, lambda x: -x ** q * np.log1p(-np.exp(-x)) if x > 0 else 0.) - float(bose(q).subs(b, 1))) < 1e-7
         and abs(num(q, lambda x: x ** q * np.log1p(np.exp(-x))) - float(fermi(q).subs(b, 1))) < 1e-7 for q in (0, 2))
check("The four integrals", ok)
V = sp.symbols("V")
gas = {"spin 0": V / (2 * sp.pi ** 2) * bose(2),
       "left-handed": 2 * V / (2 * sp.pi ** 2) * (fermi(2) + fermi(0) / 4),
       "light, bulk only": 2 * V / (2 * sp.pi ** 2) * (bose(2) + bose(0))}
anomaly = {"spin 0": (sp.Rational(1, 360), sp.Rational(1, 120)), "left-handed": (sp.Rational(11, 720), sp.Rational(1, 40)),
           "light, bulk only": (sp.Rational(31, 180), sp.Rational(1, 10))}
SC = {}
for name, f in gas.items():
    f = f.subs(b, 2 * sp.pi * n)
    s, c = [sp.simplify(x.subs(n, 1)) for x in (f - n * sp.diff(f, n), n ** 2 * sp.diff(f, n, 2))]
    a_, c_ = anomaly[name]
    SC[name] = s, c
    print(f"      {name}: S = {s}, C = {c}, C/S = {sp.simplify(c / s)}; log terms with V = -2 pi ln: S {s.subs(V, -2 * sp.pi)}, C {c.subs(V, -2 * sp.pi)}; -4a = {-4 * a_}, -4c = {-4 * c_}")
ratio = {k: sp.simplify(v[1] / v[0]) for k, v in SC.items()}
logs = {k: tuple(x.subs(V, -2 * sp.pi) for x in v) for k, v in SC.items()}
check("Spin 0: C/S = 3 = c/a. The '3' of a T^4 gas is right here", ratio["spin 0"] == 3)
check("Left-handed: C/S = 18/11 = c/a, not 3: near an edge the wave length is as large as the distance, so T^4 alone is wrong", ratio["left-handed"] == sp.Rational(18, 11))
check("C_log = -4c for all three", all(logs[k][1] == -4 * anomaly[k][1] for k in logs))
check("S_log = -4a for spin 0 and 1/2. For light the bulk gives -16/45, not -31/45", all(logs[k][0] == -4 * anomaly[k][0] for k in ("spin 0", "left-handed")) and logs["light, bulk only"][0] == -sp.Rational(16, 45))
lack = -4 * anomaly["light, bulk only"][0] - logs["light, bulk only"][0]
check("What is missing for light is -1/3 in S and nothing in C. So edge modes move C/S from 9/8 to 18/31", lack == -sp.Rational(1, 3) and ratio["light, bulk only"] == sp.Rational(9, 8)
      and logs["light, bulk only"][1] / (logs["light, bulk only"][0] + lack) == sp.Rational(18, 31))
a_sm, c_sm = [sum(m * anomaly[k][i] for k, m in (("spin 0", 4), ("left-handed", 45), ("light, bulk only", 12))) for i in (0, 1)]
print(f"      known kinds (4, 45, 12): a = {a_sm} = {float(a_sm):.4f}, c = {c_sm} = {float(c_sm):.4f}, c/a = {float(c_sm / a_sm):.4f}. A log ratio, no gravitons, not used here")

print("--- 3. C on a ball from <TT> alone")
# K_A - K_A' kills the empty state, so <K_A K_A> = <K_A K_A'>, and the two never meet except at the edge.
# <T00(x) T00(y)> = (3/4) C_T / |x - y|^8 at one time. C_T = 40 c / pi^4. Radius 1. r = 1 - p inside, s = 1 + q outside, u = p + q > cut.
P, Q, u, cc = sp.symbols("p q u c", positive=True)
r, s = 1 - P, 1 + Q
C_T = 40 * cc / sp.pi ** 4
angles = 8 * sp.pi ** 2 / 6                                                        # / (r s) [ (s-r)^-6 - (s+r)^-6 ]; the second is regular at the edge
front = 4 * sp.pi ** 2 * sp.Rational(3, 4) * C_T / 4 * angles
poly = sp.expand(r * s * (1 - r ** 2) * (s ** 2 - 1))
inner = sp.expand(sp.integrate(sp.expand(poly.subs(Q, u - P)), (P, 0, u)))
series = {k: sp.simplify(front * inner.coeff(u, k)) for k in range(3, 7)}
print("      C = int du [", ", ".join(f"{v} u^{k - 6}" for k, v in series.items()), "]")
check("C_log = -4c for every conformal theory in 4D: the 1/u term is -4c", sp.simplify(series[5] + 4 * cc) == 0)
check("The area term is + (number) x c / cut^2, always positive. It hangs on the cut, the log does not", sp.simplify(series[3] - sp.Rational(80, 3) * cc) == 0 and series[4] == 0)
flat = 4 * sp.pi ** 2 * sp.Rational(3, 4) * C_T * sp.pi / 3 * sp.Rational(1, 6)    # flat edge, per area: int x x' / (x+x')^6 -> int du /(6 u^3)
check("A flat edge gives the same area term", sp.simplify(flat * 4 * sp.pi - series[3]) == 0)
gauss = quad(lambda y: 2 * np.pi * y * (1 + y * y) ** -4, 0, np.inf)[0]
check("The integral along the edge is pi/3", abs(gauss - np.pi / 3) < 1e-10)
hyper = 2 * V * sp.pi ** 3 * 3 / 120 * C_T                                         # -2 S' of Perlmutter, 1308.1083
check("It agrees with Perlmutter's S' only with the factor 2 of part 1", sp.simplify(hyper.subs(V, -2 * sp.pi) + 4 * cc) == 0)

print("--- 4. The covariant cut")
# Orbifold: n = 1/N. Heat kernel trace on the cone = (1/N) sum_j chi(theta_j) / (4 sin^2), theta_j = pi j / N.
f0 = lambda x: (1 / x - x) / 12
f1 = lambda x: 2 * f0(x) - (1 - x)
bad = 0.
for N in (3, 5, 7, 11, 21):
    t = np.pi * np.arange(1, N) / N
    d = 4 * np.sin(t) ** 2
    sign = (-1.) ** np.arange(1, N)
    bad = max(bad, abs((1 / d).sum() / N - f0(1 / N)), abs(-(sign * 2 * np.cos(t) / d).sum() / N - f0(1 / N)), abs(((2 * np.cos(2 * t) + 2 - 2) / d).sum() / N - f1(1 / N)))
check("On the cone: spin 0 and left-handed go like (1/n - n)/12, light like two of spin 0 minus (1 - n)", bad < 1e-11, "n = 1/3, 1/5, 1/7, 1/11, 1/21. My first formula for left-handed was off by 2, and the sum caught it")
unit = sp.Rational(1, 6)
cone = {"spin 0": (1 / n - n) / 12, "left-handed": (1 / n - n) / 12, "light": (1 / n - n) / 6 - (1 - n)}
rows = {k: tuple(sp.simplify(x.subs(n, 1) / unit) for x in (f - n * sp.diff(f, n), n ** 2 * sp.diff(f, n, 2))) for k, f in cone.items()}
print("      (S, C) in units A/(48 pi cut^2):", rows)
check("C/S is 1 for spin 0 without coupling to curvature and for left-handed, whatever the cut on proper time, and also for Pauli-Villars", rows["spin 0"] == (1, 1) and rows["left-handed"] == (1, 1))
check("The contact term of light is linear in n: it changes S to -4 and leaves C at 2. C/S = -1/2", rows["light"] == (-4, 2))
xi = sp.symbols("xi")
two_props = 4 * np.pi ** 2 * quad(lambda y: 2 * np.pi * y * 2 * ((1 - np.exp(-y * y / 4)) / (4 * np.pi ** 2 * y * y)) ** 2, 1e-6, np.inf)[0] * 48 * np.pi
check("Spin 0 with coupling xi: S = 1 - 6 xi. C = 1 - 12 xi + 12 ln2 xi^2 if each line is cut", abs(two_props - 12 * np.log(2)) < 1e-5, f"at xi = 1/6: S = 0, C = {1 - 2 + 12 * np.log(2) / 36:.3f}, which is below zero")
loose = [quad(lambda v: 1 / (v * (1 - v)), g, 1 - g)[0] for g in (1e-2, 1e-4, 1e-6)]
check("If the whole loop is cut instead, the xi^2 term has no value: it grows like a log. So C with a contact term is not defined by the cone", loose[2] - loose[1] > 9 and abs((loose[2] - loose[1]) / (loose[1] - loose[0]) - 1) < .01, ", ".join(f"{x:.1f}" for x in loose))

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
