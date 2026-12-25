"""Sprint 14, turn 10 (Opus). Which way of counting does the row drift use, and does it matter?

One field rolls slowly, M = 1. Clock: e-folds N. S = 8 pi^2 / H^2 is the size of the room in natural units.
Push of the field: -2 H'/H. Spread^2 per e-fold: D = H^2/(4 pi^2). n = 2 eps S.
A rule for the noise with number a (0 Ito, 1/2 Stratonovich, 1 Haenggi-Klimontovich) adds a D'/2 to the push.

Part 1  In balance (no net flow): how many ways per unit of field, and per unit of size, for each a.
Part 2  The row drift of Physics II with these ways gives back the growth, for every a. So the row is right in full.
Part 3  With the even case (as many kinds at each size) something is left over. The even case is a = 1 in the size, not in the field.
Part 4  How large is it, against what the noise D itself leaves out?
Part 5  A walk on a grid: Ito's walk comes to rest where part 1 says.
Part 6  Errata 7: the factor (H_end/H_*)^2.

Run:  python -B -X utf8 -W error s14_t010_drift_measure.py
"""
import math

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


ph, a = sp.symbols("phi a", real=True)
H = sp.Function("H", positive=True)(ph)
S, D, push = 8 * sp.pi**2 / H**2, H**2 / (4 * sp.pi**2), -2 * H.diff(ph) / H
eps = push**2 / 2
eps2 = push * eps.diff(ph) / eps
Sp = S.diff(ph)
n = sp.simplify(Sp * push)
V = sp.simplify(Sp**2 * D)                                              # spread^2 of the size
zero = lambda e: sp.simplify(sp.expand(sp.simplify(e))) == 0
dS = lambda f: f.diff(ph) / Sp

print("--- 1. Ways in balance")
m = push + a * D.diff(ph) / 2
ln_p = S + (a - 1) * sp.log(D)                                          # claimed: ways per unit of field
check("No net flow in the field: ways per unit of field go like e^S D^(a-1)", zero(m - (D * ln_p.diff(ph) + D.diff(ph)) / 2), "alike in the field only for a = 1")
ln_w = ln_p - sp.log(Sp**2) / 2                                         # per unit of size: divide by |dS/dphi|
r = dS(ln_w)
check("Rise of the ways per unit of size: r = 1 - (2 a eps + eps2/2)/n", zero(r - 1 + (2 * a * eps + eps2 / 2) / n))
check("a = 0: they go like e^S / sqrt(eps), as Astra found", zero(sp.diff(ln_w.subs(a, 0) - S + sp.log(eps) / 2, ph)))

print("--- 2. The row drift in full")
growth = n + a * Sp * D.diff(ph) / 2 + Sp.diff(ph) * D / 2              # Ito's formula for S
row = (V * r + dS(V)) / 2
check("Growth = (spread^2 r + rise of spread^2)/2, for every a and every H", zero(growth - row))

print("--- 3. The even case")
even = (V + dS(V)) / 2
check("Growth less the even case: -(2 a eps + eps2/2)", zero(growth - even + 2 * a * eps + eps2 / 2))
check("The even case is n + (rise of spread^2)/2: the rule a = 1, written in the size", zero(even - n - dS(V) / 2))
check("Gemini's guess fails: 'alike in the field' (a = 1) is off by 2 eps + eps2/2, and Ito by eps2/2", zero((growth - even).subs(a, 1) + 2 * eps + eps2 / 2) and zero((growth - even).subs(a, 0) + eps2 / 2) and not zero(sp.diff(ln_p.subs(a, 0) - S, ph)))

print("--- 4. How large")
P, e1, e2 = 2.1e-9, .002, .03
nn = 2 / P
for name, av in (("Ito", 0), ("Stratonovich", .5), ("Haenggi-Klimontovich", 1)):
    off = 2 * av * e1 + e2 / 2
    print(f"       {name:21s} left over {off:.4f} natural units per crossing, {off / nn:.2e} of n")
C = np.euler_gamma + math.log(2) - 2
nlo = -2 * (C + 1) * e1 - C * e2                                        # IMPORTED: Stewart and Lyth, first correction to the spots
print(f"     The first correction to the usual formula for the spots is {nlo:.3f} of them (IMPORTED). D = H^2/(4 pi^2) leaves it out")
check("What D leaves out is more than 1e8 times what is left over. So this walk cannot tell the ways of counting apart", abs(nlo) * nn / (2 * e1 + e2 / 2) > 1e8, f"{abs(nlo) * nn / (2 * e1 + e2 / 2):.0e}")
print("     And it is no upper limit on what a theory of the first room could say. It only says that this one is too coarse")

print("--- 5. A walk on a grid")
# toy numbers, not our sky: ln S = s0 + b y + c y^2, so that eps changes and the ways in balance can be seen
y = np.linspace(-1, 1, 4001)
h = y[1] - y[0]
Hf = lambda t: np.sqrt(8 * np.pi**2 / np.exp(1.2 + .5 * t + .25 * t**2))
Sf = lambda t: 8 * np.pi**2 / Hf(t)**2
Df = lambda t: Hf(t)**2 / (4 * np.pi**2)
pf = lambda t: .5 + .5 * t                                              # -2 H'/H = (ln S)'
# flux between neighbours, Ito: J = push p - (D p)'/2, made discrete with exact weights (Scharfetter-Gummel)
mid = (y[1:] + y[:-1]) / 2
bern = lambda q: np.where(np.abs(q) < 1e-9, 1 - q / 2, q / np.expm1(np.where(np.abs(q) < 1e-9, 1., q)))
q = 2 * pf(mid) * h / Df(mid)
u = np.ones_like(y)                                                     # u = D p, solved from J = 0 link by link
for i in range(len(mid)):
    u[i + 1] = u[i] * bern(-q[i]) / bern(q[i])
p = u / Df(y)
per_size = p / np.gradient(Sf(y), y, edge_order=2)
eps_y = pf(y)**2 / 2
k = slice(400, -5)
spread = lambda f: np.ptp(np.log(f[k] / f[k][0]))
fit = spread(per_size * np.sqrt(eps_y) / np.exp(Sf(y)))
bad = spread(per_size / np.exp(Sf(y)))
check("Ito's walk at rest has e^S/sqrt(eps) ways per unit of size, and not e^S", fit < 1e-4 and bad > .1, f"log off by {fit:.0e} and by {bad:.2f}")

print("--- 6. Errata 7")
f_, r_, Hr, e_end, P_ = sp.symbols("f r h e P", positive=True)          # h = H_end/H_*
S_star = 16 / (r_ * P_)
share = f_ / (4 * e_end**2 * (S_star / Hr**2) * P_)
check("Share of the edge in the spots = (f r_*/64) (H_end/H_*)^2 / eps_end^2", sp.simplify(share - f_ * r_ * Hr**2 / (64 * e_end**2)) == 0)
al = math.sqrt(2 / 3)                                                   # an example: the potential (1 - e^(-al phi))^2, M = 1
def rhs(t, u):
    x, v = u
    E = math.exp(-al * x)
    return [v, -(3 - v * v / 2) * (v + 2 * al * E / (1 - E))]
end = lambda t, u: u[1]**2 / 2 - 1
end.terminal, end.direction = True, 1
s = solve_ivp(rhs, (0, 400), [6., 0.], events=end, rtol=1e-10, atol=1e-12, dense_output=True)
Ne = s.t_events[0][0]
H2 = lambda t: (1 - math.exp(-al * s.sol(t)[0]))**2 / (3 - s.sol(t)[1]**2 / 2)
hh = H2(Ne) / H2(Ne - 57)
check("In a plateau model, 57 crossings before its end, the factor is well below one", .05 < hh < .5, f"(H_end/H_*)^2 = {hh:.3f}, r = {8 * s.sol(Ne - 57)[1]**2:.4f}")
print("     H never rises for an ordinary field. So f r_*/64 is the most it can be, for eps_end = 1, and the text of errata 7 is an upper end")

print(f"\n{sum(results)}/{len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
