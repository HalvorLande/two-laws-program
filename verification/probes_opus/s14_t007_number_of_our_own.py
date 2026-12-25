"""Sprint 14, turn 7 (Opus). D3: is there a number that only the Three Laws give?

W = the usual world: quantum theory, the known particles with massive neutrinos, Einstein's gravity as an effective theory, a constant.

Part 1  Row 15 and ordinary quintessence allow the same histories. So they give the same neutrino limit.
Part 2  The first room: its random walk in size is the usual random walk of a field, step by step.
Part 3  How the walk's exponent was chosen: 2/57 is a guess with a free power.
Part 4  faint, against what others expect of quantum gravity.
Part 5  Finite rooms: how large is what W does not have?
Part 6  All 79 rows, sorted by what W says of them. The sorting is judgment, not a computation.
Part 7  Which row each rival breaks, and how many rows rest on it.

Run:  python -B -X utf8 -W error s14_t007_number_of_our_own.py
"""
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


rng = np.random.default_rng(0)

print("--- 1. Row 15 and neutrinos")
N = np.linspace(-3.4, 0, 3001)                                          # back to z = 29
worst, vmin = 0., 9.
for _ in range(12):
    # any smooth 1+w between 0 and 2: that is all row 15 (>= 0) and pace (<= 2) ask of an even part that keeps to itself
    knots = np.linspace(-3.4, 0, 9)
    ow = 2 / (1 + np.exp(-CubicSpline(knots, rng.normal(-3, 1.5, 9))(N)))
    I = np.concatenate([[0], np.cumsum((ow[1:] + ow[:-1]) / 2 * np.diff(N))])
    rho = 3 * .69 * np.exp(-3 * (I - I[-1]))
    E = .31 * np.exp(-3 * N) + rho / 3                                  # H^2, M = 1
    d = np.sqrt(ow * rho / E)
    phi = np.concatenate([[0], np.cumsum((d[1:] + d[:-1]) / 2 * np.diff(N))])
    V = rho * (1 - ow / 2)
    vmin = min(vmin, V.min())
    lnV = CubicSpline(phi, np.log(V))
    def rhs(n, u):
        rm, v = .93 * math.exp(-3 * n), math.exp(float(lnV(u[0])))
        H2 = (rm + v) / (3 - u[1]**2 / 2)
        return [u[1], -(3 - u[1]**2 / 2) * u[1] + u[1] * rm / (2 * H2) - v * float(lnV(u[0], 1)) / H2]
    s = solve_ivp(rhs, (N[0], 0), [0., d[0]], t_eval=N[::50], rtol=1e-9, atol=1e-11)
    H2 = (.93 * np.exp(-3 * s.t) + np.exp(lnV(s.y[0]))) / (3 - s.y[1]**2 / 2)
    worst = max(worst, np.abs(H2 / E[::50] - 1).max())
check("Every smooth history that we drew with -1 < w < 1 is that of an ordinary rolling field with V >= 0", worst < 1e-4 and vmin >= 0, f"12 random ones, integrated forward, H^2 off by {worst:.0e}")
print("     Same set of H(z), same data, same limit on the neutrinos: 0.089 eV in our fit of Sprint 7. The difference is zero by construction")

print("--- 2. The first room")
ph = sp.Symbol("phi")
H = sp.Function("H")(ph)                                                # M = 1, Hamilton-Jacobi: dphi/dN = -2 H'/H
S = 8 * sp.pi**2 / H**2
mu, noise = -2 * H.diff(ph) / H, H**2 / (4 * sp.pi**2)                  # push and spread^2 of the field per crossing
n = sp.simplify(S.diff(ph) * mu)
spread = sp.simplify(S.diff(ph)**2 * noise)
eps = 2 * (H.diff(ph) / H)**2
check("Growth per crossing n = 2 eps S", sp.simplify(n - 2 * eps * S) == 0)
check("The size walks with spread^2 = 2n per crossing, for EVERY potential. So drift is the usual rule, not a new one", sp.simplify(spread - 2 * n) == 0)
ito = sp.simplify(S.diff(ph, 2) * noise / 2)
quad = {H: 1 + sp.Symbol("e1") * ph + sp.Symbol("e2") * ph**2 / 2}
val = sp.simplify((ito / S).subs(quad).doit().subs(ph, 0))
size = sp.simplify(ito.subs(quad).doit().subs(ph, 0))
check("What differs is only which second-order push one writes. It is of order (slow roll) x 1, against n = 1e9", sp.simplify(size - (6 * sp.Symbol("e1")**2 - 2 * sp.Symbol("e2"))) == 0, f"extra push = {size} natural units per crossing")
nn = 2 / 2.1e-9
print(f"     So the relative difference is below 1/n = {1 / nn:.0e} times a slow-roll number")
c, mp_, sg = sp.symbols("c mu sigma2", positive=True)
x = sp.Symbol("x", negative=True)
# time to walk a length L: mean of exp(x T) is exp(L (mu - sqrt(mu^2 - 2 sigma2 x))/sigma2)
cum = (mp_ - sp.sqrt(mp_**2 - 2 * sg * x)) / sg
k = [sp.simplify(sp.diff(cum, x, i).subs(x, 0).subs({sg: 2 * mp_})) for i in (1, 2, 3)]
check("Steady walk, per crossing: spread^2 of the end time 2/n, third cumulant 12/n^2. It adds up evenly, so far-apart scales are not tied", sp.simplify(k[1] / k[0] - 2 / mp_) == 0 and sp.simplify(k[2] / k[0] - 12 / mp_**2) == 0)
print(f"     Sprint 12: reading the edge adds a share f r/64 to the spots, with f unknown. For r < 0.036 (IMPORTED) that is below {.036 / 64:.1e} f, and if it is the same at all lengths it cannot be told from another n")
print("     The same numbers as for a field on a straight slope. No limit on r, running or lean comes out beyond one ordinary field that rolls slowly")

print("--- 3. A guess with a free power")
print("     If n goes like 1/(crossings left)^p, spots are weaker at small lengths by p/57 per e-fold and r = 16 eps_end/57^p:")
for p in (1, 2, 3):
    print(f"       p = {p}: tilt {-p / 57:.3f}, r = {16 / 57**p:.1e} x eps_end")
check("Sprint 6's 2/57 = 0.035 rests on p = 2. dn/dN = c n^(1+1/p) has no number of its own for any p, so p was read off the sky", all(abs(((57.**-p - 58.**-p) / 57.**-p) - p / 57) < .003 * p for p in (1, 2, 3)))

print("--- 4. No weak charge")
gmin = lambda M, b: math.sqrt(2 * math.pi) * math.exp(-b * math.pi * M * M)
lore = 1e12 / 2.435e27                                                  # g > Lambda/M with nothing new below 1 TeV
Mb = math.sqrt(math.log(math.sqrt(2 * math.pi) / lore) / math.pi)
qexp = 1e-21 * math.sqrt(4 * math.pi / 137.036)
Mx = math.sqrt(math.log(math.sqrt(2 * math.pi) / qexp) / math.pi)
print(f"     Magnetic weak gravity (IMPORTED conjecture): g > cutoff/M = {lore:.0e} for a cutoff above 1 TeV")
print(f"     Ours, bold count: the same if the laws hold down to holes of {Mb:.1f} Planck masses. Atoms' limit 1e-21 e needs {Mx:.1f}, that is radius {2 * Mx:.0f}")
check("At the hole that today's limit needs, others expect a stronger bound than we do. By careful counts ours is weaker still", gmin(Mx, 1) < lore and gmin(Mx, 12) < 1e-200, f"{gmin(Mx, 1):.0e} against {lore:.0e}; careful {gmin(Mx, 12):.0e}")

print("--- 5. What only a finite room has")
lP, R = 1.616255e-35, 299792458 / (67.4e3 / 3.0856775814913673e22) / math.sqrt(.69)
S0 = math.pi * (R / lP)**2
rowsf = [("share of one unit in the room's ways, 1/S", 1 / S0), ("bend of the room over 1 m, (L/R)^2", (1 / R)**2), ("the same over 1 AU", (1.496e11 / R)**2),
         ("warmth of the edge, in kelvin", 1.0545718e-34 * 299792458 / (2 * math.pi * 1.380649e-23 * R))]
for t, v in rowsf:
    print(f"     {t}: {v:.1e}")
print(f"     distance between levels: about e^(-{S0:.1e}) of the energy range. Two of the four lines above (bend, warmth) W has as well, from its constant")
print(f"     the edge's own blur, as a share of the radius, IF its factor is one (open since Sprint 12, errata 6): {.28 * lP / R:.1e}")
print(f"     Equal steps of area: row 16 allows none above about 2 Planck areas. Rivals: 4 ln 2 = {4 * math.log(2):.2f}, 4 ln 3 = {4 * math.log(3):.2f}, 8 pi = {8 * math.pi:.1f}. W has no steps at all")
check("What only a finite room has is below 1e-50 at 1 m, by direct effects", max(1 / S0, (1 / R)**2, .28 * lP / R) < 1e-50)
print("     An indirect one: a box should hold no more than its edge allows (Cohen, Kaplan, Nelson). What it does to the electron's magnet a_e is in dispute. IMPORTED estimates:")
al, x_ = 1 / 137.036 / (2 * math.pi), .511e6
est = {}
for t, Mp in (("M reduced", 2.435e27), ("M full", 1.2209e28)):
    est[t] = [al * (x_ / Mp)**q for q in (.5, 2 / 3, 1)]
    print(f"       {t}: (m/M)^(1/2) {est[t][0]:.1e} (2103.04509), (m/M)^(2/3) {est[t][1]:.1e} (hep-th/9803132), m/M {est[t][2]:.1e} (1911.05778, order m/M; the factor alpha/2pi is put in here)")
check("The largest is about a tenth of today's error 1.3e-13 on a_e (IMPORTED). The estimates span more than ten powers of ten", all(5 < 1.3e-13 / e[0] < 25 and e[0] / e[2] > 1e10 for e in est.values()))

print("--- 6. All 79 rows")
root = Path(__file__).resolve().parents[2]
rows = {}
for line in (root / "docs/toe_sprint8_2026_12/frozen_s8/1_chain.md").read_text(encoding="utf8").splitlines():
    cells = [c.strip() for c in line.split("|")[1:-1]]
    if len(cells) == 8 and cells[0] not in ("Id", "---"):
        rows[cells[0].replace("*", "").strip()] = [q for q in cells[3].split()]
AUDIT = {
    "W starts from it, or has it as a theorem": "odds U C 1 X moves H rel P S cone G T 2 3 5 6 7 flow 8 reach 7b 9 13 20 15 told open answer relative sharp quarter balance even form magnets sides engine kept",
    "W finds it by the usual calculation": "both pair 16 fill hot pace tilt spots ratio drift awake first",
    "W allows it and does not ask for it": "D J J2 Z edge dark still",
    "about holes, where W is silent and others expect the same": "M hole 17 18a 18b inside faint force jitter",
    "about viewpoints, beginnings or the room as a whole: no test is known": "19 whole pasts throat order price ends arrow shrink down next size",
}
flat = [r for v in AUDIT.values() for r in v.split()]
check("Every row of the chain is sorted, and once only", len(rows) == 79 and len(flat) == 79 and set(flat) == set(rows), f"{len(rows)} rows, {len(flat)} sorted, missing {sorted(set(rows) - set(flat))}, extra {sorted(set(flat) - set(rows))}")
for t, v in AUDIT.items():
    print(f"       {len(v.split()):2d}  {t}")
print("     The sorting is our judgment. The check says only that no row was left out")


def above(r):
    seen, todo = set(), [r]
    while todo:
        for k_, v_ in rows.items():
            if k_ not in seen and todo[0] in v_:
                seen.add(k_)
                todo.append(k_)
        todo.pop(0)
    return seen


print("--- 7. Rivals: which row each one breaks, and how many rows rest on it")
for t, r in [("rolling dark energy", "still"), ("rolling price of area", "J2"), ("gravity that is always settled", "pair"), ("collapse by a law of its own", "1"), ("shaking in Planck steps", "16"),
             ("an ether, two top speeds", "rel"), ("old holes that fall asleep", "awake"), ("small charges", "faint")]:
    print(f"       {t:32s} {r:6s} {len(above(r))} more")
check("The count agrees with the frozen table (row 1: 65 more, row C: 73 more, row 16: 3 more)", [len(above(r)) for r in ("1", "C", "16")] == [65, 73, 3])
print("     The usual world with a constant breaks none of these eight. So all eight together tell us from the rivals, and not from it")

print(f"\n{sum(results)}/{len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
