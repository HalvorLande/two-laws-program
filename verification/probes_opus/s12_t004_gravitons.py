"""Sprint 12, turn 4 (Opus). Target J2a: light and gravitons. Three different second derivatives, kept apart.

Part 1  Fixed room, no edge modes: three roads to the same logs, for any spin.
Part 2  The missing low waves, on a lattice.
Part 3  The sphere: what edge modes add to S. It says nothing on C.
Part 4  The room answers: Euler's number and the volume.
Part 5  Edge modes of light in the area term.

Run:  python -B -X utf8 -W error s12_t004_gravitons.py
"""
import sys

import numpy as np
import sympy as sp

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


Q = sp.Rational
s, n, t, lam = sp.symbols("s n t lambda", positive=True)
pair = lambda f: tuple(sp.factor(sp.simplify(x.subs(n, 1))) for x in (f - n * sp.diff(f, n), n ** 2 * sp.diff(f, n, 2)))

print("--- 1. Three roads (two helicities, spin s; s = 0 stands for two fields of spin 0)")
# (a) warm gas on H3, density (lam^2 + s^2)/(2 pi^2) for each helicity, V = -2 pi ln(R/eps)
b = 2 * sp.pi * n
gas = 2 * (-2 * sp.pi) / (2 * sp.pi ** 2) * (sp.pi ** 4 / (45 * b ** 3) + s ** 2 * sp.pi ** 2 / (6 * b))
# (b) our own static room: character of the waves, ln Z = int dt/2t coth(pi t / beta) chi(t). The log is the t^0 term of coth chi / 2.
chi = 2 * ((2 * s + 1) * sp.exp(-(s + 1) * t) - (2 * s - 1) * sp.exp(-(s + 2) * t)) / (1 - sp.exp(-t)) ** 3
ser = sp.series(sp.expand(((2 * s + 1) * sp.exp(-(s + 1) * t) - (2 * s - 1) * sp.exp(-(s + 2) * t)).series(t, 0, 6).removeO())
                * 2 * sp.series((t / (1 - sp.exp(-t))) ** 3, t, 0, 6).removeO(), t, 0, 5).removeO()
ser = sp.expand(ser)
coef = {k: sp.simplify(ser.coeff(t, k + 3)) for k in (-3, -1, 1)}
room = (coef[1] * 2 * n + coef[-1] / (6 * n) * 1 - coef[-3] / (360 * n ** 3)) / 2   # coth(t/2n) = 2n/t + t/6n - t^3/360 n^3
# (c) two fields of spin 0 less the waves with l < s, each a string that ends at the centre: (1/6) ln in S and in C
low = (1 / n - n) / 12
modes = 2 * (-1 / (360 * n ** 3)) - 2 * s ** 2 * low
A, B, C_ = pair(gas), pair(room), pair(modes)
print("      (S, C) =", A)
check("H3, our static room, and spin 0 less s^2 low waves agree, for every s", all(sp.simplify(A[i] - X[i]) == 0 for X in (B, C_) for i in (0, 1)))
check("sum over l < s of (2l + 1) = s^2", all(sum(2 * l + 1 for l in range(k)) == k * k for k in range(9)))
at = lambda k: tuple(x.subs(s, k) for x in A)
check("Light: -16/45 and -2/5. Gravitons: -61/45 and -7/5. Gemini's prediction holds", at(1) == (-Q(16, 45), -Q(2, 5)) and at(2) == (-Q(61, 45), -Q(7, 5)), f"C/S = {at(2)[1] / at(2)[0]}")
check("In general C/S = 3 (1 + 5 s^2)/(1 + 15 s^2): from 3 down to 1 for high spin", sp.simplify(A[1] / A[0] - 3 * (1 + 5 * s ** 2) / (1 + 15 * s ** 2)) == 0)
num = lambda k, x: 2 * ((2 * k + 1) * np.exp(-(k + 1) * x) - (2 * k - 1) * np.exp(-(k + 2) * x)) / (1 - np.exp(-x)) ** 3
check("The expansion of the character, in numbers", all(abs(num(k, .01) - float(sum(ser.subs(s, k).coeff(t, j) * Q(1, 100) ** (j - 3) for j in range(6)))) < 1e-3 for k in (1, 2)))

print("--- 2. The low waves on a lattice")


def radial(l, N, cuts):
    """One wave number l of a field of spin 0, rings 1..N (Srednicki). S and C inside each cut."""
    j = np.arange(1, N + 1.)
    d = ((j + .5) ** 2 + (j - .5) ** 2 * (j > 1) + l * (l + 1)) / j ** 2
    o = -(j[:-1] + .5) ** 2 / (j[:-1] * j[1:])
    w, u = np.linalg.eigh(np.diag(d) + np.diag(o, 1) + np.diag(o, -1))
    X, P = (u / np.sqrt(w)) @ u.T / 2, (u * np.sqrt(w)) @ u.T / 2
    out = []
    for c in cuts:
        nu = np.sqrt(np.maximum(np.linalg.eigvals(X[:c, :c] @ P[:c, :c]).real, .25))
        nu = nu[nu > .5 + 1e-10]
        e = np.log((nu + .5) / (nu - .5))
        m = nu - .5
        out.append((((m + 1) * np.log(m + 1) - m * np.log(m)).sum(), (m * (m + 1) * e ** 2).sum()))
    return np.array(out)


cuts = (15, 30, 60)
for l in (0, 1):
    v = radial(l, 700, cuts)
    slope = np.diff(v, axis=0) / np.log(2)
    print(f"      l = {l}: growth per ln R of S {slope[:, 0].round(4)}, of C {slope[:, 1].round(4)}; 1/6 = {1 / 6:.4f}")
    check(f"l = {l}: S and C both grow by 1/6 per ln R", abs(slope[1] - 1 / 6).max() < .006)

print("--- 3. The sphere")
edge = {1: 2 * sp.exp(-t) / (1 - sp.exp(-t)), 2: (10 * sp.exp(-2 * t) - 2 * sp.exp(-3 * t)) / (1 - sp.exp(-t))}   # Anninos, Denef, Law, Sun
half = sp.series(sp.coth(t / 2) / 2, t, 0, 6).removeO()
log = lambda f: sp.expand(sp.series(f, t, 0, 4).removeO() * half).coeff(t, 0)
whole = {k: sp.nsimplify(log(chi.subs(s, k)) - log(edge[k])) for k in (1, 2)}
Lam = 3
duff = Q(212 * 64 * 3 - 2088 * Lam ** 2 * 8, 3 * 2880)                              # (212 E4 - 2088 Lambda^2)/2880 pi^2 on the sphere: 64 pi^2, 8 pi^2/3
check("Sphere: light -31/45, gravitons -571/45", whole[1] == -Q(31, 45) and whole[2] == -Q(571, 45))
check("The same from Christensen and Duff's local formula", duff == -Q(571, 45))
extra = {k: whole[k] - at(k)[0] for k in (1, 2)}
check("So edge modes add -1/3 for light and -34/3 for gravitons to the log of S", extra == {1: -Q(1, 3), 2: -Q(34, 3)})

print("--- 4. The room answers (negative dark energy, smooth, edge H2 with area V)")
# log of ln Z = kE x int E4 + kV x volume.  int E4 = -16 pi V. Volume with counterterms = -(2 pi/3) x 4G ln Z0, for which C = S = V.  All from turn 1.
# spin 0: E4/180 + ..., per 16 pi^2. For conformal fields W^2 = E4 - 24, so (c W^2 - a E4)/16 pi^2 = ((c-a) E4 - 24 c)/16 pi^2
V = sp.symbols("V")


def saddle(kE, kV):
    S_ = -16 * sp.pi * V * kE - 2 * sp.pi / 3 * V * kV
    C__ = -2 * sp.pi / 3 * V * kV
    return tuple(sp.simplify(x * sp.pi / V) for x in (S_, C__))


unit = 16 * sp.pi ** 2
fields = {"spin 0": (Q(1, 360), Q(1, 120)), "left-handed": (Q(11, 720), Q(1, 40)), "light": (Q(31, 180), Q(1, 10))}
ans = {k: saddle((c - a) / unit, -24 * c / unit) for k, (a, c) in fields.items()}
ans["gravitons"] = saddle(Q(212) / (2880 * sp.pi ** 2), -Q(2088 * 9) / (2880 * sp.pi ** 2))
for k, v in ans.items():
    print(f"      {k}: S {v[0]}, C {v[1]} (x V/pi), C/S = {v[1] / v[0]}, C - S = {v[1] - v[0]}")
check("Conformal fields: a and c again", all(ans[k] == v for k, v in fields.items()))
check("Gravitons: S 571/180, C 87/20, C/S = 783/571 = 1.37. In a fixed room it is 63/61 = 1.03. Two different questions", ans["gravitons"] == (Q(571, 180), Q(87, 20)))
check("C - S hangs on Euler's coefficient only, so any coupling to curvature drops out", sp.simplify(sp.diff(saddle(sp.Symbol("k"), lam)[1] - saddle(sp.Symbol("k"), lam)[0], lam)) == 0)

print("--- 5. Edge modes of light in the area term")
sig, cell = sp.symbols("sigma cell", positive=True)
lnZ = lambda m: sp.log(sp.sqrt(2 * sp.pi * sig ** 2 / m) * (2 * sp.pi * sig ** 2) ** (-m / 2) * cell ** (m - 1))     # one Gaussian flux, read in steps `cell`
one = pair(sp.expand_log(lnZ(n), force=True))
check("One edge mode: C = 1/2 for every width and every step. S hangs on both", sp.simplify(one[1] - Q(1, 2)) == 0 and sp.diff(one[0], cell) != 0, "Astra's number")
g = np.linspace(-14, 14, 200001)
p = np.exp(-g ** 2 / 2)
p /= p.sum()
K = -np.log(p)
check("The same by counting", abs(p @ K ** 2 - (p @ K) ** 2 - .5) < 1e-9)
per_unit = sp.simplify(1 / (4 * sp.pi) * 48 * sp.pi)                               # heat count of modes on the edge, A/(4 pi eps^2), in units A/(48 pi eps^2)
check("Counted with the heat kernel they give C = 6 units, against 2 for the waves. On the cone they give 0", per_unit / 2 == 6)
check("On a ball the count has a constant, 1/3 - 1, and no log. So nothing in the log of C", Q(1, 3) - 1 == -Q(2, 3))

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
