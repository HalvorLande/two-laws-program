"""Sprint 14, turn 1 (Opus). D2a: does row 15 hold in a room that grows, and what does "one fortieth of the edge" mean?

Part 1  Light rays in a flat growing room. A flat cut opens at 2H. Which cuts stand still?
Part 2  What the focusing conjecture allows at a flat cut.
Part 3  The number 1/40: how it comes out, and three things that are wrong with its reading.
Part 4  On the edge of an empty room: the payment is a rate.
Part 5  DESI's fits: is energy + pressure of everything ever negative? What would the dark part alone have to pay?
Part 6  Lengths of matter and lengths with a constant price: exact map, and an apparent crossing without any payment.
Part 7  First look at its size with Cassini's limit and a constant coupling (for round 2, no fit to data).

Units hbar = c = k = 1. The bound of row 15: T_kk >= (1/2pi) s''. With gravity (Bousso, Fisher, Leichenauer, Wall 2015, conjecture):
    8 pi G T_kk >= -theta^2/2 - sigma^2 + (4G/A)(S'' - theta S').

Run:  python -B -X utf8 -W error s14_t001_row15_flrw.py
"""
import math

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Light rays")
t, r = sp.symbols("t r", positive=True)
a = sp.Function("a")(t)
H = sp.diff(a, t) / a
kt = 1 / a                                                              # affine: k^t = 1/a
along = lambda q, s: kt * (sp.diff(q, t) + s * sp.diff(q, r) / a)       # s = +1 outward, -1 inward, r comoving
check("k^t = 1/a is affine: dk^t/dlambda = -H (k^t)^2", sp.simplify(along(kt, 1) + H * kt**2) == 0)
flat = sp.simplify(along(a**2, 1) / a**2)
check("A flat cut opens at theta = 2H k^t, never at zero", sp.simplify(flat - 2 * H * kt) == 0)
ball = {s: sp.simplify(along((a * r)**2, s) / (a * r)**2) for s in (1, -1)}
check("A sphere of radius D, rays inward: theta = 2(H - 1/D) k^t. It stands still exactly at D = 1/H", sp.simplify(ball[-1] - 2 * (H - 1 / (a * r)) * kt) == 0)
ray = [sp.simplify(along(q, s) + q**2 / 2 - 2 * sp.diff(H, t) * kt**2) for q, s in ((flat, 1), (ball[-1], -1), (ball[1], 1))]
check("Raychaudhuri: theta' = -theta^2/2 - R_kk with R_kk = -2 Hdot (k^t)^2, for all three", all(q == 0 for q in ray))
print("     Through every event, along every light ray, there is such a sphere. So theta = 0 costs nothing.")
print("     But theta' = 2 Hdot (k^t)^2 there. It is zero only in the empty room. In four dimensions the curved bound asks for that, too (arXiv:1706.01572).")

print("--- 2. A flat cut proves nothing")
allow = lambda Om: 2 / (3 * Om)                                         # theta^2/2 = 2H^2 against 8 pi G |rho+p| = 3 |1+w| Om H^2
check("At a flat cut theta^2/2 = 2H^2 lets dark energy go down to w = -1 - 2/(3 Omega) with no openness at all", abs(allow(1.) - 2 / 3) < 1e-12, f"w > {-1 - allow(1.):.2f} for Omega = 1, {-1 - allow(.7):.2f} for 0.7")

print("--- 3. One fortieth")
G, q, s0, Hc = sp.symbols("G q s0 H", positive=True)                    # q = -(rho+p) > 0
A_, sg = sp.symbols("A sigma")
s = sp.Function("s")(t)
first = s * kt                                                          # openness swept per area and step, S'/A for the side that grows
second = sp.simplify(along(first, 1) / kt**2)                           # (S'' - theta S')/A in units (k^t)^2
thin = sp.simplify(second.subs(sp.diff(s, t), -3 * H * s))
const = sp.simplify(second.subs(sp.diff(s, t), 0))
check("(S'' - theta S')/A = -4Hs if openness thins out with the volume (the archive has 3), and -Hs if it stays as dense", sp.simplify(thin + 4 * H * s) == 0 and sp.simplify(const + H * s) == 0)
S_edge = sp.pi / (G * Hc**2)
vol = sp.Rational(4, 3) * sp.pi / Hc**3
rel = lambda n: sp.simplify(2 * sp.pi * q / (n * Hc) * vol / S_edge / (8 * sp.pi * G * q / (3 * Hc**2)))
check("Share of the edge = |1+w| Omega / n, with n = 3 (as printed), 4 (affine) or 1 (lasting)", [rel(n) for n in (3, 4, 1)] == [sp.Rational(1, 3), sp.Rational(1, 4), 1])
old = .1 * .7 / 3
check("1/40 comes back: 0.1 x 0.7 / 3 = 1/43, and 5e120", abs(1 / old - 42.9) < .1 and 5e120 < old * math.pi * (299792458 / 2.184e-18 / 1.616255e-35)**2 < 6e120, f"1/{1 / old:.0f}, {old * math.pi * (299792458 / 2.184e-18 / 1.616255e-35)**2:.1e}")
check("But the other side of the same cut sweeps with the opposite sign. The two second slopes add up to zero", sp.simplify(second + along(-first, 1) / kt**2) == 0)
print("     The bound holds for either side. So openness that fills space demands rho + p >= +(1/2pi) 4Hs. It cannot pay for a dip. It forbids it.")
Tcmb, TGH = 2.7255, 1.0545718e-34 * 2.184e-18 / (2 * math.pi * 1.380649e-23)
check("Light obeys the stricter side as long as T > 4 H/2pi, that is as long as its waves fit into the room", Tcmb > 4 * TGH, f"today T/(4 T_edge) = {Tcmb / 4 / TGH:.0e}")

print("--- 4. On the edge of an empty room: a rate")
l, Cc = sp.symbols("lambda C", positive=True)                           # H = const: affine lambda = exp(Ht), k^t = 1/(H lambda)
f = sp.Function("f")
sol = sp.dsolve(sp.Eq(f(l).diff(l, 2), -Cc / l**2), f(l)).rhs
free = sorted(sol.free_symbols - {l, Cc}, key=str)
rest = sp.simplify(sol - Cc * sp.log(l))
check("rho + p = -q for ever needs s'' <= -C/lambda^2: the shared openness grows by C per e-fold", sp.simplify(sp.diff(rest, l, 2)) == 0 and len(free) == 2)
rate = sp.simplify((2 * sp.pi * q / Hc**2) / (1 / (4 * G)) / (8 * sp.pi * G * q / (3 * Hc**2)))
check("C is 3 |1+w| Omega of the edge per e-fold", rate == 3, f"w = -1.1, Omega = 0.7: {3 * .1 * .7:.2f} per e-fold, nine times 1/43")
ww, rr = sp.Symbol("w"), sp.Function("rho")(t)
Hr = sp.sqrt(8 * sp.pi * G * rr / 3)
growth = sp.simplify((sp.diff(sp.log(1 / Hr**2), t) / Hr).subs(sp.diff(rr, t), -3 * Hr * (1 + ww) * rr))
check("That is what the edge loses: d ln A/dN = 3(1+w) for a room of dark energy alone, so below -1 it shrinks by 3|1+w| per e-fold", sp.simplify(growth - 3 * (1 + ww)) == 0)
print("     Second law (row G): the openness inside the room must grow by that much. What thins out and leaves makes it fall.")
for w, Om in ((-1.1, .7), (-1.1, 1.), (-1.2, 1.)):
    print(f"     w = {w}, Omega = {Om}: at most {1 / (3 * abs(1 + w) * Om):.1f} e-folds, if the room can share no more than its edge holds")

print("--- 5. DESI's fits (IMPORTED: DR2, arXiv:2503.14738; Dovekie from arXiv:2511.07517, with Omega_m = 0.31 put in by me)")
FITS = {"no stars": (.353, -.42, -1.75), "Pantheon+": (.3114, -.838, -.62), "Union3": (.3275, -.667, -1.09), "DES Y5": (.3191, -.752, -.86), "DES Dovekie": (.31, -.803, -.72)}
N = np.linspace(-math.log(1 + 1000.), 0, 200001)
zed = np.exp(-N) - 1
low, peak, paid, inst = [], [], [], []
print("     fit           crosses at   min(1+w_all)   deepest (1+w)Omega (at z)    1/40-measure   paid over the whole dip")
for name, (Om, w0, wa) in FITS.items():
    de = (1 - Om) * np.exp(-3 * N * (1 + w0 + wa) - 3 * wa * (1 - np.exp(N)))
    mat = Om * np.exp(-3 * N)
    rad = 9.0e-5 * np.exp(-4 * N)
    E2 = mat + de + rad
    w = w0 + wa * (1 - np.exp(N))
    part = (1 + w) * de / E2
    whole = (mat + 4 / 3 * rad) / E2 + part
    j = part.argmin()
    bill = np.where(part < 0, -3 * part / E2, 0)                        # share of the edge of that time, in units of today's edge
    total = float(((bill[1:] + bill[:-1]) / 2 * np.diff(N)).sum())
    low.append(whole.min()); peak.append(-part[j]); paid.append(total); inst.append(-part[j] / 3)
    print(f"     {name:12s}  z = {-(1 + w0) / (1 + w0 + wa):.2f}     {whole.min():.2f}           {part[j]:.3f} (z = {zed[j]:.2f})             1/{3 / -part[j]:.0f}           {total:.3f} = 1/{1 / total:.0f}")
check("Energy + pressure of everything together is never negative in any fit. The edge never shrinks, no second law is broken", min(low) > .3, f"least 1+w = {min(low):.2f}")
check("For the dark part alone, the printed measure gives between 1/40 and 1/100", all(1 / 100 < q < 1 / 40 for q in inst), ", ".join(f"1/{1 / q:.0f}" for q in inst))
check("The whole bill for the dip is about 2 to 3 % of today's edge, 1/39 to 1/52", all(.018 < q < .027 for q in paid), ", ".join(f"{q:.3f}" for q in paid))

print("--- 6. Two ways to measure lengths")


def history(beta, speed, Om=.31, n=6001, start=-2.5):
    """rescaled frame, M = 1, F = exp(beta phi), phi(0) = 0. The path phi(N) is given, the potential follows from it.
    Returns quantities in the frame of matter. Units: H = 1 today in that frame."""
    N = np.linspace(start, 0, n)
    d = speed(N)
    h = N[1] - N[0]
    phi = np.concatenate([[0], np.cumsum((d[1:] + d[:-1]) / 2 * h)])
    phi -= phi[-1]
    rm = 3 * Om * np.exp(-beta * phi / 2 - 3 * N)                       # A rho0/a^3, A = F^(-1/2)
    # dE/dN = -(d^2 E + rm), E = H^2. Solved with an integrating factor, backwards from today
    lnI = np.concatenate([[0], np.cumsum((d[1:]**2 + d[:-1]**2) / 2 * h)])
    I = np.exp(lnI)
    J = np.concatenate([[0], np.cumsum((I[1:] * rm[1:] + I[:-1] * rm[:-1]) / 2 * h)])
    E0 = 1 / (1 - beta * d[-1] / 2)**2
    E = (E0 * I[-1] + J[-1] - J) / I
    V = 3 * E - d * d * E / 2 - rm
    A = np.exp(-beta * phi / 2)
    NJ = N - beta * phi / 2
    HJ = np.sqrt(E) * (1 - beta * d / 2) / A
    mJ = 3 * Om * np.exp(-3 * NJ)
    return dict(N=N, d=d, phi=phi, E=E, V=V, A=A, NJ=NJ, HJ=HJ, mJ=mJ, rm=rm, h=h)


bump = lambda p, c, w: lambda N: p * np.exp(-(N - c)**2 / 2 / w**2)
B = .4
u = history(B, bump(.5, -.6, .4))
D = lambda y: np.gradient(y, u["h"], edge_order=2)
cut = slice(5, -5)
F = np.exp(B * u["phi"])
dtE = 1 / np.sqrt(u["E"])                                               # dt/dN, and dt_J = A dt
dot = lambda y: D(y) / (dtE * u["A"])                                   # d/dt in the frame of matter
kin = F * (1 - 1.5 * B * B) * (u["d"] / dtE / u["A"])**2
VJ = u["V"] / u["A"]**4
one = 3 * F * u["HJ"]**2 - (u["mJ"] + kin / 2 + VJ - 3 * u["HJ"] * dot(F))
two = 2 * F * dot(u["HJ"]) + u["mJ"] + kin + dot(dot(F)) - u["HJ"] * dot(F)
size = u["HJ"]**2
check("The map is right: both equations with F R hold in the frame of matter", np.abs(one / size)[cut].max() < 1e-5 and np.abs(two / size)[20:-20].max() < 1e-4, f"{np.abs(one / size)[cut].max():.0e}, {np.abs(two / size)[20:-20].max():.0e}")


def seen(u):
    """What someone sees who takes G as constant and all else as dark energy: (rho+p)/3H^2 and rho/3H^2"""
    dH = np.gradient(u["HJ"], u["h"], edge_order=2) * np.sqrt(u["E"]) / u["A"]
    return (-2 * dH - u["mJ"]) / (3 * u["HJ"]**2), 1 - u["mJ"] / (3 * u["HJ"]**2)


pj, rj = seen(u)
zj = np.exp(-u["NJ"]) - 1
band = (zj > .05) & (zj < 1.5) & (rj > .02)
wj = -1 + pj[band] / rj[band]
true = (u["d"]**2 * u["E"] + u["rm"]) / (3 * u["E"])
check("Strong coupling (0.4): it looks like w < -1 although in the other frame energy + pressure is never negative and V > 0", wj.min() < -1.1 and true.min() > 0 and u["V"].min() > 0, f"seen w from {wj.min():.2f} to {wj.max():.2f}")
print("     By definition A_other = F A_matter, so price times area is the same number in both frames. G and the second law do not care which one is used.")
flow = np.gradient(u["rm"] * np.exp(3 * u["N"]), u["h"], edge_order=2)
check("There matter does not keep to itself: rm a^3 changes. Row 15 speaks of parts that keep to themselves", np.abs(flow).max() > .01)

print("--- 7. First look at the size (constant coupling, any path phi(N) made of one bump)")
ZA, ZB = .5, 1.5


def mean(z, y):
    """mean over ln(1+z) between ZA and ZB"""
    g = np.linspace(math.log1p(ZA), math.log1p(ZB), 201)
    o = np.argsort(z)
    v = np.interp(g, np.log1p(z[o]), y[o])
    return float((v[1:] + v[:-1]).sum() / 2 / 200)


aim = []
for name, (Om, w0, wa) in FITS.items():
    de = (1 - Om) * np.exp(-3 * N * (1 + w0 + wa) - 3 * wa * (1 - np.exp(N)))
    aim.append(mean(zed, (1 + w0 + wa * (1 - np.exp(N))) * de / (Om * np.exp(-3 * N) + de + 9.0e-5 * np.exp(-4 * N))))


def deepest(beta):
    best = (1., None)
    for p in np.concatenate([-np.geomspace(.003, 2.3, 24), np.geomspace(.003, 2.3, 24)]):
        for c in np.linspace(-1.1, 0, 12):
            for w in (.04, .08, .15, .3, .6):
                u = history(beta, bump(p, c, w), n=1201, start=-1.7)
                if u["V"].min() < 0:
                    continue
                m = mean(np.exp(-u["NJ"]) - 1, seen(u)[0])
                if m < best[0]:
                    best = (m, (float(p), float(c), w))
    return best


got = {b: deepest(b) for b in (7.7e-4, 5e-3, .015, .05, .15)}
print(f"     Mean of (1+w)Omega over z = {ZA} to {ZB}. DESI's fits: " + ", ".join(f"{q:.3f}" for q in aim))
for b, (m, at) in got.items():
    print(f"     coupling {b:.1e}: {m:.4f} at best, bump (height, middle, width) = {at[0]:.2f}, {at[1]:.2f}, {at[2]}")
least = -max(aim)
check("With Cassini's limit and a constant coupling the apparent dip is more than ten times too shallow for the mildest fit", -got[5e-3][0] < least / 10, f"{-got[5e-3][0]:.4f} against {least:.3f}")
check("With a coupling of 0.15, thirty times Cassini's limit, it is deep enough in the mean. So the map itself does not forbid it", -got[.15][0] > least, f"{-got[.15][0]:.3f}")

print(f"\n{sum(results)}/{len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
