"""Sprint 22, turn 1 (Opus). Row cone: two kinds of ripples, heavy ripples, and a field that tilts the cone.

1. A ripple with mass m that acts on A and B with different strengths: meetings of A and B make it without bound as m -> 0.
2. The number: how different may the strengths be, if one meeting is not to be drowned in such ripples?
3. The world of two metrics: who feels whom, below and above the length 1/m.
4. A tilting field ("disformal"): Q is universal and the cones still differ. Only fact (L) removes it.
5. The same without a length in the law: it has no empty space.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t001_second_ripple.py
"""
import numpy as np
import sympy as sp

rng = np.random.default_rng(223)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


eta = np.diag([1., -1, -1, -1])

# ---------------------------------------------------------------- 1
print("--- 1. A ripple with a small mass ---")


def polarizations(q3, m):           # five states of a massive spin-2 ripple, upper indices
    w = np.sqrt(q3@q3+m*m)
    n = q3/np.linalg.norm(q3)
    a = np.cross(n, [.3, -.5, .81])
    a /= np.linalg.norm(a)
    b = np.cross(n, a)
    e1, e2 = np.concatenate([[0], a]), np.concatenate([[0], b])
    L = np.concatenate([[np.linalg.norm(q3)], w*n])/m
    s = lambda u, v: (np.outer(u, v)+np.outer(v, u))/2**.5
    return np.concatenate([[w], q3]), {0: ((2/3)**.5*np.outer(L, L)-(np.outer(e1, e1)+np.outer(e2, e2))/6**.5,),
                                       1: (s(L, e1), s(L, e2)), 2: (s(e1, e2), (np.outer(e1, e1)-np.outer(e2, e2))/2**.5)}


def elastic(mA, mB, k, angle):
    d = np.array([np.cos(angle), np.sin(angle), 0])
    e = np.array([1., 0, 0])
    P = lambda m, v: np.concatenate([[np.sqrt(m*m+k*k)], k*v])
    return [P(mA, e), P(mB, -e)], [P(mA, d), P(mB, -d)]


def soft(q, eps, ins, outs, fA, fB):
    lo = eta@eps@eta
    amp = 0
    for s, legs in ((-1, ins), (1, outs)):
        for f, p in zip((fA, fB), legs):
            amp += s*f*(p@lo@p)/(p@eta@q)
    return amp


ins, outs = elastic(1., 1.7, .8, 1.1)
q3 = np.array([.002, .003, -.001])*5
ms = np.array([1e-3, 1e-4, 1e-5])
rate = {f: {h: [] for h in (0, 1, 2)} for f in ("same", "different")}
for name, (fA, fB) in (("same", (1, 1)), ("different", (1.05, .95))):
    for m in ms:
        q, pol = polarizations(q3, m)
        for h, es in pol.items():
            rate[name][h].append(sum(soft(q, e, ins, outs, fA, fB)**2 for e in es))
slope = {h: np.log(rate["different"][h][1]/rate["different"][h][2])/np.log(ms[1]/ms[2]) for h in (0, 1, 2)}
check("strengths different: the ripple's states of helicity 0 and 1 come out like 1/m^4 and 1/m^2 as m -> 0; helicity 2 stays finite",
      abs(slope[0]+4) < .02 and abs(slope[1]+2) < .02 and abs(slope[2]) < .02, f"powers of m: {[round(float(slope[h]), 3) for h in (0, 1, 2)]}")
s0 = [np.ptp(rate["same"][h])/max(rate["same"][h]) for h in (0, 2)]
check("strengths equal: nothing grows", max(s0) < .02 and rate["same"][1][2] < 1e-2*rate["same"][1][0]+1e-12, f"spread {s0[0]:.1e}")

# ---------------------------------------------------------------- 2
print("--- 2. How different? ---")
m, W, df = 1e-6, 1e-3, .1
kf = .05                            # slow things: hardly any energy handed over
ins, outs = elastic(50., 80., kf, 1.1)
dp = np.linalg.norm(outs[0][1:]-ins[0][1:])
cosn, wn = np.polynomial.legendre.leggauss(24)
phis = np.linspace(0, 2*np.pi, 24, endpoint=False)
tot = 0
for c, wt in zip(cosn, wn):
    for ph in phis:
        n = np.array([np.sqrt(1-c*c)*np.cos(ph), np.sqrt(1-c*c)*np.sin(ph), c])
        q, pol = polarizations(W*n, m)
        tot += wt*2*np.pi/24*soft(q, pol[0][0], ins, outs, 1+df/2, 1-df/2)**2
tot *= 8*np.pi/(2*np.pi)**3/2*W**2/4     # G = 1; the square grows like w^2 at fixed direction, int w dw w^2/W^2 = W^2/4
formula = df**2*dp**2*W**4/(9*np.pi*m**4)
check("odds of one such ripple per meeting: G (df)^2 (dp)^2 w^4 / (9 pi m^4), units hbar = c = 1, for slow things", abs(tot/formula-1) < 5e-3,
      f"sum over directions / formula = {tot/formula:.5f}")
G = 1/1.22089e28**2                 # 1/eV^2
hc = 1.97327e-7                     # eV m
cases = {}
for name, dpm, w, R in (("two air molecules, 1/m = 14 billion light years", 2.4e4, .025, 1.3e26),
                        ("two protons at 1 GeV, 1/m = 14 billion light years", 1e9, 1e8, 1.3e26),
                        ("two air molecules, 1/m = 1 light year", 2.4e4, .025, 9.46e15)):
    mm = hc/R
    cases[name] = 3*np.sqrt(np.pi)*mm**2/(np.sqrt(G)*dpm*w**2)
strong = lambda R: hc/((hc/R)**2/np.sqrt(G))**(1/3)
check("so strengths may differ by hardly anything, or the ripple itself becomes strong at a length inside the window",
      max(cases.values()) < 1e-14 and 1e5 < strong(1.3e26) < 1e7,
      "; ".join(f"{k}: {v:.0e}" for k, v in cases.items())+f"; length (l_P/m^2)^(1/3) = {strong(1.3e26)/1e3:.0f} km")

# ---------------------------------------------------------------- 3
print("--- 3. Two metrics, one for A and one for B ---")
r = np.array([1e-4, 1., 5., 30.])
AA, AB = .5*(1+4/3*np.exp(-r)), .5*(1-4/3*np.exp(-r))
light = .5*(1-np.exp(-r))/(.5*(1+np.exp(-r)))
check("light of kind B passing a body of kind A: not bent below 1/m, bent as kind A's light above it",
      light[0] < 1e-4 and light[-1] > 1-1e-12, f"ratio at r m = {r.tolist()}: {[float(f'{x:.2g}') for x in light]}")
check("bodies A and B hardly pull below 1/m (first order: -1/7 of the pull of A on A), and all alike above it",
      abs(AB[0]/AA[0]+1/7) < 1e-3 and abs(AB[-1]/AA[-1]-1) < 1e-10,
      "so it is one world of two cones below 1/m, one world of one cone above, and 1/m is a built-in length")

# ---------------------------------------------------------------- 4
print("--- 4. A field that tilts the cone ---")
q_, R, M, eps = sp.symbols("q r M epsilon", positive=True)
phi = q_/(4*sp.pi*R)
slope2 = sp.diff(phi, R)**2
cB = 1/sp.sqrt(1+slope2/M**4)        # g~ = g + d phi d phi / M^4: along r the speed of kind B, across it 1
first = sp.series(cB.subs(q_, eps), eps, 0, 3).removeO()
check("B's light is slower along the slope of the field by q^2/(32 pi^2 M^4 r^4): second order, four powers of a length",
      sp.simplify(first-(1-eps**2/(32*sp.pi**2*M**4*R**4))) == 0, "A's light is not. Two cones, and A and B may collide as they like")
print("     (On paper: both metrics are covered by one set of names for places, so the total momentum is kept and f_A = f_B.")
print("      So f_A = f_B is not yet one cone. Step 7 of row cone, and with it (L), is needed for that.)")

# ---------------------------------------------------------------- 5
print("--- 5. A tilt without a length ---")
b = sp.symbols("b", positive=True)
free = sp.simplify(b*slope2/phi**4)
check("with 1/phi^4 in place of 1/M^4 the law has no length, and the tilt is the same at every distance",
      sp.simplify(free-16*sp.pi**2*b/q_**2) == 0, f"tilt = {free}")
check("but it grows as the source shrinks: no limit at empty space, so it is no first-order influence, and with phi settled at phi_0 it has a length 1/phi_0",
      sp.limit(free, q_, 0) == sp.oo, "excluded by 'at first order' and by (E); not by Q")
print(f"\nALL {len(checks)} CHECKS PASS")
