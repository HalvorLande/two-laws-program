"""Sprint 21, turn 4 (Opus). Answers to S21-002 and S21-003. A: how much can what is radiated know? B: the code bound is sharp.
Run: python -B -X utf8 -W error s21_t004_budgets_and_sharp_codes.py"""
import sys, itertools
from functools import reduce
import numpy as np
from scipy.optimize import brentq
from scipy.special import spherical_jn
pi = np.pi; ok = tot = 0
def check(name, cond, info=""):
    global ok, tot
    tot += 1; ok += bool(cond); print(f"[{'PASS' if cond else 'FAIL'}] {name}  {info}")
print("--- A. Outside a merger: most openness for the energy given off, in a ball of radius r")
def zeros(l, zmax, per=24):
    x = np.linspace(max(l*.9, .5), zmax, max(int((zmax-l*.9)*per/pi), 8)); f = spherical_jn(l, x); i = np.where(f[:-1]*f[1:] < 0)[0]
    return x[i]-f[i]*(x[i+1]-x[i])/(f[i+1]-f[i])
zm = 90.; Zs = [(2*l+1, zeros(l, zm)) for l in range(0, 88)]; z = np.concatenate([q for _, q in Zs]); mult = np.concatenate([np.full(len(q), w) for w, q in Zs])
def modes(E, r, g):                                                   # most even state with mean energy E: heat, summed mode by mode
    n = lambda t: 1/np.expm1(z/t); f = lambda t: g*(mult*z*n(t)).sum()/r-E
    t = brentq(f, .15, 14); k = n(t); return g*(mult*((k+1)*np.log1p(k)-k*np.log(np.maximum(k, 1e-300)))).sum(), t
def smooth(E, r, g): a = pi**2/30*g; V = 4*pi/3*r**3; return 4/3*a**.25*E**.75*V**.25
out = {}
for M in (3, 10, 30):
    E, r = .0484*2*M, 100*M; s, t = modes(E, r, 4); out[M] = s
    print(f"     M = {M:3d}: at most {s:7.1f} nats (smooth formula {smooth(E, r, 4):7.1f}); that is {s/(pi*M*M):.2f} units of b; b_merge = 4.51")
check("A1 at most about 11 M^1.5 nats, so it falls behind M^2", all(.5 < out[M]/smooth(.0968*M, 100*M, 4) < 1.05 for M in out) and out[30]/(900*pi) < out[10]/(100*pi) < out[3]/(9*pi))
check("A2 but at M = 3 it is not small", 1 < out[3]/(9*pi) < 2.5, f"b = 4.51 becomes up to {4.51+out[3]/9/pi:.1f}, and 8 for a fall from rest is safer: it gives off 0.06 % of the weight")
E, r = .0006*2*3, 300; s, _ = modes(E, r, 4)
check("A3 head-on fall from rest", s/(9*pi) < .15, f"{s:.1f} nats, {s/9/pi:.2f} units of b")
print("--- B. The hole's own ways, without a wall: a shell of heat that falls in on itself")
for g, name in ((4, "light and ripples"), (108.75, "all known kinds")):
    a = pi**2/30*g; c = 4/3*(16*pi*a)**.25; print(f"     {name}: {c:.2f} M^1.5, at M = 3 {c*3**1.5:.0f} nats; b_own = {4-c*3**1.5/9/pi:.2f} (with the wall of turn 1: {dict([(4, 2.68), (108.75, .98)])[g]})")
check("B1 about half of the star's openness is left without a wall", .5 < 4/3*(16*pi*pi**2/30*108.75)**.25/16.44 < .56, "an estimate, no proof")
print("--- C. The bound for codes is reached for every d, k, q, if neutral places may help")
I2 = np.eye(2); X = np.array([[0, 1], [1, 0.]]); Z = np.diag([1., -1])
kr = lambda *m: reduce(np.kron, m)
def five():
    P = np.eye(32)
    for g in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"): P = P@(np.eye(32)+kr(*[{'I': I2, 'X': X, 'Z': Z}[c] for c in g]))/2
    w, v = np.linalg.eigh(P); C = v[:, w > .5]; w, u = np.linalg.eigh(C.T@kr(*[Z]*5)@C); C = C@u; return C[:, 1], C[:, 0]
def dicke(n, w): v = np.array([float(i.bit_count() == w) for i in range(2**n)]); return v/np.linalg.norm(v)
def worst(a, b, n, t):
    m = 0.
    for reg in itertools.combinations(range(n), t):
        p = list(reg)+[i for i in range(n) if i not in reg]; A, B = (x.reshape((2,)*n).transpose(p).reshape(2**t, -1) for x in (a, b))
        m = max(m, np.linalg.norm(A@B.T), np.linalg.norm(A@A.T-B@B.T))
    return m
def build(d, k, s, helpers, nh):
    ws = [(i//2)*k+(i % 2)*s for i in range(d+1)]; n = ws[-1]
    c = [1/np.prod([abs(x-y) for y in ws if y != x]) for x in ws]; st = []
    for par in (0, 1):
        v = sum(np.sqrt(c[i])*np.kron(dicke(n, ws[i]), helpers[i]) for i in range(par, d+1, 2)); st.append(v/np.linalg.norm(v))
    return st, n, n+nh, ws
q0, q1 = five()
bell = [np.kron(x, y) for x in (np.array([1, 1])/2**.5, np.array([1, -1])/2**.5) for y in (np.array([1, 1])/2**.5, np.array([1, -1])/2**.5)]
e = np.eye(16); four = [(e[0]+e[15])/2**.5, (e[3]+e[12])/2**.5, (e[5]+e[10])/2**.5, (e[6]+e[9])/2**.5]
ten = [np.kron(x, y) for x in (q0, q1) for y in (q0, q1)]
for d, k, s, hp, nh in ((2, 2, 1, four, 4), (2, 5, 1, four, 4), (3, 2, 1, ten, 10), (3, 3, 1, ten, 10)):
    (a, b), R, n, ws = build(d, k, s, hp, nh); low = worst(a, b, n, d-1); at = np.linalg.norm(np.array([i.bit_count() for i in range(2**R)])**d@(np.sum(a.reshape(2**R, -1)**2, 1)-np.sum(b.reshape(2**R, -1)**2, 1)))
    check(f"C d = {d}, k = {k}, q = {s}: {R} places that carry and {nh} neutral ones", low < 1e-12 and at > 1e-6 and R == k*(d//2)+(d % 2)*s, f"weights {ws}, bound {k*(d//2)+(d%2)*s}; what {d-1} places can tell: {low:.0e}")
a, b = (e[0]+e[15])/2**.5, (e[5]+e[10])/2**.5; Qv = np.array([int(f"{i:04b}"[0])+int(f"{i:04b}"[1]) for i in range(16)])
check("C5 smallest case, against S21-003: four places, only two carry, d = 2, k = 2, q = 1, range 2", worst(a, b, 4, 1) < 1e-12 and set(Qv[a != 0] % 2) == {0} and set(Qv[b != 0] % 2) == {1},
      "with two places alone it is impossible, as Gemini found. The bound counts units, not places")
print(f"{ok}/{tot}"); sys.exit(ok != tot)
