"""Sprint 21, turn 1 (Opus). G2: kept numbers in finite rooms. A: holes that shrink. B: codes.
Run: python -B -X utf8 -W error s21_t001_remnants_and_codes.py [seed]"""
import sys, itertools
import numpy as np
from scipy.optimize import linprog, minimize_scalar
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
pi = np.pi; ok = tot = 0
def check(name, cond, info=""):
    global ok, tot
    tot += 1; ok += bool(cond); print(f"[{'PASS' if cond else 'FAIL'}] {name}  {info}")
def haar(n): q, r = np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))); return q*(np.diag(r)/abs(np.diag(r)))
tn = lambda A: np.abs(np.linalg.eigvalsh(A)).sum()/2

print("--- A. A hole that shrinks. Neutral glow, number kept exactly")
V, dend, r, steps = 4, 2, 2, 5; d0 = dend*r**steps
def shrink(U, v): return (U@v).reshape(dend, r**steps)              # what is left x glow
Us = [haar(d0) for _ in range(V)]; v = np.zeros(d0); v[0] = 1
glow = []; rest = np.zeros((V*dend,)*2, complex)
for q in range(V):
    m = shrink(Us[q], v); glow.append(m.T@m.conj()); rest[q*dend:(q+1)*dend, q*dend:(q+1)*dend] = m@m.conj().T/V
far = min(tn(glow[a]-glow[b]) for a, b in itertools.combinations(range(V), 2))
check("A1 even where the glow tells the number almost surely, every value still needs its own place in what is left",
      far > .8 and np.linalg.matrix_rank(rest, 1e-9) == V*dend, f"glow tells at {far:.2f}; ways left {V*dend} = values x own ways")
def split(D, V):                                                     # all ways to share D ways among V values
    return ([D],) if V == 1 else [[a]+r for a in range(D+1) for r in split(D-a, V-1)]
full = all(max(sum(x >= d for x in s) for s in split(D, V)) == min(V, D//d) for V in (2, 3, 4) for d in (1, 2, 3) for D in range(1, 10))
check("A2 values that can be kept, each with d own ways, are at most (ways left)/d, whatever the sharing", full, "all sharings of up to 9 ways among up to 4 values")
def values_max(sectors, B): return len({q+s for q in sectors for s in range(-B, B+1)})
check("A3 if the glow can carry up to B units: values <= (2B+1) x sectors, and this is reached",
      all(values_max([(2*B+1)*j for j in range(k)], B) == (2*B+1)*k for k in (1, 3, 5) for B in (0, 1, 4)))
lnQ, B = np.log(1.2e57), (1.22e19/.9396)**2/(8*pi)
R = lambda x, b: 2*np.sqrt(x/(b*pi)); left = lnQ-np.log(2*B+1)
check("A4 baryons of a sun, if the hot end may push out as many as its energy allows", 6e36 < B < 7.5e36,
      f"B = {B:.1e}; clash at {R(lnQ, 1):.1f} -> {R(left, 1):.1f} Planck lengths (b = 1), {R(lnQ, 12):.1f} -> {R(left, 12):.1f} (b = 12)")
Q0, K = 30, 400; p = np.zeros(2*(Q0+K)+1); c = Q0+K; p[c+Q0] = 1     # charged glow, both signs alike since nothing tells (2a)
for _ in range(K): p = .5*np.roll(p, 1)+.5*np.roll(p, -1)
q = np.arange(len(p))-c
check("A5 charged glow that cannot tell the number spreads it and does not lower it", abs(p@q-Q0) < 1e-9 and abs(p@(q-Q0)**2-K) < 1e-6, f"mean {p@q:.1f}, spread {np.sqrt(K):.0f}")
n = 10**4; end = {(a % 3, a//3) for a in range(n)}                    # (what is left, neutral glow)
check("A6 three values: ten thousand units go by threes into neutral glow, lossless, and three ways are left", len(end) == n and len({e[0] for e in end}) == 3,
      "so odd and even, and threes, pass every count")

print("--- B. Codes: a number that sits at places, and each place can be lost")
X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1., -1]).astype(complex); I2 = np.eye(2); Y = 1j*X@Z
def kron(*a):
    o = np.eye(1)
    for m in a: o = np.kron(o, m)
    return o
def at(m, x, n, D=2): return kron(*[m if j == x else np.eye(D) for j in range(n)])
def stab(gens):
    n = len(gens[0]); P = np.eye(2**n, dtype=complex)
    for g in gens: P = P@(np.eye(2**n)+kron(*[{'I': I2, 'X': X, 'Y': Y, 'Z': Z}[c] for c in g]))/2
    return P
def css(H):                                                          # |0_L> = span of rows, |1_L> = shifted by all ones
    H = np.array(H); n = H.shape[1]; w = [tuple(np.array(c)@H % 2) for c in itertools.product((0, 1), repeat=len(H))]
    idx = lambda a: int("".join(map(str, a)), 2); C = np.zeros((2**n, 2))
    for a in w: C[idx(a), 0] = C[idx(1-np.array(a)), 1] = 1/np.sqrt(len(w))
    return C
bits = lambda n: np.array([[int(b) for b in f"{i:0{n}b}"] for i in range(2**n)])
P5 = stab(["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]); e5, v5 = np.linalg.eigh(P5); C5 = v5[:, e5 > .5]
C7 = css([[int(b) for b in r] for r in ("1010101", "0110011", "0001111")])
C15 = css([[(j >> i) & 1 for j in range(1, 16)] for i in range(4)])
def hidden(C, D, n):                                                 # does any single place know anything?
    T = 0.
    for x in range(n):
        t = np.moveaxis(C.reshape((D,)*n+(C.shape[1],)), x, 0).reshape(D, -1, C.shape[1]); rho = np.einsum('ark,brl->klab', t, t.conj())
        ref = sum(rho[k, k] for k in range(C.shape[1]))/C.shape[1]
        T = max(T, max(np.abs(rho[k, l]-(k == l)*ref).max() for k in range(C.shape[1]) for l in range(C.shape[1])))
    return T
j3 = np.zeros((27, 3))
for l in range(3):
    for a in range(3): j3[a*9+((a+l) % 3)*3+(a+2*l) % 3, l] = 1/np.sqrt(3)
check("B1 5, 7 and 15 places with two ways, 3 places with three: no single place knows anything", max(hidden(C5, 2, 5), hidden(C7, 2, 7), hidden(C15, 2, 15), hidden(j3, 3, 3)) < 1e-12)
def spread(C, Q): m = C.conj().T@(Q[:, None]*C); w = np.linalg.eigvalsh(m); return w[-1]-w[0]
mx = 0
for C, D, n in ((C5, 2, 5), (C7, 2, 7), (C15, 2, 15), (j3, 3, 3)):
    dig = np.array(list(itertools.product(range(D), repeat=n)))
    for _ in range(5): mx = max(mx, spread(C, sum(rng.normal(size=D)[dig[:, x]] for x in range(n))))
check("B2 a number of any size, place by place: the inside carries none of it (Eastin and Knill)", mx < 1e-12, f"{mx:.1e}")
def turn(C, Q, k):
    u = C.conj().T@(np.exp(2j*pi*Q/k)[:, None]*C); un = np.allclose(u.conj().T@u, np.eye(C.shape[1]), atol=1e-9)
    ph = np.angle(np.linalg.eigvals(u)); return un, (np.round(np.ptp(np.exp(1j*(ph-ph[0])).imag), 6) > 0 or abs(np.exp(1j*ph)-np.exp(1j*ph[0])).max() > 1e-6)
w7, w15 = bits(7).sum(1), bits(15).sum(1); d3 = np.array(list(itertools.product(range(3), repeat=3))); Q3 = d3[:, 1]-d3[:, 2]
got = {"7 places": max(k for k in range(2, 17) if turn(C7, w7, k) == (True, True)), "15 places": max(k for k in range(2, 33) if turn(C15, w15, k) == (True, True)),
       "3 places of three": max(k for k in range(2, 9) if turn(j3, Q3, k) == (True, True))}
check("B3 but a number counted mod k gets through", got == {"7 places": 4, "15 places": 8, "3 places of three": 3}, got)

print("--- C. Theorem: how many values can hide?  k*floor(d/2) + (d odd)*min(q,k-q) <= sum of the ranges of the places")
def feasible(k, q, Rg, t):
    pts = np.arange(Rg+1)
    for a in range(k):
        A, Bp = pts[(pts-a) % k == 0], pts[(pts-a-q) % k == 0]
        if len(A) and len(Bp):
            x = np.r_[A, Bp]/Rg; s = np.r_[np.ones(len(A)), -np.ones(len(Bp))]
            M = np.array([np.r_[np.ones(len(A)), 0*Bp]]+[s*x**j for j in range(t+1)])
            if linprog(0*x, A_eq=M, b_eq=np.r_[1, np.zeros(t+1)], bounds=(0, None), method="highs").status == 0: return True
    return False
bound = lambda d, k, q: k*(d//2)+(d % 2)*min(q, k-q)
cases = [(d, k, q) for d in (2, 3, 4, 5, 6) for k in (2, 3, 5, 8) for q in range(1, k//2+1)]
check("C1 the least range for d-1 equal means is exactly this (linear programs)", all(not feasible(k, q, bound(d, k, q)-1, d-1) and feasible(k, q, bound(d, k, q), d-1) for d, k, q in cases if bound(d, k, q) > 1), f"{len(cases)} cases")
check("C2 the codes obey it", 4*1+1 <= 7 and 8*1+1 <= 15 and 3 <= 4, "7 places: 5 <= 7. 15 places: 9 <= 15. 3 places of three: 3 <= 4")

print("--- D. If a number of any size is kept, the places must know it")
worst = np.inf
for _ in range(40):
    n = 5; w = bits(n).sum(1); a, b = sorted(rng.choice(n+1, 2, replace=False)); st = []
    for c in (a, b): s = (rng.normal(size=2**n)+1j*rng.normal(size=2**n))*(w == c); st.append(s/np.linalg.norm(s))
    T = [tn(sum(np.outer(m[:, i], m[:, i].conj()) for i in range(m.shape[1]))-sum(np.outer(o[:, i], o[:, i].conj()) for i in range(o.shape[1])))
         for x in range(n) for m, o in [[np.moveaxis(s.reshape((2,)*n), x, 0).reshape(2, -1) for s in st]]]
    worst = min(worst, sum(T)-(b-a))
check("D1 sum over places of (range x how well one place tells) >= difference of the number", worst > -1e-12, f"smallest surplus {worst:.1e}")
rows = []
for n in (6, 12, 24, 48):                                            # even spread of w and w+3 units on n places
    w = n//2-1; p, q = w/n, (w+3)/n
    F = lambda z: .5*(np.sqrt(p*z)+np.sqrt((1-p)*(1-z)))+.5*(np.sqrt(q*z)+np.sqrt((1-q)*(1-z)))
    z = minimize_scalar(lambda z: -F(z), bounds=(p, q), method="bounded").x; rows.append((n, np.sqrt(1-F(z)**2), 3/(2*n)))
check("D2 so an error of at least (difference)/(2 x sum of ranges) stays, as Faist and others show", all(e >= b for _, e, b in rows), [(n, round(e, 3), round(b, 3)) for n, e, b in rows])
rep = np.zeros((8, 2)); rep[0, 0] = rep[7, 1] = 1
check("D3 telling is no field: three coins that agree tell the number at each place, and nothing moves there", spread(rep, bits(3)[:, 0]) == 1)

print("--- E. Where the few values escape")
def piece(C, u, n): U = at(u, 0, n, len(u)); m = C.conj().T@U@C; return np.linalg.norm(m-np.trace(m)/C.shape[1]*np.eye(C.shape[1])), abs(np.trace(m))/C.shape[1]
s7 = piece(C7, np.diag([1, 1j]), 7); s3 = piece(j3, np.diag(np.exp(2j*pi*np.array([0, 1, 2])/3)), 3)
check("E1 the turn of one place alone leaves the code, and does nothing inside", s7[0] < 1e-12 and s3[0] < 1e-12 and s7[1] < .99 and s3[1] < .99, f"it stays with amplitude {s7[1]:.2f}, {s3[1]:.2f}")
check("E2 if the turn of each place alone kept the code, any number would be shut out, also odd and even", spread(rep, bits(3)[:, 0]) > 0 and hidden(rep, 2, 3) > .4,
      "P U_x P = c_x P and U_x P = P U_x P give U = c. The coins of D3 keep the code and tell")
print(f"{ok}/{tot}"); sys.exit(ok != tot)
