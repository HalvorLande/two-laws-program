"""Sprint 21, turn 4 (Opus). G3: does freedom of local phase ask for a force? And an audit of S21-003.
Run: python -B -X utf8 -W error s21_t004_local_phase.py [seed]"""
import sys, itertools
import numpy as np
from scipy.linalg import expm
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
ok = tot = 0
def check(name, cond, info=""):
    global ok, tot
    tot += 1; ok += bool(cond); print(f"[{'PASS' if cond else 'FAIL'}] {name}  {info}")
tn = lambda A: np.abs(np.linalg.eigvalsh(A)).sum()/2
def ptr(psi, keep, dims):
    n = len(dims); rest = [i for i in range(n) if i not in keep]
    m = psi.reshape(dims).transpose(list(keep)+rest).reshape(int(np.prod([dims[i] for i in keep])), -1); return m@m.conj().T

print("--- A. One world, two descriptions: a force of N turns with matter on a square, or no force at all")
# 4 places (matter: a clock with N hands), 4 links (N hands). Gauss at each place. Links go i -> i+1.
def world(N, J, K, h, mu):
    w = np.exp(2j*np.pi/N); st = np.array(list(itertools.product(range(N), repeat=8))); D = len(st); pw = N**np.arange(7, -1, -1)
    idx = lambda s: (s % N)@pw
    diag = np.zeros(D)
    for i in range(4): diag -= J*2*np.cos(2*np.pi/N*(st[:, 4+i]+st[:, (i+1) % 4]-st[:, i]))
    diag -= K*2*np.cos(2*np.pi/N*st[:, 4:].sum(1))
    def shift(cols):                                                # sum of raise + lower on the named columns
        out = np.zeros((D, D))
        for sg in (1, -1):
            t = st.copy()
            for c, a in cols: t[:, c] += sg*a
            out[idx(t), np.arange(D)] += 1
        return out
    H = np.diag(diag).astype(float)
    for i in range(4): H -= h*shift([(4+i, 1)]) + mu*shift([(i, 1)])
    # a turn at place i: matter +1, link that leaves +1, link that arrives -1  (U_i -> g_i U_i g_{i+1}^-1)
    # physical states are the orbits: V maps link hands (matter at zero) to the even sum over the orbit
    ls = np.array(list(itertools.product(range(N), repeat=4))); V = np.zeros((D, N**4))
    for g in itertools.product(range(N), repeat=4):
        g = np.array(g); t = np.concatenate([np.tile(g, (N**4, 1)), ls+g-np.roll(g, -1)], 1)
        V[idx(t), np.arange(N**4)] += N**-2.
    # the same rule with links only, nothing to turn
    pl = N**np.arange(3, -1, -1); d2 = -J*2*np.cos(2*np.pi/N*ls).sum(1)-K*2*np.cos(2*np.pi/N*ls.sum(1)); H2 = np.diag(d2).astype(float)
    def sh2(cols):
        out = np.zeros((N**4, N**4))
        for sg in (1, -1):
            t = ls.copy()
            for c, a in cols: t[:, c] += sg*a
            out[(t % N)@pl, np.arange(N**4)] += 1
        return out
    for i in range(4): H2 -= h*sh2([(i, 1)]) + mu*sh2([(i, -1), ((i-1) % 4, 1)])
    return H, V, H2
for N in (2, 3):
    p = rng.uniform(.3, 1.5, 4); H, V, H2 = world(N, *p)
    check(f"A{N-1} N = {N}: states that Gauss allows = states of the links alone, and the rule is the same, term by term near its place",
          np.allclose(V.T@V, np.eye(N**4)) and np.linalg.norm(H@V-V@H2) < 1e-9, f"{N**8} -> {N**4} ways, difference {np.linalg.norm(H@V-V@H2):.0e}")

print("--- B. Any world without a force can be given a free phase at each place")
n = 4; X = np.array([[0, 1], [1, 0.]]); Z = np.diag([1., -1]); I = np.eye(2)
def op(d, m):
    o = np.eye(1)
    for j in range(m): o = np.kron(o, d.get(j, I))
    return o
A = sum(-op({j: Z, (j+1) % n: Z}, n) for j in range(n))-.7*sum(op({j: X}, n) for j in range(n))
# places 0..3 true, 4..7 names s_j; new field = true x name; turn both and nothing changes
B = sum(-op({j: Z, (j+1) % n: Z, n+j: Z, n+(j+1) % n: Z}, 2*n) for j in range(n))-.7*sum(op({j: X}, 2*n) for j in range(n))
G = [op({j: X, n+j: X}, 2*n) for j in range(n)]; P = np.eye(4**n)
for g in G: P = P@(np.eye(4**n)+g)/2
ev = np.linalg.eigvalsh(P@B@P+1e3*(np.eye(4**n)-P))[:2**n]
check("B1 the freedom is there at every place, and all levels are those of the old world", max(np.linalg.norm(B@g-g@B) for g in G) < 1e-9 and np.allclose(ev, np.linalg.eigvalsh(A)))
loop = op({}, 2*n)
for j in range(n): loop = loop@op({n+j: Z, n+(j+1) % n: Z}, 2*n)
check("B2 the 'field' made of names has no curvature", np.allclose(loop, np.eye(4**n)), "so the demand 'phase is free at each place' is met by every world")

print("--- C. The strong form: the number at each place is kept, and there are no links")
m = 4; lo = np.array([[0, 1], [0, 0.]]); num = np.diag([0., 1])          # at each place: a (+1) and b (-1)
a = [op({2*j: lo}, 2*m) for j in range(m)]; b = [op({2*j+1: lo}, 2*m) for j in range(m)]
na = [x.T@x for x in a]; nb = [x.T@x for x in b]; Q = [na[j]-nb[j] for j in range(m)]
H = sum(-(a[j].T@b[j].T@b[(j+1) % m]@a[(j+1) % m]+a[(j+1) % m].T@b[(j+1) % m].T@b[j]@a[j])+.8*na[j]@na[(j+1) % m] for j in range(m))
check("C1 kept at every place", max(np.linalg.norm(H@q-q@H) for q in Q) < 1e-12)
vac = np.zeros(4**m); vac[0] = 1; U = expm(-1j*H*1.0)
pair = U@(a[0].T@b[0].T@vac); lone = U@(a[0].T@vac)
check("C2 what is neutral moves, what is charged stands still", np.vdot(pair, na[2]@pair).real > .1 and abs(np.vdot(lone, na[0]@lone).real-1) < 1e-12,
      f"pair found two places on: {np.vdot(pair, na[2]@pair).real:.2f}")
def steer(U, s0, s1, keep, dims): return tn(ptr(U@s0, keep, dims)-ptr(U@s1, keep, dims))
plus = (vac+a[1].T@b[1].T@vac)/np.sqrt(2)
H2 = .8*na[0]@na[1]; U2 = expm(-1j*H2*.1)
check("C3 and it steers its neighbor little by little, with nothing between", 1e-3 < steer(U2, plus, a[0].T@b[0].T@plus, (2, 3), (2,)*(2*m)) < .1,
      f"{steer(U2, plus, a[0].T@b[0].T@plus, (2, 3), (2,)*(2*m)):.3f}. So 0f and 0i hold for neutral things. S21-003 said the world is frozen")

print("--- D. Audit of S21-003, ring of 6: do two alike things change each other?")
c = []
for j in range(2): c.append(np.kron(*( (lo, I) if j == 0 else (Z, lo) )))
t, Dl, g = 1., .7, .4
bond = -t*(c[0].T@c[1]+c[1].T@c[0])+Dl*(c[0]@c[1]+c[1].T@c[0].T)-g*c[0].T@c[0]@c[1].T@c[1]
full = c[0].T@c[1].T@np.array([1., 0, 0, 0]); out = expm(-.05j*bond)@full
check("D1 its test state changes only because the two things vanish together", abs(abs(out[0])**2-(1-abs(np.vdot(full, out))**2)) < 1e-12, f"{abs(out[0])**2:.5f}, all of it into the empty state")
one = np.array([1., 0, 0, 0]); s = steer(expm(-.05j*bond), one, c[0].T@one, (1,), (2, 2))
s2 = steer(expm(-.5j*bond), one, c[0].T@one, (1,), (2, 2))
check("D2 done properly (what the one is steers the other) it holds as well", 1e-4 < s < .1 < s2, f"{s:.4f} after 0.05, {s2:.2f} after 0.5. The conclusion stands, the test did not show it")

print("--- E. When is an answer written into a demand? A count that is kept, without holes")
L = 6; cs = [op({**{i: Z for i in range(j)}, j: lo}, L) for j in range(L)]; Hh = sum(-(cs[j].T@cs[j+1]+cs[j+1].T@cs[j]) for j in range(L-1)); Nt = sum(x.T@x for x in cs)
wall = Hh+(cs[3].T@cs[2]+cs[2].T@cs[3])                              # places 0..2 closed off from 3..5
st = []
for k in range(4):
    v = np.zeros(2**L); v[0] = 1
    for j in range(k): v = cs[j].T@v
    st.append(expm(-1j*wall)@v)
dist = max(tn(ptr(st[i], (3, 4, 5), (2,)*L)-ptr(st[j], (3, 4, 5), (2,)*L)) for i in range(4) for j in range(4))
check("E1 a count can be kept with nothing outside that shows it, if there are no holes", np.linalg.norm(Hh@Nt-Nt@Hh) < 1e-12 and dist < 1e-12, "so 'a count is kept' does not contain a force. Rows 17 and force bring it")
print(f"{ok}/{tot}"); sys.exit(ok != tot)
