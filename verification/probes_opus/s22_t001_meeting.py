"""Sprint 22, turn 1 (Opus). Row cone, step 6: can two kinds with different strength f make a difference to each other?

Q = f_A P_A + f_B P_B is read outside, and P = P_A + P_B. Nothing done inside changes either (rows S and P).
1. What Law 1 does to STATES once these questions are fixed: the distance of A and B drops out by itself.
2. A coupling that keeps Q and P acts at every distance or not at all. So the zero-momentum loophole is closed by H.
3. What is handed over between two things that meet: a swap of inner states at reach a costs momentum pi hbar / 2a.
4. In one dimension the loophole is open: things cross and swap, whoever is shifted along the line.
5. Many kinds, carriers, several influences: the kinds fall into classes with one strength each.
6. Weinberg's sum over soft ripples, for the same purpose, and its blind spot (straight ahead).

Run: python -B -X utf8 -W error verification/probes_opus/s22_t001_meeting.py
"""
from itertools import product

import numpy as np

rng = np.random.default_rng(222)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


# ---------------------------------------------------------------- 1
print("--- 1. Law 1 for states only ---")
N = 7                               # places on a ring; A at x, B at y
T = np.roll(np.eye(N), 1, axis=0)


def seen(rho, fA, fB):              # keep what commutes with the shifts made by P and by Q
    out = np.zeros_like(rho)
    for s, t in product(range(N), repeat=2):
        U = np.kron(np.linalg.matrix_power(T, (s+t*fA) % N), np.linalg.matrix_power(T, (s+t*fB) % N))
        out += U@rho@U.conj().T/N**2
    return out


def at(x, y):
    v = np.zeros(N*N)
    v[(x % N)*N+y % N] = 1
    return np.outer(v, v)


differ = max(np.abs(seen(at(0, 0), 2, 5)-seen(at(x, y), 2, 5)).max() for x in range(N) for y in range(N))
same_f = [np.abs(seen(at(0, 0), 3, 3)-seen(at(0, y), 3, 3)).max() for y in range(N)]
check("f different: states with A and B at ANY two places have the same odds for all admissible questions, so by 1a they are one state",
      differ < 1e-14 and min(same_f[1:]) > .1 and same_f[0] == 0, "f equal: seven distances, seven different states")


def count(fA, fB):                  # number of independent admissible questions = orbits of index pairs
    seen_, n = set(), 0
    for q in product(range(N), repeat=4):
        if q not in seen_:
            n += 1
            for s, t in product(range(N), repeat=2):
                a, b = s+t*fA, s+t*fB
                seen_.add(((q[0]+a) % N, (q[1]+b) % N, (q[2]+a) % N, (q[3]+b) % N))
    return n


check("so 'the distance does not exist' is ordinary Law 1 applied to states, given what can be asked",
      count(2, 5) == N**2 and count(3, 3) == N**3, f"questions left: {count(2, 5)} (functions of P_A and P_B) against {count(3, 3)}")

# ---------------------------------------------------------------- 2
print("--- 2. A coupling that keeps Q and P ---")


def reach_of(dim, N, separate):     # for each family of matrix elements <x' y'|H|x y> tied by the symmetry: least and largest distance
    cells = list(product(range(N), repeat=dim))
    dist = lambda u, v: max(min((a-b) % N, (b-a) % N) for a, b in zip(u, v))
    add = lambda u, v: tuple((a+b) % N for a, b in zip(u, v))
    only_near = far_too = 0
    r = N//2-1
    zero = (0,)*dim
    for hopA in cells:              # x' = x + hopA, y' = y + hopB, and by the symmetry one may put x = 0
        for hopB in cells[:min(len(cells), 9)]:
            if separate:            # tied: all y
                ds = [max(dist(zero, y), dist(hopA, add(y, hopB))) for y in cells]
                far_too += max(ds) > r
                only_near += max(ds) <= r
            else:                   # tied: only equal y - x
                ds = [max(dist(zero, y), dist(hopA, add(y, hopB))) for y in cells]
                only_near += sum(d <= r for d in ds)
                far_too += sum(d > r for d in ds)
    return only_near, far_too


apart, joint = {}, {}
for dim, N_ in ((1, 9), (2, 7), (3, 5)):
    apart[dim], joint[dim] = reach_of(dim, N_, True), reach_of(dim, N_, False)
check("f different: every coupling that keeps P and Q has the same strength at all distances; none has a finite reach",
      all(v[0] == 0 for v in apart.values()) and all(v[0] > 0 for v in joint.values()),
      f"families with finite reach, 1 to 3 dimensions: {[v[0] for v in apart.values()]} against {[v[0] for v in joint.values()]} for equal f")

# the same as a statement about odds: a full little world, 2 x 2 inner levels, ring of 6, general coupling
M = 6
Tm = np.roll(np.eye(M), 1, axis=0)
herm = lambda n: (lambda X: (X+X.conj().T)/2)(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))
F = np.exp(2j*np.pi*np.outer(np.arange(M), np.arange(M))/M)/M**.5     # momentum basis
blocks = np.zeros((M*M*4,)*2, complex)
for k, q in product(range(M), repeat=2):                              # any function of p_A, p_B with inner matrices
    i = (k*M+q)*4
    blocks[i:i+4, i:i+4] = herm(4)
W = np.kron(np.kron(F, F), np.eye(4))
H = W@blocks@W.conj().T
w, V = np.linalg.eigh(H)
U = (V*np.exp(-1j*1.3*w))@V.conj().T


def odds(U, x, act):                # B sits at 0. A at x is prepared in one of two ways. Odds of a question to B
    v = np.zeros(M*M*4, complex)
    a, b = act, np.array([1, 0])
    v[(x*M+0)*4:(x*M+0)*4+4] = np.kron(a, b)
    v = U@v
    p = np.abs(v.reshape(M, M, 2, 2))**2
    return p.sum(axis=(0, 2))[0, 0]


up, down = np.array([1, 0]), np.array([0, 1])
eff = [odds(U, x, up)-odds(U, x, down) for x in range(M)]
near = np.zeros((M*M*4,)*2, complex)                                 # and a coupling of finite reach: momentum is traded
ex = np.eye(4)[[0, 2, 1, 3]]
for x in range(M):
    near[(x*M+x)*4:(x*M+x)*4+4, (x*M+x)*4:(x*M+x)*4+4] = ex
near = near*1.
V2 = np.cos(1.3)*near@near-1j*np.sin(1.3)*near+np.eye(M*M*4)-near@near
eff2 = [odds(V2, x, up)-odds(V2, x, down) for x in range(M)]
check("what A does then changes B's odds by the same amount wherever A is: seen from far away at once, against H",
      np.ptp(eff) < 1e-12 and abs(eff[0]) > 1e-3 and abs(eff2[0]) > .5 and max(map(abs, eff2[1:])) < 1e-12,
      f"difference {eff[0]:+.4f} at all {M} places; a coupling of finite reach: {eff2[0]:+.3f} at contact, else 0")
PA = np.kron(np.kron(Tm, np.eye(M)), np.eye(4))
check("the coupling of finite reach does not commute with P_A, so it changes Q = f_A P_A + f_B P_B unless f_A = f_B",
      np.abs(PA@V2-V2@PA).max() > .1 and np.abs(PA@U-U@PA).max() < 1e-10, "shift of A alone against each of the two motions")

# ---------------------------------------------------------------- 3
print("--- 3. The price of a meeting ---")
L, n = 60., 4096
y = (np.arange(n)-n/2)*L/n
k = 2*np.pi*np.fft.fftfreq(n, L/n)
rows = []
for a in (.5, 1., 2.):
    for shape in ("cos", "bump", "square"):
        th = np.zeros(n)
        i = np.abs(y) < a
        th[i] = {"cos": np.pi/2*np.cos(np.pi*y[i]/2/a), "bump": 1.2*(1-(y[i]/a)**2)**2, "square": np.full(i.sum(), np.pi/2)}[shape]
        psi = np.exp(-y**2/4/64)    # wide beam: hardly any sideways momentum of its own
        flip = np.sin(th)*psi       # the part in which the inner states are swapped (paths kept straight)
        flip = flip/np.linalg.norm(flip)
        g = np.gradient(flip, y)
        pk = np.abs(np.fft.fft(flip))**2
        pk /= pk.sum()
        rows.append((a, shape, (pk*k**2).sum()**.5*2*a/np.pi))
beam = np.exp(-y**2/4/64)
pb = np.abs(np.fft.fft(beam))**2
own = ((pb/pb.sum())*k**2).sum()**.5
check("inner states swapped within sideways reach a: the swapped part carries sideways momentum of at least pi hbar/(2a)",
      min(r[2] for r in rows) > .999 and own < .1, f"in units of pi/2a: least {min(r[2] for r in rows):.4f}, beam itself {own:.3f}")

# ---------------------------------------------------------------- 4
print("--- 4. One dimension is different ---")


def crossing(x, y, sA, sB, steps):          # A runs right, B runs left on a line; where they pass each other they swap
    for _ in range(steps):
        if x == y or x+1 == y:              # they meet on a place or between two places
            sA, sB = sB, sA
        x, y = x+1, y-1
    return x, y, sA, sB


ok = all(crossing(x, y, 0, 1, 60) == (x+60, y-60, 1, 0) for x in range(-20, 0) for y in range(1, 21))
check("on a line A and B always cross: they swap inner states for every shift of A, and each keeps its momentum", ok,
      "400 starting places. So f_A P_A + f_B P_B is kept although they meet: the argument needs d >= 2")

# In a plane: relative motion of A and B, wave packet with sideways offset b, coupling V(r) x (swap of the inner states).
n2, box, a, k0, mu = 192, 48., 1.5, 5., 1.
gx = (np.arange(n2)-n2/2)*box/n2
X, Y = np.meshgrid(gx, gx, indexing="ij")
kk = 2*np.pi*np.fft.fftfreq(n2, box/n2)
KX, KY = np.meshgrid(kk, kk, indexing="ij")
r2 = (X**2+Y**2)/a**2
V = np.where(r2 < 1, 2.6*(1-np.minimum(r2, 1))**2, 0)
dt, steps = .02, 200
kin = np.exp(-1j*dt*(KX**2+KY**2)/2/mu)
rows = []
for b in (0., 1., 2., 8.):
    psi = np.exp(-((X+10)**2+(Y-b)**2)/4/1.6**2+1j*k0*X)
    psi = psi/np.linalg.norm(psi)
    even, odd = psi/2**.5, psi/2**.5                            # inner states: (keep +- swapped)/sqrt2, swap = +1 or -1
    for _ in range(steps):
        even, odd = (np.exp(-1j*dt*s*V/2)*u for s, u in ((1, even), (-1, odd)))
        even, odd = (np.fft.ifft2(kin*np.fft.fft2(u)) for u in (even, odd))
        even, odd = (np.exp(-1j*dt*s*V/2)*u for s, u in ((1, even), (-1, odd)))
    swapped = (even-odd)/2**.5
    pk = np.abs(np.fft.fft2(swapped))**2
    prob = (np.abs(swapped)**2).sum()
    rows.append((b, prob, ((pk*KY**2).sum()/max(pk.sum(), 1e-300))**.5))
check("in a plane a sideways shift of A makes them miss, and the part that did swap has gained sideways momentum",
      rows[-1][1] < 1e-4*rows[0][1] and rows[0][1] > .1 and min(r[2] for r in rows) > np.pi/2/a > 3*(1/2/1.6),
      "offset, odds of a swap, sideways momentum: "+"; ".join(f"{b:g}, {q:.1e}, {m:.2f}" for b, q, m in rows)
      + f"; packet itself {1/2/1.6:.2f}; pi/2a = {np.pi/2/a:.2f}")

# ---------------------------------------------------------------- 5
print("--- 5. Many kinds and carriers ---")


def classes(f):                     # f: kinds x influences. Kinds that no kept shift can tear apart
    kinds = len(f)
    c = rng.normal(size=f.shape[1])  # a generic mixture of the influences
    shift = f@c                      # Q_c shifts kind i by shift[i]
    return [[j for j in range(kinds) if abs(shift[i]-shift[j]) < 1e-9] for i in range(kinds)]


f = np.array([[1, 0], [1, 0], [0, 1], [0, 1], [1, 1], [0, 0.]])
got = {tuple(c) for c in classes(f)}
want = {tuple(j for j in range(6) if np.array_equal(f[i], f[j])) for i in range(6)}
check("two influences, six kinds: the kept shifts move kinds with different strengths apart without limit, and no others",
      got == want == {(0, 1), (2, 3), (4,), (5,)}, f"classes {sorted(got)}; inside each only ONE mixture of influences acts")
# carriers included: conserve P and Q in random collisions between three kinds with strengths f; what is the set of allowed f?


def boost(p, v):
    g = 1/np.sqrt(1-v@v)
    e = g*(p[0]+v@p[1:])
    return np.concatenate([[e], p[1:]+((g-1)/(v@v)*(v@p[1:])+g*p[0])*v])


def collide(ms, outs):              # random collision: masses in, masses out, momenta that add up
    while True:
        p = []
        for m in ms:
            q = rng.normal(size=3)
            p.append(np.concatenate([[np.sqrt(m*m+q@q)], q]))
        P = sum(p)
        s = P[0]**2-P[1:]@P[1:]
        if s > (sum(outs)+.05)**2:
            break
    v = P[1:]/P[0]
    out, left, rest = [], np.sqrt(s), list(outs)
    frame = [v]
    while len(rest) > 1:            # peel off one at a time
        m, others = rest[0], sum(rest[1:])
        M2 = others if len(rest) == 2 else rng.uniform(others, left-m)
        kk = np.sqrt((left**2-(m+M2)**2)*(left**2-(m-M2)**2))/2/left
        n_ = rng.normal(size=3)
        n_ /= np.linalg.norm(n_)
        a = np.concatenate([[np.sqrt(m*m+kk*kk)], kk*n_])
        b = np.concatenate([[np.sqrt(M2*M2+kk*kk)], -kk*n_])
        for u in reversed(frame):
            a = boost(a, u)
        out.append(a)
        frame.append(-kk*n_/b[0])
        left, rest = M2, rest[1:]
    out.append(P-sum(out))
    assert all(abs(u[0]**2-u[1:]@u[1:]-m*m) < 1e-6*(1+u[0]**2) for u, m in zip(out, outs))
    return p, out


mass = {"A": 1., "B": 1.7, "C": 0., "D": .4}


def allowed(processes, kinds="ABCD"):
    rows = []
    for ins, outs in processes:
        for _ in range(4):
            p, q = collide([mass[x] for x in ins], [mass[x] for x in outs])
            R = np.zeros((4, len(kinds)))
            for x, u in zip(ins, p):
                R[:, kinds.index(x)] += u
            for x, u in zip(outs, q):
                R[:, kinds.index(x)] -= u
            rows.append(R)
    s = np.linalg.svd(np.vstack(rows), compute_uv=False)
    return len(kinds)-int((s > 1e-8*s[0]).sum())


res = {"AB>AB": allowed([("AB", "AB")]), "AC>AC, BC>BC, DC>DC (one carrier)": allowed([("AC", "AC"), ("BC", "BC"), ("DC", "DC")]),
       "AA>AA only": allowed([("AA", "AA")]), "AB>CD": allowed([("AB", "CD")]), "AA>BB, CC>DD": allowed([("AA", "BB"), ("CC", "DD")]),
       "AB>ABC, DC>DC": allowed([("AB", "ABC"), ("DC", "DC")])}
check("Q kept in collisions: one free strength for each group of kinds that meet, directly or through others",
      list(res.values()) == [3, 1, 4, 1, 2, 1], str(res))

# ---------------------------------------------------------------- 6
print("--- 6. Soft ripples (Weinberg) ---")
eta = np.diag([1., -1, -1, -1])
worst, uneven = 0, 0
for _ in range(200):
    p, q = collide([1., 1.7], [1., 1.7, .4])
    P = p+q
    sign = [-1]*len(p)+[1]*len(q)
    f = rng.normal(size=5)
    k3 = rng.normal(size=3)
    k4 = np.concatenate([[np.linalg.norm(k3)], k3])
    xi = rng.normal(size=4)
    eps = np.outer(k4, xi)+np.outer(xi, k4)                          # a ripple that is only a change of names
    lhs = sum(s*c*(eta@u)@eps@(eta@u)/(u@eta@k4) for s, c, u in zip(sign, f, P))
    rhs = 2*sum(s*c*(u@eta@xi) for s, c, u in zip(sign, f, P))
    worst = max(worst, abs(lhs-rhs)/(1+abs(rhs)))
    even = sum(s*(eta@u)@eps@(eta@u)/(u@eta@k4) for s, u in zip(sign, P))
    uneven = max(uneven, abs(even))
check("a mere change of names contributes 2 xi . (sum of f p, out minus in): zero for all names only if sum f p is kept",
      worst < 1e-9 and uneven < 1e-7, f"identity to {worst:.0e}; with one f for all it vanishes ({uneven:.0e})")
p, q = collide([1., 1.7], [1., 1.7])
R = lambda out: np.array([p[0]-out[0], p[1]-out[1]]).T
check("straight ahead (nothing traded) the sum says nothing about f; at any other angle it gives f_A = f_B",
      np.linalg.matrix_rank(R(p)) == 0 and np.linalg.matrix_rank(R(q), tol=1e-9) == 1
      and abs(np.linalg.svd(R(q))[2][1]@np.array([1, -1])) < 1e-9, "so Weinberg's road has the same loophole, and point 2 closes it")
print(f"\nALL {len(checks)} CHECKS PASS")
