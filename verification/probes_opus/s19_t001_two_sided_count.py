"""Sprint 19, turn 1 (Opus). C2: a balance for waves that are never free, in 1+1.

Ring of N places, charge Q_x at place x with whole values, local rule H with [H, Q] = 0. rho_p = sum_x e^(ipx) Q_x.

THEOREM (two-sided count).
 (1) |rho_p psi| = |rho_(-p) psi| for EVERY state psi, since the Q_x commute. No rule comes in.
 (2) For the lowest state the parts of rho_(+-p) psi that lie more than M above it have together at most the weight C N p^2 / M, with
     C N p^2 >= <[rho_(-p), [H, rho_p]]>. This needs nearby action (2c), an exactly kept charge, and a lowest energy.
 (3) Let k_R, k_L = 2 pi/(N p) x (weight below M at momentum +p, -p). Then |k_R - k_L| <= 2 pi C p / M, which goes to zero with p, at any strength.
 If the waves are free, k_R = sum of q^2 over kinds that go right, and k_L the same for left. That is the old balance.
 Nobody follows a wave. No flux, no "nothing or one", no weak force. What stays as a premise: below M a density wave with momentum +p goes right.

Part 1  Any rule, any state; one unit of flux.   Part 2  A strong force, two different speeds.   Part 3  k is not a sum of squares any more, and there are no free waves.
Part 4  One unit of flux, followed.              Part 5  Each premise is needed: long hops, and time with steps.

Run:  python -B -X utf8 -W error s19_t001_two_sided_count.py
"""
import itertools

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

pi, results = np.pi, []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


rng = np.random.default_rng(3)
print("--- 1. Any rule at all: 5 places with four ways each, charges 0, 1, 1, 3, random terms on three neighbours")
N, ch = 5, np.array([0, 1, 1, 3])
D = len(ch) ** N
dig = np.stack(np.unravel_index(np.arange(D), (4,) * N), 1)
Q = ch[dig]
three = ch[np.stack(np.unravel_index(np.arange(64), (4,) * 3), 1)]
same = three.sum(1)[:, None] == three.sum(1)[None, :]
terms = []
for x in range(N):
    X = rng.normal(size=(64, 64)) + 1j * rng.normal(size=(64, 64))
    terms.append(np.where(same, X + X.conj().T, 0))


def rule(phi):
    H = np.zeros((D, D), complex)
    for x in range(N):
        at = [(x + j) % N for j in range(3)]
        turn = np.exp(1j * phi / N * (three * np.arange(3)).sum(1))                  # each term sees only the flux between its own places
        h = turn[:, None] * terms[x] * turn.conj()[None, :]
        rest = [j for j in range(N) if j not in at]
        T = np.kron(h, np.eye(16)).reshape((4,) * 10)
        order = np.argsort(at + rest)
        H += T.transpose(*order, *(order + 5)).reshape(D, D)
    return H


H0, H1, Hh = rule(0.), rule(2 * pi), rule(pi)
U = np.exp(2j * pi / N * (Q * np.arange(N)).sum(1))
check("After one unit of flux the rule is the old one, relabelled place by place", np.linalg.norm(H1 - U[:, None] * H0 * U.conj()[None, :]) < 1e-10 * np.linalg.norm(H0), f"misfit {np.linalg.norm(H1 - U[:, None] * H0 * U.conj()[None, :]) / np.linalg.norm(H0):.0e}; half way the levels differ by {abs(np.linalg.eigvalsh(Hh) - np.linalg.eigvalsh(H0)).max():.1f}")
tot = Q.sum(1)
check("The charge is kept on the whole road", all(np.linalg.norm(np.where(tot[:, None] == tot[None, :], 0, h)) == 0 for h in (H0, Hh, H1)))
worst = 0.
for i in range(200):
    psi = rng.normal(size=D) + 1j * rng.normal(size=D)
    for m in (1, 2):
        r = (Q * np.exp(2j * pi * m / N * np.arange(N))).sum(1)
        worst = max(worst, abs(np.linalg.norm(r * psi) / np.linalg.norm(r.conj() * psi) - 1))
check("(1) holds in 200 random states", worst < 1e-14)


def chain(N, V, phi=0., skew=False):
    """half filled, hop -1, force V between neighbours. skew: longer hops with a direction, one of them with the place between looking on. Left and right then differ"""
    nf = N // 2
    st = np.sort(np.array([sum(1 << i for i in c) for c in itertools.combinations(range(N), nf)], dtype=np.int64))
    n = (st[:, None] >> np.arange(N)) & 1
    H = sp.diags((V * (n * np.roll(n, -1, 1)).sum(1)).astype(complex)).tocsr()

    def hop(x, r, amp, dress=None):
        y = (x + r) % N
        i = np.nonzero((n[:, y] == 1) & (n[:, x] == 0))[0]
        j = np.searchsorted(st, st[i] - (1 << y) + (1 << x))
        a = amp * np.exp(-1j * phi * r / N) * (-1.) ** n[i][:, min(x, y) + 1:max(x, y)].sum(1)
        if y < x and nf % 2 == 0:
            a = -a                                                                  # so that the lowest state is alone
        if dress is not None:
            a = a * (n[i, dress] - .5)
        return sp.csr_matrix((a, (j, i)), (len(st),) * 2)

    for x in range(N):
        K = hop(x, 1, -1.)
        if skew:
            K = K + hop(x, 2, .25j) + hop(x, 2, .3j, (x + 1) % N)
        H = H + K + K.getH()
    return H.tocsr(), n, st


def bottom(H, k=1):
    if H.shape[0] < 300:
        e, v = np.linalg.eigh(H.toarray())
    else:
        e, v = eigsh(H, k=k + 1, which="SA", v0=np.random.default_rng(1).normal(size=H.shape[0]) + 0j, tol=1e-12)
        o = np.argsort(e); e, v = e[o], v[:, o]
    return e, v


def spread(H, f, e0, steps=28):
    """energies above e0 and weights of the vector f (Lanczos, kept orthogonal)"""
    w, q, a, b, Z = np.vdot(f, f).real, f / np.linalg.norm(f), [], [], []
    for _ in range(min(steps, len(f))):
        Z.append(q)
        r = H @ q
        a.append(np.vdot(q, r).real)
        for _ in range(2):
            r = r - np.array(Z).T @ (np.array(Z).conj() @ r)
        bb = np.linalg.norm(r)
        if bb < 1e-9:
            break
        b.append(bb); q = r / bb
    e, v = np.linalg.eigh(np.diag(a) + np.diag(b[:len(a) - 1], 1) + np.diag(b[:len(a) - 1], -1))
    return e - e0, w * abs(v[0]) ** 2


print("--- 2. A strong force and two speeds")
rows = []
for V in (0., 1., 1.8):
    for N in (10, 14, 18):
        H, n, st = chain(N, V, skew=True)
        e, u = bottom(H)
        p, out = 2 * pi / N, []
        for s in (1, -1):
            f = (n * np.exp(1j * s * p * np.arange(N))).sum(1) * u[:, 0]
            E, w = spread(H, f, e[0])
            out.append((w.sum(), (E * w).sum() / w.sum() / p, w[E > 6.].sum(), (E * w).sum()))
        rows.append((V, N, out[0][0], out[1][0], out[0][1], out[1][1], out[0][2] + out[1][2], (out[0][3] + out[1][3]) / (N * p * p), abs(out[0][0] - out[0][2] - out[1][0] + out[1][2])))
print("     V, N, k_R, k_L, speed right, speed left, C, k_R - k_L below M = 6 (size only: it moves with the number of Lanczos steps), its bound 2 pi C p/M")
for r in rows:
    print("     %.1f  %2d  %.6f  %.6f  %.3f  %.3f  %.3f  %.1e  %.2f" % (*r[:6], r[7], r[8], 2 * pi * r[7] * 2 * pi / r[1] / 6))
check("k_R = k_L to all digits, though right goes 1.6 times faster than left or more", all(abs(r[2] - r[3]) < 1e-11 and r[4] > 1.6 * r[5] for r in rows))
most = 1 + 4 * .25 + 4 * .3 / 2                                                    # sum over hops at one place of (reach)^2 x size: a ceiling for C that no N enters
check("(2) The heavy part stays under C N p^2/M, and C under the ceiling that the terms give", all(r[6] <= r[7] * r[1] * (2 * pi / r[1]) ** 2 / 6 for r in rows) and max(r[7] for r in rows) <= most, f"C at most {max(r[7] for r in rows):.2f}, ceiling {most:.1f}")
check("(3) k_R - k_L below M is under its bound", all(r[8] <= 2 * pi * r[7] * 2 * pi / r[1] / 6 for r in rows))

print("--- 3. No free waves")
ok, txt = True, []
for V in (0., 1., 1.8):
    g = np.arccos(V / 2)
    K, sp_ = pi / (2 * (pi - g)), pi * np.sin(g) / g if g < pi / 2 - 1e-9 else 2.
    k, jump = [], []
    for N in (10, 14, 18):
        H, n, st = chain(N, V)
        e, u = bottom(H)
        psi = u[:, 0]
        k.append(np.linalg.norm((n * np.exp(2j * pi / N * np.arange(N))).sum(1) * psi) ** 2)
        G = np.zeros(N, complex)                                                    # <c+_0 c_r>, then the filling of each wave
        for r in range(1, N):
            i = np.nonzero((n[:, r] == 1) & (n[:, 0] == 0))[0]
            j = np.searchsorted(st, st[i] - (1 << r) + 1)
            G[r] = (psi[j].conj() * psi[i] * (-1.) ** n[i][:, 1:r].sum(1)).sum()
        G[0] = .5
        q = 2 * pi / N * np.arange(-(N // 2) // 2 + 1, (N // 2) // 2 + 2)            # N/2 is odd here
        fill = [np.real((G * np.exp(1j * kk * np.arange(N))).sum()) for kk in 2 * pi / N * np.array([(N // 2 - 1) // 2, (N // 2 + 1) // 2])]
        jump.append(fill[0] - fill[1])
    eta = -np.polyfit(np.log([10, 14, 18]), np.log(jump), 1)[0]
    want = (K + 1 / K - 2) / 2
    k_inf = np.linalg.lstsq(np.array([[1, 1 / N ** 2] for N in (10, 14, 18)]), np.array(k), rcond=None)[0][0]
    ok &= abs(k_inf - K) < .03 and abs(eta - want) < .04
    txt.append(f"V = {V}: k {k[-1]:.3f} at N = 18 (exact endless {K:.3f}), jump in the filling {jump[0]:.3f} -> {jump[-1]:.3f}, power {eta:.3f} (known {want:.3f})")
check("With forces k is no whole number, and the jump that marks free waves goes away as a power of N. The balance does not care", ok, "; ".join(txt))

print("--- 4. One unit of flux, followed")


def follow(N, V, steps=16):
    """the lowest state at no flux, followed in its own class of the shift by one place"""
    H, n, st = chain(N, V)
    new = np.zeros_like(st)
    for x in range(N):
        new |= n[:, x] << ((x + 1) % N)                                             # N/2 is odd: no sign
    T = sp.csr_matrix((np.ones(len(st)), (np.searchsorted(st, new), np.arange(len(st)))), (len(st),) * 2)
    e, u = bottom(H)
    kick = np.vdot(u[:, 0], T @ u[:, 0])
    P = sum((np.conj(kick) ** j) * np.linalg.matrix_power(T.toarray(), j) for j in range(N)) / N
    w, B = np.linalg.eigh((P + P.conj().T) / 2)
    B = B[:, w > .5]
    psi, E = B.conj().T @ u[:, 0], [e[0]]
    for phi in np.linspace(0, 2 * pi, steps + 1)[1:]:
        a, b = np.linalg.eigh(B.conj().T @ (chain(N, V, phi)[0] @ B))
        j = np.argmax(abs(b.conj().T @ psi))
        psi = b[:, j]; E.append(a[j])
    turn = np.exp(2j * pi / N * (n * np.arange(N)).sum(1))
    back = turn.conj() * (B @ psi)                                                  # read in the old labels
    kick2 = np.vdot(back, T @ back)
    return e, np.array(E), kick, kick2, np.linalg.norm(H @ back - E[-1] * back), np.angle(kick2 / kick)


gaps = {}
good, txt = True, []
for V in (0., 1.8, 6.):
    e, E, k0, k1, off, step = follow(10, V)
    gaps[V] = e[1] - e[0], E[-1] - E[0]
    good &= abs(abs(step) - pi) < 1e-9 and off < 1e-8 and abs(abs(k1) - 1) < 1e-9
    txt.append(f"V = {V}: ends {E[-1] - E[0]:.3f} above, first level at {e[1] - e[0]:.3f}")
check("The followed state comes back as another level of the old rule, with momentum changed by 2 pi x filling = pi, at any strength", good, "; ".join(txt))
r = {N: follow(N, 6.)[1] for N in (6, 10)}
check("With a strong force there is a gap for waves. Then the two must be two lowest states: the end comes down with N", (r[10][-1] - r[10][0]) < .5 * (r[6][-1] - r[6][0]), ", ".join(f"N = {N}: {x[-1] - x[0]:.3f}" for N, x in r.items()))
N, V = 10, 1.
g = np.arccos(V / 2); K, c = pi / (2 * (pi - g)), pi * np.sin(g) / g
E = follow(N, V)[1]
check("The energy on the road is c k phi^2/(2 pi N), with the same k as in part 3", abs((E[4] - E[0]) / (c * K * (pi / 2) ** 2 / (2 * pi * N)) - 1) < .05, f"measured/known {(E[4] - E[0]) / (c * K * (pi / 2) ** 2 / (2 * pi * N)):.3f} at a quarter of the road")

print("--- 5. What is needed")
rows = []
for N in (200, 800):
    q = 2 * pi / N * (np.arange(N) - N // 2 + .5)
    for name, en in (("near hops", 2 * np.sin(q)), ("hops of any length", q)):
        for s in (1, -1):
            to = np.roll(np.arange(N), -s)                                          # wave j is lifted to wave j + s
            lift = (en < 0) & (en[to] > 0)
            E = en[to][lift] - en[lift]
            p = 2 * pi / N
            rows.append((name, N, s, (E < 1).sum(), (E >= 1).sum(), E.sum() / (N * p * p)))
for r in rows:
    print("     %-18s N = %d, momentum %+d: light %d, heavy %d, C-sum/(N p^2) = %.2f" % r)
far = [r for r in rows if r[0] == "hops of any length"]
near = [r for r in rows if r[0] == "near hops"]
check("Without nearby action one kind can go right alone: light 1 against 0. (1) still holds, the rest is heavy, and C grows with N", all(r[3] == 1 for r in near) and [r[3] for r in far] == [1, 0, 1, 0] and all(r[3] + r[4] == 1 for r in rows) and far[3][5] > 3.5 * far[1][5])
N = 60
S = np.exp(-1j * 2 * pi / N * np.arange(N))                                         # one step of time: everything moves one place to the right
ang = np.sort(np.angle(S))
check("With steps of time everything can go right (a plain shift). It is near, keeps the charge, and has no lowest state: its angles fill the circle", np.allclose(np.diff(ang), 2 * pi / N))

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
