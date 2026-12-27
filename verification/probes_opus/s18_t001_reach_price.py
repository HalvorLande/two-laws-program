"""Sprint 18, turn 1 (Opus). F2: what it costs to reach a state from a part, in a finite room, for ANY rule with a lowest energy.

Statement. Finite room, rule H >= 0, H W = 0. O a part, M(O) all that can be asked there. B a question in O with |B| <= 1.
Target  psi = e^(iTH - sH) B W : what B makes, a time T later, with energies above ~1/s damped.
Suppose B(t) = e^(iHt) B e^(-iHt), |t| < rho, is in M(O) up to v on W (and that part has norm <= 1). Let h be the share of the view that
the window (-rho, rho) takes, seen from the point T + is over the line:  h = [atan((T+rho)/s) - atan((T-rho)/s)]/pi.
Then some A in M(O) with |A| <= L has   |A W - psi| <= (1-h) (h/L)^(h/(1-h)) + L v.
Proof: least error = max over |w| <= 1 of |<w, psi>| - L d(w), d(w) = largest |<w, A W>| for A in M(O), |A| <= 1.
       f(z) = <w, e^(izH) B W> is analytic over the line, |f| <= 1, |f| <= d + v on the window. So |<w, psi>| <= (d + v)^h. Maximise over d.

Part 1  Two spin chains, one of them not solvable, all operators, exact least error with a certificate from below.
Part 2  Free light-like fermion: the power h/(1-h) is exact. Bounds from both sides.
Part 3  All operators against one creator.
Part 4  What the finite room leaves out at any price.

Run:  python -B -X utf8 -W error s18_t001_reach_price.py
"""
import sys
from functools import reduce

import mpmath as mp
import numpy as np
from scipy.linalg import eigh_tridiagonal

from s18_t001_solver import chain, least, one

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def view(T, s, rho):
    return (np.arctan((T + rho) / s) - np.arctan((T - rho) / s)) / pi


print("--- 1. Chains of 9 spins, part = 5 of them, B = the first spin. Energy unit = coupling")


Ls = (1, 10, 100)
gap, holds, says = [], [], 0
for g, hz, nm in ((1., 0., "critical, solvable"), (1.4, .5, "gapped, not solvable")):
    H, B = chain(9, g, hz)
    E, V = np.linalg.eigh(H)
    E -= E[0]
    W = V[:, 0]
    X, b, Bd = W.reshape(32, 16), V.T @ (B * W), V.T @ (B[:, None] * V)
    v = {}
    for rho in (.5, .75, 1.):
        Bt = (V * np.exp(1j * E * rho)) @ Bd @ (V * np.exp(1j * E * rho)).conj().T
        a = np.einsum("iaja->ij", Bt.reshape(32, 16, 32, 16)) / 16        # what is left of B(t) in the part; norm <= 1
        v[rho] = np.linalg.norm(Bt @ W - (a @ X).ravel())
    print(f"     {nm} (gap {E[1]:.2f}). B(t) leaves the part by " + ", ".join(f"{x:.0e} at t = {r}" for r, x in v.items()))
    for T, s in ((1., 1.), (2., 1.), (5., 1.)):
        Y = (V @ (np.exp((1j * T - s) * E) * b)).reshape(32, 16)
        row = []
        for L in Ls:
            up, lo = least(X @ X.T, Y @ X.T, np.linalg.norm(Y) ** 2, L)
            th = min((1 - view(T, s, r)) * (view(T, s, r) / L) ** (view(T, s, r) / (1 - view(T, s, r))) + L * v[r] for r in v)
            gap.append(up - lo)
            holds.append(up <= th)
            says += th < np.linalg.norm(Y)
            row.append(f"{up:.4f} <= {th:.3f}")
        print(f"       T = {T}, s = {s}, |psi| = {np.linalg.norm(Y):.2f}. Least error at norm {Ls}: " + ", ".join(row))
check("The least error over ALL operators is found exactly: value and certificate agree", max(gap) < 2e-3, f"largest gap {max(gap):.0e}")
check("The statement holds for both chains. It says something (less than |psi|, the error of doing nothing) for T = 1 and 2, and nothing for T = 5", all(holds) and says >= 6, f"{says} of {len(holds)} cases")

print("--- 2. Free light-like fermion on a ring. Part of r places, packet of width s at distance T from its middle. One creator")


def light(N, r, T, sg, Ls):
    i = np.arange(1, r)
    _, V = eigh_tridiagonal(np.zeros(r), np.sin(pi * i / N) * np.sin(pi * (r - i) / N))
    k = 2 * pi * (np.arange(N) + .5) / N
    emp = np.cos(k) < 0
    F = np.fft.fft(np.concatenate([V, np.zeros((N - r, r))]) * np.exp(-1j * pi * np.arange(N) / N)[:, None], axis=0)[emp] / np.sqrt(N)
    s = np.linalg.norm(F, axis=0)
    t = np.exp(-sg * (k[emp] - pi / 2) - 1j * k[emp] * ((r - 1) / 2 + T))
    t /= np.linalg.norm(t)
    ok = s > 1e-13
    c = abs((F[:, ok] / s[ok]).conj().T @ t) ** 2
    tO = np.linalg.norm(np.exp(1j * np.outer(np.arange(r), k[emp])) @ t) / np.sqrt(N)
    return np.array([one(s[ok], c, max(0, 1 - c.sum()), L) for L in Ls]), tO


Ls = 10. ** np.arange(1, 9)
sl, inside, conv = [], [], []
for N, r, T, sg in ((8192, 128, 96, 64), (8192, 128, 128, 32), (8192, 128, 256, 32), (2048, 32, 32, 8), (4096, 64, 64, 16)):
    e, tO = light(N, r, T, sg, Ls)
    h = view(T, sg, r / 2)
    q, PO, a = h / (1 - h), sg / pi / ((T - r / 2) ** 2 + sg ** 2), .5 * (1 - h)
    C = np.sqrt(4 * pi * sg) * (PO / h) ** (h / 2) * (pi * sg * (1 - h)) ** -a
    lo, up = (1 - h) * (h / Ls / tO) ** q, C * (1 - h) * (C * h / Ls) ** q
    m = -np.polyfit(np.log(Ls), np.log(e), 1)[0]
    if r == 128:
        sl.append(m / q)
        inside.append(np.all(e >= lo * .995) and np.all(e <= up))
        print(f"     r = {r}, T = {T}, s = {sg}: h = {h:.4f}. Error at norm 10, 1e4, 1e8: {e[0]:.3f}, {e[3]:.3f}, {e[7]:.3f}. Power {m:.4f}, h/(1-h) = {q:.4f}")
    if r / T == 1:
        conv.append(e)
check("The error falls as norm^(-h/(1-h)), measured over seven powers of ten", max(abs(np.array(sl) - 1)) < .015, "measured/stated " + ", ".join(f"{v:.3f}" for v in sl))
check("It lies between the two bounds, which differ by a factor of about 2 or 3", all(inside))
conv = [conv[1], conv[2], conv[0]]
check("At the same shares of the ring the numbers settle as the spacing goes to zero", np.max(abs(conv[2] / conv[1] - 1)) < .03 and np.max(abs(conv[2] / conv[1] - 1)) < np.max(abs(conv[1] / conv[0] - 1)), "error at norm 1e8 for r = 32, 64, 128: " + ", ".join(f"{c[-1]:.4f}" for c in conv))
far = [(T, 1 / view(T, 32, 64)) for T in (256, 1024, 4096)]
print("     Norm for error 1/2 is about 2^(1/h), 1/h ~ pi T^2/(r s). For r = 128, s = 32 and T = 256, 1024, 4096: 1/h = " + ", ".join(f"{v:.0f}" for _, v in far))
check("Far away 1/h -> pi T^2/(r s): exponential in distance^2 x energy / size, although nothing here has a mass", abs(far[2][1] / (pi * 4096 ** 2 / (128 * 32)) - 1) < .01)

print("--- 3. All operators of the part, products included, against one creator")
rows = []
for r, T, sg in ((3, 3, 2.), (4, 4, 2.), (5, 5, 2.), (5, 7, 3.)):
    N = 512
    k = 2 * pi * (np.arange(N) + .5) / N
    k = k[np.cos(k) < 0]
    F = np.exp(-1j * np.outer(k, np.arange(r))) / np.sqrt(N)
    t = np.exp(-sg * (k - pi / 2) - 1j * k * ((r - 1) / 2 + T))
    b = F.conj().T @ (t / np.linalg.norm(t))
    q, V = np.linalg.eigh(F.conj().T @ F)
    Zz, a, I2 = np.diag([1., -1.]), np.array([[0, 1.], [0, 0]]), np.eye(2)
    c0 = [reduce(np.kron, [Zz] * j + [a] + [I2] * (r - j - 1)) for j in range(r)]
    c = [sum(V[i, j].conj() * c0[i] for i in range(r)) for j in range(r)]
    rho = reduce(np.matmul, [(1 - q[j]) * c[j].conj().T @ c[j] + q[j] * c[j] @ c[j].conj().T for j in range(r)])
    b = V.conj().T @ b
    Tm = sum((b / q)[j] * c[j].conj().T for j in range(r)) @ rho           # <psi, A W> = Tr(rho c(h) A), h = (1 - C)^(-1) (part of psi)
    cc = abs(b) ** 2 / q
    for L in (.1, .3, 1., 3.):
        up, lo = least(rho, Tm, 1., L)
        rows.append((r, one(np.sqrt(q), cc, max(0, 1 - cc.sum()), L), up, lo, one(np.sqrt(q), cc, max(0, 1 - cc.sum()), L * np.sqrt(r))))
check("Exact least error over all operators found", max(u - l for _, _, u, l, _ in rows) < 1e-4)
check("Products help, but by no more than a factor sqrt(places) in the norm (by hand), and here by at most 2 % in the error", all(o4 - 1e-6 <= u <= o1 + 1e-6 and u > .98 * o1 for _, o1, u, _, o4 in rows), f"largest gain {max(1 - u / o1 for _, o1, u, _, _ in rows):.3f}")

print("--- 4. What stays out of reach at any price (part r places, T = r, s = r/2, ring 32 r)")
mp.mp.dps = 50
fl = []
for r in (4, 8, 16, 24):
    N, sg = 32 * r, mp.mpf(r) / 2
    ke = [2 * mp.pi * (j + mp.mpf(1) / 2) / N for j in range(N // 4, 3 * N // 4)]
    row = [mp.fsum(mp.cos(k * d) for k in ke) / N for d in range(r)]
    Q = mp.matrix(r, r)
    for i in range(r):
        for j in range(r):
            Q[i, j] = row[abs(i - j)]
    a = [mp.exp(-sg * (k - mp.pi / 2)) for k in ke]
    b = mp.matrix([mp.fsum(x * mp.expj(k * (i - mp.mpf(3 * r - 1) / 2)) for x, k in zip(a, ke)) / mp.sqrt(N * mp.fsum(x * x for x in a)) for i in range(r)])
    x = mp.lu_solve(Q, b)
    fl.append((r, float(mp.sqrt(1 - mp.re(mp.fsum(mp.conj(b[i]) * x[i] for i in range(r))))), float(mp.sqrt(mp.fsum(abs(v) ** 2 for v in x)))))
    print(f"     r = {r:2d}: error left {fl[-1][1]:.4f}, at norm {fl[-1][2]:.1e}")
h = view(1, .5, .5)
st = [-(np.log(fl[i + 1][1]) - np.log(fl[i][1])) / (fl[i + 1][0] - fl[i][0]) for i in range(3)]
check("The part left out falls exponentially with the number of places, at a norm that grows exponentially", max(st) / min(st) < 1.1, "ln per place " + ", ".join(f"{v:.4f}" for v in st) + f" = {st[-1] / h:.2f} h")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
