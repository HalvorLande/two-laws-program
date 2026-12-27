"""Sprint 19, turn 1 (Opus). C3: the theorem "Links with few ways" of Physics III, line by line, in rooms made at random and on one loop.

Printed:  p_n <= v/(w(n) - w(m) - v) p_(n-s).
Sharper:  p_n <= v/(E_n - E) p_(n-s),  E_n = lowest energy with the link held at level n or more.   No m, nothing estimated. (Same first line of proof, read once more.)

Part 1  Both, in random rooms where the rest depends on the level in any way.
Part 2  What sawing off costs: E' - E <= sum over links of v a_M a_(M+1) / (1 - lost odds).  Second order in the tails, linear in the number of links.
Part 3  Weak force: where the bound starts to say something, and where the state really ends.
Part 4  Terms that change a level by any number of steps, with shrinking strength (as overlap rules have). The printed theorem is silent. The tail is no longer factorial.
Part 5  A link with finitely many ways has no U that is both unitary and a true raising by one.

Run:  python -B -X utf8 -W error s19_t001_few_ways_audit.py
"""
import math

import numpy as np
from scipy.linalg import eigh_tridiagonal

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


rng = np.random.default_rng(19)
print("--- 1. The inequality")


def room(top, R, g2, v, s, shift, diag):
    """one link (levels -top..top) and a rest with R ways whose rule depends on the level; touching terms of size v change the level by at most s"""
    k = np.arange(-top, top + 1)
    n, d = len(k), len(k) * R
    A, V = np.zeros((d, d), complex), np.zeros((d, d), complex)
    lows = []
    for i in range(n):
        X = rng.normal(size=(R, R)) + 1j * rng.normal(size=(R, R))
        X = (X + X.conj().T) / 2 + shift * abs(k[i] - 3) * np.eye(R)               # the rest likes level 3 if shift > 0
        A[i * R:i * R + R, i * R:i * R + R] = X
        lows.append(np.linalg.eigvalsh(X)[0])
        for j in range(i + (not diag), min(n, i + s + 1)):
            Y = rng.normal(size=(R, R)) + 1j * rng.normal(size=(R, R))
            V[i * R:i * R + R, j * R:j * R + R] += Y
    V = V + V.conj().T
    V *= v / np.linalg.norm(V, 2)
    lev = np.repeat(k, R)
    return A, V, lev, g2 / 2 * lev ** 2., k[int(np.argmin(lows))]


worst, worst_sharp, worst_nodiag, used, stronger = 0., 0., 0., 0, 0
for trial in range(160):
    s, diag = 1 + trial % 2, trial % 4 < 2
    A, V, lev, w, m = room(9, 5, rng.uniform(.2, 1.5), rng.uniform(.3, 4), s, rng.uniform(0, 1.5), diag)
    H = A + np.diag(w) + V
    e, u = np.linalg.eigh(H)
    v, psi, W = np.linalg.norm(V, 2), u[:, 0], lambda n: w[abs(lev) == abs(n)][0]
    p = [np.linalg.norm(psi[abs(lev) >= n]) for n in range(10)]
    for n in range(s, 10):
        if p[n] < 1e-13:
            continue
        far = abs(lev) >= n
        En = np.linalg.eigvalsh(H[np.ix_(far, far)])[0]
        worst_sharp = max(worst_sharp, p[n] * (En - e[0]) / (v * p[n - s]))
        if W(n) - W(m) - v > 0:
            used += 1
            worst = max(worst, p[n] * (W(n) - W(m) - v) / (v * p[n - s]))
        if not diag and W(n) > W(m):
            worst_nodiag = max(worst_nodiag, p[n] * (W(n) - W(m)) / (v * p[n - s]))
check("The printed inequality holds, also where the rest likes level 3 (m up to 3)", worst <= 1 + 1e-9 and used > 300, f"{used} cases, largest left/right {worst:.2f}")
check("The sharper form holds at every level, with no m in it", worst_sharp <= 1 + 1e-9, f"largest left/right {worst_sharp:.2f}")
check("If no touching term leaves the level as it is, the -v in the printed denominator can go", worst_nodiag <= 1 + 1e-9, f"largest left/right {worst_nodiag:.2f}")

print("--- 2. The price of sawing off")
bad, ratio = 0., []
for trial in range(120):
    A, V, lev, w, m = room(9, 5, rng.uniform(.3, 1.5), rng.uniform(.3, 3), 1, rng.uniform(0, 1), True)
    H = A + np.diag(w) + V
    e, u = np.linalg.eigh(H)
    psi, v = u[:, 0], np.linalg.norm(V, 2)
    for M in range(2, 8):
        keep = abs(lev) <= M
        e1, u1 = np.linalg.eigh(H[np.ix_(keep, keep)])
        a, b, lost = np.linalg.norm(psi[abs(lev) == M]), np.linalg.norm(psi[abs(lev) == M + 1]), np.linalg.norm(psi[abs(lev) > M]) ** 2
        eps, bound = e1[0] - e[0], v * a * b / (1 - lost)
        if bound < 1e-11:
            continue
        bad = max(bad, eps / bound, (1 - abs(np.vdot(u1[:, 0], psi[keep])) ** 2) * (e[1] - e[0]) / max(eps, 1e-13), -eps)
        ratio.append(eps / bound)
check("E' - E <= v a_M a_(M+1)/(1 - lost), and odds that differ <= (E' - E)/gap", bad <= 1 + 1e-3, f"{len(ratio)} cases, largest left/right {bad:.3f}")

print("--- 3. One closed loop at weak force (a force like electricity, 4 links with one common level)")
rows = []
for g2 in (1., .25, 1 / 16, 1 / 64, 1 / 256):
    n = np.arange(-1200, 1201)
    H = (2 * g2 * n ** 2., np.full(len(n) - 1, -1 / (2 * g2)))                       # 4 links g2/2 n^2, and -(1/g2) cos of the angle
    e, u = eigh_tridiagonal(*H, select="i", select_range=(0, 1))
    psi, v = u[:, 0], 1 / g2
    need = next(M for M in range(1, 1200) if np.linalg.norm(psi[abs(n) > M]) < 1e-6)
    start = next(k for k in range(1, 1200) if 2 * g2 * k * k > 2 * v)
    logp, k = 0., start
    while logp > math.log(1e-6):
        logp += math.log(v / (2 * g2 * k * k - v)); k += 1
    rows.append((g2, need, start, k, np.sqrt((psi ** 2 * n ** 2).sum())))
rows = np.array(rows)
pw = lambda c: np.polyfit(np.log(rows[1:, 0]), np.log(rows[1:, c]), 1)[0]
check("The state ends at about 1/g. The theorem starts to speak only at about 1/g^2", abs(pw(1) + .5) < .06 and abs(pw(2) + 1) < .06, f"powers of g^2: needed {pw(1):.2f}, start of the bound {pw(2):.2f}")
print("     g^2, top level needed for 1e-6, first level where the bound helps, top level it asks for, spread of the level")
for r in rows:
    print(f"     {r[0]:.4f}   {r[1]:4.0f}   {r[2]:4.0f}   {r[3]:4.0f}   {r[4]:.2f}")

print("--- 4. Terms with any number of steps")
n = np.arange(-60, 61)
got = {}
for mu in (np.inf, 2., 1.):
    d = abs(n[:, None] - n[None, :])
    V = np.where(d == 1, 1., 0.) if mu == np.inf else np.where(d > 0, np.exp(-mu * (d - 1.)), 0.)
    H = np.diag(n ** 2 / 2.) + V
    e, u = np.linalg.eigh(H)
    got[mu] = abs(u[60:, 0])
    if mu < np.inf:                                                                # p_n <= sum_k 2 v_k p_(n-k)/(w(n) - v): iterate the bound from p = 1
        v = np.linalg.norm(V, 2)
        p = np.array([np.linalg.norm(u[abs(n) >= k, 0]) for k in range(26)])
        ok = all(p[k] <= (sum(2 * math.exp(-mu * (j - 1)) * p[k - j] for j in range(1, k + 1)) + 2 * math.exp(-mu * k) / (1 - math.exp(-mu))) / (k * k / 2 - v) + 1e-14 for k in range(1, 26) if k * k / 2 > v)
        got[mu, "ok"] = ok
slope = {mu: -math.log(got[mu][12] * 144 / (got[mu][11] * 121)) for mu in (2., 1.)}
check("With strength e^(-mu k) for k steps the tail is e^(-mu n)/n^2: it follows the rule's own reach", all(abs(slope[mu] - mu) < .15 for mu in slope), ", ".join(f"mu {mu:.0f}: measured {slope[mu]:.2f}" for mu in slope))
check("Far out that wins over the one-step rule, close in it need not", got[1.][10] > 1e3 * got[np.inf][10] and got[2.][10] > got[np.inf][10] and got[2.][6] < got[np.inf][6], "; ".join(f"level {j}: {got[np.inf][j]:.0e} one step, {got[2.][j]:.0e} mu 2, {got[1.][j]:.0e} mu 1" for j in (6, 10)))
check("A form of the theorem with a sum over steps covers this", got[2., "ok"] and got[1., "ok"])

print("--- 5. Unitary and raising, not both")
M = 4
k = np.arange(-M, M + 1)
saw, clock = np.eye(2 * M + 1, k=-1), np.roll(np.eye(2 * M + 1), 1, 0)
E = np.diag(k).astype(float)
check("Sawn-off link: [E, U] = U exactly, but U U+ misses one way. Clock link: U unitary, but Gauss only up to whole turns of 2M+1",
      np.allclose(E @ saw - saw @ E, saw) and abs(np.trace(np.eye(2 * M + 1) - saw @ saw.T) - 1) < 1e-14 and np.allclose(clock @ clock.T, np.eye(2 * M + 1)) and np.linalg.norm(E @ clock - clock @ E - clock, 2) == 2 * M + 1)
# proof for every finite D: U+ E U = E + 1 has different traces on both sides if U is unitary
bulk = np.linalg.norm((saw @ saw.T - saw.T @ saw)[1:-1, 1:-1]); edge = np.linalg.norm(saw @ saw.T - saw.T @ saw, 2)
check("So U and U+ stop commuting, in the two outermost levels alone. A charge written with U's is then kept only up to the tail", bulk == 0 and edge == 1)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
