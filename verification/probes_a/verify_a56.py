"""A56. Exhaustive finite checks, proof constants and synthetic data only."""
from fractions import Fraction as F
from itertools import permutations, product
from math import exp, floor, log, sqrt
from pathlib import Path
import runpy

import numpy as np


def geometry():
    eye = np.eye(4, dtype=int)
    group = [r for p in permutations(range(4)) for s in product((-1, 1), repeat=4)
             if round(np.linalg.det(r := eye[list(p)] * s)) == 1]
    assert len(group) == 192
    verts = np.vstack((2*eye, -2*eye, list(product((-1, 1), repeat=4))))
    idx = {tuple(x): i for i, x in enumerate(verts)}
    action = np.array([[idx[tuple(r @ x)] for x in verts] for r in group])
    anti = [idx[tuple(-x)] for x in verts]

    def defect(k, perm=action):
        return np.abs(k[perm[:, :, None], perm[:, None, :]] - k).max()

    for basis in ([0, 1, 2, 3], *[[i for i in range(8, 24)
                                  if verts[i, 0] == 1 and verts[i].prod() == sign]
                                 for sign in (-1, 1)]):
        assert np.array_equal(verts[basis] @ verts[basis].T, 4*eye)
        for i in basis:
            assert set(basis) <= set(action[:, i])
            for j in basis:
                if i != j:
                    assert np.any((action[:, i] == i) & (action[:, j] == anti[j]))
    for i in range(8, 24):
        points = {j if u == 1 else j+4 for j, u in enumerate(verts[i])}
        stab = action[action[:, i] == i]
        assert len(stab) == 12
        assert all(set(stab[:, j]) == points for j in points)

    c = (2*sqrt(7)-4)/3
    a = np.diag([1, 1-c, 1-c, 1-c]) - (1-eye)*c/2
    assert np.allclose(a @ [1.5*c, 1, 1, 1], 0)
    assert np.linalg.eigvalsh(a).min() > -1e-12
    assert abs(8*c + 3*c*c - 4) < 1e-12
    for t in (0, .01, c/2):
        f = np.vstack((eye, -eye, t*verts[8:, :1]*eye[0]))
        k = f @ a @ f.T
        assert np.linalg.matrix_rank(k) == 3 and np.allclose(k[anti], -k)
        assert np.allclose(k[:, anti], -k) and abs(defect(k)-c) < 1e-12
        assert abs(k.diagonal().min()-t*t) < 1e-12
    for j in range(9):
        k = verts[:8] @ (eye-j*np.ones((4,4))/32) @ verts[:8].T/4
        e = defect(k, action[:, :8])
        leak = (8-j)/32
        assert 2*k.diagonal().min() == 3*e + 8*leak
        assert np.max(abs(k[:4, :4] - (eye-.25))) == leak
    q = F(3, 4)
    t = q/(2+q)
    assert 1/(4*t) == F(11, 12)
    residual = 3*q*q-F(4, 3)
    lower = 1+(1-4*(1-F(11, 12)))/3
    assert residual == F(17, 48) and lower > q*q and residual < (lower-q*q)**2
    print(f"24-cell: 192 actions, 3 bases, 16 stabilizers, c={c:.10f}, floor obstruction >3/4")

    # Independent multiplication table, including all six B57 3D models.
    other = Path(__file__).resolve().parents[1]/"probes_b"
    b = runpy.run_path(str(other/"gap4_approx_covariance_kernel_leakage_and_routing_probe.py"))
    models = b["build_six_3d_irreps_of_b4_plus"](group)
    ix = {r.tobytes(): i for i, r in enumerate(group)}
    mul = np.array([[ix[(r @ s).tobytes()] for s in group] for r in group])
    assert len(models) == 6
    for vals in models.values():
        w = np.array(vals)
        assert np.allclose(w[:, None] @ w[None, :], w[mul], atol=1e-12, rtol=0)
        assert np.allclose(w[ix[(-eye).tobytes()]], np.eye(3), atol=1e-12, rtol=0)
    print("B57: 6 x 36,864 multiplication checks and 6 central inversions")


def wallets():
    def score(row):
        a, b, c, d = row
        return F(a-b-c+d, 2)
    rows = list(product((0, 1), repeat=4))
    assert set(map(score, rows)) == {F(j, 2) for j in range(-2, 3)}
    for a, b, da, db in product(map(score, rows), repeat=4):
        assert (a-b)-(a-da)+(b-db) == da-db
    alpha, delta, m = .01, .05, .15
    gap = 1 - 2*m - 4*delta
    # n where k*r(n) first falls strictly below g.
    def count(g, k, accounts):
        eta = 2*g/k
        def radius(n):
            return eta/4 + log(accounts/alpha)/(eta*n)
        n = floor(k*k*log(accounts/alpha)/(g*g))+1
        assert k*radius(n) < g <= k*radius(n-1)
        for j in range(101):
            p = j/100
            for h in (eta/2, -eta/2):
                assert ((1-p)*exp(-p*h)+p*exp((1-p)*h))*exp(-h*h/8) <= 1+1e-14
        return n
    assert count(gap, 1, 1) == 19
    assert count(gap, 3, 5) == 224
    assert count(1-4*delta, 6, 5) == 350
    yes, no, neutral = (1,0,0,1), (0,1,1,0), (0,0,0,0)
    assert score(yes)-score(neutral) == 1
    assert score(yes)-score(no) == 2 and max(abs(score(r)) for r in (yes,no)) == 1
    print("Wallet: 65536 binary blocks, 19/224/350 blocks under distinct designs")


def modes():
    # h=1/(2N), dt=h/2. Discrete tangential eigenvalues multiplied by dt^2.
    def orbit(mu, steps):
        x, y = 1, 1
        for _ in range(steps):
            x, y = y, (2-mu)*y-x
        return y
    for n in (1, 2, 4, 8, 16, 32, 64, 128):
        j = 4*n-1
        assert orbit(-1, j) >= 2**j and abs(orbit(1, j)) <= 1
        assert orbit(0, j) == 1
    # Full periodic stencils with all spectator coordinates constant.
    # First index x, second index s. Zero s-dependence hides its sign.
    def lap(a, axis):
        return np.roll(a, 1, axis)+np.roll(a, -1, axis)-2*a
    for n in (1, 2, 4, 8):
        x, s = np.indices((2*n, 2*n))
        for sign, field, mu in ((1, (-1)**x, 1), (-1, (-1)**x, 1),
                                (-1, (-1)**s, -1), (-1, (-1)**(x+s), 0)):
            prev = curr = field.astype(np.int64)
            for j in range(1, 4*n):
                update = lap(curr, 0)+sign*lap(curr, 1)
                assert (update % 4 == 0).all()
                prev, curr = curr, 2*curr-prev+update//4
                assert np.array_equal(curr, field*orbit(mu, j))
    assert [orbit(1, j) for j in range(6)] == [1,0,-1,-1,0,1]
    print("Nyquist: N=128, t=1 amplitude bits", orbit(-1, 511).bit_length())


if __name__ == "__main__":
    geometry()
    wallets()
    modes()
