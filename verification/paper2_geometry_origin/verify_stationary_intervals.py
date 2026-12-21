"""Independent finite stationary entropy enclosures for Stream B report 006.

NumPy proposes solutions. Integer and Fraction checks enclose the minima
without trusting optimizer termination, SVD rank decisions or floating logs.
Only M=2, reach 2, full observation, conditional resampling, TV=1/100.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod

import numpy as np


def system(shape):
    # Two indistinguishable units. Each occupied site can transfer one unit
    # to each neighbour. No extra multiplicity for a doubly occupied site.
    sites = list(product(*(range(x) for x in shape)))
    n = len(sites)
    near = [[j for j, y in enumerate(sites)
             if sum(abs(a-b) for a, b in zip(x, y)) == 1] for x in sites]
    h = 1 + 9*(sum(map(len, near))//2)
    states = list(combinations_with_replacement(range(n), 2))
    index = {w: i for i, w in enumerate(states)}
    size = len(states)
    lap = np.zeros((size, size), dtype=int)
    outside = {}
    for i, w in enumerate(states):
        key = tuple(j for j in w if max(sites[j]) >= 2)
        outside.setdefault(key, []).append(i)
        for a in set(w):
            for b in near[a]:
                j = index[tuple(sorted((sum(w)-a, b)))]
                lap[i, i] += 1
                lap[i, j] -= 1
    assert np.array_equal(lap, lap.T) and (lap.sum(axis=1) == 0).all()
    K = h*np.eye(size, dtype=int)-lap
    assert (K >= 0).all()
    x = np.array([w.count(0) for w in states])
    rows = [np.ones(size, dtype=int), x, (x == 2).astype(int)]
    # Exterior rows sum to zero, so discard just the last one.
    rows += [lap[group].sum(axis=0) for group in list(outside.values())[:-1]]
    return h, K, np.array(rows), x


def proposals(h, K, A, x, target):
    # All adjacent transfers involving site 0 remain inside the controller.
    # A law depending only on x_0 therefore starts feasible.
    p2 = float(target[2])
    p1 = float(target[1])-2*p2
    masses = np.array([1-p1-p2, p1, p2])
    p = (masses/np.bincount(x))[x]
    T = K/h
    R = np.linalg.pinv(A)
    Z = np.linalg.qr(A.T, mode="complete")[0][:, len(A):]
    for _ in range(16):
        q = T@p
        g = (np.log(p)-T.T@np.log(q))*h/9
        H = (np.diag(1/p)-T.T@(T/q[:, None]))*h/9
        step = Z@np.linalg.solve(Z.T@H@Z, Z.T@g)
        p -= min(1., .8/max(1.e-30, max(step/p)))*step
        if max(abs(step)) < 1.e-14:
            break
    g = (np.log(p)-T.T@np.log(T@p))*h/9
    return p, R, R.T@g


S = 10**24


def log_core(a, b):
    # For 1 <= a/b <= 2 use 2 atanh((a-b)/(a+b)).
    # 25 downward-rounded terms and tail < 2*(1/3)^51/(51*(1-1/9)).
    assert b <= a <= 2*b
    u, v = a-b, a+b
    r, s = u, v
    lo = 0
    for j in range(1, 51, 2):
        lo += (2*S*r)//(j*s)
        r, s = r*u*u, s*v*v
    assert 18*S < 8*51*3**51
    return lo, lo+26


LN2 = log_core(2, 1)


def log_range(a, b):
    assert 0 < a <= b
    k = 0
    while a < b:
        a *= 2
        k += 1
    lo, hi = log_core(a, b)
    return lo-k*LN2[1], hi-k*LN2[0]


def scaled(values, scale):
    # The returned integers themselves are the witnesses.
    return np.array([round(float(x)*scale) for x in values], dtype=object)


def enclose(h, K, A, target, witness):
    approx, inverse, prices = witness
    P, D = 2**90, 2**50
    p = scaled(approx, P)
    n, m = len(p), len(A)
    K, A = K.astype(object), A.astype(object)  # arbitrary-precision integers
    R = scaled(inverse.flat, D).reshape(n, m)
    y = scaled(prices, D)
    # Bound the error of an exactly feasible correction by a Neumann series.
    residual = A@R - D*np.eye(m, dtype=object)
    eta = int(max(abs(residual).sum(axis=1)))
    assert eta < D
    err = max(abs(F(z, P)-t) for z, t in zip(A@p, target))
    delta = F(int(max(abs(R).sum(axis=1))), D-eta)*err
    assert F(min(p), P)-delta >= F(1, 2**32) and F(max(p), P)+delta <= 1

    # Bound the exact gradient at the positive, possibly infeasible p/P.
    # Phi is homogeneous of degree one and equals its tangent dot p/P.
    def logs(a, b):
        return np.array([log_range(z, b) for z in a], dtype=object).T

    pl, pu = logs(p, P)
    ql, qu = logs(K@p, h*P)
    gl, gu = h*pl-K.T@qu, h*pu-K.T@ql
    # For any feasible law, A^T y contributes a constant and the rest
    # costs at least the smallest coordinate since total mass is one.
    floor = min(D*gl-9*S*(A.T@y))
    low = sum(t*F(z, D) for t, z in zip(target, y)) + F(floor, 9*S*D)
    # Both log arguments stay above 2^-32 throughout the correction.
    # Control the change of each log by 2^32 times the infinity error.
    norm = F(max(max(abs(gl)), max(abs(gu))), 9*S)
    high = F(gu@p, 9*S*P) + n*delta*(norm + F(2*h*2**32, 9)*delta)
    assert type(low.numerator) is int and type(high.numerator) is int
    assert 0 < low <= high and high-low < F(1, 10**7)
    return low, high


def suite(shapes):
    previous = 0
    for shape in shapes:
        h, K, A, x = system(shape)
        intervals = []
        for sign in (1, -1):
            p2 = F(1, len(x)) + F(sign, 200)
            if p2 < 0:
                continue
            target = [F(1), F(2, prod(shape)), p2] + [F(0)]*(len(A)-3)
            witness = proposals(h, K, A, x, target)
            intervals.append(enclose(h, K, A, target, witness))
        lo, hi = map(min, zip(*intervals))
        assert previous < lo
        previous = hi
        print(shape, "branches", len(intervals), "bounds in 1e-10 units:",
              lo*10**10//1, -((-hi*10**10)//1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    suite([(16,), (4, 4), (2, 2, 4), (2, 2, 2, 2)])
    suite([(24,), (4, 6), (2, 3, 4), (2, 2, 2, 3)])
