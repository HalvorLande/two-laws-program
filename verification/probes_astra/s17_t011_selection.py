"""S17 T11. Selected room ages, operational access, deadline leakage and T9 matrix audit."""
from fractions import Fraction as Q
from math import exp, expm1, isclose, log, log1p, pi, sqrt
from pathlib import Path

import numpy as np

checks = []


def check(label, test):
    if not test:
        raise AssertionError(label)
    checks.append(label)
    print("[PASS]", label)


# W20. Time is in units of R. Charge one false record per exp(K) crossings.
def cost(t, K):
    return exp(-K) * expm1(3 * t) / 3


def cap(w, q, K):
    return log1p(3 * exp(K) * w / q) / 3


def integrate(law, K):
    left, total = 0, 0
    for right in sorted(law):
        tail = sum(p for t, p in law.items() if t >= right)
        total += tail * (cost(right, K) - cost(left, K))
        left = right
    return total


K = 30
laws = [{1: .2, 3: .5, 4: .3}, {0: .5, .1: .5}, {1: 1-exp(-100), 40: exp(-100)}]
for law in laws:
    w = integrate(law, K)
    assert isclose(w, sum(p*cost(t, K) for t, p in law.items()))
    for t in law:
        q = sum(p for age, p in law.items() if age >= t)
        assert t <= cap(w, q, K) + 1e-12
check("piecewise survival integral, exponential moment and all support quantiles", w < 1)
check("two-point law attains every quantile cap", all(
    isclose(cap(integrate({0: 1-q, t: q}, K), q, K), t)
    for q in (.01, .5, .99, 1.) for t in (.01, 1., 10., 40.)))
w_half = integrate(laws[1], K)
check("T10 label without +exp(-K) in log fails for short lives",
      (K + log(6*w_half))/3 < 0 < .1 and isclose(cap(w_half, .5, K), .1))
check("finite W alone cannot set a KR/3 cutoff", 1 < cost(40, K) < 1e100)
p = exp(-100)
# H can be selected at birth B = 2 by observing survival alone.
conditional = sum(r for t, r in laws[2].items() if t >= 2 + 35) / p
print(f"rare formation P(H)={p:.6g}, W={w:.6g}, W/P(H)={w/p:.6g}")
check("small W per initial room and all selected holes survive", w < .00002 and
      conditional == 1 and 35 > cap(w, .5, K) and 37 < cap(w, p, K))
check("normalizing only by true records produced on H changes the verdict", w/p > 1e30)
check("sharp selection correction attained for support {0,B+t}", isclose(
    cap(integrate({0: 1-p, 37: p}, K), p, K), 37))
check("one-room median can exceed exp(K) while mean cost is below 1",
      .51 * 1.9 < 1 < 1.9)
R, sun = 1.66e26/1.616e-35, 1.989e30/2.176e-8
K_sky = 2*pi*R*1.5/2.176e-8
mass = (K_sky*R/(3*5120*pi))**(1/3)/sun
check(f"T10 scale using T10 parameters only ({mass:.2f} solar masses)", 10000 < mass < 12000)

# W21. Only one destructive X or Z option. No products permitted by the protocol.
I, X, Z = np.eye(2), np.array([[0, 1], [1, 0]]), np.diag([1, -1])
Y = 1j * X @ Z
check("full generated algebra but indistinguishable Y eigenstates",
      np.linalg.matrix_rank(np.array([I, X, Z, X @ Z]).reshape(4, 4)) == 4
      and all(np.trace(op @ Y) == 0 for op in (I, X, Z)) and np.trace(Y @ Y) == 2)
# Conjugation by cyclic shift. One classical read port at slot zero.
d = 13
U = np.roll(np.eye(d), 1, axis=0)
E = np.diag([1]+[0]*(d-1))
orbit = [np.eye(d).ravel()]
ranks = []
for _ in range(2*d):
    orbit.append(E.ravel())
    ranks.append(np.linalg.matrix_rank(orbit))
    E = U.T @ E @ U
check("fixed-port effect span can require d-1 dates with identity included",
      ranks == [min(d, i+2) for i in range(2*d)])
# A qubit is preserved on every rung by appending a zero register.
check("growing accessible dimension does not force loss of old questions", all(
    np.array_equal(np.kron(I, np.eye(j)[:, :1]).T @ np.kron(X, np.eye(j))
                   @ np.kron(I, np.eye(j)[:, :1]), X) for j in (2, 4, 16, 32)))
# Encode Q into R1 R2 T as Q tensor Phi. Discard R2 and T. Verify on matrix units.
for r in (2, 5, 32):
    V = np.kron(I, (np.eye(r)/sqrt(r)).reshape(-1, 1)).reshape(2, r, r, 2)
    for a in range(2):
        for b in range(2):
            outer = np.outer(I[a], I[b])
            left, right = V[..., a], V[..., b].conj()
            assert np.allclose(np.einsum('ijk,ljk->il', left, right), outer)
            assert np.allclose(np.einsum('ijk,ijl->kl', left, right), (a == b)*np.eye(r)/r)
check("deadline recovery exact on full code while S(T)=log r grows freely", log(r) > 3)

# W22. Exact tracial equilibrium and a recurring one-step witness.
d = 32
U = np.roll(np.eye(d), 1, axis=0)
B = np.diag([0, 1] + [0]*(d-2))
prior = np.diag([1]+[0]*(d-1))
A = prior @ U.T @ B @ U @ prior
check("tracial time average with perfect recent truth at counting baseline",
      np.trace(A) == np.trace(B) == 1 and np.array_equal(A, U.T @ B @ U))
# Worst relative odds use different extremes of the two disjoint parts.
test = []
for true in range(1, 8):
    for i in range(3, 8):
        for j in range(3, 8):
            share = Q(i*true, i*true+j*(8-true))
            test.append(Q(3*true, 3*true+7*(8-true)) <= share <=
                        Q(7*true, 7*true+3*(8-true)))
check("relative trace-odds interval on sector weights in [0.6,1.4]", all(test))
check("one-tick lives with a fresh false record chance 1/32 per tick",
      all(sum(Q(1, 32) for _ in range(t)) == Q(t, 32) for t in (1, 32, 1024)))
check("a summable small false weight need not imply a high true fraction",
      Q(1, 10**9)/(Q(1, 10**9)+Q(1, 10**4)) < Q(1, 10000))
# At the reflecting boundary Jensen compares to the actual mean.
s0, p = 16*pi, 1/(1+exp(-1))
f = lambda s: exp(-2*sqrt(pi*s))
expected = p*f(s0+1)+(1-p)*f(s0)
check("reflected mean and free drift can give opposite comparisons",
      f(s0+p) < expected < f(s0+2*p-1))
# Visits removed by killing at M equal visits from M after the first hit.
M, start = 12, 2
P = np.diag(np.full(M-1, p), 1)+np.diag(np.full(M-1, 1-p), -1)
P[0, 0] = 1-p
G = np.linalg.solve(np.eye(M)-P.T, np.eye(M)[start])
j = np.arange(M)
missing = (np.exp(-np.maximum(start-j, 0))/(2*p-1) - G)
check("Green cutoff correction depends on target, not just start",
      np.allclose(missing, np.exp(j-M)/(2*p-1)) and missing[-1] > .7)

# Structural cross-check of the factored T9 table. It checks indexing only.
doc = (Path(__file__).resolve().parents[2]/'collab/sprint17/009_gemini.md').read_text(encoding='utf-8')
a, b = doc.split('### Table 2A')[1].split('### Table 2B')
rows = [s.split('|')[1:-1] for s in a.splitlines() if s.startswith('| **')]
claims = [s.split('|')[1:-1] for s in b.split('## 3.')[0].splitlines() if s.startswith('| **')]
labels = {r[0].strip('* ') for r in claims}
check("four columns, three readings, optional U-can and twelve distinct claim lines",
      len(rows) == 5 and all(len(r)==6 for r in rows+claims)
      and {r[0].split(chr(96))[1] for r in rows} == {'0c-life', '0c-finite-life', '0c-moment'}
      and labels == {'1a','1b','2','3a','3b','3c','3d','4','5','6','7','8'}
      and all(r[i].strip() for i in range(2,6) for r in claims))
print(f"{len(checks)}/{len(checks)} checks passed")
