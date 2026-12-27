"""Exact distance witnesses and a robust obstruction for additive integer sites."""
from fractions import Fraction as F
from math import comb, prod
from itertools import combinations
import numpy as np

checks = []


def check(label, test):
    if not test:
        raise AssertionError(label)
    checks.append(label)
    print("[PASS]", label)


norm = np.linalg.norm
pi = np.pi
adj = lambda A: A.conj().T


def witness(d, k, q):
    # The two logical states are superpositions on alternate Dicke weights.
    w = [(i // 2) * k + (i % 2) * q for i in range(d + 1)]
    n = w[-1]
    assert n == k*(d//2) + d%2*q and d <= q <= k//2
    b = [F(1, prod(abs(x-y) for y in w if y != x)) for x in w]
    p = [v / sum(b[::2]) for v in b]
    assert sum(p[1::2]) == 1 and min(np.diff(w)) >= d
    for t in range(d+1):
        # Signed diagonal difference on t qubits. Cross terms vanish for t<d.
        dp = [sum((-1)**i*p[i]*comb(x,a)*comb(n-x,t-a) for i,x in enumerate(w))
              / comb(n,t) for a in range(t+1)]
        assert any(dp) == (t == d)
    return n, w, p


def full(d):
    n, w, p = witness(d, 2*d+1, d)
    states = np.zeros((2, 2**n))
    for j in range(2**n):
        x = j.bit_count()
        if x in w:
            i = w.index(x)
            states[i%2,j] = np.sqrt(float(p[i]/comb(n,x)))
    for t in range(d):
        for region in combinations(range(n),t):
            perm = list(region) + [i for i in range(n) if i not in region]
            a,b = (v.reshape((2,)*n).transpose(perm).reshape(2**t,-1) for v in states)
            if norm(a@b.T) + norm(a@a.T-b@b.T) > 1e-12:
                return False
    return True


def margin_tests(d):
    cases = 0
    for k in range(2,14):
        for q in range(1,k//2+1):
            for n in range(1,k*(d//2)+d%2*q):
                for a in range(k):
                    nodes = [x for x in range(n+1) if (x-a)%k in (0,q)]
                    if not any((x-a)%k == 0 for x in nodes) or not any(
                            (x-a)%k == q for x in nodes):
                        continue
                    roots = [x+y-n for x,y in zip(nodes,nodes[1:])]
                    # X=(2x-n)/n, roots stored in units 1/n.
                    assert len(roots) < d
                    den = prod(n+abs(r) for r in roots)
                    vals = [prod(2*x-n-r for r in roots) for x in nodes]
                    assert all(v*w < 0 for v,w in zip(vals,vals[1:]))
                    assert min(map(abs,vals))*(2*n)**len(roots) >= den*q**len(roots)
                    assert max(map(abs,vals)) <= den
                    cases += 1
    return cases


if __name__ == "__main__":
    for d in range(1,11):
        for k,q in [(2*d+1,d),(2*d,d),(3*d+7,d+1)]:
            witness(d,k,q)
        check(f"exact hypergeometric distance {d}, three saturators", True)
    for d in (2,3):
        check(f"all erasure sets and coherences d={d}", full(d))
    for d in range(2,7):
        count = margin_tests(d)
        check(f"separator for d={d} in {count} subthreshold intervals", count>0)
    print(f"{len(checks)}/{len(checks)} checks passed")
