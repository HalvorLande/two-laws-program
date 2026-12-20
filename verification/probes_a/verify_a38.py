"""A38 exact controls. Run with Python 3 and assertions enabled."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt


def classical():
    # Transporting a product law through a permutation preserves its multiset.
    p = Q(1, 3)
    tested = 0
    for ancillary in [(1, 0), (Q(1, 2), Q(1, 2)), (Q(1, 3), Q(2, 3))]:
        cells = [sector * a for sector in (p, 1 - p) for a in ancillary]
        for v in permutations(cells):
            assert len(set(q for q in v if q)) > 1
            tested += 1
    # A classical transitive *menu* with different fibre sizes is possible.
    coarse = "ABB"
    orbit = {(0 + h) % 3 for h in range(3)}
    assert orbit == set(range(3))
    solutions = [v for v in product(range(4), repeat=3)
                 if sum(v) == 3 and all(v[i] == v[(i + 1) % 3] for i in range(3))]
    assert solutions == [(1, 1, 1)]
    assert Q(sum(solutions[0][i] for i in orbit if coarse[i] == "A"), 3) == p
    # A swap with a uniform ancilla makes the displayed coordinate uniform.
    out = {(a, b): w * Q(1, 2) for b, w in enumerate([p, 1-p]) for a in range(2)}
    assert sum(w for (a, b), w in out.items() if not a) == Q(1, 2)
    assert sum(w for (a, b), w in out.items() if not b) == p
    print("Classical product relabelings:", tested, "obstructions. Three-cycle coarse price 1/3.")


def irrational():
    # x = sqrt(2)-1. Exact interval tests via integer squaring, no rounding.
    for j in range(1, 97):
        n = 2**j
        k = isqrt(2*n*n) - n
        assert (k+n)**2 < 2*n*n < (k+n+1)**2
        assert k + (n-k-1) == n-1
        # Coefficients (a,b) stand for a+b*sqrt(2).
        u = (Q(-1)-Q(k,n), 1)
        v = (Q(k+1,n)+1, -1)
        assert tuple(a+b for a,b in zip(u,v)) == (Q(1,n), 0)
        assert (Q(k,n)+u[0], u[1]) == (-1, 1)
        assert (Q(n-k-1,n)+v[0], v[1]) == (2, -1)
        assert Q(k+1,n) - Q(k,n) == Q(1,n)
        if j == 8:
            assert k == 106 and Q(k+1,n) < Q(21,50)
    print("Residual brackets for sqrt(2)-1 through depth 96. Quote 21/50 excluded by depth 8.")


def robust():
    # A nonzero error can attain the factor 3 for all grids at the dark port.
    eps = Q(1, 60)
    c = 3*eps
    def quote(x):
        return c + (1-2*c)*x

    worst = Q(0)
    for n in range(1, 33):
        for i in range(n+1):
            x = Q(i, n)
            assert quote(x) + quote(1-x) == 1
            for j in range(n-i+1):
                vec = [x, Q(j,n), Q(n-i-j,n)]
                q = [quote(t)-eps for t in vec]
                assert min(q) >= 0 and sum(q) == 1
                assert all(abs(a-quote(t)) <= eps for a,t in zip(q,vec))
            r = abs(quote(x)-x)
            y = 2*min(x,1-x)
            assert 2*r <= 3*eps + abs(quote(y)-y)
            worst = max(worst, r)
    assert worst == 3*eps
    # Exhaust small complement-symmetric rational quote grids using just the
    # necessary bound on |sum P-1|. No positivity of adjusted triples needed.
    tested = 0
    for a, b, c1 in product(range(9), repeat=3):
        P = [a,b,c1,4,8-c1,8-b,8-a]
        D = max(abs(P[i]+P[j]+P[6-i-j]-8) for i in range(7) for j in range(7-i))
        assert all(abs(6*P[i]-8*i) <= 6*D for i in range(7))
        tested += 1
    print("Three-port bound sharp at 3 epsilon. Exhausted", tested, "quote grids.")


def settlement():
    # Same event quoted twice vs two separately settling binary events.
    spread = Q(1, 3) - Q(1, 4)
    assert {spread + x - x for x in (0, 1)} == {Q(1, 12)}
    weights = {(x,y): (Q(1,3) if x else Q(2,3)) * (Q(1,4) if y else Q(3,4))
               for x,y in product(range(2), repeat=2)}
    assert min(weights.values()) > 0 and sum(weights.values()) == 1
    assert sum(x*w for (x,y),w in weights.items()) == Q(1,3)
    assert sum(y*w for (x,y),w in weights.items()) == Q(1,4)
    assert min(spread+y-x for x,y in weights) == -Q(11,12)
    # Hidden context-dependent quotes are coherent if the second quote is
    # observable only after the context. All portfolios below have mean zero.
    first = Q(1,3)
    later = [Q(1,4), Q(5,12)]
    assert sum(later)/2 == first
    for h,u,v in product(range(-2,3), repeat=3):
        gains = [h*(x-first) + (u,v)[j]*(x-later[j]) for j in range(2) for x in (0,1)]
        assert min(gains) <= 0
    print("Same-ticket profit 1/12. Separate settlements admit loss 11/12. Hidden quotes coherent.")


def opportunity():
    # Transitive tickets on every round still allow one increasingly rare service.
    H, survival = Q(0), Q(1)
    for t in range(80):
        N = 1 << (t+2)
        H += Q(1,N)
        survival *= Q(N-1,N)
        assert survival >= 1-H > Q(1,2)
    assert 1/survival < 2
    # Fine-ticket challengers see the entire output. The guard excludes
    # ticket 0 and minimizes a shared portfolio over the remaining leaves.
    accounts = [Q(1)] * 4
    survival = Q(1)
    prev = 1
    for t in range(9):
        n = 1 << (t+2)
        survival *= Q(n-1,n)
        rows = [[Q(n, n-1) if i else Q(0) for i in range(n)],
                [Q(2*(i+1),n+1) for i in range(n)],
                [Q(2*(n-i),n+1) for i in range(n)],
                [Q(n) if i == prev else Q(0) for i in range(n)]]
        assert all(sum(row) == n and min(row) >= 0 for row in rows)
        values = [sum(c*m for c,m in zip(accounts,col)) for col in zip(*rows)]
        picked = min(range(1,n), key=values.__getitem__)
        assert values[picked]*(n-1) <= sum(accounts)*n
        accounts = [c*row[picked] for c,row in zip(accounts,rows)]
        assert sum(accounts)*survival <= 4
        prev = picked
    assert all(max(0, 5+d-8) == loss for d,loss in [(3,0),(4,1)])
    # A linear cost can absorb the entire spread forever, a fixed fee cannot.
    spread = Q(1,12)
    assert 12*spread-1 == 0 < 13*spread-1
    assert all(n*spread-n*Q(1,10) <= 0 for n in range(1,129))
    print("Transitive growing service menus: 80 all-miss prefixes below capital 2. Fee threshold 13.")


def finite_grid():
    # One extra success in a long even cycle evades every one of B39's 20 stakes.
    n = 16384
    def mult(m, sign):
        e = Q(sign, 2**(m+1))
        return (1+e)**(n//2+1) * (1-e)**(n//2-1)
    assert all(mult(m,s) < 1 for m in range(1,11) for s in (-1,1))
    assert mult(13,1) > 1
    print("8193/16384 slips through m=1..10. Positive stake 2^-13 wins.")


if __name__ == "__main__":
    classical()
    irrational()
    robust()
    settlement()
    opportunity()
    finite_grid()
