"""A metric from repeated discrimination, with single-report controls.

All finite comparisons and pullbacks are exact. Only the displayed asymptotic
Gaussian benchmark uses floating point. Python 3.10+, standard library.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import erfc, sqrt


def fisher(p, v, w):
    assert sum(p) == 1 and sum(v) == sum(w) == 0 and min(p) > 0
    return sum(x*y/a for a, x, y in zip(p, v, w, strict=True))


def tv(v):
    return sum(map(abs, v), F(0))/2


def split(v, sizes):
    return tuple(x/m for x, m in zip(v, sizes, strict=True) for _ in range(m))


def joint(p, q):
    return tuple(x*y for x, y in product(p, q))


def basis(n):
    return [tuple(F(int(i == j)-int(i == n-1)) for i in range(n)) for j in range(n-1)]


def refinements():
    count = 0
    for n in range(2, 6):
        for N in range(n, 11):
            for cuts in combinations(range(1, N), n-1):
                sizes = tuple(b-a for a, b in zip((0,)+cuts, cuts+(N,), strict=True))
                p = tuple(F(m, N) for m in sizes)
                flat = split(p, sizes)
                assert flat == (F(1, N),)*N
                for v, w in product(basis(n), repeat=2):
                    a, b = split(v, sizes), split(w, sizes)
                    assert fisher(p, v, w) == fisher(flat, a, b) == N*sum(x*y for x, y in zip(a, b))
                    assert tv(v) == tv(a)
                count += 1
    print("Uniformizing refinements on all tangent basis pairs:", count)
    # Squared one-shot total variation fails the parallelogram law.
    x, y = (1, -1, 0), (0, 1, -1)
    plus, minus = (tuple(a+s*b for a, b in zip(x, y)) for s in (1, -1))
    assert tv(plus)**2 + tv(minus)**2 == 5
    assert 2*(tv(x)**2 + tv(y)**2) == 4
    print("Single-report squared TV: parallelogram 5 versus 4.")


def binomial_weights(n, a, d):
    # The denominator is d^n. Each successive quotient is an integer.
    value = (d-a)**n
    for k in range(n+1):
        yield value
        if k < n:
            value, rem = divmod(value*(n-k)*a, (k+1)*(d-a))
            assert rem == 0


def test_error(n, p, q):
    # Optimal equal-prior error for two IID Bernoulli laws, based on the
    # sufficient count alone. No normal approximation enters the test.
    d = p.denominator*q.denominator
    left = binomial_weights(n, int(p*d), d)
    right = binomial_weights(n, int(q*d), d)
    return F(sum(min(a, b) for a, b in zip(left, right, strict=True)), 2*d**n)


def repetition():
    p = (F(1, 10),)*10
    alternatives = []
    for k, shift in ((5, F(1, 2)), (2, F(2, 5))):
        # The conditional label inside each of the two bins is uniform
        # under both laws. Thus the two-bin experiment is lossless.
        v = split((shift, -shift), (k, 10-k))
        assert fisher(p, v, v) == 1 and tv(v) == shift
        alternatives.append((F(k, 10), shift))
    print("Equal Fisher length 1. Two IID error rates and two exact-copy error rates:")
    for m in (2, 4, 8, 16, 32, 64):
        n = m*m
        iid = [test_error(n, a, a+s/m) for a, s in alternatives]
        copy = [test_error(1, a, a+s/m) for a, s in alternatives]
        assert copy == [F(1, 2)-s/(2*m) for _, s in alternatives]
        assert all(x < y for x, y in zip(iid, copy))
        print(f"{n:4d}", *(f"{float(y):.8f}" for y in iid+copy))
    assert all(F(308, 1000) < x < F(310, 1000) for x in iid)
    print("Gaussian benchmark:", erfc(1/(2*sqrt(2)))/2)


def equal_energy_records():
    """Identical one-site laws, mixed joint law and conditional entropies.

    For each secret label, the readings X,Y are uniform individually.
    Their difference D = Y-X mod 4 carries all the information.
    """
    def law(weights):
        return tuple(F(weights[(y-x) % 4], 40) for x, y in product(range(4), repeat=2))

    def error(p, q):
        return sum(map(min, p, q))/2

    a, b = [(law(p), law(q)) for p, q in (
        ((1, 2, 3, 4), (4, 2, 3, 1)),
        ((3, 1, 2, 4), (2, 3, 4, 1)),
    )]
    for r in a+b:
        for i in range(4):
            assert sum(r[4*i:4*i+4]) == sum(r[i::4]) == F(1, 4)
        assert sum(z*(k//4+k % 4) for k, z in enumerate(r)) == 3
        assert sorted(r) == sorted(a[0])
    assert [x+y for x, y in zip(*a)] == [x+y for x, y in zip(*b)]
    one = [error(*pair) for pair in (a, b)]
    two = [error(joint(p, p), joint(q, q)) for p, q in (a, b)]
    assert one == [F(7, 20), F(3, 10)] and two == [F(11, 40), F(1, 4)]
    assert max(two[0], one[1]) < F(1, 3) < one[0]
    print("Equal energy and information, target 1/3: A needs two trials, B needs one.")


def entropy_variation():
    # For e_i=i, every energy- and mass-preserving tangent is spanned by
    # (1,-2,1,0) and (0,1,-2,1). Its entropy derivative is log of a ratio.
    counts = [0, 0]
    for weights in product(range(1, 13), repeat=4):
        a, b, c, d = weights
        stationary = b*b == a*c and c*c == b*d
        gibbs = len({F(y, x) for x, y in zip(weights, weights[1:])}) == 1
        assert stationary == gibbs
        counts[stationary] += 1
    p, q = (8, 4, 2, 1), (7, 6, 1, 1)
    assert sum(p) == sum(q) == 15
    assert sum(i*x for i, x in enumerate(p)) == sum(i*x for i, x in enumerate(q))
    assert F(p[1]**2, p[0]*p[2]) == 1 and F(q[1]**2, q[0]*q[2]) == F(36, 7)
    print("Entropy stationary on equal-energy variations:", counts[1], "of", sum(counts),
          "integer-weight rows, exactly the geometric progressions.")


def pullbacks():
    p = (F(1, 2), F(1, 3), F(1, 6))
    q = (F(1, 5), F(4, 5))
    x, y = basis(3)
    z, = basis(2)
    for v in (x, y):
        for w in (x, y):
            assert fisher(joint(p, q), joint(v, q), joint(w, q)) == fisher(p, v, w)
        assert fisher(joint(p, q), joint(v, q), joint(p, z)) == 0
    assert fisher(joint(p, q), joint(p, z), joint(p, z)) == fisher(q, z, z)
    # Explicitly differentiate the ternary metric in chart (p1,p2).
    # h_ij=delta_ij/p_i+1/p3, p3=1-p1-p2. Check intrinsic curvature.
    axes = range(2)
    h = [[fisher(p, a, b) for a in (x, y)] for b in (x, y)]
    det = h[0][0]*h[1][1]-h[0][1]**2
    inv = [[p[i]*(int(i == j)-p[j]) for j in axes] for i in axes]

    def lower(i, j, k):
        # Gamma_{i,jk} = (d_j h_ik + d_k h_ij - d_i h_jk)/2
        return (1/p[2]**2-int(i == j == k)/p[i]**2)/2

    # Second derivative combination h_01,01 - (h_00,11+h_11,00)/2 cancels.
    r = sum(inv[i][j]*(lower(i, 0, 1)*lower(j, 0, 1)
                       -lower(i, 0, 0)*lower(j, 1, 1)) for i, j in product(axes, repeat=2))
    assert r/det == F(1, 4)
    print("Ternary x binary product: sphere K =", r/det, "for C=1, mixed metric zero.")


if __name__ == "__main__":
    refinements()
    repetition()
    equal_energy_records()
    entropy_variation()
    pullbacks()
