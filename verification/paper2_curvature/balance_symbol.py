"""Exact local algebra behind the conditional metric and source arguments.

Python 3.10+, standard library, assertions enabled. At the event g = diag(-1, 1, 1, 1)
and dg = 0. J(a, b, c, d) denotes g_ab, cd, symmetric within each pair. We test
the allowed symbols, not whether an observer or the Two Laws require them.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

I = range(4)
SIGN = (-1, 1, 1, 1)
PAIRS = tuple(combinations_with_replacement(I, 2))
TRIPLES = tuple(combinations_with_replacement(I, 3))
JETS = tuple(p + q for p, q in product(PAIRS, repeat=2))
PLANES = tuple(combinations(I, 2))
SECTIONS = tuple(combinations_with_replacement(PLANES, 2))


def rank(rows):
    """Rational elimination, retaining only normalized pivot rows."""
    pivots = {}
    for row in rows:
        v = list(map(F, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [x / v[j] for x in v]
                break
            v = [x - v[j]*y for x, y in zip(v, pivots[j])]
    return len(pivots)


def metric(a, b):
    return SIGN[a] if a == b else 0


def symbol(j):
    def r(a, b, c, d):
        return F(j(a, d, b, c) + j(b, c, a, d) - j(a, c, b, d) - j(b, d, a, c), 2)

    curvature = tuple(r(a, b, c, d) for (a, b), (c, d) in SECTIONS)
    ric = {(a, b): sum(SIGN[i]*r(i, a, i, b) for i in I) for a, b in product(I, repeat=2)}
    scalar = sum(SIGN[i]*ric[i, i] for i in I)
    ein = {(a, b): v - metric(a, b)*scalar/2 for (a, b), v in ric.items()}
    return curvature, ric, scalar, ein


def gauge(cubic):
    """Jet from a cubic infinitesimal relabeling with third derivatives xi_a, bcd."""
    return tuple(cubic(a, b, c, d) + cubic(b, a, c, d) for a, b, c, d in JETS)


def check_jets():
    curvatures, balances = [], []
    for p, q in product(PAIRS, repeat=2):
        def basis(a, b, c, d):
            return int(tuple(sorted((a, b))) == p and tuple(sorted((c, d))) == q)

        curvature, _, _, ein = symbol(basis)
        curvatures.append(curvature)
        balances.append([ein[i] for i in PAIRS])
    assert len(JETS) == 100 and rank(curvatures) == 20 and rank(balances) == 10

    shifts = []
    for i, triple in product(I, TRIPLES):
        row = gauge(lambda a, b, c, d: int(a == i and tuple(sorted((b, c, d))) == triple))
        shifts.append(row)
        assert not any(sum(x*y for x, y in zip(row, col)) for col in zip(*curvatures))
    assert len(shifts) == rank(shifts) == 80
    print("100 metric jets: curvature rank 20, Einstein rank 10, gauge kernel rank 80.")

    # At dg=0 the curvature derivative is linear in the third metric jet.
    divergences = []
    for p, triple in product(PAIRS, TRIPLES):
        div_ric, grad_scalar = [0]*4, [0]*4
        for i in I:
            def derivative(a, h, c, d):
                return int(tuple(sorted((a, h))) == p and tuple(sorted((c, d, i))) == triple)

            _, ric, grad_scalar[i], _ = symbol(derivative)
            for b in I:
                div_ric[b] += SIGN[i]*ric[i, b]
        divergences.extend(zip(div_ric, grad_scalar))
        assert [2*x for x in div_ric] == grad_scalar
    assert rank(divergences) == 1
    print("200 third jets: the divergence-free span within {Ric, Rg} is the Einstein line.")


def vector(i, j, t):
    return tuple(int(a == i) + t*int(a == j) for a in I)


def check_sections():
    # For u=alpha.x, v=beta.x this is the third derivative of u*v^2.
    def mixed(a, b, i, j, k):
        return 2*(a[i]*b[j]*b[k] + a[j]*b[k]*b[i] + a[k]*b[i]*b[j])

    def h(a, b):
        return tuple(a[i]*a[j]*b[k]*b[l] for i, j, k, l in JETS)

    probes = [vector(i, j, int(i != j)) for i, j in PAIRS]
    squares = []
    for a, b in product(probes, repeat=2):
        base = h(a, b)
        squares.append(base)
        # xi = (alpha*u*v^2 - beta*v*u^2)/4 exchanges the two rank-one factors.
        swap = gauge(lambda l, i, j, k: F(a[l]*mixed(a, b, i, j, k) - b[l]*mixed(b, a, i, j, k), 4))
        assert swap == tuple(x-y for x, y in zip(base, h(b, a)))
        # xi = alpha*u^2*v/4 + (alpha-beta)*u^3/12 adds alpha to beta.
        shear = gauge(lambda l, i, j, k: F(a[l]*mixed(b, a, i, j, k), 4)
                      + F((a[l]-b[l])*a[i]*a[j]*a[k], 2))
        shifted = h(a, tuple(x+y for x, y in zip(a, b)))
        assert shear == tuple(x-y for x, y in zip(shifted, base))
    assert rank(squares) == 100

    # Spacelike pairs alone span the entire curvature image.
    def dot(a, b):
        return sum(SIGN[i]*a[i]*b[i] for i in I)

    vectors = sorted({vector(i, j, F(t, 2)) for i in (1, 2, 3) for j in I
                      if i != j for t in (-1, 0, 1)})
    sections = []
    for a, b in combinations(vectors, 2):
        aa, bb, ab = dot(a, a), dot(b, b), dot(a, b)
        det = aa*bb - ab**2
        if det <= 0:
            continue
        curvature, _, _, ein = symbol(lambda i, j, k, l: a[i]*a[j]*b[k]*b[l])
        sections.append(curvature)
        for i, j in PAIRS:
            projection = bb*a[i]*a[j] + aa*b[i]*b[j] - ab*(a[i]*b[j]+b[i]*a[j])
            assert 2*ein[i, j] == det*metric(i, j) - projection
    assert rank(sections) == 20
    print("Rank-one jets span 100 inputs, swap and shear pass, spacelike sections span 20.")


def check_source():
    # L is an unknown differential Sym^2 -> Sym^2 (100 entries). A conserved
    # probe T=T0+(xi.x) vv with xi^a v_a=0 requires xi^a L(vv)_ab=0.
    probes = [vector(i, i, 0) for i in I] + [
        vector(i, j, t) for i, j in PLANES for t in (-1, 1)]
    rows = []
    for v in probes:
        pivot = v.index(1)
        for i in I:
            if i == pivot:
                continue
            xi = vector(i, pivot, -v[i])  # contravariant
            assert sum(x*y for x, y in zip(xi, v)) == 0
            for b in I:
                row = []
                for j, k in PAIRS:
                    weight = xi[j]*int(k == b) + xi[k]*int(j == b and j != k)
                    row.extend(weight*v[l]*v[m] for l, m in PAIRS)
                assert sum(row[::len(PAIRS)+1]) == 0  # identity map satisfies every row
                rows.append(row)
    assert len(rows) == 192 and rank(rows) == 99
    print("16 rank-one stress probes: 192 equations of rank 99/100, only scalar differentials.")


def check_higher_order():
    # g_yy=1+epsilon*x^4/24, otherwise Minkowski. At the origin all lower
    # derivatives vanish, so R,ij is exactly the linear symbol of g_ab,cdij.
    alpha = F(2, 5)
    for epsilon in (-1, 0, 1):
        hessian = {}
        for i, j in product(I, repeat=2):
            def fourth(a, b, c, d):
                return epsilon if a == b == 2 and c == d == i == j == 1 else 0

            hessian[i, j] = symbol(fourth)[2]
        box = sum(SIGN[i]*hessian[i, i] for i in I)
        assert box == hessian[1, 1] == -epsilon
        # Only 2 alpha (g_ab box - nabla_a nabla_b) R survives here.
        response = {(i, j): 2*alpha*(metric(i, j)*box - hessian[i, j]) for i, j in PAIRS}
        assert response[0, 0] == 2*alpha*epsilon and response[1, 1] == 0
    print("R + alpha R^2 control: identical jets through order 3, E_tt = 2 alpha epsilon.")


if __name__ == "__main__":
    check_jets()
    check_sections()
    check_source()
    check_higher_order()
