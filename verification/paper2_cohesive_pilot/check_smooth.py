"""Checks for the Paper 2 supplement. Standard library, no simulation.

Rotation tests use polynomial identities. Closed-cell support tests and
1+1 uniform-prior integrals through level 4 are rational. The jet checks
use floating point at interior transition points. The general smoothness
and all-level bounds are proved in the supplement, not by a finite grid.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import exp, isclose


def require(prop, claim):
    if not prop:
        raise AssertionError(claim)


def poly_sum(*terms):
    return tuple(map(sum, zip(*terms)))


def times(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            p[i + j] += ai * bj
    return tuple(p)


def scale(s, a):
    return tuple(s * x for x in a)


def rotations():
    """Quarter turn via rational parametrization. Time directions come first."""
    c, s, d = (1, 0, -1), (0, 2, 0), (1, 0, 1)
    cc, ss, cs, dd = times(c, c), times(s, s), times(c, s), times(d, d)
    require(poly_sum(cc, ss) == dd, "determinant 1 along the whole path")
    require((sum(c), sum(s), sum(d)) == (0, 2, 2), "quarter turn at parameter 1")
    print("q  same-sign rotation planes  invariant time/space labels  time reversal by two turns")
    for q in range(5):
        signs = (-1,) * q + (1,) * (4 - q)
        planes = []
        for i, j in combinations(range(4), 2):
            a, b = signs[i], signs[j]
            # Polynomial numerator of R^t diag(a,b) R after clearing d^2.
            good = (poly_sum(scale(a, cc), scale(b, ss)) == scale(a, dd)
                    and poly_sum(scale(a, ss), scale(b, cc)) == scale(b, dd)
                    and not any(scale(b - a, cs)))
            require(good == (a == b), "metric preservation iff equal signs")
            if good:
                planes.append((i, j))
        # All two-colorings of the four axes, with the two signs of a
        # given axis constrained to carry the same role.
        colorings = [r for r in product(range(2), repeat=4)
                     if len(set(r)) == 2 and all(r[i] == r[j] for i, j in planes)]
        require(len(colorings) == (2 if 0 < q < 4 else 0), "nonconstant role tags")
        rev = any(i == 0 and j < q for i, j in planes)
        require(rev == (q >= 2), "negative plane admits half-turn")
        print(f"{q:1d} {len(planes):20d} {len(colorings):25d} "
              f"{('no time axis' if not q else str(rev)):>30}")
    # A connected identity-component result for q=1 needs the analytic
    # sign argument, not just absence of one rotation in this finite list.


C = Q(1, 16)


def width(n):
    h = Q(1, 2**n)
    return h * (1 + C - C*h)


def children(interval, level):
    a, b = interval
    w = width(level + 1)
    require(b - a == width(level), "width at every prefix")
    require(a < b - w < a + w < b, "strict overlap and containment")
    require(a + w - (b - w) == C / 2**(2*level + 1), "transition width")
    return (a, a + w), (b - w, b)


def layers(levels):
    layer = [(Q(0), Q(1))]
    yield layer
    for level in range(levels):
        layer = [child for interval in layer for child in children(interval, level)]
        yield layer


def separated(x, y):
    return int(x[1] < y[0]) - int(y[1] < x[0])


def contact_test(tree):
    """When do two independently repeated labels on one input coexist?

    Positive support of each weight contains its interval's full interior.
    An endpoint-only contact would be invisible to a density. Verify
    that no such contacts arise and that overlap at each level is
    connected but not transitive once there are disjoint boxes.
    """
    for n, layer in enumerate(tree):
        scale = 2**(2*n+4)
        starts = {a for a, b in layer}
        ends = {b for a, b in layer}
        require(all((x*scale).denominator == 1 for x in starts | ends),
                "dyadic denominator induction")
        require(not (starts & ends), "invisible endpoint contact")
        ordered = sorted(layer)
        require(all(y[0] < x[1] for x, y in zip(ordered, ordered[1:])),
                "positive overlap must connect the finite intervals")
        if n >= 2:
            require(ordered[0][1] < ordered[-1][0], "endpoints separated")
        if n < len(tree)-1:
            require((width(n+1)*scale).denominator == 4, "child width off lattice")
            require(((2*width(n+1)-width(n))*scale).denominator == 2,
                    "sibling overlap off lattice")
    # Negative control: sharp halves meet only in a null singleton.
    first, second = (Q(0), Q(1, 2)), (Q(1, 2), Q(1))
    require(separated(first, second) == 0 and first[1] == second[0],
            "closed sharp halves touch but have zero common volume")
    print("No endpoint-only contacts through depth", len(tree)-1)


def exact_masses(n):
    """Each deep split lies in the parent's unit plateau for these depths.

    Then integrating its symmetric transition is exactly the same as an
    abrupt switch at its midpoint. This shortcut is explicitly guarded
    against overlaps of transitions. It need not hold at arbitrary depth.
    """
    # (support, unit plateau, equivalent hard interval)
    unit = Q(0), Q(1)
    cells = [(unit, unit, unit)]
    for level in range(n):
        nxt = []
        for support, (lo, hi), (a, b) in cells:
            left, right = children(support, level)
            start, end = right[0], left[1]
            require(lo <= start < end <= hi, "split lies in unit plateau")
            mid = (start + end)/2
            nxt.append((left, (lo, start), (a, mid)))
            nxt.append((right, (end, hi), (mid, b)))
        cells = nxt
    masses = [b-a for _, _, (a, b) in cells]
    require(min(masses) > 0 and sum(masses) == 1, "positive normalized masses")
    return masses


def spatial_bounds(dist):
    """Law of the sum over three independent squared coordinate distances."""
    sums = {0: Q(1)}
    for _ in range(3):
        nxt = Counter()
        for a, p in sums.items():
            for b, q in dist.items():
                nxt[a+b] += p*q
        sums = nxt
    require(sum(sums.values()) == 1, "spatial mass conservation")
    return sums


def minkowski4(layer, masses):
    """Conservative certification on support boxes in the unit 3+1 chart.

    Use the minimum and maximum squared difference attainable on each
    pair of closed intervals. No independence between the extrema is
    assumed. Only independent draws on distinct axes are used.
    """
    lower, upper = Counter(), Counter()
    for i, j in product(range(len(layer)), repeat=2):
        a, b = layer[i]
        c, d = layer[j]
        lo, hi = max(0, c-b, a-d), max(d-a, b-c)
        require(0 <= lo <= hi <= 1, "coordinate range")
        lower[lo**2] += masses[i]*masses[j]
        upper[hi**2] += masses[i]*masses[j]
    spatial_lo, spatial_hi = spatial_bounds(lower), spatial_bounds(upper)
    time = sum(p*q for t, p in lower.items() for s, q in spatial_hi.items() if t > s)
    space = sum(p*q for t, p in upper.items() for s, q in spatial_lo.items() if t < s)
    require(0 <= time + space <= 1, "disjoint time and space decisions")
    return time, space


def records():
    tree = list(layers(9))
    print("\nSmooth compatible encoder on uniform null square, conservative closed-cell decoder")
    print("bits    certificate probability    ordinary half-open bin control")
    for n in range(5):
        masses = exact_masses(n)
        axis = sum(masses[i] * masses[j] for i, j in product(range(2**n), repeat=2)
                   if separated(tree[n][i], tree[n][j]))
        sharp = (1 - Q(1, 2**n))**2
        require(0 <= axis**2 <= sharp, "product bound")
        print(f"{2*n:4d} {str(axis**2):>26} {str(sharp):>28}")
    print("\nSmooth compatible encoder on uniform 3+1 box (exact integrals, rounded here)")
    print("bits       timelike     spacelike     certified")
    previous = Q(0)
    for n in range(5):
        t, s = minkowski4(tree[n], exact_masses(n))
        require(t+s >= previous, "coverage cannot fall under refinement")
        previous = t+s
        print(f"{4*n:4} {float(t):14.8f} {float(s):13.8f} {float(t+s):13.8f}")
    for n, layer in enumerate(tree[:-1]):
        for i, j in product(range(len(layer)), repeat=2):
            a, b = layer[i], layer[j]
            sign = separated(a, b)
            if sign:
                require(all(separated(tree[n+1][2*i+k], tree[n+1][2*j+l]) == sign
                            for k, l in product(range(2), repeat=2)), "lost certificate")
            else:
                require(max(a[1]-b[0], b[1]-a[0]) <= 2*width(n), "ambiguous strip")
        # The two extreme binary addresses approach distinct endpoints.
        require(layer[0][0] == 0 and layer[-1][1] == 1, "endpoints")
        require(all(x[1] >= y[0] for x, y in zip(layer, layer[1:])),
                "no gap in the union")
    # Summing all switch widths bounds the measure where there can
    # be a nonzero derivative at any of the first nine depths.
    length = sum(2**j*(2*width(j+1)-width(j)) for j in range(len(tree)-1))
    require(length == C*(1-Q(1, 512)) < C, "total transition length")
    return tree


def split_jet(u):
    """Smooth sigmoid, its complement and first derivatives in the unit strip."""
    if u <= 0:
        return ((1., 0.), (0., 0.))
    if u >= 1:
        return ((0., 0.), (1., 0.))
    # H(u)=b(u)/(b(u)+b(1-u)), b(u)=exp(-1/u).
    a, b = exp(-1/u), exp(-1/(1-u))
    h, l = a/(a+b), b/(a+b)
    dh = h*l*(1/u**2 + 1/(1-u)**2)
    return ((l, -dh), (h, dh))


def kernel(tree, depth, x):
    state = [(1., 0.)]
    for n in range(depth):
        nxt = []
        for i, (p, dp) in enumerate(state):
            a = float(tree[n+1][2*i+1][0])
            delta = float(tree[n+1][2*i][1])-a
            jets = split_jet((x-a)/delta)
            kids = [(p*h, dp*h + p*dh/delta) for h, dh in jets]
            for k, (value, slope) in enumerate(kids):
                lo, hi = tree[n+1][2*i+k]
                if value > 0:
                    require(lo <= x <= hi, "positive weight outside enclosing cell")
            for row, old in zip(zip(*kids), (p, dp)):
                require(isclose(sum(row), old, rel_tol=1e-11, abs_tol=2e-9),
                        "marginal or tangent of marginal changed")
            nxt.extend(kids)
        state = nxt
    return state


def smooth_tests(tree):
    require(split_jet(0.5) == ((.5, -2.), (.5, 2.)), "symmetric sigmoid jet")
    require(kernel(tree, 1, .5) == [(.5, -64.), (.5, 64.)], "first digit jet")
    for n in range(6):
        for i in range(2**n):
            a = tree[n+1][2*i+1][0]
            delta = tree[n+1][2*i][1] - a
            for r in (Q(1, 4), Q(1, 2), Q(3, 4)):
                x, h = float(a + r*delta), float(delta)/65536
                J = kernel(tree, n+1, x)
                l, u = kernel(tree, n+1, x-h), kernel(tree, n+1, x+h)
                for (_, d), (lo, _), (hi, _) in zip(J, l, u):
                    require(isclose((hi-lo)/(2*h), d, rel_tol=5e-8, abs_tol=1e-7),
                            "first derivative vs central difference")
    print("Finite transition and derivative probes passed. At x=1/2 the right jet is (1/2,64).")


if __name__ == "__main__":
    rotations()
    tree = records()
    contact_test(tree)
    smooth_tests(tree)
