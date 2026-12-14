"""Exact leading-coefficient radar inversion for the convention in einstein.md.

Only algebraic curvature and the local fourth-order optical model enter here.
For independent finite-radius null propagation see radar_enclosures.py.
Python 3.10+, standard library. Run with assertions enabled.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

AXES = tuple(range(4))
IJ = list(combinations(AXES, 2))                      # 01,02,03,12,13,23
SYM = list(combinations_with_replacement(AXES, 2))
PAIRS = list(combinations_with_replacement(range(6), 2))
FREE = [pair for pair in PAIRS if pair != (2, 3)]     # first Bianchi
SIG = (-1, 1, 1, 1)
PLANES = [(1, 2), (1, 3), (2, 3)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add(a, b, scale=1):
    return tuple(x+scale*y for x, y in zip(a, b, strict=True))


def mul(s, a):
    return tuple(s*x for x in a)


def unit(i, n=4):
    return tuple(F(i == j) for j in range(n))


def combine(weights, rows):
    return tuple(dot(weights, col) for col in zip(*rows, strict=True))


def matvec(rows, tensor):
    return tuple(dot(r, tensor) for r in rows)


def solve_rows(rows):
    """Return pivot indices and, for a square full rank matrix, its inverse."""
    m, n = len(rows), len(rows[0])
    a = [list(map(F, row)) + list(unit(i, m)) for i, row in enumerate(rows)]
    pivots = []
    for j in range(n):
        r = len(pivots)
        k = next((i for i in range(r, m) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        a[r] = mul(1/a[r][j], a[r])
        for i in range(m):
            if i != r and a[i][j]:
                a[i] = add(a[i], a[r], -a[i][j])
        pivots.append(j)
    return pivots, [row[n:] for row in a] if len(pivots) == n == m else None


def rank(rows):
    return len(solve_rows(rows)[0])


def independent_rows(rows):
    return solve_rows(list(zip(*rows)))[0]


def wedge(x, y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i, j in IJ)


def form(a, b):
    """Row representing the bilinear curvature form on two bivectors."""
    terms = {(i, j): a[i]*b[j]+(i != j)*a[j]*b[i] for i, j in PAIRS}
    # R_0123 - R_0213 + R_0312 = 0
    terms[0, 5] -= terms[2, 3]
    terms[1, 4] += terms[2, 3]
    return tuple(terms[key] for key in FREE)


def section(x, y):
    return form(wedge(x, y), wedge(x, y))


def contract(tensor):
    """Independent Lorentz contractions in a fixed tetrad, signature -+++."""
    def ric(i, j):
        return sum(SIG[a]*dot(form(wedge(unit(a), unit(i)),
                                   wedge(unit(a), unit(j))), tensor) for a in AXES)
    r = sum(SIG[i]*ric(i, i) for i in AXES)
    return tuple(ric(i, j) - (i == j)*SIG[i]*r/2 for i, j in SYM)


def boost(w):
    """Rational tetrad parametrized by half-rapidity vector w."""
    a = 2/(1-dot(w, w))
    u = (a-1,) + mul(a, w)
    frame = [u] + [add(unit(i+1), (F(1),)+w, a*w[i]) for i in range(3)]
    for i, j in SYM:
        assert dot(tuple(s*v for s, v in zip(SIG, frame[i])), frame[j]) == SIG[i]*(i == j)
    return frame


def observers():
    v = [mul(F(1, 3), unit(i, 3)) for i in range(3)]
    params = [mul(0, v[0])] + [mul(s, e) for e in v for s in (1, -1)]
    params += [add(x, y) for x, y in combinations(v, 2)]
    return [boost(w) for w in params]


def energy_row(u):
    return tuple((1+(i != j))*u[i]*u[j] for i, j in SYM)


def radar4(u, x, y):
    """Coefficient of ell^4 in -tau_minus*tau_plus, excluding the flat term."""
    d = add(y, x, -1)
    sq = dot(tuple(s*v for s, v in zip(SIG, d)), d)
    return mul(F(-1, 3), add(section(x, y), section(u, d), sq))


def ring(u, a, b):
    """Reconstruct from four sides and the two diameters of one ring."""
    diam = add(radar4(u, a, mul(-1, a)), radar4(u, b, mul(-1, b)))
    sides = combine([1]*4, [radar4(u, mul(i, a), mul(j, b))
                            for i in (-1, 1) for j in (-1, 1)])
    raw = mul(F(3, 4), add(diam, sides, -1))
    fixed = mul(F(3, 8), add(diam, sides, -2))
    assert fixed == section(a, b)
    assert raw == add(fixed, add(section(u, a), section(u, b)), -2)
    return raw, fixed


def measurements(frames):
    raw, fixed = zip(*(ring(t[0], t[i], t[j]) for t in frames for i, j in PLANES))
    return raw, fixed


def triples(rows):
    return [combine([1]*3, rows[i:i+3]) for i in range(0, len(rows), 3)]

def orient(frames):
    # Rotate two transverse pairs without changing any observer velocity.
    result = [list(t) for t in frames]
    for frame, i, j in ((1, 2, 3), (3, 1, 3)):
        a, b = result[frame][i], result[frame][j]
        result[frame][i] = mul(F(1, 5), add(mul(3, a), b, 4))
        result[frame][j] = mul(F(1, 5), add(mul(3, b), a, -4))
    return result


def trace(t):
    return sum(v*SIG[i] for (i, j), v in zip(SYM, t) if i == j)


def diagonal(values):
    return tuple(F(values[i]) if i == j else F(0) for i, j in SYM)


def sectional(values):
    return tuple(F(values[i]) if i == j else F(0) for i, j in FREE)


def static_metric(r, f, df, a, da, dda):
    """ds^2=-a(r)^2 dt^2 + dr^2/f(r) + r^2 dOmega^2, orthonormal frame."""
    radial = (f*dda+df*da/2)/a
    angular = f*da/(a*r)
    cross = -df/(2*r)
    return sectional((radial, angular, angular, cross, cross, (1-f)/r**2))


def stellar_pair():
    # Geometrized units, surface radius 1, 2M = 16/25. Supply metric
    # derivatives and compute stress independently of the curvature readout.
    h = F(16, 25)
    r = F(16, 9)
    f, df, ddf = 1-h/r, h/r**2, -2*h/r**3
    a = F(4, 5)
    assert a*a == f
    exterior = static_metric(r, f, df, a, df/(2*a), ddf/(2*a)-df**2/(4*a**3))
    scale = h/(2*r**3)
    assert exterior == mul(scale, sectional((-2, 1, 1, -1, -1, 2)))

    r = F(3, 4)
    s, surface = F(4, 5), F(3, 5)
    assert s*s == 1-h*r*r and surface**2 == 1-h
    a = (3*surface-s)/2
    interior = static_metric(r, s*s, -2*h*r, a, h*r/(2*s), h/(2*s**3))
    rho8pi = 3*h
    pressure8pi = rho8pi*(s-surface)/(3*surface-s)
    return exterior, interior, diagonal((rho8pi,) + (pressure8pi,)*3)


def equal_energy():
    """Only ties within one dust shell. No linear coupling in the rows."""
    axes = [unit(i, 3) for i in range(3)]
    directions = [mul(s, a) for a in axes for s in (1, -1)]
    directions += [mul(F(1, 5), add(mul(3, a), b, 4)) for a, b in combinations(axes, 2)]
    dust, metric = diagonal((1, 0, 0, 0)), diagonal(SIG)
    sets = []
    for parameter in (F(1, 3), F(1, 2)):
        frames = [boost(mul(parameter, d)) for d in directions]
        rows = [energy_row(t[0]) for t in frames]
        assert len(set(matvec(rows, dust))) == 1 and rank(rows) == 9
        ties = [add(r, rows[0], -1) for r in rows[1:]]
        assert rank(ties) == rank(ties[:-1])+1 == 8
        for tensor in (metric, dust):
            assert not any(matvec(ties, tensor))
        # Encoded directly as three-ring readings as well.
        readings = triples(measurements(frames)[1])
        assert rank([add(r, readings[0], -1) for r in readings[1:]]) == 8
        sets.append(rows)
    assert rank(sets[0]+sets[1]) == 10

    # Fix the null direction of the first shell by setting G_00=0.
    # Shift readings to [0,1]. Off-diagonals and spatial diagonal
    # differences are independent of this shift and the chosen gauge.
    _, decoder = solve_rows(sets[0]+[dust])
    maxima = [F(0)]*3
    for readings in product((0, 1), repeat=9):
        g = dict(zip(SYM, matvec(decoder, readings+(0,)), strict=True))
        for i, j in PLANES:
            values = (max(abs(g[0, i]), abs(g[0, j])), abs(g[i, i]-g[j, j]), abs(g[i, j]))
            maxima = list(map(max, maxima, values))
    assert maxima == [F(4, 15), F(16, 9), F(20, 9)]
    print("Unit spread, all 512 corners: max flux, diagonal split, shear:", *maxima)
    # Compare two sites. Each has its own symmetric response. Eight ties
    # per site leave two slopes and two offsets. A common value at one
    # energy still allows different slopes. Two distinct ties fix both.
    zero = (F(0),)*10
    ties = [add(r, sets[0][0], -1) for r in sets[0][1:]]
    both = [r+zero for r in ties] + [zero+r for r in ties]
    assert rank(both) == 16
    for i, rows in enumerate(sets):
        both.append(rows[0]+mul(-1, rows[0]))
        assert rank(both) == 17+i
    for v in (dust, metric):
        assert not any(matvec(both, v+v))
    print("Nine equal-energy observers: tie rank 8. Two sites: ranks 16 -> 17 -> 18.")


def check():
    equal_energy()
    original = observers()
    frames = orient(original)
    tests = [energy_row(t[0]) for t in frames]
    _, inv = solve_rows(tests)
    assert inv and rank(tests[:-1]) == 9
    raw0, fixed0 = measurements(original)
    raw, fixed = measurements(frames)
    assert rank(raw0) == rank(fixed0) == 18
    assert rank(raw) == rank(fixed) == 20
    assert triples(fixed) == triples(fixed0) and triples(raw) == triples(raw0)
    assert rank(triples(fixed)) == rank(triples(raw)) == 10
    print("Ten frames: ring ranks 18 -> 20, triple sums 10 -> 10.")
    print("Max absolute row sum, ten-observer inverse:", max(sum(map(abs, r)) for r in inv))

    reconstructions = []
    for name, rows in (("raw", raw), ("corrected", fixed)):
        keep = independent_rows(rows)
        chosen = [rows[i] for i in keep]
        assert len(keep) == 20 and rank(chosen[:-1]) == 19
        _, decoder = solve_rows(chosen)
        reconstructions.append((chosen, decoder))
        print(f"{name} ring indices (zero-based): {keep}")
        print("Max absolute row sum, curvature inverse:", max(sum(map(abs, r)) for r in decoder))

    metric = diagonal(SIG)
    for i in range(20):
        tensor = unit(i, 20)
        einstein = contract(tensor)
        observed = matvec(inv, matvec(triples(fixed), tensor))
        q = matvec(inv, matvec(triples(raw), tensor))
        assert observed == einstein
        assert q == add(mul(-3, einstein), metric, 2*trace(einstein))
        assert add(mul(F(-1, 3), q), metric, F(2, 15)*trace(q)) == einstein
        for encoder, decoder in reconstructions:
            assert matvec(decoder, matvec(encoder, tensor)) == tensor

    exterior, interior, matter = stellar_pair()
    empty = diagonal((0,)*4)
    sphere = sectional((0, 0, 0, 1, 0, 0))
    de_sitter = sectional((-1, -1, -1, 1, 1, 1))
    cases = (("Minkowski", sectional((0,)*6), empty),
             ("Schwarzschild", exterior, empty),
             ("Ultrastatic sphere", sphere, diagonal((1, 0, 0, -1))),
             ("Uniform star", interior, matter),
             ("de Sitter", de_sitter, mul(-3, metric)))
    for name, tensor, expected in cases:
        corrected = matvec(triples(fixed), tensor)
        naive = matvec(triples(raw), tensor)
        assert matvec(inv, corrected) == expected == contract(tensor)
        print(name, "corrected (rest, x boost, z boost):",
              *(corrected[i] for i in (0, 1, 5)), "raw rest:", naive[0])
        if name == "Schwarzschild":
            assert set(corrected) == set(naive) == {0}
            assert all(matvec(fixed[:3], tensor))
            assert matvec(raw[:3], tensor) == mul(-1, matvec(fixed[:3], tensor))
        if name == "Ultrastatic sphere":
            assert corrected[1] == F(25, 16) and corrected[5] == 1
        if name == "de Sitter":
            assert set(corrected) == {3} and set(naive) == {15}
        if name == "Uniform star":
            assert corrected == matvec(tests, matter)
            assert corrected[0] == F(48, 25) and corrected[1] == F(402, 125)

    # A vacuum test blind to energy-independent offsets has exactly one
    # undetectable tensor direction. The ten trials alone cannot distinguish
    # Lambda*g from a vacuum term absorbed into stress.
    differences = [add(row, tests[0], -1) for row in tests[1:]]
    assert rank(differences) == 9 and not any(matvec(differences, metric))
    assert rank([add(row, triples(fixed)[0], -1) for row in triples(fixed)[1:]]) == 9
    print("All 20 basis tensors reconstructed. Boost differences have rank 9.")


if __name__ == "__main__":
    check()
