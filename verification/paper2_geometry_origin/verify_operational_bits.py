"""A7. Exact, finite controls for operational_bits.md. No numerical tolerances."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product

BIT = (0, 1)
PM = (-1, 1)


def toy():
    # X, Y, X xor Y partitions of the four ontic points.
    points = tuple(product(BIT, repeat=2))
    tests = tuple(tuple(row) for row in zip(*[(x, y, x ^ y) for x, y in points]))
    states = tuple(combinations(range(4), 2))

    def read(s, t):
        return Q(sum(t[i] for i in s), len(s))

    def cell(t, outcome):
        return tuple(i for i in range(4) if t[i] == outcome)

    def signature(s):
        return tuple(2 * read(s, t) - 1 for t in tests)

    vectors = {signature(s) for s in states}
    assert len(vectors) == 6 and all(sum(map(abs, v)) == 1 and max(map(abs, v)) == 1
                                     for v in vectors)
    assert {cell(t, o) for t in tests for o in BIT} == set(states)
    assert max(len(chosen) for n in range(1, 7) for chosen in combinations(states, n)
               if all(set(a).isdisjoint(b) for a, b in combinations(chosen, 2))) == 2
    for p in permutations(range(4)):
        perm = {s: tuple(sorted(p[i] for i in s)) for s in states}
        assert set(perm.values()) == set(states)
        for t, o in product(tests, BIT):
            transported = tuple(t[p.index(i)] for i in range(4))
            assert perm[cell(t, o)] == cell(transported, o)
            assert all(read(perm[s], transported) == read(s, t) for s in states)
    # A deterministic refinement of a sharp partition must have singleton
    # cells to also read a different partition. None is in the test menu.
    for t, u in permutations(tests, 2):
        assert {(t[i], u[i]) for i in range(4)} == set(product(BIT, repeat=2))
        assert all(read(cell(t, o), u) == Q(1, 2) for o in BIT)
    # An enlarged affine menu DOES allow a joint measurement on the octahedron.
    for x, y, z in vectors:
        joint = {(a, b): (1 + a*x + b*y)/4 for a, b in product(PM, repeat=2)}
        assert min(joint.values()) >= 0 and sum(joint.values()) == 1
        assert sum(a*w for (a, b), w in joint.items()) == x
        assert sum(b*w for (a, b), w in joint.items()) == y
    # One enabled test per station. Each paid seal appends its answer and
    # resets to the corresponding cell. Compare disjoint orders, including
    # branch weights, for all 18^2 pairs of local configurations.
    def seal(config, site):
        s, t, log = config[site]
        for o in BIT:
            w = read(s, t) if o else 1-read(s, t)
            if w:
                new = (cell(t, o), t, log+(o,))
                assert read(new[0], t) == o
                yield config[:site]+(new,)+config[site+1:], w

    def run(config, i, j):
        return {end: p*q for mid, p in seal(config, i) for end, q in seal(mid, j)}

    for config in product(product(states, tests, [()]), repeat=2):
        out = run(config, 0, 1)
        assert out == run(config, 1, 0) and sum(out.values()) == 1
    print("Toy: 6 supports, 24 relabelings, 324 seal diamonds. Enlarged menu admits XY.")


def square_and_bell():
    corners = tuple(product(PM, repeat=2))
    def add(x, y):
        return tuple(a+b for a, b in zip(x, y))

    sym = [p for p in permutations(corners) if add(p[0], p[3]) == add(p[1], p[2])]
    assert len(sym) == 8
    assert max(abs(a*(c+d)+b*(c-d)) for a, b, c, d in product(PM, repeat=4)) == 2
    chsh = 0
    for x, y in product(BIT, repeat=2):
        p = {(a, b): Q(int(a ^ b == x*y), 2) for a, b in product(BIT, repeat=2)}
        assert all(sum(p[u, v] for v in BIT) == sum(p[v, u] for v in BIT) == Q(1, 2)
                   for u in BIT)
        chsh += (-1)**(x*y) * sum((-1)**(a+b)*w for (a, b), w in p.items())
    assert chsh == 4
    # On |Phi+>, the XZ correlator is the Euclidean dot product. Multiply
    # Bob's axes by sqrt(2), keeping the calculation integral.
    bob = ((1, 1), (1, -1))
    assert all(sum(t*t for t in v) == 2 for v in bob)
    numerator = sum((-1)**(x*y)*bob[y][x] for x, y in product(BIT, repeat=2))
    assert numerator == 4 and Q(numerator**2, 2) == 8
    # Square retract of the Cartesian product of two 3-balls,
    # including a rational 3-4-5 local rotation and its inverse.
    def embed(x, y):
        return (x, 0, 0, y, 0, 0)

    def turn(v, sign):
        x, y, z = v
        return (Q(3*x-4*sign*y, 5), Q(4*sign*x+3*y, 5), z)

    for x, y in corners:
        t = embed(x, y)
        assert (t[0], t[3]) == (x, y)
        assert turn(turn(t[:3], 1), -1) == t[:3]
    assert add(embed(-1, -1), embed(1, 1)) == add(embed(1, -1), embed(-1, 1))
    print("Square: 8 symmetries. CHSH local 2, Bell squared 8, PR 4. Square retract checked.")


def signs():
    # Each double flip is a proper rotation. Common characters can survive
    # projection only when the singleton is the complementary third axis.
    for d in range(2, 17):
        axes = range(d)
        flips = list(combinations(axes, 2))
        vectors = {i: tuple(-1 if i in f else 1 for f in flips) for i in axes}
        matches = {(i, j, k) for i, j in flips for k in axes
                   if tuple(a*b for a, b in zip(vectors[i], vectors[j])) == vectors[k]}
        assert matches == ({(0, 1, 2), (0, 2, 1), (1, 2, 0)} if d == 3 else set())
        # Stream B's first generator at a rational angle (cos,sin)=(4/5,3/5).
        # Input a=e1,b=e2. Read u=-e1,v=-e2. The other plane is idle.
        c, s = Q(4, 5), Q(3, 5)
        assert c*c+s*s == 1
        a, b = [1]+[0]*(d-1), [0, 1]+[0]*(d-2)
        T = [[x*y for y in b] for x in a]
        a[0], T[0][1] = c*a[0]+s*T[0][1], c*T[0][1]-s*a[0]
        b[0], T[1][0] = c*b[0]+s*T[1][0], c*T[1][0]-s*b[0]
        assert (1-a[0]-b[1]+T[0][1])/4 == -Q(3, 10)
    print("Axes 2..16: sign overlap only at 3. Canonical bad plane gives -3/10 even at 3.")


if __name__ == "__main__":
    toy()
    square_and_bell()
    signs()
