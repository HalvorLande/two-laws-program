"""A17.2. Exact Lie brackets, 4D quaternion controls and response ranks."""
from fractions import Fraction as F
from itertools import combinations, permutations, product


def basis(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def scale(a, x):
    return tuple(a*t for t in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def transpose(A):
    return tuple(zip(*A, strict=True))


def act(A, x):
    return tuple(dot(row, x) for row in A)


def mul(A, B):
    return transpose(tuple(act(A, x) for x in transpose(B)))


def diff(A, B):
    return tuple(tuple(x-y for x, y in zip(a, b, strict=True)) for a, b in zip(A, B, strict=True))


def bracket(A, B):
    return diff(mul(A, B), mul(B, A))


def rank(A):
    a = [list(map(F, row)) for row in A]
    r = 0
    for j in range(len(a[0])):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[p], a[r] = a[r], a[p]
        a[r] = [x/a[r][j] for x in a[r]]
        for i in range(r+1, len(a)):
            a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def planes(d):
    E = basis(d)
    return {(i, j): tuple(tuple(E[i][a]*E[j][b]-E[j][a]*E[i][b]
                               for b in range(d)) for a in range(d))
            for i, j in permutations(range(d), 2)}


def lie():
    for d in range(2, 9):
        J = planes(d)
        for i, j, k in permutations(range(d), 3):
            assert bracket(J[i, j], J[j, k]) == J[i, k]
        signs = [s for s in product((1, -1), repeat=d) if s.count(-1) % 2 == 0]
        pairs = list(combinations(range(d), 2))
        chi = {p: tuple(s[p[0]]*s[p[1]] for s in signs) for p in pairs}
        for p, q in product(pairs, repeat=2):
            same = p == q or (d == 4 and len(set(p+q)) == 4)
            assert dot(chi[p], chi[q]) == len(signs)*int(same)
        print("D", d, "| planes", len(pairs), "| distinct characters", len(set(chi.values())))


def quat(x, y):
    a, b, c, d = x
    w, i, j, k = y
    return (a*w-b*i-c*j-d*k, a*i+b*w+c*k-d*j,
            a*j-b*k+c*w+d*i, a*k+b*j-c*i+d*w)


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


def rot(q, x):
    return quat(quat(q, x), conj(q))


def chiral():
    e, i, j, k = E = basis(4)
    left = lambda q: transpose(tuple(quat(q, x) for x in E))
    right = lambda q: transpose(tuple(quat(x, conj(q)) for x in E))
    L, R = [[action(q) for q in (i, j, k)] for action in (left, right)]
    assert rank([sum(A, ()) for A in L+R]) == 6
    for A in L+R:
        assert transpose(A) == tuple(scale(-1, row) for row in A)
    for a, b in product(range(3), repeat=2):
        assert not any(sum(bracket(L[a], R[b]), ()))
    for sector in (L, R):
        for a in range(3):
            assert bracket(sector[a-2], sector[a-1]) == tuple(scale(2, row) for row in sector[a])
    # Diagonal stabilizer spans the whole rotation algebra after either projection.
    assert all(act(mul(left(q), right(q)), e) == e for q in E)
    assert rot(j, i) == scale(-1, i)
    h = lambda x: rot(x, i)
    q = (F(3, 5), F(4, 5), 0, 0)
    assert dot(q, q) == 1 and h(q) == h(e) and q != e
    for x in (*E, q):
        for y in (*E, q):
            assert h(quat(y, x)) == rot(y, h(x))
    # Failure under full SO(4): right action has trivial left projection.
    assert h(act(right(j), e)) == scale(-1, h(e))
    print("4D | commuting simple triples, full stabilizer image, Hopf failure under right action")


def table(xs, ys, prob):
    neg = lambda x: scale(-1, x)
    return tuple(tuple(F(1, 2)*(prob(x, y)-prob(neg(x), y)-prob(x, neg(y))+prob(neg(x), neg(y)))
                       for y in ys) for x in xs)


def operational():
    born = lambda x, y: F(1, 2)*(1+dot(x, y))
    composite = lambda x, y: F(1, 4)*(1+dot(x, y))**2
    for d in range(2, 9):
        E = basis(d)
        assert table(E, E, composite) == E
        assert rank(table(E, E, composite)) == d
    assert table(basis(3), basis(3), born) == basis(3)
    # A latitude spans R^3 linearly but its antipodal responses have rank two.
    X = (*basis(2), (F(3, 5), F(4, 5)))
    quarter = lambda x: (-x[1], x[0])
    lat = lambda x: (F(3, 5)*x[0], F(3, 5)*x[1], F(4, 5))
    assert rank([lat(x) for x in X]) == 3
    X6 = X + tuple(map(quarter, X))
    for f, expected in ((lat, 2), (lambda x: (0, 0, 1), 0)):
        A = table(X6, X6, lambda x, y: born(f(x), f(y)))
        assert rank(A) == expected
        J = tuple(tuple(-row[3+i] if i < 3 else row[i-3] for i in range(6)) for row in basis(6))
        assert mul(J, A) == mul(A, J)
    # Hidden lab axes encode an extra coordinate noncovariantly.
    def bad(x):
        c, s = x
        return (F(c, 2), F(s, 2), F(4*c**3-3*c, 2))
    assert rank(table(X, X, lambda x, y: born(bad(x), bad(y)))) == 3
    assert dot(bad(X[0]), bad(X[0])) != dot(bad(X[2]), bad(X[2]))
    # 4D rank obstruction at arbitrary contrast angle, including zero diagonal.
    E = basis(4)
    for t in (F(3, 5), F(1)):
        u = F(4, 5) if t != 1 else F(0)
        Y = tuple(tuple(t*x+sign*u*y for x, y in zip(e, E[3]))
                  for e in E[:3] for sign in (1, -1))
        # Last pair uses axes 4 and 1.
        Y += tuple(tuple(t*x+sign*u*y for x, y in zip(E[3], E[0])) for sign in (1, -1))
        for g in (lambda z: z, lambda z: z*(1-z*z)):
            A = table(E, Y, lambda x, y: F(1, 2)*(1+g(dot(x, y))))
            avg = tuple(tuple(F(row[2*i]+row[2*i+1], 2) for i in range(4)) for row in A)
            assert avg == tuple(scale(g(t), row) for row in E)
            assert rank(avg) == 4*int(g(t) != 0)
    # Exact boundary of diagonal dominance. Mixed tetrahedral preparations.
    tetra = tuple(scale(F(1, 2), x) for x in product((-1, 1), repeat=3) if x.count(-1)%2 == 0)
    B = table(tetra, tetra, born)
    assert rank(B) == 3
    assert all(row[i] == F(3, 4) and sum(map(abs, row)) == F(3, 2) for i, row in enumerate(B))
    print("response ranks | qubit 3, latitude 2, scalar 0, broken covariance 3, composite D=2..8")


if __name__ == "__main__":
    assert __debug__
    lie()
    chiral()
    operational()
