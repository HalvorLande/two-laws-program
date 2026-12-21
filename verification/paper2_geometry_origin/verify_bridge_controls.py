"""A23. Check concrete witnesses behind the three B22 schema examples.
Scope: direction contrasts, first exchange and scalar flux. See three_labels.md.
"""
from fractions import Fraction as F
from itertools import product
import sympy as s


def compass():
    # Same internal two-qubit dynamics for either direction interface.
    I = s.eye(2)
    X = s.Matrix([[0, 1], [1, 0]])
    Y = s.Matrix([[0, -s.I], [s.I, 0]])
    Z = s.diag(1, -1)
    pauli = (X, Y, Z)
    XX = s.kronecker_product(X, X)
    U = (s.eye(4) - s.I*XX) / s.sqrt(2)
    assert U.H * U == s.eye(4) and s.simplify(U.det()) == 1
    psi = U[:, 0].reshape(2, 2)
    assert psi * psi.H == I/2  # maximally entangled from |00>
    for d in (2, 3):
        axes = pauli[:d]
        # p(x,y)-p(-x,y) on positive axes. All preparations are rank one.
        for A in axes:
            rho = (I+A)/2
            assert rho*rho == rho and rho.trace() == 1
        delta = s.Matrix([[s.trace(A*(I+B)/2) for B in axes] for A in axes])
        assert delta == s.eye(d)
        print("same SU(4) gate | direction axes", d, "| contrast rank", delta.rank())


def schedule():
    # Open cube, axes then parity, one visit per edge. All layers nonempty.
    vertices = tuple(product(range(3), repeat=3))
    layers = []
    for axis, parity in product(range(3), range(2)):
        edges = [(v, v[:axis]+(v[axis]+1,)+v[axis+1:]) for v in vertices
                 if v[axis] < 2 and v[axis] % 2 == parity]
        assert len(edges) == 9 and len({v for edge in edges for v in edge}) == 18
        layers.append(edges)
    assert len({e for layer in layers for e in layer}) == 54
    # A deterministic swap is a permutation of vertices. On all ones it
    # preserves the entire initial point mass, with zero entropy gain.
    z = dict(zip(vertices, vertices))
    for layer in layers:
        for v, w in layer:
            z[v], z[w] = z[w], z[v]
    assert set(z.values()) == set(vertices)
    # For the very first edge of the fresh kernel (p=1), each ticket
    # exchanges consecutive decompositions of the same total energy.
    states = tuple(product(range(4), repeat=2))
    tickets = [((x, y), (x+1, y-1)) for x, y in states if x < 3 and y > 0]
    assert len(tickets) == 9
    T = {u: dict.fromkeys(states, F(0)) for u in states}
    for a, b in tickets:
        assert sum(a) == sum(b)
        for u in states:
            v = b if u == a else a if u == b else u
            T[u][v] += F(1, 9)
    assert all(sum(T[u].values()) == sum(T[v][u] for v in states) == 1 for u in states)
    row = {v: p for v, p in T[1, 1].items() if p}
    assert row == {(0, 2): F(1, 9), (1, 1): F(7, 9), (2, 0): F(1, 9)}
    print("same six layers | swap on ones: point mass | fresh first edge:", row)


def cones():
    y, z = s.symbols("y z", real=True)
    at = {y: s.Rational(4, 3), z: 0}
    for f, expected in [((y*y + z)/2, 1),
                        (s.sqrt((1+y*y)*(1+z))-1, s.Rational(9, 25))]:
        assert s.simplify(2*s.diff(f, y)*s.diff(f, z)-y) == 0
        # Linearize Hamilton's equations at zero spatial gradient.
        speed2 = s.simplify((2*s.diff(f, z)*s.diff(f, y, 2)).subs(at))
        assert speed2 == expected
        # Homogeneous unit-coordinate-volume flat GR data with trace tau.
        tau = s.sqrt(6*f.subs(at))
        assert s.simplify(-tau**2/6 + f.subs(at)) == 0
        print("same scalar flux equation | trace", tau, "| speed squared", speed2)


if __name__ == "__main__":
    assert __debug__
    compass()
    schedule()
    cones()
