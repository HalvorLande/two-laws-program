"""A16.1. Direct Jordan dynamics. All fields use integers or Fraction, never floats."""
from fractions import Fraction as F
from itertools import product
import numpy as np

I = range(3)
L = 4
shape = (L,)*3
one = np.ones(shape, dtype=object)
zero = one * 0
rng = np.random.default_rng(1601)
a, dt = F(4, 5), F(1, 8)


def field(*axes):
    return rng.integers(-3, 4, (3,)*len(axes)+shape).astype(object)


def sym():
    t = field(3, 3)
    return t + t.swapaxes(0, 1)


def check(x, y=0):
    assert np.all(x == y)


def d(x, i, *indices):
    # extent 1/2 on every axis occurring oddly in the input tensor indices
    if indices.count(i) % 2:
        return x - np.roll(x, 1, i)
    return np.roll(x, -1, i) - x


def lap(x):
    return sum(d(d(x, i), i, i) for i in I)


def mat(f):
    return np.array([[f(i, j) for j in I] for i in I], dtype=object)


def iso(x):
    return mat(lambda i, j: x if i == j else zero)


def tr(h):
    return sum(h[i, i] for i in I)


def div(h):
    return np.array([sum(d(h[i, j], j, i, j) for j in I) for i in I], dtype=object)


def dv(b):
    return sum(d(b[i], i, i) for i in I)


def K(b):
    return mat(lambda i, j: d(b[j], i, j) + d(b[i], j, i))


def R(h):
    return dv(div(h)) - lap(tr(h))


def hess(f):
    return mat(lambda i, j: d(d(f, i), j, i))


def lapse(f):
    return hess(f) - iso(lap(f))


def G(h):
    return (K(div(h)) - mat(lambda i, j: lap(h[i, j]))
            - hess(tr(h)) - iso(R(h))) * F(1, 2)


def kin(p):
    return 2*p - iso(tr(p))


def inner(x, y):
    return (x*y).sum()


def operator_checks():
    # By translation symmetry one delta per input component spans all columns.
    e = zero.copy()
    e[0, 0, 0] = 1
    check(div(lapse(e)))
    g = sym()
    for i in I:
        b = field(3)*0
        b[i] = e
        check(R(K(b)))
        check(G(K(b)))
        assert inner(g, K(b)) == -2*inner(div(g), b)
        for j in range(i, 3):
            h = g*0
            h[i, j] = h[j, i] = e
            check(div(G(h)))
            check(R(kin(h)), 2*dv(div(h)))
            check(2*tr(G(h)), -R(h))
            assert inner(g, G(h)) == inner(G(g), h)
    assert inner(g, lapse(e)) == inner(R(g), e)
    for length in (4, 6, 7):
        modes = list(product(range(length), repeat=3))
        central = [k for k in modes if all(2*j % length == 0 for j in k)]
        stagger = [k for k in modes if all(j % length == 0 for j in k)]
        assert len(central) == (8 if length % 2 == 0 else 1)
        assert len(stagger) == 1
        print(length, "cubed | derivative null modes, centered/staggered", len(central), len(stagger))
    z = (-1)**np.indices(shape)[2].astype(object)
    check(np.roll(z, -1, 2) - np.roll(z, 1, 2))
    check(lap(z), -4*z)
    for diag, sign in [((1, -1, 0), 1), ((1, 1, 0), -1)]:
        h = iso(z)
        for i in I:
            h[i, i] *= diag[i]
        check(G(h), sign*2*h)  # lambda = 4
    b = field(3)*0
    b[2] = z
    assert np.any(tr(K(b)) != 0)
    check(R(K(b)))
    # Bad collocated recipe: all-forward shift and both divergences backward.
    wrong = 2*d(z, 2)
    defect = d(d(wrong, 2, 2), 2, 2) - lap(wrong)
    assert np.any(defect != 0)
    print("Impulse identities, adjoints, TT/trace signs, gauge and bad-stencil controls passed")


def step(h, pi, f, p, n, b, T):
    # Direct differentiation of the expanded Hamiltonian in staggered_adm.md.
    pi1 = pi + dt*(-G(h) + a*lapse(f) + lapse(n) + T*F(1, 2))
    p1 = p + dt*((1-3*a*a)*lap(f) + a*R(h) - 2*a*lap(n))
    u = p1 - a*tr(pi1)
    return h + dt*(kin(pi1) - a*iso(u) + K(b)), pi1, f + dt*u, p1


def run(case):
    z = (-1)**np.indices(shape)[2].astype(object)
    h, pi, f, p = iso(z)*0, iso(z)*0, zero, zero
    if case == "breathing":
        f = z
        h = -a*iso(z)
    if case in ("drift", "spoiled"):
        pi = sym()
    rho, P = zero, field(3)*0
    M0 = 2*div(pi)
    if case == "drift":
        assert np.any(dv(M0) != 0)
    for t in range(20):
        C = R(h) - 2*a*lap(f) - rho
        M = 2*div(pi) + P
        u = p - a*tr(pi)
        T = iso(z)*0 if case == "breathing" else sym()
        n, b = field(), field(3)
        P1 = P - dt*div(T)
        rho1 = rho - dt*dv(P1)
        if case == "spoiled":
            P1 = P1 + field(3)
            rho1 = rho1 + field()
        h1, pi1, f1, p1 = step(h, pi, f, p, n, b, T)
        C1 = R(h1) - 2*a*lap(f1) - rho1
        M1 = 2*div(pi1) + P1
        check(M1-M, P1-P+dt*div(T))
        check(C1-C, dt*dv(M1)-(rho1-rho+dt*dv(P1)))
        check(p1-a*tr(pi1)-u, dt*(lap(f)+a*(C+rho-tr(T))/2))
        if case in ("breathing", "sourced"):
            check(C1)
            check(M1)
        if case == "drift":
            check(C1, (t+1)*dt*dv(M0))
        if case == "breathing":
            check(lap(f1), -4*f1)
            check(R(h1), -8*a*f1)
            assert np.any(R(h1) != 0)
            if t == 0:
                check(f1, z*F(15, 16))
                # Omitting the trace coupling in h drift violates C.
                assert np.any(R(h1+dt*a*iso(p1-a*tr(pi1))) != R(h1))
        h, pi, f, p, rho, P = h1, pi1, f1, p1, rho1, P1
    print(case, "| 20 exact Jordan steps, residual identities passed")


if __name__ == "__main__":
    assert __debug__
    operator_checks()
    for test in ("sourced", "drift", "spoiled", "breathing"):
        run(test)
