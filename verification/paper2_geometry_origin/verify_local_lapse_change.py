"""A20.1. Symbolic cone and constraint tests, plus numerical elliptic comparison."""
import numpy as np
import sympy as s


def cones():
    X, z, y = s.symbols("X z y", real=True)
    for sign in (1, -1):
        # sign +1 for the subluminal DBI branch, -1 for its opposite.
        L = sign*(1-s.sqrt(1-2*sign*X))
        f = sign*(s.sqrt((1+sign*y**2)*(1+sign*z))-1)
        assert s.simplify(2*f.diff(y)*f.diff(z)-y) == 0
        cs2 = s.simplify(L.diff(X)/(L.diff(X)+2*X*L.diff(X, 2)))
        assert s.expand(cs2-(1-2*sign*X)) == 0
        v = s.Rational(4, 5)
        background = v*v/2
        momentum = v*L.diff(X).subs(X, background)
        assert s.simplify(f.subs({z: 0, y: momentum}) -
                          (momentum*v-L.subs(X, background))) == 0
        assert s.simplify(f.diff(y).subs({z: 0, y: momentum})-v) == 0
        print("branch", sign, "| y =", momentum, "| speed squared", cs2.subs(X, background))


def symbolic():
    # b = shear, d = phi'/2, squared amplitudes initially sum to one.
    q, u = s.symbols("q u", nonnegative=True)
    b2 = q*(1+u*(1-q))
    d2 = (1-q)*(1-u*q)
    assert s.expand(b2+d2-1) == 0
    assert s.expand(3+2*b2-s.Rational(5, 9)*9+2*d2) == 0
    assert s.expand((3-2*d2)-(1+2*q)-2*u*q*(1-q)) == 0
    print("exact H=0 | Delta V = 2 u q (1-q)")


def periodic(n):
    x = 2*np.pi*np.arange(n)/n
    a = np.sin(x)
    r = np.sqrt(6+np.cos(2*x))
    b, d = np.sqrt(5)*a/r, np.sqrt(7)*np.cos(x)/r
    # C-infinity bump, identically zero outside pi/6 < x < 5pi/6.
    active = a > 0.5
    u = np.zeros_like(a)
    u[active] = 0.5*np.exp(2-1/(a[active]-0.5))
    b1 = b*np.sqrt(1+u*d*d)
    d1 = d*np.sqrt(1-u*b*b)
    assert np.max(abs(2*b1*b1+2*d1*d1-2)) < 1e-13
    assert abs(np.mean(d1)) < 1e-14
    assert np.all(d1[~active] == d[~active]) and np.all(b1[~active] == b[~active])
    V, V1 = 3-2*d*d, 3-2*d1*d1
    assert np.all(V1 >= V-1e-14) and np.max(V1-V) > 0.01
    e = np.eye(n)
    minus_d2 = (2*e-np.roll(e, 1, 0)-np.roll(e, -1, 0))*(n/(2*np.pi))**2
    def solve(potential):
        return np.linalg.solve(minus_d2+np.diag(potential), np.full(n, 11/6))
    N, N1 = solve(V), solve(V1)
    assert np.all(N > N1) and np.min(N1) > 0
    print("grid", n, "| delta V(0)", V1[0]-V[0], "| N(0)-N1(0)", round(N[0]-N1[0], 9))
    return N[0]-N1[0]


if __name__ == "__main__":
    assert __debug__
    cones()
    symbolic()
    results = [periodic(n) for n in (64, 128, 256, 512)]
    assert abs(results[-1]-results[-2]) < 1e-5
