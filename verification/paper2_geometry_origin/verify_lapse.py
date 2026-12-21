"""A19.2. Symbolic lapse consistency and exact compact examples."""
import sympy as s


def consistency():
    x = s.Symbol("x")
    N, M, tau = [s.Function(n)(x) for n in ("N", "M", "tau")]
    # Integrate by parts in the arbitrary test lapse M via Euler derivative.
    density = tau*(N*M.diff(x, 2)-M*N.diff(x, 2))
    euler = density.diff(M)+density.diff(M.diff(x, 2)).diff(x, 2)
    expected = N*tau.diff(x, 2)+2*N.diff(x)*tau.diff(x)
    assert s.expand(euler-expected) == 0
    assert s.expand(N*euler-(N**2*tau.diff(x)).diff(x)) == 0
    # Local conformal flow delta g = f g, delta pi^ij = -f pi^ij.
    # T includes gravitational and scalar kinetic energy / sqrt(g).
    # G is the scalar gradient energy / sqrt(g).
    f, Lf, R, T, G, Lambda, mu, t, lapse, lap, e = s.symbols(
        "f Lf R T G Lambda mu t lapse lap e")
    vol = s.exp(3*e*f/2)
    ricci = s.exp(-e*f)*(R-2*e*Lf)  # valid through linear order
    varied = T/vol+vol*(-ricci+2*Lambda+s.exp(-e*f)*G)
    variation = varied.diff(e).subs(e, 0).expand()
    trace_dot = -lapse*variation.coeff(f)-lap*variation.coeff(Lf)
    tau_dot = trace_dot.subs(T, R-2*Lambda-G)-(1-3*mu)*lapse*t**2
    V = R-3*Lambda-G+(3*mu-1)*t**2/2
    assert s.expand(tau_dot-2*(-lap+V*lapse)) == 0
    shear2 = s.Symbol("S2")
    assert s.expand(V.subs({G: 0, R: shear2+(s.Rational(1, 3)-mu)*t*t+2*Lambda})
                    -(shear2+(mu-s.Rational(1, 3))*t*t/2-Lambda)) == 0
    print("consistency | first-order lapse condition then elliptic preservation passed")


def periodic():
    # Flat T^3 with one canonical massless scalar, p_phi=0, Lambda=0.
    x = s.Symbol("x", real=True)
    mu = s.Rational(5, 9)
    d = 6+s.cos(2*x)
    shear = s.sqrt(5)*s.sin(x)/s.sqrt(d)
    phi_prime = s.sqrt(28)*s.cos(x)/s.sqrt(d)
    pi = s.diag(1, 1+shear, 1-shear)
    G = phi_prime**2/2
    assert s.trigsimp(phi_prime.subs(x, x+s.pi)+phi_prime) == 0
    assert pi.trace() == 3 and pi.row(0).diff(x) == s.zeros(1, 3)
    assert s.trigsimp((pi*pi).trace()-mu*pi.trace()**2+G) == 0
    V = (3*mu-1)*pi.trace()**2/2-G
    assert s.trigsimp(V-(11-4*s.cos(2*x))/d) == 0
    N = d/6
    assert s.trigsimp(-N.diff(x, 2)+V*N) == s.Rational(11, 6)
    assert V.subs(x, 0) == 1 and V.subs(x, s.pi/2) == 3
    assert N.subs(x, 0) == s.Rational(7, 6) and N.subs(x, s.pi/2) == s.Rational(5, 6)
    print("H=D=0, tau=3 | variable lapse 5/6..7/6 gives tau_dot 11/3 | unit lapse fails")


def graph():
    # Finite energy analogy only. Compute the actual incidence matrices.
    n = 6
    D = s.zeros(n)
    for i in range(n):
        D[i, i], D[i, (i+1) % n] = -1, 1
    ones = s.ones(n, 1)
    for weights, nullity in [([1, 4, 9, 4, 1, 1], 1), ([1, 4, 0, 4, 1, 0], 2)]:
        A = D.T*s.diag(*weights)*D
        assert n-A.rank() == nullity and A*ones == s.zeros(n, 1)
        if nullity == 2:
            assert A*s.Matrix([1, 1, 1, 2, 2, 2]) == s.zeros(n, 1)
    A = D.T*D+s.eye(n)
    assert A.inv()*ones == ones
    B = A.copy()
    B[0, 0] += 1
    assert all(0 < r < 1 for r in B.inv()*ones)
    print("connected/zero-edge nullities 1/2 | one-site potential change affects all six values")


if __name__ == "__main__":
    assert __debug__
    consistency()
    periodic()
    graph()
