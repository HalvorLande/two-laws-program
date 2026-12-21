"""Exact A19.1 tests. SymPy, no floating-point tolerances."""
import sympy as s

I = s.eye(3)
half = s.Rational(1, 2)


def symmetric(name):
    a, b, c, d, e, f = s.symbols(name+":6")
    return s.Matrix([[a, d, e], [d, b, f], [e, f, c]])


def check(matrix):
    assert all(s.cancel(z) == 0 for z in matrix)


def radar():
    c, L = s.symbols("c L", positive=True)
    m, w = s.symbols("s w")
    send = L*(c*m-1)/(c-w)
    receive = L*(c*m+1)/(c+w)
    assert s.factor(send+receive-2*L*(c*c*m-w)/(c*c-w*w)) == 0
    assert s.solve(send+receive, w) == [c*c*m]
    print("radar tilt | speed 1 -> s | speed 2 -> 4s")


def quadratic():
    alpha, beta, r, p = s.symbols("alpha beta r p", positive=True)
    d = s.Matrix(s.symbols("d:3"))
    B = symmetric("b")  # inverse matter metric
    H = alpha*p**2/(2*r)+beta*r*d.dot(B*d)/2
    flux = s.diff(H, p)*s.Matrix([s.diff(H, z) for z in d])
    check(flux-alpha*beta*p*B*d)
    E = s.Matrix(s.symbols("e:3"))
    i, j, k = s.symbols("i j k")
    F = s.Matrix([[0, i, j], [-i, 0, k], [-j, -k, 0]])
    raised = B*F*B
    HE = alpha*E.dot(B.inv()*E)/(2*r)
    HB = beta*r*(F.T*raised).trace()/4
    V = s.Matrix([s.diff(HE, z) for z in E])
    a, b, c = [s.diff(HB, z) for z in (i, j, k)]
    flux_em = s.Matrix([[0, a, b], [-a, 0, c], [-b, -c, 0]])*V
    check(flux_em-alpha*beta*B*F*E)
    # Joint independent point probes span all three momentum currents.
    for n in range(3):
        e, f = I[:, n], I[:, (n+1) % 3]
        assert (e*f.T-f*e.T)*f == e
    ginv = s.diag(1, 2, 3)
    v = s.Matrix([1, 2, 0])
    o, h = s.symbols("Omega gamma")
    mismatch = alpha*beta*(o*ginv+h*v*v.T)-ginv
    assert s.solve(list(mismatch), (o, h), dict=True) == [{o: 1/(alpha*beta), h: 0}]
    print("scalar and Maxwell | flux = alpha beta h^-1 J | disformal residual detected")


def nonlinear():
    y, z = s.symbols("y z", real=True, nonnegative=True)
    h = s.sqrt((1+y*y)*(1+z))-1
    assert s.simplify(2*h.diff(y)*h.diff(z)-y) == 0
    speed2 = s.simplify((2*h.diff(z)*h.diff(y, 2)).subs(z, 0))
    assert s.simplify(speed2-1/(1+y*y)) == 0
    # Flat homogeneous constraint data, gravitational pi^i_j=(2/3) delta^i_j.
    y0 = s.Rational(4, 3)
    assert h.subs({z: 0, y: y0})+3*s.Rational(2, 3)**2-half*2**2 == 0
    assert speed2.subs(y, y0) == s.Rational(9, 25)
    print("nonlinear scalar | exact shift, H=D=0 slice | sound speed squared 9/25 vs 1")


def nonminimal():
    # Normal coordinates at one point. X is Hessian N, u=grad N, d=grad phi.
    X, pi = symmetric("x"), symmetric("p")
    u, d = [s.Matrix(s.symbols(n+":3")) for n in ("u", "d")]
    p, f, k, h = s.symbols("p f k h", nonzero=True)
    P = p-k*pi.trace()
    vpi = (2*pi-pi.trace()*I-k*P*I)/f
    vp = P/f
    # Lapse derivative parts of delta(-f R), delta(2 Laplacian f).
    df = f*k*d
    cross = u*df.T+df*u.T
    Rg = -f*(X-X.trace()*I)-cross+2*u.dot(df)*I
    Lg = cross-u.dot(df)*I
    Lphi = 2*f*k*X.trace()
    gradphi = -h*u.dot(d)
    val = ((Rg+Lg)*vpi).trace()+(Lphi+gradphi)*vp
    target = -2*(X*pi).trace()-p*u.dot(d)
    defect = s.factor(val-target)
    assert s.cancel(defect.subs(h, f*(1-3*k*k))) == 0
    assert s.cancel(defect-(1-3*k*k-h/f)*P*u.dot(d)) == 0
    # Bare -f R at constant phi changes only the gravity bracket coefficient.
    bare = (-f*(X-X.trace()*I)*(2*pi-pi.trace()*I)).trace()-p*u.dot(d)
    assert s.expand(bare-target+2*(f-1)*(X*pi).trace()) == 0
    print("nonminimal | bare f R mismatch | completed mixed Hamiltonian closes")


if __name__ == "__main__":
    assert __debug__
    radar()
    quadratic()
    nonlinear()
    nonminimal()
