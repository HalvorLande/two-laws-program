"""A18.2. Exact canonical variation on a periodic three-torus and local tensor tests."""
import sympy as s

t, u = s.symbols("t u")
J = range(3)
half = s.Rational(1, 2)


def mean(expr):
    # Normalized integral of a polynomial in t=cos(x) over a full period.
    poly = s.Poly(s.cancel(expr), t)
    return s.expand(sum(v*s.binomial(n, n//2)/2**n for (n,), v in poly.terms() if n % 2 == 0))


def weights(b, c, N, M, P):
    # Metric diag(exp(2q_i)). First take the variation at arbitrary q_i.
    # Q=q', W=q''. Curvatures k_ij in orthonormal planes, functions of x only.
    q = s.symbols("q:3")
    Q = s.symbols("Q:3")
    W = s.symbols("W:3")
    a = s.exp(-2*q[0])
    k01, k02 = [-a*(W[i]+Q[i]**2-Q[0]*Q[i]) for i in (1, 2)]
    k12 = -a*Q[1]*Q[2]
    ric = (k01+k02, k01+k12, k02+k12)
    R = sum(ric)
    # Now evaluate on (1,b(t),c(t)); u = dt/dx, u^2 = 1-t^2.
    vals = {q[0]: 0, q[1]: s.log(b), q[2]: s.log(c)}
    for i in J:
        z = vals[q[i]]
        vals[Q[i]] = u*s.diff(z, t)
        vals[W[i]] = (1-t*t)*s.diff(z, t, 2)-t*s.diff(z, t)

    def dx(z):
        return u*s.diff(z, t)

    def dxx(z):
        return (1-t*t)*s.diff(z, t, 2)-t*s.diff(z, t)

    def simplify(z):
        return s.cancel(s.expand(z).subs(u**2, 1-t*t))

    vol = b*c
    # Canonical momenta P_i=2 pi^i_i (no sum).
    # For P_i equal to the given profile, the velocity before trace subtraction is v_i.
    # Anti-symmetrize -N delta_M F + M delta_N F. Nondifferentiated
    # variations of volume, potential and kinetic energy cancel pointwise.
    basis = []
    for F in (R, R**2, sum(r*r for r in ric), s.Integer(1)):
        row = []
        for i in J:
            v = P/(2*vol)
            d1 = M*dx(N*v)-N*dx(M*v)
            d2 = M*dxx(N*v)-N*dxx(M*v)
            row.append(simplify(vol*(s.diff(F, Q[i]).subs(vals)*d1 +
                                     s.diff(F, W[i]).subs(vals)*d2)))
        basis.append(row)
    assert basis.pop() == [0, 0, 0]
    shift = N*dx(M)-M*dx(N)
    target = [simplify(P*(shift*vals[Q[i]]+(N*dxx(M)-M*dxx(N) if i == 0 else 0))) for i in J]
    return basis, target


def torus():
    # Expand the candidate products Aa,Aa*mu,Ac1,Ac1*mu,Ac2,Ac2*mu.
    expected = s.Matrix([1, half, 0, 0, 0, 0])
    rows, rhs = [], []
    for b, c in [(s.Integer(1), s.Integer(1)), (2+t, s.Integer(1)), (2+t, 3-t)]:
        for f in (s.Integer(1), t, t*t):
            P = (b*c)**3*f
            B, target = weights(b, c, s.Integer(1), t, P)
            for i in J:
                factors = [z for row in B for z in (row[i], -sum(row))]
                row = [mean(z) for z in factors]
                value = mean(target[i])
                assert (s.Matrix([row])*expected)[0] == value
                if s.Matrix(rows+[row]).rank() > len(rows):
                    rows.append(row)
                    rhs.append(value)
                    print("b,c,i,f =", (b, c, i, f), " | ", row, " -> ", value)
    X = s.Matrix(rows)
    print("independent moment rows", len(rows))
    assert X.shape == (6, 6) and X.det() == s.Rational(4851, 16)
    assert X.inv()*s.Matrix(rhs) == expected
    print("det", X.det(), "| Lorentzian solution", list(expected))
    # More general periodic lapses, and the blind homogeneous-lapse control.
    for N, M in [(1+t**2, t**3-t), (s.Integer(2), s.Integer(3))]:
        B, target = weights(2+t, 3-t, N, M, ((2+t)*(3-t))**3)
        for i in J:
            assert mean(B[0][i]-half*sum(B[0])-target[i]) == 0
        if not N.has(t):
            assert all(z == 0 for row in B for z in row) and not any(target)


def weak_control():
    # Flat torus, pi=diag(0,t,2t), Lambda=0, A=a=1, mu=5/9.
    # P_i = twice the corresponding momentum density. Only x dependence.
    one = s.Integer(1)
    mu = s.Rational(5, 9)
    pi = (s.Integer(0), t, 2*t)
    assert sum(x*x for x in pi)-mu*sum(pi)**2 == 0 and s.diff(pi[0], t) == 0
    B, target = weights(one, one, one, t, 2*t)
    assert mean(target[1]+2*target[2]) == 0
    defect = mean(B[0][1]+2*B[0][2]-3*mu*sum(B[0]))
    assert defect == -s.Rational(1, 3)
    print("mu=5/9 tested on H=D=0 data | normalized bracket", defect)


def tensor():
    # Hessian symbol of the Ricci variation and its adjoint, Frobenius pairing.
    I = s.eye(3)
    def symmetric(name):
        a, b, c, d, e, f = s.symbols(name+":6")
        return s.Matrix([[a, d, e], [d, b, f], [e, f, c]])

    h, X, B = map(symmetric, ("h", "x", "b"))
    Lh = half*(X*h+h*X-X.trace()*h-h.trace()*X)
    adj = half*(B*X+X*B-X.trace()*B-(B*X).trace()*I)
    assert s.expand((B*Lh-adj*h).trace()) == 0
    mu = s.Symbol("mu")
    C = adj-mu*adj.trace()*I
    assert all(s.expand(z) == 0 for z in
               C.subs(dict(zip(B, I))).subs(mu, half)-X)
    # Diffeomorphism-invariant momentum translation by the Einstein tensor.
    r = B.trace()
    G = B-half*r*I
    assert s.expand((G*G).trace()-half*G.trace()**2-(B*B).trace()+s.Rational(3, 8)*r**2) == 0
    print("Ricci Hessian pairing, GR symbol, curvature-square shift passed")


if __name__ == "__main__":
    assert __debug__
    tensor()
    weak_control()
    torus()