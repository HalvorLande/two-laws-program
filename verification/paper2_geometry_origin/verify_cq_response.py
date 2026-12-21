"""Exact finite CQ controls, using rational probabilities and amplitudes."""
from fractions import Fraction as F
from itertools import product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def moment(q, p):
    m = dot(q,p)
    return m, sum(w*(x-m)**2 for x,w in zip(q,p,strict=True))


def test_bound(q, u, v):
    # u and v are the nonnegative square roots of flag likelihoods.
    assert dot(u,u) == dot(v,v) == 1
    a, va = moment(q, [x*x for x in u])
    b, vb = moment(q, [x*x for x in v])
    B = dot(u,v)
    lhs = (a-b)**2 * B**2
    # Exact square-root comparison with (sqrt(va)+sqrt(vb))^2 (1-B^2).
    gap = lhs - (va+vb)*(1-B**2)
    assert gap <= 0 or gap**2 <= 4*va*vb*(1-B**2)**2
    assert lhs <= 2*(va+vb)*(1-B**2)


def ternary():
    # Stereographic rational octant of the unit sphere, including zeros.
    roots = set()
    for i,j in product(range(7),repeat=2):
        d = 36+i*i+j*j
        if d <= 72:
            roots.add((F(12*i,d), F(12*j,d), F(72-d,d)))
    for q,u,v in product(((-2,1,4),(-1,0,0),(0,0,0)),roots,roots):
        test_bound(q,u,v)
    print('Three-flag moment checks:',3*len(roots)**2)


def symmetric():
    # K+ = diag(m,n)/sqrt(m^2+n^2), K- reversed.
    # Check the CP channel on every real matrix unit (also a complex basis).
    count = 0
    for m in range(1,41):
        for n in range(m+1):
            d = m*m+n*n
            eta, B = F(m*m-n*n,d), F(2*m*n,d)
            p = (F(m*m,d),F(n*n,d))
            mean, var = moment((1,-1),p)
            assert mean == eta and var == B*B and B*B + eta*eta == 1
            for i,j in product(range(2),repeat=2):
                scale = sum(F(k[i]*k[j],d) for k in ((m,n),(n,m)))
                assert scale == (1 if i == j else B)
            assert (2*mean*B)**2 == 4*var*(1-B**2)
            if (m,n) == (3,1):
                assert (eta,var,(1+B)/2) == (F(4,5),F(9,25),F(4,5))
            count += 1
    print('Binary saturation checks:',count,'B11 eta=4/5, variance=9/25, F=4/5')


def fixed_response():
    # q in {-a,+a}, E[q|0,1] = +/-h. Coupling g=1.
    # Use secant loss rate G=(1-B)/h and variance rate D=Var/(2h).
    # Fix h=1/k^2 and stereographic t=s/k in the binary family.
    for s in (1,2,4):
        prev = None
        for k in (8,16,32,64,128):
            t, h = F(s,k), F(1,k*k)
            eta, B = 2*t/(1+t*t), (1-t*t)/(1+t*t)
            a = h/eta
            mu, var = moment((a,-a),((1+eta)/2,(1-eta)/2))
            assert mu == h and var == h*h*B*B/(1-B*B)
            D, G = var/(2*h), (1-B)/h
            assert G == 2*s*s/(1+t*t) and D == (1-t*t)**2/(8*s*s)
            assert G*D == B*B/(2*(1+B))
            if prev is not None:
                assert prev < G*D < F(1,4)
            prev = G*D
        print('Fixed drift limits: Gamma =',2*s*s,'D =',F(1,8*s*s),'product = 1/4')


def controls():
    # Correlation-only signal. Joint count order (flag, output bit).
    z,x = (1,0,0,1),(0,1,1,0)
    def margins(t):
        a,b,c,d = t
        return (a+b,c+d),(a+c,b+d)
    assert margins(z) == margins(x)
    assert F(sum(abs(a-b) for a,b in zip(z,x)),4) == 1
    # Same data dephasing channel via a random public Z kick. Undo it.
    for i,j in product(range(2),repeat=2):
        p = F(1,5)
        sign = (-1)**(i+j)
        assert 1-p+p*sign == (1 if i==j else F(3,5))
        assert 1-p+p*sign*sign == 1
    # Memory matters. A hidden fixed phase applied twice cancels, while
    # fresh independent phase draws multiply the one-step visibility.
    assert F(4,5)*1 + F(1,5)*(-1)**2 == 1 != F(3,5)**2
    print('Joint-only signal, correctable random phase, hidden memory controls passed.')


if __name__ == '__main__':
    symmetric()
    ternary()
    fixed_response()
    controls()
