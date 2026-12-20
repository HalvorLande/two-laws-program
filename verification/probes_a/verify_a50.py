"""Tick 20. Exact algebra and inequality checks for a50.md, then a numerical audit."""
from fractions import Fraction as Q
import sympy as sp


def algebra():
    h, r, v, t, z, b = sp.symbols("h r v t z b", positive=True)
    C = (3+r)*h**2 - r**2/12 + h*v
    g = r**2/(12*h)-h*r-3*h
    assert sp.simplify(C.subs(v, g)) == 0
    assert sp.expand(g-(r-6*h**2)**2/(12*h)+3*h+3*h**3) == 0
    assert sp.simplify((g-g.subs(r, 0)).subs(r,b*z*t).subs(h,b*t**2/96)
                       - b*(8*z**2-b*t**3*z/96)) == 0
    mat = sp.Matrix([[3,-1],[-6,3]])/36
    assert mat.inv() == sp.Matrix([[36,12],[72,36]])
    # Exact rest linearization in the unrestricted evolution variables, mu=1.
    jac = sp.Matrix([[(1-sp.cos(t))/6, (sp.sin(t)-t)/6],
                     [-sp.sin(t)/6, (1-sp.cos(t))/6]])
    assert sp.simplify(jac.det()-(2-2*sp.cos(t)-t*sp.sin(t))/36) == 0
    assert jac.det().series(t,0,7).removeO().expand() == t**4/432-t**6/6480
    assert jac.subs(t,2*sp.pi).rank() == 1
    u = sp.Symbol("u")
    assert sp.expand((u-sp.Rational(8,3))/6-4*u/6+u/2+sp.Rational(4,9)) == 0
    for x in ((sp.sqrt(21)-3)/2, sp.Integer(3)):
        assert sp.simplify(x**3/12-x+sp.Rational(3,4)) == 0
        assert sp.simplify(1-x**2/4) != 0
    print("constraint, scaled inverse, exact rest Jacobian, spatial jets and turns OK")


def bounds():
    # Each majorant increases with t. Test the largest allowed t.
    t = Q(1,1024)
    assert max(8+Q(2,6),2,14)*t < 1
    D = 6*t+6*t**3+t*t
    E = D/36 + 8*t/(12*(1-8*t))
    e = 2*E/(1-D)
    assert D < 1 and Q(1,6)+8*t < 1
    assert e < Q(1,500) and 108*e < Q(1,4)
    assert 1/(1-2*t) < 2
    assert 2*(Q(1,12)+Q(1,36)+e) < Q(1,4)
    assert Q(1,6)+Q(1,12)+e < Q(1,2)
    print(f"uniform inverse e <= {float(e):.8f} (rounded), beta < 1/4")
    # For each channel, enclose the signs for ALL 0 < b <= 1/2.
    for channel, lo, hi, envelope, other_limit in [
            ('H',Q(1,5),Q(3,10),Q(1),Q(1,10)),
            ('a',Q(3,10),Q(9,20),Q(2),Q(1,4))]:
        dmin = 8*lo**2-hi*t**3/192
        dmax = 8*hi**2
        assert dmin > Q(1,4) and max(hi,dmax) <= envelope
        assert dmax/2+3*t*t/192 < 1
        for z, sign in ((lo,-1),(hi,1)):
            if channel == 'H':
                signal = -z/6 + 8*z*z/12
            else:  # negative log a
                signal = -z/12 + 8*z*z/36
            assert sign*signal > envelope*e+hi*t**3/(192*12)
        other = (2*(hi/12+dmax/36+e*envelope) if channel == 'H'
                 else hi/6+dmax/12+e*envelope)
        assert other < other_limit
        print(channel,"collision bracket",lo,hi,"other coefficient <",other_limit)
    eps = Q(1,65536)
    da, dh = eps*t**3/128, eps*t**2/64
    diameter = (72*da/((1-2*t)*t**2)+36*dh/t)/(1-108*e)
    assert diameter < Q(8,5)*eps*t and diameter/32 < eps*t/20

    def bits(span, step):
        n = span/step
        assert n.denominator == 1 and n.numerator.bit_count() == 1
        return n.numerator.bit_length()-1

    sizes = (2*bits(2,2*eps), bits(2,da)+bits(4,dh), bits(2,da)+bits(4,da),
             bits(t*t/2,da)+bits(t,dh))
    assert sizes == (32,98,109,64)
    print("direct, separate steps, uniform step, residual bits", sizes)


def constrained_code():
    eps = Q(1,65536)
    # Max-norm arc length upper bounds, including rounding of each component.
    h = Q(1,10)
    assert 2+12*h+6*h**3 < Q(11,3)
    assert 2+2/(12*h) == Q(11,3)
    assert Q(11,3)/(Q(19,10)*eps)+2 < 2**17
    # Explicit separated packing, H=1/10.
    def point(x):
        return x, Q(5,6)*x**2-x/10-Q(3,10)
    xs = [Q(-1)+Q(i,40000) for i in range(8001)]
    xs += [Q(-4,5)+Q(9*i,290000) for i in range(1,58001)]
    pts = list(map(point,xs))
    assert all(max(abs(x),abs(y)) <= 1 for x,y in pts)
    assert all(pts[i][1]-pts[i+1][1] > 2*eps for i in range(8000))
    assert all(xs[i+1]-xs[i] > 2*eps for i in range(8000,len(xs)-1))
    assert len(pts) == 66001 > 2**16
    print(len(pts),"separated states. Exact optimum with current H known = 17 bits")


def numerical_audit():
    # Diagnostic only. Independent scalar RK4, same rounded high-R branch as B51.
    def rhs(y):
        h,r,v = y
        return 2*h*h-r/6, -v, 3*h*v+r
    def step(y, k, dt):
        return tuple(x+dt*w for x,w in zip(y,k))
    for n in (200,800):
        dt = 0.05/n
        r = 482.0458
        y = (1.,r,r*r/12-r-3)
        for _ in range(n):
            a = rhs(y)
            b = rhs(step(y,a,dt/2))
            c = rhs(step(y,b,dt/2))
            d = rhs(step(y,c,dt))
            y = step(y,[(i+2*j+2*k+l)/6 for i,j,k,l in zip(a,b,c,d)],dt)
        assert 1.0174 < y[0] < 1.01741 and -162 < 1+y[1]/3 < -161
        print(f"B51 diagnostic n={n} H={y[0]:.8f} F={1+y[1]/3:.8f}")


if __name__ == "__main__":
    algebra()
    bounds()
    constrained_code()
    numerical_audit()
