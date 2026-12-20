"""A52: fixed-volume shell, calibration and stress controls. Run with python -B -X utf8."""
from fractions import Fraction as Q
from itertools import product
import mpmath as mp
import sympy as s


def shell():
    x, mu, z, y = s.symbols("x mu z y", positive=True)
    integrand = z**2 / s.sqrt(1-2*mu/z)
    # Volume / (4 pi ell^3), including the inner Euclidean region.
    v = x**3/3 + s.integrate(s.series(integrand,mu,0,3).removeO(), (z,x,y))
    a, b = s.symbols("a b")
    p = s.expand(v.subs(y,1+a*mu+b*mu**2)-s.Rational(1,3))
    sol = s.solve([p.coeff(mu,i) for i in [1,2]], (a,b), dict=True)[0]
    assert s.simplify(2*sol[a]+1-x**2) == 0
    c2 = s.simplify(sol[a]**2+2*sol[b])
    assert s.simplify(c2+sol[a]**2+2*sol[a]+3*(1-x)) == 0
    for q, weight in [(0,1),(Q(1,4),Q(3,4)),(Q(1,2),Q(1,2)),(Q(9,16),Q(7,16)),
                      (Q(1,16),Q(15,16)),(Q(9,25),Q(16,25)),(Q(49,64),Q(15,64)),(1,0)]:
        assert s.simplify(-2*sol[a].subs(x,s.sqrt(q))-weight) == 0
    # Solve the full proper-volume equation, with no Taylor series in the root solver.
    mp.mp.dps = 48
    m = mp.mpf("1e-7")
    err = []
    for t in [mp.mpf(1)/2,1/mp.sqrt(2),mp.mpf(3)/4,mp.mpf(1)/4,mp.mpf(3)/5,mp.mpf(7)/8]:
        def area(g):
            def residual(R):
                return (t**3-1)/3+mp.quad(lambda r:r*r/mp.sqrt(1-2*g/r),[t,R])
            R = mp.findroot(residual, (1-g,1+g))
            assert t < R and abs(residual(R)) < mp.mpf("1e-40")
            return R*R-1
        # Only positive masses. Cancel the first error term of the difference quotient.
        u, w = area(m), area(m/2)
        err.append(abs((4*w-u)/m + 1-t*t))
        assert abs((2*u-4*w)/m**2 - s.lambdify(x,c2,"mpmath")(t)) < mp.mpf("1e-5")
    assert max(err)<mp.mpf("1e-12")
    print("6 nonlinear volume roots at two masses, linear weight error",mp.nstr(max(err),5))


def profile():
    r, L, G, rho, j = s.symbols("r L G rho j", positive=True)
    mass = s.integrate(4*s.pi*r**2*(rho+j*r**2),(r,0,r))
    area = -8*s.pi*G/L*s.integrate(r*mass,(r,0,L))
    modular = s.integrate(4*s.pi*r**2*(rho+j*r**2)*(L**2-r**2)/(2*L),(r,0,L))
    assert s.simplify(area+8*s.pi*G*modular) == 0
    frac = s.simplify(area.subs(j,0)/(4*s.pi*L**2))
    assert s.simplify(frac+L**2*8*s.pi*G*rho/15) == 0
    assert s.simplify(frac+L**2*8*s.pi*G*rho/30) != 0
    assert s.simplify(s.diff(s.diff(L*modular,L)/L,L)-s.diff(mass.subs(r,L),L)) == 0
    # Independent shell accumulation with nonuniform spacings and zero masses.
    widths = [1,3,5,7,9]
    for ms in product(range(4),repeat=len(widths)):
        vol = sum(d*sum(ms[:i+1]) for i,d in enumerate(widths))
        adj = sum(m*sum(widths[i:]) for i,m in enumerate(ms))
        assert vol == adj
    print("1024 stacks, profile inversion, dA/A coefficient -1/15 OK")


def flat():
    # Calibrated area A0=3, radii L,2L,4L. cLog is c ln 2, B includes the UV convention.
    eta, cLog, B, A0 = Q(7,11), Q(5,8), Q(17,9), Q(3)
    def S(i):
        return eta*A0*4**i-i*cLog+B
    est = (S(2)-2*S(1)+S(0))/(9*A0)
    chat = 3*A0*est-S(1)+S(0)
    assert (est,chat)==(eta,cLog)
    assert S(3) == 64*A0*est-3*chat+S(0)-A0*est
    assert (S(1)-S(0))/(3*A0) != eta
    assert S(0)/A0 != eta
    # Same three measurements cannot reject an arbitrary additional area term.
    for i in range(4):
        A = A0*4**i
        extra = (A-A0)*(A-4*A0)*(A-16*A0)
        assert (extra==0)==(i<3)
    # Same complete flat curve, different fixed-volume slopes.
    A, V, c, beta = s.symbols("A V c beta", positive=True)
    ref = 4*s.pi*(3*V/(4*s.pi))**s.Rational(2,3)
    area_log = eta*A-c*s.log(A/(4*s.pi))/2
    vol_log = eta*A-c*s.log(ref/(4*s.pi))/2
    rival = vol_log+beta*(A-ref)
    assert s.simplify((area_log-rival).subs(A,ref))==0
    assert s.simplify(s.diff(area_log-rival,A)+c/(2*A)+beta)==0
    # Flat optical scale is shared. Hold out a second radius and an independent source.
    for scale in (Q(1,2),Q(2),Q(73,10)):
        assert eta/scale**2*(A0*scale**2)==eta*A0
        assert scale**4*(Q(5,3)/scale**4)==Q(5,3)
    # A local extrinsic-curvature rival adds a constant-in-shell term.
    W = [Q(3,4),Q(7,16),Q(16,25)]
    slope, offset = Q(11,7), Q(2,9)
    ys = [slope*w+offset for w in W]
    fit = (ys[1]-ys[0])/(W[1]-W[0])
    assert fit==slope and ys[0]+fit*(W[2]-W[0])==ys[2]
    assert ys[0]/W[0]!=ys[1]/W[1]
    print("three-radius fit, held-out entropy, indistinguishable flat curves, shell intercept OK")


def overlap():
    # Strip 2 pi/hbar by choosing units. Assume a common detector gain unless varied.
    eta, beta, c = Q(7,11), Q(2,15), Q(1,5)
    def reading(A, rho, X, gain=1):
        return gain*(rho+X)/(eta+beta-c/(2*A))
    def inverse_slope(A, X, gain=1):
        return Q(3,2)/(reading(A,2,X,gain)-reading(A,Q(1,2),X,gain))
    Z = [inverse_slope(a,x) for a,x in [(3,Q(1,9)),(12,Q(4,5)),(48,Q(3,8))]]
    inferred = (4*Z[1]-Z[0])/3
    assert inferred==eta+beta and inferred!=eta
    assert (4*Z[2]-Z[1])/3 == inferred
    assert 2*3*(inferred-Z[0])==c
    assert inverse_slope(3,Q(1,9),2)==Z[0]/2
    # One energy at a site cannot distinguish changed slope from changed offset.
    assert reading(3,2,Q(1,9),2)==reading(3,2,Q(20,9))
    assert reading(3,1,Q(1,9),2)!=reading(3,1,Q(20,9))
    print("held-out observer-pair calibration, missing comparison and detector-gain controls OK")


def stress():
    L, U, Z, k, a, d, h = s.symbols("L U Z k a d h", positive=True)
    def rich(f):
        return s.expand_log((4*f.subs(L,L/2)-f)/3,force=True).expand()
    assert s.simplify(rich(U+Z+a*L**2+d*L**4)-(U+Z-d*L**4/4))==0
    assert s.simplify(rich(s.log(L))-(s.log(L)-4*s.log(2)/3))==0
    assert s.simplify(rich(L**2*s.log(L))+L**2*s.log(2)/3)==0
    assert s.simplify(rich(1/L)-7/(3*L))==0
    assert s.simplify(rich(L**h)-(4/2**h-1)*L**h/3)==0
    # Three radii can also remove one normalized leading log and L^2 simultaneously.
    f = U+Z*s.log(L)+a*L**2
    assert s.simplify(s.expand_log((f-5*f.subs(L,L/2)+4*f.subs(L,L/4)),force=True)
                      +3*Z*s.log(2))==0
    # Constant scalar shifts disappear in same-point observer differences.
    assert s.simplify((k*(U+Z)-k*(d+Z))/(U-d)-k)==0
    assert 1+Q(1,4)*(1-3*Q(0))==Q(5,4)
    assert 1+Q(1,4)*(1-3*Q(1,3))==1
    assert 1+Q(1,2)*(1-3*Q(0))==Q(3,2)
    print("Richardson stress, log, power-law leakage and same-point difference controls OK")


if __name__ == "__main__":
    shell()
    profile()
    flat()
    overlap()
    stress()
