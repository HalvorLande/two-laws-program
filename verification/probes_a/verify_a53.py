"""A53 exact checks. The geometric hypotheses and continuum proof are in a53.md."""
from fractions import Fraction as Q
from itertools import product
import sympy as s


def zero(expr):
    assert s.simplify(expr) == 0, expr


def displaced():
    L, d, r, m, u = s.symbols("L d r m u", positive=True)
    # Half the integral over z=cos(theta), primitive of 1/|r n - d e3|.
    for gap, mean in ((r-d,1/r),(d-r,1/d)):
        zero((r+d-gap)/(2*r*d)-mean)
    # Conformal linear metric h_ij=2 phi delta_ij. ubar enforces dV=0.
    inside = s.integrate(r**2*m/d,(r,0,d))+s.integrate(r*m,(r,d,L))
    ubar = -3*inside/L**2
    dR = ubar+m
    zero(dR + m*(1-d**2/L**2)/2)
    dphi = -m/L**2
    zero(8*s.pi*(dR+L**2*dphi) - 8*s.pi*(dR-m))
    # Independently differentiate the exact exterior functions on round cuts.
    t = s.Symbol('t')
    R = L+t*u
    A = 4*s.pi*R**2
    k = 2*s.sqrt(1-2*t*m/R)/R
    R2 = 2/R**2
    for I, expected in (
            (A,8*s.pi*L*u),
            (A*k,8*s.pi*(u-m)),
            (A*s.sqrt(2*R2),8*s.pi*u),
            (A*(1-k**2/(2*R2)),8*s.pi*L*m),
            (A*k**2,-32*s.pi*m/L),
            (A*R2,0)):
        zero(s.diff(I,t).subs(t,0)-expected)
    print("off-center monopole, fixed volume and six boundary derivatives OK")


def tide():
    z, r, L, p = s.symbols("z r L p", real=True, positive=True)
    P = (3*z**2-1)/2

    def lap(f):
        return s.diff((1-z*z)*s.diff(f,z),z)

    def sphere(f):
        return s.simplify(2*s.pi*s.integrate(f,(z,-1,1)))

    phi = p*r**2*P
    zero(s.diff(r**2*s.diff(phi,r),r)+lap(phi))
    zero(sphere(P))
    u = -s.integrate(phi,(r,0,L))
    psi = phi.subs(r,L)
    chi = psi+u/L
    Rdot = -2*(lap(chi)+2*chi)/L**2
    kdot = -(lap(u)+2*u)/L**2+2*s.diff(phi,r).subs(r,L)-2*psi/L
    zero(Rdot-16*p*P/3)
    zero(kdot-2*p*L*P/3)
    zero(sphere(Rdot))
    zero(sphere(kdot))
    # Orthogonal eigenvalue difference of the angular Hessian of u.
    diff = (1-z*z)*s.diff(u,z,2)
    norm2 = diff**2/(2*L**4)
    zero(L**2*sphere(norm2)-16*s.pi*p**2*L**4/15)
    zero(L**2*sphere(p*L*(1-z*z)/s.sqrt(2))-4*s.sqrt(2)*s.pi*p*L**3/3)
    rival_dot = Rdot*L**2/2-L*kdot
    zero(sphere(rival_dot))
    zero(L**2*sphere(P*rival_dot)-8*s.pi*p*L**4/5)
    # Nonlinear exactly scalar-flat extension gamma=(1+phi/2)^4 delta.
    f = 2*s.log(1+phi/2)
    div = s.diff(r**2*s.diff(f,r),r)+lap(f)
    grad2 = r**2*s.diff(f,r)**2+(1-z*z)*s.diff(f,z)**2
    zero(-4*div-2*grad2)
    print("harmonic tide, scalar-flat extension, quadratic shear and weighted cut OK")


def contact():
    # Units at L=1. A C^2 annular bump with fixed height and shrinking integral.
    r, w = s.symbols("r w", positive=True)
    f = (1-((r-1)/w)**2)**3
    mass = s.integrate(r**2*f,(r,1-w,1+w))
    kernel = s.integrate((1-r**2)*r**2*f/2,(r,1-w,1))
    zero(s.limit(mass,w,0,dir='+'))
    zero(s.limit(kernel,w,0,dir='+'))
    zero(f.subs(r,1)-1)
    zero(s.integrate((1-r**2)*r**2/2,(r,0,1))-s.Rational(1,15))
    # Same mass in one radial cell, different center height even with regular profiles.
    f2 = f*((r-1)/w)**2
    scale = s.simplify(mass/s.integrate(r**2*f2,(r,1-w,1+w)))
    zero(s.integrate((f-scale*f2)*r**2,(r,1-w,1+w)))
    zero((scale*f2).subs(r,1))
    # Two smooth nonnegative profiles. Same interior mass and modular energy,
    # but the contact values differ. Extend smoothly across the cut.
    P = (15-70*r**2+63*r**4)/8
    zero(P-(s.Rational(63,8)*(r**2-s.Rational(5,9))**2-s.Rational(5,9)))
    for j in [2,4]:
        zero(s.integrate(P*r**j,(r,0,1)))
    zero(P.subs(r,1)-1)
    zero(s.integrate((2+P)*r**2*(1-r**2)/2,(r,0,1))-s.Rational(2,15))
    print("contact: annular limit and equal mass/energy profiles with edge heights 3 and 1 OK")


def calibration():
    # a*4^i + b*2^i + c*i + d. Signs and logarithm convention unrestricted.
    for a,b,c,d in product(range(-2,3),repeat=4):
        S = [a*4**i+b*2**i+c*i+d for i in range(5)]
        D = [S[i+2]-2*S[i+1]+S[i] for i in range(3)]
        assert D[0]==9*a+b and D[1]-2*D[0]==18*a
        assert 4*D[0]-D[1]==2*b
        assert D[2]-6*D[1]+8*D[0]==0
    assert [4**i+10*2**i for i in range(3)]==[2*4**i+2**i+6*i+8 for i in range(3)]
    # Arbitrary additive slope shifts at all sampled curvatures, zero flat values.
    z = s.Symbol('z')
    nodes = [s.Rational(2,4**i) for i in range(4)]
    for shifts in ([1]*4,[2,-3,0,7]):
        F = 0
        for zi,beta in zip(nodes,shifts):
            basis = s.prod((z-zj)/(zi-zj) for zj in nodes if zi!=zj)
            F -= beta*(z-zi)*basis**2/zi
        F = s.expand(F)
        for zi,beta in zip(nodes,shifts):
            zero(F.subs(z,zi))
            zero((F-z*F.diff(z)).subs(z,zi)-beta)
        assert F.subs(z,s.Rational(2,4**4)) != 0
    # Two readings with a common offset identify a product. A shared unknown
    # gain aliases two distinct slopes at every supplied input.
    for x in [Q(0), Q(1,3), Q(7,8), Q(1)]:
        assert 2*(3*x+4)==3*(2*x+Q(8,3))
    print("625 coefficient tuples, three-radius alias, finite-node slope rivals, gain OK")


if __name__ == "__main__":
    displaced()
    tide()
    contact()
    calibration()
