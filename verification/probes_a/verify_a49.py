"""A49: exact symbol, proper-time and spatially varying constraint checks."""
import sympy as s
from itertools import product


def zeros(items):
    for x in items:
        assert s.expand(x)==0, s.factor(x)


def symbol():
    # Independent commuting derivative symbols, no gauge or dispersion choice.
    t,x,y,z,a = s.symbols("t x y z alpha")
    d = s.Matrix([t,x,y,z])
    p = d[1:,:]
    eta = s.diag(-1,1,1,1)
    box = d.dot(eta*d)
    h = s.Matrix(4,4,lambda i,j:s.Symbol(f'h{min(i,j)}{max(i,j)}'))
    def field(h):
        v = h*eta*d
        ric = (d*v.T+v*d.T-box*h-s.trace(eta*h)*d*d.T)/2
        R = s.trace(eta*ric)
        G = ric-eta*R/2
        E = G+2*a*(eta*box-d*d.T)*R
        return R,G,E
    R,G,E = field(h)
    g,b = h[1:,1:],h[1:,0]
    K = (t*g-p*b.T-b*p.T)/2
    curvature3 = p.dot(g*p)-p.dot(p)*s.trace(g)
    zeros([2*G[0,0]-curvature3,E[0,0]-curvature3/2+2*a*p.dot(p)*R])
    zeros(G[1:,0]-K*p+s.trace(K)*p)
    zeros(E[1:,0]-K*p+s.trace(K)*p+2*a*t*R*p)
    zeros(d.T*eta*E)
    zeros([s.trace(eta*E)-(6*a*box-1)*R])
    xi = s.Matrix(s.symbols("xi0:4"))
    r0,g0,e0 = field(d*xi.T+xi*d.T)
    zeros([r0,*g0,*e0])
    # Conformal representative on the scalar mass shell.
    r1,_,e1 = field(-2*a*eta)
    zeros([r1-6*a*box])
    zeros(e1-2*a*(6*a*box-1)*(eta*box-d*d.T))
    # Fourier coefficient of R and V in the constraints on equal data.
    for vec in product(range(-3,4),repeat=3):
        M = s.Matrix([[sum(i*i for i in vec),0]]+[[0,i] for i in vec])
        assert M.rank()==(2 if any(vec) else 0)
    print("General symbol, four constraints, gauge, trace, conservation and 343 wavevectors passed.")


def local_patch():
    # In the plateau interior cancel the spatial metric and lapse at t=0.
    t,x,y,z,a,r = s.symbols("t x y z alpha R0")
    coords = [t,x,y,z]
    xi = s.Matrix([-a*r*t,a*r*x,a*r*y,a*r*z])
    F = -2*a*r+r*t**2/6   # through t^2, from V=0 and R''=-R/(6a)
    eta = s.diag(-1,1,1,1)
    h = F*eta + xi.jacobian(coords)+xi.jacobian(coords).T
    zeros(h.subs(t,0))
    zeros(h.diff(t).subs(t,0))
    zeros([s.trace(h[1:,1:].diff(t,2))-r])
    print("Local flat metric and first time derivative coexist with arbitrary linear curvature.")


def flrw():
    A,H,R,V,alpha = s.symbols("A H R V alpha")
    F = 1+2*alpha*R
    fields = (A,H,R,V)
    flow = (A*H,R/6-2*H**2,V,-3*H*V-R/(6*alpha))
    D = lambda f: s.expand(sum(s.diff(f,x)*v for x,v in zip(fields,flow)))
    f = R+alpha*R**2
    C = 3*F*H**2-alpha*R**2/2+6*alpha*H*V
    # Independent covariant component expressions, with E_ij=P*g_ij.
    E00 = -3*F*(D(H)+H**2)+f/2+3*H*D(F)
    P = F*(D(H)+3*H**2)-f/2-D(D(F))-2*H*D(F)
    zeros([D(C)+4*H*C, E00-C, 3*P-C, R-6*(D(H)+2*H**2)])
    rest = {A:1,H:0,R:0}
    zeros([C.subs(H,0)+alpha*R**2/2, C.subs(rest), D(D(A)).subs(rest),
           D(D(D(A))).subs(rest)-V/6, D(D(H)).subs(rest)-V/6])
    # No division by H. Direct successive Lie derivatives of the constraint.
    residual = C
    for _ in range(7):
        zeros([residual.subs(rest)])
        residual = D(residual)
    vv = R**2/(12*H)-F*H/(2*alpha)
    zeros([C.subs(V,vv)])
    # V alone is not injective on an expanding slice.
    for r in (0,12):
        zeros([C.subs({alpha:s.Rational(1,6),H:1,V:-3,R:r})])
    # Endpoints at equal H tend to the *same* rest state while their
    # between-point at R=0 tends to a different one.
    t,b = s.symbols("t b", positive=True)
    for sign in (-1,0,1):
        r = sign*b*t
        v = sign**2*b**2/12-t**2/(2*alpha)-sign*b*t**3
        zeros([C.subs({H:t**2,R:r,V:v}),s.limit(v,t,0)-sign**2*b**2/12])
    print("Three converging constraint curves and the same-V collision passed.")
    for r,v in [(24,21),(36,69)]:
        data={A:1,H:1,R:r,V:v,alpha:s.Rational(1,6)}
        zeros([C.subs(data),E00.subs(data),P.subs(data),
               6*D(D(A)).subs(data)-(r-6)])
    assert len({s.Rational(i,6) for i in range(1024)})==1024
    print("Exact FLRW C'=-4HC, spatial equation, seven rest constraints and two expanding examples.")


def nonlinear_slice():
    # Flat intrinsic metric, K_ij=H gamma_ij. R=12H^2+u(x), V=HR+c.
    H,u,v,c,alpha = s.symbols("H u v c alpha")
    R = 12*H**2+u
    V = H*R+c
    B = 3*H**2/(2*alpha)+36*H**4+3*H*c
    lap = B-u**2/4
    C = 3*(1+2*alpha*R)*H**2-alpha*R**2/2+6*alpha*H*V-2*alpha*lap
    zeros([C,(s.diff(V,u)-H*s.diff(R,u))*v])
    case = {H:1,alpha:s.Rational(1,6),c:-s.Rational(44,3)}
    zeros([B.subs(case)-1])
    U = u**3/12-u
    zeros([s.diff(U,u)+lap.subs(case), U.subs(u,3)+s.Rational(3,4),
           12*(U+s.Rational(3,4))-(u-3)*(u**2+3*u-3)])
    low = (-3+s.sqrt(21))/2
    assert 0<low<2 and U.subs(u,2)<U.subs(u,3)
    assert lap.subs(case).subs(u,3)<0<lap.subs(case).subs(u,low)
    # In Gaussian time, the metric acceleration block is trace reversal
    # on three spatial dimensions, with eigenvalue -2 on the trace.
    q = s.symbols("q:6")
    M = s.Matrix([[q[0],q[3],q[4]],[q[3],q[1],q[5]],[q[4],q[5],q[2]]])
    L = M-s.eye(3)*s.trace(M)
    jac = s.Matrix([L[i,j] for i,j in [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]]).jacobian(q)
    assert jac.det()==-2
    # At u=3 the spatial second derivative of a nonconstant profile
    # cancels the would-be homogeneous constraint residual exactly.
    assert C.subs(case).subs(u,3)==0
    assert (2*alpha*lap).subs(case).subs(u,3)==-s.Rational(5,12)
    print("Periodic nonconstant constraint, first integral, turning points and normal block passed.")


if __name__ == "__main__":
    symbol()
    local_patch()
    flrw()
    nonlinear_slice()
