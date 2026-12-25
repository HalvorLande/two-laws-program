"""B4 spin-2 independent orbit basis, exact Ward polynomial and lattice bubble."""
from itertools import combinations_with_replacement as cwr, permutations
import sympy as s
import numpy as np

axes=range(4)
fields=list(cwr(axes,2))
def orbits():
    classes={}
    for P in fields:
        for U,V in cwr(fields,2):
            m=P+U+V
            if any(m.count(i)%2 for i in axes):
                continue
            def key(g):
                f=lambda x:tuple(sorted(g[i] for i in x))
                return f(P),tuple(sorted((f(U),f(V))))
            classes.setdefault(min(map(key,permutations(axes))),[]).append((P,U,V))
    return list(classes.values())

def algebra():
    basis=orbits()
    assert len(basis)==9
    p=s.symbols("p:4")
    h=s.symbols("h:10")
    y=s.symbols("y:4")
    def action(k,H):
        def prod(pair):return k[pair[0]]*k[pair[1]]
        return s.Matrix([sum(prod(P)*H[U]*H[V] for P,U,V in orbit) for orbit in basis])
    H=s.zeros(4)
    for a,(i,j) in zip(h,fields):
        H[i,j]=H[j,i]=a
    v=action(p,H)
    def mat(v):
        cols=[s.Poly(a,*p,*h,*y).as_dict() for a in v]
        return s.Matrix([[col.get(k,0) for col in cols] for k in sorted(set().union(*cols))])
    assert mat(v).rank()==9
    def ward(t):
        changes=[p[i]*y[j]+p[j]*y[i]+(t*sum(a*b for a,b in zip(p,y)) if i==j else 0)
                 for i,j in fields]
        return mat(v.jacobian(h)*s.Matrix(changes))
    W=ward(0)
    assert W.rank()==8
    sing=ward(-s.Rational(1,2))
    scalar=sum(i*i for i in p)*H.trace()**2
    assert sing.rank()==8 and mat(v.col_join(s.Matrix([scalar]))).rank()==9
    assert scalar.subs(dict(zip(h,[1,0,0,0,-1,0,0,0,0,0])))==0
    # One reflection extends B4 to F4. Infinitesimal coordinate rotation and B4 generate O4.
    R=s.eye(4)-s.ones(4)/2
    k=s.Matrix(p)
    F=mat(action(R*k,R*H*R.T)-v)
    J=s.zeros(4)
    J[0,1],J[1,0]=1,-1
    change=J*H+H*J.T
    O=mat(v.jacobian(list(p)+list(h))*((J*k).col_join(s.Matrix([change[I] for I in fields]))))
    assert F.rank()==4 and O.rank()==5 and W.col_join(O).rank()==8
    print("B4,F4,O4,Ward dimensions",9,9-F.rank(),9-O.rank(),9-W.rank())
    print("trace-free gauge gives trace-only kinetic term",scalar)

def bubble(N,m2):
    # Real scalar: inverse propagator D(q)=m²+2 sum(1-cos q).
    # Linear h vertex V=4 sin(q)^T h sin(q), q midpoint. No seagull.
    # B=integral V²/[D(q+p/2)D(q-p/2)], p=t e_3.
    q=np.arange(N)*2*np.pi/N
    z=np.sin(q)
    c=np.cos(q)
    u,v,w=np.ix_(z,z,z)
    x,y,r=np.ix_(c,c,c)
    ans=np.zeros(4)
    for a,b in zip(z,c):
        D=m2+8-2*(x+y+r+b)
        # Unit TT tensors diag(1,-1)/sqrt2 and symmetric off-diagonal 1/sqrt2.
        diff=8*((u*u-v*v)**2-4*u*u*v*v)
        raw=diff*(a*a/D**4-b/(2*D**3))
        reduced=diff*(-2*a*a/D**4)
        # same B4 symmetry, momentum analytically continued to complex null vector
        # (1,1,0,i sqrt2). h=nn^T-ww^T normalized, n=(1,-1,0,0)/sqrt2, w=e2.
        V2=8*((u-v)**2/2-w*w)**2
        oblique=V2*(((u+v)**2-2*a*a)/D**4-(x+y-2*b)/(2*D**3))
        ans+=np.array([(diff/D**2).mean(),raw.mean(),reduced.mean(),oblique.mean()])/N
    return ans

if __name__=="__main__":
    algebra()
    for m in (2,128):
        a,b=bubble(32,m),bubble(48,m)
        print("m², delta B(0), delta B2 raw, IBP, oblique B2",m,b)
        assert np.allclose(a,b,atol=1e-16,rtol=1e-6) and abs(b[1]-b[2])<1e-14 and b[1]>0
    # Uniform trig moments <s1^4 s4²>=3/16, 3<s1²s2²s4²>=3/8.
    # Delta B2 = -32 integral (s1^4-3s1²s2²)s4²/D⁴.
    lower=32*(3/8/144**4-3/16/128**4)
    assert b[1]>lower>0
    print("strict lower bound at m²=128",lower)
    # Bound trapezoid aliasing in the oblique test by shifting each Fourier contour.
    # Exact-arithmetic quadrature error only, distinct from machine roundoff.
    tau=.45
    C=np.cosh(tau)
    d=2-8*(C-1)
    M=72*C**4*(6*C*C/d**4+2*C/d**3)
    err=M*((1+2/np.expm1(48*tau))**4-1)
    print("oblique quadrature truncation bound at m²=2",err)
    assert d>1 and err<1e-5 and bubble(48,2)[3]>3e-4
