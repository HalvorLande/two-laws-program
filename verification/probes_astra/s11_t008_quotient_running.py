"""S11 T8. Faithful SM Chern identities and Banks-Zaks truncation sensitivity."""
import sympy as sp
from math import sqrt, pi
from itertools import product
from fractions import Fraction as F


def quotient():
    a,b,c,x,q,l,h=sp.symbols('a b c x q l h')
    A=[a,b,-x-a-b]
    B=[c,x-c]
    weights=([r+s for r in A for s in B],[-x-r for r in A],[-r for r in A],
             [-s for s in B],[x],[0])
    z=(q,-q-h,h-q,l,h-l,-l-h)
    one=sum(t*t*sum(w) for t,w in zip(z,weights))
    two=sum(t*sum(s*s for s in w)/2 for t,w in zip(z,weights))
    assert sp.expand(one+2*h*(3*q+l)*x)==0
    assert sp.expand(two+(3*q+l)*B[0]*B[1])==0
    for Q,L,H in product(range(3),repeat=3):
        subs={q:Q,l:L,h:H}
        if not L:
            assert all(int(v)%3==0 for v in sp.Poly(one.subs(subs),x).all_coeffs())
            assert all(int(v)%3==0 for v in sp.Poly(two.subs(subs),c,x).coeffs())
    print("sum z^2 ch1 = -2h(3q+l)x; sum z ch2 = -(3q+l)c2(B)")


def fixed(n,f,loops):
    cf=(n*n-1)/(2*n)
    b0=(11*n-2*f)/3
    b1=34*n*n/3-(10*n/3+2*cf)*f
    b2=(2857*n**3/54+(2*cf**2-205/9*cf*n-1415/27*n*n)*f/2
        +(44/9*cf+158/27*n)*f**2/4) if loops==3 else 0.
    if b0<=0 or b1>=0:
        return None
    a=2*b0/(sqrt(b1*b1-4*b0*b2)-b1)
    slope=-2*a*a*(b1+2*b2*a)
    assert abs(b0+b1*a+b2*a*a)<1e-9 and slope>0
    return 4*pi*a,slope


def running():
    for k in (2,3):
        print("SU(3), 16, loops",k, fixed(3,16,k))
        found=[]
        hits=[]
        for n in range(2,101):
            for f in range(1,6*n):
                z=fixed(n,f,k)
                if not z:
                    continue
                alpha,r=z
                if abs(137.036*alpha-1)<.05 and r>=2/61:
                    found.append((n,f,alpha,r))
                if abs(137.035999*alpha-1)<.01 and n*alpha<1:
                    hits.append((n,f))
        if k==2:
            assert found[0][0]==67 and len(hits)==42
        print("first linearized threshold hit",found[:1],"1% hits",len(hits),
              "both integers <=100",sum(f<=100 for n,f in hits))
    # Large N at F=24N/5. Tiny alpha and a nonzero slope.
    for n in (1000,10000):
        a,r=fixed(n,24*n//5,2)
        assert a<.001 and r>2/61
        print("F=24N/5",n,"alpha",a,"slope",r)
    # Code lengths ceil(log2 i) are already too cheap.
    assert sum(F(1,2**((i-1).bit_length())) for i in range(1,8))>1


if __name__=="__main__":
    quotient()
    running()
