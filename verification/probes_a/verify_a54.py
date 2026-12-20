"""A54. Exact box averages, corrected probes, shared filters and dimension controls."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sympy as s

e,t,x = s.symbols("e t x")
P = (15-70*t**2+63*t**4)/8


def check(f):
    assert s.cancel(f) == 0, f


def B(f):
    # Exact average of t^n about 1 with full window width e.
    out = 0
    for (n,),c in s.Poly(f,t).terms():
        out += c*sum(comb(n,j)*(e/2)**j/(j+1) for j in range(0,n+1,2))
    return s.expand(out)


def bound(f):
    # Interval bound for 0 <= e <= 1/10 via signs and the right endpoint.
    lo = hi = s.Integer(0)
    for (n,),c in s.Poly(f,e).terms():
        if n==0:
            lo += c
            hi += c
        elif c>0:
            hi += c/10**n
        else:
            lo += c/10**n
    return lo,hi


def box():
    F = B(2*P)
    C = B(2*t**4*P)
    M = s.integrate(x**2*2*P.subs(t,x),(x,0,t))
    W = s.cancel(s.integrate(x**2*(t**2-x**2)*P.subs(t,x),(x,0,t))/t)
    check(F-2-77*e**2/12-63*e**4/320)
    check(C-2-67*e**2/4-675*e**4/64-121*e**6/128-7*e**8/1024)
    check(M-t**3*(5-14*t**2+9*t**4)/4)
    check(W-t**4*(1-t**2)**2/4)
    check(B(W)-e**2/12-41*e**4/320-13*e**6/896-e**8/9216)
    for f in [2*P, 2*t**4*P, M, W]:
        check(B(f)-s.integrate(f,(t,1-e/2,1+e/2))/e)

    # Repair the original difference 2P with a+b*x^2. Both observations
    # M and W now match after averaging over the same radii.
    mat = s.Matrix([[B(t**3)/3,B(t**5)/5],[B(t**4)/15,B(t**6)/35]])
    assert bound(mat.det())[1] < 0
    a,b = map(s.cancel,mat.inv()*s.Matrix([-B(M),-B(W)]))
    for residual in mat*s.Matrix([a,b])+s.Matrix([B(M),B(W)]):
        check(residual)
    for coef,cap in [(a,Q(6,100)),(b,Q(17,100))]:
        num,den = s.fraction(coef)
        assert bound(den)[0]>0
        assert max(abs(v) for v in bound(num)) < cap*bound(den)[0]
    # |2P| <= 15/4 on [0,1.05]. For the repaired pair use baseline 3.
    assert P.subs(t,Q(21,20)) < Q(15,8)
    assert P.subs(t,Q(19,20)) > Q(39,100)
    assert Q(15,4)+Q(6,100)+Q(17,100)*Q(21,20)**2 < 6
    repaired = s.cancel(C+a*B(t**4)+b*B(t**6))
    num,den = s.fraction(s.cancel(repaired-2))
    assert bound(den)[0]>0 and bound(num)[0]>=0
    print("width  density      full contact  residual W   repaired contact")
    for eps in (Q(1,100),Q(1,20),Q(1,10)):
        print(f"{float(eps):.2f}  ",*(f"{float(v.subs(e,eps)):.9f}" for v in (F,C,B(W),repaired)))
    # For a fixed physical width, a two-scale fit designed to kill L^2
    # amplifies the leading L^-2 bias by 5.
    check(((4*F.subs(e,2*e)-F)/3).expand().coeff(e,2)-5*s.Rational(77,12))
    # A one-sided interior box acquires an O(e) correction.
    check(s.cancel(s.integrate(2*P,(t,1-e,1))/e).expand().coeff(e,1)+14)


def filters():
    for n in (0,2,4):
        W = s.integrate(x**(n+2)*(t**2-x**2)/(2*t),(x,0,t))
        check((n+3)*(n+5)*W-t**(n+4))
    eta,beta = Q(7,11),Q(2,101)
    for w in (Q(1,10),Q(1,20),Q(1,100)):
        for L in (1,2,4,8):
            for points in ([L-w/2,L,L+w/2],[L*(1-w/2),L*(1+w/2)],[L-w,L]):
                for weights in product([1,2],repeat=len(points)):
                    def read(n):
                        C = sum(k*z**(n+4) for z,k in zip(points,weights))
                        W = C/((n+3)*(n+5))
                        return (eta*W-beta*C)/W
                    y0,y2,y4 = map(read,(0,2,4))
                    assert (y0-y2)/20 == beta and (35*y0-15*y2)/20 == eta
                    assert y4 == eta-63*beta
    # A mismatched output gain aliases the inferred contact from just two probes.
    fake = (eta-15*beta,eta-35*beta)
    assert tuple(eta*g for g in (fake[0]/eta,fake[1]/eta)) == fake
    print("shared-filter inversion, held-out x^4 and channel-gain alias OK")


def corner():
    # Verify an adjacent site-swap is a bounded product of unit exchanges.
    for energy in range(7):
        seq = list(range(max(0,energy-3),min(3,energy)+1))
        target = seq[::-1]
        passes = 0
        for stop in range(len(seq)-1,0,-1):
            for j in range(stop):
                seq[j],seq[j+1] = seq[j+1],seq[j]
                passes += 1
        assert seq == target and passes <= 6
    # Conditional count at the corner of [2]^4, with mean-preserving local tilt.
    n,dim = 16,4
    counts = [1]
    for _ in range(n-1):
        counts = [sum(counts[k-j] for j in range(4) if 0<=k-j<len(counts))
                  for k in range(len(counts)+3)]
    norm = sum(counts[n-j] for j in range(4))
    U = [Q(counts[n-j],norm) for j in range(4)]
    delta = min(U[0],U[1]/2,U[2])/4
    P = [a+delta*b for a,b in zip(U,[1,-2,1,0])]
    f = [p/u for p,u in zip(P,U)]
    assert sum(P)==sum(j*p for j,p in enumerate(P))==1
    assert max(f)/min(f)<=Q(5,3)
    assert sum(abs(p-u) for p,u in zip(P,U))==4*delta
    # Under the reference measure, every global word has the same weight.
    # Check incoming/outgoing flux in those units for every local star.
    w = Q(1,1+9*32)
    for a,*others in product(range(4),repeat=dim+1):
        jumps = [f[a+k]-f[a] for b in others for k in [-1,1]
                 if 0<=a+k<=3 and 0<=b-k<=3]
        after = f[a]+w*sum(jumps)
        outgoing = w*sum(max(z,0) for z in jumps)
        incoming = w*sum(max(-z,0) for z in jumps)
        assert outgoing<=after and after-outgoing+incoming==f[a]
    # Exact transition-edge usage from scale r to 2r for a corner in d=4.
    # Independent endpoints, changing one coordinate at a time.
    for r in (1,2,4,8):
        for axis in range(dim):
            other = (2*r)**axis*r**(dim-axis-1)
            prob = [Q(sum((a<=j<b or b<=j<a) for a in range(r) for b in range(2*r)),
                      r*2*r*other) for j in range(2*r-1)]
            assert max(prob)<=Q(1,r**(dim-1))
            assert other*sum(z*z for z in prob)<=Q(4,r**(dim-2))
    print("4D corner: local swaps, 1024 exact stationarity flows, scale edge loads OK")


def routing():
    # Same N in every test dimension. tau buys one axis with both signs.
    for b in range(2,7):
        lengths = [b**(12//d) for d in range(1,5)]
        for hops in ([n-1 for n in lengths],
                     [d*(n-1) for d,n in enumerate(lengths,1)]):
            gaps = [hops[i]-hops[i+1] for i in range(3)]
            assert gaps[0]>gaps[1]>gaps[2]>0
            for delta in gaps:
                for tau in (delta-1,delta,delta+1):
                    scores = [h+tau*d for d,h in enumerate(hops,1)]
                    best = [d for d in (3,4) if scores[d-1]==min(scores[2:])]
                    assert best==([3] if tau>gaps[2] else [4] if tau<gaps[2] else [3,4])
            if b==2:
                print("N=4096: d=3 versus 4 switch", gaps[2])
    # Explicit equal-dimension cut calculation, no 4D entropy theorem assumed.
    for d in range(1,5):
        R = sum(Q(1,d*i**(d-1)) for i in range(1,129))
        if d>2:
            assert Q(1,d) <= R <= Q(d-1,d*(d-2))


def contrast():
    def rot(d,i,j):
        A = s.eye(d)
        A[i,i] = A[j,j] = 0
        A[j,i],A[i,j] = 1,-1
        assert A.T*A==s.eye(d) and A.det()==1
        return A
    for d in [3,4]:
        R,S = rot(d,0,1),rot(d,1,2)
        x,y = s.eye(d)[:,0],s.eye(d)[:,1]
        assert (R*S*x-S*R*x).dot(y)==1
        assert s.eye(d).rank()==d
        if d==4:
            # Project away a spectator axis. The order effect persists, full covariance fails.
            P3 = s.diag(1,1,1,0)
            assert (P3*(R*S*x-S*R*x)).dot(y)==1
            U = rot(4,0,3)
            assert x.dot(P3*x)==1 and (U*x).dot(P3*U*x)==0
    # Equatorial binary detector, order selected by extra internal gates.
    E = s.eye(3)[:,:2]
    assert (E.T*E).rank()==2
    assert (E.T*(rot(3,0,1)*rot(3,1,2)-rot(3,1,2)*rot(3,0,1))*E)[1,0]==1
    print("noncommuting order: directional rank 3, rank 4, spectator, internal-gate controls OK")


if __name__ == "__main__":
    box()
    filters()
    corner()
    routing()
    contrast()
