"""Astra S13 002. Fixed clock, corners of the SdS domain, and both clock edges."""
from math import log,exp,sqrt,acos,cos
import numpy as np


def curvature(t):
    r=2/sqrt(3)*cos(acos(-1.5*sqrt(3)*t)/3)
    return 2*(1+3*r*r)/(3*r*r-1)**3


def test_span():
    for S,x,c in [(1000,3,7),(10000,3,7),(100,19,19),(1000,190,190),(1000,30,30),(10000,100,100)]:
        def f(y):return S*(4/3*cos(acos(-1.5*sqrt(3)*y/S)/3)**2-1)
        A=np.array([[f(i+j) for j in (0,c)] for i in (0,x)])
        marginal=np.logaddexp(A[:,0],A[:,1])
        g=A-marginal[:,None]
        span=np.ptp(g,axis=0)/2
        # L1-normalized clock-preserving tangent, trace norm for diagonal states.
        tangent=np.zeros_like(g)
        tangent[:,span.argmax()]=[.5,-.5]
        assert np.all(tangent.sum(axis=0)==0)
        assert abs(abs((A*tangent).sum()-marginal@tangent.sum(axis=1))-max(span))<1e-11
        rectangle=abs((A*np.array([[1,-1],[-1,1]])).sum())
        assert max(span)<=rectangle/2+1e-10
        assert rectangle<=x*c/S*curvature((x+c)/S)+1e-10
        print(S,x,c,"fixed clock",max(span),"both",rectangle/4,"old bound",x*c/S)
        if x/S>.18:
            assert max(span)>x*c/S
    # Fixed joint margins do not control log residuals on rare cells.
    for n in (10,1000,10**6):
        W=np.array([[n,n],[1,2]],dtype=float)
        p=W/W.sum()
        joint=p.sum(0)[None,:]*p.sum(1)[:,None]
        I=(p*np.log(p/joint)).sum()
        gap=abs((np.log(W)*np.array([[1,-1],[-1,1]])).sum())/4
        assert abs(gap-log(2)/4)<1e-12 and I<1/n
        print("mutual information",I,"both fixed tangent",gap)


def reserve():
    m,n=3,8
    def lift(i,j):
        a=np.zeros((m*n,m*n))
        for c in range(n):
            t=c+j-i
            if 0<=t<n:
                a[i*n+t,j*n+c]=1
        return a
    for c in range(n):
        # Complete sectors require enough room on BOTH ends.
        good=all(np.array_equal((lift(i,j)@lift(j,k))[:,k*n+c],
                                lift(i,k)[:,k*n+c])
                 for i in range(m) for j in range(m) for k in range(m))
        assert good==(m-1<=c<=n-m)
    print("admissible clock support",m-1,n-m)
    # Clock reserve omits ground. Trace distance from reference >= 1-P(good).
    prob=2.**(-np.arange(n))
    prob/=prob.sum()
    assert prob[m-1:n-m+1].sum()<.25
    # Nonlinear entropy error for a sequence of arbitrarily small perturbations.
    for L in (10,40,100):
        p=exp(-L)
        t=1/L
        delta=t*log(t/p)+(1-t)*(log(1-t)-np.log1p(-p))
        print("rare level",L,"change",t-p,"relative entropy",delta)
        assert delta>.6


if __name__=="__main__":
    test_span()
    reserve()
