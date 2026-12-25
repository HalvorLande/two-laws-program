"""S11 T14. Finite counterexamples to identifications of three distinct questions."""
from fractions import Fraction as F
from math import exp,log,sqrt
import sympy as sp


def mixing():
    # Symmetric neck weight 1, capacities 1 and N.
    n=10**9
    p=F(n,n+1)
    gap=1+F(1,n)
    assert 1/gap==(1-p)*n
    assert exp(-float(gap)*3)<.05
    print("mean exit",n,"relaxation",float(1/gap),"TV diameter at 3",exp(-float(gap)*3))
    # Room counts (2,8). Each start bit persists, each next slot uniform.
    states=[(slot,bit) for slot in range(5) for bit in range(2)]
    rows=[[F(int(bit==label),5) for _,bit in states] for label in (0,1)]
    assert all(sum(row)==1 for row in rows)
    assert all(sum(row[j] for row in rows)/2==F(1,10) for j in range(10))
    assert all(sum(p for (s,b),p in zip(states,row) if s==0)==F(1,5) for row in rows)
    assert sum(abs(a-b) for a,b in zip(*rows))/2==1
    print("room TV 0, joint TV 1, smaller-room conditional retention 1")


def sink():
    # Two rooms in the sampled entropy range. From the smaller, even
    # leaving before t=.95 is unlikely when the neck has weight 2.
    assert 1-exp(-.95*2/10)<.18
    # Occupation mode 2 before killing. Killing from 2 at rate 32/40
    # reverses the late survivor mode, directly refuting invariance.
    killed=sp.Matrix([[-4,4],[1,-17]])/20
    ratio=(sp.sqrt(185)-13)/2
    left=sp.Matrix([[1,ratio]])
    assert (left*killed-(left*killed)[0]*left).applyfunc(sp.simplify)==sp.zeros(1,2)
    assert 0<ratio<1
    print("before killing mode 2, after killing survivor mode 1",float(1/(1+ratio)))
    # Capacities 10,40. Neck 8. Additional terminal rate 32/40 in state 2.
    q=sp.Matrix([[-4,4],[1,-5]])/5
    r=(sp.sqrt(17)-1)/2
    v=sp.Matrix([[1,r]])
    assert (v*q-(v*q)[0]*v).applyfunc(sp.simplify)==sp.zeros(1,2)
    times=-q.inv()*sp.ones(2,1)
    assert times[0]>times[1] and -q[0,0]<-q[1,1] and r>1
    print("mean absorption times",list(times),"QSD mode 2, probability",float(r/(1+r)))
    # Active sink subspace cannot receive population in a finite unitary.
    # A sharp initial state can nevertheless enter a small target at one time.
    u=sp.Matrix([[0,1,0],[1,0,0],[0,0,1]])
    target=sp.diag(1,0,0)
    rho=sp.diag(0,1,0)
    assert sp.trace(target*u*rho*u.T)==1 and sp.trace(target*u**2*rho*(u**2).T)==0
    assert sp.trace(target*u*sp.eye(3)*u.T)/3==sp.Rational(1,3)


def sampling():
    # One chain. Occupation, entries and first destinations of the smallest.
    d=[10,20,100]
    b=[[0,9,1],[9,0,2],[1,2,0]]
    pi=[F(x,sum(d)) for x in d]
    flow=[[pi[i]*F(b[i][j],d[i]) for j in range(3)] for i in range(3)]
    assert all(flow[i][j]==flow[j][i] for i in range(3) for j in range(3))
    assert pi.index(max(pi))==2 and list(map(sum,flow)).index(max(map(sum,flow)))==1
    first=[F(x,sum(b[0])) for x in b[0]]
    assert first[1]==F(9,10)
    print("occupation mode 3, entry mode 2, first step from 1 to 2",first[1])
    # Reweight by rates of recorded events per time.
    weighted=[x*y for x,y in zip(pi,[20,1,1])]
    assert weighted.index(max(weighted))==0
    print("record-weighted mode 1")
    # Conditional selection need not track marginal occupancy.
    assert F(1,100)/(F(1,100)+F(99,100)*F(1,10000))>F(99,100)


if __name__=='__main__':
    mixing()
    sink()
    sampling()
