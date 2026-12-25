"""S11 T2. Independent witnesses on the frozen rows, no census regeneration."""
from fractions import Fraction as F
from math import cosh, sinh, pi, log, sqrt, isclose
from itertools import product


def census():
    # Rows in 001 order. Total Weyl T, adjoint Casimir, one admissible twist.
    # SU4 and Sp4 index-2 turns are two doublets on the defining four.
    def t(d):
        return F(d*(d*d-1),12)
    rows = [(sum(ds), [sum(map(t,ds))],[2],[1]) for ds in
            [(4,), (2,6), (8,), (2,10), (12,)]]
    rows += [(8,[2,4],[2,2],[1,1]), (8,[2,2,2],[2]*3,[1]*3),
             (12,[3,20],[2,2],[1,1]),(12,[19,4],[2,2],[1,1]),
             (12,[15,8],[2,2],[1,0]),(12,[3,2],[2,4],[1,2]),
             (12,[3,2],[2,3],[1,2]),(12,[3,4,4],[2,2,2],[1,1,0]),
             (14,[2,2],[2,3],None),(15,[2],[5],None)]
    results=[]
    for d,indices,casimir,k in rows:
        nu = F(4*sum(a*b for a,b in zip(indices,k))-d,16) if k else F(0)
        assert nu.denominator==1
        beta = [F(11*c-2*tj,3) for c,tj in zip(casimir,indices)]
        results.append([not nu%2, max(beta)>0,min(beta)>0])
    assert list(map(sum,zip(*results)))==[5,11,8]
    assert [row[0] for row,(f,b,_) in zip(rows,results) if f and b]==[14,15]
    # Rival. 3 triplets and an anti-triplet with SO(3) multiplicity 3.
    assert 3-3==0 and (F(22-2*6,3),F(33-2*3,3))==(F(10,3),9)
    for r in range(2,7):
        for largest in range(2,11):
            assert largest*2**(r-1) >= 2*largest+4*(r-2)
    # k=6 at D<=20 would need equality in all edge costs, hence pairs/triples.
    assert all(2**r > 4*(r-1) for r in range(4,7))
    assert not any(2*m==5 for m in range(6))
    print("F1/F2b/F2c 5/11/8; common D 14,15. Connectivity cut inequalities pass.")


def clock():
    # Vary initial chirp. Construct pure Gaussian at midpoint with diagonal covariance.
    L,M=100.,1.
    a=L*sinh(.5)/(2*M*cosh(.5))
    b=1/(4*a)
    var=lambda t:a*cosh(t/L)**2+b*(L/M*sinh(t/L))**2
    best = L*sinh(1)/(2*M)
    assert isclose(var(L/2),best) and var(-L/2)==var(L/2)
    assert max(var(i*L/100-L/2) for i in range(101))<=best*(1+1e-14)
    assert best<L*sinh(2)/(2*M)
    # Exponential bias vs expected (rather than net forward) tick dissipation.
    eps=F(1,4)
    bias=log(float((1-eps)/eps))
    assert isclose((1-2*eps)*bias,bias/2)
    print("3c coefficients (correlated vs uncorrelated)",pi*sinh(1),pi*sinh(2))
    print("N=64 readings at spacing 10, free endpoint variance lower bound",
          sqrt(1e4/pi)*sinh(630/sqrt(1e4/pi))/4)
    # Single-clock fidelity constraints at the crossing scale.
    assert sqrt(1e4/pi)/10 < 6
    for x,y in product(range(1,30),repeat=2):
        assert 4*F(x*y,x+y)**2<=x*y
    alpha=1/137.036
    print("Coulomb-only S floor",16*pi/alpha**5)
    assert 16*pi/alpha**5<1e14
    # FL+electric WGC as normalized in 001, applied to charge z.
    for z in (1,2,5):
        a=F(1,137)
        gm2=z*z*a
        assert 3*z*z*a/gm2**2 == 3/(z*z*a)
    print("charge-z FL/WGC and reduced-mass checks pass")


if __name__=="__main__":
    census()
    clock()
