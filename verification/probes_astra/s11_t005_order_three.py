"""S11 T5. Spin, product SM group, independent Z3 and generation-universal charges."""
from collections import Counter
from itertools import product
from math import gcd,lcm,sqrt,asinh,pi,sinh,tanh
from fractions import Fraction as F


def counts(q,l,h,nu):
    # Yukawa invariance. Multiplicity, 6Y, Z3 integer lift, SU3/SU2 index 2T.
    fields=[(6,1,q,2,3),(3,-4,-q-h,1,0),(3,2,-q+h,1,0),
            (2,-3,l,0,1),(1,6,-l+h,0,0)]
    if nu:
        fields.append((1,0,-l-h,0,0))
    cubic=sum(d*z**3 for d,y,z,i,j in fields)
    linear=sum(d*z for d,y,z,i,j in fields)
    mixed=[sum(i*z for d,y,z,i,j in fields),sum(j*z for d,y,z,i,j in fields),
           sum(d*y*y*z for d,y,z,i,j in fields),sum(d*y*z*z for d,y,z,i,j in fields)]
    assert cubic%3==linear%3 and mixed==[0,3*q+l,-18*(3*q+l),-12*(3*q+l)*h]
    assert cubic==(-18*q*h*h-6*l*h*h+(not nu)*(l+h)**3)
    return lcm(9//gcd(cubic,9),*(3//gcd(m,3) for m in mixed))


def check():
    for nu in (False,True):
        tally=Counter()
        for q,l,h in product(range(3),repeat=3):
            n=counts(q,l,h,nu)
            expected=9 if not nu and (l+h)%3 else 3 if l else 1
            assert n==expected
            tally[n]+=1
        print("singlet",nu,"orders",sorted(tally.items()))
    assert counts(0,1,0,False)==9 and counts(0,1,0,True)==3
    assert counts(0,1,-1,False)==3
    # SU2 spin j = m-1/2: sum_{J=0}^{m-1} J(J+1)/2 = (m^3-m)/6.
    for m in range(1,101):
        assert sum(j*(j+1)//2 for j in range(m)) == (m**3-m)//6
        assert ((m**3-m)//6)%2 == (m%4==2)
    # 3c strict inequality counts intervals, not readings.
    a,b=2.,3.
    for _ in range(60):
        x=(a+b)/2
        if x<3*tanh(x):
            a=x
        else:
            b=x
    L=sqrt(1e4/pi)
    stay=L*asinh(400/L)
    print("clock minimum",pi*sinh(x)/x**3,"time",stay,"intervals",int(stay/10))
    assert 1.16<pi*sinh(x)/x**3<1.17
    # A real dial in a two-state Hamiltonian. Exact count sees an isolated point.
    for i in range(-20,21):
        t=F(i,10)
        assert (len({t,-t})==1)==(t==0)
    print("all checks passed")


if __name__=='__main__':
    check()
