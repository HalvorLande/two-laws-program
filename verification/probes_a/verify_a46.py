"""A46. Joint audit controls. Exact arithmetic except printed entropies."""
from fractions import Fraction as F
from itertools import product, permutations
from math import log2, comb
import numpy as np


def sign_twins():
    I = np.eye(2,dtype=int)
    X = I[::-1]
    Z = np.diag([1,-1])
    J = X @ Z
    II = np.kron(I,I)
    JJ = np.kron(J,J)
    # Channel images with denominator two. T- is Z after T+.
    def T(a, sign):
        t = a+J@a@J.T
        return t if sign==1 else Z@t@Z
    for e in II.reshape(4,2,2):
        assert np.array_equal(T(e,1)+T(e,-1),2*np.trace(e)*I)
    for s in (-1,1):
        assert np.array_equal(T(J,s),2*s*J)
        # The input flags are Omega_s=(I-s J tensor J)/4.
        out8 = np.kron(T(I,s),I)-s*np.kron(T(J,s),J)
        assert np.array_equal(out8,2*(II-JJ))
        # If a diagnostic applies only the isolated channel it sees sign s.
        assert (np.kron(T(J,s),J)@JJ).trace()==8*s
    # Independent rebit data Bell pairs swapped by Bob. Sign-corrected flags
    # above give every ideal signed term. Work with numerators throughout.
    axes = [np.kron(Z,I), np.kron(X,I), JJ]
    terms = 0
    for x,z in product((-1,1), repeat=2):
        b = (z,x,-x*z)
        bell4 = II+z*np.kron(Z,Z)+x*np.kron(X,X)+x*z*JJ
        assert np.array_equal(bell4@bell4,4*bell4) and bell4.trace()==4
        rho16 = np.kron(bell4,II-JJ).reshape((2,)*8).transpose(
            0,2,1,3,4,6,5,7).reshape(16,16)
        for i,j in [(0,1),(0,2),(1,2)]:
            for v in (-1,1):
                C = axes[i]+v*axes[j]  # sqrt(2) times Charlie's observable
                for k,coefficient in [(i,1),(j,v)]:
                    assert b[k]*coefficient*(rho16@np.kron(axes[k],C)).trace()==16
                    terms += 1
        for i,j,k in permutations(range(3)):
            K = axes[i]@axes[j]@axes[k]
            assert np.array_equal(K,-K.T)
            assert (rho16@np.kron(K,K)).trace()==-16
    print(terms,"perfect signed term numerators. Single-call twins and matched triple passed.")


def h(p):
    return -sum(float(x)*log2(float(x)) for x in (p,1-p) if x)


def leakage():
    # Endpoints of the sharp TV and information bounds for a fair mode.
    for a,g,tv in [(F(0),F(1),F(1)),(F(1,2),F(1),F(1,2))]:
        assert abs(g-a)==tv
        print("Audit/game positive rates",a,g,"TV",tv,"bits",h((a+g)/2)-(h(a)+h(g))/2)
    for n in range(1,13):
        for i,j in product(range(n+1),repeat=2):
            a,g = F(i,n),F(j,n)
            assert abs((2*g-1)-(2*a-1))==2*abs(g-a)
    # Same sign marginal law at audit but copies need conditional factorization.
    # Two independent hidden signs give zero product despite both absolute gains one.
    assert sum(i*j for i,j in product((-1,1),repeat=2))==0
    assert sum(i*i for i in (-1,1))==2
    # Sparse campaigns: take an active experiment with probability 1/100,
    # otherwise perfectly benign. Even huge expected skew cannot force high power.
    n = 20000
    assert F(n,200)==100 and F(1,100)+F(99,100)*F(1,20)<F(6,100)


def constants():
    # r = 1/2 + 124 sqrt(2)/504, b=sqrt(2)/168. Use a rational upper bound.
    root = F(1414214,10**6)
    assert root**2 > 2
    r,b = F(1,2)+124*root/504,root/168
    assert 1024*(r+b/4) < 871 and 1024*b < 9
    for t in (-1,1):
        assert 1024*(r+b*t) < 869+8*t
    assert 871+9*F(1,10)<872
    # Force exposure to the same hidden channel sign in both copies.
    for i in range(-128,129):
        a = F(i,128)
        p = (1+a)/2
        agree = p*p+(1-p)**2
        assert 2*agree-1==a*a and abs(a)<=F(1,4)+a*a
        assert 1024*(r+b*abs(a)) < 871+9*a*a
    # 2 million rounds. Eliminate the exponential using the binomial lower sum.
    pmin = F(17071,20000)
    K,n = 131072,2000000
    mu = (1024*pmin-872)/2
    moment2 = (152**2*pmin+872**2*(1-pmin)+81)/2
    assert mu-moment2/(K-872) > F(1,2)
    lower = sum(F(comb(n,j),(2*K-1)**j) for j in range(16))
    assert F(64,3)/lower < F(11,1000)
    print("Joint margins and funded miss < 1.1% certified. Reciprocal bound",float(F(64,3)/lower))


def adaptive_tree():
    # Four branches per round. Force previous events to change the next channel.
    K = 131072
    gain = (152,-872,-9,9)
    def tree(t,w,a,D,prev):
        if F(a,D)>=F(25,512)*F(1001,1000):
            return F(1),F(a,D)
        if t==7:
            return F(0),F(a,D)
        j = (t+2).bit_length()-1
        d = 1<<(j+2*j.bit_length()+18)
        assert d%D==0
        w,a = w*(d//D),a*(d//D)
        b = w//K
        s = (F(0),F(1),F(-1,2),F(1,4))[prev]
        # Saturate the relaxed scalar envelope, without claiming a realization.
        q = (872+9*s*s)/1024
        probs = [q/2,(1-q)/2,(1+s*s)/4,(1-s*s)/4]
        assert sum(probs)==1 and sum(p*y for p,y in zip(probs,gain))==0
        hit = wealth = F(0)
        for k,(p,y) in enumerate(zip(probs,gain)):
            nw,na = w-((-w*y)//K),a+b*y
            assert 0<nw<=na<2*d and nw-na<=w-a+152
            if p:
                h,v = tree(t+1,nw,na,d,k)
                hit += p*h
                wealth += p*v
        assert hit*F(25,512)*F(1001,1000)<=wealth==F(a,d)
        return hit,wealth
    hit,wealth = tree(0,24,25,512,0)
    assert 0<hit<1 and wealth==F(25,512)
    print("Adaptive four-way tree with demonstration barrier, stopped cash",wealth)


def receipt_cost():
    assert 63>6*10 and 64<=7*10
    # Fixed schedule: 7 for nine slots and one at the final slot.
    peak = max(comb(64,k)+int(k>=2) for k in range(0,64,7))
    print("7 lanes, 10 slots, peak persistent bits",(peak-1).bit_length())
    assert (peak-1).bit_length()==61


if __name__=="__main__":
    sign_twins()
    leakage()
    constants()
    adaptive_tree()
    receipt_cost()
