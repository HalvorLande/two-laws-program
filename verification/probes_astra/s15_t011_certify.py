"""S15 T011. Exact rational certificates for 010 half-room faithfulness.
NumPy only proposes brackets and inverse matrices. All acceptance tests use integers.
No claim on all n except for absence of zero coordinate and the three-shell test."""
from fractions import Fraction as F
from math import lcm
import numpy as np
import sympy as s

lam,k,z = s.symbols("l k z",positive=True)
def d(i):
    return lam/(2*(lam+i)*(lam+i+1))
def a(i):
    return i*(2*lam+i)/(4*(lam+i)**2)
odd = k/(2*(lam+k))
even = -(2*lam+k)/(2*(lam+k))
assert s.simplify(odd.subs(k,1)-d(0))==0
for this,prev in [(odd,even),(even,odd)]:
    assert s.simplify(this-d(k-1)+a(k-1)/prev.subs(k,k-1))==0
# n=3. det B=0 iff the sole negative eigenvector is isotropic for S.
A = s.Matrix([[d(0),1,0],[a(1),d(1),1],[0,a(2),d(2)]])-z*s.eye(3)
p = s.factor(A.det()).as_numer_denom()[0]
q = s.factor(s.trace(A.adjugate()*s.diag(1,-1,1))).as_numer_denom()[0]
R = 4*lam**5-16*lam**4-99*lam**3+117*lam**2+648*lam+324
assert s.simplify(s.resultant(p,q,z)/(8*(lam+2)*(lam+3)*R))==1
assert all(R.subs(lam,i)!=0 for i in s.divisors(324))
left,right = s.Rational(320976,100000),s.Rational(320977,100000)
assert R.subs(lam,left)*R.subs(lam,right)<0
common = (2*lam**3-3*lam**2-27*lam-18)/(8*lam*(lam+3))
assert 2*right**3-3*left**2-27*left-18<0
for t in (p,q):
    assert s.rem(s.factor(t.subs(z,common)).as_numer_denom()[0],R,lam)==0
print("All n: coordinate gap at zero for positive lambda. n=3 zero of B between",left,right)

# Rational similarity gives unit superdiagonal and a_i on subdiagonal.
# Eigenvectors, first component 1, are the leading characteristic minors.
scale = 1<<106
def certify(n,j):
    ds = [F(j,2*(j+i)*(j+i+1)) for i in range(n)]
    aa = [F(i*(2*j+i),4*(j+i)**2) for i in range(n)]
    h = lcm(*(x.denominator for x in ds+aa))
    D = [int(x*h)*scale for x in ds]
    H = h*scale
    E = [int(x*h)*scale*H for x in aa]
    def sign(x):
        # H^n det((x/scale)I-M), evaluated exactly at a dyadic endpoint.
        p,q = 0,1
        x *= h
        for u,v in zip(D,E):
            p,q = q,(x-u)*q-v*p
        return (q>0)-(q<0)
    tri = np.diag(np.sqrt([float(x) for x in aa[1:]]),1)
    guesses = np.linalg.eigvalsh(tri+tri.T+np.diag([float(x) for x in ds]))
    columns = []
    past = -2*scale
    for guess in guesses:
        c = int(float(guess)*scale)
        lo,hi = c-(scale>>38), c+(scale>>38)
        assert past<lo and lo*hi>0
        past = hi
        a,b = sign(lo),sign(hi)
        assert a*b<0
        while hi-lo>1:
            mid = (lo+hi)//2
            r = sign(mid)
            if not r:
                lo=hi=mid
            elif r==a:
                lo=mid
            else:
                hi=mid
        # n disjoint sign changes for degree n enclose all n eigenvalues.
        # Intervals in units 1/scale, flooring/ceiling directed by integer division.
        pl=ph=0
        ql=qh=scale
        col=[]
        for u,v in zip(D,E):
            col.append((ql,qh))
            t = [(x*h-u)*y for x in (lo,hi) for y in (ql,qh)]
            pl,ph,ql,qh = ql,qh,(min(t)-(v//H)*ph)//H,-((-max(t)+(v//H)*pl)//H)
        columns.append((lo>0,col))
    assert sum(pos for pos,_ in columns)==(n+1)//2
    for flip in ([0,1] if j==1 else [0]):
        # Scale row i by 2^i. Diagonal similarity commutes with the sign flips.
        L,U = [],[]
        for pos,col in columns:
            low,high = [],[]
            for i,(a,b) in enumerate(col):
                if not pos and (i+(i<flip))%2:
                    a,b=-b,-a
                low.append(a<<i)
                high.append(b<<i)
            L.append(low)
            U.append(high)
        L,U = np.array(L,dtype=object).T,np.array(U,dtype=object).T
        B = (L+U).astype(float)/(2.*scale)
        Y = np.linalg.inv(B)
        # Integer approximate left inverse divided by scale.
        Z = np.array([[int(x*scale) for x in row] for row in Y],dtype=object)
        eye = np.eye(n,dtype=int).astype(object)*(2*scale**2)
        # Enclose ||I - Z/scale B_exact||_infinity. <1 implies invertibility.
        err = abs(eye-Z@(L+U))+abs(Z)@(U-L)
        bound = max(err.sum(axis=1))
        assert isinstance(bound,int) and bound<2*scale**2,(j,n,flip,bound/(2*scale**2))
        yield bound/(2*scale**2)

out = [list(certify(n,j)) for j in range(1,18) for n in range(1,19-j)]
assert len(out)==153 and sum(map(len,out))==170
print("153 vacuum blocks + 17 modified neutral blocks, max certified inverse residual",max(map(max,out)))
# Trace/KMS on one even two-mode algebra. Active generator vs passive covariance.
I = np.eye(2)
z = np.diag([1.,-1.])
A = np.array([[0.,1.],[1.,0.]])
psi = np.array([1.,0.])
assert np.linalg.norm((A@z-z@A))>1 and np.allclose(A@I-I@A,0)
assert np.allclose((A@psi)@(A@z@A.T)@(A@psi),psi@z@psi)
assert not np.allclose((A@psi)@z@(A@psi),psi@z@psi)
print("PASS")
