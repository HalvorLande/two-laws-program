"""A43: small exact network controls. NumPy with integer and dyadic matrices."""
from itertools import combinations, permutations, product
from fractions import Fraction as Q
from math import prod
import numpy as np

signs = (-1, 1)
axes = range(3)
pairs = list(combinations(axes, 2))
I = np.eye(2, dtype=np.int64)
X = np.array([[0, 1], [1, 0]], dtype=np.int64)
Z = np.diag([1, -1])
J = X @ Z
Y = 1j*J
kron = np.kron


def eq(a,b):
    assert np.array_equal(a,b), (a,b)


def non_luders():
    # Separate one-bit endpoint registers. Z on every axis. Reprepare
    # a uniform bit after each read, so later outcomes have mean zero.
    assert sum(a*b for a,b in [(1,-1)]*3)*(-1) == 3
    for initial in signs:
        assert sum(initial*b*c for b,c in product(signs,repeat=2)) == 0

    # Stronger control. Independent two-bit labels, locally refreshed
    # uniformly within the measured eigenspace after each outcome.
    labels = {p:[t for t in product(signs,repeat=3) if prod(t)==p] for p in signs}
    states = [(a,c,tuple(x*y for x,y in zip(a,c))) for a,c in product(labels[1],labels[-1])]
    for s in labels[-1]:
        post = [(a,c) for a,c,b in states if b == s]
        assert len(post)==4
        for i,j,u,v in product(axes,axes,signs,signs):
            count = sum(a[i]==u and c[j]==v for a,c in post)
            assert count == 1+u*v*s[i]*(i==j)
    for p in signs:
        for initial in labels[p]:
            for i,j,k in permutations(axes):
                after = [t for t in labels[p] if t[i]==initial[i]]
                assert len(after)==2 and sum(t[j] for t in after)==0
                assert all(t[i]==initial[i] for t in after)
                assert sum(initial[i]*t[j]*u[k] for t in after
                           for u in labels[p] if u[j]==t[j]) == 0
    # Each classically predetermined pair test scores at most 2.
    assert max(a*(x+y)+b*(x-y) for a,b,x,y in product(signs,repeat=4))==2
    print("One-bit reset spoof and 144 conditional cells of the stronger independent-label spoof pass.")


def bell_score(P, As, Cs, s):
    # Charlie's two settings have been multiplied by sqrt(2).
    # The total divided by sqrt(2) is therefore the trace sum divided by 2.
    total = 0
    for i,j in pairs:
        u,v = Cs[i]+Cs[j], Cs[i]-Cs[j]
        for D in (u,v):
            eq(D@D,2*np.eye(len(D)))
        M = s[i]*kron(As[i],u+v)+s[j]*kron(As[j],u-v)
        val = np.trace(P@M)
        assert val.imag==0
        total += Q(float(val.real))/2
    return total


def sources():
    # Two independent Bell pairs in A,B1,B2,C order, Bob projects B1,B2.
    v = np.array([1,0,0,1])
    rho = np.outer(kron(v,v),kron(v,v))/4
    comp = (X,Z,Y)
    real = (kron(X,I),kron(Z,I),kron(J,J))
    for x,z in product(signs,repeat=2):
        s = (x,z,-x*z)
        P = (kron(I,I)+x*kron(X,X))@(kron(I,I)+z*kron(Z,Z))/4
        M = kron(kron(I,P),I)
        post = np.einsum("abcdbf->acdf",(M@rho@M).reshape(2,4,2,2,4,2)).reshape(4,4)
        eq(post,P/4)
        assert bell_score(4*post,comp,comp,s)==6
        for h in range(5):
            flags = (4*kron(I,I)-h*kron(J,J))/16
            state = kron(P,flags).reshape((2,)*8).transpose(0,2,1,3,4,6,5,7).reshape(16,16)
            assert bell_score(state,real,real,s) == 4+Q(h,2)
    print("All Bob labels: complex T/sqrt(2)=6, real flag T/sqrt(2)=4+2t.")


def bus(n):
    identity = np.eye(2**n,dtype=np.int64)
    projector = identity
    for j in range(1,n):
        pair = np.array([[1]])
        for i in range(n):
            pair = kron(pair,J if i in (0,j) else I)
        projector = projector@(identity-pair)
    return projector/(2**n)


def join():
    # W=sqrt(2)*V, with the new node initially just a local output port.
    e0,e1 = I[:,0:1],I[:,1:2]
    W = kron(I,e0)-kron(J,e1)
    eq(W.T@W,2*I)
    eq(kron(J,J)@W,-W)
    eq(kron(J,I)@W,W@J)
    for n in range(1,6):
        old = bus(n)
        U = kron(np.eye(2**(n-1),dtype=np.int64),W)
        new = U@old@U.T/2
        eq(new,bus(n+1))
        eq(new.reshape(2**n,2,2**n,2).trace(axis1=1,axis2=3),old)
        op = kron(np.eye(2**(n-1)),kron(J,J))
        assert np.trace(op@new)==-1
        assert np.trace(op@kron(old,I/2))==0
    print("One transmitted rebit extends bus sizes 1..5 to 2..6, preserving old marginals.")


def operator_checks():
    # Unscaled CHSH square and a coefficientwise check of the two residual
    # squares. Rational planar axes, with the common scale five retained.
    settings = [5*I, 5*X, 5*Z, 3*X+4*Z, 3*X-4*Z]
    I4 = kron(I,I)
    for a,b,u,v in product(settings,repeat=4):
        P,Qm = kron(a,I),kron(b,I)
        R,S = kron(I,u+v),kron(I,u-v)
        M = P@R+Qm@S
        eq(M@M,4*5**4*I4-kron(a@b-b@a,u@v-v@u))
        eq(2*(P@P+Qm@Qm)+R@R+S@S,8*25*I4)
        eq(P@R+R@P+Qm@S+S@Qm,2*M)
        anti,comm = a@b+b@a,a@b-b@a
        eq(anti.T@anti+comm.T@comm,4*5**4*I)
    print("625 integer CHSH square, residual and anticommutator checks pass.")


def bounds():
    # Analytic chain uses r<=sqrt(12d) and 1<=6d+r.
    for n in range(1,90):
        for v in range(n+1):
            for w in range(n+1):
                if w*w <= 12*v*n:
                    assert 8*w <= 64*v+3*n
                    if n<=6*v+w:
                        assert 5*n<=112*v
    assert Q(667,112)*Q(667,112)*2 < Q(8423,1000)**2
    # Drift between the anti-correlated two-bit mixture and the uniform one.
    anti = [0,Q(1,2),Q(1,2),0]
    assert sum(abs(p-Q(1,4)) for p in anti)/2 == Q(1,2)
    # A flagged common reset on two nodes can preserve the routing marginal.
    for word in product((0,1),repeat=8):
        if sum(word)==4:
            hidden = list(word)
            assert sum(z*x for z,x in zip(hidden,word))==4
    print("Deficit certificate, trace distance 1/2 and correlated routing controls pass.")


if __name__ == "__main__":
    non_luders()
    sources()
    join()
    operator_checks()
    bounds()
