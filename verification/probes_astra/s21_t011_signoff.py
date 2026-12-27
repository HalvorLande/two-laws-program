"""Final independent tests of E1,E2 and K4. Exact exceptional gate witness."""
from math import sqrt, exp, log
from scipy.optimize import brentq
from s21_t008_gate_certificate import rank_mod
import numpy as np

checks = []


def check(label, test):
    if not test:
        raise AssertionError(label)
    checks.append(label)
    print("[PASS]", label)


norm = np.linalg.norm
pi = np.pi
adj = lambda A: A.conj().T


I = np.eye(2,dtype=int)
X = I[::-1]
Z = np.diag([1,-1])
k = np.kron
J = Z@X
write = k((I+Z)//2,k(I,I))+k((I-Z)//2,k(X,X))
P = k(Z,k(Z,Z))
I8 = np.eye(8,dtype=int)


def system(x,y,z):
    b = x*k(X,X)-y*k(J,J)+z*k(Z,Z)
    return np.vstack([k(g,I8)-k(I8,g.T) for g in (k(b,I),k(I,b),write)])


def rank_witness(couplings,ops):
    a = system(*couplings)
    v = np.column_stack([x.ravel() for x in ops])
    return (not np.any(a@v) and rank_mod(v,101)==len(ops)
            and rank_mod(a,101)==64-len(ops))


def peak(r,eta):
    # Independent derivative solution, including the +1 denominator.
    m=r/2
    beta=8*pi*m*(2-eta)
    A=16*pi**3*(100*m)**3/270
    if eta:
        E = 2*m*eta
        t = max(beta,(3*A/E)**.25)
        u = (t-beta)*E+A/t**3
    else:
        u = 0.
    def terms(z):
        a,b = sqrt(1-z),sqrt(1-z/4)
        x = sqrt(4*pi*m*m*z)
        debit = pi*m*m*((1-a)**2-4*(1-b)**2)
        D = 12*pi*m*m+u+debit
        return x,D,x*x/2*(1/a-1/b)-1-exp(-D)/2
    x,D,_ = terms(brentq(lambda z:terms(z)[2],0.,1-1.e-12))
    return x,log(x)-D-np.log1p(.5*exp(-D))


if __name__=="__main__":
    check("T9 zero-field (10,17,23) exact rank",rank_witness((10,17,23),[I8,P]))
    check("E2 unequal signed (1,-1,2) preserves |010><010|",
          rank_witness((1,-1,2),[I8,P,np.diag(I8[2])]))
    check("T10 equal X,Y example preserves vacuum",
          rank_witness((5,5,2),[I8,P,np.diag(I8[0])]))
    for a in [(0,1,-2),(1,-2,3),(-4,3,-2)]:
        check(f"distinct absolute strengths {a}",rank_witness(a,[I8,P]))
    L,val = peak(6,0)
    check("K4 exact objective optimum",abs(L-4.71306)<.0001 and
          abs(exp(val+108*pi)-3.73208)<.0001)
    for eta,ref in [(0,2.311034),(.5,1.689248),(1,1.271015)]:
        root = brentq(lambda r:peak(r,eta)[1]-log(1e-21*sqrt(4*pi/137.036)),1,3)
        print(eta,root)
        check("T9 crossing including +1",abs(root-ref)<1.e-6)
    for w,cut in [(1,1.7848),(2,1.7726)]:
        # Monotone right rectangles give lower integral estimates without quadrature.
        r = 3*sqrt(4*pi)
        z = np.arange(1,100001)/100000
        low = 2*r*np.mean(np.exp(w*9*pi*((1+np.sqrt(1-z*z))**2-4)))
        check(f"E1 conservative cutoff w={w}", low/(1+exp(9*pi*cut))>1.e-21*sqrt(4*pi/137.036))
    print(f"{len(checks)}/{len(checks)} checks passed")
