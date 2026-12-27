"""Transitive identity components, complex conjugation and a free relational rotor."""
from scipy.linalg import block_diag
from scipy.special import roots_gegenbauer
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


def pointer(d,L):
    a=(d-2)/2
    j=np.arange(1,L+1,dtype=float)
    r=.5*np.sqrt(j*(j+2*a-1)/((j+a)*(j+a-1)))
    vals,V=np.linalg.eigh(np.diag(r,1)+np.diag(r,-1))
    u=V[:,-1]
    def mean(t,I):
        return np.sum(2*r*u[1:]*u[:-1]*np.cos((2*j+d-3)*t/(2*I)))
    return vals[-1], mean


if __name__=='__main__':
    omega=np.exp(2j*pi/3)
    Z=block_diag(omega*np.eye(3),omega.conjugate()*np.eye(3))
    C=np.eye(6)[[3,4,5,0,1,2]]
    check("SU3 center leaves all fundamental rays",norm(Z[:3,:3]-omega*np.eye(3))==0)
    check("conjugation exchanges two distinct central characters",
          norm(C@Z@C-adj(Z))<1e-14 and abs(np.trace(Z))<6)
    check("real conjugation reverses orientation in C^3",np.linalg.det(np.diag([1,-1]*3))<0)
    check("-I is outside SU3",np.linalg.det(-np.eye(3))==-1)
    # Free oriented rotor, kinetic energy l(l+d-2)/(2I), hbar=1.
    for d in [3,4,5,7]:
        for L in (4,16,64):
            best,h=pointer(d,L)
            analytic=roots_gegenbauer(L+1,(d-2)/2)[0][-1]
            check(f"zonal pointer d={d}, L={L}",abs(best-analytic)<1e-13)
            for I in (1,10,1e4):
                T=2*I*.1/(2*L+d-3)
                assert h(T,I)>=np.cos(.1)*best-1e-13
            if d==5:
                print("5D L, initial mean, after t=0.2I, after t=2pi I",
                      L,best,h(.2,1),h(2*pi,1))
    print(f"{len(checks)}/{len(checks)} checks passed")
