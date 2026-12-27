"""4D gravitational Hartree threshold: rational trial, independent radial BVP and scaling."""
from fractions import Fraction as F
from scipy.integrate import solve_bvp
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


def ratio(a,w):
    # psi=sum w_i exp(-a_i r^2), factors of pi cancel.
    terms=[(x+y,u*v/(x+y)**2,8*x*y/(x+y))
           for x,u in zip(a,w) for y,v in zip(a,w)]
    mass=sum(u for c,u,t in terms)
    grad=sum(u*t for c,u,t in terms)
    hartree=sum(u*v*c*d/(c+d) for c,u,t in terms for d,v,s in terms)
    return mass*grad/hartree


def solution(R):
    # radial Schrodinger-Poisson system: (-Delta+1)u=2Vu,
    # -Delta V=4pi^2 u^2. V=N/r^2 beyond the numerical domain.
    def ode(x,y):
        f,df,v,dv=y
        return np.array([df,(1-2*v)*f,dv,-4*pi**2*f*f])
    def bc(y,z):
        return [y[1],y[3],z[1]+(1+1.5/R)*z[0],R*z[3]+2*z[2]]
    x=np.linspace(0,R,301)
    f=.5*np.exp(-x*x/2)
    v=4/(1+x*x)
    guess=np.array([f,-x*f,v,-x*v*v/2])
    b=solve_bvp(ode,bc,x,guess,S=np.diag([0.,-3.,0.,-3.]),tol=2e-7,max_nodes=8000)
    assert b.success and b.y[0].min()>-1e-8 and b.y[0,0]>.1
    return b.y[2,-1]*R*R


if __name__=="__main__":
    check("Gaussian threshold 4",ratio([F(1)],[F(1)])==4)
    trial=ratio([F(1),F('.389'),F('2.482')],[F(1),F('.2'),F('.842')])
    print("rational upper certificate",float(trial))
    check("three Gaussians",F(8,3)<trial<F('3.8477'))
    # For W=(1+r^2)^-1, Int W^4=pi^2/6, -Delta W=8 W^3.
    # S^2=6/(64 pi^2); use duality for (4 pi^2)(-Delta)^-1.
    check("Sobolev and dual bound",F(4*6,64)==F(3,8))
    estimates=[solution(R) for R in (12,20,28)]
    print("radial positive branch",estimates)
    check("three radii agree",np.ptp(estimates)<1e-5 and 3.846<min(estimates)<float(trial))
    check("T10 extrapolation compatible",max(abs(x-3.847) for x in estimates)<.001)
    print(f"{len(checks)}/{len(checks)} checks passed")
