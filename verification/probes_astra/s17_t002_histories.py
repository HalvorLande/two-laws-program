"""S17 T2. Separate absolute dates, recent histories, sampling rules and durable copies."""
import numpy as np
from scipy.linalg import expm

passes=[]
def check(label,ok,*data):
    assert ok,(label,data)
    passes.append(label)
    print("PASS",label,*data)


def adj(a):
    return a.conj().T


def ket(u):
    return np.outer(u,u.conj())


def unitary(rng,d):
    return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]


# Time mean retains coherences inside degenerate energies.
rng=np.random.default_rng(17002)
d=11
v=unitary(rng,d)
psi=unitary(rng,d)[:,0]
rho=ket(psi)
e=np.array([0.,0.,1.,1.,1.,2.5,4.,5.,5.,6.5,7.])
r=len(np.unique(e))
bar=rho*np.equal.outer(e,e)
check("pinching includes degenerate coherences",
      np.linalg.norm(bar-np.diag(rho.diagonal()))>.01 and
      np.linalg.eigvalsh(r*bar-rho).min()>-1e-12)
# Two-step history with a coherent first projector and noncommuting second projector.
P=v[:,:3]@adj(v[:,:3])
Q=ket(psi)
U=np.diag(np.exp(-1j*e))
A=P@adj(U)@Q@U@P
B=A+(np.eye(d)-P)@adj(U)@Q@U@(np.eye(d)-P)
true,trace=[np.trace(bar@m).real for m in (A,B)]
check("instrument denominator matters",abs(np.trace(rho@(B-adj(U)@Q@U)))>.01
      and 0<true<trace, true/trace)
# Loewner bounds using the exact Cesaro kernels and separated frequencies.
for discrete in (False,True):
    gap=np.abs(np.subtract.outer(np.exp(1j*e) if discrete else e,
                                np.exp(1j*e) if discrete else e))
    delta=gap[gap>0].min()
    for T in (1000,7000):
        diff=np.subtract.outer(e,e)
        if discrete:
            f=np.divide(np.expm1(-1j*diff*T),T*np.expm1(-1j*diff),
                        out=np.ones_like(rho),where=diff!=0)
        else:
            f=np.exp(-.5j*diff*T)*np.sinc(diff*T/(2*np.pi))
        avg=rho*f
        err=2*(r-1)/(delta*T)
        for sign in (1,-1):
            assert np.linalg.eigvalsh(err*bar+sign*(avg-bar)).min()>-1e-12
        share=(np.trace(avg@A)/np.trace(avg@B)).real
        assert abs(share-true/trace)<=2*err*(true/trace)/(1-err)
    check("relative window sandwich, continuous" if not discrete else
          "relative window sandwich, ticks",err<.03,err,share)
# Uniform mean can be exactly I/D with a pure start. All repeated local records
# tell the correct fact of the preceding tick, while few date from the first lap.
d=32
k=np.arange(d)
V=np.exp(2j*np.pi*np.outer(k,k)/d)/np.sqrt(d)
H=(V*(2*np.pi*k/d))@adj(V)
U=expm(-1j*H)
period=np.eye(d)[:,(k+1)%d]
check("clock shift from autonomous H, uniform dephasing",np.allclose(U,period)
      and np.allclose(abs(V[0])**2,1/d))
for T in (32,320,3200):
    records=np.nonzero(np.arange(1,T+1)%d==1)[0]+1
    assert np.all((records-1)%d==0) and np.mean(records==1)==d/T
check("relative predecessor true, absolute first occurrence vanishes",True)
# Unobserved local truth may beat rank counting at finite D with nonuniform diagonal weights.
# Construct V: first column has overlap sqrt(a) at start, equal remainder elsewhere.
for d in (16,64,256):
    a=(1+(d-1)/np.sqrt(d+1))/d
    q=np.sqrt(np.r_[a,np.full(d-1,(1-a)/(d-1))])
    x=np.eye(d)[:,0]-q
    V=np.eye(d)-2*ket(x)/(x@x)
    p=(V**2)@(V[0]**2)
    assert np.allclose(p,np.r_[2,np.ones(d-1)]/(d+1))
    assert np.isclose(p[0]/p[:2].sum(),2/3) and np.all(abs(V)>1e-10)
check("full support, nondegenerate phases, rare trace posterior 2/3 vs 1/2",True)
# A rank-r trace fully contained in a joint event algebra: if ||bar-I/d||op <= eps/d
# then ratios are relatively close. Weak unconditioned TV alone is insufficient.
check("near uniform measured populations still retain a biased rare conditional",
      abs(p-1/d).sum()/2<.004)
# Signed change telescopes, positive variation does not. Two-step stationary
# consistency does not persist when the middle alternative is not recorded.
had=np.array([[1.,1.],[1.,-1.]])/np.sqrt(2)
p0=np.diag([1.,0.])
p1=np.eye(2)-p0
u=p0@had@p0@had@p0
w=p0@had@p1@had@p0
inter=np.trace(u@adj(w))/2
check("stationary I/2, three times interfere",np.isclose(inter,.125),inter)
a=np.arange(1001)%2
check("zero signed rate, positive variation",np.diff(a).sum()==0 and
      np.maximum(np.diff(a),0).sum()==500)
# T1 first-coordinate indicator. Rational first orbit, uniform cell sampling not invariant.
cell=(10*np.arange(73)%73)*60//73
check("W6 uniform distinct cells vs equal ticks",len(set(cell))==60 and
      np.isclose((cell==0).mean(),2/73),2/73,1/60)
# The same translation rule on a conserved truthful sector and a decoy sector.
# Test the one-tick precursor against a visible mark shared across both sectors.
d=len(period)
mean=np.kron(np.diag([1.,0.]),np.eye(d)/d)
visible=np.kron(np.eye(2),np.diag(np.arange(d)==1))
preceding=np.kron(np.diag([1.,0.]),np.diag(np.arange(d)==0))
step=np.kron(np.eye(2),period)
obs=adj(step)@visible@step
joint=preceding@obs@preceding
check("visible mark beats full-room counting via conserved sector",
      np.isclose(np.trace(mean@joint)/np.trace(mean@obs),1) and
      np.isclose(np.trace(joint)/np.trace(obs),.5))
# Tick observation in a start-relative finite life. Exponential stopping
# can weight a recurrent room without changing its Hamiltonian.
gamma=.3
z=np.exp(-gamma*d)
check("geometric access selects first lap",1-z>.999 and np.isclose(1-z,1/sum(z**j for j in range(8))))
print(f"{len(passes)}/{len(passes)} checks passed")
