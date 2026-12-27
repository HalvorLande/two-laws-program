"""S17 T5. What follows from unbounded support of a life? Read-only row audit."""
from pathlib import Path
import re
import numpy as np

passed=[]
def check(label,ok,*data):
    assert ok,(label,data)
    passed.append(True)
    print("PASS",label,*data)


base=Path(__file__).resolve().parents[2]/"papers"/"physics"
lines=(base/"all_rows.tex").read_text(encoding="utf-8").splitlines()
rows={}
for line in lines:
    m=re.match(r"([IV]+\.\d+) & \\emph\{([^}]+)\} &",line)
    if m:
        rows[m[2]]=line.split(" & ")[3].split()
direct={k for k,v in rows.items() if "0c" in v}
check("direct 0c dependencies",direct==set(
    "C 1 X moves P cone J G reach 20 pasts ends dark kept balance even magnets".split()),
      len(rows),sorted(direct))
parents={}
for path in sorted(base.glob("physics_[12]_*.tex")):
    tex=path.read_text(encoding="utf-8")
    for key,block in re.findall(r"\\begin\{result\}\{([^}]+)\}(.*?)\\end\{result\}",tex,re.S):
        if r"\basis{" in block:
            parents[key]=set(re.findall(r"\\res\{([^}]+)\}",block.split(r"\basis{")[-1]))


def depends(key):
    seen=set()
    stack=list(parents[key])
    while stack:
        p=stack.pop()
        if p not in seen:
            seen.add(p)
            stack.extend(parents.get(p,()))
    return seen


check("indirect dependencies need separate work",
      all("C" in depends(k) for k in ("edge","H","G","dark","18a","18b"))
      and {"kept","hole","18a"}<=depends("18b") and "edge" in depends("dark"),
      sorted(k for k in parents if "kept" in depends(k)))
# Pure tracial state contradiction through conditioning on a local projection.
P=np.diag([1.,0.])
I=np.eye(2)
Q=I-P
for d in (1,2,9):
    s=np.eye(2*d)/(2*d)
    a=np.kron(P,np.eye(d))
    b=np.eye(2*d)-a
    assert np.allclose(s,a@s@a+b@s@b) and np.isclose(np.trace(s@a),.5)
check("trace on a nontrivial factor is a mixture",True)
# Two alternative access patterns on Bell pairs. Every site individually accessible,
# correlation accessible only on the joint algebra.
phi=np.array([1,0,0,1])/np.sqrt(2)
R=np.outer(phi,phi)
Z=P-Q
check("single-site accessibility is not joint access",
      abs(np.trace(R@np.kron(Z,I)))<1e-13 and abs(np.trace(R@np.kron(I,Z)))<1e-13
      and np.isclose(np.trace(R@np.kron(Z,Z)),1))
# No longest age: a survival flag can change the state used in (E).
# At every step a fresh pair in |psi> has a success filter giving a Bell pair.
# Viewpoint receives first half only. The other half stores purification.
u=.1
psi=np.sqrt([1-u,0,0,u])
F=np.diag([np.sqrt(u/(1-u)),1.])
ok=np.kron(F,I)@psi
p=ok@ok
assert np.isclose(p,2*u) and np.allclose(ok/np.sqrt(p),phi)
for n in (1,3,7):
    s=np.diag([1-u,u])
    raw=np.ones((1,1))
    cond=raw.copy()
    for _ in range(n):
        raw=np.kron(raw,s)
        cond=np.kron(cond,I/2)
    assert np.linalg.norm(raw-cond)>.1 and p**n>0 and np.trace(cond)==1
check("every finite prefix possible, survivor and unconditional states differ",True,p)
# A finite internal duration respects calendar translation. Unbounded support
# does not imply a common N when every tick brings an independent bit.
birth=np.arange(80)
life=9
check("age cap can translate with birth",np.all((birth+15+life)-(birth+life)==15))
for N in (1,20,100):
    assert .9**(N+1)>0
check("finite a.s. geometric length can exceed every preset budget",True)
# Single-slice AdS arrival vs round trip. Central geodesic, c=1 and T=1.
ell=.5
check("AdS criteria separated",np.pi*ell/2<1<np.pi*ell and
      -3/ell**2 < -3*np.pi**2/4 and -3/ell**2 > -3*np.pi**2)
# Piecewise de Sitter. Exact shell k contribution R_k exp(-sum previous c_i)(1-exp(-c_k)).
def terms(c):
    k=np.arange(len(c))
    return np.exp(k*np.log(3.)-np.r_[0.,np.cumsum(c[:-1])])*(-np.expm1(-c))


k=np.arange(2000)
h=np.log(3.)
v=terms(np.where(k%2,2*h,.5*h))
w=terms(h+np.log((k+2)/(k+1)))
check("W12 occasional short rooms permit finite reach",abs(v[100:].sum())<1e-10)
check("W12 all durations strictly above threshold still allow harmonic divergence",
      np.allclose(w,(1-(k+1)/(3*(k+2)))/(k+1)))
# Correctability of a hidden multi-Kraus flag. Here two orthogonal syndrome
# images permit perfect recovery, unlike an unflagged random Z on one qubit.
X=np.array([[0.,1.],[1.,0.]])
v=np.array([1.,1j])/np.sqrt(2)
rho=np.outer(v,v.conj())
out=.8*np.kron(P,rho)+.2*np.kron(Q,Z@rho@Z)
W=np.kron(P,I)+np.kron(Q,Z)
fixed=(W@out@W).reshape(2,2,2,2).trace(axis1=0,axis2=2)
check("single Kraus sufficient but unnecessary given a correctable syndrome",
      np.allclose(fixed,rho) and abs(np.trace(fixed@X@Z))>.99)
print(f"{len(passed)}/{len(passed)} checks passed")
