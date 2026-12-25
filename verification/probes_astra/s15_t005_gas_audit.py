"""Sprint 15 T005. Regressions on v2 with frozen code and separate exact tests."""
import itertools
from pathlib import Path
import math
import numpy as np
from scipy.linalg import expm

base = Path(__file__).resolve().parents[1]/"probes_opus"
def defs(name,split):
    code, sep, _ = (base/name).read_text(encoding="utf8").partition(split)
    assert sep
    lib = {}
    exec(compile(code,name,"exec"),lib)
    return lib
v1 = defs("s15_t001_consistency_and_facts.py",'print("--- 1. F1a')
v2 = defs("s15_t004_harness_v2_and_f2.py",'print("--- 1. F1a')
World, born, drive = (v2[k] for k in ("World","born","drive"))
O = (0,0,0)
r = (1,0,0)
I = np.eye(2)
X,Y,Z = v2["PAULI"]
norm = np.linalg.norm
kron = np.kron
def test(title,w,want=()):
    got = v2["broken"](w)[0]
    print(title,"failed",got)
    assert set(got)==set(want)

# v1 ambient-sector regression and closest v2 equivalents. Distinguishable
# registers mean there is no discarded singlet sector in v2.
w1 = v1["Round"](1)
assert all(b for l in v1["clauses"](w1).values() for _,b in l)
assert norm(w1.h-np.trace(w1.h)*w1.P/np.trace(w1.P))<1e-10
for coeff in [-.4,0.]:
    g = v1["Grid"](3)
    sing = (np.eye(4)-g.spin_swap)/2
    g.h = .8*(np.eye(4)-sing)+coeff*sing
    assert all(ok for _,ok in v1["clauses"](g)["2b"]) == (coeff!=0)
    # In v2 a superposition of singlet and triplet is physically accessible.
    assert norm(drive(World(),1j*sing,(I+X)/2,(I+Z)/2))>.3
test("scalar pair",World(extra=lambda w,a,b,d,r,x,v,t:1j*np.eye(4)-w.law(a,b,d,r)),["0i","0g"])
def distortion(k):
    def odds(rho,answers):
        p = born(rho,answers)[0]
        if len(p)==k:
            p = p*(1+(p-.2)**2*(p-.8)**2*(1+p))
            p /= sum(p)
        return p,p
    return odds
test("old odds",World(odds=distortion(2)),["0g"])
w = World(odds=distortion(3))
test("three outcomes",w)
def price(effects):
    return w.odds(I/2,[q*I for q in effects])[0]
assert abs(price([.1,.2,.7])[:2].sum()-price([.3,.7])[0])>1e-5
# Cancel the FULL coupling for the speed shell of radius 2. All moves preserved.
def delete(w,a,b,d,r,x,v,t):
    return -w.law(a,b,d,r) if a==b and sum(i*i for i in r)==4 else 0.
w = World(extra=delete)
test("missing shell despite 2b",w)
assert norm(w.law(0,0,O,(2,0,0)))>.1 and norm(w.full(0,0,O,(2,0,0),O,O,0))==0
# 2c tested at t=0 only. Translation, boosts and rotations all preserved here.
def hide(w,a,b,d,r,x,v,t):
    return -w.law(a,b,d,r) if d!=O and t<20 else 0.
w = World(reach=1,extra=hide)
test("late nonlocality and preferred tick",w)
assert norm(w.full(0,0,r,r,O,O,20))>.1 and norm(w.full(0,0,r,r,O,O,0))==0
# facts() uses tags instead of density. Product ups across the twin have zero entropy.
w = World(pairs="twin",twin=True,state="up")
assert v2["facts"](w)[0]["(E)"]
reduced = np.trace(w.whole().reshape(2,2,2,2),axis1=1,axis2=3)
assert np.trace(reduced@reduced)==1
# Test 0a, 0b, 0c proxies and actual a-b symmetry.
w = World()
rho = w.whole()
assert abs(np.trace(rho@rho)-1)<1e-12
assert max(norm(kron(u,u)@rho@kron(u,u).conj().T-rho) for u in w.acts)<1e-10
print("level-exchange difference",norm(w.law(0,0,O,r)-w.law(1,1,O,r)))
assert norm(w.law(0,0,O,r)-w.law(1,1,O,r))>.1
A = w.law(0,0,O,r)
B = w.law(0,1,O,O)
assert norm(drive(w,A,I/2,(I+Z)/2))>.1
assert norm(drive(w,B,I/2,(I+Z)/2))<1e-10
U,V = kron(expm(.2*A),I),kron(I,expm(.2*B))
print("ordered pulse difference",norm(U@V-V@U))
assert norm(U@V-V@U)>.05
# Three registers at one place. Two alike speed-0 levels and a third speed r.
# Lift and sum the generators to remove ordering ambiguity.
A3,B3 = kron(A,I),kron(I,B)
C3 = kron(w.law(0,1,O,r).reshape(2,2,2,2),np.ones((1,1,1,1)))
C3 = np.einsum("abcd,ef->aebcfd",C3,I).reshape(8,8)
G = A3+B3+C3
assert norm(G+G.conj().T)<1e-12
assert norm(expm(.23*G).conj().T@expm(.23*G)-np.eye(8))<1e-11
# Real register case: compute rank of projection of so(9) on invariant subspace.
w = World(real=True)
M = np.stack([w.even(q,O,O,False).ravel() for q in w.parts()])
assert norm(M)<1e-12
def spin(n):
    a,b,c = n
    return np.array([[0,-c,b],[c,0,-a],[-b,a,0.]])
def real_pair(n):
    T = np.outer(n,n)-np.eye(3)*np.dot(n,n)/3
    return kron(spin(n),T)-kron(T,spin(n))
v = np.array(r)
G = real_pair(v)
assert norm(G+G.T)<1e-12 and norm(w.swap@G@w.swap-real_pair(-v))<1e-12
for m in v2["TURNS"]:
    Q = kron(m,m)
    assert norm(Q@G@Q.T-real_pair(m@v))<1e-12
for H in (G,w.swap@G@w.swap):
    A,B = np.diag([1.,0.,0.]),np.diag([0.,1.,0.])
    assert norm(drive(w,H,np.eye(3)/3,B))<1e-12
    assert norm(drive(w,H,A,B)-drive(w,H,B,B))>1.
# Infinite gas tail per level at d=0, max-norm shells k>R with 24k^2+2 sites.
# 15 orthonormal complex basis elements, coefficient <=1.5, twirl contractive.
for R in (4,40,400):
    tail = 1.5*math.sqrt(15)*26/(3*R**3)
    print("one-level interaction tail bound beyond",R,tail)
# An arbitrary convex family of local depolarizing readouts. Symmetric interval
# estimates for I/2 do not imply that a single price governs every repeated run.
for vis in (.95,1.):
    effects = [vis*(I+s*Z)/2+(1-vis)*I/2 for s in (-1,1)]
    assert norm(sum(effects)-I)<1e-12
    assert abs(np.trace((I/2)@effects[0])-.5)<1e-12
    assert 2*math.sqrt(2)*vis**2>2
# Four probabilities in swing are NOT a common probability law.
assert .95*.25*4<1 and (.95*.25+.05)*4>1
# Finite singleton-pair phase and auxiliary unobservable coin: transitivity,
# invariant measure and invisible label are compatible without a quotient.
bits = list(itertools.product([0,1],repeat=2))
assert {(x,1-y) for x,y in bits}==set(bits)
assert all(x==(x,1-y)[0] for x,y in bits)
print("PASS")
