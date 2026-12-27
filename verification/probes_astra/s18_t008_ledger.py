"""S18 T8. Interacting check and audit of inputs claimed in F4."""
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


from pathlib import Path
import sys
import re
from scipy.sparse.linalg import expm_multiply
root = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'verification/probes_opus'))
from s18_t007_forces import Chain,ray

# Compare scalar and vector response using T7's exact sector matrices.
for anis in (.5,-.4):
    rows = []
    for N in (8,10,12,14):
        c = Chain(N,anis,.1)
        P,gap = ray(c)
        s = N/8
        f = np.sin(2*pi*(np.arange(c.l)+.5)/N)**4
        op = f@c.sz[:c.l]
        v = c.mod(op*c.W,lambda k:np.exp(-k/4)).astype(complex)
        M = max(abs(op))/norm(v)
        v /= norm(v)
        Kv = c.mod(v,lambda k:k)
        S, SK = expm_multiply(-s*P,np.stack([v,Kv],axis=1)).T
        R = -1j*(c.mod(S,lambda k:k)-SK)
        B = 2*pi*s*(P@S)
        sig = np.vdot(v,B).real
        ratio = np.vdot(v,R).real/sig
        residual = norm(R-B)/norm(B)
        pw = norm(P@c.W)
        exc = norm(expm_multiply(1j*s*P,c.W.astype(complex))-c.W)
        assert exc <= min(2,s*pw,np.sqrt(2*s*max(0,gap)))+1e-10
        print(f"Delta={anis}, N={N}, kap/2pi={ratio:.4f}, vector={residual:.4f}, "
              f"M={M:.2f}, sigma={sig/(2*pi):.4f}, ||P Om||={pw:.5f}, shift={exc:.5f}")
        rows.append([ratio,residual,M,exc])
    check(f"Delta={anis}: scalar reconstructed, vacuum shift bounded",0<rows[-1][0]<1)
    check(f"Delta={anis}: nontrivial vector residual persists in these samples",
          min(row[1] for row in rows)>.01)
# Necessity trap for chi: Dicke square with k=floor(sqrt(N)).
for N in (100,10000,1000000):
    k = int(np.sqrt(N))
    chi = (N-k)*(k+1)/N
    assert chi>=.95*np.sqrt(N) and chi/N <= 1.1/np.sqrt(N)
check("T5 Dicke example has divergent chi yet vanishing ratio when k~sqrt(N)",True)
# Uniformity trap: same tracial state, exact preparation at fixed M.
for d in (2,8,32):
    A = np.diag(np.exp(1j*np.arange(d)))
    assert abs(norm(A,2)-1)<1e-10 and abs(norm(A@np.eye(d)/np.sqrt(d))-1)<1e-10
check("there are nontrivial unit-cost targets in every standard room in this family",True)
# Small trace distance on faithul diagonals, arbitrarily different modular gaps.
for u in (.1,.001,.00001):
    p = np.array([u,1-u])
    q = np.array([u**3,1-u**3])
    assert norm(p-q,1)/2 < u and abs(np.log(p[0]/q[0]))>abs(np.log(u))
check("trace distance does not control modular generator without spectral conditioning",True)
# Read-only dependency audit. Capture basis, not mentions in discussion.
tex = (root/'papers/physics/physics_1_quantum_spacetime_gravity.tex').read_text(encoding="utf-8")
rows = dict(re.findall(r"\\begin\{result\}\{([^}]+)\}(.*?)\\end\{result\}",tex,re.S))
deps = {k: set(re.findall(r"\\res\{([^}]+)\}",v.split(r"\basis")[-1])) for k,v in rows.items()}
def ancestors(k,seen):
    for dep in deps.get(k,()):
        if dep not in seen:
            seen.add(dep)
            ancestors(dep,seen)
    return seen

check("5,6,7 have no reach ancestor",all(k in rows and 'reach' not in ancestors(k,set()) for k in '567'))
check("9,13 name reach directly, 20 through both",
      all('reach' in deps[k] for k in ('9','13')) and {'9','13'}<=deps['20'])
check("P concerns commuting questions, X rotations and 6 null energy",
      'commute' in rows['P'] and 'rotations' in rows['X'] and 'momentum' in rows['6'])
print(f"{len(checks)}/{len(checks)} checks passed")
