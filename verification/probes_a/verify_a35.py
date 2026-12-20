"""A35. Fixed gates, no eigenvector oracle. Run python -B -X utf8."""
from itertools import combinations, permutations, product
from math import sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")


def circuit(theta, twisted):
    # A-B-C order. Only the challenged AC gate is off the tree.
    h = np.array([[1,1],[1,-1]],complex)/sqrt(2)
    z = np.array([1,0],complex)
    ket = np.kron(np.kron(h[:,0],z),h[:,0])
    rho = np.outer(ket,ket.conj())
    def pt(w):
        return w.reshape((2,)*6).swapaxes(0,3).reshape(8,8) if twisted else w
    phase = np.exp(1j*theta)
    d = np.diag([1,1,1,1,1,phase,1,phase])
    w = pt(d @ pt(rho) @ d.conj().T)
    # Align Schmidt bases. The transpose changes Alice's basis by conjugation.
    v = h @ np.diag([1,np.exp(-1j*theta/2)])
    u = np.kron(np.kron(v.conj(),np.eye(2)),np.diag([1,-1j]) @ v)
    w = u @ w @ u.conj().T
    swap_bc = np.eye(8)[[0,2,1,3,4,6,5,7]]
    cx_ab = np.eye(8)[[0,1,2,3,6,7,4,5]]
    for gate in (swap_bc,cx_ab,np.kron(h,np.eye(4))):
        w = gate @ w @ gate.conj().T
    p = np.diag(w)
    assert np.max(abs(p.imag)) < 1e-12 and abs(sum(p)-1)<1e-12
    if twisted:
        assert abs(p[6]+np.sin(theta/2)/2) < 1e-12
    else:
        assert p.real.min() >= -1e-12
    return p[6].real


def graphs():
    checked = 0
    for n in range(2,6):
        pairs = list(combinations(range(n),2))
        assignments = [(1,)+s for s in product((1,-1),repeat=n-1)]
        for signs in product((0,1,-1),repeat=len(pairs)):
            edges = [(i,j,s) for (i,j),s in zip(pairs,signs) if s]
            g = {0:1}
            for i in range(n):
                for a,b,s in edges:
                    if a in g: g.setdefault(b,g[a]*s)
                    if b in g: g.setdefault(a,g[b]*s)
            if len(g)!=n: continue
            bad = any(g[i]*g[j]!=s for i,j,s in edges)
            roots = sum(all(h[i]*h[j]==s for i,j,s in edges) for h in assignments)
            assert roots == int(not bad)
            checked += 1
    print("Connected signed graphs through 5 vertices:",checked)


def wires():
    def counts(d):
        return sum(all(d[f[x*2+y]]==f[(1-x)*2+1-y] and f[x*2+y]==f[y*2+x]
                       and f[2*x]!=f[2*x+1] for x,y in product(range(2),repeat=2))
                   for f in product(range(4),repeat=4))
    by_fixed = {}
    for d in permutations(range(4)):
        if any(d[d[i]]!=i for i in range(4)): continue
        k=sum(d[i]==i for i in range(4))
        by_fixed.setdefault(k,set()).add(counts(d))
    assert by_fixed[0]=={0} and all(min(by_fixed[k])>0 for k in (2,4))
    print("Anonymous deterministic exchanges by number of fixed words:",by_fixed)
    # A capacity-neutral coding of the entire T-bit exchange using T bits
    # when physical symmetry acts as -2-z on the binary word's integer value.
    for t in range(1,8):
        q = 1<<t
        for x,y in product(range(q),repeat=2):
            msg=(x+y)%q
            assert ((q-1-x)+(q-1-y))%q == (-2-msg)%q
            assert ((msg-x)%q,(msg-y)%q)==(y,x)


if __name__=="__main__":
    for theta in (np.pi/2,np.pi):
        print("Local outcome 110, twisted/aligned:",circuit(theta,True),circuit(theta,False))
    graphs()
    wires()
