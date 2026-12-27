"""S19 T8. Explicit box transport, corners, integer routing, sector trap."""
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


from scipy.optimize import linprog


def box(shape):
    d = len(shape)
    idx = np.arange(np.prod(shape)).reshape(shape)
    edge = []
    face = []
    for j,L in enumerate(shape):
        a = np.moveaxis(idx,j,0)
        edge.extend(zip(a[:-1].flat,a[1:].flat))
        face.extend((j,s,x) for s in (0,-1) for x in a[s].flat)
    I = np.eye(idx.size)
    B = (I[[x for x,y in edge]]-I[[y for x,y in edge]]).T
    J = I[:,[x for _,_,x in face]]
    flow = np.zeros((len(edge),len(face)))
    # First average along the normal to the input face. Then average
    # successively along transverse directions. Never leave this box.
    for a in range(d):
        inflow = J.copy()
        inflow[:,[b!=a for b,_,_ in face]] = 0
        f = inflow.reshape(*shape,-1)
        for j in [a]+[b for b in range(d) if b!=a]:
            avg = np.broadcast_to(f.mean(axis=j,keepdims=True),f.shape)
            p = np.moveaxis(np.cumsum(f-avg,axis=j),j,0)[:-1]
            offset = sum(idx.size-idx.size//shape[k] for k in range(j))
            flow[offset:offset+p[...,0].size] += p.reshape(-1,len(face))
            f = avg
    return B,J,flow


rng = np.random.default_rng(8)
for shape in ((5,),(3,5),(3,4,5),(2,3,2,3)):
    B,J,F = box(shape)
    V,m = J.shape
    d,h = len(shape),min(shape)
    check(f"{shape} uniform charge for every incoming edge including corners",
          norm(J-B@F-1/V)<1e-11 and np.sqrt(m)/V<=np.sqrt(2*d)*h**(-(d+1)/2))
    check("worst energy bounded by 8 d^2 h",
          norm(F,2)**2 <= 8*d*d*h)
    g = rng.integers(-2,3,size=m)
    g[0] += V//3-g.sum()
    w = F@g
    floor = np.floor(w).astype(int)
    # Parallel source arcs for local charges. Incremental cost of choosing
    # ceil instead of floor on an internal bond is 2*floor+1.
    rhs = J@g-B@floor
    c = np.r_[2*floor+1,np.zeros(V)]
    sol = linprog(c,A_eq=np.c_[B,np.eye(V)],b_eq=rhs,bounds=(0,1),method='highs')
    assert sol.success
    z = np.rint(sol.x).astype(int)
    e,q = floor+z[:-V],z[-V:]
    check("integer route, Gauss exact, charges allowed, rounding cost",
          np.all(B@e+q==J@g) and np.all((0<=q)&(q<=1)) and
          e@e<=w@w+len(w)/4+1e-9)

# All sites have responding states, but fixing flavour occupations can
# disable them. Fill an immobile flavour whose charge pattern is +, -, 0
# on r, r, L-2r sites. Force independent charge +/- species empty.
for r in (4,8,16,32):
    L = r**3
    q = np.r_[np.ones(r,int),-np.ones(r,int),np.zeros(L-2*r,int)]
    E = q.cumsum()
    a = round(E.mean())
    E -= a
    check("bounded energy density does not guarantee legal resets",
          np.array_equal(E-np.roll(E,1),q) and E@E<=L and E.max()==r)
print(f"{len(checks)}/{len(checks)} checks passed")
