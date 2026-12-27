"""S19 T5. Channel imbalance in the physical one-particle ladder of T2."""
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


from scipy.linalg import block_diag,expm
rng = np.random.default_rng(19)
X,Y = np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]])
for L,M,r in ((4,2,2),(5,3,3),(6,4,7)):
    # Ordered by total electric flux from -ML to +ML. Every allowed
    # hop increases the coordinate by 1 and moves the particle one site.
    n = 2*L*M+1
    T = np.eye(n,k=-1)
    E = np.full(L,-M)
    V = []
    for j in range(n):
        assert np.array_equal(E-np.roll(E,1),np.eye(L,dtype=int)[-j%L]-np.eye(L,dtype=int)[0])
        V.append(E@E/2)
        if j<n-1:
            E[(-j-1)%L] += 1
    I = np.eye(n)
    B = I[:,r:n-r]
    F = I[:,:r+1]
    R = I[:,n-r:]
    U = T@B@B.T
    rem = np.column_stack((I[:,:r],R))
    out = np.column_stack((F,I[:,n-r+1:]))
    U += out@np.linalg.qr(rng.normal(size=(2*r,2*r)))[0]@rem.T
    check("arbitrary endpoint mixing forces unit return norm",
          norm(U.T@U-I)<1.e-12 and abs(norm(F.T@U@R,2)-1)<1.e-12)
    A = rng.normal(size=(n,n))
    U = expm(.02*(A-A.T))@U
    delta = norm((U-T)@B,2)
    check("robust under interior error",
          0<delta<.5 and norm(F.T@U@R,2)**2>=1-delta**2-1.e-12)
    # A reflection can instead change grading at an endpoint.
    flip = np.block([[T,I[:,:1]@I[:,:1].T],[R[:,-1:]@R[:,-1:].T,T.T]])
    g,h = (np.kron(x,I) for x in (X,Y))
    check("reflecting completion unitary, fails simultaneous hermiticities",
          norm(flip.T@flip-np.eye(2*n))==0 and
          norm(g@flip@g-flip.T)+norm(h@flip@h-flip.T)>1)
    W = block_diag(U,U.T)
    D = np.eye(2*n)-W
    H = g@D
    axial = h@(np.eye(2*n)-D/2)
    electric = np.diag(V+V)
    check("repaired GW kinetic symmetry, electric breaking",
          norm(H@axial-axial@H)<1.e-12 and norm(electric@axial-axial@electric)>1)
print(f"{len(checks)}/{len(checks)} checks passed")
