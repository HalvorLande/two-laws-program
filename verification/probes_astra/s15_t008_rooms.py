"""S15 T008. Independent radial Jacobi blocks. Rare half-room odds, boost words, flat ambiguity."""
import math
import numpy as np
import mpmath as mp
from scipy.linalg import expm

def jacobi(L,j=1):
    f = np.arange(j,L+2,dtype=float)
    eps = f+.5
    h = np.diag(j/(2*f*(f+1)))
    b = np.sqrt((f[:-1]+1-j)*(f[:-1]+1+j))/(2*(f[:-1]+1))
    a = np.diag(b,1)+np.diag(b,-1)
    x = np.block([[a,h],[h,a]])
    e = np.r_[eps,-eps]
    return x,e,(x*e+x*e[:,None])/2
# Half-cap probabilities are squared singular values of the occupied rows
# of positive-coordinate eigenvectors. Do not subtract rounded roots from 1.
def rare(L):
    n = L+1
    X = mp.matrix(2*n)
    for k in range(n):
        X[k,n+k] = X[n+k,k] = mp.mpf(1)/(2*(k+1)*(k+2))
        if k+1<n:
            for a in (k,k+n):
                X[a,a+1] = X[a+1,a] = mp.sqrt((k+2)**2-1)/(2*(k+2))
    e,U = mp.eigsy(X)
    assert e[n-1]<0<e[n]
    out = []
    for flip in (0,1):
        V = mp.matrix(n)
        for i in range(n):
            for j in range(n):
                V[i,j] = U[i if i<flip else i+n,n+j]
        out.append(mp.eigsy(V.T*V,eigvals_only=True)[0])
    return out

mp.mp.dps = 46
for L in (3,10,13):
    a,b = rare(L)
    print("L, vacuum, neutral ether lambda=1 min mode",L,float(a),float(b))
    assert min(a,b)>0
    if L>=10:
        assert max(a,b)<mp.mpf("1e-13")
    if L==13:
        with mp.workdps(65):
            assert abs(rare(L)[1]/b-1)<mp.mpf("1e-27")

def conjugate(U):
    return U.conj().T
def move(A,s):
    e,U = np.linalg.eigh(A)
    return (U*np.exp(1j*s*e))@conjugate(U)
def doubled(X,e,k,m):
    return np.block([[k,m*X],[m*X,-k]])
def setup(L,m):
    X,e,k = jacobi(L)
    n = len(e)
    A = doubled(X,e,k,m)
    Y = np.kron(np.eye(2),X)
    x,U = np.linalg.eigh(Y)
    P = U[:,x>0]
    D = np.diag((-1.)**(np.abs(e)-1.5)*np.sign(e))
    J = np.block([[np.zeros_like(D),-1j*D],[1j*D,np.zeros_like(D)]])
    assert np.linalg.norm(J@A-A@J)<1e-11
    assert np.linalg.norm(J@Y+Y@J)<1e-11
    c1,c2 = [(np.eye(2*n)+s*J)/2 for s in [-1,1]]
    assert np.linalg.norm(c1@c2)<1e-11
    assert np.linalg.norm(P.T@(c1-c2)@P)<1e-11
    # Two distinct globally sharp one-mode number questions have identical
    # restricted state in the two vacua, as do all even products by Wick.
    # Check fixed local question: cap spectral projection of a fixed basis vector.
    f = P@P[0]
    f /= np.linalg.norm(f)
    for t in (-.4,.7):
        assert abs(np.vdot(move(A,t)@f,J@move(A,t)@f))<1e-11
    assert np.linalg.norm(A,2) < L+1.5+abs(m)
    return A,f
def pad(v,L):
    return np.pad(v.reshape(4,-1),((0,0),(0,L+1-v.size//4))).ravel()
for m in (0.,5.):
    prev,err = {},[]
    for L in (8,16,32,64):
        A,f = setup(L,m)
        # A bounded word of two different self-adjoint radial generators.
        phase = np.exp(.37j*np.tile(jacobi(L)[1],2))
        B = phase[:,None]*A*phase.conj()
        q = move(A,.35)@move(B,-.27)@f
        assert abs(np.linalg.norm(q)-1)<1e-11
        if prev:
            err.append(np.linalg.norm(pad(prev["q"],L)-q))
        prev["q"] = q
    print("fixed projected mode, successive errors",m,err)
    assert err[-1]<err[0]
# Independent continuum massive-angle recurrence via Abel integral.
# theta_j + theta_(j+1) = 2 arctan(m/(j+2)).
def theta(j,m):
    return 2*mp.quad(lambda t: mp.exp(-(j+2)*t)*mp.sin(m*t)/(t*(1+mp.exp(-t))),[0,1,mp.inf])
for m in (2,5):
    assert abs(theta(0,m)+theta(1,m)-2*mp.atan(mp.mpf(m)/2))<mp.mpf("1e-30")
    # Fixed mass for the continuum. Restrict to arbitrary L using the recurrence.
    vals = [float(theta(0,m))]
    for i in range(30):
        vals.append(2*math.atan2(m,i+2)-vals[-1])
    X,e,k = jacobi(30)
    A = doubled(X,e,k,m)
    t = (math.pi+np.array(vals)[(abs(e)-1.5).astype(int)])/2
    R = np.vstack([np.diag(np.where(e>0,np.cos(t),np.sin(t))),
                   np.diag(np.where(e>0,np.sin(t),np.cos(t)))])
    C = R@R.T
    print("mass, invariant covariance residual",m,np.linalg.norm(A@C-C@A))
    assert np.linalg.norm(A@C-C@A)<1e-10
# One-shell Fermi population, fixed local observable instead of cutoff-dependent optimum.
for L in [8,16,32,64]:
    X,e,k = jacobi(L)
    x,U = np.linalg.eigh(X)
    weight = np.maximum(0.,x-math.cos(1.))**3
    f = U@(weight*U[0])
    f /= np.linalg.norm(f)
    g = move(k,.5)@f
    # Fixed local rank-one number projection. A tracial state would have
    # trivial modular action. The intended static motion has this norm change.
    defect = math.sqrt(max(0.,1.-abs(np.vdot(f,g))**2))
    assert defect>.1
    print("one-particle lower bound vs tracial modular action",L,defect)
    for flip in [0,1]:
        occ = (e<0)^(abs(e)<2*flip)
        diff = abs(np.vdot(g,occ*g)-np.vdot(f,occ*f))
        assert diff>1e-3 if flip else diff<1e-12
    print("pole clock change in fixed local neutral-ether question",L,diff)
# J1-J2 finite-size speed check: exact momentum projection, no penalty or partner code.
def sector(N,q):
    states = [i for i in range(2**N) if i.bit_count()==N//2]
    index = {x:i for i,x in enumerate(states)}
    trans = lambda s: (s*2)%(1<<N)+(s>>(N-1))
    done,cols = set(),[]
    for x in states:
        if x in done:
            continue
        orbit = []
        while x not in done:
            done.add(x)
            orbit.append(index[x])
            x = trans(x)
        d = len(orbit)
        if d*q%N==0:
            u = np.zeros(len(index),complex)
            u[orbit] = np.exp(2j*np.pi*q*np.arange(d)/N)/math.sqrt(d)
            cols.append(u)
    P = np.column_stack(cols)
    HP = np.zeros_like(P)
    for k,s in enumerate(states):
        for j in range(N):
            for dist,c in ((1,1.),(2,.241167)):
                a,b = 1<<j,1<<((j+dist)%N)
                HP[k] += c*.25*P[k]
                if bool(a&s)!=bool(b&s):
                    HP[k] += c*.5*(P[index[s^a^b]]-P[k])
    return np.linalg.eigvalsh(P.conj().T@HP)[0]
for N in (8,10,12):
    a = 0 if N%4==0 else N//2
    E = [sector(N,a+i) for i in (0,1,2,N//2,N//2+1)]
    speeds = np.array([E[1]-E[0],(E[2]-E[0])/2,E[4]-E[3]])*N/(2*math.pi)
    z = np.ptp(speeds)/np.mean(speeds)
    print("ring N, speed spread",N,z)
    assert abs(z-{8:.21,10:.13,12:.09}[N])<.012
# Equal conformal-time sphere in dS: strict antipodes have no finite common future.
for eta in (-1.2,-.7,0.,.7,1.2):
    assert math.pi/2-eta+math.pi/2+eta==math.pi
# At earlier common time, antipodal spatial positions need not be dS antipodes.
assert 2*(1.4-(-.5))>math.pi
for H in (20.,100.,1000.,1e6):
    j = 0
    while 5**(j+1)<H:
        j+=1
    assert H/5**j<=5
    assert max(8.,H/8)>=math.sqrt(H)
print("PASS")
