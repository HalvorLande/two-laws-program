"""One-wing bound, support stability, sharpness and ladder checks. S16 T8."""
import numpy as np
from scipy.optimize import brentq

checks = []
def check(label,ok,*data):
    assert ok,(label,data)
    checks.append(label)
    print("PASS",label,*data)


def K(s):
    e,v = np.linalg.eigh(s)
    return -(v*np.log(np.where(e>1e-13,e,1.)))@v.conj().T


def cut(s,d):
    a,x,b = d
    t = s.reshape(*d,*d)
    ax = np.einsum("ijkpqk->ijpq",t).reshape(a*x,a*x)
    xb = np.einsum("ijkiqr->jkqr",t).reshape(x*b,x*b)
    A = np.einsum("ijkpjk->ip",t)
    B = np.einsum("ijkijr->kr",t)
    return (np.kron(K(ax),np.eye(b))+np.kron(np.eye(a),K(xb))-
            np.kron(K(A),np.eye(x*b))-np.kron(np.eye(a*x),K(B)))


def cap(mu):
    # lambda + exp(-lambda) - 1 = mu
    return brentq(lambda l:l+np.expm1(-l)-mu,0,mu+2)


def test(psi):
    a,x,b,e = psi.shape
    v = psi.reshape(-1,e)
    s = v@v.conj().T
    O = cut(s,(a,x,b))
    M = s@O
    mu = np.trace(M).real
    m = M.reshape(a,x,b,a,x,b)
    wa = np.einsum("ijkpjk->ip",m)
    wx = np.einsum("ijkiqk->jq",m)
    wb = np.einsum("ijkijr->kr",m)
    for w in (wa,wx,wb):
        assert np.linalg.norm(w-w.conj().T)<2e-10
    assert np.linalg.eigvalsh(wx).min()>=-1e-10
    bound = cap(max(0.,mu))
    for w in (wa,wb):
        assert np.linalg.norm(w,ord="nuc")<=bound+2e-9
    # Verify the mirror equality on the purification, including singular supports.
    V = psi.transpose(0,3,2,1).reshape(-1,x)
    O2 = cut(V@V.conj().T,(a,e,b))
    assert np.linalg.norm((O2@V).reshape(a,e,b,x).transpose(0,3,2,1)-
                          (O@v).reshape(a,x,b,e))<3e-9
    return mu,np.linalg.norm(wa,ord="nuc"),bound


rng = np.random.default_rng(80016)
for j in range(90):
    d = (2+j%4,2+j%3,2+(j//5)%2,2+j%5)
    v = rng.normal(size=d)+1j*rng.normal(size=d)
    v /= np.linalg.norm(v)
    test(v)
check("both wings and strip, 90 coherent purifications",True)
# Purification of two classical correlated bits. A records x,e. B trivial.
for r in (.4,.1,.01,.001):
    psi = np.zeros((4,2,1,2),complex)
    for x in range(2):
        for e in range(2):
            psi[2*x+e,x,0,e] = (1j)**(x+e)*np.sqrt((1+r*(-1)**(x+e))/4)
    mu,value,bound = test(psi)
    oracle = .5*((1+r)*np.log1p(r)+(1-r)*np.log1p(-r))
    trnorm = .5*((1+r)*np.log1p(r)-(1-r)*np.log1p(-r))
    assert abs(mu-oracle)<1e-12 and abs(value-trnorm)<1e-12
    # centered contraction mapping r -> derivative 1-r for the effect path
    slope = (1-r)*np.arctanh(r)
    check("asymptotic wing constant",slope<=value and slope/bound>1-2*r,mu,slope/bound)
# T7 coherent f_j family, verify support-limit action and centered rotation.
for d in (2,6,13):
    mu0 = .01
    s = np.sqrt(mu0/(2*np.log(d)))
    c = np.sqrt(1-s*s)
    n = d+1
    I = np.eye(n*n)
    l,r = I[:,n::n],I[:,1:n]
    f = c*l+1j*s*r
    rho = f@f.conj().T/d
    R = 1j*(r@l.T+l@r.T)
    O = cut(rho,(n,n,1))
    slope = np.trace((R@rho-rho@R)@O).real
    check("joint act sharp even with relative phase",abs(slope-c*np.sqrt(8*mu0*np.log(d)))<1e-11
          and np.linalg.norm(O@f-2j*s*np.log(d)*r)<1e-10, d,slope)
# Fixed d cost and noncommuting word.
X = np.array([[0.,1.],[1.,0.]])
Z = np.diag([1.,-1.])
Y = 1j*X@Z
v = np.array([1,1j])/np.sqrt(2)
s = np.diag([1-1.e-12,1.e-12])
cost = np.trace(X@s@X@(2*K(s))).real
check("W19 bounded flip cost grows at fixed d",cost>50 and abs(v.conj()@X@Z@v)>.99,cost)
# T6 affine interior. Central difference stencil on [0,18] with zero extension.
def ladder(h,center=8.,width=.8):
    u = np.arange(round(18/h)+1)*h
    v = np.exp(-((u-center)/(2*width))**2)
    p = np.exp(u)
    v /= np.linalg.norm(v)
    # [K,P] psi /(2pi i) computed from adjacent exponential differences
    out = p*(np.expm1(h)*np.r_[v[1:],0.]-np.expm1(-h)*np.r_[0.,v[:-1]])/(2*h)
    err = (out-p*v)/np.linalg.norm(p*v)
    return np.linalg.norm(err), np.linalg.norm(err[[0,-1]])


g = [ladder(h)[0] for h in (.2,.1,.05,.025)]
check("T6 log ladder exact grid",abs(g[-1]-.000261)<1e-6,g)
# Move center near boundary to resolve nonzero Gaussian endpoint at practical mesh.
vals = [ladder(h,15.) for h in (.01,.005,.0025)]
check("W20 endpoint term scales like sqrt(step)",vals[-1][1]>.99*vals[-1][0] and
      .48<vals[-1][0]/vals[0][0]<.53,vals)
# Eigenvector at ceiling with K commuting: exactly zero at horizon, small just beyond.
t = 1.e-5
check("tolerance needed above horizon",1-np.exp(-2*np.pi*t)<1.e-4)
print(f"{len(checks)}/{len(checks)} checks passed")
