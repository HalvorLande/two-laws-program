"""A57. Exact finite box bound, first-order controls and five-station ranging."""
from itertools import combinations, product
from math import sqrt
import numpy as np


def positive(g, threshold):
    """Strict positive definiteness by fraction-free leading minors."""
    a = [[int(x) - threshold*(i == j) for j, x in enumerate(row)]
         for i, row in enumerate(g)]
    denom = 1
    for i in range(len(a)):
        pivot = a[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                t = a[j][k]*pivot - a[j][i]*a[i][k]
                assert t % denom == 0
                a[j][k] = t//denom
        denom = pivot
    return True


def leap(v):
    # Integer numerators b_j = 4^j a_j with dt=h/2, a_0=a_1=v.
    prev, curr = v, 4*v
    for _ in range(1, 2*len(v)):
        spatial = sum(np.roll(curr, s, 0)-np.roll(curr, s, 1) for s in (-1, 1))
        prev, curr = curr, 8*curr+spatial-16*prev
    return curr


def finite_box(m):
    w, scale = m//4, 4**(2*m)
    pulse = np.zeros((m, m), dtype=object)
    pulse[0, 0] = 1
    response = leap(pulse)
    cols = np.array([np.roll(response, (i,j), (0,1)).ravel()
                     for i,j in product(range(w), repeat=2)])
    gram = cols @ cols.T
    def above(q):
        return positive(gram, (q*scale)**2)
    lo, hi = 0, 1
    assert above(lo)
    while above(hi):
        lo, hi = hi, 2*hi
    while hi > lo+1:
        mid = (lo+hi)//2
        if above(mid):
            lo = mid
        else:
            hi = mid
    assert above(lo) and not above(hi)
    print(f"Exact minimum t=1 norm ratio, M={m}: ({lo}, {hi}]")
    return lo


def curl_and_filter():
    m = 16
    a = np.zeros((m, m), dtype=object)
    a[4:6,4:6] = [[4,-2],[1,3]]
    x, s = np.roll(a,-1,1)-a, a-np.roll(a,-1,0)
    assert (np.roll(x,-1,0)-x+np.roll(s,-1,1)-s == 0).all()
    dist = np.minimum(np.arange(m), m-np.arange(m))
    mask = dist[:,None] < dist[None,:]
    e = sum(abs(np.fft.fft2(f.astype(float)))**2 for f in (x,s))
    frac = e[mask].sum()/e.sum()
    assert .4557 < frac < .4559
    def norm2(v):
        return (v*v).sum()
    gains = []
    for f in (x,s):
        g = leap(f)
        gains.append((norm2(g), norm2(f)))
    gx = sqrt(gains[0][0]/gains[0][1])/4**(2*m)
    joint = sqrt(sum(p for p,_ in gains)/sum(q for _,q in gains))/4**(2*m)
    assert 6.851e11 < gx < 6.853e11
    print(f"Curl unstable fraction {frac:.8f}, E_x gain {gx:.8g}, joint gain {joint:.8g}")
    projection = np.fft.ifft2(~mask)
    spill = (abs(projection[:,1:])**2).sum()
    print(f"Spill {spill:.6f} of input, {spill/(abs(projection)**2).sum():.6f} of projection")
    assert .164 < spill < .165
    # Nonzero trig-polynomial evaluations on an unstable product grid.
    for m in (8,16,32,64):
        w = m//4
        xfreq = range(-w//2, w//2)
        sfreq = range(m//2-w//2, m//2+w//2)
        assert all(min(i%m, -i%m) < min(j%m, -j%m) for i,j in product(xfreq,sfreq))
    assert abs(spill/(abs(projection)**2).sum()-.294143) < .000001
    assert (2*6-(-4)) % 16 == 0 and 6 > 4
    root = np.fft.ifft(32*np.abs(np.sin(np.pi*np.arange(16)/16)))
    assert abs(abs(root[8])-.197) < .0001
    assert abs(root).min() > .19


def physical_symbols():
    eye = np.eye(2, dtype=complex)
    x = np.array([[0,1],[1,0]], dtype=complex)
    y = np.array([[0,-1j],[1j,0]])
    z = np.diag([1,-1])
    gammas = [np.kron(x,eye), np.kron(y,eye), np.kron(z,x), np.kron(z,y)]
    for signs in ((1,1,1,-1), (-1,-1,-1)):
        mats = [g if u == 1 else 1j*g for g,u in zip(gammas,signs)]
        for k in product(range(-2,3), repeat=len(signs)):
            a = sum(v*g for v,g in zip(k,mats))
            q = sum(v*v*u for v,u in zip(k,signs))
            assert np.array_equal(a@a, q*np.eye(4))
            if q < 0:
                assert np.linalg.matrix_rank(a-1j*sqrt(-q)*np.eye(4)) == 2
            # Symmetric acoustic system on exactly the same coordinates.
            b = np.zeros((len(k)+1,)*2)
            b[0,1:] = b[1:,0] = k
            assert np.array_equal(b,b.T)
            assert np.allclose(np.linalg.eigvalsh(b),
                               [-np.linalg.norm(k)] + [0]*(len(k)-1) + [np.linalg.norm(k)])
        # Maxwell symbol. Use complex bilinear contraction, no conjugation.
        p = np.zeros(len(signs)+1, dtype=complex)
        p[0], p[-1] = 1j, 1
        up = p*np.array([1]+[-u for u in signs])
        pol = np.eye(len(p))[1]
        f = np.outer(p,pol)-np.outer(pol,p)
        assert np.any(f) and not np.any(up@f)
        assert all(p[i]*f[j,l]+p[j]*f[l,i]+p[l]*f[i,j] == 0
                   for i,j,l in combinations(range(len(p)),3))
    # A null characteristic can still be defective.
    n = np.array([[0,1],[0,0]])
    assert not (n@n).any()
    for k in (1,16,256):
        out = (eye+1j*k*n)[:,1]
        assert np.vdot(out,out) == 1+k*k
    print("750 Clifford/acoustic symbols, two nonzero Maxwell modes and Jordan control")


def echoes():
    # A full-site impulse, u[-1]=u[0], weights w_i/16. Scale the two
    # returns by 16 and 256, respectively, before recovering the moments.
    def returns(w):
        f = np.zeros((5,)*len(w), dtype=np.int64)
        origin = (0,)*len(w)
        f[origin] = 1
        def lap(v):
            return sum(a*(np.roll(v,1,i)+np.roll(v,-1,i)-2*v)
                       for i,a in enumerate(w))
        y = 16*f + lap(f)
        z = 32*y + lap(y) - 256*f
        a = 16-int(y[origin])
        b = int(z[origin])-256+48*a-a*a
        assert a == 2*sum(w) and b == 2*sum(t*t for t in w)
        assert a*a <= 2*len(w)*b
        return a,b
    for d in (1,2,3,4):
        for w in product((1,2,3),repeat=d):
            a,b = returns(w)
            assert (a*a == 2*d*b) == (len(set(w)) == 1)
            if a*a > 6*b:
                assert d == 4
    assert returns((2,2,2)) == returns((1,1,1,3)) == (12,24)
    assert returns((1,1,1,1)) == (8,8)
    print("120 impulse tests, 4D isotropic detection and exact 3D/4D echo twin")


def ranging():
    # Integer variance coefficients at scale 24.
    splits = [(p,q) for p in (1,2) for q in range(p,6-p)]
    costs = [12*(p-1)//p + 12*(q-1)//q for p,q in splits]
    assert costs == [0,6,8,9,12,14]
    def lengths(points, metric):
        return sorted(metric(a-b) for a,b in combinations(points,2))
    sq = lambda a: a@a
    # Orthogonal line segment and equilateral triangle, common midpoint/centroid.
    three = np.array([[0,0,sqrt(3)],[0,0,-sqrt(3)],[2,0,0],
                      [-1,sqrt(3),0],[-1,-sqrt(3),0]])
    assert np.allclose(lengths(three,sq), [7]*6+[12]*4)
    four = np.eye(5)-np.ones((5,5))/5
    assert np.linalg.matrix_rank(four) == 4
    assert np.allclose(lengths(four,sq), [2]*10)
    # Rescale ideal distances to 1, compare oriented wave and compass arrays.
    gram = (four[1:]-four[0]) @ (four[1:]-four[0]).T / 2
    v = np.array([1,1,-1,-1])
    surrogate = gram-np.outer(v,v)/8
    assert np.linalg.matrix_rank(surrogate) == 3 and np.allclose(surrogate@v,0)
    assert np.linalg.eigvalsh(surrogate)[0] > -1e-12
    assert np.max(abs(gram-surrogate)) == .125
    # A non-inner-product transit time makes the same ten equal readings in 3D.
    cube = np.array(list(product((0,1), repeat=3))[:5])
    assert lengths(cube, lambda a: abs(a).max()) == [1]*10
    # Independent fourth stencil direction is invisible to uniform lifts.
    def lap(u):
        return sum(np.roll(u,t,i)-u for i in range(u.ndim) for t in (-1,1))
    def lift(u):
        return np.repeat(u[...,None],4,axis=-1)
    a = np.zeros((4,)*3, dtype=object)
    a[0,0,0] = 1
    b = lift(a)
    ap,bp = a,b
    for _ in range(12):
        # integer numerators at dt=h/4, both recurrences start at zero velocity
        ap,a = 16*a,32*a+lap(a)-16*ap
        bp,b = 16*b,32*b+lap(b)-16*bp
        assert np.array_equal(lift(a),b)
    impulse = np.zeros((4,)*4, dtype=int)
    impulse[(0,)*4] = 1
    assert lap(impulse)[0,0,0,1] == 1
    print("Five stations: sharp squared ratio 12/7, Gram error 1/8, two controls")


if __name__ == "__main__":
    assert finite_box(8) == 10846
    assert finite_box(16) == 51507737
    curl_and_filter()
    physical_symbols()
    echoes()
    ranging()
