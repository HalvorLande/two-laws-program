"""Gauge-curvature and audit controls. Python 3.10+, NumPy. No file writes."""

from fractions import Fraction as F
from itertools import product
from math import acos, cos, pi, sin, sqrt

import numpy as np


def tune(mu, ratio, ports):
    # Monotone branch. The analytic existence argument is in the note.
    lo, hi = 0., pi/2
    assert 2/pi < ratio < 1
    for _ in range(60):
        m = (lo+hi)/2
        if sin(m)/m > ratio:
            lo = m
        else:
            hi = m
    alpha = 2*(1-cos(m))/mu
    assert 0 < ports*alpha < 1
    assert abs(m*ratio/sin(m)-1) < 1.e-14
    return m, alpha


def curvature(label, band, mu, ratio, metric, ports):
    m, alpha = tune(mu, ratio, ports)
    assert abs(band(np.zeros(3))-mu) < 1.e-12

    def energy(k):
        return acos(1-alpha*band(k)/2)**2

    # Central differences in spanning and oblique directions.
    worst = 0.
    for direction in product((-1, 0, 1), repeat=3):
        if direction == (0, 0, 0):
            continue
        n = np.array(direction)/np.linalg.norm(direction)

        def coefficient(h):
            return (energy(h*n)+energy(-h*n)-2*m*m)/(2*h*h)

        estimate = (4*coefficient(.0005)-coefficient(.001))/3
        worst = max(worst, abs(estimate-alpha*metric))
    assert worst < 2.e-7
    # A changed clock spoils equality even with the same spatial operators.
    m2 = acos(1-alpha*mu/4)
    assert m2*ratio/sin(m2) < .999
    print(f"{label}: mass={m:.12f}, alpha={alpha:.12f}, alpha*S={alpha*ports:.9f}, "
          f"coefficient={alpha*metric:.12f}, max error={worst:.2e}")
    return alpha


def cubic():
    # Parity-cell Bloch matrix independent of the closed-form band formula.
    cell = list(product((0, 1), repeat=3))
    flips = []
    for i in range(3):
        mat = np.zeros((8, 8), dtype=int)
        for row, p in enumerate(cell):
            q = list(p)
            q[i] ^= 1
            mat[row, cell.index(tuple(q))] = (-1)**sum(p[:i])
        assert np.array_equal(mat@mat, np.eye(8))
        assert np.array_equal(mat.T, mat)
        for other in flips:
            assert not np.any(mat@other+other@mat)
        flips.append(mat)

    def matrix(k):
        return ((6 + 2*sum(1-np.cos(4*k)))*np.eye(8)
                - 2*sum(cos(x)*u for x, u in zip(k, flips)))

    mu = 6-2*sqrt(3)
    ratio = (16+1/sqrt(3))/17
    for k in product(np.linspace(-pi, pi, 9), repeat=3):
        v = np.array(k)
        values = np.linalg.eigvalsh(matrix(v))
        mid = 6+2*sum(1-np.cos(4*v))
        offset = 2*np.linalg.norm(np.cos(v))
        assert np.allclose(values, [mid-offset]*4+[mid+offset]*4, rtol=0, atol=1.e-11)
        assert min(values) >= mu-1.e-12
    alpha = curvature("Cubic lower", lambda k: np.linalg.eigvalsh(matrix(k))[0],
                      mu, ratio, 17, 6)
    # Without the long steps the same gap cannot match with a stable clock.
    assert 1/sqrt(3) < 2/pi
    assert alpha*6 < 1
    # Equality only to quadratic order. Along one axis the quartic terms differ.
    def quartic(massive):
        def sq(k):
            if massive:
                val = np.linalg.eigvalsh(matrix(np.array([k, 0., 0.])))[0]
            else:
                val = 2*(2-cos(k)-cos(4*k))
            return acos(1-alpha*val/2)**2
        h = .01
        return (sq(2*h)-4*sq(h)+3*sq(0))/(12*h**4)
    assert abs(quartic(True)-quartic(False)) > .01


def upper(fixed=False):
    # Three plane rotations with a reflection in each complementary direction.
    eye = np.eye(6)
    center = eye[0]
    if fixed:
        m = acos(5/8)
        ratio = sin(m)/m
        c = 2*(1-ratio)/(2+ratio)
    else:
        c, ratio = 1/4, 2/3
    s = sqrt(1-c*c)
    b = 1/(1+c)
    links = []
    for i in range(3):
        phi = 2*pi*i/3
        g = cos(phi)*eye[1]+sin(phi)*eye[2]
        w = sqrt(b)*center+sqrt(1-b)*g
        t = -sqrt(1-b)*center+sqrt(b)*g
        e = eye[i+3]
        u = (eye+(c-1)*(np.outer(w, w)+np.outer(e, e))-2*np.outer(t, t)
             +s*(np.outer(e, w)-np.outer(w, e)))
        assert np.allclose(u.T@u, eye)
        links.append(u)
    assert np.linalg.norm(links[0]@links[1]-links[1]@links[0]) > .1

    def matrix(k):
        return 6*eye-sum(np.exp(1j*x)*u+np.exp(-1j*x)*u.T for x, u in zip(k, links))

    assert np.allclose(np.linalg.eigvalsh(matrix(np.zeros(3))), [2-2*c]*3+[6-3*c]*2+[6])
    for k in product(np.linspace(-pi, pi, 9), repeat=3):
        assert abs(matrix(k)[0, 0]-6) < 1.e-12
        assert max(np.linalg.eigvalsh(matrix(k))) >= 6-1.e-12
    alpha = curvature("Nearest-neighbour upper", lambda k: np.linalg.eigvalsh(matrix(k))[-1],
                      6., ratio, 1, 3)
    if fixed:
        assert abs(alpha-1/8) < 1.e-14
        print(f"Fixed alpha=1/8: rotation cosine={c:.12f}")


def b5a():
    # Both branches of the earlier asymmetric twist at each sample.
    alpha = 1/8
    x, y, z = np.meshgrid(*([np.linspace(-pi, pi, 30, endpoint=False)]*3), indexing="ij")
    d = np.cos(z)-np.cos(x)
    r = np.hypot(d, np.cos(y))
    assert r.min() > 1.e-6
    grad2 = 4*(d*d*(np.sin(x)**2+np.sin(z)**2)+(np.sin(y)*np.cos(y))**2)/(r*r)
    for sign in (-1, 1):
        val = 6+sign*2*r
        speed2 = alpha*grad2/(4*val*(1-alpha*val/4))
        bound = alpha*(1-val/12)/(1-alpha*val/4)
        assert np.all(speed2 <= bound+1.e-12)
        print(f"Odd branch {sign:+d}: max sampled speed {sqrt(speed2.max()):.9f}")

    # Same odd-packet launch as B5a. Use the actual conserved edge energy.
    sites = np.arange(-14, 14)
    coords = np.meshgrid(sites, sites, sites, indexing="ij")
    a, _, c = coords
    signs = (-1, 1-2*((a+c) % 2), 1)
    envelope = np.exp(-.5*sum(t*t for t in coords)/3.2**2)
    profile = envelope*np.where((a+c) % 2 == 0, 2., 1-sqrt(5))

    def lap(u):
        return 6*u-sum(s*(np.roll(u, 1, i)+np.roll(u, -1, i)) for i, s in enumerate(signs))

    def density(u, v):
        delta, pair = u-v, u+v
        result = .5*(1-3*alpha)*delta**2
        for i, s in enumerate(signs):
            edge = alpha/8*((delta+s*np.roll(delta, -1, i))**2
                            +(pair-s*np.roll(pair, -1, i))**2)
            result += .5*(edge+np.roll(edge, 1, i))
        invariant = .5*np.sum(delta**2+alpha*u*lap(v))
        assert abs(result.sum()/invariant-1) < 1.e-12
        return result

    for axis in (0, 1):
        q = .55
        theta = [0., 0., pi]
        theta[axis] += q
        lam = 6-2*np.hypot(cos(theta[2])-cos(theta[0]), cos(theta[1]))
        w = acos(1-alpha*lam/2)
        phase = q*coords[axis]+pi*c
        v, u = profile*np.cos(phase), profile*np.cos(phase-w)

        def center(weight):
            return (weight*coords[axis]).sum()/weight.sum()

        start = density(u, v)
        for _ in range(22):
            v, u = u, 2*u-v-alpha*lap(u)
        final = density(u, v)
        assert abs(final.sum()/start.sum()-1) < 1.e-12
        proxy = abs(center(u*u+(u-v)**2))/22
        speed = (center(final)-center(start))/22
        assert abs(proxy-(.1258, .0596)[axis]) < .0001
        print(f"Axis {axis+1}: proxy {proxy:.7f}, conserved centroid change/tick {speed:.7f}")


def b5b():
    # Normalized disjoint events, with residual probability for no detection.
    cases = 0
    for i, j, k in product(range(17), repeat=3):
        if i+j+k > 16:
            continue
        a, b, c = F(i, 16), F(j, 16), F(k, 16)
        assert (a+b)-a-b == 0
        assert (a+b+c)-(a+b)-(a+c)-(b+c)+a+b+c == 0
        cases += 1
    assert max(abs(a*(b+c)+d*(b-c)) for a, b, c, d in product((-1, 1), repeat=4)) == 2
    # Every entry of this violating example is real.
    X, Z = np.array([[0., 1.], [1., 0.]]), np.diag([1., -1.])
    state = np.array([1., 0., 0., 1.])/sqrt(2)
    S = sqrt(2)*(np.kron(X, X)+np.kron(Z, Z))
    assert abs(state@S@state-2*sqrt(2)) < 1.e-13
    print(f"Classical controls: {cases} normalized triples, 16 deterministic assignments")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    cubic()
    upper()
    upper(fixed=True)
    b5a()
    b5b()
