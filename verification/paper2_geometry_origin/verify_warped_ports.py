"""A8.2. Exact strip holonomy, a matched flat torus, and wave controls.

All decisions use rational arithmetic. Decimal displays are for orientation.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

HALF = F(1, 2)
NU = F(1, 4)


def profile(n, load):
    # Period two, C^3 bump. A seal raises the amplitude of the record stripe.
    h = F(2, n)
    return [1+load*max(F(0), 1-4*(h*i-1)**2)**4 for i in range(n)]


def asin_bounds(z, m=7):
    # 0 <= z < 1. Each coefficient is positive and at most one.
    assert 0 <= z < 1
    lower = sum(F(comb(2*k, k), (2*k+1)*4**k)*z**(2*k+1) for k in range(m))
    return lower, lower+z**(2*m+1)/(1-z*z)


def edge(f, i, j, flat):
    return 1/f[(j if flat else i) % len(f)]**2


def geometry(n, load):
    h = F(2, n)
    f = profile(n, load)
    # Same multiset of y-edge weights, each entry repeated n times.
    assert [edge(f, i, 0, False) for i in range(n)] == [
        edge(f, 0, j, True) for j in range(n)]
    # Flat control: develop into the Euclidean cover (i*h,Y[j]).
    Y = [F(0)]
    for j in range(n):
        Y.append(Y[-1]+h*f[j])
        assert (Y[-1]-Y[-2])**2 * edge(f, 0, j, True) == h*h
    assert Y[-1] == h*sum(f)
    # Curved control: congruent isosceles trapezoids in each column.
    tilt = [(f[(i+1) % n]-f[i])/2 for i in range(n)]
    assert all(abs(t) < 1 for t in tilt)
    changes = [tilt[i-1]-tilt[i] for i in range(n)]
    assert sum(changes) == 0  # angular cancellation also telescopes after asin
    for i, d in enumerate(changes):
        assert 2*d == 2*f[i]-f[i-1]-f[(i+1) % n]
    if load == 0:
        assert not any(changes)
        return F(0), F(0)
    assert min(changes) < 0 < max(changes)
    i = n//2
    z = tilt[i-1]
    assert z == -tilt[i] and z > 0 and f[i] == 1+load
    # At the central maximum, signed defect = 4 asin(z).
    # Area per vertex is one quarter of each incident trapezoid.
    lo, hi = asin_bounds(z)
    area = h*h*(f[i]+f[i-1])/2
    # 1-z^2 <= sqrt(1-z^2) <= 1-z^2/2.
    return 4*lo/(area*(1-z*z/2)), 4*hi/(area*(1-z*z))


def refinement():
    assert geometry(16, F(0)) == (0, 0)
    for load in (F(1, 4), HALF):
        target = 32*load/(1+load)
        last = F(0)
        for n in (16, 32, 64, 128, 256, 512):
            lo, hi = geometry(n, load)
            assert last < lo <= hi < target
            last = hi
            print(f"N={n:3} load={load} K at crest ~[{float(lo):.10f}, {float(hi):.10f}]")
        assert target-lo < F(1, 1000)
        print("smooth K at crest", target, "flat control exactly zero")


def wave_tests():
    # Continuum quadratic forms and exact frozen finite-stencil dispersions.
    f = profile(32, HALF)
    for i, w in enumerate(f):
        c = edge(f, i, 0, False)
        assert w*w*c == 1
        for ux, uy in product(range(-2, 3), repeat=2):
            q = ux**2+c*uy**2
            assert 3*q/3 == q  # simultaneous tripling of stiffness and inertia
            split = ux**2+c*c*uy**2
            assert (split != q) == (w != 1 and uy != 0)
        # q_y = pi/2. The h^2 L^2 correction changes the frozen branch.
        ell = 2*c
        assert NU**2*ell < NU**2*(ell+ell**2/4) < 4
    assert NU**2*(8+8**2/4) < 4
    assert edge(f, 16, 0, False) == F(4, 9)
    # Equal cones permit different massive acceleration at rest.
    x = F(1, 4)
    w = 1+HALF*(1-4*x*x)**4
    derivative = -32*HALF*x*(1-4*x*x)**3
    assert w == f[20] and -derivative/w == F(864, 593)
    print("crest y-speed squared 4/9 vs 16/81, rest acceleration 0 vs", -derivative/w)


def stencil():
    # Unfrozen, variable edge operator. Generate the exact first time slice
    # from a unit impulse and identically zero previous slice.
    n = 16
    f = profile(n, HALF)
    sites = list(product(range(n), repeat=2))

    def L(u, f):
        return {(i, j): 2*u[i, j]-u[(i-1) % n, j]-u[(i+1) % n, j]
                +edge(f, i, j, False)*(2*u[i, j]-u[i, (j-1) % n]-u[i, (j+1) % n])
                for i, j in sites}

    def step(u, old, alpha, widths=f):
        v = L(u, widths)
        z = L(v, widths)
        assert sum(v.values()) == sum(z.values()) == 0
        assert sum(u[p]*z[p] for p in sites) == sum(t*t for t in v.values())
        return {p: 2*u[p]-old[p]-NU**2*(v[p]+alpha*z[p]) for p in sites}

    zero = dict.fromkeys(sites, F(0))
    seed = zero.copy()
    seed[8, 0] = F(1)
    s, t = step(seed, zero, 0), step(seed, zero, F(1, 4))
    assert s[10, 0] == 0 and t[10, 0] == -F(1, 64)
    assert step(seed, s, 0) == step(seed, t, F(1, 4)) == zero
    print("same IR, exact 2-hop response at tick 1:", s[10, 0], t[10, 0])

    # Switch at fixed field data, then advance a full step. Compare the
    # staggered energy before and after each local record update.
    def dot(u, v):
        return sum(u[p]*v[p] for p in sites)

    def energy(u, old, widths):
        return (sum((u[p]-old[p])**2 for p in sites)/NU**2
                +dot(u, L(old, widths)))/2

    u = old = seed
    previous = profile(n, F(0))
    for load in (F(1, 4), HALF, HALF):
        current = profile(n, load)
        assert all(a <= b for a, b in zip(previous, current))
        work = (dot(u, L(old, current))-dot(u, L(old, previous)))/2
        future = step(u, old, 0, current)
        assert energy(future, u, current)-energy(u, old, previous) == work
        assert step(u, future, 0, current) == old
        if load == F(1, 4):
            assert work == -F(9, 25)
        if previous == current:
            assert work == 0
        print("post-seal load", load, "work on field", work)
        old, u, previous = u, future, current


if __name__ == "__main__":
    refinement()
    wave_tests()
    stencil()
