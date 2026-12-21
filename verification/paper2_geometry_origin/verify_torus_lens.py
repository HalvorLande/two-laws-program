"""Compact compensated lens. Exact torus field and linear response, numerical
finite kick map, and independent annular scattering controls. Python stdlib.
"""
from fractions import Fraction as Q
from math import acos, asin, exp, pi, sqrt, fsum


def solve(mat):
    """Gaussian elimination on the row-boundary equation. No float solves."""
    n = len(mat)
    for i in range(n):
        scale = mat[i][i]
        assert scale
        pivot = [Q(v, scale) for v in mat[i]]
        for j, row in enumerate(mat):
            if i != j and row[i]:
                mat[j] = [x-row[i]*p for x, p in zip(row, pivot)]
        mat[i] = pivot
    return [r[-1] for r in mat]


def torus(n):
    assert n % 8 == 0
    a, m = n//8, n//2
    # Rows y=0,m vanish by odd reflection. The top boundary as a
    # function of row one is circulant plus one forced vector.
    def march(first, rho):
        rows = [[0]*n, first]
        for y in range(1, m):
            r, prev = rows[-1], rows[-2]
            rows.append([4*r[x]-r[x-1]-r[(x+1) % n]-prev[x]-rho*(x == 0 and y == a)
                         for x in range(n)])
        return rows

    kernel = march([1]+[0]*(n-1), 0)[-1]
    forcing = march([0]*n, 1)[-1]
    first = solve([[kernel[(i-j) % n] for j in range(n)]+[-forcing[i]] for i in range(n)])
    rows = march(first, 1)
    assert not any(rows[-1])
    rows.extend([[-x for x in r] for r in rows[1:m][::-1]])
    assert len(rows) == n and sum(map(sum, rows)) == 0
    shear = []
    for y, r in enumerate(rows):
        for x, u in enumerate(r):
            xx = r[(x+1) % n]+r[x-1]-2*u
            yy = rows[(y+1) % n][x]+rows[y-1][x]-2*u
            rho = (x == 0)*((y == a)-(y == n-a))
            assert xx+yy == -rho
            if not rho:
                shear.append(xx-yy)
            if (x, y) == (0, 2*a):
                witness = xx, yy
    assert min(shear) < 0 < max(shear)
    assert witness[0] == -witness[1] < 0
    return rows, witness


def linear(rows, y, ax, ay):
    # First variation of transverse momentum, initial direction +x.
    n = len(rows)
    del ay  # transverse optical scale enters only beyond linear order here
    return ax*sum((rows[(y+1) % n][x]-rows[y-1][x])/2 for x in range(n))


def propagate(rows, y, ax, ay, eps):
    # One winding. Symplectic Euler for H_x=-A sqrt(1-p^2/B^2)
    # with log A=ax*eps*u, log B=ay*eps*u. The y interpolation is
    # quadratic through the nearest three rows. Stays in one cell.
    n = len(rows)
    shift = p = 0.
    def field(x):
        v = float(rows[y][x])
        lo, hi = float(rows[y-1][x]), float(rows[(y+1) % n][x])
        d, dd = (hi-lo)/2, hi+lo-2*v
        return eps*(v+shift*d+shift*shift*dd/2), eps*(d+shift*dd)
    for i in range(n):
        x = (i+n//2) % n
        u, du = field(x)
        A, B = exp(ax*u), exp(ay*u)
        next_p = p
        for _ in range(12):
            t = (next_p/B)**2
            assert t < 1
            rhs = p+A*du*(ax*sqrt(1-t)+ay*t/sqrt(1-t))
            if abs(rhs-next_p) < 1e-16:
                break
            next_p = rhs
        else:
            raise ArithmeticError("implicit momentum did not converge")
        p = rhs
        shift += A*p/(B*B*sqrt(1-(p/B)**2))
        assert abs(shift) < .5
    return asin(p/exp(ay*field(n//2)[0]))


def check_grid():
    for n in (16, 32, 64):
        rows, (xx, yy) = torus(n)
        print(f"N={n}, exterior scaled Hessian diagonal: {float(n*n*xx):.9f}, {float(n*n*yy):.9f}")
        if n == 16:
            print("N=16 unscaled exact xx =", xx)
        for y, target in ((0, Q(3, 4)), (n//4, -Q(1, 4))):
            for ax, ay in ((0, 0), (1, 1), (1, -1)):
                deriv = linear(rows, y, ax, ay)
                assert deriv == ax*target
                theta = propagate(rows, y, ax, ay, .01)
                if ax:
                    assert theta*target > 0
                else:
                    assert theta == 0
                h = .00001
                slope = (propagate(rows, y, ax, ay, h)-propagate(rows, y, ax, ay, -h))/(2*h)
                assert abs(slope-float(deriv)) < 1e-7
                if n == 32:
                    print(f" y={y}, exponents={(ax, ay)}, linear={deriv}, angle(.01)={theta:+.10f}")


def annulus():
    # R=1. Optical circumference radius B=r^(1-t), radial scale A=r^-s.
    # b=B cos(theta), dphi/dtheta = r^(t-s)/(1-t) in the annulus.
    b = .5
    alpha = acos(b)
    for s, t in ((0, 0), (.25, .25), (.25, 0)):
        assert b**(1/(1-t)) > .25
        def integrate(n):
            from math import cos
            values = ((b/cos(alpha*(i+.5)/n))**((t-s)/(1-t)) for i in range(n))
            return 2*alpha*(fsum(values)/n/(1-t)-1)
        angle = integrate(16384)
        assert abs(angle-integrate(8192)) < 1e-8
        if s == t:
            assert abs(angle-(2*pi/9 if s else 0)) < 1e-14
        else:
            assert angle > 0
        print(f"annulus optical exponents {(s,t)}: {angle:.10f} rad")


def static_control():
    # A single harmonic potential U=m/(2r) can parametrize an entire
    # static spherical vacuum metric. Coordinate identities at rational radii.
    for m in (Q(1, 2), Q(1), Q(3)):
        for r in (2, 4, 8, 16):
            u = m/(2*r)
            R = r*(1+u)**2
            lapse = (1-u)/(1+u)
            assert 1-2*m/R == lapse**2
            assert (1-u*u)**2/lapse**2 == (1+u)**4
            assert R**2 == r**2*(1+u)**4
    print("static spherical scalar parametrization checked")


if __name__ == "__main__":
    check_grid()
    annulus()
    static_control()
