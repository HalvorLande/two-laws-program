"""Independent finite, floating-point slab audit for operational_bits.md.

Diagonalize only the transverse directions. Each real transverse eigenmode
contributes one periodic chain. Work in nats, count both cut faces.
"""
from itertools import product
import math
import numpy as np


def slab(n, width, normal, cx, *, mass2=0.25, alpha=0.0):
    assert 0 < width < n and 0 <= normal < 3 and cx > 0 and mass2 > 0 and alpha >= 0
    # Add alpha * (1D x-Laplacian)^2. This changes O(q_x^4), leaving
    # the quadratic symbol and every metric proper area fixed at fixed cx.
    h = 4*np.sin(np.pi*np.arange(n)/n)**2
    spectra = [cx*h + alpha*h**2, h, h]
    along = spectra.pop(normal)
    i, j = np.indices((width, width))
    offsets = (i-j) % n
    # +/- momentum degeneracy, including the even Nyquist mode just once.
    modes = [(k, 1 if 2*k in (0, n) else 2) for k in range(n//2+1)]
    assert sum(w for _, w in modes) == n
    terms = []
    for (p, wp), (q, wq) in product(modes, repeat=2):
        w = np.sqrt(mass2 + spectra[0][p] + spectra[1][q] + along)
        x = np.fft.ifft(0.5/w).real[offsets]
        mom = np.fft.ifft(0.5*w).real[offsets]
        # XP is similar to L^T P L for X=LL^T. No discarded complex roots.
        L = np.linalg.cholesky(x)
        nu = np.sqrt(np.linalg.eigvalsh(L.T @ mom @ L))
        assert nu.min() >= 0.5-1e-12
        t = nu[nu > 0.5]-0.5
        terms.append(wp*wq*float(np.sum((1+t)*np.log1p(t)-t*np.log(t))))
    return math.fsum(terms)


def main():
    for n in (7, 10, 16, 24, 40, 64):
        w = n//2
        cx = (0.5, 1.0, 2.0)
        sx, sy = (np.array([slab(n, w, axis, c) for c in cx]) for axis in (0, 1))
        if n == 7:
            np.testing.assert_allclose(sx, [0.925797, 1.953690, 3.741748], atol=6e-7, rtol=0)
            np.testing.assert_allclose(sy, [2.540581, 1.953690, 1.445433], atol=6e-7, rtol=0)
            assert abs(slab(n, n-w, 1, 2)-sy[2]) < 1e-10
        assert abs(sx[1]-sy[1]) < 1e-10
        assert np.all(np.diff(sx) > 0) and np.all(np.diff(sy) < 0)
        # A common eta, even if cx-dependent, requires Sx/Sy=sqrt(cx).
        ratios = sx/(sy*np.sqrt(cx))
        assert ratios[0] < 0.65 and ratios[2] > 1.6
        print(f"N={n:2d}  Sx/(2N^2)={sx/(2*n*n)}  Sy/(2N^2)={sy/(2*n*n)}")
        print(f"      eta_x/eta_y={ratios}   adjacent Sy ratios={sy[:-1]/sy[1:]}")
    for alpha in (0, 0.25, 1):
        x, y = [slab(24, 12, a, 1, alpha=alpha)/(2*24**2) for a in (0, 1)]
        print(f"same g=I, alpha={alpha}: eta_x={x:.9f} eta_y={y:.9f} ratio={x/y:.6f}")
        if alpha:
            assert x > base > y
        else:
            assert abs(x-y) < 1e-11
            base = x


if __name__ == "__main__":
    main()
