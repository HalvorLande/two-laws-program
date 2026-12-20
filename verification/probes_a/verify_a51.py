"""A51. Exact integer packing, cover constants, symbolic identities, numerical controls."""
from fractions import Fraction as Q
from math import isqrt
import sympy as sp
import numpy as np


def ceil_sqrt_ratio(a, b):
    root = isqrt(a // b)
    return root + int(root * root * b != a)


def packing(q, expected, expected_b52):
    n = 2**16
    S = 2**(32-q//2)
    assert q % 2 == 0 and S*S*2**q == n**4
    # Reconstruct B52 grid using strictly larger than 2 eps spacing.
    sep = Q(2, n) * Q(1000001, 1000000)
    width_sq = Q(12, 2**q) / sep**2
    b52 = (1+isqrt(width_sq.numerator // width_sq.denominator)) * (1+Q(1,2)//sep)
    assert b52 == expected_b52
    # n levels in [-1,1] with step 2/(n-1) > 2/n. At each V level use
    # a symmetric interval of radius sqrt(12 delta |V|). Count endpoints
    # on equally spaced rows by exact integer comparisons, no real rounding.
    den = (n-1) * 2**q
    count = 0
    for i in range(n):
        num = 12 * abs(2*i-(n-1)) * n**2
        m = ceil_sqrt_ratio(num, den)
        assert (m-1)**2 * den < num <= m**2 * den
        assert num <= n**2 * den
        count += m
    assert 9*count > 20*S
    assert (count-1).bit_length() == (4*S-1).bit_length() == expected
    print(f"q={q}: B52={b52:,}, A51={count:,}, 90% lower > {2*S:,}, "
          f"cover <= {4*S:,}, optimum {expected} bits")


def cover():
    d = Q(1,1024)
    # Uniform worst-case constants, using the largest delta and eps/sqrt(delta).
    assert 12*(1+16*d) < Q(7,2)**2
    assert Q(7,2)+Q(1,4) < 4
    b = Q(11,500)
    assert Q(12,9)*2*(1+16*b)**2*(1+4*b) < Q(5,2)**2
    a = Q(1,50)
    assert b-2*d > a
    assert (1/(18*a*a)+8)/64 < Q(5,2)
    assert Q(5,2)+5*Q(1,4) < 4
    assert Q(4,9)*12 > 4
    h, r, v = sp.symbols("h r v", positive=True)
    g = r**2/(12*h) - (3+r)*h
    assert sp.simplify((3+r)*h**2 + h*g - r**2/12) == 0
    assert sp.simplify(-sp.diff(g,h) - (r**2/(12*h**2)+3+r)) == 0
    L = sp.sqrt(12*h*(1+4*h))
    assert sp.simplify(L**3/(18*h**2)+8*L -
                       2*sp.sqrt(12)/3*(1+16*h)*sp.sqrt(1+4*h)/sp.sqrt(h)) == 0
    print("all-bin area bounds, rounding, inverse derivative, dyadic constants OK")


def mode():
    x, t, u, c, s = sp.symbols("x t u c s", positive=True)
    M = sp.Matrix([[1-sp.cos(x), sp.sin(x)-x],[-sp.sin(x),1-sp.cos(x)]])
    D = 2-2*sp.cos(x)-x*sp.sin(x)
    assert sp.trigsimp(M.det()-D) == 0
    assert sp.trigsimp(sp.expand_trig(D.subs(x,2*t)) -
                       4*sp.sin(t)*(sp.sin(t)-t*sp.cos(t))) == 0
    assert M.subs(x,2*sp.pi).nullspace() == [sp.Matrix([1,0])]
    assert D.diff(x).subs(x,2*sp.pi) == -2*sp.pi
    # At tan(x/2)=x/2=t, substitute the rational sine and cosine.
    tilted = M.subs({sp.sin(x):2*t/(1+t*t),sp.cos(x):(1-t*t)/(1+t*t)}).subs(x,2*t)
    assert (tilted*sp.Matrix([t,1])).applyfunc(sp.simplify) == sp.zeros(2,1)
    # Correct Gaussian-normal time jet at H=1, V=12+u+c.
    H = 1-u*t/6+((12+u+c)/12-u/3)*t**2
    jet = sp.Matrix([H,H.subs(t,2*t)]).jacobian([u,c])
    assert sp.expand(jet.det()) == -t**3/36
    shift = H.subs({u:u+s,c:c+2*s/t-s})-H
    assert sp.simplify(shift+s*t*t/3) == 0
    print("determinant, full-period and tilted kernels, corrected local jet OK")


def controls():
    # Floating-point illustrations only. Do not infer exact ranks by thresholding.
    def read(w, tau):
        x = w*tau
        a = 1-np.cos(x)
        return np.array([[a/w**2,(np.sin(x)-x)/w**3],
                         [-np.sin(x)/w,a/w**2]])/6
    def gain(w, ratio):
        return np.linalg.svd(np.vstack([read(w,1),read(w,ratio)]),
                             compute_uv=False)[-1]
    w = 2*np.pi
    assert gain(w,2) < 1e-14 and gain(w,np.sqrt(2)) > 1e-4
    for scale in [1, 10, 100, 1000]:
        g = gain(scale*w,np.sqrt(2))
        assert 0 < g <= np.sqrt(2)*np.hypot(2/(scale*w)**2,1/(scale*w))/6
        print(f"two-lag control omega={scale}*2pi, ratio sqrt(2), sigma_min={g:.4g}")


if __name__ == "__main__":
    cover()
    packing(16,26,7274496)
    packing(10,29,58130432)
    mode()
    controls()
