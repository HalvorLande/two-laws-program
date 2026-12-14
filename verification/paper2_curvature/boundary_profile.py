"""A slowly varying nonstationary control on the exact energy-n path.

Mix the law proportional to prod_i (n-1+i)^x_i and its spatial reflection
in equal parts. Only words of energy n occur. Each allowed single transfer
changes the weight by a factor at most 1+1/(n-1), including in the mixture.
Use the idle plus nine tickets per edge clock of active_observation.md.
All finite certificates are integer or rational. Logs are display checks.
"""

from fractions import Fraction as F
from itertools import product
from math import fsum, isqrt, log, prod

from history_mixing import local_gates


def coefficients(a, n):
    """Coefficients through degree n of prod_i F(a_i z), F(t)=1+t+t²+t³."""
    v = [1] + [0]*n
    for b in a:
        for e in range(n, 0, -1):
            v[e] += b * (v[e-1] + b * ((v[e-2] if e >= 2 else 0)
                                        + b * (v[e-3] if e >= 3 else 0)))
    return v


def endpoint(a):
    """Partition sums for each last level and signed flux into level 0."""
    n = len(a)
    u, v = a[-2:]
    c = coefficients(a[:-2], n)
    end = tuple(v**j * sum(u**i * c[n-i-j] for i in range(min(3, n-j)+1))
                for j in range(4))
    # Across the final edge, (i,1) -> (i+1,0) contributes its incoming
    # weight minus the outgoing reverse, summed over i=0,1,2.
    flux = (v-u) * sum(u**i * c[n-1-i] for i in range(3))
    return end, flux


def interior_flux(a, i):
    """Signed weight entering level zero at i, for one orientation."""
    n = len(a)
    u, v = sorted((a[i-1], a[i+1]))
    assert u+1 == a[i] == v-1
    c = coefficients(a[:i-1] + a[i+2:], n)
    # An incoming transfer empties the site into either neighbor. With
    # G(t)=1+t+t² the two contributions combine to G(uz)F(vz)-G(vz)F(uz)
    # = z³[v³G(uz)-u³G(vz)]. Every surviving coefficient is positive.
    flux = sum((v**3*u**j-u**3*v**j)*c[n-4-j] for j in range(min(2, n-4)+1))
    assert flux > 0
    return flux


def block_mean(a, k):
    n = len(a)
    left = coefficients(a[:k], n)
    right = coefficients(a[k:], n)
    masses = [left[i]*right[n-i] for i in range(n+1)]
    return F(sum(i*m for i, m in enumerate(masses)), k*sum(masses))


def profile(n):
    a = tuple(range(n-1, 2*n-1))
    hot, incoming = endpoint(a)
    cold, outgoing = endpoint(a[::-1])
    z = sum(hot)
    assert z == sum(cold) and incoming > 0 > outgoing
    p = tuple(F(x+y, 2*z) for x, y in zip(hot, cold))
    drift = F(incoming+outgoing, 18*z)
    center = F(interior_flux(a, n//2)+interior_flux(a[::-1], n//2), 18*z)
    # This last-site marginal is unchanged by every subsequent controller
    # supported strictly to its left. Even an unbounded controller there
    # cannot make the proposed law stationary.
    assert drift < 0 and sum(p) == 1
    k = isqrt(n)
    low, high = block_mean(a, k), block_mean(a[::-1], k)
    assert low < 1 < high
    # Between-component contribution to Var(mean of the first k cells).
    variance_floor = (high-low)**2/4
    odds = p[0]*p[3]/(p[1]*p[2])
    print(f"{n:4} {k:3} {float(low):.7f} {float(high):.7f} "
          f"{float(variance_floor):.7f} {float(odds):.7f} "
          f"{float(drift):+.9g} {float(center):+.9g}")
    return a, 2*z, p, drift


def exhaustive(a, total, p, drift):
    """Apply every ticket. Bound Phi with rational outward rounding."""
    n = len(a)
    words = [x for x in product(range(4), repeat=n) if sum(x) == n]
    gates = local_gates(words)
    t = len(gates)
    assert t == 1 + 9*(n-1)

    def weight(x):
        return prod(b**i for b, i in zip(a, x))

    m = [weight(x) + weight(x[::-1]) for x in words]
    moved = [sum(m[g[i]] for g in gates) for i in range(len(words))]
    assert min(m) > 0 and sum(m) == total and sum(moved) == t*total
    for j in range(4):
        indices = [i for i, x in enumerate(words) if x[-1] == j]
        assert F(sum(m[i] for i in indices), total) == p[j]
        if j == 0:
            delta = sum(moved[i]-t*m[i] for i in indices)
            assert F(delta, 9*total) == drift
    for k in range(1, n-1):
        delta = sum(v-t*u for x, u, v in zip(words, m, moved) if x[k] == 0)
        assert delta == interior_flux(a, k)+interior_flux(a[::-1], k) > 0

    # 9 Phi = sum_g D(gP || P) - t D(PT || P). The first term sums
    # (u-v) log(u/v) over transpositions. Use 2(u-v)^2/(u+v) below
    # and (u-v)^2/min(u,v) above. The second KL is bounded by chi².
    scale = 10**10
    lower = upper = mobility = 0
    for g in gates:
        for i, j in enumerate(g):
            if j <= i:
                continue
            u, v = m[i], m[j]
            d = abs(u-v)
            assert (n-1)*d <= min(u, v) and (2*n-1)*d <= u+v
            lower += 2*scale*d*d//(u+v)
            upper -= (-scale*d*d)//min(u, v)
            mobility += u+v
    for u, v in zip(m, moved):
        lower += (-scale*(v-t*u)**2)//(t*u)
    assert mobility <= 2*(n-1)*total
    lo, hi = F(lower, 9*scale*total), F(upper, 9*scale*total)
    # Each transposition contributes at most (u+v)/[(n-1)(2n-1)].
    ceiling = F(2, 9*(2*n-1))
    assert 0 < lo <= hi <= ceiling

    def entropy(masses, normalizer):
        return fsum((v/normalizer)*log(normalizer/v) for v in masses)

    phi = (entropy(moved, t*total)-entropy(m, total))*t/9
    assert float(lo) <= phi <= float(hi)
    print(f"{n:4} {len(words):6} {float(lo):.9g} {phi:.9g} "
          f"{float(hi):.9g} {float(ceiling):.9g}")


def limiting_profile():
    """Numerical continuum reference only. Common fugacity fixes mean 1."""
    def mean(z):
        return (z+2*z*z+3*z**3)/(1+z+z*z+z**3)

    low, high = 0., 1.
    bins = 4096
    for _ in range(52):
        z = (low+high)/2
        if fsum(mean(z*(1+(i+.5)/bins)) for i in range(bins)) < bins:
            low = z
        else:
            high = z

    def gibbs(t):
        return [t**j/(1+t+t*t+t**3) for j in range(4)]

    p = [(x+y)/2 for x, y in zip(gibbs(z), gibbs(2*z))]
    print(f"limiting fugacities {z:.9f}, {2*z:.9f}, means {mean(z):.9f}, "
          f"{mean(2*z):.9f}, endpoint odds {p[0]*p[3]/(p[1]*p[2]):.9f}")


if __name__ == "__main__":
    print("   n   k low mean  high mean var floor end odds  zero drift/local (last, middle)")
    cases = {n: profile(n) for n in (4, 6, 8, 16, 32, 64, 128, 256)}
    limiting_profile()
    print("   n  words lower Phi, direct Phi, upper Phi, universal profile bound")
    for n in (4, 6, 8):
        exhaustive(*cases[n])
