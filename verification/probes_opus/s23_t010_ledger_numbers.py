"""Sprint 23, turn 10 (Opus). Numbers of P4_LEDGER_FINAL.md worked out again. D1, D7, D8, K4 and K5 go another way than the cited scripts. D2, D3, K1 and K2 use the same formulas.

Run:  python -B -X utf8 -W error s23_t010_ledger_numbers.py
"""
import sys
from math import comb, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import gammaln, logsumexp

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# D1: maximize the exponent over all ways to put weight on one outcome
H2 = lambda x: -x * log(x) - (1 - x) * log(1 - x)
p = brentq(lambda p: log(2) - H2((1 + p) / 2) - .1 * log(2), 1e-6, .9)
orders = -log(1 - p) * 2 ** 21 / log(10)
check("D1: 0.458805, and about 418 000 decimal orders at 21 places", abs(-log(1 - p) - .458805) < 1e-6 and abs(orders - 418000) < 500, f"{-log(1 - p):.6f}, {orders:.0f}")

# D2, D3
P = 1.
for _ in range(200):
    P = 2 / 5 * (1 + P)
check("D2, D3: purity 2/3 and factor 0.64", abs(P - 2 / 3) < 1e-12 and abs((2 * 2 / 5) ** 2 - .64) < 1e-12)

# D7: from the clock, without the formula of the row
g, t = 10.75, 1 / 5.391247e-44
rho = 3 / (32 * pi * t ** 2)
T = (30 * rho / (pi ** 2 * g)) ** .25
R = 2 * t
S, C = 4 * rho / (3 * T) * 4 * pi * R ** 3 / 3, pi * R ** 2
check("D7: 8.13e-23 at one second", abs(S / C / 8.13e-23 - 1) < 2e-3, f"{S / C:.3e}")

# D8: directly from the entropies of a box, c = fill at the full energy of the room
gain = lambda x, c: x * x + c * ((1 - x) ** .75 - 1)
best = lambda c: -minimize_scalar(lambda x: -gain(x, c), bounds=(.85, .99999), method="bounded", options=dict(xatol=1e-12)).fun
cc = brentq(lambda c: best(c), .9, 1.1, xtol=1e-13)
xc = minimize_scalar(lambda x: -gain(x, cc), bounds=(.85, .99999), method="bounded", options=dict(xatol=1e-10)).x
x1 = minimize_scalar(lambda x: -gain(x, 1), bounds=(.85, .99999), method="bounded", options=dict(xatol=1e-10)).x
dip = minimize_scalar(lambda x: gain(x, 1), bounds=(0, .8), method="bounded", options=dict(xatol=1e-12)).fun
check("D8: 0.977016, 1.014442, 0.104593, 0.985763, 0.978422", max(abs(xc - .977016), abs(cc - 1.014442), abs(1 / (3 * pi * cc) - .104593), abs(1 / cc - .985763), abs(x1 - .978422)) < 2e-6)
check("D8: the way up falls first by 1.131375 TIMES the estimate 1/(16 pi T^2), so it is 13 percent larger and not 1.13 times larger", abs(-dip / (3 / 8) ** 2 - 1.131375) < 1e-6, f"{-dip / (3 / 8) ** 2:.6f}")

# D9 (c)
N = 7
e = 1 / N
v = np.zeros((N, N))
for i in range(N):
    v[i, i], v[i, (i + 1) % N] = 1 + e, -1
k = 2 * pi * np.arange(N) / N
spec = (np.abs(np.fft.fft(v, axis=0)) ** 2).sum(1) / N
check("D9 (c): the spectrum as printed", np.allclose(spec, e ** 2 + 4 * (1 + e) * np.sin(k / 2) ** 2))

# K1
z = brentq(lambda z: 2 * z * np.cos(z) + 8 * np.sin(z), pi / 2, pi)
h = 5 / 8 + 2 / sqrt(32)
check("K1: 12, 8.493 and 4.04", abs(3 / (1 / 4 + (z / 8) ** 2) - 8.493) < 1e-3 and abs(log(2) / 8 / (1 - h) - 4.04) < 1e-3)

# K2
T0, TP, R0 = 2.348e-4, 1.2209e28, 1.37e26 / 1.616e-35
Tf = brentq(lambda T: 4 / 3 * sqrt(pi * 106.75 / 45) * T - 1, .1, 1)
Ri = sqrt(45 / (4 * pi ** 3 * 106.75)) / Tf ** 2
X = R0 * T0 / (Tf * TP) * (3.91 / 106.75) ** (1 / 3) / Ri
check("K2: about 10^88 rooms and 10^14", 87.5 < 3 * np.log10(X) < 88.7 and 14 < np.log10(X) / 2 < 15, f"10^{3 * np.log10(X):.1f}, 10^{np.log10(X) / 2:.1f}")

# K3
b, c = np.sort(np.roots([1, 0, -1, .3]).real)[1:]
check("K3: b c is what hole AND edge lose together. The edge alone loses more", abs(b * b + c * c - (1 - b * c)) < 1e-12 and 1 - c * c > b * c + .01, f"edge alone {1 - c * c:.3f}, together {b * c:.3f}")


def dust(C, T=40.):
    """Even closed ball of dust from the small side. Largest radius and last pace."""
    a, dt = .2, 1e-3
    v = sqrt(a * a + C / a - 1)
    top = a
    for _ in range(int(T / dt)):
        f = lambda a: a - C / (2 * a * a)
        v1 = v + dt / 2 * f(a)
        a += dt * v1
        if a < .04 or a > 5:
            break
        v = v1 + dt / 2 * f(a)
        top = max(top, a)
    return top, a


cs = 2 / sqrt(27)
low, high = dust(cs * .999), dust(cs * 1.001)
check("K3: below 2/sqrt(27) the dust ball falls back, above it gets away. Exactly at it the pace goes to zero at 1/sqrt(3), and it does neither", low[1] < .04 and high[1] > 5 and abs(1 - 1 / (1 / 3) + cs / (1 / 3) ** 1.5) < 1e-12 and abs(1 / sqrt(3) - cs * 3 / 2) < 1e-12, f"largest radius below: {low[0]:.3f}")

# D8 and D12: two phrases with two readings
check("D8: 'energy share' has two readings. A part of the room at the same temperature: 0.985763. The whole box with less energy in it: 0.988594", abs(1 / cc - .985763) < 2e-6 and abs(cc ** -.8 - .988594) < 2e-6)
ring, eight = np.array([[0, 1], [1, 0]]), np.array([[1, 1], [1, 0]])
check("D12: a plain ring of two ways has two arrows inside and does not multiply. One way with two arrows that stay inside does", ring.sum() == 2 and max(abs(np.linalg.eigvals(ring))) < 1 + 1e-12 and max(abs(np.linalg.eigvals(eight))) > 1.6)

# K4, by summing the walk
def tail(n, m, d, w=.25):
    """ln odds that a walk with drift n and squared spread 2n per crossing has not gained m n after m + d crossings, by reflection for steps +-w."""
    up = 1 / (1 + np.exp(-w))
    steps = round((m + d) * n / (w * (2 * up - 1)))
    L = round(m * n / w)
    j = np.arange(steps + 1)
    pos = 2 * j - steps
    lp = gammaln(steps + 1) - gammaln(j + 1) - gammaln(steps - j + 1) + j * np.log(up) + (steps - j) * np.log(1 - up)
    good = pos < L
    first = lp[good]
    # paths that touched L and came back: reflection with weight e^(w L)
    refl = 2 * L - pos[good]
    jj = (refl + steps) / 2
    ok = (jj <= steps) & (jj >= 0)
    back = np.full(good.sum(), -np.inf)
    J = jj[ok]
    back[ok] = gammaln(steps + 1) - gammaln(J + 1) - gammaln(steps - J + 1) + j[good][ok] * np.log(up) + (steps - j[good][ok]) * np.log(1 - up)
    d1 = first + np.log1p(-np.exp(np.minimum(back - first, -1e-300)))
    return logsumexp(d1[np.isfinite(d1)])


vals = [(tail(n, m, d) / n, -d * d / 4 / (m + d)) for n, m, d in ((4000, 1, .5), (4000, 2, 1.))]
check("K4: the rate -d^2/(4(m+d))", all(abs(a / b - 1) < .05 for a, b in vals), ", ".join(f"{a:.4f} against {b:.4f}" for a, b in vals))

# K5: all histories at once, fixed steps
M = 40001
th = -pi / 2 + pi * (np.arange(M) + .5) / M
x, v, n = np.cos(th), np.sin(th), np.zeros(M)
v0, cH, r1 = v.copy(), sqrt(4 * pi / 3), .1
late, done = np.zeros(M), np.zeros(M, bool)
dt = .004
f = lambda x, v: (v, -x - 3 * cH * np.hypot(x, v) * v, cH * np.hypot(x, v))
for _ in range(20000):
    a1 = f(x, v)
    a2 = f(x + dt / 2 * a1[0], v + dt / 2 * a1[1])
    a3 = f(x + dt / 2 * a2[0], v + dt / 2 * a2[1])
    a4 = f(x + dt * a3[0], v + dt * a3[1])
    nx, nv, nn = (q + dt / 6 * (b1 + 2 * b2 + 2 * b3 + b4) for q, b1, b2, b3, b4 in zip((x, v, n), a1, a2, a3, a4))
    r, rn = np.hypot(x, v), np.hypot(nx, nv)
    hit = ~done & (rn <= r1)
    if hit.any():
        s = ((r - r1) / np.where(r > rn, r - rn, 1))[hit]                                         # straight line inside one small step
        late[hit] = v[hit] + s * (nv - v)[hit]
        n[hit] += s * (nn - n)[hit]
        done |= hit
    x, v, n = np.where(done, x, nx), np.where(done, v, nv), np.where(done, n, nn)
    if done.all():
        break
long = n > 4
late_share = (np.exp(-3 * n[long]) * (v0[long] / late[long]) ** 2).mean() * long.mean()
check("K5: 53.27 percent and 1.10e-5", done.all() and abs(long.mean() - .5327) < 2e-3 and abs(late_share / 1.102e-5 - 1) < .02, f"{long.mean():.4f}, {late_share:.3e}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
