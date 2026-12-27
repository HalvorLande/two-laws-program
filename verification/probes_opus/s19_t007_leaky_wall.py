"""Sprint 19, Turn 7 (Opus). A wall with one-sided waves must leak.

Slab of free matter: a line times Ls layers, one-sided waves on the two outer layers.
W = the layers up to a cut. Charge of W is on-site. Bonds across the cut have strength lam.
Claim, for every rule with on-site charge that looks the same along the wall:
|k_R - k_L| of W below energy M  <=  2 pi (F_along + leak) / (N p M),
leak = -(hop energy across the cut), N p = 2 pi at the longest wave.
"""
import numpy as np

done = []


def check(label, ok, note=""):
    print("PASS" if ok else "FAIL", label, note, flush=True)
    done.append(bool(ok))


sx = np.array([[0, 1], [1, 0]], complex)
sy = np.array([[0, -1j], [1j, 0]])
sz = np.diag([1., -1]).astype(complex)
step = .5j * sy - .5 * sz


def slab(k, Ls, cut, lam, m=-1.):
    h = np.zeros((2 * Ls, 2 * Ls), complex)
    for s in range(Ls):
        i = slice(2 * s, 2 * s + 2)
        h[i, i] = np.sin(k) * sx + (m + 2 - np.cos(k)) * sz
        if s < Ls - 1:
            j = slice(2 * s + 2, 2 * s + 4)
            T = step * (lam if s == cut - 1 else 1)
            h[j, i], h[i, j] = T, T.conj().T
    return h


def count(N, lam, M, Ls=10, cut=5):
    ks = 2 * np.pi * (np.arange(N) + .5) / N
    p = 2 * np.pi / N
    w, v = np.linalg.eigh(np.array([slab(k, Ls, cut, lam) for k in ks]))
    light, heavy, total = {}, {}, 0
    for sgn in (1, -1):
        light[sgn] = heavy[sgn] = 0
        for i in range(N):
            i2 = (i + sgn) % N
            o, u = w[i] < 0, w[i2] > 0
            a = np.abs(v[i2][:2 * cut, u].conj().T @ v[i][:2 * cut, o]) ** 2
            e = w[i2][u][:, None] - w[i][o][None, :]
            light[sgn] += a[e < M].sum()
            heavy[sgn] += a[e >= M].sum()
            total += (a * e).sum()
    leak = along = 0
    for i, k in enumerate(ks):
        D = v[i][:, w[i] < 0] @ v[i][:, w[i] < 0].conj().T
        c0, c1 = slice(2 * cut - 2, 2 * cut), slice(2 * cut, 2 * cut + 2)
        leak -= 2 * lam * np.trace(step @ D[c0, c1]).real
        hop = np.sin(k) * sx - np.cos(k) * sz
        along -= sum(np.trace(hop @ D[2 * s:2 * s + 2, 2 * s:2 * s + 2]).real for s in range(cut))
    return light, heavy, total, along * (2 - 2 * np.cos(p)), leak


even = summed = bound = True
seen = {}
M = .4
for N, lams in ((32, (1, .2, 0)), (128, (1, .3, .1, .03, 0)), (512, (1, .1, .02, .005, 0))):
    for lam in lams:
        light, heavy, total, along, leak = count(N, lam, M)
        diff = light[1] - light[-1]
        seen[N, lam] = diff, leak, along
        even &= abs(light[1] + heavy[1] - light[-1] - heavy[-1]) < 1e-8 * N
        summed &= abs(total - along - leak) < 1e-8 * N
        bound &= abs(diff) <= (along + leak) / M + 1e-9
        print(f"N={N} bond {lam}: k_R {light[1]:.4f} k_L {light[-1]:.4f}  leak {leak:.4f}  "
              f"along {along:.4f}  bound on the difference {(along + leak) / M:.3f}")
check("both signs of the wave give the same total weight", even)
check("the energy sum is the along part plus the leak, exactly", summed)
check("|k_R - k_L| stays below the bound", bound)
check("whole bonds: the wall carries 1 against 0", all(abs(seen[N, 1][0] - 1) < 1e-2 for N in (32, 128, 512)))
check("no bonds: 1 against 1 at every length", all(abs(seen[N, 0][0]) < 1e-9 for N in (32, 128, 512)))
check("512 places, no bonds: the bound alone forbids 1 against 0", seen[512, 0][2] / M < 1,
      f"({seen[512, 0][2] / M:.3f})")
need = M - seen[512, 0][2]
check("512 places: every wall seen with a difference above .9 leaks at least M minus the along part",
      all(s[1] >= .9 * M - s[2] for (N, l), s in seen.items() if N == 512 and abs(s[0]) > .9), f"(needs {need:.3f} in all)")
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
