"""Sprint 23, turn 7 (Opus). P2 after W21: can a start made of alike settled places be even in its FULL energy, and still go anywhere?

No. For alike settled places, also after finite stirring, the unevenness of the energy at the longest waves, S_E, is the squared speed of the whole for each place.
If S_E = 0 the start stands still. If anything changes, S_E > 0, and it is the same at all long waves (a white floor).

  Theorem 1. Ring of N alike settled places, energy H = sum of h_i, each h_i on r neighbours, N >= 2r-1. Then Var H = N S_E, with one S_E for all N. So S_E = 0 only if every ring is an exact stationary state.
  Theorem 2. In any state of a ring that is the same after every shift: |d<A>/dt| <= 2 sqrt(S_E S_A) for every quantity A of a place (hbar = 1). It holds at every moment, also if H changes with time.

Part 1  Theorem 1 with random rules.
Part 2  A random rule has no alike settled start that stands still. Special rules have, and there nothing happens.
Part 3  Theorem 2, at the start and later.
Part 4  A kept number that is not the energy can be even while things move (Astra, T5). The energy then is not.
Part 5  Growth: new alike places between the old ones.

Run:  python -B -X utf8 -W error s23_t007_even_or_moving.py [seed]
"""
import sys
from functools import reduce

import numpy as np
from scipy.optimize import minimize

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(700 + SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def herm(d):
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    return (z + z.conj().T) / 2


def act(op, v, at, N, q=2):
    """op on the places `at` of a ring of N."""
    w = np.moveaxis(v.reshape((q,) * N), at, range(len(at)))
    s = w.shape
    w = (op @ w.reshape(op.shape[0], -1)).reshape(s)
    return np.moveaxis(w, range(len(at)), at).reshape(-1)


def rows(op, v, N, q=2):
    """(op_i - mean) |v> for every place i."""
    r = round(np.log(op.shape[0]) / np.log(q))
    out = np.array([act(op, v, [(i + j) % N for j in range(r)], N, q) for i in range(N)])
    return out - (out @ v.conj())[:, None] * v


def spectrum(op, v, N, q=2):
    f = np.fft.fft(rows(op, v, N, q), axis=0)
    return (np.abs(f) ** 2).sum(1) / N


def alike(phi, N):
    return reduce(np.kron, [phi] * N)


def state(x):
    return np.array([np.cos(x[0] / 2), np.exp(1j * x[1]) * np.sin(x[0] / 2)])


def whole(h, N, q=2):
    D = q ** N
    return np.array([sum(act(h, e, [i, (i + 1) % N], N, q) for i in range(N)) for e in np.eye(D, dtype=complex)]).T


# ---------------------------------------------------------------- 1
print("--- 1. One number for every ring")
worst = 0
for _ in range(10):
    h, phi = herm(4), state(rng.random(2) * [np.pi, 2 * np.pi])
    S = [spectrum(h, alike(phi, N), N)[0] for N in (3, 5, 8, 11)]
    worst = max(worst, max(S) - min(S))
check("Var H / N is the same for rings of 3, 5, 8 and 11 places, 10 random rules and starts", worst < 1e-11, f"largest difference {worst:.0e}")
cut = []
for _ in range(3):
    h, u, phi = herm(4), np.linalg.qr(herm(4) + 1j * herm(4))[0], state(rng.random(2) * [np.pi, 2 * np.pi])
    S = []
    for N in (12, 14, 16):
        v = alike(phi, N)
        for g in (0, 1):
            for i in range(g, N, 2):
                v = act(u, v, [i, (i + 1) % N], N)
        S.append(spectrum(h, v, N)[0])
    cut.append(max(S) - min(S))
check("Also after two layers of stirring, one gate for all: h then reaches over six places at most, so rings of 12, 14 and 16 agree", max(cut) < 1e-11, f"{max(cut):.0e}")

# ---------------------------------------------------------------- 2
print("--- 2. Standing still")


def floor_of(h):
    f = lambda x: spectrum(h, alike(state(x), 3), 3)[0]
    return min((minimize(f, rng.random(2) * [np.pi, 2 * np.pi], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-12)) for _ in range(6)), key=lambda m: m.fun)


low = [floor_of(herm(4)).fun for _ in range(25)]
check("25 random rules: no alike settled start has S_E = 0. (It takes four real conditions, and a yes-or-no start has two numbers to choose)", min(low) > 1e-5, f"smallest values {', '.join(f'{x:.3f}' for x in sorted(low)[:4])}; middle {np.median(low):.2f}")
still = []
for _ in range(6):
    phi = state(rng.random(2) * [np.pi, 2 * np.pi])
    two, d = np.kron(phi, phi), herm(2)
    P = np.eye(4) - np.outer(two, two.conj())
    h = P @ herm(4) @ P + rng.normal() * np.eye(4) + np.kron(d, np.eye(2)) - np.kron(np.eye(2), d)   # the last two add up to nothing around the ring
    N = 7
    v = alike(phi, N)
    e, U = np.linalg.eigh(whole(h, N))
    later = U @ (np.exp(-1j * e * 3.) * (U.conj().T @ v))
    own = spectrum(h, v, N)
    still.append((own[0], own[3], 1 - abs(later.conj() @ v)))
check("Rules built so that one start has S_E = 0: the single h_i scatter, their sum does not, and after three units of time nothing has happened", all(a < 1e-20 and b > 1e-3 and abs(c) < 1e-12 for a, b, c in still), f"change of the whole at most {max(abs(c) for *_, c in still):.0e}")

# ---------------------------------------------------------------- 3
print("--- 3. How fast can anything change?")
N, ratio, floor_kept = 8, [], 0
for _ in range(6):
    h, phi = herm(4), state(rng.random(2) * [np.pi, 2 * np.pi])
    e, U = np.linalg.eigh(whole(h, N))
    c = U.conj().T @ alike(phi, N)
    SE = []
    for t in (0., .3, 1., 4.):
        v = U @ (np.exp(-1j * e * t) * c)
        s = spectrum(h, v, N)
        SE.append(s[0])
        Hv = U @ (e * np.exp(-1j * e * t) * c)
        for A in [herm(2) for _ in range(5)] + [herm(4) for _ in range(5)]:
            at = [0] if len(A) == 2 else [0, 1]
            speed = abs(2 * np.imag(act(A, v, at, N).conj() @ Hv))
            ratio.append(speed / (2 * np.sqrt(s[0] * spectrum(A, v, N)[0])))
    floor_kept = max(floor_kept, max(SE) - min(SE))
check("|d<A>/dt| <= 2 sqrt(S_E S_A) in 240 cases, at the start and later", max(ratio) <= 1 + 1e-9, f"largest share of the bound {max(ratio):.3f}")
check("S_E itself never changes under one fixed rule", floor_kept < 1e-10, f"{floor_kept:.0e}")
one = np.array([[0, 1], [1, 0]])
v = alike(np.array([1., 0]), 6)
Y = np.array([[0, -1j], [1j, 0]])
h1 = np.kron(one, np.eye(2)).astype(complex)
speed = abs(2 * np.imag(act(Y, v, [0], 6).conj() @ sum(act(h1, v, [i, (i + 1) % 6], 6) for i in range(6))))
check("The bound is reached: places that turn each for itself", abs(speed / (2 * np.sqrt(spectrum(h1, v, 6)[0] * spectrum(Y, v, 6)[0])) - 1) < 1e-12)

# ---------------------------------------------------------------- 4
print("--- 4. Another kept number")
# A place = two sites with one particle on the second. The particle number is settled and kept, the energy is not
hop = np.zeros((4, 4), complex)
hop[1, 2] = hop[2, 1] = 1
hop[3, 3] = .7
found = []
for M in (4, 6):
    N = 2 * M
    v = np.zeros(2 ** N, complex)
    v[sum(1 << i for i in range(0, N, 2))] = 1
    H = whole(hop, N) if N < 10 else None
    if H is not None:
        e, U = np.linalg.eigh(H)
        w = U @ (np.exp(-.6j * e) * (U.conj().T @ v))
    else:                                                                                    # power series is enough for a short time
        w, term = v.copy(), v.copy()
        for j in range(1, 40):
            term = -.6j / j * sum(act(hop, term, [i, (i + 1) % N], N) for i in range(N))
            w = w + term
    num = np.diag([0., 1.]).astype(complex)
    r = rows(num, w, N)
    k = 2 * np.pi / M
    pair = (r[0::2] + r[1::2])                                                                # by places of two sites
    Sn = (np.abs(np.fft.fft(pair, axis=0)) ** 2).sum(1) / M
    r = rows(hop, w, N)
    pair = r[0::2] + r[1::2]
    Se = (np.abs(np.fft.fft(pair, axis=0)) ** 2).sum(1) / M
    found.append((M, Sn[0], Sn[1] / k ** 2, Se[0], Se[1], 1 - abs(w.conj() @ v) ** 2))
check("The particle number is even like k^2 while the world changes. The energy has its floor all the same", all(a < 1e-20 and b < 1 and c > .5 and d > .2 and f > .5 for _, a, b, c, d, f in found), "; ".join(f"{m} places: number {a:.0e} at k = 0, {b:.2f} k^2 next; energy {c:.2f}, {d:.2f}" for m, a, b, c, d, f in found))

# ---------------------------------------------------------------- 5
print("--- 5. Growth")
grown = []
for _ in range(8):
    h, phi, new = herm(4), state(rng.random(2) * [np.pi, 2 * np.pi]), state(rng.random(2) * [np.pi, 2 * np.pi])
    grown.append([spectrum(np.kron(h, np.eye(4)) + np.kron(np.kron(np.eye(2), h), np.eye(2)), alike(np.kron(phi, new), M), M, 4)[0] for M in (3, 4, 5)])
grown = np.array(grown)
check("A new settled place beside each old one: again alike places, now of two sites, and again one S_E > 0 for every size. Growth of this kind does not remove the floor", np.ptp(grown, axis=1).max() < 1e-10 and grown.min() > 1e-2, f"S_E for each pair between {grown.min():.2f} and {grown.max():.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
