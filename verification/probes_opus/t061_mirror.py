"""Turn 61 (Opus). Do our premises give antimatter of exactly equal mass, and the Pauli principle?

A vacuum cut in two has a mirror: the operation that swaps the two sides (modular conjugation).

A. The mirror on small systems: it turns every charge round.
B. The mirror in a chain with particles and antiparticles: same distance from the cut, same energy.
C. Three ways in which particle and antiparticle could differ after all, and what excludes each.
D. Spin and statistics.
E. Numbers: repair 2, experiments.

Run: python -B -X utf8 -W error verification/probes_opus/t061_mirror.py
"""
import math

import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq
from scipy.special import k0, k1, kv

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(61)

# ---------------------------------------------------------------- A
print("A. The mirror turns every charge round")
charge = np.array([-1, -1, 0, 0, 1, 1])                       # charge of each state of one side
n = len(charge)


def vacuum(total):
    """Random pure state of two sides with a fixed total charge."""
    psi = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    psi[charge[:, None] + charge[None, :] != total] = 0
    return psi / np.linalg.norm(psi)


def mirror_of(psi):
    """Mirror as matrix M, acting as x -> M conj(x), from the Schmidt form psi = sum s_i r_i l_i."""
    r, s, l = np.linalg.svd(psi)
    swap = np.zeros((n * n, n * n), complex)
    for i in range(n):
        for j in range(n):                                    # r_i l_j  ->  r_j l_i
            swap += np.outer(np.kron(r[:, j], l[i]), np.kron(r[:, i], l[j]))
    return swap, s, r, l


psi = vacuum(0)
M, s, r, l = mirror_of(psi)
Q = np.diag((charge[:, None] + charge[None, :]).ravel()).astype(complex)
K = np.kron(-r @ np.diag(np.log(s**2)) @ r.conj().T, np.eye(n)) + np.kron(np.eye(n), l.T @ np.diag(np.log(s**2)) @ l.conj())
op = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
other = M @ np.kron(op, np.eye(n)).conj() @ M.conj()
check("applied twice it does nothing, and it leaves the vacuum alone", np.abs(M @ M.conj() - np.eye(n * n)).max() < 1e-12 and np.abs(M @ psi.ravel().conj() - psi.ravel()).max() < 1e-12)
check("it swaps the sides: an operation on the right becomes one on the left", np.abs(other - np.kron(np.eye(n), np.trace(other.reshape(n, n, n, n), axis1=0, axis2=2) / n)).max() < 1e-12)
check("it turns the generator round", np.abs(M @ K.conj() @ M.conj() + K).max() < 1e-9)
check("neutral vacuum: it turns every charge round", np.abs(M @ Q.conj() @ M.conj() + Q).max() < 1e-12)
M2 = mirror_of(vacuum(1))[0]
check("a vacuum that is itself charged would not do that", np.abs(M2 @ Q.conj() @ M2.conj() + Q).max() > 0.5)

# ---------------------------------------------------------------- B
print("\nB. A chain with particles and antiparticles")


def chain(mass, sites):
    """Hamiltonian for one particle, two components per site, cut in the middle."""
    sx, sy, sz = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
    hop = -0.5j * sx - 0.5 * sz
    h = np.kron(np.eye(sites), (mass + 1) * sz).astype(complex)
    h += np.kron(np.eye(sites, k=1), hop) + np.kron(np.eye(sites, k=1), hop).conj().T
    return h


def partner(mass, sites=160, distance=1.5, width=0.5):
    """Packet to the right of the cut, and its mirror. Distances in units of 1 / mass."""
    h = chain(mass, sites)
    e, u = np.linalg.eigh(h)
    filled = u[:, e < 0] @ u[:, e < 0].conj().T
    x = np.repeat(np.arange(sites) - (sites - 1) / 2, 2)
    right = x > 0
    packet = np.exp(-(x - distance / mass)**2 / (4 * (width / mass)**2)) * np.tile([1, 0], sites)
    packet = packet - filled @ packet
    v = packet[right] / np.linalg.norm(packet[right])
    a, s_, b = np.linalg.svd(filled[np.ix_(right, ~right)])
    m = (a @ b).conj().T @ v                                  # the mirror, up to complex conjugation
    hr, hl = h[np.ix_(right, right)], h[np.ix_(~right, ~right)]
    mean = lambda w, o: (w.conj() @ o @ w).real

    def weight(side, state):                                  # generator, read off from the vacuum alone
        nu, w = np.linalg.eigh(filled[np.ix_(side, side)])
        nu = np.clip(nu, 1e-15, 1 - 1e-15)
        return mean(state, w @ np.diag(np.log((1 - nu) / nu)) @ w.conj().T)

    boost = lambda side, state, o: math.pi * mean(state, np.diag(x[side]) @ o + o @ np.diag(x[side]))
    return (mean(v, np.diag(x[right])) * mass, mean(m, np.diag(x[~right])) * mass, mean(v, hr) / mass, mean(m, hl) / mass,
            weight(right, v), weight(~right, m), boost(right, v, hr), boost(~right, m, hl))


grids = [partner(0.2, 100), partner(0.1, 200), partner(0.05, 400)]
last = grids[-1]
check("the mirror of a particle is a hole, so an antiparticle, at the same distance on the other side", abs(last[0] + last[1]) < 0.002 and last[2] > 1 and last[3] < -1, f"{last[0]:.3f} and {last[1]:.3f} in units of 1/m")
check("with the same energy (this chain treats both kinds alike, so that is a test of the mirror, not of nature)", abs(last[2] + last[3]) < 1e-3, f"{last[2]:.3f} m and {-last[3]:.3f} m")
check("the vacuum alone gives both the same weight behind the cut", all(abs(g[4] + g[5]) < 1e-3 * g[4] for g in grids))
off = [1 - g[4] / g[6] for g in grids]
check("and that weight is 2 pi x distance x energy, up to an error that halves with the grid", all(0.4 < b / a < 0.6 for a, b in zip(off, off[1:])) and 0 < off[-1] < 0.03, ", ".join(f"{o:.1%}" for o in off))

# ---------------------------------------------------------------- C
print("\nC. How could the two masses still differ?")
planck, planck_energy, hbarc, horizon = 1.616e-35, 1.221e28, 1.973e-7, 1.6e26       # m, eV, eV m, m


def allowed(b):
    """Turn 59: largest relative deviation from energy >= v p in a region of size b."""
    return (3.3 + 4 * math.sqrt(7 / math.pi) * math.log(b / planck)) * planck / b


p = np.geomspace(1e-2, 1e6, 400)
offset = 0.05
up, down = np.sqrt(1 + p * p) + offset, np.sqrt(1 + p * p) - offset
shell = down**2 - p**2
check("a constant offset (heavier by b, lighter by b) breaks energy >= v p at high momentum", (up > p).all() and (down[p > 1 / offset] < p[p > 1 / offset]).all() and np.ptp(shell) > 1)
energy, shift = last[2], 0.2
seen = energy * last[4] / last[6]
check("it leaves the vacuum and its generator alone. So the weight behind the cut would fit neither of the two energies", min(energy + shift - seen, seen - energy + shift) > 4 * abs(energy - seen),
      f"with offset {shift}: energies {energy + shift:.2f} and {energy - shift:.2f}, weight fits {seen:.2f}")


def pair(m, x):
    """Correlation of a field at equal times, distance x, three dimensions."""
    return m * k1(m * x) / (4 * math.pi**2 * x)


x = np.linspace(0.5, 4, 40)
delta = 1e-6
mismatch = (pair(1 + delta / 2, x) - pair(1 - delta / 2, x)) / pair(1, x) / delta
check("two different masses, both relativistic: the two sides of a cut then influence each other", np.abs(mismatch + x * k0(x) / k1(x)).max() < 1e-5, f"relative strength at distance 1/m: {abs(np.interp(1, x, mismatch)):.2f} x mass difference")
masses = np.array([1.0, 1.3, 1.9, 2.5])
basis = np.array([pair(m, x) for m in masses]).T
weights = np.array([0.4, 0.1, 0.3, 0.2])
check("no mixture of masses can cancel that: the correlation fixes every mass and its weight", np.abs(np.linalg.solve(basis.T @ basis, basis.T @ (basis @ weights)) - weights).max() < 1e-3 and np.linalg.matrix_rank(basis) == 4)

# ---------------------------------------------------------------- D
print("\nD. Spin and statistics")


def spin(j):
    m = np.arange(j, -j - 1, -1)
    up_ = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return (up_ + up_.T) / 2, (up_ - up_.T) / 2j, np.diag(m)


spins = (0, 0.5, 1, 1.5, 2)
turn = {j: expm(-2j * math.pi * spin(j)[0])[0, 0].real for j in spins}
check("a full turn: +1 for whole spin, -1 for half spin", all(abs(turn[j] - (-1)**round(2 * j)) < 1e-9 for j in spins))


def swapped(j, x=1.0, a=0.01):
    """Correlation of right with left, divided by left with right, for the top component of spin j (small smoothing a)."""
    t = np.linspace(-9, 9, 400001)
    f = lambda sign: (np.exp(2 * j * t - a * np.cosh(t) + 1j * sign * x * np.sinh(t))).sum() * (t[1] - t[0])
    return f(1) / f(-1), f(1)


ratio = {j: swapped(j) for j in spins}
check("independent sides demand exactly this sign when two particles are exchanged", all(abs(ratio[j][0] - turn[j]) < 0.1 for j in spins), ", ".join(f"spin {j}: {ratio[j][0].real:+.2f}" for j in spins))
check("the strength is a Bessel function, as it must be", all(abs(abs(ratio[j][1]) / (2 * kv(2 * j, 1.0)) - 1) < 0.02 for j in spins))
check("with the wrong sign the two sides are not independent, by an amount of order one", all(abs(1 + ratio[j][0] / turn[j]) > 1.9 for j in spins))


def mirrors(j, a):
    """Mirror of a cut turned by the angle a: U(a) conj U(-a), written as matrix times conjugation."""
    u = expm(-1j * a * spin(j)[2])
    return u @ expm(1j * a * spin(j)[2]).conj()


ok = True
for j in spins:
    full = mirrors(j, math.pi) @ mirrors(j, 0).conj()
    twist = (1 + 1j * turn[j]) / (1 + 1j)
    back_ = twist * mirrors(j, 0) @ (1 / twist * mirrors(j, 0)).conj()
    ok &= np.abs(full - turn[j] * np.eye(len(full))).max() < 1e-9 and abs(twist**2 - turn[j]) < 1e-12 and np.abs(back_ - full).max() < 1e-9
check("the same from the mirrors alone: two mirrors, half a turn apart, make a full turn, and that is the twist squared", ok)

# exchanging twice: in the plane the path winds round once, in space it can be pulled off
t = np.linspace(0, 2 * math.pi, 2001)


def loop(height):
    """Relative position of two particles during a double exchange, lifted out of the plane step by step."""
    c, s_ = math.cos(height), math.sin(height)
    return np.array([s_**2 + c**2 * np.cos(t), c * np.sin(t), c * s_ * (1 - np.cos(t))])


paths = [loop(h) for h in np.linspace(0, math.pi / 2, 50)]
length = [np.linalg.norm(np.diff(q, axis=1), axis=0).sum() for q in paths]
near = min(np.linalg.norm(q, axis=0).min() for q in paths)
flat = paths[0][0] + 1j * paths[0][1]
winding = np.angle(flat[1:] / flat[:-1]).sum() / (2 * math.pi)
check("three dimensions: exchanging twice can be undone without the particles ever meeting. So the sign is +1 or -1", abs(near - 1) < 1e-9 and abs(length[0] - 2 * math.pi) < 1e-3 and length[-1] < 1e-9)
check("two dimensions: the path winds round exactly once, and in-between values are possible", abs(winding - 1) < 1e-9)

# ---------------------------------------------------------------- E
print("\nE. Numbers")
kaon = 4.976e8                                                # eV
measured = 6e-19
naive = kaon / planck_energy
check("kaons: the measured limit is only about 15 times the usual guess for gravity (mass / Planck energy)", 12 < measured / naive < 18, f"{measured:.0e} against {naive:.1e}")
half = measured * kaon / 2
room = math.exp(brentq(lambda y: math.log(0.75 * planck_energy * allowed(math.exp(y)) / half), 0, 40))
check("constant offset: our premises exclude it at this level if they hold in regions of a few hundred kilometres", 1e5 < room < 1e6, f"{room / 1000:.0f} km")
check("in the largest region there is, what remains is hopelessly small", 1e-40 < 0.75 * planck_energy * allowed(horizon) / kaon < 1e-38, f"{0.75 * planck_energy * allowed(horizon) / kaon:.0e}")
leftover = {name: -math.pi * (size / planck)**2 / 2 / math.log(10) for name, size in (("kaon", hbarc / kaon), ("atom", 1e-10))}
check("leftover overlap of the two sides at the size of a kaon or an atom: no loophole", leftover["kaon"] < -1e38 and leftover["atom"] < -1e49, ", ".join(f"{k}: 10^({v:.0e})" for k, v in leftover.items()))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
