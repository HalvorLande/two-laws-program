"""Turn 37 (Opus). Boosts for interacting fields, from the area rule and a strict top speed.

V: signals have a strict top speed v, and space can be shifted by any amount.
C: the vacuum behind every cut is exp(-beta K), K = energy weighted by distance. Cuts may be tilted.
Correction (turn 39): with perfectly sharp cuts, V and a density matrix exp(-beta K) contradict each
other. The proof holds for cuts with a width, see t039_head_start.py.

Proof on paper (see the reply):
 1. A smaller region has a smaller thermal generator (known theorem). For a cut that moves along with
    speed u this reads H - u.P >= 0. So the vacuum gives no work to anything slower than v.
 2. With V and step 1, Borchers' theorem holds: [K, H -+ v P] = -+ i kappa (H -+ v P), kappa = 2 pi / beta.
 3. C gives [K, P] = i H. Together: kappa = v and [K, H] = i v^2 P. Energy flow = v^2 x momentum.

A. One charge that leaves the vacuum alone need not be conserved, so the shorter route of turn 35 fails.
B. The algebra of step 3, also for cones of any shape.
C. A grid never has a strict top speed.
D. Free fields: a strict top speed alone forces energy^2 = m^2 + v^2 p^2.
E. A slower kind of particle: gives work, has another temperature, and is not boosted.
F. Interacting waves: the energy flow is constant only if it is the momentum.
G. Audit of turn 36: no cubic force between massless particles in a stable vacuum.

Run: python -B -X utf8 -W error verification/probes_opus/t037_top_speed.py
"""
import math

import numpy as np
import sympy as sp

checks = []
rng = np.random.default_rng(37)


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. A charge that leaves the vacuum alone and is not conserved")
n = 24
k = 2 * np.pi * np.arange(n) / n
omega = np.sqrt(0.5 + 4 * np.sin(k / 2)**2)
ring = lambda f: np.array([[np.mean(f * np.cos(k * (i - j))) for j in range(n)] for i in range(n)])
X, P, W = ring(0.5 / omega), ring(0.5 * omega), ring(omega)
half = slice(0, 4)
nu = np.sqrt(np.linalg.eigvals(X[half, half] @ P[half, half]).real)
check("the vacuum of a chain is separating: every mode behind a cut is mixed", nu.min() - 0.5 > 1e-9, f"least excess {nu.min()-0.5:.0e}")
kernel = np.abs(ring(np.sqrt(omega))[0, :n // 2])
check("its annihilation operators a_x are nearly local: their tails fall by a constant factor per step",
      all(kernel[i + 1] < 0.8 * kernel[i] for i in range(1, 9)), f"{kernel[1]:.0e} to {kernel[9]:.0e} in 8 steps")
one = np.eye(n)
H2 = np.kron(W, one) + np.kron(one, W)
G2 = 2 * np.diag((np.arange(n)[:, None] == np.arange(n)[None, :]).ravel().astype(float))
shift = np.roll(one, 1, axis=0)
T2 = np.kron(shift, shift)
check("G = sum of a* a* a a kills the vacuum and commutes with shifts, but not with the energy",
      np.abs(T2 @ G2 - G2 @ T2).max() == 0 and np.abs(H2 @ G2 - G2 @ H2).max() > 0.1, f"commutator {np.abs(H2 @ G2 - G2 @ H2).max():.2f}")


# ---------------------------------------------------------------- B
print("\nB. The algebra")
a, b, vm = sp.symbols("a b v_m", real=True)
kap, vp = sp.symbols("kappa v_p", positive=True)
# Coefficients of (H, P) for one direction: [K, P] = i H, [K, H] = i (a H + b P), X+ = H - v_p P, X- = H + v_m P
eqs = [a - vp + kap, b - kap * vp, a + vm - kap, b - kap * vm]
sol = sp.solve(eqs, [a, b, kap, vm], dict=True)
check("one solution only: same speed both ways, kappa = v, energy flow = v^2 x momentum",
      len(sol) == 1 and sol[0][vm] == vp and sol[0][kap] == vp and sp.simplify(sol[0][b] - vp**2) == 0 and sol[0][a] == 0)
h, p, v = sp.symbols("h p v", positive=True)
bracket = lambda f: sp.diff(f, p) * h + sp.diff(f, h) * v**2 * p
check("mass^2 = H^2 - v^2 P^2 does not change under boosts", sp.simplify(bracket(h**2 - v**2 * p**2)) == 0)

angles = np.linspace(0, 2 * np.pi, 720, endpoint=False)
normals = np.array([np.cos(angles), np.sin(angles)]).T


def misfit(points):
    """The energy flow v(n) w(n) must be linear in n. w(n) is the point of the cone farthest along n."""
    w = points[np.argmax(normals @ points.T, axis=1)]
    flow = np.sum(w * normals, axis=1)[:, None] * w
    fit = np.linalg.lstsq(normals, flow, rcond=None)[0]
    return np.abs(normals @ fit - flow).max()


dense = np.linspace(0, 2 * np.pi, 200000, endpoint=False)
circle = np.array([np.cos(dense), np.sin(dense)]).T
ellipse = circle @ np.array([[1.0, 0.3], [0.0, 0.7]])
squashed = circle / (np.abs(circle)**4).sum(axis=1)[:, None]**0.25
drifting = circle + np.array([0.2, 0.0])
check("a light cone fits only if it is round after a change of units",
      misfit(circle) < 1e-4 and misfit(ellipse) < 1e-4 and misfit(squashed) > 0.1 and misfit(drifting) > 0.1,
      f"round {misfit(circle):.0e}, ellipse {misfit(ellipse):.0e}, squashed {misfit(squashed):.2f}, drifting {misfit(drifting):.2f}")
speeds = np.sqrt(((normals @ np.array([[1.0, 0.3], [0.0, 0.7]]).T)**2).sum(axis=1))
check("and the same price per area in every direction makes it round as it stands", np.ptp(2 * np.pi / speeds) > 1)


# ---------------------------------------------------------------- C
print("\nC. A grid never has a strict top speed")
sites = 7
paulis = {"X": np.array([[0, 1], [1, 0]]), "Z": np.diag([1, -1])}


def spin(name, j):
    return np.kron(np.kron(np.eye(2**j), paulis[name]), np.eye(2**(sites - j - 1)))


grid = sum(spin("Z", j) @ spin("Z", j + 1) for j in range(sites - 1)) + sum(0.9 * spin("X", j) + 0.5 * spin("Z", j) for j in range(sites))
level, vec = np.linalg.eigh(grid.astype(float))


def signal(r, t):
    """How much a kick at site 1 is felt r sites away after time t."""
    u = (vec * np.exp(1j * level * t)) @ vec.T
    moved = u @ spin("X", 1) @ u.conj().T
    far = spin("X", 1 + r)
    return np.linalg.norm(moved @ far - far @ moved, 2)


orders = [math.log(signal(r, 0.06) / signal(r, 0.03)) / math.log(2) for r in (1, 2, 3)]
check("interacting spins: something arrives r sites away at once, growing as t^(2r - 1)",
      all(abs(o - (2 * r - 1)) < 0.05 for r, o in zip((1, 2, 3), orders)) and signal(3, 0.03) > 1e-10,
      ", ".join(f"{o:.2f}" for o in orders))


# ---------------------------------------------------------------- D
print("\nD. Free fields with a strict top speed")
q = np.linspace(-40, 40, 80001)


def leak(square, t=10.0, sigma=0.5):
    """Largest signal beyond the top group speed, relative to the largest signal inside."""
    w = np.sqrt(square(q))
    top = np.abs(np.gradient(w, q)).max()
    spread = np.exp(-(q * sigma)**2 / 2) * np.sin(w * t) / w
    at = lambda x: abs(np.sum(spread * np.cos(q * x)) * (q[1] - q[0]))
    return max(at(top * t + d) for d in np.linspace(6, 9, 7)) / max(at(x) for x in np.linspace(0, top * t, 60)), top


exact, top1 = leak(lambda s: 1 + s**2)
bent, top2 = leak(lambda s: 1 + 0.36 * s**2 + 0.64 * s**4 / (4 + s**2))
check("energy^2 = m^2 + v^2 p^2: nothing at all beyond the top speed", exact < 1e-12 and abs(top1 - 1) < 1e-3, f"{exact:.0e}")
check("another energy law with a top group speed: a signal leaks out", bent > 1e-7, f"{bent:.0e}, top speed {top2:.2f}")


# ---------------------------------------------------------------- E
print("\nE. A second kind of particle that is slower")
slow = 0.6
energy = lambda mom, c, m=1.0: np.sqrt(m * m + (c * mom)**2)
moms = np.linspace(0, 50, 50001)
gain = energy(moms, slow) - moms
start = moms[np.argmax(gain < 0)]
check("something faster than the slow particle can shake it out of the vacuum, above momentum m/sqrt(v^2 - c^2)",
      abs(start - 1 / math.sqrt(1 - slow**2)) < 1e-2 and (energy(moms, 1.0) - moms).min() > 0, f"{start:.2f}")


def agm(x, y):
    while abs(x - y) > 1e-15 * x:
        x, y = (x + y) / 2, math.sqrt(x * y)
    return x


chain = [(2 * math.pi / agm(1.001 * c, 0.999 * c), 2 * math.pi / c) for c in (1.0, slow)]
check("its temperature behind a cut is 2 pi / speed, so two speeds mean two prices",
      all(abs(x / y - 1) < 1e-5 for x, y in chain), ", ".join(f"{x:.2f}" for x, _ in chain))


def stretched(mom, c, s, sign):
    """H + sign x P for one particle, after its own thermal flow with rapidity s."""
    m2 = c * mom / energy(mom, c)
    rap = math.atanh(m2) + s
    return math.cosh(rap) + sign * math.sinh(rap) / c


ratio = lambda c: [stretched(m0, c, 0.7, 1) / stretched(m0, c, 0.0, 1) for m0 in (0.3, 1.0, 3.0)]
check("the flow stretches H + v P by one factor for the fastest kind, and not for the slow one",
      np.ptp(ratio(1.0)) < 1e-12 and np.ptp(ratio(slow)) > 0.01, f"spread {np.ptp(ratio(1.0)):.0e} and {np.ptp(ratio(slow)):.2f}")
delta = (0.938e9 / 1e20)**2 / 2
check("a proton of 1e20 eV would lose its energy to light unless the speeds agree to about 4e-23",
      3e-23 < delta < 6e-23, f"{delta:.1e}")


# ---------------------------------------------------------------- F
print("\nF. Interacting waves: is the total energy flow constant?")
size, points = 40.0, 256
wave = 2 * np.pi * np.fft.fftfreq(points, size / points)
place = size * np.arange(points) / points
keep = np.abs(wave) < 0.5 * np.abs(wave).max()


def drift(bend, force, steps=8000, dt=0.0025):
    """phi'' = phi_xx - bend phi_xxxx - phi - force phi^3. Returns the relative change of energy, momentum and
    energy flow, and how far the flow is from the speed of the sum of place x energy at the start."""
    to_x = lambda f: np.fft.ifft(f).real
    phi = np.fft.fft(1.5 * np.exp(-(place - 15)**2 / 2) + 1.2 * np.exp(-(place - 23)**2 / 3)) * keep
    pi = np.fft.fft(1.4 * (place - 15) * np.exp(-(place - 15)**2 / 2) - 0.3 * np.exp(-(place - 22)**2)) * keep
    stiff = wave**2 + bend * wave**4 + 1
    push = lambda f: -stiff * f - force * np.fft.fft(to_x(f)**3) * keep

    def measure():
        grad = np.sum(to_x(pi) * to_x(1j * wave * phi))
        third = np.sum(to_x(pi) * to_x(-1j * wave**3 * phi))
        e = 0.5 * np.sum(to_x(pi)**2) + 0.5 * np.sum(np.abs(phi)**2 * stiff) / points + force / 4 * np.sum(to_x(phi)**4)
        return np.array([e, -grad, -grad + 2 * bend * third])

    first, worst = measure(), np.zeros(3)
    field, speed, gx, gxx = to_x(phi), to_x(pi), 1j * wave, -wave**2
    gain = (speed * to_x(push(phi)) + to_x(gx * phi) * to_x(gx * pi) + bend * to_x(gxx * phi) * to_x(gxx * pi)
            + (field + force * field**3) * speed)
    moved = np.sum(place * gain)
    pi = pi + 0.5 * dt * push(phi)
    for i in range(steps):
        phi = phi + dt * pi
        pi = pi + dt * push(phi) * (0.5 if i % 400 == 399 else 1.0)
        if i % 400 == 399:
            worst = np.maximum(worst, np.abs(measure() - first))
            pi = pi + 0.5 * dt * push(phi)
    return np.append(worst / np.abs(first), abs(moved / first[2] - 1))


cases = {name: drift(*args) for name, args in (("relativistic, interacting", (0.0, 1.0)), ("bent, free", (0.1, 0.0)), ("bent, interacting", (0.1, 1.0)))}
for name, d in cases.items():
    print(f"      {name}: change of energy {d[0]:.0e}, momentum {d[1]:.0e}, energy flow {d[2]:.0e}")
check("the energy flow is the speed at which the sum of place x energy moves", all(d[3] < 1e-3 for d in cases.values()), f"{max(d[3] for d in cases.values()):.0e}")
check("energy and momentum stay constant in all three", all(d[0] < 1e-3 and d[1] < 1e-3 for d in cases.values()))
check("the energy flow stays constant without forces, or if energy^2 = m^2 + p^2, but not otherwise",
      cases["relativistic, interacting"][2] < 1e-3 and cases["bent, free"][2] < 1e-3 and cases["bent, interacting"][2] > 0.02)


# ---------------------------------------------------------------- G
print("\nG. Audit of turn 36: the cubic escape in five and six dimensions")
f = sp.symbols("f", real=True)
g3, g4 = sp.symbols("g3 g4", positive=True)
pot = g3 * f**3 + g4 * f**4
lowest = [s for s in sp.solve(sp.diff(pot, f), f) if s != 0][0]
check("with one scale, a term f^4 repairs the bottomless pit, but the particle becomes heavy",
      sp.simplify(pot.subs(f, lowest)) == -27 * g3**4 / (256 * g4**3) and sp.simplify(sp.diff(pot, f, 2).subs(f, lowest) - sp.Rational(9, 4) * g3**2 / g4) == 0,
      "mass^2 = (9/4) g3^2/g4, of order one")
cubic = rng.normal(size=(3, 3, 3))
cubic = sum(cubic.transpose(s) for s in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)))
u = rng.normal(size=(2000, 3))
vals = np.einsum("abc,ia,ib,ic->i", cubic, u, u, u)
check("any cubic force between massless particles makes the vacuum unstable in some direction", vals.min() < 0 < vals.max())

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
