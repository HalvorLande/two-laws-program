"""Turn 19 (Opus): why should the dynamics be unitary? (debt B1)

A. A sealed box that keeps making choices forgets them: it never holds more than log2(d) bits about them.
B. Linear dynamics that never blurs two distinguishable states is unitary, up to fixed noise. Exact criterion.
C. Nonlinear dynamics: the two-dimensional loophole, and how an idle spectator closes it.
D. If the space may grow, "what differs stays different" is not enough. Copying passes, but it would signal.
E. Numbers for a real box.
Machine-checked counterpart of A without quantum theory: proofs/agda/Opus/SealedBox.agda.

Run: python -B -X utf8 -W error verification/probes_opus/t019_sealed_box.py
"""
import math

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(19)
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


def rays(d, n=None):
    v = rng.normal(size=(n or 1, d)) + 1j * rng.normal(size=(n or 1, d))
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    return v if n else v[0]


def unitary(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))


def pair(d):
    u, v = rays(d, 2)
    v = v - np.vdot(u, v) * u
    return u, v / np.linalg.norm(v)


def bits(p):
    p = np.asarray(p, float)
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


S = lambda rho: bits(np.linalg.eigvalsh(rho))
distance = lambda a, b: 0.5 * abs(np.linalg.eigvalsh(a - b)).sum()

# ---------------------------------------------------------------- A
print("A. A sealed box of dimension 4 that keeps making choices")
d, hits = 4, 12
U = unitary(d)
P = [np.diag([1, 1, 0, 0]).astype(complex), np.diag([0, 0, 1, 1]).astype(complex)]
psi0 = rays(d)
branches = [((), psi0)]                                              # (outcomes, unnormalised state)
made, kept, first = [], [], []
for k in range(1, hits + 1):
    branches = [(o + (i,), P[i] @ (U @ psi)) for o, psi in branches for i in (0, 1)]
    rho = sum(np.outer(v, v.conj()) for _, v in branches)
    made.append(bits([np.vdot(v, v).real for _, v in branches]))
    kept.append(S(rho))                                                 # Holevo: branches are pure, so this is all the box can tell
    part = [sum(np.outer(v, v.conj()) for o, v in branches if o[0] == i) for i in (0, 1)]
    first.append(S(rho) - sum(np.trace(r).real * S(r / np.trace(r).real) for r in part))
print("      choices made          " + "".join(f"{k:>7d}" for k in (1, 2, 3, 4, 6, 8, 12)))
for name, row in (("bits decided", made), ("bits the box still holds", kept), ("about the first choice", first)):
    print(f"      {name:<24}" + "".join(f"{row[k - 1]:7.3f}" for k in (1, 2, 3, 4, 6, 8, 12)))
check("the number of decided bits keeps growing", made[-1] - made[5] > 3)
check("the box never holds more than log2(4) = 2 of them", max(kept) <= 2 + 1e-9)
side, trail = [np.outer(w, w.conj()) for w in (P[i] @ U @ psi0 for i in (0, 1))], []     # the same without listing branches
for k in range(1, 61):
    whole = side[0] + side[1]
    trail.append(S(whole) - sum(np.trace(r).real * S(r / np.trace(r).real) for r in side))
    side = [sum(Q @ U @ r @ U.conj().T @ Q for Q in P) for r in side]
check("control: following the first choice directly gives the same numbers", np.allclose(trail[:hits], first, atol=1e-9))
check("the first choice fades away inside the box", np.all(np.diff(trail[:40]) < 0) and trail[-1] < 1e-6 * trail[0],
      f"{trail[0]:.3f} bits after 1 hit, {trail[11]:.3f} after 12, {trail[-1]:.0e} after 60")


def recall(states):
    """Best guessing probability for each bit of a uniformly random word x, given the state states[x]."""
    n = int(math.log2(len(states)))
    out = []
    for i in range(n):
        side = [sum(r for x, r in enumerate(states) if x >> i & 1 == b) / (len(states) / 2) for b in (0, 1)]
        out.append(0.5 + 0.5 * distance(*side))
    return out


worst = -9.0
for trial in range(300):
    n, dim = int(rng.integers(2, 6)), int(rng.integers(2, 5))
    states = [np.outer(v, v.conj()) for v in rays(dim, 2**n)]
    if trial % 3 == 0:                                                  # store some bits perfectly
        m = int(math.log2(dim))
        states = [np.diag(np.eye(dim)[x % 2**m]).astype(complex) for x in range(2**n)]
    worst = max(worst, sum(1 - bits([p, 1 - p]) for p in recall(states)) - math.log2(dim))
check("imperfect memory does not help: sum of 1 - h(p) over all choices stays below log2(d)", worst <= 1e-9, f"closest approach {worst:+.3f}")

# ---------------------------------------------------------------- B
print("B. Linear dynamics: rho -> sum K rho K^dagger")


def kraus(a, b, n):
    q, _ = np.linalg.qr(rng.normal(size=(b * n, a)) + 1j * rng.normal(size=(b * n, a)))
    return [q[i * b:(i + 1) * b] for i in range(n)]


def blur(K):
    """Mean overlap tr F(u)F(v) over random orthogonal pairs: exact formula."""
    a = K[0].shape[1]
    return sum((np.linalg.norm(M) ** 2 - abs(np.trace(M)) ** 2 / a) for A in K for B in K for M in [A.conj().T @ B]) / (a * a - 1)


def blur_sampled(K, n=20000):
    a, tot = K[0].shape[1], 0.0
    for _ in range(n):
        u, v = pair(a)
        tot += sum(abs(np.vdot(A @ v, B @ u)) ** 2 for A in K for B in K)
    return tot / n


K = kraus(3, 4, 2)
check("control: the formula agrees with random sampling", abs(blur_sampled(K) / blur(K) - 1) < 0.02, f"{blur_sampled(K):.4f} and {blur(K):.4f}")
V, noise = unitary(6), np.array([0.7, 0.3])
fixed_noise = [math.sqrt(noise[i]) * V @ np.kron(np.eye(3), np.eye(2)[:, [i]]) for i in range(2)]
gauss = lambda x: np.diag(np.exp(-((np.arange(5) - x) ** 2) / 8.0)).astype(complex)
norm = sum(gauss(x) @ gauss(x) for x in range(-10, 16))
hit = [gauss(x) @ np.diag(1 / np.sqrt(np.diag(norm).real)) for x in range(-10, 16)]
dephase = lambda p, a: [math.sqrt(1 - p) * np.eye(a)] + [math.sqrt(p) * np.diag(np.eye(a)[i]) for i in range(a)]
cases = {"unitary": [unitary(3)], "unitary plus fixed noise (3 to 6)": fixed_noise, "loss of phase, 1%": dephase(0.01, 3),
         "position hits (GRW)": hit, "random open dynamics": kraus(3, 3, 3)}
for name, K in cases.items():
    print(f"      {name:<36} blur = {blur(K):.2e}")
check("control: all of these conserve probability", all(np.allclose(sum(k.conj().T @ k for k in K), np.eye(K[0].shape[1])) for K in cases.values()))
check("only unitary dynamics, with or without fixed noise, has none", [blur(K) < 1e-14 for K in cases.values()] == [True, True, False, False, False])
back = lambda rho: np.einsum("ijkj->ik", (V.conj().T @ rho @ V).reshape(3, 2, 3, 2))
u = rays(3)
rho = sum(k @ np.outer(u, u.conj()) @ k.conj().T for k in fixed_noise)
check("fixed noise is harmless: the state can be recovered exactly", np.allclose(back(rho), np.outer(u, u.conj())))


def purity_after_search(a):
    def split(x):
        z = (x[: len(x) // 2] + 1j * x[len(x) // 2:]).reshape(3 * a, a)
        q, _ = np.linalg.qr(z)
        return [q[i * a:(i + 1) * a] for i in range(3)]
    best = min((minimize(lambda x: blur(split(x)), rng.normal(size=6 * a * a), method="BFGS", options={"gtol": 1e-9}) for _ in range(4)), key=lambda r: r.fun)
    M = np.array([k.ravel() for k in split(best.x)])
    choi = M.T @ M.conj() / a
    return best.fun, float(np.trace(choi @ choi).real)


for a in (2, 3):
    f, pur = purity_after_search(a)
    check(f"in fixed dimension {a}, a search for dynamics without blur ends at a unitary", f < 1e-8 and pur > 1 - 1e-3, f"blur {f:.0e}, purity {pur:.5f}")

# ---------------------------------------------------------------- C
print("C. Nonlinear dynamics: a rotation about z whose speed depends on the state")
Z = np.array([1, -1])


def turn(psi, speed, spectator=1):
    """Rotation of the qubit about z by an angle that depends on its own mean <Z>; the spectator is left alone."""
    m = psi.reshape(2, spectator)
    z = float((Z @ (abs(m) ** 2).sum(1)))
    return (np.exp(-1j * speed(z) * Z)[:, None] * m).ravel()


even, odd = (lambda z: 1.5 * z * z), (lambda z: 1.5 * z)


def broken(speed, s, n=4000):
    return max(abs(np.vdot(turn(u, speed, s), turn(v, speed, s))) for u, v in (pair(2 * s) for _ in range(n)))


def distorted(speed, n=2000):
    return max(abs(abs(np.vdot(turn(u, speed), turn(v, speed))) - abs(np.vdot(u, v))) for u, v in (rays(2, 2) for _ in range(n)))


table = {"speed ~ z": (broken(odd, 1), broken(odd, 3)), "speed ~ z^2": (broken(even, 1), broken(even, 3)), "constant speed": (broken(lambda z: 0.7, 1), broken(lambda z: 0.7, 3))}
print("      largest overlap reached by orthogonal pairs    qubit alone   with idle spectator")
for name, (a, b) in table.items():
    print(f"        {name:<44} {a:10.1e} {b:18.1e}")
check("a nonlinear law can hide in two dimensions", table["speed ~ z^2"][0] < 1e-12 and distorted(even) > 0.1, f"yet it changes other overlaps by up to {distorted(even):.2f}")
check("an idle spectator exposes it", table["speed ~ z^2"][1] > 0.1)
check("the simplest nonlinear law fails at once", table["speed ~ z"][0] > 0.1)
check("control: the linear law passes both", max(table["constant speed"]) < 1e-12)
idle = 0.0
for _ in range(200):
    q, a = rays(2), rays(3)
    idle = max(idle, np.linalg.norm(turn(np.kron(q, a), even, 3) - np.kron(turn(q, even), a)))
check("control: on product states the qubit moves as if alone and the spectator stays put", idle < 1e-12)

# ---------------------------------------------------------------- D
print("D. A space that grows")
copy = lambda v: np.kron(v, v)
check("control: both halves of the copy carry the original state", all(np.allclose(copy(v).reshape(3, 3), np.outer(v, v)) for v in rays(3, 20)))
ortho = max(abs(np.vdot(copy(u), copy(v))) for u, v in (pair(3) for _ in range(500)))
u, v = rays(3, 2)
check("copying keeps every orthogonal pair orthogonal, and no other pair", ortho < 1e-12 and abs(np.vdot(copy(u), copy(v))) > 1e-3)
check("but it is not unitary: overlaps get squared", abs(abs(np.vdot(copy(u), copy(v))) - abs(np.vdot(u, v)) ** 2) < 1e-12 and abs(np.vdot(u, v)) < 0.99)
net = rays(3, 400)
cell = lambda v: int(np.argmax(abs(net.conj() @ v)))
near = min(np.max(abs(net.conj() @ v)) ** 2 for v in rays(3, 5000))
same = sum(cell(u) == cell(v) for u, v in (pair(3) for _ in range(5000)))
check("so does sorting all states into 400 labelled bins, which destroys everything else", near > 0.5 and same == 0, f"worst overlap with a bin centre {near:.2f}")
proj = lambda v: np.outer(v, v.conj())
zero, one = np.eye(2, dtype=complex)
plus, minus = (zero + one) / math.sqrt(2), (zero - one) / math.sqrt(2)
mixtures = lambda F: [(proj(F(a)) + proj(F(b))) / 2 for a, b in ((zero, one), (plus, minus))]
tell = distance(*mixtures(copy))
check("control: the two preparations are identical before copying", distance(*mixtures(lambda v: v)) < 1e-12)
check("copying would let a distant partner signal", tell > 0.4, f"right guess {50 + 50 * tell:.0f}% of the time instead of 50%")

# ---------------------------------------------------------------- E
print("E. A real box: mass 1e-14 kg, radius 1 micrometre")
HB, C, G = 1.054571817e-34, 2.99792458e8, 6.67430e-11
m, R = 1e-14, 1e-6
by_area, by_energy = math.pi * R * R * C**3 / (HB * G), 2 * math.pi * m * C * R / HB
rate = 1e-16 * m / 1.67262e-27
years = by_energy / math.log(2) / rate / 3.156e7
print(f"      room: {by_area:.1e} nats by area, {by_energy:.1e} nats by energy; original GRW rate {rate:.1e} hits/s fills it in {years:.0e} years")
check("control: the energy limit is below the area limit, since the box is no black hole", by_energy < by_area and 2 * G * m / C**2 < R)
check("control: ratio of the two limits is Schwarzschild radius over R", abs(by_energy / by_area / (2 * G * m / C**2 / R) - 1) < 1e-12)
check("so the counting limit alone is no practical test", years > 1e10)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
