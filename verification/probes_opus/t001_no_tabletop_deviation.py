"""Turn 1, Target 1 (P1): can a relative three-law theory change a tabletop result?

Part A  The sealing identity, on random finite quantum systems.
Part B  The same bound for a promise kept inside the group, and for two sealings in a row.
Part C  Entanglement through a quantum mediator, with and without sealing the mediator.
Part D  Every sealing rate the program can actually derive, for one BMV design.
Part E  Which observers could ever register their own finite-capacity error.

Python 3 with numpy and scipy. No network, no files written. Runs in a few seconds.
    python -B -X utf8 verification/probes_opus/t001_no_tabletop_deviation.py
"""
import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.special import beta as beta_fn

rng = np.random.default_rng(20261222)
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


def tnorm(m):
    return np.linalg.svd(m, compute_uv=False).sum()


def unitary(n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def fidelity(a, b):
    """Root fidelity tr|sqrt(a) sqrt(b)|."""
    def root(m):
        w, v = np.linalg.eigh(m)
        return v * np.sqrt(np.clip(w, 0, None)) @ v.conj().T
    return tnorm(root(a) @ root(b))


# ---------------------------------------------------------------- Part A
print("A. A sealing is visible to a group exactly as far as the group could still undo it")
worst_eq = 0.0
for _ in range(400):
    dA, dE = rng.integers(1, 5), rng.integers(1, 6)
    psi = rng.normal(size=(2, dA, dE)) + 1j * rng.normal(size=(2, dA, dE))
    psi[0] *= rng.uniform(0.2, 2)
    psi /= np.linalg.norm(psi)
    # reach = path qubit + A; escaped = E
    m = psi.reshape(2 * dA, dE)
    rho = m @ m.conj().T
    seal = rho.copy()
    seal[:dA, dA:] = 0
    seal[dA:, :dA] = 0
    deviation = 0.5 * tnorm(rho - seal)          # best change in any probability
    p = [np.linalg.norm(psi[b]) ** 2 for b in (0, 1)]
    tau = [psi[b].T @ psi[b].conj() / p[b] for b in (0, 1)]
    V = fidelity(*tau)                            # what the group can still restore
    worst_eq = max(worst_eq, abs(deviation - np.sqrt(p[0] * p[1]) * V))
check("largest change in any probability = sqrt(p0 p1) * V, 400 random cases",
      worst_eq < 1e-7, f"worst gap {worst_eq:.1e}")

worst, positive = -1.0, 0
for _ in range(400):                               # alternatives not aligned with the reach
    dR, dE = rng.integers(2, 5), rng.integers(2, 5)
    D = dR * dE
    psi = rng.normal(size=D) + 1j * rng.normal(size=D)
    psi /= np.linalg.norm(psi)
    w, k = unitary(D), rng.integers(1, D)
    part = [w[:, :k] @ (w[:, :k].conj().T @ psi), w[:, k:] @ (w[:, k:].conj().T @ psi)]
    mats = [v.reshape(dR, dE) for v in part]
    full = psi.reshape(dR, dE)
    dev = 0.5 * tnorm(full @ full.conj().T - sum(x @ x.conj().T for x in mats))
    # |<P0 psi| X |P1 psi>| over the reach algebra = fidelity of the pieces on the commutant
    cap = fidelity(*[x.T @ x.conj() for x in mats])
    worst, positive = max(worst, dev - cap), positive + (dev > 1e-3)
check("alternatives only partly within reach: the same expression is an upper bound",
      worst < 1e-7 and positive > 300, f"largest excess {worst:.1e}, {positive} visible cases")

worst = -1.0
for _ in range(200):                               # n alternatives
    n, dA, dE = rng.integers(3, 6), rng.integers(1, 4), rng.integers(1, 6)
    psi = rng.normal(size=(n, dA, dE)) + 1j * rng.normal(size=(n, dA, dE))
    psi /= np.linalg.norm(psi)
    m = psi.reshape(n * dA, dE)
    rho = m @ m.conj().T
    seal = rho.copy()
    for i in range(n):
        for j in range(n):
            if i != j:
                seal[i * dA:(i + 1) * dA, j * dA:(j + 1) * dA] = 0
    p = [np.linalg.norm(psi[b]) ** 2 for b in range(n)]
    tau = [psi[b].T @ psi[b].conj() / p[b] for b in range(n)]
    bound = sum(np.sqrt(p[i] * p[j]) * fidelity(tau[i], tau[j])
                for i in range(n) for j in range(i))
    worst = max(worst, 0.5 * tnorm(rho - seal) - bound)
check("with 3-5 alternatives the pairwise sum is an upper bound", worst < 1e-7,
      f"largest excess {worst:.1e}")

# ---------------------------------------------------------------- Part B
print("B. Promises kept inside the group, and successive sealings")
worst = -1.0
for _ in range(400):
    dA = rng.integers(1, 4)
    e = rng.uniform(0, 0.5)
    # path b, holder record q (wrong with probability e), rest A in random states
    amp = np.zeros((2, 2, dA), complex)
    for b in (0, 1):
        for q in (0, 1):
            v = rng.normal(size=dA) + 1j * rng.normal(size=dA)
            amp[b, q] = np.sqrt(0.5 * ((1 - e) if b == q else e)) * v / np.linalg.norm(v)
    # Promise-keeping observables commute with the holder's record: pinch in q.
    dev = 0.0
    for q in (0, 1):
        block = np.zeros((2 * dA, 2 * dA), complex)
        off = np.outer(amp[0, q], amp[1, q].conj())
        block[:dA, dA:] = off
        block[dA:, :dA] = off.conj().T
        dev += 0.5 * tnorm(block)
    worst = max(worst, dev - np.sqrt(e * (1 - e)))
check("promise with error e: change <= sqrt(e(1-e)) while the promise is kept",
      worst < 1e-9, f"largest excess {worst:.1e}")

worst = -1.0
for _ in range(150):
    dA, dE = 2, 3
    d = 4 * dA                                      # reach: path1, path2, A
    psi = rng.normal(size=(d, 1)) + 1j * rng.normal(size=(d, 1))
    psi /= np.linalg.norm(psi)
    rho0 = psi @ psi.conj().T
    P1 = [np.kron(np.diag([1 - b, b]), np.eye(2 * dA)) for b in (0, 1)]
    P2 = [np.kron(np.eye(2), np.kron(np.diag([1 - b, b]), np.eye(dA))) for b in (0, 1)]

    def leak(rho):
        """Reachable state after a random interaction with a system that then escapes."""
        u = unitary(d * dE)[:, ::dE][:, :d]
        k = u.reshape(d, dE, d)
        return sum(k[:, s] @ rho @ k[:, s].conj().T for s in range(dE))

    def sealed(rho, P):
        return sum(p @ rho @ p for p in P)

    r1 = leak(rho0)
    step1 = 0.5 * tnorm(r1 - sealed(r1, P1))
    mid = rng.bit_generator.state
    plain = leak(r1)
    rng.bit_generator.state = mid                    # same second interaction
    facts = leak(sealed(r1, P1))
    step2 = 0.5 * tnorm(facts - sealed(facts, P2))
    total = 0.5 * tnorm(plain - sealed(facts, P2))
    worst = max(worst, total - step1 - step2)
check("two sealings: total change <= sum of the separate changes, 150 cases",
      worst < 1e-9, f"largest excess {worst:.1e}")

# ---------------------------------------------------------------- Part C
print("C. Two masses entangled through a quantum mediator (one mode, closed loop)")
N = 40
a = np.diag(np.sqrt(np.arange(1, N)), 1)
num, x = np.diag(np.arange(N)).astype(float), (a + a.T) / np.sqrt(2)
g = 0.25                                            # gives a maximal ZZ phase after one loop
Z1, Z2 = np.array([1, 1, -1, -1]), np.array([1, -1, 1, -1])
xv, xb = np.linalg.eigh(x)


def loop(pinches):
    """Path density matrix after one loop; the mediator's quadrature is sealed `pinches` times."""
    steps = pinches + 1
    prop = [expm(-1j * 2 * np.pi / steps * (num + g * z * (a + a.T))) for z in Z1 + Z2]
    vac = np.zeros((N, N), complex)
    vac[0, 0] = 1
    out = np.zeros((4, 4), complex)
    for i in range(4):
        for j in range(4):
            r = vac / 4
            for s in range(steps):
                r = prop[i] @ r @ prop[j].conj().T
                if s < pinches:                     # classical record of x
                    r = xb @ np.diag(np.diag(xb.T @ r @ xb)) @ xb.T
            out[i, j] = np.trace(r)
    return out


def negativity(r):
    pt = r.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    return -np.linalg.eigvalsh(pt)[np.linalg.eigvalsh(pt) < 0].sum()


neg = {k: negativity(loop(k)) for k in (0, 1, 3, 7)}
check("no sealing: the closed loop gives maximal entanglement",
      abs(neg[0] - 0.5) < 1e-6, f"negativity {neg[0]:.6f}")
check("sealing the mediator while it is still in reach destroys the entanglement",
      neg[1] < 0.35 and neg[3] < 0.05 and neg[7] < 0.01,
      ", ".join(f"{k} records: {v:.4f}" for k, v in neg.items()))

# ---------------------------------------------------------------- Part D
print("D. Rates for one design: m = 1e-14 kg, d = 250 um, centres 450 um, 1 s ramps")
G, hbar, c, kB = 6.67430e-11, 1.054571817e-34, 2.99792458e8, 1.380649e-23
m, d, L = 1e-14, 250e-6, 450e-6
omega = G * m**2 / (2 * hbar) * (1 / (L - d) + 1 / (L + d) - 2 / L)
H0, OL = 67.4e3 / 3.0857e22, 0.685
bdS = H0 * np.sqrt(OL)                              # late de Sitter rate, 1/s


def octB(J):                                        # Paper 3 strength
    return 2 * G * J**2 / (945 * hbar * c**7)


# Independent rederivation of Paper 3's strength from the octupole flux
# P = G/(189 c^7) |d^4 O/dt^4|^2, with |STF(zzz)|^2 = 2/5.
e3 = np.array([0, 0, 1.0])
zzz = np.einsum("i,j,k", e3, e3, e3)
I3 = np.eye(3)
stf = zzz - (np.einsum("ij,k", I3, e3) + np.einsum("ik,j", I3, e3) + np.einsum("jk,i", I3, e3)) / 5
check("Paper 3's octupole strength follows from the standard flux formula",
      abs(octB(1.0) / (G * (stf**2).sum() / (189 * hbar * c**7)) - 1) < 1e-12)


def ramp_constant(power):
    """(2/pi) * integral of nu^power |p~(nu)|^2 for the Beta(15,15) ramp, two separated ramps."""
    u = np.linspace(0, 1, 4001)
    pdf = (u * (1 - u)) ** 14 / beta_fn(15, 15)
    f = lambda nu: nu**power * abs(np.trapezoid(pdf * np.exp(1j * nu * u), u)) ** 2
    return 2 / np.pi * quad(f, 0, 120, limit=400)[0]


C5 = ramp_constant(5)
mP = np.sqrt(hbar * c / G)
Jp = 2 * mP * (1 - 0.01) * (0.5e-3) ** 3
Nbench = octB(Jp) * C5 / (100 * 1e-3 / c) ** 6
check("reproduces Paper 3's Planck-mass switching loss 1.30e-10",
      abs(Nbench / 1.30e-10 - 1) < 0.01, f"{Nbench:.3e}")
check("reproduces Paper 3's de Sitter loss per expansion time 7.36e-179",
      abs(36 / np.pi * octB(Jp) * (c / 1.65e26) ** 6 / 7.36e-179 - 1) < 0.02)

J = 2 * m * (d / 2) ** 3
rate_oct = 0.5 * 36 / np.pi * octB(J) * bdS**7      # visibility rate = N/2 per second
dQ2 = (2 / 3) * (m * d**2) ** 2                     # generous: uncompensated quadrupole
rate_quad = 0.5 * 4 * G * dQ2 * bdS**5 / (5 * np.pi * hbar * c**5)
loss_switch = 0.5 * (G * dQ2 / (5 * hbar * c**5)) * ramp_constant(3) / 1.0**4
M, r, gam, T = 1.0, 0.10, 1e-6, 300.0               # a 1 kg committed register 10 cm away
F = 2 * G * M * m * d / r**3
rate_reg = (F / 2) ** 2 / (4 * gam * M * kB * T)
R = (3 * m / (4 * np.pi * 3500)) ** (1 / 3)
rate_DP = 1.2 * G * m**2 / (hbar * R)
rows = [
    ("entangling rate omega", omega, "1/s"),
    ("sealing rate needed to stop all entanglement", omega, "1/s"),
    ("one laboratory register reading the path by gravity", rate_reg, "1/s, set by apparatus"),
    ("gravitational waves emitted, whole cycle (quadrupole)", loss_switch, "per run, not a rate"),
    ("cosmic horizon, quadrupole (upper estimate)", rate_quad, "1/s"),
    ("cosmic horizon, recoil-compensated octupole", rate_oct, "1/s"),
    ("for contrast, Diosi-Penrose collapse (not ours)", rate_DP, "1/s"),
]
for name, val, unit in rows:
    print(f"      {name:<56s} {val:9.2e} {unit}")
check("omega = 0.063 1/s as in commitment.md", abs(omega - 0.063) < 5e-4)
check("every derived rate is at least 1e20 below the entangling rate",
      max(rate_reg, rate_quad, rate_oct, loss_switch) < 1e-20 * omega)
check("Diosi-Penrose would instead stop all entanglement here", rate_DP > 100 * omega,
      f"ratio {rate_DP / omega:.0f}")

# ---------------------------------------------------------------- Part E
print("E. Who could register an error of size exp(-S_Ob/2) in its own quantum mechanics?")
lP2 = hbar * G / c**3
SdS = np.pi * (c / bdS) ** 2 / lP2
print(f"      de Sitter entropy S_dS = {SdS:.2e} nats, ln S_dS = {np.log(SdS):.1f}")
z = 5
S_shots = np.log(4 * SdS / z**2)                     # n <= S_dS independent trials
S_coh = 2 * np.log(SdS)                              # n <= S_dS coherent uses
S_lab = np.log(4 * 1e9 * 4.35e17 / z**2)             # 1e9 trials/s for the age of the universe
print(f"      independent trials, all of S_dS spent, 5 sigma : S_Ob < {S_shots:.0f} nats")
print(f"      best coherent strategy, all of S_dS spent      : S_Ob < {S_coh:.0f} nats")
print(f"      1e9 trials per second for the age of the world : S_Ob < {S_lab:.0f} nats")
grain = 4 / 3 * np.pi * (0.5e-6) ** 3 * 2200 / (0.060 / 6.022e23) * 5.0
print(f"      thermal entropy of a 1 um silica grain at 300 K ~ {grain:.0e} nats")
check("no recorder as large as a dust grain can ever see its own correction",
      S_coh < 1e-6 * grain)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
