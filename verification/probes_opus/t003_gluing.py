"""Turn 3, Target 3 (F1): when do facts sealed at different events fit into one history?

Part A  The gluing theorem (proofs/agda/Opus/Gluing.agda) in an explicit quantum circuit, exact
        and with imperfect seals.
Part B  Where gluing fails: "no interference left" is not enough to be a fact.
Part C  Fröhlich's criterion for events (centre of the centralizer) at nearly equal odds.
Part D  How many separate copies make a fact unambiguous.
Part E  Local Friendliness: the violation as a function of what the friend has leaked.
Part F  Which fields can carry a record out of an event's whole causal future.
Part G  Is endless acceleration needed for irrevocable facts?

    python -B -X utf8 verification/probes_opus/t003_gluing.py
"""
import itertools

import numpy as np
from scipy.integrate import trapezoid
from scipy.linalg import null_space
from scipy.optimize import linprog

rng = np.random.default_rng(3)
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


def on(op, sites, n):
    """Embed an operator acting on the listed qubits of an n-qubit register."""
    k = len(sites)

    def act(v):
        t = np.moveaxis(v.reshape([2] * n), sites, range(k)).reshape(2**k, -1)
        t = (op @ t).reshape([2] * n)
        return np.moveaxis(t, range(k), sites).reshape(-1)
    return act


# ---------------------------------------------------------------- Part A
print("A. Two laboratories, four facts, each with a copy that escapes for good")
# Qubits 0,1 = laboratory L; 2,3 = laboratory R; 4..7 = escaped copies of facts 0..3.
# Facts 0 (L) and 1 (R) are spacelike; then the laboratories interact; then facts 2 (L), 3 (R).
n = 8
lab = {0: [0, 1], 1: [2, 3], 2: [0, 1], 3: [2, 3]}


def build(V):
    """Random local dynamics; a fact is a random two-valued test, copied with overlap V."""
    tests, copies, moves = [], [], []
    e = [np.array([1, 0]), np.array([V, np.sqrt(1 - V**2)])]
    rot = [np.eye(2), np.array([[V, -np.sqrt(1 - V**2)], [np.sqrt(1 - V**2), V]])]
    for f in range(4):
        w = unitary(4)
        P = [w[:, :2] @ w[:, :2].conj().T, w[:, 2:] @ w[:, 2:].conj().T]
        tests.append(P)
        copies.append(sum(np.kron(P[b], rot[b]) for b in (0, 1)))
        moves.append(unitary(4))
    # best single measurement for telling the two copy states apart
    m = np.outer(e[0], e[0]) - np.outer(e[1], e[1])
    val, vec = np.linalg.eigh(m)
    read = [np.outer(vec[:, 1], vec[:, 1]), np.outer(vec[:, 0], vec[:, 0])]
    return tests, copies, moves, unitary(16), read, unitary(16)


def run(world, order, outcomes=None, returned=None):
    """State after all facts. outcomes: condition on these tests as they happen.
    returned: optional interaction that brings the copy of fact 0 back into laboratory L."""
    tests, copies, moves, joint, _, start = world
    v = np.zeros(2**n, complex)
    v[0] = 1
    v = on(start, [0, 1, 2, 3], n)(v)
    done = 0
    for f in order:
        if done == 2:
            v = on(joint, [0, 1, 2, 3], n)(v)
            if returned is not None:
                v = on(returned, [0, 1, 4], n)(v)
        v = on(moves[f], lab[f], n)(v)
        if outcomes is not None:
            v = on(tests[f][outcomes[f]], lab[f], n)(v)
        v = on(copies[f], lab[f] + [4 + f], n)(v)
        done += 1
    return v


def read_copies(world, v, outcomes):
    for f in range(4):
        v = on(world[4][outcomes[f]], [4 + f], n)(v)
    return v


hist = list(itertools.product((0, 1), repeat=4))
gap = orders = cross = total = 0.0
for _ in range(12):
    w = build(0.0)
    plain = run(w, (0, 1, 2, 3))
    vecs = {h: run(w, (0, 1, 2, 3), h) for h in hist}
    gap = max(gap, max(np.linalg.norm(vecs[h] - read_copies(w, plain, h)) for h in hist))
    for o in ((1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)):
        orders = max(orders, max(np.linalg.norm(vecs[h] - run(w, o, h)) for h in hist))
    kept = {h: vecs[h].reshape(16, 16) for h in hist}          # laboratories x escaped copies
    cross = max(cross, max(tnorm(kept[h] @ kept[k].conj().T) for h in hist for k in hist if h != k))
    total = max(total, abs(sum(np.linalg.norm(v) ** 2 for v in vecs.values()) - 1))
check("testing facts as they happen = reading the escaped copies later", gap < 1e-10, f"{gap:.1e}")
check("listing spacelike facts in any order gives the same history", orders < 1e-10, f"{orders:.1e}")
check("no interference between different histories for any later observable", cross < 1e-10,
      f"{cross:.1e}")
check("the 16 histories have ordinary probabilities that sum to one", total < 1e-10)

w, back = build(0.0), unitary(8)
plain = run(w, (0, 1, 2, 3), returned=back)
broken = max(np.linalg.norm(run(w, (0, 1, 2, 3), h, back) - read_copies(w, plain, h)) for h in hist)
check("control: if one 'escaped' copy comes back, the result fails", broken > 0.05, f"{broken:.2f}")

worst, sample = -1.0, None
for V in (0.05, 0.2, 0.5):
    for _ in range(8):
        w = build(V)
        plain = run(w, (0, 1, 2, 3))
        # distance between the two labelled families of vectors
        d2 = sum(np.linalg.norm(run(w, (0, 1, 2, 3), h) - read_copies(w, plain, h)) ** 2 for h in hist)
        single = np.sqrt(1 - np.sqrt(1 - V**2))                # defect of one seal, exact
        worst = max(worst, np.sqrt(d2) - 4 * single)
        sample = (V, np.sqrt(d2), 4 * single)
check("imperfect seals: the total defect is at most the sum of the four separate defects",
      worst < 1e-9, f"e.g. V = {sample[0]}: {sample[1]:.3f} <= {sample[2]:.3f}")

# ---------------------------------------------------------------- Part B
print("B. Losing the ability to interfere does not by itself make a fact")
X, Z, I = np.array([[0, 1], [1, 0]]), np.diag([1, -1]), np.eye(2)
bell = np.array([1, 0, 0, 1]) / np.sqrt(2)                       # one half is lost for good
rho = bell.reshape(2, 2) @ bell.reshape(2, 2).T
proj = lambda s, k: (I + (-1) ** k * s) / 2
seal = lambda s, r: sum(proj(s, k) @ r @ proj(s, k) for k in (0, 1))
check("'which z' passes the test: sealing it changes nothing here", tnorm(rho - seal(Z, rho)) < 1e-12)
check("'which x' passes it too, on the same particle", tnorm(rho - seal(X, rho)) < 1e-12)
clash = max(np.linalg.norm(np.kron(proj(Z, j) @ proj(X, k) - proj(X, k) @ proj(Z, j), I) @ bell)
            for j in (0, 1) for k in (0, 1))
check("yet the two do not fit together: the order matters", clash > 0.4, f"defect {clash:.3f}")

# ---------------------------------------------------------------- Part C
print("C. Fröhlich's criterion in finite dimensions = eigenspaces of the reachable state")


def tilt(p0, V):
    """Angle in degrees between the recorded alternatives and the eigenbasis (exact formula)."""
    return np.degrees(0.5 * np.arctan2(2 * V * np.sqrt(p0 * (1 - p0)), abs(2 * p0 - 1)))


def tilt_numeric(p0, V):
    r = np.array([[p0, V * np.sqrt(p0 * (1 - p0))], [V * np.sqrt(p0 * (1 - p0)), 1 - p0]])
    vec = abs(np.linalg.eigh(r)[1][:, 1])
    return np.degrees(np.arctan2(min(vec), max(vec)))


for p0, V in ((0.6, 1e-6), (0.5 + 1e-3, 1e-2), (0.5, 1e-6), (0.5, 1e-30)):
    print(f"      p0 = {p0:<6g} remaining visibility {V:.0e}: facts are tilted by {tilt(p0, V):.4f} deg")
check("the formula agrees with direct diagonalization",
      max(abs(tilt(q, u) - tilt_numeric(q, u)) for q in (0.5, 0.501, 0.7) for u in (0.01, 0.3)) < 1e-6)
check("at exactly equal odds any leftover visibility turns the facts into 45-degree superpositions",
      abs(tilt(0.5, 1e-30) - 45) < 1e-9)
check("away from equal odds the criterion works", tilt(0.6, 1e-6) < 1e-3)

# ---------------------------------------------------------------- Part D
print("D. Separate copies: two leave an ambiguity, three remove it")


def joint_dim(nz, nx, m):
    """States of m qubits in which z is copied on the first nz and x on the first nx."""
    rows = []
    for s, c in ((Z, nz), (X, nx)):
        for i in range(c - 1):
            ops = [I] * m
            ops[i] = ops[i + 1] = s
            full = np.eye(1)
            for o in ops:
                full = np.kron(full, o)
            rows.append(full - np.eye(2**m))
    return null_space(np.vstack(rows)).shape[1]


dims = {(2, 2): joint_dim(2, 2, 2), (3, 2): joint_dim(3, 2, 3), (3, 3): joint_dim(3, 3, 3)}
check("two copies each: a state exists in which both z and x are copied (the Bell state)",
      dims[2, 2] == 1)
check("three copies of one and two of the other: no such state exists",
      dims[3, 2] == 0 and dims[3, 3] == 0)

# ---------------------------------------------------------------- Part E
print("E. Local Friendliness: one friend, two settings on each side")
# If the friend's result c is a fact: setting x=1 reports a=c; for x=2, p(a,b|c,y) is no-signalling.
idx = {k: i for i, k in enumerate(itertools.product((0, 1), repeat=4))}      # (c, a, b, y) for x=2
A_eq, b_eq = [], []
for y in (0, 1):
    A_eq.append([1.0 if k[3] == y else 0.0 for k in idx])
    b_eq.append(1.0)
for c, a in itertools.product((0, 1), repeat=2):                             # a, c independent of y
    A_eq.append([(1.0 if k[3] == 0 else -1.0) if k[:2] == (c, a) else 0.0 for k in idx])
    b_eq.append(0.0)
sg = lambda *b: (-1) ** sum(b)
cost = [-(sg(c, b) + (1 if y == 0 else -1) * sg(a, b)) for c, a, b, y in idx]
lf = -linprog(cost, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1)).fun
check("if the friend's result is a fact, CHSH <= 2 (linear programme)", abs(lf - 2) < 1e-9, f"{lf:.6f}")


def friend(V, size):
    """Friend = `size` memory qubits; the escaped part keeps overlap V. Best CHSH value."""
    m = 2 + size + 1                                                       # A, B, memory, escaped
    v = np.zeros(2**m)
    bits0, bits1 = [0] * (m - 1), [1] * (m - 1)
    for bits, esc in ((bits0, [1, 0]), (bits1, [V, np.sqrt(1 - V**2)])):
        for q in (0, 1):
            v[int("".join(map(str, bits + [q])), 2)] += esc[q] / np.sqrt(2)
    # setting 1: read the friend; setting 2: undo the memory, then measure x on A
    for k in range(size):                                                  # undo by CNOTs from A
        t = v.reshape([2] * m).copy()
        t[1] = np.flip(t[1], axis=1 + k)
        v = t.reshape(-1)
    r = v.reshape(4, -1)
    r = r @ r.T
    T = np.array([[np.trace(r @ np.kron(s, u)).real for u in (Z, X)] for s in (Z, X)])
    return np.linalg.norm(T[0] + T[1]) + np.linalg.norm(T[0] - T[1])


err = max(abs(friend(V, k) - 2 * np.sqrt(1 + V**2)) for V in (0, 0.1, 0.5, 0.9, 1) for k in (1, 3, 6))
check("quantum value is 2 sqrt(1+V^2), whatever the size of the friend", err < 1e-9, f"{err:.1e}")
for N in (0, 1, 2, 4.6, 10):
    print(f"      friend leaks N = {N:>4} distinguishing quanta: V = {np.exp(-N / 2):.3f}, "
          f"CHSH = {2 * np.sqrt(1 + np.exp(-N)):.4f}")

# ---------------------------------------------------------------- Part F
print("F. What is left inside the light cone after a brief pulse (field rate at the source)")
k = np.linspace(0, 12, 600001)


def left(d, mass, t):
    w = np.sqrt(k**2 + mass**2)
    f = lambda s: trapezoid(k ** (d - 1) * np.exp(-k**2 / 2) * np.cos(w * s), k)
    return abs(f(t)) / f(0)


times = np.linspace(25, 35, 41)
tail = {d: max(left(d, 0, t) for t in times) for d in (1, 2, 3, 4, 5, 6)}
heavy = max(left(3, 1.0, t) for t in times)
print("      massless: " + ", ".join(f"d={d}: {v:.1e}" for d, v in tail.items())
      + f";  massive d=3: {heavy:.1e}")
check("massless waves leave nothing behind in odd d, and a tail in even d",
      max(tail[1], tail[3], tail[5]) < 1e-9 and min(tail[2], tail[4], tail[6]) > 1e-10
      and tail[2] > 1e4 * tail[3])
check("a massive field in d = 3 always leaves a remnant", heavy > 1e-3)

# ---------------------------------------------------------------- Part G
print("G. A photon leaving today in a flat matter universe with no Lambda")
sigT, ne, ct0 = 6.652e-29, 0.25, 2.99792458e8 * (2 / 3) / (67.4e3 / 3.0857e22)
p = 1 - np.exp(-sigT * ne * ct0)                                           # density ~ 1/t^2
check("it is ever scattered again with probability below 1%", p < 0.01, f"{p:.4f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
