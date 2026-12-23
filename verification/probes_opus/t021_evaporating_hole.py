"""Seq 21: what an evaporating black hole does to facts whose record fell in.

A. When is such a fact settled? Copied records against scrambled records.
B. Fact or undo: an inside record and an outside undoing exclude each other.
C. Four premises that cannot all be exact once a hole evaporates completely.
D. The price of sealing (axiom C) while the horizon shrinks.
E. How long can an inside record be compared with an outside undoing?
F. The gluing theorem with errors, and how small the errors can be.

Run:  python -B -X utf8 -W error verification/probes_opus/t021_evaporating_hole.py
"""
import math
import numpy as np

rng = np.random.default_rng(21)
passed = total = 0


def check(name, ok, info=""):
    global passed, total
    total += 1
    passed += bool(ok)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ""))


def columns(dim, k):
    """k random orthonormal vectors."""
    z = rng.normal(size=(dim, k)) + 1j * rng.normal(size=(dim, k))
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def visibility(m0, m1):
    """Best restorable visibility. Rows of m: the lost part, columns: the rest."""
    if m0.shape[1] > m0.shape[0]:              # same singular values, smaller matrix
        m0, m1 = (np.linalg.qr(m.conj().T, mode="r").conj().T for m in (m0, m1))
    return np.linalg.svd(m0.conj().T @ m1, compute_uv=False).sum()


def knows(m0, m1):
    """How well the rows alone tell the two outcomes apart (trace distance)."""
    r = np.linalg.qr(np.hstack([m0, m1]), mode="r")
    sign = np.repeat([1, -1], [m0.shape[1], m1.shape[1]])
    return abs(np.linalg.eigvalsh((r * sign) @ r.conj().T)).sum() / 2


def entropy(state, keep):
    """Entropy in bits of the qubits in keep, for a pure state of n qubits."""
    n = int(round(math.log2(state.size)))
    keep = list(keep)
    rest = [i for i in range(n) if i not in keep]
    m = state.reshape([2] * n).transpose(keep + rest).reshape(2 ** len(keep), -1)
    p = np.linalg.svd(m, compute_uv=False) ** 2
    p = p[p > 1e-14]
    return float(-(p * np.log2(p)).sum())


# --------------------------------------------------------------------------
print("A. When is a fact settled whose only record fell in?")
n = 12
pair = columns(2 ** n, 2)
scrambled = {k: visibility(pair[:, 0].reshape(2 ** k, -1), pair[:, 1].reshape(2 ** k, -1))
             for k in range(n + 1)}
both = {k: scrambled[k] ** 2 + knows(pair[:, 0].reshape(2 ** k, -1),
                                     pair[:, 1].reshape(2 ** k, -1)) ** 2 for k in range(n + 1)}
copies = np.zeros((2 ** n, 2))
copies[0, 0] = copies[-1, 1] = 1
copied = {k: visibility(copies[:, 0].reshape(2 ** k, -1), copies[:, 1].reshape(2 ** k, -1))
          for k in range(n + 1)}
print("     qubits out of reach, of 12 :", "  ".join(f"{k:5d}" for k in (0, 1, 3, 5, 6, 7, 9, 12)))
for label, v in (("scrambled record", scrambled), ("copied record", copied)):
    print(f"     {label:27s}:", "  ".join(f"{v[k]:5.3f}" for k in (0, 1, 3, 5, 6, 7, 9, 12)))
check("one lost copy settles an ordinary, copied record", copied[0] > 1 - 1e-12 and copied[1] < 1e-12)
check("a scrambled record can be undone while a quarter is missing", scrambled[3] > 0.98,
      f"{scrambled[3]:.3f}")
check("it is settled once three quarters are gone", scrambled[9] < 0.15, f"{scrambled[9]:.3f}")
m0, m1 = rng.normal(size=(2, 20, 3))
check("control: distinguishability agrees with its definition",
      abs(knows(m0, m1) - abs(np.linalg.eigvalsh(m0 @ m0.T - m1 @ m1.T)).sum() / 2) < 1e-9)
check("visibility squared + distinguishability squared never exceeds 1",
      max(both.values()) <= 1 + 1e-9, f"largest {max(both.values()):.6f}")
steps = (-3, -2, -1, 0, 1, 2, 3)
around = {}
for m in (8, 12, 16):
    acc = []
    for _ in range(12):
        q = columns(2 ** m, 2)
        acc.append([visibility(q[:, 0].reshape(2 ** (m // 2 + j), -1), q[:, 1].reshape(2 ** (m // 2 + j), -1))
                    for j in steps])
    around[m] = np.mean(acc, axis=0)
print("     lost qubits, counted from half    :", "  ".join(f"{j:+5d}" for j in steps))
for m, v in around.items():
    print(f"     hole of {m:2d} qubits                 :", "  ".join(f"{a:5.3f}" for a in v))
check("the switch sits at one half and takes a few qubits, whatever the size",
      max(np.ptp([around[m] for m in around], axis=0)) < 0.03
      and around[16][0] > 0.98 and around[16][-1] < 0.12)

# An old hole: b qubits, maximally entangled with early radiation that is out of reach.
b = 6
U = columns(2 ** (b + 1), 2 ** (b + 1))
old = [U[:, i * 2 ** b:(i + 1) * 2 ** b] / 2 ** (b / 2) for i in (0, 1)]
late = {}
for j in range(b + 2):
    m = [x.reshape(2 ** j, 2 ** (b + 1 - j), 2 ** b).transpose(0, 2, 1).reshape(2 ** (j + b), -1)
         for x in old]
    late[j] = visibility(*m)
print("     old hole, early radiation lost, and late qubits lost 0,1,2,3,4 :",
      "  ".join(f"{late[j]:5.3f}" for j in range(5)))
check("with an old hole, a few lost late quanta settle it", late[0] > 1 - 1e-9 and late[4] < 0.15,
      f"{late[0]:.3f} -> {late[4]:.3f}")

# Undoing after the end costs no more steps than the evaporation took.
q = 8
state = np.zeros((2, 2 ** q), complex)
state[0, 0] = state[1, 2 ** (q - 1)] = 1 / math.sqrt(2)
gates = [(int(rng.integers(q - 1)), columns(4, 4)) for _ in range(200)]


def act(psi, site, g):
    t = psi.reshape(2, 2 ** site, 4, -1)
    return np.einsum("ab,xybz->xyaz", g, t).reshape(2, -1)


out = state
for site, g in gates:
    out = act(out, site, g)
half = visibility(out[0].reshape(2 ** 6, -1) * math.sqrt(2), out[1].reshape(2 ** 6, -1) * math.sqrt(2))
for site, g in reversed(gates):
    out = act(out, site, g.conj().T)
check("200 random gates hide the record; the same 200 in reverse bring it back",
      half < 0.3 and abs(np.vdot(state, out)) > 1 - 1e-9, f"{half:.2f} with 6 of 8 lost, then 1")

# --------------------------------------------------------------------------
print("\nB. Fact or undo")
I2, X, Z = np.eye(2), np.array([[0, 1], [1, 0]]), np.diag([1, -1])


def kron(*a):
    r = np.eye(1)
    for x in a:
        r = np.kron(r, x)
    return r


angles = np.linspace(0, math.pi / 2, 19)
separate = max(np.linalg.eigvalsh(math.cos(t) * kron(Z, Z, I2) + math.sin(t) * kron(X, I2, X))[-1]
               for t in angles)
shared = max(np.linalg.eigvalsh(math.cos(t) * kron(Z, Z) + math.sin(t) * kron(X, X))[-1]
             for t in angles)
check("independent inside and outside: record^2 + undoing^2 is at most 1", abs(separate - 1) < 1e-9,
      f"{separate ** 2:.3f}")
check("if outside is the same system in disguise, both reach 1", abs(shared ** 2 - 2) < 1e-9,
      f"sum {shared ** 2:.3f}")
b = 5
U = columns(2 ** (b + 1), 2 ** (b + 1))
old = [U[:, i * 2 ** b:(i + 1) * 2 ** b] / 2 ** (b / 2) for i in (0, 1)]
rows = []
for k in range(b + 2):
    m = [x.reshape(2 ** k, 2 ** (b + 1 - k), 2 ** b).transpose(1, 0, 2).reshape(2 ** (b + 1 - k), -1)
         for x in old]
    rows.append((k, visibility(*m), knows(*m)))
print("     late quanta collected      :", "  ".join(f"{r[0]:5d}" for r in rows))
print("     undoing, outside           :", "  ".join(f"{r[1]:5.3f}" for r in rows))
print("     record left in the hole    :", "  ".join(f"{r[2]:5.3f}" for r in rows))
check("as the undoing becomes possible, the record left in the hole fades",
      all(r[1] ** 2 + r[2] ** 2 <= 1 + 1e-9 for r in rows)
      and rows[0][2] > 1 - 1e-9 and rows[0][1] < 1e-6 and rows[-1][1] > 1 - 1e-9 and rows[-1][2] < 1e-9)

# --------------------------------------------------------------------------
print("\nC. Four premises that cannot all be exact")
n = 10
bell = np.zeros(4)
bell[0] = bell[3] = 1 / math.sqrt(2)
pairs = bell
for _ in range(n // 2 - 1):
    pairs = np.kron(pairs, bell)
order = [0, 2, 4, 6, 8, 1, 3, 5, 7, 9]
unscrambled = pairs.reshape([2] * n).transpose(order).reshape(-1)
ghz = np.zeros(2 ** n)
ghz[0] = ghz[-1] = 1 / math.sqrt(2)
for name, psi in (("scrambling", columns(2 ** n, 1)[:, 0]), ("no scrambling", unscrambled),
                  ("one bit copied everywhere", ghz)):
    S = [entropy(psi, range(k)) if 0 < k < n else 0.0 for k in range(n + 1)]
    single = [entropy(psi, [k]) for k in range(n)]
    ties = [single[k] + S[k] - S[k + 1] for k in range(n)]
    print(f"     {name:26s} S(radiation):", " ".join(f"{x:4.2f}" for x in S))
    check(f"{name}: S(radiation) <= room left in the hole, and <= the sum over quanta",
          all(S[k] <= n - k + 1e-9 and S[k] <= sum(single[:k]) + 1e-9 for k in range(n + 1)))
    check(f"{name}: ties to earlier radiation use up half of what smooth pairs need",
          abs(sum(ties) - sum(single)) < 1e-9,
          f"{sum(ties):.3f} of {2 * sum(single):.3f} bits")
worst = 0
for _ in range(300):
    psi = columns(2 ** 6, 1)[:, 0]            # b, partner, two of radiation, two others
    sb = entropy(psi, [0])
    worst = max(worst, sb + entropy(psi, [1]) - entropy(psi, [0, 1])
                + sb + entropy(psi, [2, 3]) - entropy(psi, [0, 2, 3]) - 2 * sb)
check("control: ties to a partner and to radiation share one budget, 2 S(b)", worst < 1e-9,
      f"closest {worst:.3f}")

page = 1.4847                                  # radiation entropy per unit of hole entropy (Page 2013)
turn = page / (1 + page)
check("from 1.4847 alone: turnover at 59.75% of the entropy and 53.81% of the lifetime",
      abs(turn - 0.5975) < 1e-4 and abs(1 - turn ** 1.5 - 0.5381) < 1e-4,
      f"{turn:.4f}, {1 - turn ** 1.5:.4f}")

# --------------------------------------------------------------------------
print("\nD. The price of sealing while the horizon shrinks")
x = np.linspace(0.01, 30, 3000)[:, None]
g = np.linspace(0.001, 1, 200)[None, :]
nb = g / np.expm1(x)
nf = g / (np.exp(x) + 1)
sb = (1 + nb) * np.log1p(nb) - nb * np.log(nb)
sf = -(1 - nf) * np.log1p(-nf) - nf * np.log(nf)
# Reason: a mode with n quanta looks thermal with x' >= x, and then s = x' n + ln(1+n) >= x n.
colder_b, colder_f = np.log1p(1 / nb), np.log(1 / nf - 1)
check("control: scattering only makes a mode look colder; without it, x' = x",
      min((colder_b - x).min(), (colder_f - x).min()) > -1e-9
      and max(abs(colder_b - x)[:, -1].max(), abs(colder_f - x)[:, -1].max()) < 1e-9
      and abs(colder_b * nb + np.log1p(nb) - sb).max() < 1e-9)
check("bosons: every outgoing mode carries at least the entropy the horizon loses",
      (sb - x * nb).min() >= 0, f"smallest ratio {(sb / (x * nb)).min():.4f}")
check("fermions: the same", (sf - x * nf).min() >= -1e-15, f"smallest ratio {(sf / (x * nf)).min():.4f}")


def ratio(power):
    y = np.linspace(1e-4, 60, 400001)
    m = 1 / np.expm1(y)
    s = (1 + m) * np.log1p(m) - m * np.log(m)
    return (s * y ** power).sum() / (y * m * y ** power).sum()


check("control: 2 in one space dimension and 4/3 in three, without scattering",
      abs(ratio(0) - 2) < 1e-3 and abs(ratio(2) - 4 / 3) < 1e-3, f"{ratio(0):.4f}, {ratio(2):.4f}")
left = np.linspace(1, 0, 2001)
local = page * (1 - left)
fine = np.minimum(local, left)
sum_local, sum_fine = left + local, left + fine
check("counted mode by mode, hole + radiation entropy never falls", np.diff(sum_local).min() > 0,
      f"1 -> {sum_local[-1]:.4f}")
top = int(sum_fine.argmax())
check("counted for the whole radiation, it falls after the turnover",
      np.diff(sum_fine)[top + 1:].max() < 0 and abs(left[top] - turn) < 1e-3 and sum_fine[-1] < 1e-12,
      f"1 -> {sum_fine[top]:.3f} -> 0, slope {(sum_fine[top + 2] - sum_fine[top + 3]) / (left[top + 2] - left[top + 3]):.2f}")

# --------------------------------------------------------------------------
print("\nE. How long can the inside record still be compared?")


def hits_centre(log_tau):
    """Free fall from far away, r_s = c = 1. The sender emits a light ray
    outward a proper time tau after crossing. When does the ray hit r = 0?"""
    tau = math.exp(log_tau)
    if tau < 1e-6:                             # 1 - sqrt(r) = tau/2 + O(tau^2)
        gap = tau / 2 + tau * tau / 4
    else:
        gap = 1 - (1 - 1.5 * tau) ** (1 / 3)
    u = 1 - gap
    return tau - u * u - 2 * u - 2 * math.log(gap)


def last_call(delay):
    """Latest log(tau) at which a ray still meets someone who falls in `delay` later."""
    lo, hi = -400.0, math.log(2 / 3) - 1e-12
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if hits_centre(mid) > delay + 2 / 3 else (lo, mid)
    return lo


def ray(tau):
    """The same arrival time by stepping the ray inward."""
    r, t = (1 - 1.5 * tau) ** (2 / 3), tau
    while r > 1e-9:
        h = 1e-3 * min(r, 1 / math.sqrt(r) - 1 + 1e-9) / (1 / math.sqrt(r) - 1)
        mid = r - h / 2 * (1 / math.sqrt(r) - 1)
        r, t = r - h * (1 / math.sqrt(mid) - 1), t + h
    return t


check("control: the formula for the ray agrees with stepping it", abs(ray(0.1) - hits_centre(math.log(0.1))) < 1e-3,
      f"{ray(0.1):.4f}, {hits_centre(math.log(0.1)):.4f}")
const = 2 * math.exp(-11 / 6)
gaps = [last_call(D) + D / 2 - math.log(const) for D in (10, 40, 200)]
check("time left to send: 0.320 r_s exp(-delay / 2 r_s)", all(abs(e) < 2e-2 for e in gaps[:1])
      and all(abs(e) < 1e-6 for e in gaps[1:]), ", ".join(f"{e:.1e}" for e in gaps))

G, C, HB, MSUN, YEAR = 6.6743e-11, 2.99792458e8, 1.054571817e-34, 1.98847e30, 3.15576e7


def window(M, m):
    """Longest delay after which one bit, sent with energy m c^2, still arrives."""
    rs = 2 * G * M / C ** 2
    # price of one bit: E tau >= hbar ln2 / 2 pi, and tau = const * rs/c * exp(-delay/2)
    return 2 * rs / C * math.log(2 * math.pi * m * C * rs * const / (HB * math.log(2)))


def entropy_bh(M):
    return 4 * math.pi * G * M * M / (HB * C)


for name, M in (("10 suns", 10 * MSUN), ("Sagittarius A*", 4.3e6 * MSUN)):
    rs = 2 * G * M / C ** 2
    S = entropy_bh(M)
    print(f"     {name:15s} S = {S:.1e}: window {window(M, M):.3g} s with all the energy of the hole, "
          f"{window(M, 70):.3g} s for 70 kg; earliest return ~ {2 * rs / C * math.log(S):.3g} s")
M = 10 * MSUN
rs = 2 * G * M / C ** 2
S = entropy_bh(M)
shortfall = (2 * rs / C * math.log(S) - window(M, M)) / (rs / C)
check("the window closes just before the earliest return, for every mass",
      abs(shortfall - 2 * math.log(math.log(2) / const)) < 1e-6 and shortfall > 0,
      f"by {shortfall:.2f} r_s/c")
check("control: 2 pi M c r_s / hbar is the entropy of the hole", abs(2 * math.pi * M * C * rs / HB / S - 1) < 1e-12)
life = 5120 * math.pi * G ** 2 * MSUN ** 3 / (HB * C ** 4)
steps = 2 * MSUN * C ** 2 * life / (math.pi * HB)
check("steps a solar-mass computer can take during the evaporation: about 65 S^2",
      abs(steps / entropy_bh(MSUN) ** 2 - 640 / math.pi ** 2) < 1e-6,
      f"{steps:.1e}; lifetime {life / YEAR:.1e} years")

# --------------------------------------------------------------------------
print("\nF. Gluing with errors")


def norm(m):
    return np.linalg.norm(m, 2)


def nudge(dim, size):
    h = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
    h = h + h.conj().T
    w, v = np.linalg.eigh(h)
    return (v * np.exp(1j * size * w / abs(w).max())) @ v.conj().T


m = 3                                          # three facts, each with a test qubit and a copy qubit
dim = 4 ** m
omega = np.eye(1)[0]
for _ in range(m):
    amp = rng.normal(size=2)
    pair = np.zeros(4)
    pair[0], pair[3] = amp / np.linalg.norm(amp)
    omega = np.kron(omega, pair)
P = [np.diag([1.0, 0.0]), np.diag([0.0, 1.0])]


def on(op, site):
    return kron(np.eye(2 ** site), op, np.eye(2 ** (2 * m - site - 1)))


ok_glue = ok_two = ok_idle = True
same_seen = []
tight = 0
size_of_error = []
for trial in range(60):
    size = 10 ** rng.uniform(-4, -0.5)
    F = [[on(P[j], 2 * i) for j in (0, 1)] for i in range(m)]
    Cc = []
    for i in range(m):
        w = nudge(dim, size)
        Cc.append([w @ on(P[j], 2 * i + 1) @ w.conj().T for j in (0, 1)])
    com = lambda a, c: norm(a @ c - c @ a)
    s = max(np.linalg.norm((F[i][j] - Cc[i][j]) @ omega) for i in range(m) for j in (0, 1))
    d = max(com(a, Cc[i][j]) for i in range(m) for i2 in range(i + 1, m) for j in (0, 1)
            for k in (0, 1) for a in (F[i2][k], Cc[i2][k]))
    h1, h2 = [int(v) for v in rng.integers(2, size=m)], [int(v) for v in rng.integers(2, size=m)]
    h2[1] = 1 - h1[1]
    h2[0] = h1[0]
    t = [omega, omega]
    c = omega
    for i in range(m):
        t = [F[i][h1[i]] @ t[0], F[i][h2[i]] @ t[1]]
        c = Cc[i][h1[i]] @ c
    cost = m * s + m * (m - 1) * d
    off = np.linalg.norm(t[0] - c)
    ok_glue &= off <= cost + 1e-12
    tight = max(tight, off / cost)
    size_of_error.append((size, off))
    Xop = nudge(dim, 3.0)                      # something done later that tries to undo fact 1
    slack = com(Xop, Cc[1][h2[1]])
    seen = abs(np.vdot(t[0], Xop @ t[1]))
    # the histories differ in fact 1, and possibly also in fact 2: deep = 1
    ok_idle &= abs(np.vdot(t[0], t[1])) <= 2 * (cost + d) + 1e-12
    same_seen.append(np.vdot(t[0], t[0]).real / (2 * (cost + d)))
    ok_two &= seen <= 2 * (cost + d) + slack + 1e-12
check("tests agree with copies up to n s + n(n-1) d", ok_glue, f"60 cases, up to {tight:.2f} of the bound")
small = [e for a, e in size_of_error if a < 1e-3]
large = [e for a, e in size_of_error if a > 1e-1]
check("control: the errors really vary", max(small) < min(large), f"{min(small):.1e} to {max(large):.1e}")
check("interference between two histories stays below the bound too", ok_two)
check("if nothing is done later, the overlap stays within the errors alone",
      ok_idle and max(same_seen) > 10, f"control: the same history twice exceeds that {max(same_seen):.0f}-fold")
# a later operation that does undo the fact must fail to commute with the copy
cnot = kron(P[0], I2) + kron(P[1], X)
start = np.kron(np.array([1, 1]) / math.sqrt(2), [1, 0])
fact = cnot @ start
undo = cnot @ kron(X, I2) @ cnot
vis = 2 * abs(np.vdot(kron(P[0], I2) @ fact, undo @ kron(P[1], I2) @ fact))
touch = norm(undo @ kron(I2, P[1]) - kron(I2, P[1]) @ undo)
check("an operation that restores all interference disturbs the copy", vis > 1 - 1e-9 and touch > 0.99,
      f"visibility {vis:.2f}, disturbance {touch:.2f}")

for d_, K in ((32, 128), (32, 512), (32, 2048), (128, 4096)):
    v = rng.normal(size=(K, d_)) + 1j * rng.normal(size=(K, d_))
    v /= np.linalg.norm(v, axis=1)[:, None]
    o = abs(v @ v.conj().T) ** 2
    rms = math.sqrt((o.sum() - K) / (K * (K - 1)))
    least = math.sqrt((K - d_) / (d_ * (K - 1)))      # Welch: no set of records does better
    check(f"{K} records in {d_} states: typical overlap 1/sqrt(states), close to the least possible",
          least <= rms and abs(rms * math.sqrt(d_) - 1) < 0.01
          and abs(least / rms - math.sqrt(1 - d_ / K)) < 0.01, f"{rms:.4f}, least possible {least:.4f}")
facts, allowed = 1e6, 0.01
need = 2 * math.log(facts ** 2 / allowed)
print(f"     a million facts, 1% error: enough if the hole keeps S > {need:.0f}, "
      f"about {math.sqrt(need / 4 / math.pi):.1f} Planck masses")
check("control: errors of size exp(-S/2) then stay below 1%",
      facts * (facts - 1) * math.exp(-need / 2) + facts * math.exp(-need / 2) <= allowed * (1 + 1e-9))

print(f"\n{passed}/{total} checks passed")
raise SystemExit(passed != total)
