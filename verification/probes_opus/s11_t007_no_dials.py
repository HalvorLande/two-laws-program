"""Sprint 11, turn 7 (Opus). "No number without a ground", tested.

The candidate and its four conditions were written down first, in
s11_t007_no_dials_written_first.md. Run:
    python -B -X utf8 -W error verification/probes_opus/s11_t007_no_dials.py
"""
import hashlib
import itertools
import math
import pathlib
import sys

import numpy as np
from scipy.linalg import expm
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

RNG = np.random.default_rng(7)
FAILED = []
COUNT = 0


def check(name, ok, text=""):
    global COUNT
    COUNT += 1
    print(("PASS  " if ok else "FAIL  ") + name + ("  | " + text if text else ""))
    if not ok:
        FAILED.append(name)


HERE = pathlib.Path(__file__).resolve().parent
SHA = "8ba5419cb4e5a138104178b1379307fe894cf3494ab2843e0ef94e67d615afe7"
check("0. the text written first is unchanged",
      hashlib.sha256((HERE / "s11_t007_no_dials_written_first.md").read_bytes()).hexdigest() == SHA)

# ---------------------------------------------------------------- A. counting dials
print("\nA. How many numbers does an alikeness leave open, for two touching things?")


def unitary(q):
    a = RNG.normal(size=(q, q)) + 1j * RNG.normal(size=(q, q))
    u, r = np.linalg.qr(a)
    return u * (np.diag(r) / abs(np.diag(r)))


def orthogonal(q):
    return np.linalg.qr(RNG.normal(size=(q, q)))[0].astype(complex)


def symplectic(q):
    n = q // 2
    j = np.kron(np.array([[0, 1], [-1, 0]]), np.eye(n))
    a = RNG.normal(size=(q, q)) + 1j * RNG.normal(size=(q, q))
    a = a - a.conj().T
    return expm((a + j @ a.conj() @ j.T) / 2)      # keeps j


def spin(q):
    s = (q - 1) / 2
    m = np.arange(s, -s - 1, -1)
    up = np.diag(np.sqrt(s * (s + 1) - m[1:] * (m[1:] + 1)), 1)
    x, y, z = (up + up.T) / 2, (up - up.T) / 2j, np.diag(m)
    v = RNG.normal(size=3) * 2
    return expm(1j * (v[0] * x + v[1] * y + v[2] * z))


def open_numbers(make, q, places=2):
    """Real numbers in a rule that treats all ends alike, minus shift and unit.
    Hermitian operators that commute with two random turns and all swaps of ends."""
    d = q ** places
    rows = []
    eye = np.eye(d)
    acts = []
    for _ in range(2):
        g = make(q)
        big = g
        for _ in range(places - 1):
            big = np.kron(big, g)
        acts.append(big)
    idx = np.arange(d).reshape((q,) * places)
    for k in range(places - 1):
        acts.append(eye[np.swapaxes(idx, k, k + 1).ravel()].astype(complex))
    gram = np.zeros((d * d, d * d), complex)
    for a in acts:
        m = np.kron(a, eye) - np.kron(eye, a.T)
        gram += m.conj().T @ m
    return int((np.linalg.eigvalsh(gram) < 1e-8).sum()) - 2


table = {
    "all turns U(2)": open_numbers(unitary, 2), "all turns U(3)": open_numbers(unitary, 3),
    "all turns U(4)": open_numbers(unitary, 4), "real turns O(3)": open_numbers(orthogonal, 3),
    "real turns O(4)": open_numbers(orthogonal, 4), "Sp(4)": open_numbers(symplectic, 4),
    "spin 1": open_numbers(spin, 3), "spin 3/2": open_numbers(spin, 4),
}
for k, v in table.items():
    print(f"   {k:16s} {v} dial(s)")
check("A1. with all turns, two things have no dial (q = 2, 3, 4)",
      all(table[f"all turns U({q})"] == 0 for q in (2, 3, 4)))
check("A2. with fewer turns one or more dials stay",
      table["real turns O(3)"] == table["Sp(4)"] == table["spin 1"] == 1 and table["spin 3/2"] == 2)
three = open_numbers(unitary, 3, places=3)
check("A3. if THREE things may touch at once, a dial is back even with all turns", three == 1,
      f"{three} dial, q = 3")


def close(gens):
    """Finite group up to phases."""
    def key(g):
        k = np.argmax(abs(g.ravel()) > 1e-6)
        h = g * abs(g.ravel()[k]) / g.ravel()[k]
        return tuple(np.round(np.concatenate([h.real.ravel(), h.imag.ravel()]) + 0.0, 5) + 0.0)
    seen = {}
    todo = [np.eye(len(gens[0]), dtype=complex)]
    seen[key(todo[0])] = todo[0]
    while todo:
        g = todo.pop()
        for s in gens:
            h = s @ g
            k = key(h)
            if k not in seen:
                seen[k] = h
                todo.append(h)
    return list(seen.values())


w = np.exp(2j * np.pi / 3)
fourier = np.array([[w ** (i * j) for j in range(3)] for i in range(3)]) / math.sqrt(3)
clifford3 = close([fourier, np.diag([1, 1, w]), np.roll(np.eye(3), 1, 0).astype(complex)])
sx, sz = np.array([[0, 1], [1, 0]], complex), np.diag([1, -1]).astype(complex)
sy = 1j * sx @ sz
tetra = close([1j * sx, 1j * sz, (np.eye(2) + 1j * (sx + sy + sz)) / 2])
m3 = np.mean([abs(np.trace(g)) ** 4 for g in clifford3])
m2 = np.mean([abs(np.trace(g)) ** 4 for g in tetra])
check("A4. a finite set of turns can do it too (mean of |trace|^4 is 2)",
      abs(m3 - 2) < 1e-9 and abs(m2 - 2) < 1e-9,
      f"{len(tetra)} turns for q = 2, {len(clifford3)} for q = 3, up to phases")

# ---------------------------------------------------------------- B. the chain
print("\nB. A chain with no dial: neighbours only ask 'are we a pair?' Rule -sum(q P).")


def chain_gap(q):
    lam = math.acosh(q / 2)
    x = math.exp(-lam)
    return 2 * math.sinh(lam) * math.prod(((1 - x ** n) / (1 + x ** n)) ** 2 for n in range(1, 400))


def chain_length(q):
    x = math.exp(-math.acosh(q / 2))
    p = math.prod(((1 + x ** (4 * n)) / (1 + x ** (4 * n - 2))) ** 2 for n in range(1, 400))
    return -1 / (2 * math.log(2 * math.sqrt(x) * p))


def lowest(q, length, up):
    """Lowest value with `up` arrows, in the two-way picture that has the same spectrum."""
    big = math.exp(math.acosh(q / 2))
    states = [s for s in range(1 << length) if bin(s).count("1") == up]
    where = {s: i for i, s in enumerate(states)}
    r, c, v = [], [], []
    for s, i in where.items():
        diag = 0.0
        for k in range(length - 1):
            a, b = s >> k & 1, s >> (k + 1) & 1
            if a != b:
                diag -= big if a else 1 / big
                r.append(where[s ^ (3 << k)]); c.append(i); v.append(1.0)
        r.append(i); c.append(i); v.append(diag)
    h = csr_matrix((v, (r, c)), shape=(len(states),) * 2)
    return eigsh(h, k=1, which="SA", return_eigenvectors=False, v0=np.ones(len(states)))[0]


check("B1. the closed form gives the published gap of the chain with three ways",
      abs(chain_gap(3) - 0.1731788) < 1e-6, f"{chain_gap(3):.7f}, published 0.1731788")
sizes = [10, 12, 14, 16]
gaps = [lowest(10, n, n // 2 - 1) - lowest(10, n, n // 2) for n in sizes]


def drawn_out(n3, g3):
    """gap = D + c / (n + a)^2, two loose ends that run free in a box. Three sizes give D exactly."""
    lo, hi = 0.0, min(g3) - 1e-9
    bend = lambda d: np.diff([1 / math.sqrt(g - d) for g in g3], 2)[0]
    grid = np.linspace(lo, hi, 4001)
    s = [bend(d) for d in grid]
    k = next(i for i in range(len(grid) - 1) if s[i] * s[i + 1] <= 0)
    lo, hi = grid[k], grid[k + 1]
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bend(mid) * bend(lo) > 0 else (lo, mid)
    return (lo + hi) / 2


fits = [drawn_out(sizes[i:i + 3], gaps[i:i + 3]) for i in (0, 1)]
print("   gaps:", ", ".join(f"{n} places {g:.3f}" for n, g in zip(sizes, gaps)), "| drawn out:",
      ", ".join(f"{f:.3f}" for f in fits))
check("B2. small chains with ten ways, drawn out to a long chain, agree with it",
      abs(fits[1] / chain_gap(10) - 1) < 0.01, f"{fits[1]:.3f} against {chain_gap(10):.3f}")


def itebd_length(q, chi, steps):
    """Endless chain, two-way picture. Decay exp(-r/length) / r^p of the turned arrows, read at r = 8, 10, 12.
    Returns 1/length with p as read off there, and with p = 2. The power still rises with r at this reach."""
    h = np.zeros((4, 4))
    h[1, 1] = h[2, 2] = -q / 2
    h[1, 2] = h[2, 1] = 1.0
    g = [np.zeros((1, 2, 1)), np.zeros((1, 2, 1))]
    g[0][0, 0, 0] = g[1][0, 1, 0] = 1.0
    lam = [np.ones(1), np.ones(1)]
    for dt, n in steps:
        u = expm(-dt * h).reshape(2, 2, 2, 2)
        for step in range(2 * n):
            a, b = step % 2, (step + 1) % 2
            lb, la = lam[b], lam[a]
            t = np.einsum("a,aib,b,bjc,c->aijc", lb, g[a], la, g[b], lb)
            t = np.einsum("ijkl,aklc->aijc", u, t)
            m, n2 = t.shape[0], t.shape[3]
            x, s, y = np.linalg.svd(t.reshape(2 * m, 2 * n2), full_matrices=False)
            k = max(1, min(chi, int((s > 1e-9 * s[0]).sum())))
            lam[a] = s[:k] / np.linalg.norm(s[:k])
            g[a] = x[:, :k].reshape(m, 2, k) / lb[:, None, None]
            g[b] = y[:k].reshape(k, 2, n2) / lb[None, None, :]
    m1 = np.einsum("a,aib->aib", lam[1], g[0])
    m2_ = np.einsum("a,aib->aib", lam[0], g[1])
    flip = np.array([[0, 1], [1, 0.0]])

    def right(left, m, op=None):
        n = m if op is None else np.einsum("ij,ajb->aib", op, m)
        return np.einsum("ab,aic,bid->cd", left, n, m, optimize=True)

    left = np.eye(m1.shape[0]) / m1.shape[0]
    end = np.eye(m1.shape[0])
    for _ in range(300):
        left = right(right(left, m1), m2_)
        left /= np.trace(left)
        for m in (m2_, m1):
            end = np.einsum("aic,cd,bid->ab", m, end, m, optimize=True)
        end /= np.trace(end)
    norm = np.sum(right(right(left, m1), m2_) * end) / np.sum(left * end)
    cur, c = right(right(left, m1, flip), m2_), []
    for _ in range(8):
        c.append(abs(np.sum(right(right(cur, m1, flip), m2_) * end)))
        cur = right(right(cur, m1), m2_) / norm
    slope = lambda r: math.log(c[r // 2 - 1] / c[r // 2]) / 2
    step = lambda r: math.log((r + 2) / r) / 2
    p = (slope(8) - slope(10)) / (step(8) - step(10))
    return slope(10) - p * step(10), slope(10) - 2 * step(10), p


plan = [(0.05, 60), (0.01, 150), (0.002, 300), (0.0005, 400)]
got = {q: itebd_length(q, 24, [(dt * 4 / q, n) for dt, n in plan]) for q in (6, 10)}
for q, (high, low, p) in got.items():
    print(f"   q = {q:2d}: endless-chain run, 1/length between {low:.3f} (power 2) and {high:.3f} (power {p:.2f}); "
          f"closed form {1 / chain_length(q):.3f}")
check("B3. the closed form for the length lies within what a run on an endless chain allows",
      all(low < 1 / chain_length(q) < high and high / low < 1.12 for q, (high, low, p) in got.items()))
lengths = {q: chain_length(q) for q in (3, 4, 5, 10, 100)}
print("   length in places:", ", ".join(f"q={q}: {v:.2f}" for q, v in lengths.items()))
check("B4. the largest finite length of this chain is about 21, at q = 3; more ways make it shorter",
      20.5 < lengths[3] < 21.5 and all(lengths[a] > lengths[b] for a, b in itertools.pairwise(lengths)))

# ---------------------------------------------------------------- C. long lengths
print("\nC. Long lengths out of a whole number: a tube N places around, two ways, plain exchange.")
RHO, SPEED = 0.1808, 1.6586          # stiffness and wave speed of the flat sheet, from memory


def tube(n):
    a = 2 * math.pi * RHO * n / SPEED
    return math.e / 8 * SPEED / (2 * math.pi * RHO) * math.exp(a) * (1 - 1 / (2 * a))


for n in (4, 8, 10, 12, 16, 20):
    print(f"   N = {n:2d}: about {tube(n):.3g} places")
first = next(n for n in range(2, 101, 2) if tube(n) >= 1000)
check("C1. the formula is within a quarter of the published 7.1 at N = 4", abs(tube(4) / 7.1 - 1) < 0.25,
      f"{tube(4):.2f}")
check("C2. a length above 1000 needs a whole number far below 100", first <= 100, f"N = {first}")



def short_end(n):
    """How strongly two waves meet at the short end: the number the expansion is made in, T / (2 pi stiffness)."""
    return SPEED / (2 * math.pi * RHO * n)


weak_n = next(n for n in range(2, 101, 2) if short_end(n) < 0.1)
check("C3. the same tube has a strength below 0.1 at its short end", weak_n <= 100,
      f"from N = {weak_n}: {short_end(weak_n):.3f}, length {tube(weak_n):.2g}")

# ---------------------------------------------------------------- D. weak strengths
print("\nD. Small strengths out of whole numbers.")


def b01(n, f):
    return 11 * n / 3 - 2 * f / 3, 34 * n * n / 3 - f * (10 * n / 3 + (n * n - 1) / n)


def star(n, f):
    b0, b1 = b01(n, f)
    return -4 * math.pi * b0 / b1 if b0 > 0 and b1 < 0 else None


def rate(n, f):
    b0, b1 = b01(n, f)
    return 2 * b0 * b0 / abs(b1)


a316 = star(3, 16)
check("D1. three colours and 16 light quarks settle at a strength below 0.1", a316 < 0.1, f"1/{1 / a316:.2f}")


def flow(alpha, n, f, efolds, steps=20000):
    b0, b1 = b01(n, f)
    beta = lambda a: 2 * a * a / (4 * math.pi) * (b0 + b1 * a / (4 * math.pi))   # towards long lengths
    h = efolds / steps
    for _ in range(steps):
        k1 = beta(alpha); k2 = beta(alpha + h * k1 / 2)
        alpha += h * k2
    return alpha


ROOM = math.log(1e61)
ends = [flow(s * a316, 3, 16, ROOM) / a316 for s in (0.5, 2.0)]
ends_far = [flow(s * a316, 3, 16, 5 / rate(3, 16)) / a316 for s in (0.5, 2.0)]
print(f"   started at 1/2 and 2 times that strength. After 10^61 in length: {ends[0]:.3f} and {ends[1]:.3f}")
print(f"   the memory of the start fades by e per factor 10^{1 / rate(3, 16) / math.log(10):.0f} in length")
check("D2. long lengths do forget the dial in the end", all(abs(e - 1) < 0.02 for e in ends_far))
check("D3. but a room like ours is far too small for that", ends[1] - ends[0] > 0.3,
      f"spread {ends[1] - ends[0]:.2f} left")
worst = max(abs(rate(n, f) / (star(n, f) * b01(n, f)[0] / (2 * math.pi)) - 1)
            for n in range(2, 101) for f in range(1, 6 * n) if star(n, f))
check("D4. fading rate = strength * b0 / 2 pi, exactly: weak means slow", worst < 1e-12)
need = math.log(100) / ROOM
small = [n for n in range(2, 400) for f in range(1, 6 * n)
         if star(n, f) and abs(star(n, f) * 137.036 - 1) < 0.05 and rate(n, f) >= need]
check("D5. to fade to a hundredth within 10^61, at a strength within 5% of 1/137, takes dozens of colours",
      min(small) > 40, f"at least {min(small)} colours")
charges = 8
fall = 1 / (2 * charges / (3 * math.pi) * math.log(1000))
check("D6. a force that starts strong and has light charges only is below 0.1 after a factor 1000",
      fall < 0.1, f"{fall:.3f} with charge squares summing to {charges}")

# ---------------------------------------------------------------- E. bits in, bits out
print("\nE. Does more come out than goes in?")
rules = sorted((star(n, f), n, f) for n in range(2, 101) for f in range(1, 6 * n)
               if star(n, f) and star(n, f) * n < 1)
val = np.array([r[0] for r in rules])
R = len(rules)
target = 1 / 137.035999
hits = {eps: int((abs(val / target - 1) < eps).sum()) for eps in (1e-1, 1e-2, 1e-3, 1e-4)}
print(f"   {R} rules with at most 100 colours and strength times colours below 1")
print("   hits on 1/137.036:", hits)


def won_minus_paid(t):
    """Best rule: bits of agreement (natural spread: a factor e) minus bits to name it by its place in the list
    ordered by colours."""
    order = sorted(rules, key=lambda r: (r[1], r[2]))
    best = -99.0
    for i, (v, _, _) in enumerate(order):
        miss = abs(math.log(v / t))
        if miss < 0.5:
            best = max(best, -math.log2(2 * miss) - math.log2(i + 1))
    return best


ours = won_minus_paid(target)
others = np.array([won_minus_paid(math.exp(RNG.uniform(math.log(1 / 1000), math.log(1 / 20)))) for _ in range(400)])
print(f"   bits won minus bits paid: ours {ours:.2f}; made-up targets: middle {np.median(others):.2f}, "
      f"best twentieth {np.quantile(others, 0.95):.2f}")
share = float((others >= ours).mean())
check("E1. many rules hit 1/137 within one percent, so a hit means nothing", hits[1e-2] > 10,
      f"{hits[1e-2]} hits")
check("E2. 1/137 is no better hit than a made-up number", share > 0.05, f"{100 * share:.0f}% of made-up ones do as well")
lam_target = 0.3
gap_at = {}
for top in (30, 100, 300, 1000):
    gap_at[top] = min(abs(star(n, f) * n - lam_target) for n in range(2, top + 1)
                      for f in range(int(4 * n), int(5.5 * n) + 1) if star(n, f))
print("   nearest strength*colours to 0.3, by largest number of colours:",
      {k: f"{v:.1e}" for k, v in gap_at.items()})
check("E3. whole numbers can imitate a dial: strength*colours comes as near to any value as one likes",
      gap_at[1000] < gap_at[100] < gap_at[30] and gap_at[1000] < 1e-5)

# ---------------------------------------------------------------- F. our own world
print("\nF. Second question. All forces strong at the shortest length: how many families?")
MZ, MP = 91.1876, 1.220890e19
LOG = math.log(MP / MZ) / (2 * math.pi)
inv = {"Y": 98.4, "weak": 29.6, "strong": 8.47}
coef = {"Y": (20 / 9, 1 / 6), "weak": (4 / 3, -22 / 3 + 1 / 6), "strong": (4 / 3, -11.0)}
fam = {k: (inv[k] / LOG - coef[k][1]) / coef[k][0] for k in inv}
fam_soft = {k: ((inv[k] - 1) / LOG - coef[k][1]) / coef[k][0] for k in inv}
at3 = {k: inv[k] - LOG * (3 * coef[k][0] + coef[k][1]) for k in inv}
print("   families asked for (strength without end):", {k: round(v, 2) for k, v in fam.items()})
print("   families asked for (strength one):        ", {k: round(v, 2) for k, v in fam_soft.items()})
print("   with three families, 1/strength at the Planck length:", {k: round(v, 1) for k, v in at3.items()})
check("F1. the three forces do not ask for the same number", max(fam.values()) - min(fam.values()) > 1)
check("F2. none of them asks for three", min(min(fam.values()), min(fam_soft.values())) > 6)

# ---------------------------------------------------------------- G. the size of the room
print("\nG. S.")


def s_of(rho):
    return 3 / (8 * rho)          # flat dark energy rho in Planck units


rho_need = 3 / (8 * 2.3e122)
print(f"   empty space with energy one in Planck units: S = {s_of(1):.3g}")
print(f"   S of our size needs {rho_need:.1e}")
n_need = next(n for n in range(2, 1000, 2) if tube(n) ** -4 < rho_need)
print(f"   if it were (length)^-4 of a tube, the tube would need N = {n_need}: put in by hand")
check("G1. a rule without dials and without a large number put in gives no large room by size alone", s_of(1) < 10)

# ---------------------------------------------------------------- H. the start
hook = math.factorial(12) // math.prod((4 - j) + (3 - i) - 1 for i in range(3) for j in range(4))
print("\nH. The start.")
check("H1. treating all ways alike does not fix the state: 12 things with three ways have many alike states",
      hook == 462, f"{hook} independent ones, so 461 complex numbers are open for a pure state")

print("\nThe four conditions, by the text written first:")
print("  1 Few: FAILS. Each number of ways q gives a rule; each tube N gives a rule. No end to the list.")
print(f"  2 Reaches: HOLDS. Tube: length above 1000 from N = {first}, strength below 0.1 from N = {weak_n}.")
print(f"  3 More out than in: FAILS. {hits[1e-2]} hits within one percent, no better than for made-up numbers.")
print("  4 Says something on S: FAILS.")
print(f"\n{COUNT - len(FAILED)}/{COUNT} pass")
sys.exit(1 if FAILED else 0)
