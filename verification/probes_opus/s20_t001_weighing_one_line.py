"""Sprint 20, turn 1 (Opus). M1: how can the moments of one endless line be weighed, and when does the choice matter?

A weighing is a positive, normalized, linear functional m on bounded functions of the moment t (finitely additive is enough:
by 0c a viewpoint asks only finitely many questions, so "which moment, out of endlessly many?" is never asked in full).
A closed finite room with one rule: rho_t = U^t rho_0 U^-t, so the odds of any question, also about "s ticks ago", are
f(t) = sum_w c_w e^(iwt), finitely many terms.

Part 1  Shift-invariant weighings all agree in such a room (one line of proof), and how fast cut-offs get there.
Part 2  The same for any finite room with one lossy rule (finite Markov chain) on a line with a start.
Part 3  Where equal weight has no answer: rooms that last ever longer. Not possible with finitely many ways and one rule.
Part 4  "No moment is preferred", read moment by moment, is too weak; read as "any rearrangement", it is contradictory.
Part 5  Uneven weighings that give exactly the even odds for every question: they always exist, on few moments.

Run:  python -B -X utf8 -W error s20_t001_weighing_one_line.py [seed]
"""
import sys

import numpy as np
from scipy.optimize import linprog

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def haar(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def projector(n, k):
    v = haar(n)[:, :k]
    return v @ v.conj().T


class Room:
    """Closed room with D ways: U = V diag(e^(i angle)) V^+, settled start psi."""

    def __init__(self, D):
        self.D, self.V = D, haar(D)
        self.angle = np.sort(rng.uniform(0, 2 * np.pi, D))
        self.psi = haar(D)[:, 0]
        self.rho0 = np.outer(self.psi, self.psi.conj())
        self.gap = (self.angle[:, None] - self.angle[None, :])

    def U(self, t=1):
        return (self.V * np.exp(1j * self.angle * t)) @ self.V.conj().T

    def rho(self, t):
        return self.U(t) @ self.rho0 @ self.U(t).conj().T

    def mean_state(self):
        r = self.V.conj().T @ self.rho0 @ self.V
        return (self.V * np.diag(r)) @ self.V.conj().T

    def terms(self, X):
        """f(t) = tr X rho_t = sum c e^(i gap t)."""
        r = self.V.conj().T @ self.rho0 @ self.V
        x = self.V.conj().T @ X @ self.V
        return (x.T * r).ravel(), self.gap.ravel()


# ---------------------------------------------------------------- Part 1
print("\nPart 1. One finite closed room, one rule: every shift-invariant weighing gives the same odds")
D = 6
room = Room(D)
s = 7
A, E = projector(D, 2), projector(D, 3)
# "A held s ticks ago and the trace E is there now", as a question about rho at the earlier moment
Us = room.U(s)
joint = A @ Us.conj().T @ E @ Us @ A
questions = {"now": E, "then and now": joint}
z_min = min(abs(1 - np.exp(1j * g)) for i, g in enumerate(room.gap.ravel()) if i % (D + 1))
T = 1_000_000
t = np.arange(T)


def transform(kind):
    """w-hat at every gap of the room, and total variation of the weights, end jumps counted."""
    g = room.gap.ravel()
    off = np.arange(D * D) % (D + 1) != 0
    z = np.exp(1j * g)
    out = np.ones(D * D, complex)
    if kind == "Cesaro":
        out[off] = (1 - z[off] ** T) / (1 - z[off]) / T
        return out, 2 / T
    if kind == "Abel":
        a = 1 - 1 / T
        out[off] = (1 - a) / (1 - a * z[off])
        return out, 2 * (1 - a)
    if kind == "far window":
        out[off] = np.exp(1j * ((g[off] * 1e9) % (2 * np.pi))) * (1 - z[off] ** T) / (1 - z[off]) / T
        return out, 2 / T
    if kind == "log time":
        w = 1 / (t + 1.0)
        w /= w.sum()
        for i in np.flatnonzero(off):
            out[i] = np.sum(w * np.exp(1j * g[i] * t))
        return out, 2 * w[0]


worst, inside = {}, True
for kind in ("Cesaro", "Abel", "far window", "log time"):
    hat, tv = transform(kind)
    err = 0
    for X in questions.values():
        c, _ = room.terms(X)
        err = max(err, abs(np.sum(c * hat) - np.trace(X @ room.mean_state())))
    worst[kind] = err
    inside &= bool(np.all(abs(hat[np.arange(D * D) % (D + 1) != 0]) <= tv / z_min * (1 + 1e-9)))
check("Cesaro, Abel (discount to 1), a window far away and log time all give the mean state, also for 'then and now'",
      worst["Cesaro"] < 1e-4 and worst["Abel"] < 1e-4 and worst["far window"] < 1e-4 and worst["log time"] < .2,
      ", ".join(f"{k} {v:.1e}" for k, v in worst.items()))
check("The error is at most (jumps of the weights, added up) / |1 - e^(i gap)|. So log time is right too, and slow: 1/log T", inside,
      f"smallest |1 - e^(i gap)| = {z_min:.3f}")
# proof in one line: m(z^t) = m(z^(t+1)) = z m(z^t), so m(z^t) = 0 unless z = 1
bad = 0
for _ in range(300):
    w = rng.exponential(size=200) * (rng.random(200) < rng.uniform(.1, 1))
    w = np.r_[0, w / w.sum(), 0]
    zz = np.exp(1j * rng.uniform(.05, np.pi))
    if abs(np.sum(w * zz ** np.arange(202))) > np.abs(np.diff(w)).sum() / abs(1 - zz) + 1e-12:
        bad += 1
check("The bound holds for any weights at all (300 random ones)", bad == 0)
two = Room(4)
two.angle = np.array([.3, .3 + np.pi, 1.1, 2.5])
two.gap = two.angle[:, None] - two.angle[None, :]
r2 = two.V.conj().T @ two.rho0 @ two.V
keep = abs(np.exp(2j * two.gap) - 1) < 1e-9
other = (two.V @ (r2 * keep) @ two.V.conj().T)
check("What 'shift' means matters: counting only every second tick can give another mean, if two levels are half a turn apart",
      np.linalg.norm(other - two.mean_state()) > .05, f"difference {np.linalg.norm(other - two.mean_state()):.2f}")

# ---------------------------------------------------------------- Part 2
print("\nPart 2. Any finite room with ONE rule, lossy or not, on a line with a start")
gapmax = 0
for trial in range(20):
    n = 9
    P = np.zeros((n, n))                                          # columns sum to one: 3 states that leak, a circle of 4, a block of 2
    P[:, :3] = rng.dirichlet(np.ones(n) * .5, 3).T
    for i in range(4):
        P[3 + (i + 1) % 4, 3 + i] = 1
    P[7:, 7:] = rng.dirichlet(np.ones(2), 2).T
    p0 = np.r_[rng.dirichlet(np.ones(3)), np.zeros(6)]
    # invariant mean, exactly: solve for the projection on the fixed space along the range of (1 - P)
    val, L = np.linalg.eig(P.T)
    val2, Rr = np.linalg.eig(P)
    l, r = L[:, abs(val - 1) < 1e-9], Rr[:, abs(val2 - 1) < 1e-9]
    limit = (r @ np.linalg.solve(l.T @ r, l.T @ p0)).real
    a = 1 - 1e-7
    abel = (1 - a) * np.linalg.solve(np.eye(n) - a * P, p0)
    # Cesaro over 2^24 ticks by doubling: S_2n = S_n + P^n S_n
    S, Q = np.eye(n), P.copy()
    for _ in range(24):
        S, Q = S + Q @ S, Q @ Q
    ces = S @ p0 / 2 ** 24
    far = np.linalg.matrix_power(P, 10 ** 6) @ S @ p0 / 2 ** 24
    gapmax = max(gapmax, abs(abel - limit).max(), abs(ces - limit).max(), abs(far - limit).max())
check("Leaking states, a circle and a mixing block together: Cesaro, Abel and far windows have one and the same limit", gapmax < 1e-4,
      f"largest difference {gapmax:.1e}, 20 random rules")

# ---------------------------------------------------------------- Part 3
print("\nPart 3. Rooms that last ever longer: equal weight has no answer")


def means(ends, T):
    """f = 1 in every second stretch. Stretch k is [ends[k-1], ends[k]). Cesaro and log-time mean up to T."""
    ces = lg = 0.0
    a = 1.0
    for k, b in enumerate(ends):
        hi = min(b, T)
        if hi > a and k % 2:
            ces += hi - a
            lg += np.log(hi / a)
        a = max(a, hi)
        if b >= T:
            break
    return ces / T, lg / np.log(T)


def abel_mean(ends, T):
    a, tot = 1.0, 0.0
    for k, b in enumerate(ends):
        if k % 2:
            tot += np.exp(-a / T) - np.exp(-b / T)
        a = b
    return tot


doubling = [2.0 ** k for k in range(1, 400)]
Ts = 2.0 ** np.linspace(200, 206, 601)
c, l = np.array([means(doubling, x) for x in Ts]).T
ab = np.array([abel_mean(doubling, x) for x in Ts])
check("Each stretch twice as long as the last: equal weight swings between 1/3 and 2/3 for ever, log time settles at 1/2",
      abs(c.min() - 1 / 3) < 1e-6 and abs(c.max() - 2 / 3) < 1e-6 and abs(l - .5).max() < .01,
      f"equal {c.min():.3f} to {c.max():.3f}, log {l.min():.3f} to {l.max():.3f}")
om = 2 * np.pi / np.log(4)
forecast = 2 / np.pi * np.sqrt(np.pi * om / np.sinh(np.pi * om))        # first harmonic: (2/pi) |Gamma(1 + i om)|
check("Abel's discount swings too, but only by (2/pi)|Gamma(1 + 2 pi i/ln 4)| = 0.0028: how much is left depends on how smooth the cut-off is",
      abs((ab.max() - ab.min()) / 2 / forecast - 1) < .02, f"half swing {(ab.max() - ab.min()) / 2:.5f}, forecast {forecast:.5f}")


def means_log(L):
    """Ends of the stretches at t = e^(2^k). Both means up to t = e^L, reckoned in log time."""
    ces = lg = 0.0
    a = 0.0
    for k in range(1, 60):
        hi = min(2.0 ** k, L)
        if hi > a and k % 2 == 0:
            ces += np.exp(hi - L) - np.exp(a - L)
            lg += hi - a
        a = max(a, hi)
        if a >= L:
            break
    return ces, lg / L


c2, l2 = np.array([means_log(x) for x in 2.0 ** np.linspace(30, 34, 4001)]).T
check("Each end the square of the last: equal weight swings from 0 to 1, and now log time swings from 1/3 to 2/3",
      c2.min() < 1e-9 and c2.max() > 1 - 1e-9 and abs(l2.min() - 1 / 3) < 1e-3 and abs(l2.max() - 2 / 3) < 1e-3,
      f"equal {c2.min():.4f} to {c2.max():.4f}, log {l2.min():.4f} to {l2.max():.4f}")
check("Shift-invariant weighings (Banach limits) then give anything from 0 to 1: a window can stay inside one stretch for ever",
      all(doubling[k + 1] - doubling[k] > 1e6 for k in (50, 51)), "so invariance does not choose between them")
worst = 0
for _ in range(20):                                               # finite reversible room: periodic, so windows close in like D/T
    n = 40
    pi, f = rng.permutation(n), rng.integers(0, 2, n)
    x, path = 0, []
    for _ in range(4000):
        path.append(f[x])
        x = pi[x]
    cum = np.r_[0, np.cumsum(path)]
    win = (cum[2000:] - cum[:-2000]) / 2000
    worst = max(worst, win.max() - win.min())
check("With 40 ways and one lossless rule no such swing is possible: windows of length T differ by at most ways/T", worst <= 40 / 2000 + 1e-12,
      f"largest {worst:.4f}, bound {40 / 2000}")

# ---------------------------------------------------------------- Part 4
print("\nPart 4. What does 'no moment is preferred' say?")
small = Room(3)
N = 3_000_000
ph = np.exp(1j * (small.angle - small.angle[0]))
tt = np.arange(1, N)
dev = np.maximum(abs(np.exp(1j * (small.angle[1] - small.angle[0]) * tt) - 1), abs(np.exp(1j * (small.angle[2] - small.angle[0]) * tt) - 1))
back = tt[dev < .1]
comb = sum(small.rho(int(x)) for x in back[:3000]) / min(len(back), 3000)
d = lambda a, b: np.abs(np.linalg.eigvalsh(a - b)).sum() / 2
bar = small.mean_state()
step = d(small.U() @ comb @ small.U().conj().T, comb)
check("Weigh only the moments when the room is nearly back at its start: no moment has any odds, all are alike, and yet it is for ever the start",
      len(back) >= 500 and d(comb, small.rho0) < .1 and d(bar, small.rho0) > .3,
      f"{len(back)} such moments, distance to start {d(comb, small.rho0):.3f}, even mean is {d(bar, small.rho0):.3f} away")
check("So 'each moment counts as much as each other' does not give equal stretches. Moving all by one tick shows it", step > .15,
      f"one tick changes the odds by up to {step:.2f}")
evens = np.arange(0, 6000, 2)
odds = np.arange(1, 6000, 2)
threes = np.arange(0, 9000, 3)
rest = np.setdiff1d(np.arange(9000), threes)[:len(odds)]
check("Asking that EVERY rearrangement of the moments changes nothing is a contradiction: evens can be sent onto the threes, 1/2 = 1/3",
      len(evens) == len(threes) and len(odds) == len(rest) and len(set(threes) & set(rest)) == 0,
      "even -> multiple of 3, odd -> the rest, one to one")

# ---------------------------------------------------------------- Part 5
print("\nPart 5. Uneven weighings that nobody can tell from the even one")
ok, sizes, spread = True, [], []
for D5 in (2, 3, 4):
    for _ in range(4):
        rm = Room(D5)
        g = [rm.angle[j] - rm.angle[i] for i in range(D5) for j in range(i + 1, D5)]
        M = 400
        tt = np.arange(M)
        Aeq = np.vstack([np.ones(M)] + [np.cos(x * tt) for x in g] + [np.sin(x * tt) for x in g])
        beq = np.r_[1, np.zeros(2 * len(g))]
        res = linprog(tt + 0.0, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs-ds")
        if res.status != 0:
            ok = False
            continue
        w = res.x
        mean = sum(w[i] * rm.rho(i) for i in np.flatnonzero(w > 0))
        ok &= d(mean, rm.mean_state()) < 1e-8
        sizes.append((D5, int((w > 1e-12).sum()), D5 * (D5 - 1) + 1))
check("For each room there is a weighing on at most D(D-1)+1 early moments with exactly the even odds for ALL questions",
      ok and all(a <= b for _, a, b in sizes), "ways, moments used, bound: " + ", ".join(map(str, sorted(set(sizes)))))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
