"""Sprint 20, turn 1 (Opus). M1: can somebody INSIDE notice that the moments are weighed unevenly?

One weighing m serves all traces: the odds given a trace come from m by conditioning. Take a trace E and a claim A about it.
  f(t), g(t)   odds at moment t that (trace and claim), that (trace)
  r_0          the claim, weighed when the trace is there:              m(f) / m(g)
  r_n          the same claim, weighed n ticks later by who remembers
               "I had the trace n ticks ago" and nothing more:          m(S_n f) / m(S_n g),  (S_n f)(t) = f(t - n)
The WAITING TEST asks whether r_n = r_0. Nothing was learned but that n ticks have passed.

Part 1  A line without a start: if a weighing moves the odds of a claim by d, some wait shows a mismatch of at least d.
Part 2  A line with a start: the weights p(1-p)^t pass every waiting test exactly, and others do not.
Part 3  An endless life weighed with p, and a life that ends with odds p per tick, give all traces the same odds.
Part 4  How small may p be and still keep records true? About e^-K.
Part 5  The same room without a start: the same discount is caught.
Part 6  A way out that Part 1 does not cover, and what catches it.

Run:  python -B -X utf8 -W error s20_t001_who_can_notice.py [seed]
"""
import sys
from fractions import Fraction as Fr

import numpy as np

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


# ---------------------------------------------------------------- Part 1
print("\nPart 1. No start. Closed quantum rooms, all kinds of weighings")


def quantum_case(D, s):
    """Coefficients c, frequencies w of f and g. Claim: A held s ticks ago and was recorded; trace: E now."""
    V, ang, psi = haar(D), rng.uniform(0, 2 * np.pi, D), haar(D)[:, 0]
    Us = (V * np.exp(1j * ang * s)) @ V.conj().T
    A, E = projector(D, int(rng.integers(1, D))), projector(D, int(rng.integers(1, D)))
    B = np.eye(D) - A
    Eb = Us.conj().T @ E @ Us
    r = V.conj().T @ np.outer(psi, psi.conj()) @ V
    coef = lambda X: ((V.conj().T @ X @ V).T * r).ravel()
    f, g = coef(A @ Eb @ A), coef(A @ Eb @ A + B @ Eb @ B)
    gap = (ang[:, None] - ang[None, :]).ravel()
    return f, g, gap


def weighing(kind):
    T = 600
    t = np.arange(-T, T + 1)
    if kind == "one moment":
        w = (t == 0) * 1.0
    elif kind == "lump":
        w = np.exp(-((t - rng.integers(-50, 50)) / rng.uniform(1, 40)) ** 2 / 2)
    elif kind == "comb":
        w = (t % int(rng.integers(2, 30)) == 0) * np.exp(-abs(t) / 80)
    elif kind == "two-sided discount":
        w = (1 - 10 ** rng.uniform(-2, -.3)) ** abs(t)
    else:
        w = rng.exponential(size=len(t)) * (rng.random(len(t)) < .02)
        w[T] += 1e-9
    return t, w / w.sum()


tightest, cases, small_tick = 9.0, 0, 0
for i in range(250):
    f, g, gap = quantum_case(int(rng.integers(2, 6)), int(rng.integers(1, 9)))
    D = int(np.sqrt(len(gap)))
    diag = np.arange(D * D) % (D + 1) == 0
    even = (f[diag].sum() / g[diag].sum()).real
    t, w = weighing(("one moment", "lump", "comb", "two-sided discount", "scattered")[i % 5])
    hat = np.exp(1j * np.outer(gap, t)) @ w
    n = np.arange(0, 6000)
    phase = np.exp(-1j * np.outer(n, gap))
    r = ((phase @ (f * hat)).real) / ((phase @ (g * hat)).real)
    d = abs(r[0] - even)
    tightest = min(tightest, abs(r - r[0]).max() - d)
    small_tick += abs(r[1] - r[0]) < d / 5
    cases += 1
check("Whenever the weighing moves the odds of a claim by d, some wait shows a mismatch of at least d (same claim)", tightest > -2e-3,
      f"{cases} cases, smallest margin {tightest:.4f}; one tick alone shows less than d/5 in {small_tick} of them")
# proof: the mean of m(S_n f) over n is m(mean of S_n f) = the even mean f-bar, since the means over n converge uniformly in t.
# So f-bar/g-bar is a weighted mean of the r_n, and cannot lie further from r_0 than the furthest r_n does.

# ---------------------------------------------------------------- Part 2
print("\nPart 2. With a start. A reversible room with 60 ways, exact fractions")
D = 60
pi = rng.permutation(D)
orbit, x = [], int(rng.integers(D))
while x not in orbit:
    orbit.append(x)
    x = int(pi[x])
L = len(orbit)
while L < 20:                                                      # want a path with something on it
    pi = rng.permutation(D)
    orbit, x = [], int(rng.integers(D))
    while x not in orbit:
        orbit.append(x)
        x = int(pi[x])
    L = len(orbit)
E = set(rng.choice(D, 30, replace=False).tolist())
A = set(rng.choice(D, 30, replace=False).tolist())
H = 160
g = [Fr(orbit[t % L] in E) for t in range(H)]
f = [Fr(orbit[t % L] in E and orbit[(t - 1) % L] in A and t > 0) for t in range(H)]


def r_wait(w, n):
    num = sum(w(t + n) * f[t] for t in range(H - 60))
    return num / sum(w(t + n) * g[t] for t in range(H - 60))


geo = [r_wait(lambda t, a=a: (1 - a) * a ** t, n) for a in (Fr(1, 2), Fr(9, 10), Fr(99, 100)) for n in range(0, 60)]
check("Weights p(1-p)^t pass every waiting test, to the last digit", all(geo[60 * k + n] == geo[60 * k] for k in range(3) for n in range(60)),
      "p = 1/2, 1/10, 1/100, waits 0 to 59")
others = {"1/(t+1)": lambda t: Fr(1, t + 1), "1/(t+1)^2": lambda t: Fr(1, (t + 1) ** 2), "up to t = 80, then nothing": lambda t: Fr(t < 80),
          "two discounts mixed": lambda t: Fr(1, 2) ** t + Fr(9, 10) ** t}
mis = {k: float(max(abs(r_wait(w, n) - r_wait(w, 0)) for n in range(1, 60))) for k, w in others.items()}
check("Other weights fail it", min(mis.values()) > 1e-3, ", ".join(f"{k}: {v:.3f}" for k, v in mis.items()))
# proof. "A tick has passed" says: this is not the first moment. Passing the test: S m = m( . | t >= 1).
# With p = m{0}: m{t+1} = (1-p) m{t}. If p > 0 the weights p(1-p)^t add up to 1 and that is all of m. If p = 0, S m = m: equal stretches.
m = [Fr(1, 7)]
for _ in range(400):
    m.append(m[-1] * (1 - m[0]))
check("The one free number is p, the odds that this is the first moment. If p > 0 the weights already add up to one", 1 - float(sum(m)) < 1e-26,
      "p = 0 leaves equal stretches only")

# ---------------------------------------------------------------- Part 3
print("\nPart 3. A discount in an endless life, or a life that ends?")
n = 40
P = np.zeros((n, n))
P[rng.permutation(n), np.arange(n)] = 1
start = np.zeros(n)
start[0] = 1
worst = 0
for p in (.3, .05, .01):
    a = 1 - p
    discounted = p * np.linalg.solve(np.eye(n) - a * P, start)        # endless life, weights p(1-p)^t
    seen, lived, now, alive = np.zeros(n), 0.0, start.copy(), 1.0
    for t in range(int(60 / p)):                                      # life that ends with odds p per tick: expected moments, all alike
        seen += alive * now
        lived += alive
        now, alive = P @ now, alive * a
    worst = max(worst, abs(seen / lived - discounted).max())
check("All odds of all traces are the same: endless life with discount p = life that ends with odds p per tick, moments alike", worst < 1e-12,
      f"largest difference {worst:.0e}")

# ---------------------------------------------------------------- Part 4
print("\nPart 4. How small may the discount be?")


def record_room(m, k, b):
    """Fact 1, paper m, order k, rest b places. A tick: the fact is read into the paper, then all is stirred. The whole is one circle.
    Returns trace(t) = the paper says 1 after the reading, true(t) = just before, the fact was 1, the paper blank, the order in place."""
    n = 2 ** (1 + m + k + b)
    path = np.r_[0, 1 + rng.permutation(n - 1)]                       # place on the circle -> state, start = state 0
    F, W, Q = (path >> (m + k + b)) ^ 1, (path >> (k + b)) & (2 ** m - 1), (path >> b) & (2 ** k - 1)   # state 0 has F = 1
    after = W ^ (F * (2 ** m - 1))
    return after == 2 ** m - 1, (F == 1) & (W == 0) & (Q == 0)


def odds(p, trace, true):
    w = np.exp(np.log1p(-p) * np.arange(len(trace))) if p > 0 else np.ones(len(trace))
    return (w @ true) / (w @ trace)


half = []
k = 6
for m in range(2, 8):
    rooms = [record_room(m, k, 13 - m - k + 2) for _ in range(60)]
    curve = lambda p: np.mean([odds(p, *r) for r in rooms])
    lo, hi = -12.0, 0.0
    for _ in range(24):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if curve(np.exp(mid)) < .5 else (lo, mid)
    half.append(lo)
    if m == 7:
        show = {q: curve(q * 2.0 ** -m) for q in (0, .01, .1, 1, 10)}
slope = np.polyfit(np.arange(2, 8) * np.log(2), half, 1)[0]
check("With equal weight the record is worth nothing: chance", abs(show[0] - 2.0 ** -(k + 1)) < 1e-12, f"{show[0]:.4f} = 2^-{k + 1}")
check("A discount p far above e^-K keeps the record true, far below it does not (K = cost of the trace)", show[10] > .85 and show[.01] < .12,
      ", ".join(f"p = {q} e^-K: {v:.3f}" for q, v in show.items()))
check("The discount that is needed falls like e^-K", abs(slope + 1) < .15, f"measured power {slope:.2f}")

# ---------------------------------------------------------------- Part 5
print("\nPart 5. The same room, first with and then without a start")
trace, true = record_room(7, 6, 2)
Lc = len(trace)
p = 10 * 2.0 ** -7


def later(n, start):
    """Odds of the claim 'when I had the trace n ticks ago it was true', weighed now."""
    t = np.arange(0 if start else -Lc // 2, Lc // 2)
    w = np.exp(np.log1p(-p) * abs(t + n))
    return (w @ true[t % Lc]) / (w @ trace[t % Lc])


with_start = [later(n, True) for n in (0, 1, 5, 20, 60, 200)]
without = [later(n, False) for n in (0, 1, 5, 20, 60, 200)]
check("With a start: the record is trusted, and waiting changes nothing", np.ptp(with_start) < 1e-9 and with_start[0] > .8, f"{with_start[0]:.3f} at every wait")
even = true.mean() / trace.mean()
check("Without a start: trusted at first, and after a wait of a few times 1/p the same weighing says that the same record was worthless",
      without[0] > .6 and max(abs(np.array(without) - without[0])) > abs(without[0] - even),
      "waits 0, 1, 5, 20, 60, 200: " + ", ".join(f"{v:.3f}" for v in without) + f"; even mean {even:.4f}")

# ---------------------------------------------------------------- Part 6
print("\nPart 6. A way out: weigh the moment of the EARLIEST thing you remember, whatever it is")
t = np.arange(-400, 401)
w = np.exp(np.log1p(-p) * abs(t))
w /= w.sum()
# who remembers n ticks holds: "my earliest moment has weights w". It never contradicts itself by waiting.
# Someone beside it remembers one tick less, and holds the same of a moment one tick later.
first_says = np.r_[0, w[:-1]]                                         # the first one's odds for the second one's earliest moment
dist = abs(first_says - w).sum() / 2
far = abs(np.r_[np.zeros(40), w[:-40]] - w).sum() / 2
check("Two who stand side by side then disagree about the same moment. All that one knows more is that there was a tick before, "
      "and without a start that was sure in advance", dist > .01 and far > .5, f"one tick more: {dist:.3f}, forty ticks more: {far:.3f}")
from_start = np.where(t >= 0, np.exp(np.log1p(-p) * np.maximum(t, 0)), 0)
from_start /= from_start.sum()
second = np.where(t >= 1, from_start, 0)
second /= second.sum()
check("With a start it is news that there was a tick before, and the news takes p(1-p)^t into itself, moved by one",
      abs(second - np.r_[0, from_start[:-1]]).max() < 1e-12, "so there the two agree")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
