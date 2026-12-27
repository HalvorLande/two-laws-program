"""Sprint 20, Turn 10 (Opus). Can an eternal room be settled and even at once?

Row pasts: an eternal room R is settled at every moment (one pure state, moving).
Ledger D14: a rule alone grounds only the even state 1/D. Astra (T8): do not
switch silently between the two. This script joins them by the weighed state

    rho_m = mean over the moments, with weights m, of the settled state,

because the odds of every fixed history (weights that do not look at the path)
are those of rho_m.

  part 1  different levels: settled at each moment and even in the mean is possible
  part 2  equal levels: it is not. log D - log(number of levels) stays for ever
  part 3  a settled room without a start, weighed unevenly, holds true records;
          what it gains is order of rho_m, inside the bound of row price
  part 4  two rooms that never touched: one common date ties them, own dates do not
  part 5  audit of W26: single worlds followed through all 400 rounds

Run: python -B -X utf8 -W error verification/probes_opus/s20_t010_settled_and_even.py [seed]
"""
from __future__ import annotations

import sys
from math import comb, log

import numpy as np

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(seed)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}" + (f"  [{detail}]" if detail else ""), flush=True)


def haar(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-14]
    return float(-(p * np.log(p)).sum())


def mean_state(psi, basis, levels):
    """Mean over all moments with even weights: keep the blocks of equal levels."""
    c = basis.conj().T @ psi
    same = np.isclose(levels[:, None], levels[None, :], atol=1e-9)
    return basis @ (np.outer(c, c.conj()) * same) @ basis.conj().T


print("--- part 1: different levels")
worst_even, worst_hist, order_left = 0., 0., []
for D in (4, 7, 12):
    for _ in range(5):
        B, E = haar(D), np.sort(rng.uniform(0, 2 * np.pi, D))
        flat = B @ (np.exp(1j * rng.uniform(0, 2 * np.pi, D)) / np.sqrt(D))
        rho = mean_state(flat, B, E)
        worst_even = max(worst_even, np.abs(rho - np.eye(D) / D).max())
        # a history: "past" asked n ticks ago, trace asked now
        n = int(rng.integers(1, 9))
        U = B @ np.diag(np.exp(-1j * n * E)) @ B.conj().T
        q1, q2 = haar(D)[:, :D // 2], haar(D)[:, :max(1, D // 3)]
        A, T = q1 @ q1.conj().T, q2 @ q2.conj().T

        def odds(r):
            both = np.trace(T @ U @ A @ r @ A @ U.conj().T).real
            other = np.trace(T @ U @ (np.eye(D) - A) @ r @ (np.eye(D) - A) @ U.conj().T).real
            return both / (both + other)

        # the same mean taken by hand over the moving settled state
        ts = np.arange(40000)
        ph = np.exp(-1j * np.outer(ts, E)) * (B.conj().T @ flat)
        by_hand = B @ (ph.T @ ph.conj() / len(ts)) @ B.conj().T
        gap = np.abs(E[:, None] - E[None, :] + np.eye(D) * 9).min()
        worst_hist = max(worst_hist, abs(odds(rho) - odds(np.eye(D) / D)))
        assert np.abs(by_hand - rho).max() < 4 / (len(ts) * gap)
        other = haar(D)[:, 0]
        order_left.append(log(D) - entropy(mean_state(other, B, E)))
check("a settled state spread evenly over the levels has the even mean 1/D", worst_even < 1e-12,
      f"15 rooms, {worst_even:.0e}")
check("and then every history has the odds of counting", worst_hist < 1e-11, f"{worst_hist:.0e}")
check("a settled state taken at random keeps some order in the mean", min(order_left) > 1e-3,
      f"{min(order_left):.3f} to {max(order_left):.3f}")

print("--- part 2: equal levels")
ok, notes = True, []
for D, L in ((6, 5), (6, 3), (12, 4), (16, 1)):
    B = haar(D)
    lev = np.arange(D) % L * 1.
    size = np.bincount(np.arange(D) % L)
    best = 0.
    for _ in range(300):
        v = haar(D)[:, 0] if D < 10 else (lambda z: z / np.linalg.norm(z))(
            rng.normal(size=D) + 1j * rng.normal(size=D))
        best = max(best, entropy(mean_state(v, B, lev)))
    c = np.exp(1j * rng.uniform(0, 6, D)) / np.sqrt(L * size[np.arange(D) % L])
    top = entropy(mean_state(B @ c, B, lev))
    ok &= best <= log(L) + 1e-9 and abs(top - log(L)) < 1e-9
    notes.append(f"D={D}, {L} levels: at least {log(D) - log(L):.2f} stays")
check("with L different levels a settled room keeps at least log D - log L, and exactly that at best",
      ok, "; ".join(notes))

print("--- part 3: uneven weights on a settled room without a start")
# The room goes round D ways, one per tick, for ever: at moment t it is at way t mod D.
# Every way state is spread evenly over the levels of the ring, so the mean is even.
D, false = 240, 59
F_ = np.exp(-2j * np.pi * np.outer(np.arange(D), np.arange(D)) / D) / np.sqrt(D)
assert np.allclose(np.abs(F_[:, 0]) ** 2, 1 / D)
trace_at = np.concatenate([[0], rng.choice(np.arange(1, D), false, replace=False)])
count = 1 / (1 + false)                       # the claim is true at way 0 only
t = np.arange(-60 * D, 60 * D)


def weighed(tau, wait=0):
    w = np.exp(-np.abs(t) / tau)
    w /= w.sum()
    # the ring at moment t+wait; the trace is asked there
    return np.bincount((t + wait) % D, weights=w, minlength=D)


rows, inside = [], True
for tau in (.3, 2., 20., 200., 3000.):
    p = weighed(tau)
    r = p[0] / p[trace_at].sum()
    order = log(D) - float(-(p[p > 0] * np.log(p[p > 0])).sum())
    Om = log(D * p.max())
    # row price: log p(past|trace) <= Om + log 1/p(trace) - K, K = log(D/1)
    inside &= log(r) <= Om - log(p[trace_at].sum()) - log(D) + 1e-9
    rows.append((tau, r, order))
    print(f"  width {tau:6.1f} ticks: record true {r:.4f} (counting {count:.4f}), order of the weighed state {order:.4f}")
check("narrow weights make the record true, with no start anywhere", rows[0][1] > .9 and rows[1][1] > 10 * count,
      f"{rows[0][1]:.3f} against {count:.3f}")
check("the gain is order of the weighed state: row price holds for it, and both fade together",
      inside and all(a[2] > b[2] for a, b in zip(rows, rows[1:])) and abs(rows[-1][1] - count) < .1 * count)
waits = [weighed(2., n)[0] / weighed(2., n)[trace_at].sum() for n in range(D)]
check("waiting catches it, as in turn 1", max(abs(x - waits[0]) for x in waits) >= waits[0] - count,
      f"{waits[0]:.3f} now, least {min(waits):.1e}")
# (If the state is 1/D at every moment, no weighing helps. That is an identity, not a check.)

# two rings side by side: equal levels. The settled room is in one of them for ever
P2 = np.zeros((6, 6))
for i in range(3):
    P2[(i + 1) % 3, i] = P2[3 + (i + 1) % 3, 3 + i] = 1
v = np.eye(6)[0]
mean2 = sum(np.outer(x, x) for x in (np.linalg.matrix_power(P2, k) @ v for k in range(3))) / 3
T2, A2 = np.diag([0., 1, 0, 1, 0, 0]), np.diag([1., 0, 0, 0, 0, 0])   # now at 1 or 1'; a tick ago at 0


def told(rho):
    return np.trace(T2 @ P2 @ A2 @ rho @ A2 @ P2.T) / np.trace(T2 @ P2 @ rho @ P2.T)


check("equal levels, even weights: a trace still beats counting, by what is kept for ever",
      abs(told(mean2) - 1) < 1e-12 and abs(told(np.eye(6) / 6) - .5) < 1e-12
      and abs(log(6) - entropy(mean2) - log(2)) < 1e-12,
      f"{told(mean2):.2f} against {told(np.eye(6) / 6):.2f}, order kept log 2")

print("--- part 4: two rooms that never touched")
ok, vals = True, []
for D in (2, 3, 5, 8):
    E = np.sort(rng.uniform(0, 1, D)) + np.arange(D) * np.sqrt(np.arange(1, D + 1))
    c1, c2 = (np.exp(1j * rng.uniform(0, 6, D)) / np.sqrt(D) for _ in range(2))
    joint = (E[:, None] - E[None, :]).ravel()
    common = mean_state(np.kron(c1, c2), np.eye(D * D), joint)
    own = np.kron(mean_state(c1, np.eye(D), E), mean_state(c2, np.eye(D), -E))
    tie = 2 * log(D) - entropy(common)
    ok &= abs(tie - log(D) / D) < 1e-9 and np.allclose(own, np.eye(D * D) / D ** 2)
    vals.append(f"{tie:.3f}")
check("room and mirror, both settled: one common date ties them by log(D)/D, own dates by nothing",
      ok, "D=2,3,5,8: " + ", ".join(vals))

print("--- part 5: audit of W26, whole worlds through 400 rounds")
n, worlds = 400, 400
N = np.zeros((worlds, n + 2))
N[:, 0] = 1
W_at = {}
for g in range(1, n + 1):
    m = N[:, :g]
    small = m < 1e15
    tails = np.where(small, rng.binomial(np.where(small, m, 0).astype(np.int64), .5),
                     m / 2 + np.sqrt(m) / 2 * rng.normal(size=m.shape))
    new = np.zeros_like(N)
    new[:, :g] += m - tails
    new[:, 1:g + 1] += 2 * tails
    N = new
    if g in (50, 400):
        W_at[g] = N.sum(1) / 1.5 ** g
reject = N[:, 241:].sum(1) / N.sum(1)
exact = float(sum(comb(n, j) * 2 ** j for j in range(241, n + 1)) / 3 ** n)
band = N[:, int(n * .56):int(n * .77)].sum(1) / N.sum(1)
print(f"  share of rooms with 241 tails or more: median {np.median(reject):.4f}, worst world {reject.min():.4f}, best {reject.max():.4f}")
check("in every single world most rooms would reject; the forecast from mean counts is near the median",
      reject.min() > .9 and abs(np.median(reject) - exact) < .003, f"forecast {exact:.4f}")
check("the size of each world settles after its first rounds and never goes to nothing",
      np.abs(W_at[400] / W_at[50] - 1).max() < 1e-2 and W_at[400].min() > 0
      and abs(W_at[400].mean() - 1) < 5 * W_at[400].std() / np.sqrt(worlds)
      and abs(W_at[400].var() - 1 / 3) < .12,
      f"mean {W_at[400].mean():.3f}, variance {W_at[400].var():.3f} (forecast 1/3), least {W_at[400].min():.4f}")
check("nearly all rooms remember between 56 and 77 percent tails, in each world", band.min() > .99,
      f"least {band.min():.5f}")

print(f"\n{len(checks)}/{len(checks)} checks passed")
