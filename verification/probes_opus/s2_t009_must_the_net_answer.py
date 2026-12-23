"""Sprint 2, turn 9. Must the net of places answer to the matter that lies in it?

N equal regions stand side by side, far apart. In each there are two cuts between the side and the outside:
  e  the edge itself      price log DE, no matter behind it
  o  one step further out price log DO, plus one bit of matter in between, with odds q : 1 - q
The two cuts tie. A small change moves the odds to q + eps. Cut e does not notice, cut o does.
In between everything is settled (turn 7): one random outcome for all regions together ("stiff"),
or one for each block of regions ("loose", if the blocks are single regions).

1  An exact formula for the entropy of the side, tested against real random outcomes
2  Stiff net: the smallest cut decides, but the effects of far-apart changes do not add up
3  Loose net: effects add up, but the smallest cut does not decide
4  Everything in between, and the inequality of the proof
5  A net that answers has neither problem, and only the right answer will do

    python -B -X utf8 -W error s2_t009_must_the_net_answer.py
"""
import sys

import numpy as np
from scipy.optimize import brentq
from scipy.special import expit, gammaln

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1
RNG = np.random.default_rng(SEED)
PASS = []


def check(name, ok, note=""):
    PASS.append(bool(ok))
    print(("  ok   " if ok else "  FAIL ") + name + (f"   [{note}]" if note else ""))


def h(q):
    return -q * np.log(q) - (1 - q) * np.log(1 - q)


DE, DO = 3, 2
Q = brentq(lambda q: h(q) - np.log(DE / DO), 1e-6, .5)      # tie: log DE = log DO + h(q)
SLOPE = np.log((1 - Q) / Q)                                 # first-order answer of cut o; cut e has 0
SPREAD = np.sqrt(Q * (1 - Q)) * SLOPE                       # of the matter's own price, for one region

# ================================================================ 1
print("1. The formula")


def entropy_formula(logw, loga, logk):
    """Mean entropy of sum_j p_j |x_j><x_j| with random x_j in K dimensions, for large K.
    Classes of equal p_j: total weight exp(logw), log p_j = loga. From the Marchenko-Pastur equation:
    S = sum w (-a - softplus(l0 - a)) + g0/2 - (1/2 g0) int_0^inf g(l0 + x)^2 exp(-x) dx,
    g(l) = sum w / (1 + exp(a - l)),   l0 from g(l0) = K exp(l0)."""
    keep = logw > logw.max() - 45
    w, a = np.exp(logw[keep]), loga[keep]
    w = w / w.sum()

    def excess(l):                      # log of sum w / (exp(l) + p) minus log K
        v = np.log(w) - np.logaddexp(l, a)
        return np.logaddexp.reduce(v) - logk
    lo, hi = min(a.min(), -logk) - 60, max(a.max(), -logk) + 60
    if excess(lo) < 0:                  # fewer states than K, apart from a weight below exp(-45): all are told apart
        return float(-(w * a).sum())
    l0 = brentq(excess, lo, hi, xtol=1e-13, rtol=1e-15)
    x, dx = np.linspace(0, 40, 1601, retstep=True)
    g = np.array([(w * expit(l0 + t - a)).sum() for t in x])
    f = g ** 2 * np.exp(-x)
    integral = dx / 3 * (f[0] + f[-1] + 4 * f[1:-1:2].sum() + 2 * f[2:-1:2].sum())
    return float((w * (-a - np.logaddexp(0, l0 - a))).sum() + g[0] / 2 - integral / (2 * g[0]))


def side(n, eps=0., changed=None, answer=0.):
    """Entropy of the side for n regions with one common outcome. `changed` regions have odds q + eps.
    `answer`: what cut o gains in price, for each changed region."""
    changed = n if changed is None else changed
    still = n - changed

    def binomial(k, q):
        m = np.arange(k + 1)
        s = np.sqrt(k * q * (1 - q)) * 13 + 30
        m = m[abs(m - k * q) <= s]
        lp = m * np.log(q) + (k - m) * np.log(1 - q)
        return gammaln(k + 1) - gammaln(m + 1) - gammaln(k - m + 1) + lp, lp
    w1, p1 = binomial(changed, Q + eps)
    w2, p2 = binomial(still, Q)
    logw = np.add.outer(w1, w2).ravel()
    loga = np.add.outer(p1, p2).ravel() - n * np.log(DO) - changed * answer
    return entropy_formula(logw, loga, n * np.log(DE))


def side_exact(n, eps, draws):
    """The same with a real random outcome."""
    r = np.ones(1)
    for _ in range(n):
        r = np.kron(r, [Q + eps, 1 - Q - eps])
    p = np.kron(r, np.ones(DO ** n) / DO ** n)
    out = []
    for _ in range(draws):
        m = (RNG.normal(size=(DE ** n, p.size)) + 1j * RNG.normal(size=(DE ** n, p.size))) * np.sqrt(p)
        s = np.linalg.eigvalsh(m @ m.conj().T)
        s = s[s > 1e-14] / s.sum()
        out.append(-(s * np.log(s)).sum())
    return np.mean(out)


dev = [max(abs(side_exact(n, e, d) - side(n, e)) for e in (-.05, 0, .08)) for n, d in ((3, 40), (4, 12), (5, 4))]
check("entropy from the formula = entropy with real random outcomes", max(dev) < .02,
      ", ".join(f"{n} regions: {x:.4f}" for n, x in zip((3, 4, 5), dev)))
check("   two equal cuts without matter: half a unit is missing, as Page found",
      abs(entropy_formula(np.zeros(1), np.array([-50.]), 50. - 1e-9) - 49.5) < 1e-3)

# ================================================================ 2
print("2. Stiff net")
G0 = np.log(DE)
sizes = (100, 1000, 10000)
missing = {n: n * G0 - side(n) for n in sizes}
check("the missing amount in the tie grows like the root of the number of regions, with the predicted factor",
      all(abs(missing[n] / np.sqrt(n) / (SPREAD / np.sqrt(2 * np.pi)) - 1) < 4 / np.sqrt(n) for n in sizes),
      ", ".join(f"{n}: {m:.1f}" for n, m in missing.items()))
over, under = [], []
for n in sizes:
    for eps in (n ** (-1 / 3), -n ** (-1 / 3)):
        if 0 < Q + eps < .5:
            rule = n * min(G0, np.log(DO) + h(Q + eps))
            s = side(n, eps)
            over.append(s - rule)
            under.append((rule - s) / np.sqrt(n))
check("the smallest cut decides, with ordinary entropy, also for changes of size N^(-1/3)",
      max(over) < 1e-6 and max(under) < 1, f"largest excess {max(over):.2f}, largest shortfall {max(under):.2f} roots of N")
both, cost = [], []
for n in sizes[1:]:
    eps = n ** (-1 / 3)
    both.append(side(n, eps) + side(n, -eps) - 2 * side(n))
    cost.append(n * eps ** 2 / (Q * (1 - Q)))
power = np.log(both[1] / both[0]) / np.log(10)
check("a change in all regions and its opposite add up to far less than twice nothing: the gap grows faster than its cost",
      both[1] < -2 * cost[1] and abs(power - 2 / 3) < .12 and both[1] / cost[1] < both[0] / cost[0],
      f"{both[0]:.0f}, {both[1]:.0f} against {cost[0]:.0f}, {cost[1]:.0f}; power {power:.2f}")
single = []
for n in sizes:
    eps = .05
    single.append(side(n, eps, 1) + side(n, -eps, 1) - 2 * side(n))
check("   for a change in ONE region quantum theory forbids that, and it does not happen",
      all(-eps ** 2 / (Q * (1 - Q)) <= x <= 1e-7 for x in single), ", ".join(f"{x:.4f}" for x in single))
one = [(side(n, .01, 1) - side(n, -.01, 1)) / .02 / SLOPE for n in sizes]
check("   one region alone feels the average of the two cuts", all(abs(x - .5) < .1 for x in one),
      ", ".join(f"{x:.2f}" for x in one))


def defect(n, eps, answer=0.):
    """How far the effect of n changes is from n times the effect of one, for each region."""
    s0 = side(n)
    return (n * (side(n, eps, 1, answer) - s0) - (side(n, eps, None, answer) - s0)) / n


d = {n: defect(n, .05) for n in sizes}
check("far-apart changes do not add up: what is lost for each region does not go away with their number",
      all(x > .3 * .05 * SLOPE for n, x in d.items() if n >= 1000) and d[10000] > .9 * d[1000],
      ", ".join(f"{n}: {x:.3f}" for n, x in d.items()) + f", half the slope difference: {.05 * SLOPE / 2:.3f}")

# ================================================================ 3
print("3. Loose net")
exact1 = np.mean([side_exact(1, 0, 4000) for _ in range(3)])
check("a region with its own outcome misses a fixed amount, so the total grows with the number of regions",
      .2 < G0 - exact1 < .6, f"{G0 - exact1:.2f} for each region")
eps = .05
r0, r1, r2 = (np.mean([side_exact(1, x, 6000) for _ in range(3)]) for x in (0, eps, -eps))
check("   that hides the difference between the cuts completely", (G0 - r0) > 3 * eps * SLOPE,
      f"missing {G0 - r0:.2f}, difference {eps * SLOPE:.2f}")

# ================================================================ 4
print("4. Blocks of every size")
table, holds = {}, True
for b in (10, 30, 100, 300, 1000, 3000):
    s0 = side(b)
    miss = (b * G0 - s0) / b
    lost = [abs(defect(b, x)) for x in (eps, -eps)]
    curve = eps ** 2 / (Q * (1 - Q)) + max(abs(h(Q + x) - h(Q) - x * SLOPE) for x in (eps, -eps))
    holds &= eps * SLOPE <= 2 * miss + sum(lost) + 2 * curve
    table[b] = (miss, max(lost))
check("the inequality of the proof: difference of the cuts <= what is missing + what does not add up + second order", holds)
check("sharp nets do not add up, and nets that add up are not sharp",
      all(max(m, l) > .2 * eps * SLOPE for m, l in table.values())
      and table[10][0] > 5 * table[3000][0] and table[3000][1] > 3 * table[10][1],
      "; ".join(f"{b}: {m:.3f}/{l:.3f}" for b, (m, l) in table.items()))

# ================================================================ 5
print("5. A net that answers")


def right_answer(eps):
    """Cut o gains in price what its matter loses in entropy."""
    return h(Q) - h(Q + eps)


res = {}
for part in (0, .5, 1, 1.5):
    n = 10000
    a = part * right_answer(eps)
    a2 = part * right_answer(-eps)
    res[part] = max(abs(defect(n, eps, a)), abs(defect(n, -eps, a2)))
check("with the full answer far-apart changes add up again", res[1] < .1 * res[0] and res[1] < .05 * eps * SLOPE,
      ", ".join(f"{p:.0%}: {x:.4f}" for p, x in res.items()))
check("   half the answer or one and a half does not do it", res[.5] > 5 * res[1] and res[1.5] > 5 * res[1])
sharp = [(n * G0 - side(n, eps, None, right_answer(eps))) / n for n in sizes]
check("   and the rule stays sharp: what is missing for each region goes to zero",
      sharp[0] > 2 * sharp[1] > 4 * sharp[2] and sharp[2] < .01, ", ".join(f"{x:.4f}" for x in sharp))

print(f"{sum(PASS)}/{len(PASS)} checks passed")
sys.exit(0 if all(PASS) else 1)
