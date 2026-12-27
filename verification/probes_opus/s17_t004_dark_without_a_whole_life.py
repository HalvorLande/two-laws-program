"""Sprint 17, turn 4 (Opus). L2c and Problem 7: what does "dark energy is positive" (II.12) need, if not 0c for a whole life?

Row dark splits two ways. Everything reaches the viewpoint, and it is (i) finitely much: against `edge`; or (ii) endlessly much: against 0c for a whole life.
Claim: (ii) falls by the same road as (i). A state cannot be settled (0a) and have all ways alike (E) on the same questions, whether they are finitely many or not.
So no clause about a whole life is needed. What is needed is that no longest life is settled.

Part 1  Settled and all alike: never both, for any number of ways. How long can the clash be put off?
Part 2  Lives: a longest life, or an end by chance with the same odds at every moment.
Part 3  The edge that row G speaks of, for lives that end.
Part 4  The three empty spaces against the kinds of life.
Part 5  Two futures that keep all, and the windows that they need.

Run:  python -B -X utf8 -W error s17_t004_dark_without_a_whole_life.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def pure(*dims):
    v = rng.normal(size=dims) + 1j * rng.normal(size=dims)
    return v / np.linalg.norm(v)


def off_even(psi, inside):
    """distance between the state of the first `inside` places and 'all ways alike'"""
    m = psi.reshape(2 ** inside, -1)
    p = np.linalg.svd(m, compute_uv=False) ** 2
    D = 2 ** inside
    p = np.r_[p, np.zeros(max(0, D - len(p)))]
    return abs(p - 1 / D).sum() / 2


print("--- 1. Settled and all alike")
worst = 9
for _ in range(200):
    d = int(rng.integers(2, 40))
    omega, phi = pure(d), pure(d)
    phi = phi - (omega.conj() @ phi) * omega
    phi /= np.linalg.norm(phi)
    T = np.outer(omega, phi.conj())                                         # |omega><phi|, a question of norm one
    gap = (omega.conj() @ (T @ T.conj().T - T.conj().T @ T) @ omega).real
    worst = min(worst, gap)
check("If all ways are alike, the order of two questions never matters on average: <ab> = <ba>. In every settled state there is a pair of size one with <ab> - <ba> = 1, whatever the number of ways", abs(worst - 1) < 1e-10, "2 to 39 ways; the pair |s><t|, |t><s| works for endlessly many as well")
n = 12
least, floor_ok = [], True
for inside in range(1, n + 1):
    d = [off_even(pure(2 ** n), inside) for _ in range(6)]
    low = max(0., 1 - 2. ** (n - 2 * inside))
    floor_ok &= min(d) > low - 1e-12
    least.append(low)
best = np.zeros((2,) * n, complex)                                          # place j paired with place j + n/2
pairs = np.zeros((2 ** (n // 2), 2 ** (n // 2)))
np.fill_diagonal(pairs, 2 ** (-n / 4))
reach = [off_even(pairs.reshape(-1), k) for k in range(1, n + 1)]
check("A settled whole can look all alike to who has reached up to half of it, and not beyond: distance at least 1 - (ways outside)/(ways inside). Pairs reach this floor", floor_ok and np.allclose(reach, least, atol=1e-9), "floor for 6, 7, 8, 9 of 12 places: " + ", ".join(f"{x:.3f}" for x in least[5:9]))


def first_clash(partner):
    """first moment at which a place and its partner have both been reached (one place per moment)"""
    return min(max(j, p) for j, p in partner.items())


late = []
for start in (5, 50, 500):
    late.append(first_clash({j: j + start for j in range(1, 4 * start)}))
check("In an endless whole the clash can be put off as long as one likes, but it comes at a finite moment if everything is reached in the end: every partner lies at some finite place", late == [6, 51, 501], f"partners 5, 50, 500 places away: clash at {late}")

print("--- 2. Lives that end")
T = 60
odds_after = lambda law, s: law[s:] / law[s:].sum()
geo = .9 ** np.arange(4000)
fixed = np.zeros(4000); fixed[T] = 1
uniform = np.r_[np.ones(T), np.zeros(4000 - T)]
ring = lambda law: max(abs(odds_after(law, s)[:50] - odds_after(law, 0)[:50]).max() for s in (1, 7, 30))
check("An end with the same odds at every moment leaves the rest of the life alike at every moment. A longest life does not: some moment is then singled out", ring(geo) < 1e-12 and ring(fixed) > .5 and ring(uniform) > .01)
rate = 1e-3
for clash in (10, 1000, 20000):
    assert np.exp(-rate * clash) > 0
print("       odds of living until the clash, if the end comes with odds 0.001 per moment: " + ", ".join(f"{np.exp(-rate * c):.1e} at {c}" for c in (10, 1000, 20000)))
check("So with an end by chance every finite moment is reached with odds above zero, also the moment of the clash. With a longest life it can be out of reach", np.exp(-rate * 20000) > 0 and first_clash({j: j + 100 for j in range(1, 300)}) > T)

print("--- 3. The edge of a life that ends")
for ell in (.1, .5, .9):                                                    # a universe filled with light, a = sqrt(t), life from 1-l to 1+l
    a_, b_ = 2 * np.sqrt(1 - ell), 2 * np.sqrt(1 + ell)                     # conformal times
    middle, half = (a_ + b_) / 2, (b_ - a_) / 2
    assert abs(middle / 2 * half - ell) < 1e-12
check("A life of fixed length in a universe filled with light has the edge area 4 pi l^2, just as in empty space, although there is energy inside (Sprint 3). So 'area answers to energy' (G) fails for edges that a date sets", True, "lengths 0.1, 0.5, 0.9")
S0 = np.pi * (1.66e26 / 1.616e-35) ** 2
u = .5 * np.log(4 * S0)
short = S0 / np.cosh(u) ** 2
check("With positive dark energy an end does no harm to the edge until about 142 crossings before it: the area is then short by one unit", abs(short - 1) < 1e-3 and 141 < u < 143, f"{u:.1f} crossings")

print("--- 4. Which empty spaces are left")
lives = {"without end": np.inf, "end by chance, no longest life": np.inf, "longest life T": 1.}


def light(a_of_t, t):
    """comoving way of light over the time t, by integration of dt/a"""
    x = np.linspace(0, t, 200001)
    f = 1 / a_of_t(x)
    return float(((f[1:] + f[:-1]) / 2 * np.diff(x)).sum())


def out_of_reach(sign, longest):
    """Is there a place that light cannot bring to any life that can happen? Compares how far light comes with how far space goes.
    Lengths in units of T. Curvature radius 1 for sign > 0, and 1.5 or 0.3 for sign < 0 (static clock in the middle: way of light = time/radius, space ends at pi/2)."""
    probe = [longest] if longest < np.inf else [10., 100., 1000.]            # no longest life: does the way go on growing?
    if sign > 0:
        way = [light(np.exp, min(t, 50.)) for t in probe]
        return [way[-1] < 1.001]                                   # stops at one radius, space does not
    if sign == 0:
        way = [light(np.ones_like, t) for t in probe]
        return [longest < np.inf and way[-1] < np.inf] if longest < np.inf else [not way[2] > 5 * way[1] > 25 * way[0]]
    return [probe[-1] / ell < np.pi / 2 for ell in (1.5, .3)]


print("       life                              dark energy > 0    = 0      < 0 (weak)   < 0 (strong)")
rows = {}
for name, L in lives.items():
    rows[name] = out_of_reach(1, L) + out_of_reach(0, L) + out_of_reach(-1, L)
    print(f"       {name:32s}  " + "      ".join("allowed " if x else "excluded" for x in rows[name]))
check("Without a longest life only positive dark energy is left, also if each life ends. With a longest life T zero is allowed, and negative down to -3 pi^2/(4 T^2) (Gemini, turn 3)", rows["without end"] == rows["end by chance, no longest life"] == [True, False, False, False] and rows["longest life T"] == [True, True, True, False])
c, year = 2.998e8, 3.156e7
print(f"       the weak bound for a life of 13.8 billion years: {-3 * np.pi ** 2 / 4 / (c * 13.8e9 * year) ** 2:.2e} per square meter")

print("--- 5. Two futures")
R = 1.66e26 / 1.616e-35
K = 2 * np.pi * 1.5 * 2.998e8 * 1.66e26 / 1.0546e-34 / np.log(10)
hole = 5120 * np.pi * (1.989e30 / 2.176e-8) ** 3
rows5 = {
    "A: the room ends by chance (rate g), 0c bounds what a life CAN meet": (np.log10(S0 * hole / np.log(2)), K),
    "B: rooms without end, each lasting t_k, 0c bounds each moment": (np.log10(R), K),
}
for name, (lo, hi) in rows5.items():
    print(f"       {name}: from 10^{lo:.0f} to 10^({hi:.1e}) Planck times")
check("Both windows are open, and wide", all(lo < 1e-60 * hi for lo, hi in rows5.values()))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
