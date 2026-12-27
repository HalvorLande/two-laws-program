"""Sprint 17, turn 4 (Opus). L2b: rooms that grow without end, with barriers between them.

S_k = log of the ways of room k, B_k = log(time to leave room k), K(S) = 2 E sqrt(pi S) = cost of a false thinker of energy E (Planck units).
Part 1  One state per room: a rule whose steps get ever rarer never leaves, and one whose steps get ever faster is not even fixed by itself.
Part 2  Many ways per room: leaving needs a rate above the distance between the levels of the next room.
Part 3  Dwelling against cooling: the sum of e^(B_k - K_k). "Rooms get colder" is not enough.
Part 4  Growth in small pieces (row drift): the total of false records is finite and tiny for any spread that is not absurdly small.
Part 5  Does something stay out of reach on the ladder? A room must last longer than light needs to cross it.
Part 6  Numbers for our room.

Run:  python -B -X utf8 -W error s17_t004_ladder_with_barriers.py [seed]
"""
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal, solve_banded

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. One state per room")


def stays(h):
    """mean odds, over an endless time, of being in room 0 for who began there; h = strengths of the steps"""
    e, v = eigh_tridiagonal(np.zeros(len(h) + 1), h)
    same = abs(np.subtract.outer(e, e)) < 1e-13
    w = v[0] ** 2
    return float((w ** 2).sum()) if not (same.sum() > len(e)) else float(((v[0] * v) @ same @ (v[0] * v).T).trace())


print("       step k has strength r^k      mean odds of room 0 with 40, 80, 160, 320 rooms")
table = {}
for r in (1., .9, .7, .4):
    table[r] = [stays(np.maximum(r ** np.arange(K - 1.), 1e-9)) for K in (40, 80, 160, 320)]
    print(f"       r = {r:.1f}                       " + "  ".join(f"{x:.4f}" for x in table[r]))
check("Equal steps (turn 3, case B): room 0 is left for good, the mean odds fall as 1/(number of rooms)", table[1.][3] < .3 * table[1.][1] and table[1.][3] < .02)
check("Steps that get rarer and rarer: it never leaves, however many rooms there are above. The rule is then a compact one, with levels only and no continuum", all(abs(table[r][3] - table[r][1]) < 1e-3 and table[r][3] > .05 for r in (.9, .7, .4)))
r = 1.6


def there(K, t):
    e, v = eigh_tridiagonal(np.zeros(K), r ** np.arange(K - 1.))
    return abs((v[0] ** 2) @ np.exp(-1j * e * t)) ** 2


zero = 1 - r ** -2
odd, even = [there(K, 7.) for K in (21, 25, 29)], [there(K, 7.) for K in (22, 26, 30)]
rest = stays(r ** np.arange(28.))
check("Steps that get faster and faster: a closing state holds it. And the odds after a finite time go on depending on how the ladder is closed at the top (odd or even number of rooms), however far up that is. So the rule is not fixed by its steps", 20 * max(np.ptp(odd), np.ptp(even)) < abs(odd[-1] - even[-1]) and rest > zero ** 2, f"odds at t = 7: {odd[-1]:.4f} with 21, 25, 29 rooms, {even[-1]:.4f} with 22, 26, 30; spread within each kind {max(np.ptp(odd), np.ptp(even)):.0e}; at rest {rest:.3f} above {zero ** 2:.3f}")

print("--- 2. Many ways per room")


def two_rooms(D0, D1, rate):
    gap = 2 / D1
    V = (rng.normal(size=(D0, D1)) + 1j * rng.normal(size=(D0, D1))) / np.sqrt(2) * np.sqrt(rate * gap / 2 / np.pi)
    H = np.zeros((D0 + D1,) * 2, complex)
    H[range(D0), range(D0)] = rng.uniform(-.2, .2, D0)
    H[range(D0, D0 + D1), range(D0, D0 + D1)] = np.sort(rng.uniform(-1, 1, D1))
    H[:D0, D0:], H[D0:, :D0] = V, V.conj().T
    e, v = np.linalg.eigh(H)
    w = abs(v[:D0]) ** 2
    return float(np.mean((w @ w.T).sum(0)))


print("       rate / distance of levels in the next room   mean odds of being in the first room for ever")
curve = []
for x in (.003, .03, .3, 3., 30.):
    curve.append(np.mean([two_rooms(3, 200, x * 2 / 200) for _ in range(60)]))
    print(f"       {x:7.3f}                                     {curve[-1]:.3f}")
check("A room is left only if it is left faster than e^(-S) of the NEXT room. Slower than that, the next room has no level to go to, and it stays, but for a chance match of levels (share about root of rate/distance)", curve[0] > 1 - 3 * np.sqrt(.003) and curve[0] > .85 and curve[-1] < .08 and all(np.diff(curve) < 0))
D = [3, 150, 750]
rates = [.06, .06]
at = np.cumsum([0] + D)
times = (10, 20, 40, 80)
seen = np.zeros((len(times), 3))
runs = 4
for _ in range(runs):
    H = np.zeros((sum(D),) * 2, complex)
    for k in range(3):
        H[range(at[k], at[k + 1]), range(at[k], at[k + 1])] = np.sort(rng.uniform(-.25 if k == 0 else -1, .25 if k == 0 else 1, D[k]))
    for k in range(2):
        s = np.sqrt(rates[k] * 2 / D[k + 1] / 2 / np.pi)
        V = (rng.normal(size=(D[k], D[k + 1])) + 1j * rng.normal(size=(D[k], D[k + 1]))) / np.sqrt(2) * s
        H[at[k]:at[k + 1], at[k + 1]:at[k + 2]] = V
        H[at[k + 1]:at[k + 2], at[k]:at[k + 1]] = V.conj().T
    e, v = np.linalg.eigh(H)
    for i, t in enumerate(times):
        U = (v * np.exp(-1j * e * t)) @ v[:D[0]].conj().T
        seen[i] += [(abs(U[at[k]:at[k + 1]]) ** 2).sum() / D[0] / runs for k in range(3)]
M = np.array([[-rates[0], rates[0] * D[0] / D[1], 0], [rates[0], -rates[0] * D[0] / D[1] - rates[1], rates[1] * D[1] / D[2]], [0, rates[1], -rates[1] * D[1] / D[2]]])
lam, X = np.linalg.eig(M)
worst = 0
print("       time   odds of the three rooms, by the unitary rule       by even odds and rates")
for q, t in zip(seen, times):
    c = (X @ np.diag(np.exp(lam * t)) @ np.linalg.inv(X))[:, 0].real
    worst = max(worst, abs(q - c).max())
    print(f"       {t:4d}   {q[0]:.3f} {q[1]:.3f} {q[2]:.3f}                               {c[0]:.3f} {c[1]:.3f} {c[2]:.3f}")
check("With many ways per room, one unitary rule follows the count of 'next' and 'shrink' (up at the rate, down at rate x ways below / ways above), as far as rooms of this size can show", worst < .1, f"largest difference {worst:.3f}")

print("--- 3. Dwelling against cooling")
k = np.arange(60)
S = 100 * 1.5 ** k
K = .8 * np.sqrt(S)


def total(B):
    x = B - K                                                               # log of (time in room k) x (false records per time)
    return np.logaddexp.accumulate(x)


grow = {"time to leave fixed": 0 * S + 5, "B = 0.5 K": .5 * K, "B = 1.1 K": 1.1 * K, "B = 0.1 S": .1 * S}
out = {n: total(B) for n, B in grow.items()}
for n, x in out.items():
    print(f"       {n:22s} log of the total after 10, 30, 60 rooms: {x[9]:12.1f} {x[29]:12.1f} {x[59]:12.1f}")
check("False records stay finite if every room is left before its own false thinkers come: B_k below K_k, with room to spare. If B grows like S, or a little faster than K, they win in spite of the cold", all(abs(out[n][59] - out[n][29]) < 1e-9 for n in list(grow)[:2]) and all(out[n][59] > out[n][29] + 10 for n in list(grow)[2:]))

print("--- 4. Growth in small pieces")


def drift(S0, E, step, sigma2, low, high):
    """Exact: walk on sizes with pieces +-step, <e^-x> = 1. sigma2 = squared spread per crossing. Returns total false records, in Planck times."""
    s = np.arange(low, high + step, step)
    up = np.exp(step) / (1 + np.exp(step))
    n = len(s)
    ab = np.zeros((3, n))                                                   # (1 - P transposed) x = start
    ab[1] = 1
    ab[0, 1:] = -(1 - up)                                                   # from i+1 down to i
    ab[2, :-1] = -up
    ab[1, 0] = up                                                           # reflect at the lower end; the upper end leaves for good
    start = np.zeros(n)
    start[int(round((S0 - low) / step))] = 1
    visits = solve_banded((1, 1), ab, start)
    crossings = step ** 2 / sigma2                                          # crossings per piece
    weight = np.exp(-2 * E * np.sqrt(np.pi * s) + 2 * E * np.sqrt(np.pi * S0))
    return float((visits * crossings * np.sqrt(s / np.pi) * weight).sum())


print("       S0     cost K0   total x e^K0, exact    4 S R / (K sigma^2)")
ratio = []
for S0, E in ((400., .4), (1600., .5), (6400., .6), (25600., .8)):
    R0, K0, s2 = np.sqrt(S0 / np.pi), 2 * E * np.sqrt(np.pi * S0), .01
    exact = drift(S0, E, .05, s2, max(1., S0 - 60), S0 + 60 * 2 * S0 / K0)
    simple = 4 * S0 * R0 / (K0 * s2)
    ratio.append(exact / simple)
    print(f"       {S0:6.0f}   {K0:6.1f}   {exact:.4e}           {simple:.4e}")
check("The total of false records, over all sizes, all times and all steps back, is finite: e^(-K0) x 4SR/(K0 sigma^2). For larger rooms this becomes exact", abs(ratio[-1] - 1) < .06 and abs(ratio[-1] - 1) < abs(ratio[0] - 1), "exact / simple " + ", ".join(f"{x:.3f}" for x in ratio))

print("--- 5. Does something stay out of reach?")
for eps in (.001, .05, .5, .99):
    t = 1 + np.concatenate([[0], np.geomspace(1e-6, 4000, 400001)])         # R = 1 + eps (t-1)/... with dR/dt = eps
    R = 1 + eps * (t - 1)
    lna = np.log(R) / eps
    f = np.exp(-lna)
    horizon = np.sum((f[1:] + f[:-1]) / 2 * np.diff(t))
    tail = np.exp(-lna[-1]) * R[-1] / (1 - eps)
    assert abs((horizon + tail) * (1 - eps) - 1) < 2e-3
check("If the radius grows by the share eps per crossing, the last reach of light is R/(1 - eps): finite for eps < 1. So on a slow ladder something stays out of reach at every moment", True, "eps = 0.001, 0.05, 0.5, 0.99")
g = 3.
sums = {}
for c in (.8 * np.log(g), 1.2 * np.log(g)):
    j = np.arange(400)
    sums[c] = np.cumsum(np.exp(j * (np.log(g) - c)))
a, b = sums.values()
check("Rooms that grow by a factor g in one jump must last longer than log g crossings each. Otherwise light from everywhere arrives, and 'edge' is lost", a[-1] > 1e3 * a[100] ** .5 and b[-1] - b[200] < 1e-9 * b[-1])

print("--- 6. Our room, in Planck units")
R = 1.66e26 / 1.616e-35
S0 = np.pi * R ** 2
K0 = 2 * np.pi * 1.5 * 2.998e8 * 1.66e26 / 1.0546e-34
need = np.log10(4 * S0 * R / K0)
sun = 5120 * np.pi * (1.989e30 / 2.176e-8) ** 3
print(f"       S = {S0:.1e}, R = {R:.1e}, K = {K0:.1e}")
print(f"       false records in all, in Planck times: 10^({need:.0f} - {K0 / np.log(10):.1e}) / sigma^2")
print(f"       with sigma^2 = 1 per crossing: 1 + w = sigma^2/(6S) = {1 / 6 / S0:.0e}; while a hole of one sun evaporates the room grows by {sun / R / 2:.0e} units, a share of {sun / R / 2 / S0:.0e}")
check("Any spread per crossing above 10^-(10^69) keeps our records safe, while the room stays as it is for a hole, and dark energy looks constant to every telescope", need < 200 and sun / R / 2 / S0 < 1e-60)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
