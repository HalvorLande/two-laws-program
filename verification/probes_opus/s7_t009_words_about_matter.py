"""Sprint 7, turn 9. What finitely many ways and three forces say about matter.

Part 1  In a finite world nothing can come up from below. So right-going and left-going charges balance: q^2 on a line, q^3 in space.
Part 2  One family of quarks and leptons obeys all the balances. How special is it?
Part 3  Which numbers can be kept exactly? At most as many baryons as there are families are safe.
Part 4  What that changes in turn 3.

Run:  python -B -X utf8 -W error s7_t009_words_about_matter.py      (about 2 seconds)
"""
import itertools
import math
from fractions import Fraction as Fr

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Nothing comes up from below")
rng = np.random.default_rng(9)
up_down = []
k = np.linspace(0, 2 * np.pi, 20001)
for _ in range(200):                                                               # one kind on a line, any rule that reaches 5 places at most
    t = rng.normal(size=5) + 1j * rng.normal(size=5)
    band = 2 * sum((t[r] * np.exp(1j * k * (r + 1))).real for r in range(5)) + rng.normal()
    s = np.sign(band)
    up_down.append((int((np.diff(s) > 0).sum()), int((np.diff(s) < 0).sum())))
check("On a line, with a rule that reaches a few places: as many kinds of waves go right as left, in 200 worlds", all(a == b for a, b in up_down) and max(a for a, _ in up_down) >= 3, f"up to {max(a for a, _ in up_down)} each way")
reach = [abs((k[:-1] - np.pi) @ np.exp(1j * k[:-1] * r)) / 20000 for r in (1, 10, 100)]
check("Waves that go one way only need a rule that reaches everywhere: its strength falls like 1 / distance", all(abs(x * r - 1) < .02 for x, r in zip(reach, (1, 10, 100))), ", ".join(f"{x:.4f}" for x in reach))
charge = [np.diag([0., 1.]), np.diag([0., 2., 5.])]
worst = 0.
for a in charge:                                                                   # two numbers at one place never fail to commute by a fixed amount
    for _ in range(50):
        b = rng.normal(size=a.shape) + 1j * rng.normal(size=a.shape)
        b = b + b.conj().T
        worst = max(worst, abs(np.trace(a @ b - b @ a)))
check("With finitely many ways two numbers cannot fail to commute by a fixed amount: the sum over all ways of the misfit is 0", worst < 1e-12)

L = 12
sx, sy, sz, I2 = np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1.]).astype(complex), np.eye(2)


def space(kz, whole):
    """Two sheets of waves in three dimensions, that meet at two points, with `whole` units of flux along z through L x L places."""
    B = 2 * np.pi * whole / L ** 2
    H = np.zeros((L * L, 2, L * L, 2), complex)
    at = lambda x, y: (x % L) * L + y % L
    for x in range(L):
        for y in range(L):
            i = at(x, y)
            H[i, :, i, :] += (np.cos(kz) + 2) * sz
            px = np.exp(-1j * B * L * y) if x == L - 1 else 1.
            for j, phase, hop in ((at(x + 1, y), px, -(sz - 1j * sx) / 2), (at(x, y + 1), np.exp(1j * B * x), -(sz - 1j * sy) / 2)):
                H[j, :, i, :] += phase * hop
                H[i, :, j, :] += np.conj(phase) * hop.conj().T
    return H.reshape(2 * L * L, 2 * L * L)


below = {}
for whole in (1, 2, 3):
    val = {z: np.linalg.eigvalsh(space(z, whole)) for z in (.4, 2.7, -2.7, -.4)}
    assert all(np.allclose(space(z, whole), space(z, whole).conj().T) for z in (.4,))
    below[whole] = [int((v < 0).sum()) for v in val.values()]
jumps = {w: (b[1] - b[0], b[3] - b[2]) for w, b in below.items()}
check("In space, with 1, 2 or 3 units of flux: 1, 2 or 3 rows of waves come up at one point, and as many go down at the other", all(abs(j[0]) == w and j[0] == -j[1] for w, j in jumps.items()), str(jumps))

print("--- 2. One family")
# left-handed kinds: colours, partners under the weak force, colour or anticolour, hypercharge
FAMILY = {"Q": (3, 2, 1, Fr(1, 6)), "u": (3, 1, -1, Fr(-2, 3)), "d": (3, 1, -1, Fr(1, 3)), "L": (1, 2, 0, Fr(-1, 2)), "e": (1, 1, 0, Fr(1))}


def balance(kinds):
    k = list(kinds)
    return {"colour x3": sum(w * s for c, w, s, y in k), "doublets odd": sum(c for c, w, s, y in k if w == 2) % 2,
            "weak, weak, y": sum(c * y for c, w, s, y in k if w == 2), "colour, colour, y": sum(w * y for c, w, s, y in k if c == 3),
            "y": sum(c * w * y for c, w, s, y in k), "y x3": sum(c * w * y ** 3 for c, w, s, y in k)}


check("The known family passes all six", all(v == 0 for v in balance(FAMILY.values()).values()))
check("Without the leptons it fails, and without the quarks too", any(balance([FAMILY[x] for x in "Qud"]).values()) and any(balance([FAMILY[x] for x in "Le"]).values()))
KIND = {"Q": (3, 2, 1), "Q'": (3, 2, -1), "q": (3, 1, 1), "q'": (3, 1, -1), "L": (1, 2, 0), "e": (1, 1, 0)}


def loads(names):
    d = [KIND[m] for m in names]
    if sum(w * s for _, w, s in d) or sum(c for c, w, _ in d if w == 2) % 2 or not (any(c == 3 for c, _, _ in d) and any(w == 2 for _, w, _ in d)):
        return []
    size = np.array([c * w for c, w, _ in d], float)
    rows = np.array([[c if w == 2 else 0 for c, w, _ in d], [w if c == 3 else 0 for c, w, _ in d], size], float)
    _, sv, vt = np.linalg.svd(rows)
    free = vt[(sv > 1e-9).sum():]
    cube = lambda y: (size * y ** 3).sum()
    if len(free) == 1:
        return [free[0]] if abs(cube(free[0])) < 1e-9 else []
    if len(free) != 2:
        return ["many"] if len(free) else []
    p = np.polyfit([-2, -1, 1, 2], [cube(free[0] * t + free[1]) for t in (-2, -1, 1, 2)], 3)
    if np.allclose(p, 0, atol=1e-9):
        return ["many"]
    p = np.where(abs(p) < 1e-9, 0, p)
    out = [free[0] * z.real + free[1] for z in np.roots(np.trim_zeros(p, "f")) if abs(z.imag) < 1e-7]
    return out + ([free[0]] if p[0] == 0 else [])


def bare(names, y):
    """No two kinds could join and get heavy without the weak force being broken."""
    d = [KIND[m] for m in names]
    pair = any(d[i][:2] == d[j][:2] and d[i][2] == -d[j][2] and abs(y[i] + y[j]) < 1e-6 for i, j in itertools.combinations(range(len(d)), 2))
    return not pair and not any(d[i] == (1, 1, 0) and abs(y[i]) < 1e-6 for i in range(len(d)))


found, many = {}, []
for n in (2, 3, 4, 5):
    for names in itertools.combinations_with_replacement(KIND, n):
        for y in loads(names):
            if isinstance(y, str):
                many.append(names)
            elif bare(names, y / abs(y).max()):
                z = y / abs(y).max()
                z = z * np.sign(z[np.argmax(abs(z) > 1e-6)])
                found.setdefault(names, set()).add(tuple(np.round(z, 4) + 0.))
mirror = lambda m: any(KIND[a][:2] == KIND[b][:2] and KIND[a][2] == -KIND[b][2] for a, b in itertools.combinations(m, 2))
members = lambda m: sum(KIND[a][0] * KIND[a][1] for a in m)
old_paired = all(any(KIND[a][:2] == KIND[b][:2] and KIND[a][2] == -KIND[b][2] for a, b in itertools.combinations(m, 2)) for m in many)
twin = [(3, 2, 1, Fr(1)), (3, 2, 1, Fr(-1)), (3, 2, -1, Fr(2)), (3, 2, -1, Fr(-2))]
heavy = any(a[0] == b[0] and a[1] == b[1] and a[2] == -b[2] and a[3] == -b[3] for a, b in itertools.combinations(twin, 2))
check("Four kinds of quark pairs with 1, -1, 2, -2 pass all six as well, and no two can join. Found by the first fresh reader: I had left it out", old_paired and not any(balance(twin).values()) and not heavy and sum(c * w for c, w, _, _ in twin) == 24)
five = {n: v for n, v in found.items() if len(n) == 5}
known = tuple(float(np.round(f, 4)) for f in (1 / 6, -2 / 3, 1 / 3, -1 / 2, 1))
flat = {tuple(sorted(y)) for v in five.values() for y in v}
small = {}                                                                            # all sets with up to 15 members, however many kinds
for n in range(2, 16):
    for names in itertools.combinations_with_replacement(KIND, n):
        d = [KIND[m] for m in names]
        if members(names) > 15 or sum(w * s for _, w, s in d) or sum(c for c, w, _ in d if w == 2) % 2 or not (any(c == 3 for c, _, _ in d) and any(w == 2 for _, w, _ in d)):
            continue
        small[names] = members(names)
forced = lambda m: (m.count("Q") == m.count("Q'") == 1) or (m.count("q") == m.count("q'") == 1 and not {"Q", "Q'"} & set(m))   # one quark kind and one mirror kind: the balance with the force makes them join
left = sorted(m for m in small if not forced(m))
check("Up to 15 members, however many kinds: but for sets in which a pair is forced to join, only the family with and without its positron is left", left == sorted([("Q", "q'", "q'", "L"), ("Q'", "q", "q", "L"), ("Q", "q'", "q'", "L", "e"), ("Q'", "q", "q", "L", "e")]), f"{len(small)} sets that colour and Witten allow, {len(left)} left")
ring = np.roll(np.eye(12), 1, axis=0)                                               # one step of time: everything moves one place to the right
turn = sum(np.angle(np.exp(2j * np.pi / 400)) for _ in range(400)) / (2 * np.pi)     # its determinant when the flux grows by one unit
link = lambda f: np.diag([np.exp(2j * np.pi * f)] + [1] * 11) @ ring
wind = sum(np.angle(np.linalg.det(link((j + 1) / 400)) / np.linalg.det(link(j / 400))) for j in range(400)) / (2 * np.pi)
check("But if time has steps, a rule on a line can move everything to the right. It reaches one place, has finitely many ways, and right less left is 1 (found by the sixth fresh reader)", np.allclose(ring @ ring.T, np.eye(12)) and abs(wind - turn) < 1e-9 and abs(wind - 1) < 1e-9, f"{wind:.3f}")
PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def one_step(k):
    d0, d = np.cos(k).sum() - 2, np.sin(k)
    return (d0 * np.eye(2) - 1j * np.tensordot(d, PAULI, 1)) / math.sqrt(d0 ** 2 + d @ d)


hands = {0: 0, 1: 0}
for corner in np.ndindex(2, 2, 2):
    k0 = np.pi * np.array(corner)
    sign = one_step(k0)[0, 0].real
    slope = np.array([[np.trace(1j * sign * (one_step(k0 + h) - one_step(k0 - h)) / 2e-5 @ PAULI[j]).real / 2 for j in range(3)] for h in 1e-5 * np.eye(3)])
    hands[int(sign < 0)] += int(np.sign(np.linalg.det(slope)))
check("In space too: a step whose reach falls off fast can have 1 left- or right-handed kind left over at angle 0, and 1 at half a turn", abs(hands[0]) == abs(hands[1]) == 1 and hands[0] == hands[1], str(hands))

K1, K3 = np.pi / 2, np.pi / 3                                                       # one kind with charge 1, one with 3, each with one left- and one right-handed long wave
node = lambda k, at, turn: np.sin(k[0]) * PAULI[0] + turn * np.sin(k[1]) * PAULI[1] + (np.cos(k[2]) - np.cos(at) + 2 - np.cos(k[0]) - np.cos(k[1])) * PAULI[2]


def with_sea(k, sea):                                                                # a sea of pairs with charge 2 takes the third kind into the first
    f = sea * (1 + np.sin(k[2])) / 2
    return np.block([[node(k, K1, 1), f * PAULI[1]], [f * PAULI[1], node(k - np.array([0, 0, K1 - K3]), K3, -1)]])


def left_over(sea):
    line = np.linspace(-np.pi, np.pi, 4001)
    low = np.array([np.sort(abs(np.linalg.eigvalsh(with_sea(np.array([0, 0, z]), sea))))[0] for z in line])
    out = []
    for j in range(1, 4000):
        if low[j] < 5e-3 and low[j] <= low[j - 1] and low[j] < low[j + 1]:
            k = np.array([0, 0, line[j]])
            e, v = np.linalg.eigh(with_sea(k, sea))
            p = v[:, np.argsort(abs(e))[:2]]
            grow = np.array([[np.trace(p.conj().T @ (with_sea(k + h, sea) - with_sea(k - h, sea)) @ p / 2e-5 @ s).real for s in PAULI] for h in 1e-5 * np.eye(3)])
            out.append((int(np.sign(np.linalg.det(grow))), round(np.trace(p.conj().T @ np.diag([1, 1, 3, 3]) @ p).real / 2)))
    return out


apart = left_over(.35)
check("If empty space is a sea of pairs that carry the number, the waves need not balance: what is left is one kind with charge 1 and one with charge 3 (found by the eighth fresh reader)", sorted(apart, key=lambda x: x[1]) == [(1, 1), (-1, 3)] and sum(h * q ** 3 for h, q in apart) == -26, str(apart))
def bent(k):                                                                         # found by the tenth fresh reader: whole charges, no steps, no sea, free waves
    return np.array([np.cos(k[0]) - np.cos(k[1]) + .05 * (1 + np.sin(k[2])), np.sin(k[0]) * np.sin(k[1]), np.cos(k[2]) + 2 - np.cos(k[0]) - np.cos(k[1])])


def turns(centre, far=.12, n=40):
    """How often the lower wave turns round when one goes once over a small ball about the centre."""
    t, f = np.linspace(1e-4, np.pi - 1e-4, n + 1), np.linspace(0, 2 * np.pi, 2 * n + 1)
    u = np.array([[np.linalg.eigh(np.tensordot(bent(centre + far * np.array([np.sin(a) * np.cos(b), np.sin(a) * np.sin(b), np.cos(a)])), PAULI, 1))[1][:, 0] for b in f] for a in t])
    around = [(u[:-1, :-1], u[1:, :-1]), (u[1:, :-1], u[1:, 1:]), (u[1:, 1:], u[:-1, 1:]), (u[:-1, 1:], u[:-1, :-1])]
    return np.angle(np.prod([(a.conj() * b).sum(-1) for a, b in around], axis=0)).sum() / (2 * np.pi)


from scipy.optimize import least_squares
corners_of = []
for x in (-.5, 0., .5):
    for y in (-.5, 0., .5):
        for z in (-1.6, 1.6):
            r = least_squares(bent, [x, y, z], xtol=1e-14, ftol=1e-14, gtol=1e-14)
            if np.linalg.norm(r.fun) < 1e-7 and not any(np.linalg.norm(r.x - q) < 5e-2 for q in corners_of):
                corners_of.append(r.x)
often = sorted(float(round(turns(q), 2)) for q in corners_of)
check("If long waves need not move as relativity says, one kind that turns round twice stands against two that turn round once, all with charge 1 (found by the tenth fresh reader)", len(often) == 3 and sorted(abs(x) for x in often) == [1, 1, 2] and abs(sum(often)) < .05, str(often))
twelve = [(3, 2, 1, Fr(0)), (3, 1, -1, Fr(1)), (3, 1, -1, Fr(-1))]
fails = {k for k, v in balance(twelve).items() if v}
check("One set with 12 members fails by Witten's rule alone: the number of weak pairs is odd (found by the second fresh reader)", fails == {"doublets odd"})
check("With five kinds only one set of loads is left, the known one. Else only its mirror image", flat == {tuple(sorted(known))} and set(five) == {("Q", "q'", "q'", "L", "e"), ("Q'", "q", "q", "L", "e")}, str(sorted(five)))
four = {n: v for n, v in found.items() if len(n) == 4}
check("With four kinds and a finite number of solutions there is one set, too: the same without the electron's partner. Quarks alone would then have a hypercharge", set(four) == {("Q", "q'", "q'", "L"), ("Q'", "q", "q", "L")}, str({n: v for n, v in four.items()}))
check("With two or three kinds there is none", not any(len(n) < 4 for n in found))

less = {"Q": Fr(1, 3), "u": Fr(-1, 3), "d": Fr(-1, 3), "L": Fr(-1), "e": Fr(1)}                 # baryons less leptons, left-handed
gap = [sum(FAMILY[k][0] * FAMILY[k][1] * v ** p for k, v in less.items()) for p in (1, 3)]
check("Baryons less leptons do not balance in one family: -1 is missing, in both sums. A right-handed neutrino would mend it", gap == [-1, -1])
check("But so would other neutral kinds: 4, 4 and -5 mend three families at once (second fresh reader)", [sum(v ** p for v in (4, 4, -5)) for p in (1, 3)] == [3, 3])
check("If two of three neutrinos have mass and the number is kept, two partners with 1 are there anyway. What is left over is 1, in both sums", [3 - 2 * 1 ** p for p in (1, 3)] == [1, 1])
loads = [(2, Fr(1, 2), Fr(1, 2), -2, 1), (2, Fr(1, 2), Fr(1, 2), 1, 4), (1, Fr(0), Fr(1), -4, 2), (3, Fr(2), Fr(0), -3, 2)]      # partners, weight for the weak force, y, and the number for a kind and for its partner with -y
total = lambda f: sum(f(d, t, y, a) + f(d, t, -y, b) for d, t, y, a, b in loads)
check("And so would kinds that do feel the weak force and light: two weak pairs, one single and one threesome (fifth fresh reader)", [total(lambda d, t, y, q: d * q), total(lambda d, t, y, q: d * q ** 3), total(lambda d, t, y, q: t * q), total(lambda d, t, y, q: d * y * y * q), total(lambda d, t, y, q: d * y * q * q)] == [3, 3, 0, 0, 0])
odd = []                                                                            # three families, with e times (electron number less muon number) added to y
for t in (Fr(1, 7), Fr(3)):
    three = [(c, w, s, y + x) for name, (c, w, s, y) in FAMILY.items() for x in ([t * v for v in (1, -1, 0)] if name == "L" else [-t * v for v in (1, -1, 0)] if name == "e" else [0, 0, 0])]
    odd.append(not any(balance(three).values()))
check("With three families that do not mix, electrons and muons could have other charges, and all balances hold. Mixing forbids it", all(odd))

print("--- 3. Kept numbers")


def safe(N, families, weak=True):
    """Kept numbers with N values, the same for each family, that masses and the three forces allow. Fewest baryons that can turn into leptons."""
    out = set()
    for a, h, l in itertools.product(range(N), repeat=3):                          # quark pair, what gives mass, lepton pair
        if weak and families * (3 * a + l) % N:
            continue
        baryon, lepton = (3 * a - h) % N, (l + h) % N
        out.add(next(n for n in range(1, N * 2 + 1) if any((n * baryon - k * lepton) % N == 0 for k in range(n % 2, 2 * N + 2, 2))))
    return out


table = {G: sorted(set().union(*(safe(N, G) for N in range(1, 28)))) for G in range(1, 7)}
for G, v in table.items():
    print(f"      {G} families: the fewest baryons that can vanish together, for each kept number: {v}")
check("They are the divisors of the number of families", all(v == [d for d in range(1, G + 1) if G % d == 0] for G, v in table.items()))
check("A heavy hydrogen nucleus can turn into an antineutron and three leptons, by threes. A proton has not enough energy for two antineutrons (found by the tenth fresh reader)", (2 - -1) % 3 == 0 and 930 < 1875.613 - 939.565 - .511 < 940 and 938.272 < 2 * 939.565, f"{1875.613 - 939.565 - .511:.0f} MeV")
many = 10 ** 13                                                                      # a number with 3 x 10^13 values: a lepton has 1, a baryon 10^13 - 1
need = min(m for m in (many - 1, 2 * many + 1))                                      # leptons that make up for one baryon, either way round
check("In a corner a number lets a proton turn into leptons, but the energy does not reach: with 3 x 10^13 values it takes 10^13 of them, 10 GeV if each weighs 1 meV (found by the fourteenth fresh reader)", (3 * (many - 1) + 3) % (3 * many) == 0 and need * 1e-3 > 938e6 and (1 + need) % 2 == 0 and abs(2 * math.sqrt(math.log(3 * many) / math.pi) - 6.3) < .05)
check("For three families: one or three. So no kept number saves three baryons, and none saves two but not one", table[3] == [1, 3])
check("Without the weak force any number would do", all(max(safe(N, 3, False)) == N for N in (2, 5, 9, 12)))
check("Odd or even for baryons alone is not kept: the weak force can take away three at a time, with three leptons", 3 * (3 * 1 + 0) % 2 == 1 and safe(2, 3) == {1})
weak_alone = 4 * math.pi / (1 / 29.6) / math.log(10)                               # power of ten in the rate, coupling 1/29.6 at the mass of W
check("The weak force alone does that. The rate is smaller by 10^160 or so than for anything usual", 158 < weak_alone < 164, f"10^-{weak_alone:.0f}")

print("--- 4. Turn 3")
check("In turn 3 I had 'n at a time' for any n. Only 1 and 3 are left, so the row for two at a time falls", 2 not in table[3])
print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
