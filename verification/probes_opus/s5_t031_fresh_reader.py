"""Sprint 5, turn 31. A fresh reader read the frozen pages of turn 29 and found what follows. Each find is checked here, and so is each repair.

Part 1  Row down: the chance per step is bounded. Which room comes next is not.
Part 2  Empty rooms: a room can look empty place by place and still keep its order. The odds over all its moments are what counts.
Part 3  Heat: being never below the beginning gives no direction between two later moments. What does: a meeting lowers the heat by at most what those
        who meet share already. So a first meeting never lowers it.
Part 4  The beginning: a first moment with d ways, all alike, in a settled whole shares 2 ln d with the rest. So if nothing is shared yet, d = 1.
Part 5  Order: two halves of a pair from elsewhere bring order only if something at hand tells how they belong together.
Part 6  The whole: moving everything takes away dates, and leaves a first event where it is.
Part 7  Pace, tilt, hot, fill and sharp: what each of them needs.

Run:  python -B -X utf8 -W error s5_t031_fresh_reader.py [seed]
"""
import itertools
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def S(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-13]
    return float(-(w * np.log(w)).sum())


print("--- 1. Which room comes next")
ways = np.array([10, 1000, 100000])
over, share = 0., []
for down, up in ((10, 1), (10, 10), (1, 500)):                                     # how many ways change places with the smaller and with the larger room
    P = np.zeros((3, 3))
    P[1, 0], P[1, 2], P[0, 1], P[2, 1] = down / ways[1], up / ways[1], down / ways[0], up / ways[2]
    P[np.arange(3), np.arange(3)] = 1 - P.sum(1)
    over = max(over, P[1, 0] / (ways[0] / ways[1]))
    share.append(P[1, 0] / (P[1, 0] + P[1, 2]))
    assert np.allclose(ways @ P, ways)
check("In any one step the chance of a smaller room is at most the ratio of the ways", over <= 1 + 1e-12)
check("But the chance that the NEXT room is the smaller one can be nearly 1. So row down said too much", share[0] > .9 and share[2] < .01, ", ".join(f"{x:.3f}" for x in share) + f" against a ratio of {ways[0] / ways[1]}")

print("--- 2. Rooms that look empty")
n, D, d = 8, 256, 16
start = np.zeros(D)
start[0] = 1


def places(psi, n):
    t = psi.reshape((2,) * n)
    return [S(m @ m.conj().T) for m in (np.moveaxis(t, q, 0).reshape(2, -1) for q in range(n))]


V = turn(D)
U = (V * np.exp(2j * np.pi * (np.arange(D) % 3) / 3)) @ V.conj().T                  # a rule that comes back after three steps
psi, look, small = start.astype(complex), [], []
for t in range(4):
    look.append(np.mean(places(psi, n)) / np.log(2))
    small.append((abs(psi[:d]) ** 2).sum())
    psi = U @ psi
check("A room can look empty at every place and be back in a small part of itself one step later, for sure", min(look[1:3]) > .95 and small[3] > 1 - 1e-9, f"openness per place {look[2]:.3f} bits; the small part has {d}/{D} of the ways")


def mean_state(V, period):
    c = V.conj().T @ start
    same = np.equal.outer(period, period)
    return V @ (np.outer(c, c.conj()) * same) @ V.conj().T


kept3 = np.log(D * np.linalg.eigvalsh(mean_state(V, np.arange(D) % 3)).max())
M = mean_state(V, np.arange(D))
kept = np.log(D * np.linalg.eigvalsh(M).max())
part = np.real(np.trace(M[:d, :d]))
check("Counted over all its moments that room has much order. A room with a rule of no such kind has hardly any", kept3 > 4 and kept < 3, f"{kept3:.1f} against {kept:.1f}, out of {np.log(D):.1f}")
check("And then the bound holds over all moments: share of time in the small part <= e^(what is kept) x its share of the ways", part <= np.exp(kept) * d / D + 1e-12, f"{part:.3f} against {np.exp(kept) * d / D:.3f}")

print("--- 3. Heat")
places_n = 8
worst, first, fell, firsts = -9., 9., 0, 0
for _ in range(40):
    psi = np.zeros(2 ** places_n, complex)
    psi[0] = 1
    past = [{q} for q in range(places_n)]                                          # with whom each place has a past in common
    for _ in range(14):
        k = int(rng.integers(2, 4))
        who = rng.choice(places_n, k, replace=False)
        t = np.moveaxis(psi.reshape((2,) * places_n), who, range(k)).reshape(2 ** k, -1)
        before = sum(places(psi, places_n))
        shared = sum(np.array(places(psi, places_n))[who]) - S(t @ t.conj().T)
        G = turn(2 ** k)
        psi = np.moveaxis((G @ t).reshape((2,) * places_n), range(k), who).reshape(-1)
        rise = sum(places(psi, places_n)) - before
        worst = max(worst, -rise - shared)
        fell += rise < -1e-9
        if all(not past[a] & past[b] for a, b in itertools.combinations(who, 2)):
            first, firsts = min(first, rise), firsts + 1
        together = set().union(*(past[q] for q in who))
        for q in who:
            past[q] = together
check("A meeting never lowers the heat by more than what those who meet share already", worst < 1e-9, f"560 meetings; the heat fell at {fell} of them")
check("A meeting of things with no past in common never lowers it", first > -1e-9 and firsts > 40, f"{firsts} such meetings")
bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
undo = np.array([[1, 0, 0, 1], [0, 1, 1, 0], [0, 1, -1, 0], [1, 0, 0, -1]]) / np.sqrt(2)
check("When what shares meets again, the heat can go back to nothing, although the room so far has grown. So heat alone tells no two later moments apart", sum(places(bell, 2)) > 1.38 and sum(places(undo @ bell, 2)) < 1e-9)

print("--- 4. The first moment")
off = 0.
for d0 in (1, 2, 3, 8):
    whole = np.eye(d0, dtype=complex).reshape(-1) / np.sqrt(d0)                    # settled as a whole, and all ways of the room alike
    room = np.outer(whole, whole.conj()).reshape((d0,) * 4).trace(axis1=1, axis2=3)
    shares = 2 * S(room)
    off = max(off, abs(shares - 2 * np.log(d0)), abs(np.log(d0) - S(room)))
check("A room with d ways, all alike, in a settled whole shares 2 ln d with the rest. That is nothing only for d = 1. And for every d its order is nothing", off < 1e-9)

print("--- 5. Two halves")
pairs = [np.array(v) / np.sqrt(2) for v in ([1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0])]
told = np.outer(pairs[0], pairs[0])
untold = sum(np.outer(p, p) for p in pairs) / 4
half = lambda r: r.reshape(2, 2, 2, 2).trace(axis1=1, axis2=3)
gain = [(np.log(2) - S(half(r)), np.log(4) - S(r)) for r in (told, untold)]
check("Two halves from elsewhere: if something at hand tells how they belong together, they bring 0 and then 2 bits. If not, they bring 0 and 0", np.allclose(np.array(gain) / np.log(2), [[0, 2], [0, 0]]))

print("--- 6. The whole")
events = "oabcd"
before = {("o", "a"), ("o", "b"), ("a", "c"), ("b", "c"), ("c", "d")}
before |= {(x, z) for _ in range(5) for x, y in before for y2, z in before if y == y2}
while True:
    more = before | {(x, z) for x, y in before for y2, z in before if y == y2}
    if more == before:
        break
    before = more
moves = [dict(zip(events, p)) for p in itertools.permutations(events) if all((dict(zip(events, p))[x], dict(zip(events, p))[y]) in before for x, y in before)]
check("A move that keeps all relations leaves the first event where it is. So 'moving everything' takes away the date, and not the order", len(moves) == 2 and all(m["o"] == "o" for m in moves), f"{len(moves)} moves")

print("--- 7. Pace, tilt, hot, fill, sharp")
top = 0.
for _ in range(4000):
    dust, light, stiff, dark = rng.exponential(1, 4) * rng.integers(0, 2, 4)
    density, pressure = dust + light + stiff + dark, light / 3 + stiff - dark
    if density > 0:
        top = max(top, 1.5 * (1 + pressure / density))
check("Pace: with dark energy not below nothing it is at most 3. With negative dark energy it is not", top <= 3 + 1e-9 and 1.5 * (1 + (1.5 + .5) / (1.5 - .5)) == 4.5, f"largest {top:.2f}, against 4.5 for 1.5 stiff and -0.5 dark")


def waves(pace, ks):
    """Strength of gravity waves that a growing room leaves behind, for each wave number."""
    N = np.linspace(-9, 14, 23001)
    h = N[1] - N[0]
    e = pace(N)
    lnH = -np.concatenate([[0], np.cumsum((e[1:] + e[:-1]) / 2) * h])
    lnH -= np.interp(0, N, lnH)
    y = np.zeros((2, len(ks)), complex)
    begun = np.zeros(len(ks), bool)
    for i in range(0, len(N) - 2, 2):                                              # steps of 2h, by the rule of Runge and Kutta
        q = ks * np.exp(-N[i:i + 3, None] - lnH[i:i + 3, None])
        new = ~begun & (q[0] < 40)
        y[0, new], y[1, new] = np.exp(-N[i]) / np.sqrt(2 * ks[new]), -np.exp(-N[i]) / np.sqrt(2 * ks[new]) * (1 + 1j * q[0, new])
        begun |= new
        f = lambda y, j: np.array([y[1], -(3 - e[i + j]) * y[1] - q[j] ** 2 * y[0]])
        a = f(y, 0)
        b = f(y + h * a, 1)
        c = f(y + h * b, 1)
        g = f(y + 2 * h * c, 2)
        y = np.where(begun, y + h / 3 * (a + 2 * b + 2 * c + g), y)
    return ks ** 3 * abs(y[0]) ** 2


ks = np.exp(np.linspace(-1.5, 3.5, 26))
slow = [waves(lambda N, a=a: a * (1 + .3 * np.tanh(N / 4)), ks) for a in (.01, .05)]
fast = waves(lambda N: 1.5 * np.exp(-N ** 2 / (2 * .25 ** 2)), ks)
rise = [max(p[j] / p[i] for i in range(len(p)) for j in range(i + 1, len(p))) for p in (*slow, fast)]
check("Tilt: while the pace changes slowly, shorter waves are never stronger. After a short jolt they can be, though the pace never went below nothing", max(rise[:2]) < 1.001 and rise[2] > 1.5, ", ".join(f"{x:.3f}" for x in rise))
t = np.linspace(1, 50, 200001)                                                     # radius of the empty room = 1
needed = lambda a, bend: 3 / (8 * np.pi) * ((np.gradient(a, t) / a) ** 2 + bend / a ** 2)[2:-2]    # the matter that 7b asks for
bent, flat = needed(t, -1), needed(np.sqrt(2 * t - 1), 0)                          # a bubble: lengths grow like t. A flat room with light: like the root
check("Hot: in a bubble the growth is carried by the bend of space, with no matter at all. In a flat room it takes 3/(8 pi R0^2)", abs(bent).max() < 1e-6 and abs(flat[0] - 3 / (8 * np.pi)) < 1e-2)
R0 = 3e5
T = (3 / (8 * np.pi * R0 ** 2) * 30 / (np.pi ** 2 * 106.75)) ** .25
full = 4 / 3 / (2 * np.pi * R0 * T)
check("Fill: at the start of the hot phase the room was about 0.2 % full, for this first room", .0014 < full < .0018, f"{full:.2%}")
lp, eV = 1.616e-35, 1.2209e28
ratio = []
for R, warm, kinds in ((6e8, .86e6, 10.75), (6e21, .256, 3.91), (1.4e26, 2.35e-4, 3.91)):
    holds = 2 * np.pi ** 2 / 45 * kinds * (warm / 1.97327e-7) ** 3 * 4 * np.pi / 3 * R ** 3
    ratio.append(4 / 3 / (2 * np.pi * R / lp) / (warm / eV) / (holds / (np.pi * (R / lp) ** 2)))
check("Fill: the formula is for a room in which heat rules. For the last two lines of the table it is off by about 3 and 9000", .8 < ratio[0] < 1.3 and 2 < ratio[1] < 4 and 6e3 < ratio[2] < 1.2e4, ", ".join(f"{x:.3g}" for x in ratio))
tries = 10 ** 6
bits = int(np.ceil(np.log2(tries + 1))) + 1
check("Sharp: a counter of 21 bits can settle a million answers, if each coin leaves the room. Its own limit would be passed by far", bits == 21 and .316 / np.sqrt(tries) < 1 / (3 * np.sqrt(bits)), f"error {.316 / np.sqrt(tries):.4f} against {1 / (3 * np.sqrt(bits)):.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
