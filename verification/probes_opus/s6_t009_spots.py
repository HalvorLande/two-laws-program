"""Sprint 6, turn 9. Why the first room could end everywhere together, and what the spots on the sky count.

Part 1  Two places that have parted do not end together by chance.
Part 2  A room whose size changes by chance, in small pieces, grows in the mean by half its spread squared. Only counting is used.
Part 3  So a clock that reads the size is off by sqrt(2/n) crossings for each crossing.
Part 4  The other road: waves in a slowly growing room, calculated in the usual way. It must give the same three numbers.
Part 5  What the sky says.
Part 6  The working chain.

Run:  python -B -X utf8 -W error s6_t009_spots.py [seed] [--fill]
"""
import re
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. By chance")
lasting = 60.                                                                     # crossings that it lasted, in the mean
a, b = rng.exponential(lasting, (2, 400000))
near = np.mean(abs(a - b) < 1.)
check("Two places that end by chance, each by itself, differ by about as long as the room lasted", abs(np.median(abs(a - b)) / (lasting * np.log(2)) - 1) < .02 and abs(near - (1 - np.exp(-1 / lasting))) < .002, f"typically {np.median(abs(a - b)):.0f} crossings. Within one crossing: {near:.3f}")
check("To end as nearly together as our sky did, two places would need odds below one in a million", 1 - np.exp(-4.6e-5 / lasting) < 1e-6, f"{1 - np.exp(-4.6e-5 / lasting):.0e}")

print("--- 2. Only counting")
WAYS = np.array([300 * 2 ** j for j in range(6)])                                 # rooms of six sizes, every way written out
home = np.repeat(np.arange(6), WAYS)
rule = np.arange(home.size)
for _ in range(3):
    for j in range(5):                                                            # some ways of neighbouring rooms change places. Nothing is lost
        x, y = (rng.choice(np.flatnonzero(home == j + i), 40, replace=False) for i in (0, 1))
        rule[x], rule[y] = rule[y].copy(), rule[x].copy()
    for j in range(6):
        room = np.flatnonzero(home == j)
        rule[room] = rule[rng.permutation(room)]
goes = home[rule]
flow = np.array([[np.sum((home == i) & (goes == j)) for j in range(6)] for i in range(6)])
cut = [(int(flow[:j, j:].sum()), int(flow[j:, :j].sum())) for j in range(1, 6)]
check("Under a rule that loses nothing, as many ways go up over each size as come down. So up is likelier by the ratio of the ways", sorted(rule) == list(range(home.size)) and all(u == d and u > 0 for u, d in cut), f"{cut}")


def balance(x, w):
    """Give the pieces x the chances w, and set the chances of the pieces that go down so that <exp(-x)> = 1, as counting demands."""
    up, down = x > 0, x < 0
    w = w.copy()
    w[down] *= (w[up] * (1 - np.exp(-x[up]))).sum() / (w[down] * (np.exp(-x[down]) - 1)).sum()
    return w


ratios, big = [], []
for size in (1., .1, .01, .001):
    got = []
    for _ in range(40):
        x = size * rng.uniform(-1, 1, 12)
        x[0], x[1] = abs(x[0]) + size / 10, -abs(x[1]) - size / 10
        w = balance(x, rng.uniform(0, 1, 12))
        got.append((w * x ** 2).sum() / (w * x).sum())
    ratios.append(max(abs(np.array(got) - 2)))
check("In small pieces, whatever they are: spread squared = 2 x growth. The room grows, and by half its spread squared", ratios[-1] < 1e-2 and all(p > q for p, q in zip(ratios, ratios[1:])), "largest distance from 2 for pieces up to 1, 0.1, 0.01, 0.001: " + ", ".join(f"{r:.3f}" for r in ratios))
x = np.array([.01, -4.])
w = balance(x, np.ones(2))
check("In large pieces it need not be so. If a room can fall far at once, the spread can be less", (w * x ** 2).sum() / (w * x).sum() < 1., f"{(w * x ** 2).sum() / (w * x).sum():.2f} instead of 2")
piece, chance, rooms = .05, .2, 3000                                              # an exact walk through many rooms, each e^piece times as many ways as the one before
p = np.zeros(rooms)
p[1000] = 1.
up, down = chance, chance * np.exp(-piece)
for _ in range(400):
    p = p + up * (np.roll(p, 1) - p) + down * (np.roll(p, -1) - p)
s = piece * (np.arange(rooms) - 1000)
mean, var = p @ s, p @ s ** 2 - (p @ s) ** 2
check("The same for a whole walk", abs(var / mean - 2) < 1e-2 and mean > 0, f"growth {mean:.3f}, spread squared {var:.3f}")

print("--- 3. The size as a clock")
n, since, fine = 400., 8, 50                                                      # new ways per crossing, crossings since the two places parted, stretches per crossing
grow = rng.normal(n / fine, np.sqrt(2 * n / fine), (20000, 2, int(1.6 * since * fine))).cumsum(axis=2)
goal = n * since
i = (grow < goal).argmin(axis=2)
last = np.take_along_axis(grow, i[..., None] - 1, 2)[..., 0]
here = np.take_along_axis(grow, i[..., None], 2)[..., 0]
end = (i + (goal - last) / (here - last)) / fine
apart = np.var(end[:, 0] - end[:, 1]) / since / 2
check("Two places that end at the same size: each is off by sqrt(2/n) crossings for each crossing since they parted", abs(apart * n / 2 - 1) < .05, f"{apart ** .5:.4f} against {(2 / n) ** .5:.4f}")

print("--- 4. The other road: waves")


def first_room(V, dV, x0, left):
    """A room with something in it that goes down slowly (value x, dark energy V(x)), in units with 8 pi G = 1. Follow a wave that parts when `left` crossings are left.

    Returns n and S (what the room can hold) when it parts, and the strength of spots and of gravity waves long after."""
    rate = lambda y: V(y[0]) / (3 - y[1] ** 2 / 2)                                # (1/radius)^2, from Einstein's equation
    move = lambda t, y: [y[1], -(3 - y[1] ** 2 / 2) * (y[1] + dV(y[0]) / V(y[0]))]
    stop = lambda t, y: y[1] ** 2 / 2 - 1
    stop.terminal = True
    way = solve_ivp(move, (0, 400), [x0, -dV(x0) / V(x0)], events=stop, rtol=1e-10, atol=1e-12, dense_output=True)
    t_end = way.t[-1]
    y = lambda t: way.sol(t)
    size = lambda t: 8 * np.pi ** 2 / rate(y(t))                                  # area / 4G
    t0 = t_end - left
    news = (size(t0 + 1e-3) - size(t0 - 1e-3)) / 2e-3
    k = np.exp(t0) * rate(y(t0)) ** .5
    pace = lambda t: y(t)[1] ** 2 / 2
    more = lambda t: 2 * (-(3 - y(t)[1] ** 2 / 2) * (1 + dV(y(t)[0]) / V(y(t)[0]) / y(t)[1]))    # d ln(pace) / dt

    def wave(spot):
        q = lambda t: k / (np.exp(t) * rate(y(t)) ** .5)
        begin = t0 - 5
        z = lambda t: np.exp(t) * ((2 * pace(t)) ** .5 if spot else 1.)
        first = 1 / (z(begin) * (2 * k) ** .5)
        slope = (-1j * q(begin) - 1 - (more(begin) / 2 if spot else 0))
        f = lambda t, u: [u[2], u[3], *(-(3 - pace(t) + (more(t) if spot else 0)) * u[2 + i] - q(t) ** 2 * u[i] for i in (0, 1))]
        out = solve_ivp(f, (begin, t0 + 8), [1, 0, slope.real, slope.imag], rtol=1e-7, atol=1e-10).y[:, -1]
        return k ** 3 / (2 * np.pi ** 2) * first ** 2 * (out[0] ** 2 + out[1] ** 2)

    return news, size(t0), wave(True), 8 * wave(False)


c = np.sqrt(2 / 3)
worlds = {"a bowl": (lambda x: 1e-11 * x ** 2 / 2, lambda x: 1e-11 * x, 18.), "a plateau": (lambda x: 1e-10 * (1 - np.exp(-c * x)) ** 2, lambda x: 2e-10 * c * np.exp(-c * x) * (1 - np.exp(-c * x)), 6.)}
off, falls, line = [], [], []
for name, (V, dV, x0) in worlds.items():
    N1, S1, spots1, grav1 = first_room(V, dV, x0, 58.)
    N2, S2, spots2, grav2 = first_room(V, dV, x0, 52.)
    off += [spots1 / (2 / N1) - 1, spots2 / (2 / N2) - 1, grav1 / (16 / S1) - 1, grav2 / (16 / S2) - 1]
    tilt = np.log(grav2 / grav1) / 6 / (1 - (S2 - S1) / 6 / (S1 + S2))               # per length, and not per crossing
    falls.append(tilt / (-(grav1 / spots1 + grav2 / spots2) / 16) - 1)
    line.append(f"{name}: n = {N1:.2e}, spots x n/2 = {spots1 * N1 / 2:.3f}, gravity waves x S/16 = {grav1 * S1 / 16:.3f}")
check("Spots: 2/n. Gravity waves: 16/S. Counting and waves agree, in two different rooms", max(map(abs, off)) < .06, "; ".join(line))
check("Gravity waves fall off by 1/8 of their strength over that of the spots", max(map(abs, falls)) < .06, f"off by {', '.join(f'{f:+.3f}' for f in falls)}")

print("--- 5. The sky")
spots = 2.1e-9
new = 2 / spots
room = 16 / 8e-11
check("Our spots say: about 10^9 new ways per crossing. That is at most one part in 200 of what the room could hold", 9e8 < new < 1e9 and new / room < 1 / 200, f"n = {new:.2e}, S > {room:.0e}, n/S < 1/{room / new:.0f}")
more_ways = 1 / (new / room / 2)
check("The pace had to go from there up to 1 in some 57 crossings. So n grew, and small spots are weaker than large ones in the mean", np.log(more_ways) / 57 > .025, f"by at least {np.log(more_ways) / 57:.2f} per crossing in the mean. Seen at the start: 0.025 to 0.035")
check("If n goes like 1/(crossings left)^2, that is 2/57 at the start", abs(2 / 57 - .035) < 1e-3, f"{2 / 57:.3f}. A guess, and not a row")

print("--- 6. The chain")
ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_009_chain.md", *OWN.glob("frozen_s6/older/chain_turn9.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn9.md")) if p.is_file()), None)
base = next(p for p in (OWN / "frozen_s5/1_chain.md", ROOT / "docs/toe_sprint5_2026_12/frozen_s5/1_chain.md") if p.is_file())


def read(text):
    rows = {}
    for line in text.splitlines():
        cell = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
            rows[cell[0].replace(" *", "")] = cell
    return rows


def follow(rows):
    needs, above, depth = {}, {}, {}
    todo = {k: (r[2].split(), r[3].split(), r[4].split()) for k, r in rows.items()}
    while todo:
        ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
        if not ready:
            break
        for k in ready:
            laws, rests, under = todo.pop(k)
            needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
            above[k] = set(rests) | set().union(*(above[r] for r in rests))
            depth[k] = 1 + max((depth[r] for r in rests), default=0)
    return needs, above, depth, sorted(todo)


text = page.read_text(encoding="utf-8")
old, now = read(base.read_text(encoding="utf-8")), read(text)
rows = {**old, **now}
needs, above, depth, stuck = follow(rows)
carry = {k: sum(k in x for x in needs.values()) for k in sorted(set().union(*needs.values()))}
free = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", text)[1])}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", text)
check("No circle, and the numbers of the page are right", not stuck and [int(x) for x in count.groups()] == [len(rows), max(depth.values()), len(free)] and said == carry, f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition")
check("13 clauses and 2 conditions, as before. No old row needs more than it did. Drift needs neither condition", len(carry) == 15 and all(needs[k] <= follow(old)[0][k] for k in old) and "drift" in free)
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
