"""Sprint 6, turn 11. Drift and spots after Gemini's attacks of turn 10, and an edge that is open between two sizes.

Part 1  Drift. Rules that go round, in small pieces. A bell curve of any width. A room that starts uphill.
Part 2  Spots. The jitter of the edge counts once, when the clock is read. The kicks add up.
Part 3  An edge open between two sizes, in a small world with everything written out.
Part 4  Numbers for real edges.
Part 5  The working chain.

Run:  python -B -X utf8 -W error s6_t011_two_sizes.py [seed]
"""
import re
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Drift")


def round_trips(piece, shapes, chance, at=0.):
    """Rooms with sizes piece x k, and e^size ways each. Some ways go round in circles through the sizes. Nothing is lost.

    A circle is a list of jumps that add up to nothing. Returns growth and spread squared of a room with size `at`."""
    grow = spread = 0.
    for jumps in shapes:
        here = 0
        for j in jumps:                                                           # this jump starts at `at`, so the circle started `here` pieces lower
            start = at - piece * here
            p = np.exp(start - at) * chance(start)                                # ways that go this circle / ways of the room
            grow, spread = grow + p * piece * j, spread + p * (piece * j) ** 2
            here += j
    return grow, spread


def shape():
    jumps = rng.integers(-4, 5, rng.integers(2, 6))
    jumps = jumps[jumps != 0]
    left = -jumps.sum()
    return [*jumps, *([left] if left else [])]


circles = [[2, -1, -1], [3, -1, -1, -1], [1, 1, 1, 1, -4]] + [shape() for _ in range(20)]
one_way = [abs(2 * g / s - 1) for a in (.01, .001, .0001) for g, s in [round_trips(a, circles, lambda S: 1.)]]
check("A rule that goes round, in small pieces, still gives: growth = half of the spread squared", one_way[2] < 1e-3 and one_way[1] < 1e-2, "off by " + ", ".join(f"{x:.5f}" for x in one_way) + " for pieces of 0.01, 0.001, 0.0001")
wavy = lambda S: 1 + .5 * np.sin(S / 3 + 1)
g, s = round_trips(1e-4, circles, wavy)
change = (round_trips(1e-4, circles, wavy, 1e-2)[1] - round_trips(1e-4, circles, wavy, -1e-2)[1]) / 2e-2
check("If the chances change with the size, a second term comes in: growth = half of (spread squared + its change per size)", abs(2 * g / (s + change) - 1) < 5e-3 and abs(2 * g / s - 1) > .02, f"off by {abs(2 * g / (s + change) - 1):.4f} with it, and by {abs(2 * g / s - 1):.3f} without it")
g, s = round_trips(np.log(1.1), [[-1, -1, 2]], lambda S: 90 / 121 * (abs(S - np.log(1.1)) < 1e-9))   # Gemini's three rooms: only one circle, from the largest room, and this is the middle one
check("Gemini's three rooms: the chances change altogether within one piece, and the middle room shrinks. Such pieces are not small", abs(g + .0780) < 1e-4, f"growth {g:.3f}")
width = rng.uniform(.1, 50)
part = lambda x: np.exp(-(x - width ** 2 / 2) ** 2 / 2 / width ** 2 - x) / np.sqrt(2 * np.pi) / width
middle = -width ** 2 / 2
check("With a bell curve the pieces may be as large as they like: mean of e^(-x) is 1 exactly if growth = half of the spread squared", abs(quad(part, middle - 12 * width, middle + 12 * width, epsabs=1e-12)[0] - 1) < 1e-9, f"spread {width:.1f}")


def room(scale, x0, push=1.):
    """A nearly empty room with something in it that goes down a bowl (8 pi G = 1). `push` is its first speed, over the usual one."""
    V, dV = lambda x: scale * x ** 2 / 2, lambda x: scale * x
    rate = lambda y: V(y[0]) / (3 - y[1] ** 2 / 2)
    move = lambda t, y: [y[1], -(3 - y[1] ** 2 / 2) * (y[1] + dV(y[0]) / V(y[0]))]
    stop = lambda t, y: y[1] ** 2 / 2 - 1
    stop.terminal = True
    way = solve_ivp(move, (0, 400), [x0, -push * dV(x0) / V(x0)], events=stop, rtol=1e-10, atol=1e-12, dense_output=True)
    size = lambda t: 8 * np.pi ** 2 / rate(way.sol(t))
    pace = lambda t: way.sol(t)[1] ** 2 / 2
    lean = lambda t: (dV(way.sol(t)[0]) / V(way.sol(t)[0])) ** 2 / 2
    return way.t[-1], size, pace, lean


push = -rng.uniform(3, 6)
end, size, pace, lean = room(1e-11, 16., push)
t = np.linspace(0, 8, 4001)
S = np.array([size(x) for x in t])
ratio = lambda t: pace(t) / lean(t)                                               # growth / half of the spread squared. Both are 2 x S x this
check("A real room that starts uphill does not shrink, and in 3 crossings it has forgotten its start", np.all(np.diff(S) > -1e-9 * S[:-1]) and ratio(0) > 8 and abs(ratio(3) - 1) < .05, f"growth over half of the spread squared: {ratio(0):.1f} at first, then {ratio(1):.2f}, {ratio(2):.2f}, {ratio(3):.2f} after 1, 2, 3 crossings")

print("--- 2. Spots and jitter")
scale = 3.74e-11
end, size, pace, lean = room(scale, 18.)
new = lambda t: 2 * pace(t) * size(t)
part = brentq(lambda t: new(t) - 2 / 2.1e-9, end - 80, end - 30)
kick = np.sqrt(2 / new(part))
wrong = lambda t: np.sqrt(size(t)) / new(t)                                       # jitter of the size, over how fast the size goes
share = 16 / size(part) / kick ** 2
check("Read while the room grows slowly, the clock would be spoiled by the jitter: by 4/r in strength, as Gemini found", abs((wrong(part) / kick) ** 2 * share / 4 - 1) < 1e-6, f"r = {share:.2f} here, and jitter/kick = {wrong(part) / kick:.1f}")
check("But it is read at the end, when the room grows as fast as light crosses it. There the jitter is far below the kicks", wrong(end) < kick / 100 and abs(wrong(end) * 2 * np.sqrt(size(end)) - 1) < 1e-3, f"{wrong(end):.0e} against {kick:.1e} crossings")
worst = 1 / (4 * 2e11) / 2.1e-9
check("In our sky that is at most one part in 1600 in strength, whatever the room was", worst < 1 / 1600, f"1/{1 / worst:.0f}")
total = quad(lambda t: 2 / new(t), part, end, limit=200)[0]
check("Summed over all crossings the two ends differ by much more. What we see at one length is one crossing", 10 < total / kick ** 2 < 25, f"{total / kick ** 2:.0f} times 2/n")

print("--- 3. An edge open between two sizes")
clock, thing = np.arange(5), np.array([0, 0, 1, 2])                               # energies. My side: a clock and a thing
mine = np.add.outer(clock, thing).ravel()                                         # the energy of my side, for each way
edge = np.arange(12)                                                              # the size of the edge
unit = lambda n: np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]


def question(answers, keeps):
    """A random question on my side. It changes what it asks, too. If `keeps`, it stays the same when all of my side is shifted along the rule."""
    out = np.zeros((answers, mine.size, mine.size), complex)
    for e in (np.unique(mine) if keeps else [None]):
        i = np.flatnonzero(mine == e) if keeps else np.arange(mine.size)
        u = unit(answers * i.size)[:, :i.size].reshape(answers, i.size, i.size)
        out[np.ix_(range(answers), i, i)] = u
    return out


def three_times(rho, keeps, seed):
    """Odds of all answers to three questions, one after the other. The next question hangs on the last answer."""
    global rng
    old, rng = rng, np.random.default_rng(seed)
    odds, now = [], [rho]
    for _ in range(3):
        now = [k @ r @ k.conj().T for r in now for k in question(3, keeps)]
    rng = old
    return np.array([np.trace(r).real for r in now])


def world(totals):
    """My side and the edge. Size + energy of my side is one number for each alternative (row G). `totals` says how open that number is."""
    a = rng.normal(size=(mine.size, 2)) @ [1, 1j]
    psi = np.zeros((mine.size, edge.size), complex)
    for T, c in totals.items():
        psi[np.arange(mine.size), T - mine] += c * a
    return psi / np.linalg.norm(psi)


def by_size(psi):
    """The same, but the size has been thrown with dice."""
    return [np.where(edge == m, psi, 0) for m in edge]


sharp, wide = world({8: 1.}), world({6: .5, 7: 1., 8: 1., 9: .5})
seen = lambda psi: psi @ psi.conj().T
off = lambda parts, whole, keeps: max(abs(three_times(whole, keeps, q) - three_times(sum(map(seen, parts)), keeps, q)).max() for q in range(SEED * 100, SEED * 100 + 20))
check("One number for size and energy: whoever has one side cannot tell 'open between sizes' from 'thrown with dice', whatever they ask, three times over", {int(edge[m] + mine[i]) for i, m in np.argwhere(sharp)} == {8} and off(by_size(sharp), seen(sharp), False) < 1e-13)
by_energy = [np.where((mine == e)[:, None], wide, 0) for e in np.unique(mine)]
check("If that number is open itself, a clock that is not in the room would tell. The own clock does not", off(by_energy, seen(wide), False) > 1e-3 and off(by_energy, seen(wide), True) < 1e-13, f"{off(by_energy, seen(wide), False):.3f} against {off(by_energy, seen(wide), True):.0e}")
u = np.linalg.qr(np.column_stack([sharp.ravel(), rng.normal(size=(sharp.size, 1))]))[0][:, 0]
both = lambda parts: sum(abs(np.vdot(u, p.ravel())) ** 2 for p in parts)
check("Whoever has both sides can tell", both([sharp]) > 1 - 1e-12 and both(by_size(sharp)) < .5, f"odds of one answer {both([sharp]):.2f} against {both(by_size(sharp)):.2f}")
two = np.zeros((mine.size, edge.size), complex)                                   # a thing at two places. Same energy, same edge
two[[8, 9], 6] = np.sqrt(.5)                                                      # clock 2, thing 0 or 1
ask = np.zeros(mine.size)
ask[[8, 9]] = np.sqrt(.5)
one = (ask @ seen(two) @ ask).real
check("A thing at two places with the same size of the edge does show, and the question needs no clock outside", abs(one - 1) < 1e-12 and mine[8] == mine[9])
mix = np.array([[1, 1], [1, -1]]) / np.sqrt(2)                                     # energy crosses the edge, and the total stays
swap = lambda psi: mix @ psi[[8, 10], [6, 5]]
pair = np.zeros((mine.size, edge.size), complex)
pair[8, 6], pair[10, 5] = np.sqrt(.5), np.sqrt(.5)                                # energy 2 and size 6, or energy 3 and size 5
later = abs(swap(pair)[0]) ** 2
dice = sum(abs(swap(p)[0]) ** 2 for p in by_size(pair))
check("If something comes back from behind, the odds on my side can tell afterwards. So it must be an edge", abs(dice - .5) < 1e-12 and abs(later - 1) < 1e-12, f"{later:.2f} against {dice:.2f}")

print("--- 4. Real edges")
R = 1.                                                                            # an empty room of radius 1 with a mass M in the middle (G = 1)
edge_at = lambda M: max(np.roots([1, 0, -1, 2 * M]).real)
most = 1 / np.sqrt(27)
areas = np.array([edge_at(M) ** 2 for M in np.linspace(0, most * .9999, 2000)])
check("Each mass in the room has its own size of the edge, up to the largest that fits", np.all(np.diff(areas) < 0), f"the edge goes from 1 to {areas[-1]:.2f} of its area")
small = 1e-6
check("For small ones: ways lost = 2 pi R M", abs(np.pi * (1 - edge_at(small) ** 2) / (2 * np.pi * small) - 1) < 1e-5)
planck = 2.176434e-8
light = [np.sqrt(np.pi) * R * T for R in (1e20, 1.6e61) for T in [1 / (2 * np.pi * R)]]
hole = [np.sqrt(np.pi) * R * T for R in (1e20, 1e38) for T in [1 / (4 * np.pi * R)]]
check("What crosses an edge gets lost in its jitter if it is lighter than 6 millionths of a gram. For every room the same", np.ptp(light) < 1e-12 and abs(light[0] - .5 / np.sqrt(np.pi)) < 1e-12 and 6.0e-9 < light[0] * planck < 6.3e-9, f"{light[0]:.3f} Planck masses, {light[0] * planck * 1e9:.1f} millionths of a gram. For a hole half as much, {hole[0]:.3f}")

print("--- 5. The chain")
ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_011_chain.md", *OWN.glob("frozen_s6/older/chain_turn11.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn11.md")) if p.is_file()), None)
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
check("13 clauses and 2 conditions, as before. No old row needs more than it did", len(carry) == 15 and all(needs[k] <= follow(old)[0][k] for k in old) and "size" in rows)
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
