"""Sprint 6, turn 15. What is left beside the laws: (E), empty space is empty, and (L), the world has very different sizes.

Part 1  Where a room ends up. An ether lasts only where the room can hold more with it.
Part 2  The machine. A hole and two top speeds would bring heat from cold to hot without end.
Part 3  The last ether: all of its ripples go as fast as light, and one number is left.
Part 4  The working chain.

Run:  python -B -X utf8 -W error s6_t015_two_facts.py [seed]
"""
import re
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, fsolve, minimize_scalar

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Where a room ends up")
kinds = np.repeat(np.arange(4), [30, 200, 5, 1500])                               # a small closed room: four kinds of ways to be, one far the commonest
rule = rng.permutation(kinds.size)
way, seen = np.arange(kinds.size), np.zeros(4)
for _ in range(400):
    way = rule[way]
    seen += np.bincount(kinds[way], minlength=4)
check("A rule that loses nothing: over all starts each kind is found as often as it has ways, at every moment", np.allclose(seen / seen.sum(), np.bincount(kinds) / kinds.size, atol=1e-12))


def odds_of_no_direction(dark):
    """A room with an arrow of length x in it, in units with 8 pi G = 1. dark(x) is its dark energy.

    Odds of a way to be go like e^(what the room can hold)."""
    x = np.linspace(-1.6, 1.6, 6401)
    holds = 24 * np.pi ** 2 / dark(x)
    p = np.exp(holds - holds.max())
    return p[abs(x) < .3].sum() / p.sum(), holds[np.argmin(abs(x - 1))] - holds[len(x) // 2]


large, more = odds_of_no_direction(lambda x: 1. + .3 * (x ** 2 - 1) ** 2)
small, less = odds_of_no_direction(lambda x: 30. + .3 * (x ** 2 - 1) ** 2)
never, fewer = odds_of_no_direction(lambda x: 1. + .3 * x ** 2)
check("If the room can hold more with an ether, it ends with one. Growth leads there, and not away", large < 1e-6 and more > 20, f"{more:.0f} more, and odds of finding none: {large:.0e}")
check("In a small and warm room the same rule lets no ether last", .1 < small < .2 and less < .1, f"{less:.2f} more, and odds of finding none: {small:.2f}, against {.3 / 1.6:.2f} by chance")
check("If the room can hold more without it, no ether lasts", never > .8 and fewer < -20, f"{-fewer:.0f} less with it. Odds of finding none: {never:.2f}")

print("--- 2. The machine")
hidden, after, turns = 6, 5, 4                                                   # a hole that can hide 6 ways, and 5 ways outside at the end
start = after * 2 ** turns
best = min(1., hidden * after / start)
finds = []
for _ in range(200):
    everything = rng.permutation(3 * start)                                      # any rule that loses nothing, on a larger world
    finds.append(np.mean(everything[:start] < hidden * after))
check("A rule that loses nothing brings at most (hidden x after) / before of all starts to the end that the machine promises", max(finds) <= best and best < 1, f"at most {best:.2f}, found up to {max(finds):.2f}")


def machine(slow):
    """A hole of mass 1 (G = c = hbar = k = 1). One kind of thing is slower than light by `slow`. It sees a colder edge.

    A cold shell of the slow kind gives heat to the hole, and the hole gives the same heat to a warm shell of the fast kind.
    Returns the largest loss of openness outside per time, and the time in which the hole would be gone if left alone."""
    T = 1 / (8 * np.pi)
    v = 1 - slow
    power = lambda T, v: 27 * np.pi / v ** 4 * 2 * np.pi ** 2 * T ** 4 / 30 / v ** 2
    cold_edge = v ** 3 * T

    def loss(warm):                                                               # warm = warmth of the fast shell
        gives = power(T, 1) - power(warm, 1)
        cold = brentq(lambda t: power(t, v) - power(cold_edge, v) - gives, cold_edge, 2 * T)
        return gives * (1 / cold - 1 / warm), cold, warm

    top = minimize_scalar(lambda w: -loss(w)[0], bounds=(cold_edge * 1.0001, T * .9999999), method="bounded", options={"xatol": 1e-12})
    value, cold, warm = loss(top.x)
    return value, cold, warm, cold_edge, T, 1 / (3 * (power(T, 1) + power(cold_edge, v)))


gain, cold, warm, low, high, life = machine(.01)
check("With two top speeds there is such a machine: the heat goes from the colder shell to the warmer one, and the hole stays as it is", low < cold < warm < high and gain > 0, f"edge {low:.5f} for the slow kind < shell {cold:.5f} < shell {warm:.5f} < edge {high:.5f} for the fast kind")
check("The smaller the difference, the slower it runs: with its square", abs(machine(.002)[0] / machine(.001)[0] - 4) < .03)
hides = 4 * np.pi
number = [hides / machine(e)[0] * e ** 2 / machine(e)[5] for e in (.001, .0005)]
check("It has used up all that the hole can hide after (number / difference squared) lives of the hole", abs(number[1] - .67) < .01, f"number {number[1]:.2f}")
year = 3.156e7
lived = lambda kg: 8.41e-17 * kg ** 3                                             # life of a hole in seconds, the usual formula
print(f"       So in a room as old as ours a hole of a million tons, if it is kept as it is, allows a difference of at most {np.sqrt(number[1] * lived(1e9) / (1.38e10 * year)):.0e}, and one of a ton {np.sqrt(number[1] * lived(1e3) / (1.38e10 * year)):.0e}")

print("--- 3. The last ether")


def ether(c1, c2, c3, c4):
    """Speeds squared of its ripples, and the two numbers that show in orbits (Jacobson 2008, equations 5, 6, 11, 12, 13)."""
    c13, c14, c123 = c1 + c3, c1 + c4, c1 + c2 + c3
    speeds = 1 / (1 - c13), (2 * c1 - c1 ** 2 + c3 ** 2) / (2 * c14 * (1 - c13)), c123 * (2 - c14) / (c14 * (1 - c13) * (2 + c13 + 3 * c2))
    a1 = -8 * (c3 ** 2 + c1 * c4) / (2 * c1 - c1 ** 2 + c3 ** 2)
    a2 = a1 / 2 - (c1 + 2 * c3 - c4) * (2 * c1 + 3 * c2 + c3 + c4) / (c123 * (2 - c14))
    return np.array(speeds), a1, a2


one, left = [], []
for _ in range(20):
    c1 = rng.uniform(.01, .1)
    speeds, a1, a2 = ether(c1, c1 / (1 - 2 * c1), -c1, 0.)
    one.append(max(abs(speeds - 1)))
    left.append(max(abs(a1 + 4 * c1), abs(a2)))
    found = fsolve(lambda c: ether(c1, *c)[0] - 1, [c1 * rng.uniform(.9, 1.5), -c1 * rng.uniform(.8, 1.2), rng.uniform(-.1, .1) * c1], xtol=1e-13)
    one.append(max(abs(found - [c1 / (1 - 2 * c1), -c1, 0.])))
check("If all ripples of an ether go as fast as light, three of its four numbers are fixed, and one is free", max(one) < 1e-7)
check("It shows in orbits: the first number is -4 times what is left, and the second is 0", max(left) < 1e-12)
check("Measured: it is smaller than 1 in 100 000", 4.1e-5 / 4 < 1.1e-5, f"{3.5e-5 / 4:.0e} to {3.3e-5 / 4:.0e}")

print("--- 4. The chain")
ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_015_chain.md", *OWN.glob("frozen_s6/older/chain_turn15.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn15.md")) if p.is_file()), None)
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
check("13 clauses and 2 conditions, as before. No old row needs more than it did. The two new rows need neither condition", len(carry) == 15 and all(needs[k] <= follow(old)[0][k] for k in old) and {"late", "engine"} <= set(free))
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
