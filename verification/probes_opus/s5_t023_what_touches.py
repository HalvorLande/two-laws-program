"""Sprint 5, turn 23. "What does not touch shares nothing" was used in two senses. One wording for both.

Part 1  Things that have parted share a lot without touching. So the old wording is false for things, and only right for empty space.
Part 2  "What does not touch shares only what it has brought with it." In empty space nothing is there to bring anything, and the area
        law comes out. With things in it, the price of a cut is the links plus what has been brought.
Part 3  What has never been together shares nothing.
Part 4  A coin that decides between two situations may share whatever it likes with them. So row odds does not need 2c.
Part 5  Every row of the chain that uses the clause: which of its uses it is, and does it have what it needs?

Run:  python -B -X utf8 -W error s5_t023_what_touches.py [seed]
"""
import itertools
import re
import sys

import numpy as np

from s3_pages import first

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def openness(state, part):
    """Openness in bits of some two-way things in a settled state of many."""
    n = state.ndim
    part = sorted(part)
    rest = [k for k in range(n) if k not in part]
    s = np.linalg.svd(state.transpose(part + rest).reshape(2 ** len(part), -1), compute_uv=False) ** 2
    s = s[s > 1e-14]
    return float(-(s * np.log2(s)).sum())


def act(state, U, where):
    k = len(where)
    out = np.tensordot(U.reshape((2,) * (2 * k)), state, (range(k, 2 * k), where))
    return np.moveaxis(out, range(k), where)


print("--- 1. Things that have parted")
pair = np.eye(2) / 2 ** .5
two = np.einsum("ac,bd->abcd", pair, pair).astype(complex)                       # A with C, B with D. No two of A and B have touched
apart = openness(two, [0]) + openness(two, [2]) - openness(two, [0, 2])
check("Two things that have been together and have parted share two bits and do not touch. The old wording forbids this", abs(apart - 2) < 1e-9, f"{apart:.3f} bits")
strangers = openness(two, [0]) + openness(two, [1]) - openness(two, [0, 1])
asked = []
for signs in itertools.product((0, 1), repeat=2):                                 # C and D meet, and are asked how they stand to each other
    flip = np.array([[0, 1], [1, 0]]) if signs[0] else np.eye(2)
    sign = np.diag([1, -1]) if signs[1] else np.eye(2)
    answer = (flip @ sign) / 2 ** .5
    left = np.einsum("abcd,cd->ab", two, answer.conj())
    p = (abs(left) ** 2).sum()
    asked.append((p, 2 * openness(left / p ** .5, [0])))
unknown = sum(p for p, _ in asked)
check("A and B have never been together. They share nothing. For one who knows what C and D said when they met, they share two bits: that one has it from both", abs(strangers) < 1e-9 and all(abs(p - .25) < 1e-9 and abs(i - 2) < 1e-9 for p, i in asked) and abs(unknown - 1) < 1e-9, f"{abs(strangers):.3f} and {asked[0][1]:.3f} bits")

print("--- 2. The price of a cut")
ROWS, COLS = 2, 3
places = list(itertools.product(range(ROWS), range(COLS)))
links = [(a, b) for a, b in itertools.combinations(places, 2) if abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1]


def world(brought):
    """A small settled whole: one pair on every link, and some pairs that have parted. Then every place stirs what it has."""
    pairs = links + brought
    state = np.ones(())
    home = []
    for a, b in pairs:
        state = np.multiply.outer(state, pair)
        home += [a, b]
    state = state.astype(complex)
    for p in places:
        mine = [k for k, h in enumerate(home) if h == p]
        state = act(state, turn(2 ** len(mine)), mine)
    return state, home, pairs


done = {}


def price(whole, region):
    state, home, _ = whole
    key = id(state), frozenset(region)
    if key not in done:                                                           # the whole is settled, so a region is as open as the rest
        ways = [k for k, h in enumerate(home) if h in region]
        done[key] = openness(state, min(ways, [k for k in range(len(home)) if k not in ways], key=len))
    return done[key]


far = [(a, b) for a, b in itertools.combinations(places, 2) if (a, b) not in links]
empty = world([])
filled = world([far[k] for k in rng.choice(len(far), 2, replace=False)])
regions = [set(r) for k in range(1, 4) for r in itertools.combinations(places, k)]
cut = lambda whole, r: sum((a in r) != (b in r) for a, b in whole[2])
check("In empty space the price of a cut is the number of links across it, for every region", all(abs(price(empty, r) - cut(empty, r)) < 1e-8 for r in regions), f"{len(regions)} regions, {len(links)} links")
check("With things in it: the links, and what has been brought whose other half is on the other side", all(abs(price(filled, r) - cut(filled, r)) < 1e-8 for r in regions) and any(cut(filled, r) > cut(empty, r) for r in regions))
near = lambda A, B: any((a, b) in links or (b, a) in links for a in A for b in B)


def share(whole, A, B, known):
    """What A and B share, given what is known."""
    f = lambda r: price(whole, r) if r else 0.
    return f(A | known) + f(B | known) - f(A | B | known) - f(known)


worst, most = 0., 0.
for A in regions:
    for B in regions:
        if not A & B and not near(A, B):
            others = [p for p in places if p not in A | B]
            for k in range(len(others) + 1):
                for known in map(set, itertools.combinations(others, k)):
                    worst = max(worst, abs(share(empty, A, B, known)))
                    most = max(most, share(filled, A, B, known))
check("In empty space, what does not touch shares nothing, whatever else is known. With things in it that is false", worst < 1e-8 and most > 1.9, f"{worst:.0e} and {most:.1f} bits")


def big(n, density):
    """Openness of squares in a large net: links, and things that have come from anywhere. Counted, since every pair gives one bit."""
    ends = rng.integers(0, n, size=(int(density * n * n), 2, 2))
    out = []
    for side in (4, 8, 16, 32):
        inside = (ends < side).all(axis=2)
        out.append((4 * side, int((inside[:, 0] != inside[:, 1]).sum())))
    return np.array(out, float)


squares = big(256, 4)
growth = [np.polyfit(np.log([4, 8, 16, 32]), np.log(squares[:, k]), 1)[0] for k in (0, 1)]
check("Links give a price that goes with the edge. Things that have come from anywhere give one that goes with the content. So the area law needs that space is empty: (E)", abs(growth[0] - 1) < 1e-9 and abs(growth[1] - 2) < .25, f"powers {growth[0]:.2f} and {growth[1]:.2f}")

print("--- 3. What has never been together")
n = 10
state = np.zeros((2,) * n, complex)
state[(0,) * n] = 1
shared = {}
for t in range(1, 4):
    for k in range((t + 1) % 2, n - 1, 2):
        state = act(state, turn(4), [k, k + 1])
    one = [openness(state, [k]) for k in range(n)]
    reach = [set(range(n)) for _ in range(n)]
    for k in range(n):                                                            # what at the start can have reached place k: go back step by step
        s = {k}
        for back in range(t, 0, -1):
            s |= {j + d for j in s for d in (-1, 1) if 0 <= j + d < n and (min(j, j + d) - (back + 1) % 2) % 2 == 0}
        reach[k] = s
    for a, b in itertools.combinations(range(n), 2):
        i = one[a] + one[b] - openness(state, [a, b])
        shared.setdefault(bool(reach[a] & reach[b]), []).append(i)
check("Places on a line that start blank and act on their neighbours: two places with no past in common share nothing. Most others share something", max(map(abs, shared[False])) < 1e-9 and np.mean(np.array(shared[True]) > 1e-6) > .9, f"{len(shared[False])} and {len(shared[True])} pairs of places")

print("--- 4. The coin in row odds")
gains = []
for _ in range(200):
    joint = rng.dirichlet(np.ones(4)).reshape(2, 2)                               # odds of (coin, answer), sharing as they like
    q = joint.sum(1)
    given = joint[:, 1] / q
    wrong = rng.uniform(-.2, .2)
    asked = q @ given + wrong                                                     # a price for the answer that is not the mean of the two
    for coin, answer in itertools.product((0, 1), repeat=2):
        sold = asked - answer                                                     # sell the answer
        kept = answer - given[coin]                                               # buy it back, on condition of the coin
        paid = given[coin] - given @ q                                            # and bet on the coin itself
        gains.append(abs(sold + kept + paid - wrong))
check("Whoever gives another price than the mean of the two loses the difference for sure, whatever the coin shares with the answer", max(gains) < 1e-12, "200 coins")

print("--- 5. The rows that use the clause")
folder = first("collab/from_opus/frozen_s5", "docs/toe_sprint5_2026_12/frozen_s5")
chain = (folder / "1_chain.md").read_text(encoding="utf-8")
rows = {}
for line in chain.splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("| ") and len(c) == 8 and c[0] != "Id":
        rows[c[0].replace(" *", "")] = c
needs = {}
while len(needs) < len(rows):
    ready = [k for k, c in rows.items() if k not in needs and all(r in needs for r in c[3].split())]
    if not ready:
        break
    for k in ready:
        needs[k] = set(rows[k][2].split()) | set(rows[k][4].split()) | set().union(*(needs[r] for r in rows[k][3].split()))
page = (folder / "2_who_can_bet.md").read_text(encoding="utf-8")
uses = {a: re.sub(r"[*]", "", b).replace(" and ", ", ").split(", ") for a, b in re.findall(r"^\| \*\*(A ground is at hand|Never together|Empty space)\*\* \|[^|]*\| ([^|]+) \|", page, re.M)}
with_2c = sorted(k for k, c in rows.items() if "2c" in c[2].split())
check("The page sorts every row that names 2c, and each once", sorted(x for v in uses.values() for x in v) == with_2c, f"{len(with_2c)} rows: " + "; ".join(f"{a}: {', '.join(v)}" for a, v in uses.items()))
check("All rows that need it for empty space have (E), and the rows about things do not", all("(E)" in needs[k] for k in uses.get("Empty space", ["whole"])) and not any("(E)" in needs[k] for k in uses.get("Never together", ["H"])))
check("D names (E) itself now", "(E)" in rows["D"][4].split())

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
