"""Sprint 23, turn 7 (Opus). P3 after W24 and W26: how often does one of these small worlds hold a line of patches that goes on forever?

Astra's criterion: draw the ways that can be reached from the start, with an arrow to the next way and one to the twin. All growth ends if and only if this picture has no loop.
A loop needs a way that comes back exactly. That is easy in a small room and hard in a large one. So the loops should fade as soon as patches begin to part later.

Part 1  Astra's rule: found again, with a test that always stops.
Part 2  Share of rules with a loop, for partings that begin at size 9, 11, 13.
Part 3  Does it hang on where the end is?

Run:  python -B -X utf8 -W error s23_t007_small_room_loops.py [seed]
"""
import random
import sys

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
results = []
SMALL = {(0, 0): (1, 0), (1, 0): (0, 0), (1, 1): (2, 0), (2, 0): (1, 1), (2, 3): (3, 0)}


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def look(rule, X, first, early=False, most=60000):
    """Walk through all ways that can be reached. Returns ('none' / 'one' / 'many' loops, ways seen), or 'wide' if there are more than `most`.
    'many': some way on a loop has two arrows that both lead back to it, so the lines that stay multiply.
    One way in 128 parts, from size `first` on. early: the pattern sits in lower bits, so that this share is right from size 9 on."""
    A, B, A2, B2 = rule

    def out(x, k):
        a, y = x, k
        if x < 3:
            a, y = SMALL.get((x, k), (x, k))
        elif k & 3 == 3:
            a, y = x + 1, (k >> 2) << 3
        elif k & 7 == 0:
            a, y = x - 1, ((k >> 3) << 2) | 3
        m, s = (1 << a) - 1, a // 2 + 1
        y = (y * A + B) & m
        to = [(a, y ^ (y >> s))]
        if x >= first and k & 3 in (1, 2) and ((k >> 3) & 63 == 0 if early else (k >> 3) & 1023 < 16):
            m, s = (1 << x) - 1, x // 2 + 1
            y = ((k ^ (k >> 1)) * A2 + B2) & m
            to.append((x, y ^ (y >> s)))
        return [w for w in to if w[0] < X]

    # strongly connected parts (Tarjan, without recursion)
    index, low, on, stack, parts, arrows = {}, {}, set(), [], [], {}
    todo = [((0, 0), None)]
    while todo:
        v, it = todo[-1]
        if it is None:
            if len(index) >= most:
                return "wide", most
            index[v] = low[v] = len(index)
            stack.append(v)
            on.add(v)
            arrows[v] = out(*v)
            it = iter(arrows[v])
            todo[-1] = (v, it)
        for w in it:
            if w not in index:
                todo.append((w, None))
                break
            if w in on:
                low[v] = min(low[v], index[w])
        else:
            todo.pop()
            if todo:
                u = todo[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                part = []
                while True:
                    w = stack.pop()
                    on.discard(w)
                    part.append(w)
                    if w == v:
                        break
                if len(part) > 1 or v in arrows[v]:
                    parts.append(set(part))
    kind = "none"
    for part in parts:
        kind = "many" if any(sum(w in part for w in arrows[v]) > 1 for v in part) else max(kind, "one", key=("none", "one", "many").index)
        if kind == "many":
            break
    return kind, len(index)


def leaves(rule, X):
    """Does the first line reach X? It does if it never comes back to a way it has been in."""
    A, B = rule[:2]
    x = k = 0
    seen = set()
    while x < X:
        if (x, k) in seen:
            return False
        seen.add((x, k))
        if x < 3:
            x, k = SMALL.get((x, k), (x, k))
        elif k & 3 == 3:
            x, k = x + 1, (k >> 2) << 3
        elif k & 7 == 0:
            x, k = x - 1, ((k >> 3) << 2) | 3
        k = (k * A + B) & ((1 << x) - 1)
        k ^= k >> (x // 2 + 1)
    return True


# ---------------------------------------------------------------- 1
print("--- 1. Astra's rule")
astra = (50581, 41589, 74994299, 9135345)
kind, ways = look(astra, 60, 13)
check("The first line gets out, and yet there are loops of the kind that multiplies", leaves(astra, 124) and kind == "many", f"{ways} ways seen below size 60")

# ---------------------------------------------------------------- 2
print("--- 2. How often?")
dice = random.Random(7000 + SEED)
rules = [tuple(dice.getrandbits(64) | 1 for _ in range(4)) for _ in range(5000)]
free = [r for r in rules if leaves(r, 34)]
share = len(free) / len(rules)
check("About half of all rules let the start get away. In the others it goes round in a circle and never has a room at all", .45 < share < .55, f"{share:.3f} of {len(rules)}")
table = {}
for first in (9, 11, 13):
    kinds = [look(r, 34, first, True)[0] for r in free]
    table[first] = (kinds.count("one") + kinds.count("many"), kinds.count("many"), kinds.count("wide"))
check("Among those that get away: loops are there, but rare, and the later the partings begin, the rarer", table[9][0] > table[11][0] >= table[13][0] and table[9][0] > 4 * table[13][0] and table[9][0] < .03 * len(free), f"of {len(free)}: " + ", ".join(f"partings from size {f}: {a} with a loop, {b} that multiply" for f, (a, b, _) in table.items()))
turn4 = [look(r, 34, 13)[0] for r in free]
bad, wide = turn4.count("one") + turn4.count("many"), turn4.count("wide")
check("With the partings of turn 4: about one rule in a thousand or fewer", bad + wide <= 12, f"{bad} of {len(free)}, {turn4.count('many')} of them multiply; {wide} not settled because more than 60000 ways can be reached")

# A second way to fail (found with seed 2, rule 2331 of those that get away): the odds of going up and down are not those of the count
odd = (15939102823253327873, 13228147118267510835, 16826935548547371559, 12742400136986330307)
check("One rule found on the way: its first multiplier is 1 up to a multiple of 2^14, so it hardly stirs. Its patches linger at sizes 20 to 24 and more than 60000 ways are reached", odd[0] % 2 ** 14 == 1 and leaves(odd, 34) and look(odd, 34, 13)[0] == "wide", "the count is right for nearly all rules, and wrong for some")

# ---------------------------------------------------------------- 3
print("--- 3. Where the end is")
some = [r for r in free[:1000]]
near, far = [look(r, 26, 9, True)[0] for r in some], [look(r, 34, 9, True)[0] for r in some]
moved = sum(a != b for a, b in zip(near, far) if 'wide' not in (a, b))
check("It hardly matters. The loops lie in small sizes, where few ways make it easy to come back exactly", moved <= 3 and any(a != "none" for a in far), f"end at 26 or at 34: {moved} of {len(some)} rules differ, {sum(a != 'none' for a in far)} have a loop")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
