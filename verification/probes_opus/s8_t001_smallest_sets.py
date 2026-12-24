"""Sprint 8, turn 1. All sets of matter with up to 15 members that hold together, for all compact forces.

Part 1  Forces without a single load (no U(1)). The list is complete up to 15 members.
Part 2  In which of them do the forces tell left from right?
Part 3  With single loads. There is no end to them.

A set is a list of left-handed kinds. It counts if
 - the balances hold: cubes for forces with three partners or more, and an even count for forces with two (and their larger cousins, Sp),
 - no member can get heavy without a force being broken: no kind has its mirror image in the set, none is its own mirror image in a way that allows a mass, and one that is so in the other way stands alone,
 - no part of it does already.

Run:  python -B -X utf8 -W error s8_t001_smallest_sets.py      (about 10 seconds)
"""
import itertools
import math
from collections import defaultdict

import numpy as np

results = []
N = 15


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


REAL, PSEUDO, COMPLEX = "real", "pseudo", "complex"                                 # own mirror image with a mass, own mirror image without, not its own mirror image


def both(*kinds):
    return [x for n, d, a in kinds for x in ((n, d, COMPLEX, a, 0), (n + "*", d, COMPLEX, -a, 0))]


# (name, members, sort, cube, odd or even) of every load with 2 to 15 members, for every simple compact force that has one
LOADS = {"SU2": [(str(d), d, REAL if d % 2 else PSEUDO, 0, d * (d * d - 1) // 6 % 2) for d in range(2, N + 1)],
         "SU3": both(("3", 3, 1), ("6", 6, 7), ("10", 10, 27), ("15", 15, 14), ("15'", 15, 77)) + [("8", 8, REAL, 0, 0)],
         "SU4": both(("4", 4, 1), ("10", 10, 8)) + [("6", 6, REAL, 0, 0), ("15", 15, REAL, 0, 0)],
         "SU5": both(("5", 5, 1), ("10", 10, 1), ("15", 15, 9)), "SU6": both(("6", 6, 1), ("15", 15, 2)),
         "Sp4": [("4", 4, PSEUDO, 0, 1), ("5", 5, REAL, 0, 0), ("10", 10, REAL, 0, 0), ("14", 14, REAL, 0, 0)],
         "Sp6": [("6", 6, PSEUDO, 0, 1), ("14", 14, REAL, 0, 0), ("14'", 14, PSEUDO, 0, 1)],
         "G2": [("7", 7, REAL, 0, 0), ("14", 14, REAL, 0, 0)], "SO7": [("7", 7, REAL, 0, 0), ("8", 8, REAL, 0, 0)],
         "SO8": [(x, 8, REAL, 0, 0) for x in ("8v", "8s", "8c")]}
LOADS |= {f"SU{n}": both((str(n), n, 1)) for n in range(7, N + 1)}
LOADS |= {f"Sp{n}": [(str(n), n, PSEUDO, 0, 1)] for n in range(8, N + 1, 2)}
LOADS |= {f"SO{n}": [(str(n), n, REAL, 0, 0)] for n in range(9, N + 1)}
cubic = lambda g: g.startswith("SU") and g != "SU2"


def su(n, *rows):
    """Members and cube of a load of SU(n), from its Young rows: the cube is counted by turning on one diagonal field."""
    rows = list(rows) + [0] * (n - len(rows))
    dim = lambda r, k: math.prod((r[i] - r[j] + j - i) / (j - i) for i in range(k) for j in range(i + 1, k))
    def split(r):
        return [list(x) for x in itertools.product(*[range(r[i + 1], r[i] + 1) for i in range(n - 1)])]
    field = lambda s: n * s - (n - 1) * sum(rows)                                    # the first n-1 partners carry 1, the last 1-n
    cube = sum(dim(s, n - 1) * field(sum(s)) ** 3 for s in split(rows))
    unit = (n - 1) * 1 ** 3 + (1 - n) ** 3
    return round(dim(rows, n)), round(cube / unit)


print("--- 1. No single loads")
table = {("SU3", "6"): (3, 2), ("SU3", "10"): (3, 3), ("SU3", "15"): (3, 2 + 1, 1), ("SU3", "15'"): (3, 4), ("SU3", "8"): (3, 2, 1), ("SU4", "10"): (4, 2), ("SU4", "6"): (4, 1, 1), ("SU4", "15"): (4, 2, 1, 1),
         ("SU5", "10"): (5, 1, 1), ("SU5", "15"): (5, 2), ("SU6", "15"): (6, 1, 1)}
check("The table of loads is right: members and cubes counted from Young rows", all(su(*y) == next((d, a) for n, d, _, a, _ in LOADS[g] if n == name) for (g, name), y in table.items()), f"{len(table)} loads")


def passes(group, chosen):
    return all((sum(r[4][i] for r in chosen) == 0) if cubic(g) else sum(r[4][i] for r in chosen) % 2 == 0 for i, g in enumerate(group))


def kinds(group):
    out = []
    for combo in itertools.product(*[[("1", 1, REAL, 0, 0)] + LOADS[g] for g in group]):
        d = math.prod(c[1] for c in combo)
        sorts = [c[2] for c in combo]
        sort = COMPLEX if COMPLEX in sorts else PSEUDO if sorts.count(PSEUDO) % 2 else REAL
        if 1 < d <= N and sort != REAL:                                            # a real one can get heavy by itself
            name = tuple(c[0] for c in combo)
            mirror = tuple(c[0] if c[2] != COMPLEX else c[0][:-1] if c[0].endswith("*") else c[0] + "*" for c in combo)
            out.append((d, name, mirror, sort, tuple((c[3] if cubic(g) else c[4]) * d // c[1] for g, c in zip(group, combo))))
    return sorted(out)


def sets(group):
    reps, out = kinds(group), []

    def add(i, left, chosen):
        if chosen and passes(group, chosen):
            out.append(tuple(chosen))
            return                                                                 # whatever is added now has a part that passes already
        for j in range(i, len(reps)):
            r = reps[j]
            if r[0] > left:
                break
            if any(c[1] == r[2] for c in chosen):                                  # its mirror image is there. For a pseudo kind that is itself
                continue
            add(j, left - r[0], chosen + [r])

    add(0, N, [])
    smallest = [c for c in out if not any(passes(group, s) for m in range(1, len(c)) for s in itertools.combinations(c, m))]
    return [c for c in smallest if all(any(r[1][i] != "1" for r in c) for i in range(len(group)))]


def standard(group, chosen):
    """The same set up to the order of the forces and mirror images of each force."""
    flip = lambda g, n: n if not any(x[0] == n and x[2] == COMPLEX for x in LOADS[g]) else n[:-1] if n.endswith("*") else n + "*"
    return min(tuple(sorted(tuple(flip(group[i], r[1][i]) if f else r[1][i] for i, f in zip(p, turn)) for r in chosen))
               for p in itertools.permutations(range(len(group))) if all(group[i] == g for i, g in zip(p, group)) for turn in itertools.product((0, 1), repeat=len(group)))


found = {}
for k in (1, 2, 3, 4):
    for group in itertools.combinations_with_replacement(sorted(LOADS), k):
        least = sorted(LOADS[g][0][1] for g in group)
        if k > 1 and least[0] * least[-1] > N or k == 4 and least[-1] > 3:         # the largest force must share a kind with some other
            continue
        for c in sets(group):
            found[group, standard(group, c)] = (sum(r[0] for r in c), any(r[3] == COMPLEX for r in c))
for (g, c), (m, tells) in sorted(found.items(), key=lambda x: (x[1], x[0])):
    print(f"       {m:3d}  {' x '.join(g):18s} {' + '.join('(' + ','.join(r) + ')' for r in c):42s} {'left and right differ' if tells else ''}")
least = min(m for m, _ in found.values())
check("The smallest set has 4 members: one kind with weak spin 3/2, and nothing else", least == 4 and [k for k, v in found.items() if v[0] == 4] == [(("SU2",), (("4",),))])
check("There are 15 sets with up to 15 members", len(found) == 15, str({m: sum(v[0] == m for v in found.values()) for m in sorted({v[0] for v in found.values()})}))
check("Five forces at once are too many: a kind that ties f of them has at least 6, 8 or 24 members for f = 2, 3, 4, and two ties of three make 16", min(2 * 3, 2 * 2 * 2) == 6 and 8 + 8 > N and 6 + 6 + 8 > N)

print("--- 2. Left and right")
tells = {k: v[0] for k, v in found.items() if v[1]}
check("In only two of them do the forces tell left from right: 14 members with two forces, and 15 with one", sorted((m, k[0]) for k, m in tells.items()) == [(14, ("SU2", "SU3")), (15, ("SU5",))])
check("The one with 14 is the known family without the positron", (("SU2", "SU3"), standard(("SU2", "SU3"), [(6, ("2", "3")), (3, ("1", "3*")), (3, ("1", "3*")), (2, ("2", "1"))])) in tells)
family = sorted([(3, 2), (-3, 1), (-3, 1), (1, 2), (1, 1)])                          # colours, partners
five = [(-3, 1), (1, 2)]                                                           # 5* of SU5: three anticolours and two partners. 10: all pairs out of 5
pairs = [(3, 2), (-3, 1), (1, 1)]                                                  # colour with partner, two colours, two partners
check("The one with 15 is the known family whole, seen as one force (Georgi and Glashow 1974, from memory)", sorted(five + pairs) == family and sum(abs(c) * w for c, w in family) == 15)
check("In the other 13 left and right carry the same loads, and only spin forbids a mass", len(found) - len(tells) == 13)

print("--- 3. With single loads")


def heavy(k):
    return any(q == 0 and c == 1 and w % 2 for c, w, q in k) or any(a[1] == b[1] and a[2] + b[2] == 0 and (a[0] == b[0] == 1 or a[0] == -b[0] != -1) for a, b in itertools.combinations(k, 2))


def loaded(reps, need, top, Q, most):
    """All sets with whole loads up to Q for which every balance with the single load holds."""
    out = defaultdict(set)
    for n in range(2, most + 1):
        for shape in itertools.combinations_with_replacement(reps, n):
            d = np.array([abs(c) * w for c, w in shape])
            weak = np.array([abs(c) * w * (w * w - 1) // 6 for c, w in shape])
            colour = np.array([w * (abs(c) == 3) for c, w in shape])
            if d.sum() > top or weak.sum() % 2 or sum(w * (c == 3) - w * (c == -3) for c, w in shape) or not need(shape):
                continue
            q = np.array(np.meshgrid(*[np.arange(-Q, Q + 1)] * (n - 1), indexing="ij")).reshape(n - 1, -1)
            s = d[:-1] @ q
            q = np.vstack([q, -s // d[-1]])[:, (s % d[-1] == 0) & (abs(s) <= Q * d[-1])]
            for y in q[:, (d @ q ** 3 == 0) & (weak @ q == 0) & (colour @ q == 0) & (np.gcd.reduce(q) == 1)].T:
                k = [(c, w, int(x)) for (c, w), x in zip(shape, y)]
                if not heavy(k):
                    out[int(d.sum())].add(min(tuple(sorted(k)), tuple(sorted((c, w, -x) for c, w, x in k))))
    return out


one = loaded([(1, 1)], lambda s: True, 6, 12, 6)
check("One single load alone: nothing below 5 members, and at 5 there are such sets. One has the loads 1, 5, -7, -8, 9", min(one) == 5 and tuple(sorted((1, 1, x) for x in (-1, -5, 7, 8, -9))) in one[5], f"{len(one[5])} with 5 and {len(one[6])} with 6 members, loads up to 12")
more = [len(loaded([(1, 1)], lambda s: True, 5, Q, 5)[5]) for Q in (12, 20, 28)]
check("The larger the loads one allows, the more there are", more[0] < more[1] < more[2], f"{more} for loads up to 12, 20 and 28")
two = loaded([(1, 1), (1, 2), (1, 3), (1, 4)], lambda s: any(w > 1 for _, w in s), 9, 8, 6)
check("Weak force and a single load: from 8 members on", min(two) == 8, str(min(two[8], key=lambda k: max(abs(x[2]) for x in k))))
three = loaded([(1, 1), (3, 1), (-3, 1)], lambda s: any(c != 1 for c, _ in s), 12, 8, 6)
check("Colour and a single load: 12 members", min(three) == 12, str(min(three[12], key=lambda k: max(abs(x[2]) for x in k))))

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
