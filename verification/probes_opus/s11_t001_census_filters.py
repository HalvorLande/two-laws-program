"""Sprint 11, turn 1. Three filters on the 15 smallest sets of matter, and on the longer list up to 20 members.

The filters were written down first: s11_t001_filters_written_first.md.

Part 1  The loads, made from highest weights, and the list of Sprint 8 made again in this other way.
Part 2  F1: rooms without a spin structure. A closed form for the count.
Part 3  F2 and F3: do the forces weaken at short lengths?
Part 4  The three together on the 15 sets.
Part 5  The cap lifted to 20 members.
Part 6  Rivals with one force like electricity.
Part 7  No set of plain weak spins passes, whatever its size.

Run:  python -B -X utf8 -W error s11_t001_census_filters.py [cap]
"""
import itertools
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache

import numpy as np

CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 20
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


REAL, PSEUDO, COMPLEX = "real", "pseudo", "complex"

# ---------------------------------------------------------------- simple forces


def simple_roots(kind, n):
    """Simple roots in an orthonormal frame, long roots with length squared 2."""
    e = lambda i, d: [F(int(i == j)) for j in range(d)]
    minus = lambda a, b: [x - y for x, y in zip(a, b)]
    plus = lambda a, b: [x + y for x, y in zip(a, b)]
    if kind == "SU":
        return [minus(e(i, n), e(i + 1, n)) for i in range(n - 1)], F(1)
    if kind == "SO":
        r = n // 2
        last = e(r - 1, r) if n % 2 else plus(e(r - 2, r), e(r - 1, r))
        return [minus(e(i, r), e(i + 1, r)) for i in range(r - 1)] + [last], F(1)
    if kind == "Sp":                                                               # long roots 2e_i: scale all lengths squared by 1/2
        r = n // 2
        return [minus(e(i, r), e(i + 1, r)) for i in range(r - 1)] + [[2 * x for x in e(r - 1, r)]], F(1, 2)
    if kind == "G":                                                                # short root first
        return [[F(1), F(-1), F(0)], [F(-2), F(1), F(1)]], F(1, 3)
    raise ValueError(kind)


@lru_cache(None)
def algebra(kind, n):
    roots, scale = simple_roots(kind, n)
    r = len(roots)
    dot = lambda a, b: scale * sum(x * y for x, y in zip(a, b))
    gram = [[dot(a, b) for b in roots] for a in roots]
    cartan = [[2 * gram[i][j] / gram[j][j] for j in range(r)] for i in range(r)]
    positive, layer = {tuple(int(i == j) for j in range(r)) for i in range(r)}, None
    layer = set(positive)
    while layer:                                                                   # add simple roots as long as strings allow
        new = set()
        for a in layer:
            for j in range(r):
                p, b = 0, list(a)
                while True:
                    b[j] -= 1
                    if tuple(b) in positive:
                        p += 1
                    else:
                        break
                if p - sum(a[i] * cartan[i][j] for i in range(r)) > 0:
                    c = list(a)
                    c[j] += 1
                    new.add(tuple(c))
        layer = new - positive
        positive |= layer
    inverse = np.array([[float(x) for x in row] for row in cartan])
    inverse = [[F(x).limit_denominator(1000) for x in row] for row in np.linalg.inv(inverse).tolist()]
    return r, gram, cartan, sorted(positive), inverse


def describe(kind, n, w):
    """Members, index, sort and N-ality data of the load with highest weight w (Dynkin labels)."""
    r, gram, cartan, positive, inverse = algebra(kind, n)
    half = [gram[i][i] / 2 for i in range(r)]
    pair = lambda u, a: sum(u[i] * a[i] * half[i] for i in range(r))              # weight in Dynkin labels with root in simple roots
    d = F(1)
    for a in positive:
        d *= F(pair([x + 1 for x in w], a), pair([1] * r, a))
    in_roots = lambda u: [sum(u[i] * inverse[i][j] for i in range(r)) for j in range(r)]
    c2 = pair([x + 2 for x in w], in_roots(w))
    group = 2 * len(positive) + r
    index = d * c2 / 2 / group
    if kind == "SU":
        dual = tuple(reversed(w))
    elif kind == "SO" and n % 4 == 2:
        dual = tuple(w[:-2]) + (w[-1], w[-2])
    else:
        dual = tuple(w)
    height = sum(F(2) * pair(w, a) / sum(a[i] * a[j] * gram[i][j] for i in range(r) for j in range(r)) for a in positive)   # odd: no mass alone
    sort = COMPLEX if dual != tuple(w) else PSEUDO if height % 2 else REAL
    return int(d), index, sort, dual


def su_cube(n, w):
    """Cube of a load of SU(n), by turning on one diagonal field."""
    rows = [sum(w[i:]) for i in range(n - 1)] + [0]
    dim = lambda r, k: math.prod((r[i] - r[j] + j - i) / (j - i) for i in range(k) for j in range(i + 1, k))
    split = itertools.product(*[range(rows[i + 1], rows[i] + 1) for i in range(n - 1)])
    total = sum(dim(s, n - 1) * (n * sum(s) - (n - 1) * sum(rows)) ** 3 for s in split)
    return round(total / ((n - 1) + (1 - n) ** 3))


@lru_cache(None)
def loads(kind, n, cap):
    """All loads with 2 to cap members: (name, members, sort, cube, count, index, weight, mirror)."""
    r = algebra(kind, n)[0]
    out, stack, seen = [], [tuple([0] * r)], set()
    while stack:
        w = stack.pop()
        for i in range(r):
            u = tuple(x + (i == j) for j, x in enumerate(w))
            if u in seen:
                continue
            seen.add(u)
            d, t, sort, dual = describe(kind, n, u)
            if d > cap:
                continue
            stack.append(u)
            cube = su_cube(n, u) if kind == "SU" and n > 2 else 0
            odd = int(2 * t) % 2 if (kind, n) == ("SU", 2) or kind == "Sp" else 0
            out.append((str(d) if (kind, n) == ("SU", 2) else f"{d}[{''.join(map(str, u))}]", d, sort, cube, odd, t, u, dual))
    return sorted(out, key=lambda x: (x[1], x[6]))


GROUPS = [("SU", n) for n in range(2, CAP + 1)] + [("Sp", n) for n in range(4, CAP + 1, 2)] + [("SO", n) for n in range(7, CAP + 1)] + [("G", 2)]
name = lambda g: "".join(map(str, g))
casimir = {"SU": lambda n: n, "Sp": lambda n: n // 2 + 1, "SO": lambda n: n - 2, "G": lambda n: 4}
C2 = lambda g: casimir[g[0]](g[1])

print("--- 1. The loads, and the list of Sprint 8 made again")
row = lambda g, d: [(x[2], abs(x[3]), x[5]) for x in loads(*g, 20) if x[1] == d]
check("Known loads come out right: SU(2) 4, 6, 8; SU(3) 6; SU(5) 10; Sp(4) 4, 5; SO(10) 16; SU(6) 20; G2 7",
      row(("SU", 2), 4) == [(PSEUDO, 0, 5)] and row(("SU", 2), 6)[0][2] == F(35, 2) and row(("SU", 2), 8)[0][2] == 42 and row(("SU", 3), 6)[0] == (COMPLEX, 7, F(5, 2))
      and row(("SU", 5), 10)[0] == (COMPLEX, 1, F(3, 2)) and row(("Sp", 4), 4) == [(PSEUDO, 0, F(1, 2))] and row(("Sp", 4), 5) == [(REAL, 0, 1)]
      and row(("SO", 10), 16)[0] == (COMPLEX, 0, 2) and (PSEUDO, 0, 3) in row(("SU", 6), 20) and row(("G", 2), 7) == [(REAL, 0, 1)])


def passes(group, chosen):
    return all((sum(r[4][i] for r in chosen) == 0) if g[0] == "SU" and g[1] > 2 else sum(r[4][i] for r in chosen) % 2 == 0 for i, g in enumerate(group))


def kinds(group, cap):
    out = []
    one = lambda g: ("1", 1, REAL, 0, 0, F(0), tuple([0] * algebra(*g)[0]), tuple([0] * algebra(*g)[0]))
    def walk(i, d, combo):
        if i == len(group):
            if d > 1:
                sorts = [c[2] for c in combo]
                sort = COMPLEX if COMPLEX in sorts else PSEUDO if sorts.count(PSEUDO) % 2 else REAL
                if sort != REAL:
                    out.append((d, tuple(c[6] for c in combo), tuple(c[7] for c in combo), sort,
                                tuple((c[3] if g[0] == "SU" and g[1] > 2 else c[4]) * d // c[1] for g, c in zip(group, combo)),
                                tuple(c[5] * d / c[1] for c in combo), tuple(c[0] for c in combo)))
            return
        for c in [one(group[i])] + loads(*group[i], cap):
            if d * c[1] <= cap:
                walk(i + 1, d * c[1], combo + [c])
    walk(0, 1, [])
    return sorted(out)


def sets(group, cap):
    reps, out = kinds(group, cap), []

    def add(i, left, chosen):
        if chosen and passes(group, chosen):
            out.append(tuple(chosen))
            return
        for j in range(i, len(reps)):
            r = reps[j]
            if r[0] > left:
                break
            if any(c[1] == r[2] for c in chosen) or r[1] == r[2] and r in chosen:
                continue
            add(j, left - r[0], chosen + [r])

    add(0, cap, [])
    zero = [tuple([0] * algebra(*g)[0]) for g in group]
    out = [c for c in out if all(any(r[1][i] != zero[i] for r in c) for i in range(len(group)))]
    return [c for c in out if not any(passes(group, s) for m in range(1, len(c)) for s in itertools.combinations(c, m))]


def mirrors(g, w):
    """The same load under the outer turns of one force."""
    out = {w}
    if g[0] == "SU":
        out.add(tuple(reversed(w)))
    if g[0] == "SO" and g[1] % 2 == 0:
        out.add(tuple(w[:-2]) + (w[-1], w[-2]))
    return out


def standard(group, chosen):
    best = None
    flips = [(lambda w: w, lambda w: tuple(reversed(w))) if g[0] == "SU" and g[1] > 2 else (lambda w: w, lambda w: tuple(w[:-2]) + (w[-1], w[-2])) if g[0] == "SO" and g[1] % 2 == 0 else (lambda w: w,) for g in group]
    for p in itertools.permutations(range(len(group))):
        if any(group[i] != g for i, g in zip(p, group)):
            continue
        for turn in itertools.product(*[flips[i] for i in p]):
            key = tuple(sorted(tuple(f(r[1][i]) for i, f in zip(p, turn)) for r in chosen))
            best = key if best is None or key < best else best
    return best


def census(cap):
    found = {}
    groups = [g for g in GROUPS if loads(*g, cap)]
    small = {g: loads(*g, cap)[0][1] for g in groups}
    for k in range(1, 6):
        for group in itertools.combinations_with_replacement(groups, k):
            least = sorted(small[g] for g in group)
            if k > 1 and least[0] * least[-1] > cap or k == 3 and 2 * least[-1] > cap or k == 4 and 2 * least[-1] + 6 > cap or k == 5 and least[-1] > 3:
                continue
            for c in sets(group, cap):
                found[group, standard(group, c)] = c
    return found


full = census(CAP)
members = lambda c: sum(r[0] for r in c)
first = {k: c for k, c in full.items() if members(c) <= 15}
check("The list of Sprint 8 comes out again from other code: 15 sets with up to 15 members", len(first) == 15 and Counter(map(members, first.values())) == {4: 1, 8: 4, 12: 8, 14: 1, 15: 1})

# ---------------------------------------------------------------- F1
print("--- 2. F1: rooms without a spin structure")


@lru_cache(None)
def turns(g):
    """All ways to put weak-spin turns inside one simple force, with the values h on the simple roots and the index k.

    Kept are those whose -1 is the same number on all of a kind. That holds just when h is even on every root."""
    kind, n = g
    r, gram, cartan, positive, inverse = algebra(kind, n)
    roots, scale = simple_roots(kind, n)
    if kind == "G":                                                                # from memory: indices 0, 1, 3, 4, 28, values on (short, long)
        return tuple(((a, b), F(k)) for (a, b), k in (((0, 0), 0), ((0, 1), 1), ((1, 0), 3), ((0, 2), 4), ((2, 2), 28)) if a % 2 == b % 2 == 0)
    def parts(m, top):
        if m == 0:
            yield ()
        for x in range(min(m, top), 0, -1):
            for rest in parts(m - x, x):
                yield (x,) + rest
    out = []
    for p in parts(n, n):
        count = Counter(p)
        if kind == "Sp" and any(x % 2 and c % 2 for x, c in count.items()) or kind == "SO" and any(x % 2 == 0 and c % 2 for x, c in count.items()):
            continue
        h = sorted((x - 1 - 2 * i for x in p for i in range(x)), reverse=True)
        h = h if kind == "SU" else h[:len(roots[0])]
        k = sum(F(x * (x * x - 1), 6) for x in p) / (2 if kind == "SO" else 1)
        labels = tuple(int(sum(a * b for a, b in zip(root, h))) for root in roots)
        out.append((labels, k))
        if kind == "SO" and n % 2 == 0 and labels[-1] != labels[-2]:
            out.append((labels[:-2] + (labels[-1], labels[-2]), k))
    return tuple((h, k) for h, k in out if not any(x % 2 for x in h))


def top_load(g, w, h):
    """2m of the highest member of load w under the turn h (values of h on simple roots)."""
    inverse = algebra(*g)[4]
    r = len(w)
    return sum(w[i] * inverse[i][j] * h[j] for i in range(r) for j in range(r))


def twisted(group, chosen):
    """None: no turn is -1 on all. Else the set of counts nu found, 1 being a failure."""
    D = members(chosen)
    T = [sum(r[5][i] for r in chosen) for i in range(len(group))]
    options = []
    for i, g in enumerate(group):
        seen = {}
        for h, k in turns(g):
            tops = [top_load(g, r[1][i], h) for r in chosen]
            assert all(t.denominator == 1 for t in tops)
            seen[tuple(int(t) % 2 for t in tops), (4 * k * T[i]) % 32] = (h, k)
        options.append(seen)
    found = {}
    for pick in itertools.product(*[o.items() for o in options]):
        if all(sum(p[0][0][j] for p in pick) % 2 for j in range(len(chosen))):
            nu = F(sum(4 * p[1][1] * t for p, t in zip(pick, T)) - D, 16)
            assert nu.denominator == 1, (group, nu)
            found[int(nu) % 2] = [p[1] for p in pick]
    return found or None


direct = lambda d: sum(((abs(d - 1 - 2 * i)) ** 2 - 1) // 8 for i in range(d)) // 2 % 2
check("The closed form nu = (4T - D)/16 mod 2 gives what a count of zero modes on CP2 gives, for one weak kind with 2 to 60 members",
      all(int((4 * F(d * (d * d - 1), 12) - d) / 16) % 2 == direct(d) for d in range(2, 62, 2)))
check("It fails exactly for weak spin 4r + 3/2, as Wang, Wen and Witten say", [d for d in range(2, 62, 2) if direct(d)] == list(range(4, 62, 8)))
one = lambda g, *ws: tuple((describe(*g, w)[0], (w,), (describe(*g, w)[3],), describe(*g, w)[2], (0,), (describe(*g, w)[1],), ("",)) for w in ws)
check("SO(10) with 16 members passes, as they say", twisted((("SO", 10),), one(("SO", 10), (0, 0, 0, 1, 0))).keys() == {0})


def weak(group, chosen):
    """For each force: is it weaker at short lengths (one loop)?"""
    return [F(11, 3) * C2(g) - F(2, 3) * sum(r[5][i] for r in chosen) for i, g in enumerate(group)]


table = []
for (group, key), c in sorted(full.items(), key=lambda x: (members(x[1]), len(x[0][0]), str(x[0]))):
    t, b = twisted(group, c), weak(group, c)
    table.append(dict(group=group, c=c, D=members(c), nu=t, F1=t is None or 1 not in t, b=b, F2b=any(x > 0 for x in b), F2c=all(x > 0 for x in b), chiral=any(r[3] == COMPLEX for r in c), needs=t is None))
small = [x for x in table if x["D"] <= 15]
check("Ten of the 15 fail F1. The five that pass: 2+6, 8 and 2+10 of SU(2), and the two that no turn makes -1", sum(not x["F1"] for x in small) == 10 and sum(x["needs"] for x in small) == 2 and [x["D"] for x in small if x["F1"]] == [8, 8, 12, 14, 15])

print("--- 3. F2 and F3")
worst = min(min(x["b"]) for x in small)
window = math.log(2.435e18 / 1e-3)                                               # from an MeV to the reduced Planck mass, in GeV
check("F2a removes none: with a cut at the Planck length every force can be weak enough. The tightest needs alpha below", all(2 * math.pi / (float(-min(x["b"])) * window) > 1e-3 for x in small if min(x["b"]) < 0), f"{2 * math.pi / (float(-worst) * window):.4f} an MeV up, b = {float(worst):.1f}")
check("F2b removes four of the 15, all with SU(2) alone", [x["group"] for x in small if not x["F2b"]] == [(("SU", 2),)] * 4)
check("F2c removes seven", sum(not x["F2c"] for x in small) == 7)

print("--- 4. The 15 sets")
show = lambda x: f"{x['D']:4d}  {' x '.join(map(name, x['group'])):18s} {' + '.join('(' + ','.join(r[6]) + ')' for r in x['c']):58s} F1 {'none' if x['needs'] else 'ok  ' if x['F1'] else 'FAIL'}  F2b {'ok  ' if x['F2b'] else 'FAIL'} F2c {'ok  ' if x['F2c'] else 'FAIL'}  b = {', '.join(str(b) for b in x['b']):14s} {'left and right differ' if x['chiral'] else ''}"
for x in small:
    print(show(x))
left = [x for x in small if x["F1"] and x["F2b"]]
check("F1 with F2b, the weaker of the two, leaves two of the 15: the known family without the positron, and SU(5) with 5* + 10", [(x["D"], x["group"]) for x in left] == [(14, (("SU", 2), ("SU", 3))), (15, (("SU", 5),))])
check("F2c, or F3 with no scalar, leaves the same two", [x["D"] for x in small if x["F1"] and x["F2c"]] == [14, 15])
check("No single filter does", all(sum(x[f] for x in small) > 2 for f in ("F1", "F2b", "F2c")), f"F1 leaves {sum(x['F1'] for x in small)}, F2b {sum(x['F2b'] for x in small)}, F2c {sum(x['F2c'] for x in small)}")

print(f"--- 5. The cap lifted to {CAP}")
by = lambda rows: dict(sorted(Counter(x["D"] for x in rows).items()))
print(f"       all sets          {len(table):5d}  {by(table)}")
for label, f in (("F1", lambda x: x["F1"]), ("F1 and F2b", lambda x: x["F1"] and x["F2b"]), ("F1 and F2c", lambda x: x["F1"] and x["F2c"])):
    rows = [x for x in table if f(x)]
    print(f"       {label:17s} {len(rows):5d}  {by(rows)}   left and right differ in {sum(x['chiral'] for x in rows)}, no turn is -1 on all in {sum(x['needs'] for x in rows)}")
rest = [x for x in table if x["D"] > 15 and x["F1"] and x["F2c"]]
print("       Beyond 15, F1 and F2c:")
for x in rest:
    print(show(x))
plain = [x for x in table if x["F1"] and x["F2c"] and not x["chiral"]]
print(f"       Of all that pass F1 and F2c, {len(plain)} have forces that do not tell left from right")
if CAP >= 16:
    check("At 16 members there are rivals: SO(10) with 16, and Pati and Salam's set", any(x["group"] == (("SO", 10),) for x in rest) and any(x["group"] == (("SU", 2), ("SU", 2), ("SU", 4)) and x["D"] == 16 for x in rest))
    check("So the second demand for a principle fails", len(rest) > 2, f"{len(rest)} more sets between 16 and {CAP} members pass F1 and F2c")

print("--- 6. One force like electricity")
rival = [(1, -5), (2, 0), (2, 4), (3, -1)]
T2 = lambda d: F(d * (d * d - 1), 12)
check("Weak force and one load, 8 members: 1(-5) + 2(0) + 2(4) + 3(-1). All balances hold, and the even count",
      sum(d * q ** 3 for d, q in rival) == 0 and sum(d * q for d, q in rival) == 0 and sum(T2(d) * q for d, q in rival) == 0 and sum(2 * T2(d) for d, _ in rival) % 2 == 0)
check("No member can get heavy by itself", not any(a[0] == b[0] and a[1] + b[1] == 0 for a, b in itertools.combinations_with_replacement(rival, 2) if not (a is b and a[0] % 2 == 0)))
check("Its weak force grows strong at long lengths", F(22, 3) - F(2, 3) * sum(T2(d) for d, _ in rival) == F(16, 3))
minus = [th for th in range(4 * 60) if all(((d - 1) % 2 + F(q * th, 120)) % 2 == 1 for d, q in rival)]
check("One turn is -1 on all: -1 of the weak force together with a half turn of the load", minus == [120])
# Rooms: a U(2) bundle E with c1(E) = w2 of the room. In the spectral sequence only H4(BU(2); Z2), spanned by c1^2 and c2, can give a class of dimension 5.
# d2 is dual to Sq2 + w2, w2 = c1: c1^2 -> c1^3, c2 -> c1 c2 + c1 c2 = 0. So at most Z2 is left, and Witten's S4 x S1 is its generator.
sq2 = {"c1c1": {}, "c2": {"c1c2": 1}}
twist = {"c1c1": {"c1c1c1": 1}, "c2": {"c1c2": 1}}
image = {a: {m: (sq2[a].get(m, 0) + twist[a].get(m, 0)) % 2 for m in set(sq2[a]) | set(twist[a])} for a in sq2}
check("In its rooms without a spin structure at most one class is left, the old even count: it passes F1", [a for a in image if not any(image[a].values())] == ["c2"])
b1 = F(2, 3) * sum(d * q * q for d, q in rival)
check("Its load stays weak up to the Planck length if alpha is below", b1 == 40, f"{2 * math.pi / (float(b1) * window):.4f} for the unit load, an MeV up")

print("--- 7. Plain weak spins, whatever the size")
halves = [d for d in range(2, 40, 2) if F(22, 3) - F(2, 3) * T2(d) > 0]
options = [c for m in range(1, len(halves) + 1) for c in itertools.combinations(halves, m) if F(22, 3) - F(2, 3) * sum(map(T2, c)) > 0]
good = [c for c in options if sum(2 * T2(d) for d in c) % 2 == 0 and int((4 * sum(map(T2, c)) - sum(c)) / 16) % 2 == 0]
check("SU(2) alone: no set, of any size, passes the even count, F1 and F2 together", halves == [2, 4] and options == [(2,), (4,), (2, 4)] and not good)
eleven = describe("SO", 11, (0, 0, 0, 0, 1))
t = twisted((("SO", 11),), one(("SO", 11), (0, 0, 0, 0, 1)))
check("But SO(11) with 32 members passes F1 and F2c, and does not tell left from right", eleven[:3] == (32, 4, PSEUDO) and t.keys() == {0} and F(11, 3) * 9 - F(2, 3) * 4 > 0)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
