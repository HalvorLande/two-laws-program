"""Sprint 8, turn 11. What the fifth fresh reader found on pairs, sets and *sides*, counted anew.

Part 1  Which companions give a bunch that carries no load and has half a spin, and which do not.
Part 2  *Sides* needs that each level holds one thing or none.
Part 3  How many kinds a number that is kept by threes or fours takes, if its field is to hold together with gravity.

A bunch is found by counting: the number of ways in which a product of loads turns into no load (characters, exact).

Run:  python -B -X utf8 -W error s8_t011_fifth_reader.py
"""
import itertools
import sys
from collections import Counter

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def weights(load):
    """The weights of a load under a product of turns like those of a spin. A load is a tuple of numbers of members."""
    return Counter(itertools.product(*[range(1 - m, m, 2) for m in load]))


def times(a, b):
    out = Counter()
    for (x, m), (y, n) in itertools.product(a.items(), b.items()):
        out[tuple(p + q for p, q in zip(x, y))] += m * n
    return out


def neutral(loads):
    """How often the product of these loads holds one that no turn changes."""
    total = Counter({(0,) * len(loads[0]): 1})
    for load in loads:
        total = times(total, weights(load))
    k, out = len(loads[0]), 0
    for shift in itertools.product((0, 2), repeat=k):
        out += (-1) ** sum(s == 2 for s in shift) * total[shift]
    return out


def half_spin_bunch(kinds, most=6):
    """The smallest neutral bunch with an odd number of things of spin 1/2. A kind is (load, twice its spin)."""
    for n in range(1, most + 1):
        for bunch in itertools.combinations_with_replacement(kinds, n):
            if sum(s for _, s in bunch) % 2 and neutral([load for load, _ in bunch]):
                return bunch
    return None


print("--- 1. Companions")
four = [((4,), 1)]
check("Weak spin 3/2 alone gives no bunch without load and with half a spin", half_spin_bunch(four, 8) is None)
check("A heavy thing with spin 1/2 and weak spin 1 does as a companion, though it carries a load", len(half_spin_bunch(four + [((3,), 1)])) == 3)
check("So does a thing with spin 0 and the same load", half_spin_bunch(four + [((4,), 0)]) is not None, "one of each")
eight = [((2, 2, 2), 1)]
check("With two partners under each of three forces, a thing with spin 0 that feels only the first does not do, though a turn is -1 on it", half_spin_bunch(eight + [((2, 1, 1), 0)], 8) is None)
check("One with spin 0 and the load of the kind does", half_spin_bunch(eight + [((2, 2, 2), 0)]) is not None)
two_six = [((1, 2), 1), ((3, 2), 1)]
check("The same with (1,2) and (3,2): spin 0 with (2,1) does not do, spin 0 with (1,2) does", half_spin_bunch(two_six + [((2, 1), 0)], 7) is None and half_spin_bunch(two_six + [((1, 2), 0)]) is not None)

print("--- 2. One thing to each level, or none")


def same_way_round(t2):
    """+1 if the way in which two equal loads of weak spin t2/2 make no load stays the same when they change places, -1 if it changes sign."""
    return (-1) ** t2


# Two spins 1/2 without a spin together change sign when they change places. Things that share no level change sign as a whole, others do not.
mass_if_alone, mass_if_many = (lambda t2: same_way_round(t2) * -1 == -1), (lambda t2: same_way_round(t2) * -1 == 1)
check("If each level holds one thing or none, a kind with weak spin 1 can have a mass by itself, and one with 1/2 or 3/2 cannot", mass_if_alone(2) and not mass_if_alone(1) and not mass_if_alone(3))
check("If levels could hold many, it would be the other way round, and *sides* would fail: weak spin 1 has no mass, is its own mirror image, and three of them carry no load", not mass_if_many(2) and neutral([(3,)] * 3) == 1)

print("--- 3. A number kept by threes or fours, with gravity")
fit = lambda n, k: (n * n + 3 * n + 2) * k % (6 * n) == 0 and 2 * k % n == 0          # Hsieh 2018, all kinds with one unit, and with a neutral thing of half a spin
least = {n: next(k for k in range(1, 100) if fit(n, k)) for n in (3, 4)}
check("With a neutral thing of half a spin it takes 9 kinds by threes, and 4 by fours", least == {3: 9, 4: 4}, str(least))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
