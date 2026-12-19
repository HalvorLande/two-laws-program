"""Cross-check physical repair and late order replay without external packages."""

from collections import Counter, deque
from functools import cache
from itertools import permutations, product
from math import comb, factorial
import json


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def orbit(ops, seed, action):
    distance = {seed: 0}
    q = deque([seed])
    while q:
        x = q.popleft()
        for a in ops:
            y = action(a, x)
            if y not in distance:
                distance[y] = distance[x]+1
                q.append(y)
    return distance


def census(n):
    # All ordered pairs, grouped only by conjugacy of the first permutation.
    # The second still ranges over S_n. No freeness or transitivity required.
    perms = list(permutations(range(n)))
    ids = {p: i for i, p in enumerate(perms)}
    times = [[ids[compose(a, b)] for b in perms] for a in perms]
    inv = [ids[inverse(p)] for p in perms]
    mul = lambda a, b: times[a][b]
    act = lambda a, x: perms[a][x]
    assert perms[0] == tuple(range(n))
    pairs = checks = cases = 0
    saturated = Counter()
    unseen = set(range(len(perms)))
    while unseen:
        a = min(unseen)
        same = {mul(g, mul(a, inv[g])) for g in range(len(perms))}
        unseen -= same
        for b in range(len(perms)):
            cases += 1
            pairs += len(same)
            ops = (a, inv[a], b, inv[b])
            group = orbit(ops, 0, mul)
            # Independent target by normal closure of [a,b].
            c = mul(a, mul(b, mul(inv[a], inv[b])))
            conjugates = {mul(g, mul(c, inv[g])) for g in group}
            derived = set(orbit(conjugates, 0, mul))

            # Evaluate ALL orders of each balanced inventory by dynamic
            # programming. The last call is the only case split.
            @cache
            def effects(counts):
                if not any(counts):
                    return {0}
                out = set()
                for i, count in enumerate(counts):
                    if count:
                        prev = counts[:i] + (count-1,) + counts[i+1:]
                        out.update(times[ops[i]][v] for v in effects(prev))
                return out

            prev = {0}
            for r in range(1, len(derived)+1):
                now = effects((r,)*4)
                assert prev <= now <= derived
                assert len(now) >= min(r+1, len(derived))
                if now == derived:
                    saturated[r] += len(same)
                    break
                assert prev != now
                prev = now
            else:
                raise AssertionError("unsaturated order effects")

            # Physical returns at each start, independently of the late
            # transformation count. Test the additive distance bound.
            fibres = [frozenset(act(h, x) for h in now) for x in range(n)]
            for x in range(n):
                d = orbit(ops, x, act)
                defects = fibres[x]
                radius = max(d[z] for z in defects)
                for y in d:
                    assert len(fibres[y]) == len(defects)
                    qdist = min(d[z] for z in fibres[y])
                    assert qdist <= d[y] <= qdist + radius
                    assert fibres[act(a, act(b, y))] == fibres[act(b, act(a, y))]
                    checks += len(same)
            effects.cache_clear()
    assert pairs == factorial(n)**2
    return pairs, cases, checks, saturated


def controls():
    # Test the infinite examples without wrapping at a finite boundary.
    @cache
    def dihedral(i, j):
        if i == j == 0:
            return {0}
        out = set()
        if i:
            out.update(-x for x in dihedral(i-1, j))
        if j:
            out.update(1-x for x in dihedral(i, j-1))
        return out

    @cache
    def matching(i, j):
        # Actual perfect matchings on the full integer line, starting
        # at zero. The same physical contacts support translations.
        if i == j == 0:
            return {0}
        out = set()
        if i:
            out.update(x + (1 if x % 2 == 0 else -1) for x in matching(i-1, j))
        if j:
            out.update(x + (-1 if x % 2 == 0 else 1) for x in matching(i, j-1))
        return out

    table = []
    for r in range(1, 11):
        # Reflections are self-inverse. Every such word has even
        # length and is a translation, determined by its value at 0.
        answers = dihedral(2*r, 2*r)
        assert answers == set(range(-2*r, 2*r+1, 2))
        assert matching(2*r, 2*r) == set(range(-4*r, 4*r+1, 4))

        # A finite strip of defects on the infinite two-lane line.
        # T walks out r sites and comes home. At a selected subset
        # of positions operate the switch that only acts at origin.
        # Pad with cancelling pairs. Counts of each sign are r.
        actions = set()
        for subset in product((0, 1), repeat=r+1):
            if sum(subset) % 2:
                continue
            chosen = [j for j, on in enumerate(subset) if on]
            pad = (2*r - len(chosen))//2
            visits = [0]*(2*pad) + chosen
            switches = [1 if j < r else -1 for j in range(2*r)]
            assert len(visits) == 2*r and sum(switches) == 0
            # A later choice of starting column distinguishes all actions.
            def replay(start):
                x = start
                lane = 0
                for j in range(r+1):
                    for _ in range(visits.count(j)):
                        if x == 0:
                            lane ^= 1
                    if j < r:
                        x += 1
                for _ in range(r):
                    x -= 1
                assert x == start and lane == subset[-start]
                return lane

            actions.add(tuple(replay(start) for start in range(-r, 1)))
        assert len(actions) == 2**r
        table.append((r, len(answers), len(actions), comb(2*r, r)))

    # Positive a,b steps in a tree never cancel. A common inverse suffix
    # preserves distinct endpoints. Evaluate by stack reduction, not counts.
    for r in range(1, 8):
        ends = set()
        for first in product((1, 2), repeat=2*r):
            if sum(first) != 3*r:
                continue
            stack = []
            for op in first + (-1,)*r + (-2,)*r:
                if stack and stack[-1] == -op:
                    stack.pop()
                else:
                    stack.append(op)
            ends.add(tuple(stack))
        assert len(ends) == comb(2*r, r) and max(map(len, ends)) == 4*r
    return table[-1]


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rows = [census(n) for n in range(1, 6)]
    return dict(pairs=sum(t[0] for t in rows), representatives=sum(t[1] for t in rows),
                distance_checks=sum(t[2] for t in rows),
                first_full_inventory=dict(sorted(sum((t[3] for t in rows), Counter()).items())),
                r_reflections_switches_tree_bound=controls())


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
