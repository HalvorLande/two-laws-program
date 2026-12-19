"""Exact controls for boundary_and_fronts.md. Python 3.10+, standard library."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


def contracts():
    # Check every nonnegative integer schedule
    # with T(1) = 2 through six uses that passes the singleton split rule.
    count = 0
    for tail in product(*(range(2 * n + 3) for n in range(2, 7))):
        t = (0, 2, *tail)
        if all(y <= x + t[1] for x, y in zip(t, t[1:])):
            assert all(p <= n * t[1] for n, p in enumerate(t))
            count += 1
    # At a one-slot excess the challenge m = S + 1 already fails.
    for setup, single, h in product(range(100), range(12), range(4)):
        m = setup + 1
        assert (h + single + 1 - h) * m > setup + single * m

    # One installed path on the paired tree, one owner's ledger.
    # Charge one hop per bit, one operation to compare and record.
    # Pay *before* earning the next completion's increment.
    uses = 0
    for r in (1, 4, 16, 64):
        word = "abAB" * r
        assert all(word.count(a) == word.count(a.upper()) for a in "ab")
        assert all(a.swapcase() != b for a, b in zip(word, word[1:]))
        length = len(word)
        cost = length + 1
        balance = cost**2
        for i in range(4 * cost):
            x, y = divmod(i % 4, 2)
            packet = x
            for _ in word:
                balance -= 1
                assert balance >= 0
            verdict = packet == y
            balance -= 1
            assert balance >= 0 and verdict == (x == y)
            balance += 2 * i + 1
            assert balance == cost**2 + (i + 1)**2 - cost * (i + 1)
            uses += 1
    print(f"Tariffs: {count} split schedules, 4800 challenges, {uses} prepaid checks")


def outer(v):
    return tuple(a * b for a in v for b in v)


def matrix(steps):
    return tuple(map(sum, zip(*(outer(v) for v in steps))))


def forms():
    # Unwrapped increments on a periodic cell. Positive ports each
    # permute the sheets, including a noncommuting pair of permutations.
    steps = ((1, 0), (0, 1), (1, 1))
    tensor = matrix(steps)
    assert tensor == (2, 1, 1, 2)
    for sheets in (1, 2, 3, 5):
        sites = list(product(range(4), range(4), range(sheets)))
        edges = []
        for j, (a, b) in enumerate(steps):
            images = set()
            for x, y, s in sites:
                t = ((s + 1) if j == 0 else (-s if j == 1 and x % 2 else s))
                v = ((x + a) % 4, (y + b) % 4, t % sheets)
                images.add(v)
                edges.append(((x, y, s), v, (a, b)))
            assert len(images) == len(sites)
        # Corrector cross term vanishes on every indicator basis vector.
        for p, q in product(range(-2, 3), repeat=2):
            drift = dict.fromkeys(sites, 0)
            energy = 0
            for u, v, (a, b) in edges:
                z = p * a + q * b
                drift[u] -= z
                drift[v] += z
                energy += z * z
            assert all(value == 0 for value in drift.values())
            assert energy == len(sites) * (2*p*p + 2*p*q + 2*q*q)
            assert (energy == 0) == (p == q == 0)
    # Period-two horizontal cells: internal move 0, then 1 cell.
    # Add the intra-cell offset to recover 1/2 at BOTH steps.
    increments = [0 + Q(1, 2), 1 - Q(1, 2)]
    assert sum((2 * z)**2 for z in increments) / 2 == 1
    assert matrix(((2, 0), (0, 1))) == (4, 0, 0, 1)
    print("Port forms: 4 sheet counts x 25 slopes, cell and stride controls")


def contacts():
    # A always preserves the lane. B agrees with A or crosses lanes.
    # Collapse equal contacts and pin both fibres at the two ends.
    def solve(switches):
        conductance = []
        for cross in switches:
            neighbours = [{s, s ^ cross} for s in (0, 1)]
            conductance.append(len(neighbours[0]))
            assert len(neighbours[0]) == len(neighbours[1])
        total = sum(Q(1, c) for c in conductance)
        drops = [1 / (c * total) for c in conductance]
        assert sum(drops) == 1
        assert len({c * z for c, z in zip(conductance, drops)}) == 1
        return len(switches) * sum(c * z**2 for c, z in zip(conductance, drops))

    assert solve([0, 1] * 8) == Q(4, 3)
    assert solve([0, 0, 0, 1] * 4) == Q(8, 7)
    # Mix motifs so a local balanced flip remains uniformly close.
    motifs = ([0, 0, 0, 1], [0, 1, 0, 1])
    switches = list(motifs[0])
    values = []
    for i in range(1, 6):
        motif = motifs[i % 2]
        switches.extend(motif * (i * len(switches) // 4))
        assert all(any(switches[k:k+4]) for k in range(len(switches)-3))
        value = solve(switches)
        assert abs(value - solve(motif)) <= Q(2, 9 * (i + 1))
        values.append(str(value))
    # A sheet-odd +/-1 plateau on L sites away from the only switch.
    # Two boundary edges per lane, unit energy per boundary edge.
    for size in (8, 32, 128, 512):
        f = [0] + [1] * size + [0]
        energy = 2 * sum((a-b)**2 for a, b in zip(f, f[1:]))
        assert Q(energy, 2 * size) == Q(2, size)
    print("Simple-contact coefficients: 4/3, 8/7. Block endpoints:", *values)


def fronts():
    # Subdivide a rooted spanning tree by integer radial delays.
    # Build only the cumulative ball under test. Interior buffers on
    # outward edges cannot provide an earlier route back in a tree.
    horizon = 60
    radius = horizon // 3
    origin = (0, 0)
    adj = {origin: set()}
    times = {origin: 0}
    for x, y in product(range(-radius, radius+1), repeat=2):
        t = isqrt(9 * (x*x + y*y))
        if t == 0 or t > horizon:
            continue
        a, b = (x, y)
        if abs(x) >= abs(y):
            a -= 1 if x > 0 else -1
        else:
            b -= 1 if y > 0 else -1
        delay = t - isqrt(9 * (a*a + b*b))
        assert 1 <= delay <= 3
        times[x, y] = t
        prev = (a, b)
        for k in range(1, delay + 1):
            node = (x, y, k) if k < delay else (x, y)
            adj.setdefault(prev, set()).add(node)
            adj.setdefault(node, set()).add(prev)
            prev = node
    assert sum(map(len, adj.values())) == 2 * (len(adj) - 1)

    # A perturbation set represents the bits differing from the zero run.
    def combine(now, old):
        result = old.copy()
        for u in now:
            result.symmetric_difference_update(adj[u])
        return result

    def propagate(source, steps):
        first = {source: 0}
        now, old = {source}, set()
        for t in range(1, steps+1):
            nxt = combine(now, old)
            assert combine(now, nxt) == old
            now, old = nxt, now
            for u in now:
                first.setdefault(u, t)
        return first

    first = propagate(origin, horizon)
    assert {v: first[v] for v in times} == times
    second = propagate((1, 1), horizon + times[1, 1])
    assert all(abs(second[v] - times[v]) <= times[1, 1] for v in times)
    # Equal arrival on an axis and a Pythagorean direction.
    assert times[20, 0] == times[12, 16] == 60
    assert first[20, 0] == first[12, 16] and 20 != 12 + 16
    print(f"Reversible front: {len(times)} sites, {len(adj)-len(times)} buffers, two sources")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    contracts()
    forms()
    contacts()
    fronts()
