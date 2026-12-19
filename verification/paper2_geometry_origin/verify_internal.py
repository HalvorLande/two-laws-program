"""Internal realization on a line and in a growing two-way network.

Run with Python 3.10+ and no dependencies. A finite harness supplies
interventions and picks a legal interleaving. fire reads neither
the horizon nor any global state such as a clock or route table.
"""

from itertools import product
from random import Random
import json

# Ports 0,1 are inverses, as are 2,3. Port 4 changes lanes.
# Tuples identify objects in the harness. The protocol uses references.
def step(v, port):
    word, lane = v
    if port == 4:
        return word, 1 - lane
    if word and word[-1] == (port ^ 1):
        return word[:-1], lane
    return word + (port,), lane


def distance(u, v):
    a, b = u[0], v[0]
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return len(a) + len(b) - 2*i + (u[1] != v[1])


def replay_line(n):
    # Produce the ACTUAL cursor schedule of the flat instance. At
    # reset n the action at n+j needs the earlier bit at n+1-j.
    cursor = 0
    visits = []
    for i in range(1, 2*n+1):
        if i > n:
            visits.append(cursor)
        cursor = i if cursor == 0 else cursor-1
    assert visits == list(range(n, 0, -1))
    traffic = [0] * (2*n-1)
    for target, source in enumerate(visits, n+1):
        for cut in range(source, target):
            traffic[cut-1] += 1
    assert traffic == [min(j, 2*n-j) for j in range(1, 2*n)]
    assert sum(traffic) == n*n
    return sum(traffic)


class Node:
    def __init__(self, back):
        self.back = back
        self.parity = 0
        self.links = {}       # port -> (other cell, inverse port)
        self.inbox = {}       # incoming bit queues
        self.expanded = False
        self.archive = []     # append-only, never inspected by fire

    def available(self):
        # Uncreated branches admit a first local split. A newly
        # installed child cannot start until it hears its parent.
        return all(self.inbox.values())


def join(u, i, v, j, initial):
    assert i not in u.links and j not in v.links
    u.links[i], v.links[j] = (v, j), (u, i)
    u.inbox[i], v.inbox[j] = [0]*initial, [0]*(2-initial)


def pair(back):
    u, v = Node(back), Node(back)
    join(u, 4, v, 4, 1)
    return u, v


def expand(u):
    # At first use install the finite tile for both lanes. The orientation
    # below is relative to u. The other lane can perform the same split.
    v, _ = u.links[4]
    assert not u.expanded and not v.expanded and u.back == v.back
    for port in range(4):
        if port != u.back:
            s, t = pair(port ^ 1)
            join(u, port, s, port ^ 1, 2)
            join(v, port, t, port ^ 1, 2)
    u.expanded = v.expanded = True


def fire(u, x):
    assert u.available()
    if not u.expanded:
        expand(u)
    assert len(u.links) == 5
    old = [u.inbox[i].pop(0) for i in range(5)]
    y = x ^ int(any(old))
    u.archive.append((u.parity, x, y))
    u.parity ^= x
    for v, j in u.links.values():
        assert len(v.inbox[j]) < 2
        v.inbox[j].append(y)
    return old


def shell(t):
    return 2 if t == 0 else 8*3**(t-1)


def oracle(h, choose):
    # Separate synchronous specification. No queue or expansion code.
    vertices = {((), 0), ((), 1)}
    prev = {}
    records = {}
    parity = {}
    for t in range(h+1):
        assert len(vertices) == sum(shell(j) for j in range(t+1))
        current = {}
        for v in vertices:
            x = choose(v, t)
            inputs = tuple(prev.get(step(v, i), 0) for i in range(5))
            y = x ^ max(inputs)
            p = parity.get(v, 0)
            records[v, t] = (inputs, (p, x, y))
            parity[v] = p ^ x
            current[v] = y
        prev = current
        if t != h:
            vertices |= {step(v, j) for v in vertices for j in range(4)}
    return records


def run(h, choose, rng, expected):
    left, right = pair(None)
    names = {left: ((), 0), right: ((), 1)}
    ready = [left, right]
    waiting = set(ready)
    order = []
    reversed_levels = 0
    while ready:
        i = rng.randrange(len(ready))
        ready[i], ready[-1] = ready[-1], ready[i]
        u = ready.pop()
        waiting.remove(u)
        v = names[u]
        t = len(v[0]) + len(u.archive)
        # Only the test harness uses t and h. Local permission is checked
        # with the queues. Record availability is monotone until firing.
        if order and t < order[-1][1]:
            reversed_levels += 1
        order.append((v, t))
        old = fire(u, choose(v, t))
        assert (tuple(old), u.archive[-1]) == expected[v, t]
        # Inspect the two lanes to identify the new cells for the harness.
        mate = u.links[4][0]
        touched = {u, mate}
        for a in (u, mate):
            for j, (b, k) in a.links.items():
                pos = step(names[a], j)
                assert names.setdefault(b, pos) == pos
                assert b.links[k] == (a, j)
                assert len(b.inbox[k]) + len(a.inbox[j]) == 2
                touched.add(b)
        for a in sorted(touched, key=names.get):
            if a in waiting or not a.available():
                continue
            if len(names[a][0]) + len(a.archive) <= h:
                ready.append(a)
                waiting.add(a)
    assert len(order) == len(expected) and set(order) == set(expected)
    assert len(names) == len(set(names.values())) == sum(shell(j) for j in range(h+2))
    return reversed_levels


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    line = {n: replay_line(n) for n in (1, 3, 7, 15, 31, 63, 127, 255)}
    # Replay every field assignment over two ranks. Each assignment
    # has two root choices and ten second-rank choices (2^12 in total).
    rng = Random(106)
    tiny = list(oracle(1, lambda *_: 0))
    assignments = 0
    for values in product(range(2), repeat=len(tiny)):
        data = dict(zip(tiny, values))
        choose = lambda v, t: data[v, t]
        run(1, choose, rng, oracle(1, choose))
        assignments += 1
    assert assignments == 4096

    h = 7
    keys = sorted(oracle(h, lambda *_: 0))
    data = {key: rng.randrange(2) for key in keys}
    choose = lambda v, t: data[v, t]
    expected = oracle(h, choose)
    descents = [run(h, choose, rng, expected) for _ in range(6)]
    assert min(descents) > 0

    # Start a pulse above and below the seed and in both lanes.
    checks = 0
    for src, birth in [(((), 0), 0), (((0,), 1), 2), (((2, 0), 0), 2)]:
        pulse = lambda v, t: int((v, t) == (src, birth))
        trace = oracle(h, pulse)
        run(h, pulse, rng, trace)
        for (v, t), (_, (_, _, y)) in trace.items():
            delay = t - birth - distance(src, v)
            # The graph is bipartite. Waiting two steps is always possible.
            assert y == int(delay >= 0 and delay % 2 == 0)
            checks += 1

    # Cumulative passive storage refresh. Each previous seal pays one
    # unit every logical rank including its birth. Compare a line of pairs.
    refresh = {}
    for name, layer in (("tree", shell), ("line", lambda d: 4 if d else 2)):
        population = seals = charge = 0
        for t in range(65):
            population += layer(t)
            seals += population
            charge += seals
            if name == "tree":
                assert 2 * charge <= 3 * seals
        refresh[name] = round(charge / seals, 6)
    return dict(line_payload=line, two_rank_assignments=assignments,
                events_per_large_run=len(expected), shuffled_runs=len(descents),
                rank_descents=descents, signal_checks=checks, refresh_at_rank_64=refresh)


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
