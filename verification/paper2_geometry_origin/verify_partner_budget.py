"""Independent checks for partner_budget.md. Python 3.10+, standard library.

A bit slot is one use of a link for a binary distinction. Count local
payments separately. The test runner's loop indices are not messages.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
import json


def protocols():
    # Compute minimum worst-case deterministic bits by optimal full
    # binary partitions on either side. The receiver knows the column.
    from functools import cache

    def cost(m, verdict):
        n = 1 << m
        table = [[verdict(x, y) for y in range(n)] for x in range(n)]

        def subsets(mask):
            j = (mask - 1) & mask
            while j > (mask ^ j):
                yield j, mask ^ j
                j = (j - 1) & mask

        @cache
        def solve(a, b):
            rows = [i for i in range(n) if a >> i & 1]
            cols = [i for i in range(n) if b >> i & 1]
            if all(len({table[i][j] for i in rows}) == 1 for j in cols):
                return 0
            # Either side may speak first. The next speaker depends only
            # on previous bits, so does not signal private information.
            choices = [max(solve(x, b), solve(y, b)) for x, y in subsets(a)]
            choices += [max(solve(a, x), solve(a, y)) for x, y in subsets(b)]
            return 1 + min(choices)

        return solve((1 << n) - 1, (1 << n) - 1)

    results = {}
    for m in (1, 2, 3):
        eq = cost(m, lambda x, y: x == y)
        parity = cost(m, lambda x, y: (x ^ y).bit_count() % 2 == 0)
        assert (eq, parity) == (m, 1)
        results[m] = [eq, parity]
    return results


def prism(r, m, times):
    # Reduced-word tree, two lanes. Lower and upper case cancel.
    # All m partners occupy separate sites on a branch behind the root.
    command = "abAB" * r
    n = len(command)
    ray = ["A" * j for j in range(m-1, 0, -1)] + [command[:j] for j in range(n+1)]
    assert len(set(ray)) == n+m
    assert all(command.count(k) == r for k in "abAB")
    for u, v in zip(ray, ray[1:]):
        s, t = sorted((u, v), key=len)
        assert t[:-1] == s and (not s or s[-1] != t[-1].swapcase())

    ledgers = defaultdict(list)
    previous = defaultdict(int)
    paid, earned = defaultdict(int), defaultdict(int)

    def transfer(path, packet, phase, beneficiary):
        # A nonempty delivery is an append at its sending gate.
        # Each triggered gate earns exactly its own fresh local report.
        old_counts = {p: len(ledgers[p]) for p in path}
        assert len(path) == len(set(path))
        for u, v in zip(path, path[1:]):
            old = previous[u]
            mark = (phase + len(ledgers[u]) + len(u[0]) + u[1]) & 1
            ledgers[u].append((old, mark, packet, mark ^ packet, beneficiary))
            previous[u] = old ^ mark
            paid[u] += 1
            earned[u] += 1
            assert u[0] == v[0] or u[1] == v[1]
        assert all(len(ledgers[p]) == old_counts[p]+1 for p in path[:-1])
        return packet

    # Each opening and each answer are new events, even when their
    # endpoint lies at a previously visited column. No edge reverses.
    exact_bits = parity_bits = 0
    for t in range(times):
        x = [((i + t) % 3 == 1) for i in range(m)]
        y = x.copy()
        if t % 3:
            y[t % m] ^= 1
        if t % 3 == 2:
            y[(t+1) % m] ^= 1
        result = True
        for i, bit in enumerate(x):
            section = ray[m-1-i:]
            out = [(p, 0) for p in section]
            back = [(p, 1) for p in reversed(section)]
            path = out + back
            got = transfer(out, bit, t, i)
            agree = got == y[i]
            result &= agree
            reply = transfer([out[-1]] + back, agree, t, i)
            assert reply == (x[i] == y[i])
            assert len({frozenset(e) for e in zip(path, path[1:])}) == len(path)-1
            exact_bits += len(path)-1
        assert result == (x == y)
        # One aggregate bit through the same trunk, with a return verdict.
        msg = 0
        for i in reversed(range(m)):
            msg ^= x[i]
        answer = (msg ^ (sum(y) % 2)) == 0
        assert answer == ((sum(a != b for a, b in zip(x, y)) % 2) == 0)
        parity_bits += 2*(n+m-1)+1
    assert exact_bits == times*(2*m*n + m*m)
    assert sum(earned.values()) == exact_bits
    assert paid == earned and len(ledgers) >= 2*n
    for node, records in ledgers.items():
        p = 0
        for old, mark, packet, joint, _ in records:
            assert (p, mark ^ packet) == (old, joint)
            p ^= mark
        assert p == previous[node]
    return exact_bits, parity_bits


def charging():
    # kappa counted here only for cross-link bit transmissions.
    # The analytical result allows all extra nonnegative charges.
    rows = []
    for n in (4, 16, 64, 256):
        m = 8
        # Partner 0 is at the root. Others are on the opposite ray.
        # All m bits must cross each of the n trunk separators.
        exact, parity = prism(n//4, m, 3)
        cap = 4*n + 8*m
        assert parity//3 <= cap
        assert (m*n > cap) == (n > 16)
        rows.append(dict(distance=n, users=m, private_cap=cap,
                         necessary_trunk_slots=m*n, exact_round_slots=exact//3,
                         parity_round_slots=parity//3))

    # Check the strict slope and the failure exactly at equality.
    trials = 0
    for C, A, B, h in product(range(5), range(1, 6), range(4), range(3)):
        k = A*(1+C)
        for m in (k-1, k, k+1, k+5):
            if not m:
                continue
            for d in range(80):
                shortest_cap = k*d+B
                feasible = m*max(0, d-h) <= shortest_cap
                if m <= k:
                    assert feasible
                else:
                    assert feasible == (d <= (B+m*h)//(m-k))
                trials += 1
    return rows, trials


def standing():
    # A single installation, then a new independent equality obligation
    # on every use. Check both sides of the exact traffic inequality.
    tested = 0
    for setup, rate, radius, dist in product(range(20), range(10), range(5), range(24)):
        width = setup + 1
        charge = width * max(0, dist-radius)
        assert (charge <= setup + width*rate) == (dist <= radius + rate)
        tested += 1
    # A linear return over a second lane earns no relaying subsidy if
    # the sender's private account is itself renewed by fresh deposits.
    # With one private deposit only, find the last affordable use.
    dist, rate, setup = 64, 8, 256
    unit = 2*dist+1
    last = setup//(unit-rate)
    assert last == 2
    assert last*unit <= setup + last*rate
    assert (last+1)*unit > setup + (last+1)*rate
    assert all(q*unit <= q*(setup+rate) for q in range(1, 129))
    return tested, last


def equality_sessions():
    # Compare all fresh input pairs in a sequence of small handshakes.
    # A single bit at each of two independent ends can be checked by
    # sending only the left bit, then retaining the verdict at the right.
    count = 0
    for m in range(1, 9):
        for x in range(1 << m):
            for y in range(1 << m):
                reports = [((x >> i) & 1) == ((y >> i) & 1) for i in range(m)]
                assert all(reports) == (x == y)
                count += 1
        # Parity can accept two disagreements. The entire panel
        # remains at its point of origin for this negative control.
        if m >= 2:
            assert ((0 ^ 3).bit_count() % 2 == 0) and 0 != 3
    return count


def flow(steps, twisted):
    # Three positive calls project to coordinate translations. Two
    # sheets. The second call twists by the parity of coordinate one.
    # A unit square in directions one and two exchanges the sheets.
    layer = {(0, 0, 0, 0): Q(1)}
    energy = Q(0)
    for t in range(steps):
        projected = defaultdict(Q)
        following = defaultdict(Q)
        for state, weight in layer.items():
            projected[state[:3]] += weight
            for j in range(3):
                new = list(state)
                new[j] += 1
                if twisted and j == 1:
                    new[3] ^= (new[0] & 1)
                part = weight * Q(state[j]+1, t+3)
                following[tuple(new)] += part
                energy += part*part
        assert len(projected) == comb(t+2, 2)
        assert set(projected.values()) == {Q(1, comb(t+2, 2))}
        assert sum(following.values()) == 1
        assert energy <= 2-Q(2, t+2)
        layer = following
    if twisted:
        assert len(layer) > comb(steps+2, 2)
    return float(energy)


def deletion_control():
    # In a fixed four-coordinate population every independent direction
    # is essential to connectivity. No shape is inferred from this tour.
    sizes = {}
    for side in (3, 4, 5):
        by_rank = []
        for mask in product((0, 1), repeat=4):
            origin = (0,)*4
            seen, pending = {origin}, [origin]
            while pending:
                u = pending.pop()
                for j, keep in enumerate(mask):
                    if keep:
                        v = list(u)
                        v[j] = (v[j]+1) % side
                        v = tuple(v)
                        if v not in seen:
                            seen.add(v)
                            pending.append(v)
            assert len(seen) == side**sum(mask)
            if sum(mask) == 3:
                by_rank.append(len(seen))
        assert len(set(by_rank)) == 1
        sizes[side] = (by_rank[0], side**4)
    return sizes


def check():
    if not __debug__:
        raise RuntimeError("Run without -O to enable audit assertions.")
    rows, trials = charging()
    plain, twisted = flow(20, False), flow(20, True)
    assert 0 < twisted < plain < 2
    return {"minimum_bits_equality_parity": protocols(),
            "one_session": rows, "slope_tests": trials,
            "standing_tests_last_affordable": standing(),
            "equality_session_pairs": equality_sessions(),
            "three_of_four_reachable_total": deletion_control(),
            "unit_flow_20_layers": {"plain": plain, "twisted": twisted}}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
