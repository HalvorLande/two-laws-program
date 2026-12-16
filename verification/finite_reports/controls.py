"""Exact small controls for Papers 2, 5 and 4. Run with Python 3.9+."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product


def group(values, mapping):
    return tuple(sum(v for v, j in zip(values, mapping) if i == j)
                 for i in range(max(mapping) + 1))


def weights(counts, mark, mixing):
    return tuple(mixing * Fraction(n, sum(counts)) + (1 - mixing) * (i == mark)
                 for i, n in enumerate(counts))


def probability():
    # Uniform on three tickets. Identical coarse mark and support, two masses.
    uniform = (Fraction(1, 3),) * 3
    assert group(uniform, (0, 0, 1))[1] == Fraction(1, 3)
    assert group(uniform, (0, 1, 1))[1] == Fraction(2, 3)
    trials = 0
    for n in range(1, 5):
        maps = [f for m in range(1, n + 1) for f in product(range(m), repeat=n)
                if len(set(f)) == m]
        for counts in product((1, 2), repeat=n):
            for mixing in (0, Fraction(2, 3), 1):
                laws = [weights(counts, a, mixing) for a in range(n)]
                assert (len(set(laws)) == 1) == (n == 1 or mixing == 1)
                for mark, law in enumerate(laws):
                    assert min(law) >= 0 and sum(law) == 1
                    assert law == weights(tuple(3 * x for x in counts), mark, mixing)
                    for f in maps:
                        grouped = weights(group(counts, f), f[mark], mixing)
                        assert group(law, f) == grouped
                        trials += 1
    print("P2:", trials, "grouping checks with multiplicities and a marked outcome.")


REQUESTS = ("reserve", "cancel", "assign", "close", "free?", "owed?")
INITIAL = (False, False)


def booking(state, request):
    """The only calendar information available to the worker is b."""
    b, d = state
    if request == "reserve":
        b = True
    elif request == "cancel":
        b = False
    elif request == "assign":
        d = True
    elif request == "close":
        d = False
    elif request == "free?":
        return state, not b
    elif request == "owed?":
        return state, d
    else:
        raise ValueError(request)
    return (b, d), "ack"


def profiles(requests):
    """Minimize the reachable deterministic machine by successive refinements."""
    states = [INITIAL]
    for state in states:
        for request in requests:
            target, _ = booking(state, request)
            if target not in states:
                states.append(target)
    partition = {state: 0 for state in states}
    while True:
        indices = {}
        refined = {}
        for state in states:
            outcomes = (booking(state, request) for request in requests)
            row = tuple((reply, partition[target]) for target, reply in outcomes)
            refined[state] = indices.setdefault(row, len(indices))
        if partition == refined:
            return partition
        partition = refined


def placed(state, request, hosted):
    calendar, worker, host = state
    if request == "reset worker":
        return (calendar, False, host), "ack"
    (calendar, duty), reply = booking((calendar, host if hosted else worker), request)
    if hosted:
        return (calendar, worker, duty), reply
    return (calendar, duty, host), reply


def distinguish(requests):
    """Explore the product of both services until disagreement or exhaustion."""
    start = (False, False, False)
    queue = deque([(start, start, ())])
    seen = {(start, start)}
    while queue:
        left, right, history = queue.popleft()
        for request in requests:
            x, a = placed(left, request, False)
            y, b = placed(right, request, True)
            word = history + (request,)
            if a != b:
                return word
            if (x, y) not in seen:
                seen.add((x, y))
                queue.append((x, y, word))
    return None


def agency():
    full = profiles(REQUESTS)
    reduced = profiles(REQUESTS[:-1])
    assert len(full) == len(reduced) == 4
    assert len(set(full.values())) == 4
    assert len(set(reduced.values())) == 2
    for b in (False, True):
        assert full[b, False] != full[b, True]
        assert reduced[b, False] == reduced[b, True]
    assert distinguish(REQUESTS) is None
    separating = distinguish(REQUESTS + ("reset worker",))
    assert separating == ("assign", "reset worker", "owed?")
    print("P5: 4 profiles, 2 without owed?, 2 per calendar value with both probes.")
    print("P5: ordinary experiments agree. Shortest separation:", *separating)


def scores(gain, cost):
    return -cost, Fraction(gain, cost), gain - cost, gain


def choices(a, b):
    return "".join("A" if x > y else "B" if x < y else "="
                   for x, y in zip(scores(*a), scores(*b)))


def separates(rows):
    return len(set(zip(*rows))) == 4


def policy():
    a = (12, 4)
    rows = [choices(a, (20, cost)) for cost in (6, 10, 13)]
    assert rows == ["ABBB", "AABB", "AAAB"]
    assert separates(rows)
    assert choices(a, (20, Fraction(20, 3))) == "A=BB"
    assert choices(a, (20, 12)) == "AA=B"
    codes = ["".join(column) for column in zip(*rows)]
    assert codes == ["AAA", "BAA", "BBA", "BBB"]
    assert len({(x, left if x == "A" else right) for left, x, right in codes}) == 4
    shapes = {"AAAA", "AAAB", "AABB", "ABBB"}
    assert not any(separates(pair) for pair in product(shapes, repeat=2))
    # Check the arithmetic independently on all strictly profitable integer
    # offers up to gain 20. Include dominated offers. Exclude all ties.
    offers = [(g, k) for g in range(2, 21) for k in range(1, g)]
    tested = []
    for x, y in combinations(offers, 2):
        first, second = sorted((x, y), key=lambda offer: offer[1])
        row = choices(first, second)
        if "=" not in row:
            tested.append(row)
    assert set(tested) == shapes
    # At a different exchange rate the net rule can mimic PEN on these rows.
    rate = Fraction(2)
    mimic = "".join("B" if 20 - rate * c > 12 - rate * 4 else "A"
                    for c in (6, 10, 13))
    assert mimic == codes[1]
    # Strict PEN choices require incompatible bounds for any single
    # exchange rate in gain - rate * cost. Even weak bounds conflict.
    cheap_a, cheap_b = (12, 1), (20, 2)
    assert choices(cheap_a, cheap_b)[1] == "A"
    upper = Fraction(20 - a[0], 6 - a[1])
    lower = Fraction(cheap_b[0] - cheap_a[0], cheap_b[1] - cheap_a[1])
    assert lower == 8 > upper == 4
    print("P4: cheapest, ratio, net, gross:", *codes)
    print("P4:", len(tested), "strict pairs. Three fixed or two adaptive queries.")
    print("P4: fixed cost weight would have to be at least", lower, "and at most", upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    probability()
    agency()
    policy()
