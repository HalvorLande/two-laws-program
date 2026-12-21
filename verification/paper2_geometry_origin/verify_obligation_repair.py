"""Exact A21 attribution, service, fault and compiled-controller controls."""
from itertools import combinations, product

BITS = (0, 1)
DUTIES = tuple(product(BITS, repeat=3))
OBS = tuple(product(BITS, repeat=2))
FAULTS = (0, 1, 2, 4, 8, 16, 32)


def pilot():
    # The residual a XOR y = p XOR e is what remains after any chosen action.
    for p, a, e in DUTIES:
        y = a ^ p ^ e
        assert y == a ^ (1-p) ^ (1-e)
        assert (a ^ y ^ p) == e
        assert (a ^ y == p) == (e == 0)
    for t in range(5):
        for n in range(2*t+2):
            possible = [{x for x in range(1 << n)
                         if (x ^ (p*((1 << n)-1))).bit_count() <= t} for p in BITS]
            assert possible[0].isdisjoint(possible[1]) == (n > 2*t)
            if n > 2*t:
                for p in BITS:
                    assert all((2*x.bit_count() > n) == p for x in possible[p])
    print("Calibration: paired worlds identical | t=0..4 first disjoint residuals at 2t+1")


def save(duty):
    p, b, c = duty
    bits = p, b, c, p ^ b, p ^ c, b ^ c
    return sum(v << i for i, v in enumerate(bits))


def vote(a, b, c):
    return int(a+b+c >= 2)


def read(w):
    p, b, c, d, e, f = ((w >> i) & 1 for i in range(6))
    return vote(p, b ^ d, c ^ e), vote(b, p ^ d, c ^ f), vote(c, p ^ e, b ^ f)


def service(w, a, y):
    p, bound, target = read(w)
    command = target ^ p if bound and y != target else None
    return a ^ p ^ y, command, save((p, bound, target))


def compile_table():
    # Independent construction by disjoint radius-one balls and the plant
    # specification, never by calling read or service. Invalid cells trap.
    table = {}
    for d in DUTIES:
        p, bound, c = d
        for fault, (a, y) in product(FAULTS, OBS):
            key = save(d) ^ fault, a, y
            assert key not in table
            cause = next(e for e in BITS if a ^ p ^ e == y)
            action = None
            if bound and y != c:
                action = next(x for x in BITS if x ^ p == c)
            table[key] = cause, action, save(d)
    return table


def repair():
    codes = list(map(save, DUTIES))
    assert min((x ^ y).bit_count() for x, y in combinations(codes, 2)) == 3
    table = compile_table()
    assert len(table) == 8*7*4 == 224
    for key, row in table.items():
        assert service(*key) == row
    profiles = {tuple(table[save(d), a, y][:2] for a, y in OBS) for d in DUTIES}
    assert len(profiles) == 6
    assert all(6*(n+1) > 2**n for n in range(6))
    # No "unbound" case: 4 profiles fit in five cells and fail to fit in four.
    small = (0, 0b11100, 0b10011, 0b01111)
    assert min((x ^ y).bit_count() for x, y in combinations(small, 2)) == 3
    assert 4*5 > 16
    # With parity alone, one bad cell has multiple explanations.
    assert 0b000 ^ 0b001 == 0b011 ^ 0b010
    print("6 distinct reply profiles | 5 cells impossible | 6 suffice | 224 ROM rows agree")

    cases = 0
    for d, f, (a, e), f2, disturbance in product(DUTIES, FAULTS, OBS, FAULTS, BITS):
        p, bound, target = d
        y = a ^ p ^ e
        obs = (save(d) ^ f, a, y)
        ext, cmd, w = table[obs]
        assert ext == e and w == save(d)
        assert (cmd is not None) == (bound and y != target)
        if cmd is None:
            a2, y2 = a, y  # no new physical write, re-read previous receipt
        else:
            a2, y2 = cmd, cmd ^ p ^ disturbance
            assert y2 == target ^ disturbance
        answer = service(w ^ f2, a2, y2)
        assert answer == table[w ^ f2, a2, y2]
        assert answer[2] == save(d)
        if cmd is not None:
            assert answer[0] == disturbance
            assert answer[1] == (cmd if disturbance else None)
        else:
            assert answer[1] is None
        cases += 1
    print("Two visits incl. adaptive retry after disturbed write:", cases)

    # A concrete decoder without write-back. Two different single-cell
    # faults accumulate until a different codeword becomes the closest.
    d = (0, 1, 0)
    w = save(d)
    assert read(w ^ 1) == d
    assert read(w ^ 1 ^ 8) == (1, 1, 0)
    assert service(w ^ 1 ^ 8, 0, 1)[:2] == (0, 1)
    assert service(w, 0, 1)[:2] == (1, 0)
    assert service(service(w ^ 1, 0, 1)[2] ^ 8, 0, 1) == service(w, 0, 1)
    # Raw one-bit polarity silently reverses attribution and the repair.
    for p, c, a in DUTIES:
        y = 1 ^ c
        assert ((1 ^ p) ^ a ^ y) != (p ^ a ^ y)
        assert ((1 ^ p) ^ c ^ p) != c
    print("Unguarded polarity fails | stale voter fails after two visits | scrubber succeeds")


if __name__ == "__main__":
    assert __debug__
    pilot()
    repair()
