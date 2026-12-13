"""Exact finite controls for release.md. Python 3.10+, standard library."""

from itertools import combinations, permutations
from math import factorial

from verify_local_right import Network, can_recover, parity
from verify_locality import bits


def check_updates():
    # The live set is separate from the immutable issued values.
    for x in range(16):
        for order in permutations(range(4)):
            active = state = 0
            for i in order:
                active |= 1 << i
                state ^= (x >> i) & 1
                assert state == parity(x & active)
            for i in order:
                remaining = active ^ (1 << i)
                assert state ^ ((x >> i) & 1) == parity(x & remaining)
    # Even parity collides across incompatible old judgments.
    assert parity(0) == parity(6) and parity(0 & 3) != parity(6 & 3)
    print("Issuance commutes, payload cancellation works, name alone collides.")


def parts(lengths):
    """Split the first prefix into two or three odd blocks. Append the differences."""
    s = lengths[0]
    tail = s - s % 2
    blocks = [1, (1 << tail)-2]
    if s % 2:
        blocks.append(1 << tail)
    for a, b in zip(lengths, lengths[1:]):
        blocks.append((1 << b) - (1 << a))
    return blocks


def code(x, blocks):
    return sum(parity(x & b) << j for j, b in enumerate(blocks))


def check_nested(limit=7):
    checked = 0
    for d in range(2, limit+1):
        full = (1 << d)-1
        for subset in range(1 << (d-2)):
            lengths = [i for i in range(2, d) if subset & (1 << (i-2))] + [d]
            blocks = parts(lengths)
            bound = len(lengths) + lengths[0] % 2
            flip = code(full, blocks)
            aligned = lambda r: r ^ flip if r & 1 else r
            raw = [code(x, blocks) for x in range(1 << d)]
            sealed = [aligned(r) for r in raw]
            assert len(set(raw)) == 1 << (bound+1)
            assert len(set(sealed)) == 1 << bound
            for x in range(1 << d):
                assert sealed[x] == sealed[x ^ full]
                assert raw[x] != raw[x ^ full]
                for j, s in enumerate(lengths):
                    mask = (1 << s)-1
                    active = (1 << (len(blocks)-len(lengths)+1+j))-1
                    # Test on a proposed prefix. The first s inputs use
                    # exactly the first active blocks. Later entries are dark.
                    for y in range(1 << s):
                        accept = (sealed[x] & active) == (sealed[y] & active)
                        changes = ((x ^ y) & mask).bit_count()
                        errors = min(changes, s-changes)
                        if errors <= 1:
                            assert accept == (errors == 0)
                for b in (0, 1):
                    extended = raw[x] | (b << len(blocks))
                    assert extended == code(x | (b << d), blocks + [1 << d])
                    # The next test distinguishes x and its complement
                    # after appending exactly the same input.
                    other = raw[full ^ x] | (b << len(blocks))
                    toggled = flip | (1 << len(blocks))
                    assert extended ^ other not in (0, toggled)
            checked += 1
    print(f"{checked} nested schedules through d={limit}: all words, all claims "
          "and both incoming values, final and extendible prices checked.")


def check_prefix_decoder():
    # Unknown verdicts at two or more relative errors are never needed.
    def test(x, candidate, s):
        dist = ((x ^ candidate) & ((1 << s)-1)).bit_count()
        assert min(dist, s-dist) <= 1
        return dist in (0, s)

    for d in range(2, 11):
        mask = (1 << d)-1
        for x in range(1 << d):
            y = 0
            for s in range(2, d+1):
                if not test(x, y, s):
                    y |= 1 << (s-1)
            assert y == (x ^ (mask if x & 1 else 0))
            # Simulate appending a fresh zero to the actual state.
            first = not test(x, y, d+1)
            assert (y ^ (mask if first else 0)) == x
    print("Sequential replay through d=10: relative decoding and recovery "
          "with a known extension use only prescribed verdicts.")


def row_collision(n, x, y):
    # A simultaneously permutation-invariant total verdict has one
    # Boolean variable per orbit of (truth, claim). Force the two rows
    # equal, then propagate mandatory accept/reject constraints.
    def variable(word, claim):
        dist = (word ^ claim).bit_count()
        error = min(dist, n-dist)
        if error <= 1:
            return error  # 0 and 1 are the two opposed fixed verdicts
        return word.bit_count(), claim.bit_count(), (word & claim).bit_count()

    edges = {}
    for z in range(1 << n):
        a, b = variable(x, z), variable(y, z)
        edges.setdefault(a, set()).add(b)
        edges.setdefault(b, set()).add(a)
    reached, stack = {0}, [0]
    while stack:
        for b in edges[stack.pop()] - reached:
            reached.add(b)
            stack.append(b)
    return 1 not in reached


def check_anonymous():
    # The retirement control really does observe a distinguished order.
    blocks = parts([5])
    def accept_zero(word):
        return code(word, blocks) in (0, 7)
    assert accept_zero(0b00110) and not accept_zero(0b00011)
    for d in range(2, 6):
        n = 2*d+1
        x = (1 << d)-1
        # Representatives modulo independent permutations inside and
        # outside the d coordinates set in x.
        for common in range(d+1):
            for other in range(d+2):
                y = (1 << common)-1 | (((1 << other)-1) << d)
                assert row_collision(n, x, y) == (y in (x, x ^ ((1 << n)-1)))
        for a, b in combinations(range(1 << d), 2):
            suffix = ((1 << (d-a.bit_count()))-1) << d
            u, v = a | suffix, b | suffix
            assert u.bit_count() == d and u != v and u ^ v != (1 << n)-1
    print("Anonymous total answers: all middle-row collision types for "
          "5, 7, 9 and 11 inputs and all corresponding prefix pairs checked.")


def check_delegation():
    # d even. The receiver has parity. On a fixed survivor parity class
    # an extra local message must distinguish y and y XOR g_i.
    for m in (3, 5, 7, 9):
        full = (1 << m)-1
        generators = [full ^ b for b in bits(full)]
        labels = [1, 2, 3] + [1]*(m-3)
        color = [0]*(1 << m)
        for y in range(1 << m):
            for i, tag in enumerate(labels):
                if y & (1 << i):
                    color[y] ^= tag
        assert len(set(color)) == 4
        for y in range(1 << m):
            assert color[y] == color[full ^ y]
            assert all(color[y] != color[y ^ b] for b in bits(full))
            p = y
            for g in generators:
                q = p ^ g
                assert parity(q) == parity(p) and color[q] != color[p]
                p = q
            assert p == y and len(generators) % 2 == 1
    print("Odd survivor lists 3,5,7,9: parity-preserving odd walks and "
          "four-state replacement code checked.")


def check_retirement():
    # Old prefix audits can expire. The live checker uses parity of two
    # odd blocks at even size, three odd blocks at odd size. The update
    # sees just the new bit and previous local code.
    previous = [0, 1]
    for d in range(2, 10):
        blocks = parts([d])
        states = []
        for x in range(1 << d):
            old, new = previous[x % (1 << (d-1))], x >> (d-1)
            if d == 2:
                updated = old | (new << 1)
            elif d % 2:
                updated = old | (new << 2)
            else:
                updated = (old & 1) | ((parity(old >> 1) ^ new) << 1)
            assert updated == code(x, blocks)
            states.append(updated)
        assert len(set(states)) == 1 << (2 + d % 2)
        previous = states
    print("Expired prefixes: raw-only updates through d=9, two or three bits.")


def check_first_seal():
    # A final-only seal keeps online reads via the registry but need
    # never deliver a partial receipt. All orders reach the same batch.
    for x in range(16):
        for order in permutations(range(4)):
            ledger = {}
            for i in order:
                ledger[i] = (x >> i) & 1
            assert sum(ledger.values()) % 2 == parity(x)
            for j in range(4):
                remaining = [i for i in range(4) if i != j]
                survivor = {i: ledger[i] for i in remaining}
                assert all(survivor[i] == ((x >> i) & 1) for i in remaining)
                # A fresh receipt using survivor input has no need of j.
                first, second, third = (survivor[i] for i in remaining)
                assert first ^ second == parity(x & sum(1 << i for i in remaining[:2]))
                assert first ^ third == parity(x & ((1 << remaining[0]) | (1 << remaining[2])))
    print("All issuance orders and releases preserve other entries; reissue works.")


def check_old_test():
    # Normalize any proper two-valued local test by choosing two source
    # assignments that give distinct answers and fix one outside bit.
    for d in range(3, 8):
        full = (1 << d)-1
        for a in (3, (1 << (d-1))-1):
            b = (full ^ a) & -(full ^ a)
            for x, y in combinations([v for v in range(1 << d) if not v & ~a], 2):
                states = {(v & a, parity(v)) for v in (x, x ^ b, y, y ^ b)}
                assert len(states) == 4
    n = 6
    net = Network(n)
    selected = []
    for g in range(net.full+1):
        if net.receipts(g)[0][-1] != net.every_pair:
            continue
        ds = [r.bit_count()-1 for r in net.rows(g, 1)]
        lower = sum(n-1 if d == 1 else 1 + (d > 2) for d in ds)
        if lower == n:
            assert set(ds) == {2}
            assert all(can_recover(net, g, f) for f in range(n))
            selected.append(g)
    assert len(selected) == factorial(n-1)//2
    # Frozen parity at two hubs answers the full test but merges two
    # same-batch inputs distinguished by the holder's first two partners.
    g = sum(net.edge(u, v) for u in (0, 1) for v in range(2, 6))
    assert all(can_recover(net, g, f) for f in range(n))
    assert parity(0b010100) == parity(0)
    assert parity(0b010100 & 0b001100) != parity(0)
    print("Six stations: 60 cycle minima under simultaneous old and new duties. "
          "K(2,4) passes public recovery but cannot keep both at one bit.")


if __name__ == "__main__":
    check_updates()
    check_first_seal()
    check_retirement()
    check_anonymous()
    check_prefix_decoder()
    check_nested()
    check_delegation()
    check_old_test()
