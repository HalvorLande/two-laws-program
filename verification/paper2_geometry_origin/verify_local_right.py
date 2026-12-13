"""Finite controls for local_right.md, standard library only."""

from itertools import combinations
from math import factorial

from verify_locality import Agreements, bits


def parity(x):
    return x.bit_count() % 2


def relative_errors(x, y, active):
    wrong = ((x ^ y) & active).bit_count()
    return min(wrong, active.bit_count() - wrong)


def conflicts(d, active_sets):
    """Nonzero differences between inputs that cannot share a receipt.

    On each retained list the accepted claims for x are x and its
    complement. One of them is forbidden for y iff their relative distance
    is one. By translation it suffices to fix x = 0.
    """
    return {y for y in range(1 << d)
            if any(relative_errors(0, y, a) == 1 for a in active_sets)}


def syndrome(x, columns):
    code = 0
    for i, label in enumerate(columns):
        if x & (1 << i):
            code ^= label
    return code


def check_uniform():
    # All 14 nonconstant Boolean pair tests. Include both argument orders.
    for truth in range(1, 15):
        def observe(a, b):
            return (truth >> (2*a + b)) & 1

        swap, fixed = next((swap, b) for swap in (False, True) for b in (0, 1)
                           if (observe(b, 0) != observe(b, 1) if swap
                               else observe(0, b) != observe(1, b)))
        for d in range(2, 9):
            reports = set()
            for row in range(1 << (d-1)):
                peers = [(row >> i) & 1 for i in range(d-1)]
                reports.add(tuple(observe(fixed, x) if swap else observe(x, fixed)
                                  for x in peers))
            assert len(reports) == 1 << (d-1)
    print("All 14 nonconstant Boolean pair tests separate the anchor slice, d=2..8.")


def check_receipts():
    for d in range(2, 10):
        full = (1 << d)-1
        units = list(bits(full))
        frozen = conflicts(d, [full])
        assert all(parity(v) for v in frozen) == (d % 2 == 0)
        pairs = [i | j for i, j in combinations(units, 2)]
        assert conflicts(d, pairs) == set(range(1, full))
        for x in range(1 << d):
            receipt = x ^ (full if x & 1 else 0)
            assert receipt & 1 == 0
            assert all(parity(x & p) == parity(receipt & p) for p in pairs)
            for i in units:
                j = 1 if i != 1 else 2
                # The same receipt for x and its complement is inconsistent
                # with local simulation of setting j to a public zero.
                changed = x & ~j
                assert parity(changed & (i | j)) == int(bool(x & i))
                assert parity(changed & (i | j)) != parity((~x & ~j) & (i | j))
        if d == 2:
            continue
        for j in units:  # even one predesignated withdrawal suffices
            one = conflicts(d, [full, full ^ j])
            for i in units:
                if i != j:
                    assert {i, j, i ^ j} <= one  # all differences of a square
        any_one = conflicts(d, [full] + [full ^ j for j in units])
        assert any_one == {x for x in range(1 << d)
                           if relative_errors(x, 0, full) in (1, 2)}
        assert all(x ^ y in any_one for x, y in combinations([0] + units, 2))
    print("Degrees 2..9: parity criterion, four-state obstruction, "
          "one omission and arbitrary pair restrictions passed.")


def check_seven():
    # Seven partners, a three-bit code that survives any one omission.
    columns = list(range(1, 8))
    full = 127
    assert syndrome(full, columns) == 0
    for x in range(128):
        saved = syndrome(x, columns)
        assert syndrome(full ^ x, columns) == saved
        for omitted in [0] + list(bits(full)):
            active = full ^ omitted
            unseen = {0, syndrome(omitted, columns)}
            for claim in range(128):
                residual = saved ^ syndrome(claim & active, columns)
                accept = residual in unseen
                errors = relative_errors(x, claim, active)
                if errors <= 1:
                    assert accept == (errors == 0)
    # These two inputs collide, but differ on whether peers 1 and 4 agree.
    assert syndrome(7, columns) == 0 and parity(7 & 9) == 1
    print("Seven partners: every input, omission and claim checked. "
          "Three bits suffice for one omission, six for arbitrary pairs.")


def can_recover(lab, g, f, recorded=None):
    """For each component surviving f, test all inputs against its joint view."""
    adjacent = lab.rows(g, 1)
    if recorded is None:
        recorded = [x ^ (1 << v) for v, x in enumerate(adjacent)]
    residual = g
    for v in range(lab.n):
        if v != f:
            residual &= ~lab.edge(v, f)
    parts = lab.rows(residual, lab.n-1)
    for group in set(parts) - {1 << f}:
        known = {}
        for x in range(1 << lab.n):
            receipt = sum(parity(x & recorded[v]) << v
                          for v in range(lab.n) if group & (1 << v))
            view = (x & group, receipt)
            if known.setdefault(view, x) != x:
                return False
    return True


class Network(Agreements):
    def rows(self, g, h):
        profile = self.receipts(g)[0][h-1]
        return [((profile >> (v*self.n)) & ((1 << self.n)-1)) | (1 << v)
                for v in range(self.n)]

    def all_losses_connected(self, g):
        for v in range(self.n):
            h = g
            for u in range(self.n):
                if u != v:
                    h &= ~self.edge(v, u)
            if self.receipts(h)[0][-1].bit_count() != (self.n-1)*(self.n-2):
                return False
        return True


def check_networks(n):
    lab = Network(n)
    count = frozen = restricted = 0
    for g in range(lab.full+1):
        if lab.receipts(g)[0][-1] != lab.every_pair:
            continue
        count += 1
        degrees = [v.bit_count()-1 for v in lab.rows(g, 1)]
        # Lower bounds include the full one-loss read service. These tests
        # do not assume a particular code on graphs above minimum cost.
        lower = sum(n-1 if d == 1 else 1 + d % 2 for d in degrees)
        after = sum(n-1 if d == 1 else 1 + (d >= 3) for d in degrees)
        assert n <= lower and n <= after
        if lower != n:
            continue
        assert all(d % 2 == 0 for d in degrees)
        works = all(can_recover(lab, g, f) for f in range(n))
        assert works == lab.all_losses_connected(g)
        frozen += works
        if after == n:
            assert works and all(d == 2 for d in degrees)
            restricted += 1
    assert restricted == factorial(n-1)//2
    assert frozen > restricted
    print(f"n={n}: {count} connected labelled graphs, "
          f"{frozen} minimum frozen-list installations, "
          f"{restricted} after one omission (exactly rings).")


def check_bipartite(m):
    n = m+2
    lab = Network(n)
    g = sum(lab.edge(u, v) for u in (0, 1) for v in range(2, n))
    assert lab.receipts(g)[0][1] == lab.every_pair
    assert all(can_recover(lab, g, f) for f in range(n))
    for u in (0, 1):
        for v in range(2, n):
            # Every subinstallation missing u--v also lacks a two-round
            # route u to v. Losing the other hub leaves v isolated.
            h = g ^ lab.edge(u, v)
            assert not lab.rows(h, 2)[v] & (1 << u)
            assert lab.rows(h, 1)[v] == (1 << v) | (1 << (1-u))
    print(f"K(2,{m}): diameter two, {n} bits, all losses decoded. "
          "Every single link necessary.")


def check_first_pair():
    # Each station forever honors the comparison it first owed at degree 2.
    lab = Network(6)
    peers = [[] for _ in range(6)]
    g = 0
    for u, v in ((0, 2), (0, 3), (1, 4), (1, 5),
                 (0, 4), (0, 5), (1, 2), (1, 3)):
        g |= lab.edge(u, v)
        peers[u].append(v)
        peers[v].append(u)
    recorded = [sum(1 << v for v in p[:2]) for p in peers]
    assert all(can_recover(lab, g, f, recorded) for f in range(6))
    x, y = 0, 1 << 4
    assert parity(x & recorded[0]) == parity(y & recorded[0])
    assert parity(x & 20) != parity(y & 20)  # request peers 2 and 4
    print("K(2,4): first pair persists and every outage is covered, "
          "but a new cross-pair question fails.")


if __name__ == "__main__":
    check_uniform()
    check_first_pair()
    check_receipts()
    check_seven()
    for size in (5, 6):
        check_networks(size)
    for size in (4, 6, 8):
        check_bipartite(size)
