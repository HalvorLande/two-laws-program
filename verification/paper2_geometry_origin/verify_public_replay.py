"""Finite controls for public_replay.md. Standard library, Python 3.10+."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial

from verify_locality import Agreements, bits


class Replay(Agreements):
    """Ordered profiles use one row of source bits per receiver, no diagonal."""

    @lru_cache(None)
    def rows(self, g, h):
        profile = self.receipts(g)[0][h-1]
        return tuple((profile >> (r*self.n)) & ((1 << self.n)-1) | (1 << r)
                     for r in range(self.n))

    def after_loss(self, g, lost):
        # Copies are made BEFORE the cut. Forward surviving copies to closure.
        # A lost receiver has no test, so its row will be skipped.
        neighbors = self.rows(g, 1)
        seen = list(self.rows(g, 2))
        live = ((1 << self.n)-1) ^ lost
        for r in self.nodes:
            if lost & (1 << r):
                seen[r] = 0
        while True:
            old = seen.copy()
            for r in self.nodes:
                if live & (1 << r):
                    for bit in bits(neighbors[r] & live):
                        seen[r] |= old[bit.bit_length()-1]
            if old == seen:
                return seen

    @property
    def nodes(self):
        return range(self.n)

    @lru_cache(None)
    def robust(self, g):
        # No test asks a failed recipient to answer.
        online = self.rows(g, self.n-1)
        adjacency = self.rows(g, 1)
        result = list(online)
        for f in self.nodes:
            available = self.after_loss(g, 1 << f)
            # Independent formula using components after deleting f.
            residual = g
            for i, (u, v) in enumerate(self.edges):
                if f in (u, v):
                    residual &= ~(1 << i)
            parts = self.rows(residual, self.n-1)
            for r in self.nodes:
                if f == r:
                    continue
                predicted = parts[r]
                if online[r] & (1 << f):
                    predicted |= adjacency[f]
                assert available[r] == predicted
                assert (available[r] ^ online[r]) & (1 << f) == 0  # source loss
                result[r] &= available[r]
        return sum((x ^ (1 << r)) << (r*self.n) for r, x in enumerate(result))

    def offer(self, old, new, horizons, **policy):
        # Score each ordered question exactly once, on becoming guaranteed
        # against ANY one loss. Inherit primeness and Pareto comparisons.
        assert horizons == (2,) and not policy
        gain = self.robust(new) & ~self.robust(old)
        cost = (self.receipts(new)[0][1] & ~self.receipts(old)[0][1]).bit_count()
        if gain and gain.bit_count() >= cost:
            return gain, cost
        return None

    def survives(self, g, k):
        if self.receipts(g)[0][-1] != self.every_pair:
            return False
        # Survival for all sets of size k implies it for fewer by monotonicity.
        for failed in combinations(self.nodes, k):
            gone = sum(1 << f for f in failed)
            rows = self.after_loss(g, gone)
            if any(rows[r] != (1 << self.n)-1 for r in self.nodes if r not in failed):
                return False
        return True

    def chain(self):
        return sum(self.edge(i, i+1) for i in range(self.n-1))

    def ring(self, width=1):
        return sum(self.edge(u, v) for u, v in self.edges
                   if min(v-u, self.n-(v-u)) <= width)

    def star(self):
        return sum(self.edge(0, v) for v in range(1, self.n))


def check_cut():
    lab = Replay(4)
    path = lab.chain()
    star = lab.edge(0, 1) | lab.edge(1, 2) | lab.edge(1, 3)
    assert lab.receipts(path)[0][-1] == lab.receipts(star)[0][-1]
    assert lab.after_loss(path, 1 << 1)[0] == 0b0111
    assert lab.after_loss(star, 1 << 1)[0] == 0b1111
    # D varies with the complete view at A held fixed in the path.
    for x in range(8):
        for g in (path, star):
            view = lab.after_loss(g, 1 << 1)[0]
            assert ((x & view) == ((x | 8) & view)) == (g == path)
    for rename in permutations(lab.nodes):
        # All named cuts, recipients and sources must travel together.
        for g in range(lab.full+1):
            h = sum(lab.edge(rename[u], rename[v])
                    for u, v in lab.edges if g & lab.edge(u, v))
            for f in lab.nodes:
                left = lab.after_loss(g, 1 << f)
                right = lab.after_loss(h, 1 << rename[f])
                for r in lab.nodes:
                    transported = sum(1 << rename[s] for s in lab.nodes
                                      if left[r] & (1 << s))
                    assert transported == right[rename[r]]
    print("A reads D after B fails: path sees ABC, star sees ABCD. "
          "All four-station cuts covariant.")


def check_stall():
    lab = Replay(5)
    path = lab.chain()
    chord = lab.edge(0, 3)
    stall = path | chord
    assert lab.robust(stall).bit_count() == 19
    assert lab.every_pair ^ lab.robust(stall) == 1 << (4*5 + 1)
    assert lab.offer(path, stall, (2,))[1] == 4
    assert chord in lab.eligible(path, (2,), bundles=True)
    assert not lab.eligible(stall, (2,), bundles=True)
    print("P5 plus 0--3: only 1 to 4 missing, no sufficient repair in open mode.")


def check_extension_client():
    # Return to the online-only rule. Separately expose which subsequent
    # joins would be eligible. Same services and same cost do not suffice.
    lab = Agreements(6)
    forest, _ = lab.run((2,))
    by_profile = {}
    for g in forest:
        near, *_, online = lab.receipts(g)[0]
        degrees = tuple(((near >> (6*i)) & 63).bit_count() for i in range(6))
        key = (online, degrees)
        answers = lab.eligible(g, (2,))
        assert by_profile.setdefault(key, answers) == answers
    assert len(by_profile) < len(forest)
    base = lab.edge(0, 1) | lab.edge(1, 2)
    left, right = base | lab.edge(0, 3), base | lab.edge(2, 3)
    assert lab.receipts(left)[0][-1] == lab.receipts(right)[0][-1]
    assert lab.receipts(left)[0][1].bit_count() == lab.receipts(right)[0][1].bit_count()
    assert lab.edge(4, 0) not in lab.eligible(left, (2,))
    assert lab.edge(4, 0) in lab.eligible(right, (2,))
    print(f"Online extensions: {len(forest)} path forests, {len(by_profile)} "
          "connectivity/degree summaries, extension test separates tied paths.")


def check_graphs(n):
    lab = Replay(n)
    reached, ends = lab.run((2,))
    # Check full bundles too. For the inherited comparison it suffices
    # to check prime suboffers before testing strict dominance.
    _, all_ends = lab.run((2,), bundles=True)
    assert lab.star() in all_ends and lab.ring() in all_ends
    short = sum(lab.robust(g) != lab.every_pair for g in all_ends)
    print(f"n={n} all-bundle terminals: {len(all_ends)}, incomplete {short}.")
    assert lab.star() in ends and lab.ring() in ends
    assert lab.chain() in reached
    assert lab.edge(0, n-1) in lab.eligible(lab.chain(), (2,))
    full, trees, minima = Counter(), 0, set()
    path = lab.chain()
    repairs = {}
    split_profiles = set()
    direct_minima = set()
    two_stores = set()
    for g in range(lab.full+1):
        _, backup, *rest = lab.receipts(g)[0]
        online = rest[-1]
        robust = lab.robust(g)
        assert backup & ~robust == robust & ~online == 0
        if online != lab.every_pair:
            continue
        # Direct commitments plus arbitrary auxiliary coding. If a leaf's
        # sole neighbor goes, the leaf must itself know all other inputs.
        leaves = sum(row.bit_count() == 2 for row in lab.rows(g, 1))
        lower = 2*g.bit_count() + leaves*(n-2)
        assert lower >= 2*n
        if lower == 2*n:
            direct_minima.add(g)
        # With no local duties, two extra bits must be stored at distinct
        # sites within two steps of each other and jointly cover all inputs.
        # This necessary condition need not suffice for every graph.
        if any((backup >> (v*n+u)) & 1 and
               (lab.rows(g, 2)[u] | lab.rows(g, 2)[v]) == (1 << n)-1
               for u, v in lab.edges):
            two_stores.add(g)
            assert lab.receipts(g)[0][min(n-1, 6)-1] == lab.every_pair
        if g.bit_count() == n-1:
            assert robust == backup and g in reached
            trees += 1
        if robust != lab.every_pair:
            continue
        size = backup.bit_count()
        full[size] += 1
        assert size >= n * min(n-1, 4)
        if size == 4*n:
            minima.add(g)
        if g & path == path:
            repairs[g] = size - lab.receipts(path)[0][1].bit_count()
        if lab.survives(g, 2):
            assert size >= n * min(n-1, 6)
        # A split between post-failure relaying and total receiver isolation.
        if robust != backup:
            split_profiles.add(g)
    assert len(direct_minima) == factorial(n-1)//2
    assert all(all(row.bit_count() == 3 for row in lab.rows(g, 1))
               for g in direct_minima)
    assert lab.full in two_stores
    if n >= 6:
        assert lab.ring() in split_profiles
        assert minima == direct_minima
        assert all(all(row.bit_count() == 3 for row in lab.rows(g, 1))
                   for g in minima)
        assert min(repairs.values()) == 6
        assert [g for g, c in repairs.items() if c == 6] == [lab.ring()]
    incomplete = [g for g in ends if lab.robust(g) != lab.every_pair]
    print(f"n={n}: {lab.full+1} graphs, {trees} reachable trees, "
          f"{sum(full.values())} fully robust, min {min(full)} bits "
          f"on {full[min(full)]} graphs.")
    print(f"  Single-link terminals {len(ends)}, incomplete {len(incomplete)}. "
          f"All {len(repairs)} fully robust extensions of a fixed path priced.")


def check_coded():
    # n >= 8 separates the diameter bound from merely being connected.
    # In a clique two distinct stations keep the parity of the whole batch.
    n = 9
    for x in range(1 << n):
        reserved = {0: x.bit_count() % 2, 1: x.bit_count() % 2}
        for f in range(n):
            p = reserved[1 if f == 0 else 0]
            live = x & ~(1 << f)
            assert live | ((p ^ (live.bit_count() % 2)) << f) == x
    # Two allowed preparation rounds do not suffice for two such stores
    # to cover all the inputs on a long ring, even with arbitrary coding.
    lab = Replay(n)
    ring = lab.ring()
    rows = lab.rows(ring, 2)
    assert not any(rows[u] & (1 << v) and rows[u] | rows[v] == (1 << n)-1
                   for u, v in lab.edges)
    print("Two parity stores: all 512 inputs and all 9 clique outages pass, "
          "nine-cycle excludes a two-bit reserve.")


def check_higher_losses():
    for k, n in ((1, 9), (3, 12), (5, 16)):
        lab = Replay(n)
        g = lab.ring((k+1)//2)
        assert lab.survives(g, k)
        assert not lab.survives(g, k+1)
        cost = lab.receipts(g)[0][1].bit_count()
        assert cost == 2*(k+1)*n
        print(f"{k} losses: width {(k+1)//2} ring on {n} stations, "
              f"{cost} bits, bound attained.")


if __name__ == "__main__":
    check_cut()
    check_extension_client()
    check_stall()
    for size in (5, 6):
        check_graphs(size)
    check_coded()
    check_higher_losses()
