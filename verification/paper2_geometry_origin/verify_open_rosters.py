"""Open offers on permanent agreements and irrevocable roster seals.

A command is (u, v) for an edge or (v,) for a seal. The candidate schedule
only proposes offers. Eligibility ranges over ALL unfrozen pairs and stations.
"""
from dataclasses import dataclass
from itertools import combinations

from verify_local_right import Network, can_recover


@dataclass(frozen=True)
class Offer:
    graph: int
    reads: int             # new ordered online reads
    audits: frozenset      # new (holder, roster mask) rights
    cost: int

    def enough(self, scale):
        gain = self.reads.bit_count() + len(self.audits)
        return gain > 0 and scale * gain >= self.cost

    def beats(self, other):
        return (self.reads | other.reads == self.reads
                and self.audits >= other.audits and self.cost <= other.cost
                and (self.reads != other.reads or self.audits != other.audits
                     or self.cost < other.cost))


class Register(Network):
    def __init__(self, n, *, per_bit=2, scale=3, joint=False, per_edge=1):
        super().__init__(n)
        self.per_bit, self.scale, self.joint = per_bit, scale, joint
        self.per_edge = per_edge
        assert min(per_edge, per_bit) >= 1
        self.graph = self.price = self.steps = 0
        self.frozen = {}

    def commands(self):
        for u, v in self.edges:
            if u not in self.frozen and v not in self.frozen and not self.graph & self.edge(u, v):
                yield (u, v)
        # Even a singleton may seal if this bundle also grows its roster.
        for v in range(self.n):
            if v not in self.frozen:
                yield (v,)

    def assess(self, bundle):
        # Commands are distinct and drawn from commands() at the old basis.
        g = self.graph | sum(self.edge(*c) for c in bundle if len(c) == 2)
        rows = self.rows(g, 1)
        audits = frozenset((c[0], rows[c[0]] ^ (1 << c[0])) for c in bundle if len(c) == 1)
        if any(s.bit_count() < 2 for _, s in audits):
            return None
        # One pair is designated in advance per station. Above degree
        # two the joint slot needs two bits including the local audit.
        def reserve(d):
            return 1 + (int(d > 2) if self.joint else d % 2)
        cost = self.per_edge * (g ^ self.graph).bit_count() + self.per_bit * sum(
            reserve(s.bit_count()) for _, s in audits)
        reads = self.receipts(g)[0][-1] & ~self.receipts(self.graph)[0][-1]
        return Offer(g, reads, audits, cost)

    def prime(self, bundle, scale):
        # Reprice every proper part from scratch, even when its seal is
        # costlier on a smaller roster. Sufficiency alone disqualifies.
        for size in range(len(bundle)):
            for part in combinations(bundle, size):
                rival = self.assess(part)
                if rival and rival.enough(scale):
                    return False
        return True

    def certify(self, *bundle, scale=None):
        if scale is None:
            scale = self.scale
        menu = tuple(self.commands())
        assert len(set(bundle)) == len(bundle) and set(bundle) <= set(menu)
        x = self.assess(bundle)
        assert x and x.enough(scale) and self.prime(bundle, scale)
        # Every command costs >=1. Larger bundles cannot dominate at x's
        # price, irrespective of joint gains. No cutoff on proper parts.
        for size in range(1, x.cost + 1):
            for part in combinations(menu, size):
                y = self.assess(part)
                if y and y.enough(scale) and y.beats(x):
                    assert not self.prime(part, scale), (bundle, part)
        return x

    def take(self, *bundle):
        x = self.certify(*bundle)
        if len(bundle) == 1 and x.cost <= self.per_bit:
            # These one-command steps work even at one gain unit per bit.
            assert self.certify(*bundle, scale=self.per_bit) == x
        self.graph = x.graph
        self.frozen.update(x.audits)
        self.price += x.cost
        self.steps += 1
        rows = self.rows(self.graph, 1)
        assert all(s == rows[v] ^ (1 << v) for v, s in self.frozen.items())


def ring(n, **policy):
    h = Register(n, **policy)
    for i in range(n-1):
        h.take((i, i+1))
    if h.scale < h.per_edge + h.per_bit:
        h.take((0, n-1), (0,), (n-1,))
    else:
        h.take((0, n-1), (0,))
    for i in range(1, n):
        if i not in h.frozen:
            h.take((i,))
    assert not list(h.commands())
    assert h.price == (h.per_edge+h.per_bit)*n
    layers = h.receipts(h.graph)[0]
    assert layers.index(h.every_pair) + 1 == n//2
    recorded = [h.frozen[i] for i in range(n)]
    assert all(can_recover(h, h.graph, f, recorded) for f in range(n))
    print(f"Ring({n}), joint={h.joint}: {h.steps} eligible steps, {n} edge charges + "
          f"{n} reserve bits, diameter {n//2}, all losses decoded.")


def check(m, **policy):
    n = m + 2
    h = Register(n, **policy)
    u, v, a = 0, 1, 2
    h.take((u, a))
    padded = ((u, a+1), (u,))
    assert h.assess(padded).enough(h.scale) and not h.prime(padded, h.scale)
    h.take((u, a+1))
    # U could close now. The next bridge also qualifies.
    early = h.certify((u,))
    assert early.audits == {(u, (1 << a) | (1 << (a+1)))}
    assert early.cost == h.per_bit
    assert h.assess(((u, a+2), (u,))).cost == 1 + 2*h.per_bit
    for b in range(a+2, n):
        h.take((u, b))
    h.take((v, a))
    if h.scale < 2*h.per_bit and h.joint:
        assert not h.assess(((u,),)).enough(h.scale)
        # The later full construction cannot close U at this price.
        return
    h.take((u,))
    h.take((a,))

    # At scale = per_bit this residual halts: no new reads are possible,
    # every unfrozen station needs an edge, and each audit costs >=1 alone.
    assert h.receipts(h.graph)[0][-1] == h.every_pair
    assert all(h.assess(((i,),)) is None for i in range(n) if i not in h.frozen)
    for b in range(a+1, n):
        joint = ((v, b), (b,))
        x = h.assess(joint)
        assert x.cost == 1 + h.per_bit and not x.reads and x.audits == {(b, 3)}
        assert not x.enough(h.per_bit)
        h.take(*joint)
    h.take((v,))

    assert not list(h.commands()) and h.steps == 2*m + 3
    assert h.graph == sum(h.edge(i, b) for i in (u, v) for b in range(a, n))
    reserve = n + 2*int(h.joint)
    assert h.price == 2*m + h.per_bit*reserve and h.receipts(h.graph)[0][1] == h.every_pair
    assert all(s.bit_count() % 2 == 0 for s in h.frozen.values())
    # Even hubs can also store the first named bit if joint service
    # is imposed. The original parity alone still suffices for recovery.
    recorded = [h.frozen[i] for i in range(n)]
    assert all(can_recover(h, h.graph, f, recorded) for f in range(n))
    print(f"K(2,{m}): {h.steps} eligible steps, {m-1} link + seal bundles, "
          f"{2*m} edge charges + {reserve} reserve bits, {n} losses x {1 << n} batches decoded.")


def stalls():
    h = Register(6, per_bit=2, scale=3, joint=True)
    for i in range(1, 6):
        h.take((0, i))
    # The center can never seal but the remaining leaves can be paired
    # and frozen, except for the final leaf, left with nobody to join.
    for a, b in ((1, 2), (3, 4)):
        h.take((a, b), (a,))
        h.take((b,))
    assert set(h.commands()) == {(0,), (5,)}
    assert not list(winners(h))

    h = Register(6, per_bit=2, scale=3, joint=True)
    for i in (0, 3):
        h.take((i, i+1))
        h.take((i+1, i+2))
        h.take((i, i+2), (i,))
        h.take((i+1,))
        h.take((i+2,))
    assert len(h.frozen) == 6 and not list(winners(h))
    assert h.receipts(h.graph)[0][-1] != h.every_pair
    print("Joint service: both a connected unfinished halt and two closed "
          "disconnected triangles witnessed.")


def winners(h):
    # Any bundle containing a sufficient singleton is nonprime. Check
    # every other subset against ALL its proper parts at the old history.
    single, residual = [], []
    for cmd in h.commands():
        x = h.assess((cmd,))
        if x and x.enough(h.scale):
            single.append(x)
        else:
            residual.append(cmd)
    prime = single
    for size in range(2, len(residual)+1):
        for bundle in combinations(residual, size):
            x = h.assess(bundle)
            if x and x.enough(h.scale) and h.prime(bundle, h.scale):
                prime.append(x)
    return [x for x in prime if not any(y.beats(x) for y in prime)]


def enumerate_terminals(n, joint, per_edge=1, scale=3):
    # At equal graph and frozen roster the same future commands and prices
    # apply, regardless of the order in which the links were signed.
    h = Register(n, per_bit=2, scale=scale, per_edge=per_edge, joint=joint)
    pending, visited = [(0, frozenset())], set()
    complete, unfinished, disconnected = set(), set(), set()
    while pending:
        g, frozen = pending.pop()
        if (g, frozen) in visited:
            continue
        visited.add((g, frozen))
        h.graph, h.frozen = g, dict(frozen)
        possible = winners(h)
        for x in possible:
            pending.append((x.graph, frozen | x.audits))
        if not possible:
            if len(frozen) < n:
                unfinished.add((g, frozen))
            elif h.receipts(g)[0][-1] != h.every_pair:
                disconnected.add(g)
            else:
                complete.add(g)
    if joint and scale < 2*h.per_bit:
        from math import factorial
        assert all(all(x.bit_count() == 3 for x in h.rows(g, 1)) for g in complete)
        expected = factorial(n-1)//2 if 2*scale >= 2*h.per_bit+per_edge else 0
        assert len(complete) == expected
    print(f"n={n}, joint={joint}, edge={per_edge}, scale={scale}: "
          f"{len(visited)} states, {len(complete)} "
          f"connected completed graphs, {len(unfinished)} incomplete, "
          f"{len(disconnected)} sealed disconnected.")


if __name__ == "__main__":
    for size in (4, 6, 8):
        check(size, per_bit=2, scale=3)
        ring(size+2, per_bit=2, scale=3)
        ring(size+2, per_bit=2, scale=3, joint=True)
    check(4, per_bit=2, scale=3, joint=True)
    check(4, per_bit=2, scale=4, joint=True)
    stalls()
    for policy in (False, True):
        enumerate_terminals(5, policy)
    ring(5, per_edge=2, per_bit=2, scale=3, joint=True)
    for v in (2, 3):
        enumerate_terminals(5, True, per_edge=2, scale=v)
