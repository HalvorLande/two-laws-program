"""Check locality.md from delivered records, without prescribing preferred nodes."""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class Agreements:
    def __init__(self, n):
        self.n = n
        self.edges = list(combinations(range(n), 2))
        self.full = (1 << len(self.edges)) - 1
        self.every_pair = self.receipts(self.full)[0][-1]

    def edge(self, u, v):
        return 1 << self.edges.index(tuple(sorted((u, v))))

    @lru_cache(None)
    def receipts(self, graph):
        # One bit per source identity. No distances, preferred endpoints or
        # degree test in the calculation of gain, burden or eligibility.
        n = self.n
        send = [1 << i for i in range(n)]
        own = sum(row << (i*n) for i, row in enumerate(send))
        links = [self.edges[b.bit_length()-1] for b in bits(graph)]
        layers = []
        for _ in range(n-1):
            receive = send.copy()
            for u, v in links:
                receive[u] |= send[v]
                receive[v] |= send[u]
            layers.append(sum(row << (i*n) for i, row in enumerate(receive)) ^ own)
            if receive == send:
                break
            send = receive
        layers += [layers[-1]] * (n-1-len(layers))
        active = sum(row != 1 << i for i, row in enumerate(send))
        return tuple(layers), active

    @lru_cache(None)
    def delegated(self, g, cap):
        # Independent audit on forests. Count names actually copied. Even if
        # all other stations choose different substitutes, the new names are
        # disjoint at any receiver (two paths would make a cycle).
        base = self.receipts(g)[0][0]
        row = lambda i: (base >> (i*self.n)) & ((1 << self.n)-1)
        charged = [row(i) | (1 << i) for i in range(self.n)]
        extras = [0] * self.n
        for station in range(self.n):
            peers = [p.bit_length()-1 for p in bits(row(station))]
            for p in peers:
                new = row(station) & ~charged[p]
                assert new.bit_count() == len(peers) - 1 and not new & extras[p]
                extras[p] |= new
            for p in peers[:cap]:  # representative choice for counting only
                charged[p] |= row(station)
        size = sum(x.bit_count()-1 for x in charged)
        degrees = [row(i).bit_count() for i in range(self.n)]
        assert size == sum(d + min(cap, d)*(d-1) for d in degrees)
        return size

    def offer(self, old, new, horizons, public=False, reply=False, cap=None):
        a, before = self.receipts(old)
        b, after = self.receipts(new)
        gain = b[-1] & ~a[-1]
        if not gain and not public:
            return None
        value = len(horizons) * gain.bit_count()
        if public:
            assert horizons == (2,)
            extra = b[1] & ~a[1]
            gain |= extra << (self.n**2)
            value += extra.bit_count()
        cost = sum((b[h-1] & ~a[h-1]).bit_count() for h in horizons)
        if cap is not None:
            assert horizons == (2,) and not public and not reply
            cost = self.delegated(new, cap) - self.delegated(old, cap)
        if reply:
            assert horizons == (2,) and not public
            cost -= after - before  # one late bit, up to two requested
        assert cost >= 0
        if gain and value >= cost:
            return gain, cost
        return None

    def eligible(self, g, horizons, bundles=False, **policy):
        missing = self.full ^ g
        if bundles:
            # Every nonempty submask, tested smallest first. Any sufficient
            # proper part in this finite grammar contains a prime part.
            part = 0
            candidates = []
            while part != missing:
                part = (part - missing) & missing
                candidates.append(part)
        else:
            candidates = bits(missing)
        prime = {}
        for x in candidates:
            if bundles and any(x & y == y for y in prime):
                continue
            test = self.offer(g, g | x, horizons, **policy)
            if test is not None:
                prime[x] = test
        return {x for x, (a, i) in prime.items()
                if not any(a & ~b == 0 and j <= i and (a != b or j < i)
                           for b, j in prime.values())}

    def run(self, horizons, **controls):
        reached, terminal = {0}, set()
        for g in range(self.full + 1):  # adding any edge increases the mask
            if g not in reached:
                continue
            choices = self.eligible(g, horizons, **controls)
            if not choices:
                terminal.add(g)
            reached.update(g | x for x in choices)
        return reached, terminal

    def check_bridge(self, g):
        # Independent audit of the closed formula, including forests that
        # the two-round selector would never actually build.
        a = self.receipts(g)[0]
        peer = lambda i: (a[0] >> (i*self.n)) & ((1 << self.n)-1)
        for e in bits(self.full ^ g):
            u, v = self.edges[e.bit_length()-1]
            b = self.receipts(g | e)[0]
            if a[-1] == b[-1]:
                continue
            cost = (b[1] & ~a[1]).bit_count()
            assert cost == 2*(1 + peer(u).bit_count() + peer(v).bit_count())
            assert cost <= (b[-1] & ~a[-1]).bit_count()


def check_selection(n=6):
    lab = Agreements(n)
    nodes = range(n)
    paths = {sum(lab.edge(u, v) for u, v in zip(p, p[1:]))
             for p in permutations(nodes)}
    assert len(paths) == factorial(n)//2
    trees = {g for g in range(lab.full+1) if g.bit_count() == n-1
             and lab.receipts(g)[0][-1] == lab.every_pair}
    star = sum(lab.edge(0, v) for v in range(1, n))
    forests, ends = lab.run((1,))
    assert ends == trees
    for g in forests:
        lab.check_bridge(g)
    linear = lab.run((2,))
    assert linear[1] == paths and star not in paths
    for t in range(n):
        assert lab.run((2,), cap=t) == ((forests, trees) if t <= 2 else linear)
    assert all(lab.delegated(g, 2) == lab.delegated(g, 3) for g in linear[0])
    print(f"Substitutes capped at 0/1/2: {len(trees)} trees each, "
          f"3 through {n-1}: {len(paths)} paths each.")
    assert lab.run((2,), reply=True) == linear
    assert lab.run(tuple(range(1, n))) == linear
    assert lab.run((n-1,)) == (forests, trees)
    assert all(lab.receipts(g)[0][1].bit_count() == 4*n-6 for g in paths)
    assert lab.receipts(star)[0][1].bit_count() == n*(n-1)
    no_two = lab.run((1, *range(3, n)))[1]
    assert star in no_two
    print(f"n={n}: {len(forests)} forests checked, {len(trees)} labelled trees.")
    print(f"Terminal trees: direct or entire component {len(trees)}, "
          f"two rounds, all rounds or two reads/one reply {len(paths)} (all paths), "
          f"all except two rounds {len(no_two)} (includes star).")

    _, public = lab.run((2,), public=True)
    assert all(lab.receipts(g)[0][1] == lab.every_pair for g in public)
    bipartite = sum(lab.edge(u, v) for u in range(n//2) for v in range(n//2, n))
    assert bipartite in public and star in public
    print(f"Valuing backup too: {len(public)} terminal graphs with single additions, "
          f"all diameter <= 2, including a {bipartite.bit_count()}-edge bipartite graph.")


def check_jump():
    # No substitutes up to degree 2, exactly three thereafter. Evaluate
    # every set of links and every permitted appointment at this history.
    lab = Agreements(5)
    g = lab.edge(0, 1) | lab.edge(1, 2)
    x, y = lab.edge(1, 3), lab.edge(1, 4)
    initial = lab.receipts(g)[0][-1]
    best = {}
    for h in range(g+1, lab.full+1):
        if h & g != g:
            continue
        a = lab.receipts(h)[0]
        gain = (a[-1] & ~initial).bit_count()
        direct = [(a[0] >> (i*5)) & 31 for i in range(5)]
        options = [list(combinations(bits(row), 3)) or [()] for row in direct]
        for chosen in product(*options):
            local = [row | (1 << i) for i, row in enumerate(direct)]
            for i, substitutes in enumerate(chosen):
                for p in substitutes:
                    local[p.bit_length()-1] |= direct[i]
            cost = sum(row.bit_count()-1 for row in local) - 4
            best[h ^ g] = min(best.get(h ^ g, (gain, 100)), (gain, cost))
    assert best[x] == best[y] == (6, 8) and best[x | y] == (14, 13)
    sufficient = {z for z, (gain, cost) in best.items() if gain and gain >= cost}
    prime = {z for z in sufficient if not any(w != z and w & z == w for w in sufficient)}
    assert {z for z in prime if best[z][0] == 14} == {x | y}
    print("Appointment jump: two (gain 6, cost 8) links together win (14, 13).")


def check_bundles():
    lab = Agreements(5)
    for h in (1, 2, 4):
        assert lab.run((h,), bundles=True) == lab.run((h,))
    reached, ends = lab.run((2,), public=True, bundles=True)
    assert all(lab.receipts(g)[0][1] == lab.every_pair for g in ends)
    # Two individually idle shortcuts can be jointly sufficient.
    g = sum(lab.edge(i, i+1) for i in range(4)) | lab.edge(1, 3)
    x, y = lab.edge(0, 2), lab.edge(2, 4)
    winners = lab.eligible(g, (2,), public=True, bundles=True)
    assert g in reached and x not in winners and y not in winners and x | y in winners
    print(f"n=5: all bundles checked at reachable states, {len(ends)} public "
          "backup terminals, joint prime shortcut witnessed.")


if __name__ == "__main__":
    check_selection()
    check_bundles()
    check_jump()
