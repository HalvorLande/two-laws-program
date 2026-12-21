"""A30: exact checks for identification, frame information, and isolation."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial


def swap(n, a, b):
    return tuple(b if x == a else a if x == b else x for x in range(n))


def solver(n):
    states = tuple(range(n))
    edges = tuple(combinations(states, 2))
    rules = (states,) + tuple(swap(n, *e) for e in edges)

    @lru_cache(None)
    def split(pool, x):
        buckets = {}
        for i in pool:
            buckets.setdefault(rules[i][x], []).append(i)
        return tuple(tuple(v) for v in buckets.values())

    @lru_cache(None)
    def depth(pool):
        if len(pool) <= 1:
            return 0
        return 1 + min(max(depth(b) for b in groups) for groups in
                       (split(pool, x) for x in states) if len(groups) > 1)

    @lru_cache(None)
    def wins(pool, q):
        # Best number of rules identified on a uniform prior at a hard query cap.
        if q == 0 or len(pool) == 1:
            return 1
        return max(sum(wins(b, q-1) for b in split(pool, x)) for x in states)

    return states, edges, rules, depth, wins


def graph_test():
    # Independently compare optimal trees, minimum vertex covers and
    # commuting permutations for every labelled simple graph through n=5.
    tested = 0
    for n in range(2, 6):
        states, edges, rules, depth, _ = solver(n)
        perms = list(permutations(states))
        central = []
        for row in rules[1:]:
            central.append({p for p in perms
                            if all(row[p[x]] == p[row[x]] for x in states)})
        for flags in product((False, True), repeat=len(edges)):
            selected = [i for i, flag in enumerate(flags) if flag]
            es = [edges[i] for i in selected]
            pool = (0,) + tuple(i+1 for i in selected)
            cover = n
            for mask in range(1 << n):
                if all(mask & ((1 << a) | (1 << b)) for a, b in es):
                    cover = min(cover, mask.bit_count())
            assert depth(pool) == cover
            degrees = Counter(x for e in es for x in e)
            isolated_pairs = sum(degrees[a] == degrees[b] == 1 for a, b in es)
            group = set(perms).intersection(*(central[i] for i in selected))
            assert len(group) == factorial(n-len(degrees)) * (1 << isolated_pairs)
            tested += 1
    print("all labelled graphs n=2..5:", tested, "adaptive depth and centralizer OK")


def complete_test():
    for n in range(2, 9):
        states, edges, rules, depth, wins = solver(n)
        m = len(edges)
        pool = tuple(range(m+1))
        assert depth(pool) == n-1 and depth(pool[1:]) == n-2
        for probes in combinations(states, n-1):
            assert len({tuple(f[x] != x for x in probes) for f in rules}) == m+1
        # One labeled example chosen by a knowledgeable sender.
        chosen = [(0, 0)] + list(edges)
        assert all(rules[i][x] == y for i, (x, y) in enumerate(chosen))
        assert len(set(chosen)) == m+1
        for q in range(n):
            u = comb(n-q, 2)
            alpha = F(m+1-u, m+1)
            assert F(wins(pool, q), m+1) == alpha
            if u == 0:
                assert alpha == 1
                continue
            # Uniform q-subset, then mixed guess when every query was fixed.
            success = [F(0)] * len(rules)
            for subset in combinations(states, q):
                for i, rule in enumerate(rules):
                    hits = [x for x in subset if rule[x] != x]
                    if hits:
                        x = hits[0]
                        assert swap(n, x, rule[x]) == rule
                        success[i] += 1
                    else:
                        success[i] += alpha if i == 0 else (1-alpha)/u
            assert all(v / comb(n, q) == alpha for v in success)
        print("complete n", n, "exact depth", n-1, "without identity", n-2,
              "all minimax values confirmed")
    for k in range(2, 17):
        n = 1 << k
        assert comb(n, 2).bit_length() == 2*k-1
    k = 10
    n = 1 << k
    assert 1+comb(n, 2) == 523777
    q = next(b for b in range(n) if 3*comb(n-b, 2) <= comb(n, 2)+1)
    print("K=10 optimal bits 19 | labeled pair bits 20 | movement bits 1023 |",
          "literal bits 10230 | first q with worst-case success >= 2/3:", q)


def signed_frames(k):
    for perm in permutations(range(k)):
        plain = [sum(((x >> j) & 1) << i for i, j in enumerate(perm))
                 for x in range(1 << k)]
        for mask in range(1 << k):
            yield tuple(y ^ mask for y in plain)


def transport(p, f):
    row = [None]*len(p)
    for x in range(len(p)):
        row[p[x]] = p[f[x]]
    return tuple(row)


def b26_controls():
    for k in (2, 3, 4):
        n = 1 << k
        trans = swap(n, 0, 1)
        antipodal = swap(n, 0, n-1)
        group = list(signed_frames(k))
        sizes = [1]
        for family in (group[:n], group, group+[trans], group+[antipodal]):
            sizes.append(len({b"".join(bytes(transport(p, f)) for f in family)
                              for p in group}))
        assert sizes == [1, factorial(k), len(group)//2, len(group), len(group)//2]
        images = {transport(p, trans) for p in group}
        assert len(images) == k * n // 2
        # With only this swap, advice is just its transported cube edge.
        assert images == {swap(n, x, x ^ (1 << i)) for x in range(n)
                          for i in range(k)}
        if k == 2:
            assert all(trans[x] == (x ^ (1 ^ (x >> 1))) for x in range(n))
        else:
            # Affine maps take the XOR of this four-point face to zero.
            assert trans[0] ^ trans[2] ^ trans[4] ^ trans[6]
        ambiguous = calls = 0
        for p in group:
            complement = tuple(n-1-x for x in p)
            affected = sum(a != b for a, b in zip(transport(p, trans),
                                                  transport(complement, trans)))
            assert affected == 4
            ambiguous += affected
            # The two possible answers can be computed from a class before
            # deciding to ask for the hidden bit. Cache it after one call.
            a, b = sorted((transport(p, trans), transport(complement, trans)))
            for x, y in product(range(n), repeat=2):
                need = a[x] != b[x] or a[y] != b[y]
                calls += need
                if not need:
                    assert (a[x], a[y]) == (b[x], b[y])
        assert F(calls, len(group)*n*n) == 1 - (1-F(4, n))**2
        assert F(ambiguous, len(group)*n) == F(4, n)
        print("K", k, "profiles incl. antipodal control", sizes,
              "max uniform accuracy", 1-F(2, n), "call fractions m=1,2", F(4, n), F(calls, len(group)*n*n),
              "swap alone", len(images))
    ratios = {k: F(k*(1+(k-1).bit_length()), ((1 << k)*factorial(k)-1).bit_length())
              for k in range(2, 17)}
    assert ratios[5] == F(5, 3)
    print("rigid example/index ratio range K=2..16", min(ratios.values()), max(ratios.values()))


def isolation():
    # Public output is the final state. The audit policy can also ban read events.
    def run(word, hidden, f, state):
        reads = 0
        for op in word:
            if op:
                reads += 1
                state ^= hidden
            else:
                state = f[state]
        return state, reads

    callbacks = list(product(range(2), repeat=2))
    def scan(word, q=(0, 0)):
        a, b = q
        for op in word:
            a, b = (1-a, 1-b) if op else (a, 0)
        return a, b

    states = {scan(w) for w in ((), (1,), (1, 0), (1, 0, 1))}
    assert len(states) == 4
    for a, b in combinations(states, 2):
        assert any((scan(s, a) == (0, 0)) != (scan(s, b) == (0, 0))
                   for s in ((), (1,), (0,)))

    accepted = independent = total = 0
    for length in range(9):
        for word in product((0, 1), repeat=length):
            total += 1
            safe = 1 not in word
            accepted += safe
            private = True
            for f, x in product(callbacks, range(2)):
                a, events = run(word, 0, f, x)
                b, _ = run(word, 1, f, x)
                assert (events == 0) == safe
                private &= a == b
                if safe:
                    assert a == b
                    g = transport((1, 0), f)
                    assert run(word, 1, g, 1-x)[0] == 1-a
                if word == (1, 1):
                    assert a == b == x and events == 2
            assert private == (scan(word) == (0, 0))
            independent += private
    assert independent > accepted
    assert (total, accepted, independent) == (511, 9, 175)
    print("minimal deterministic one-pass semantic checker: 4 states")
    print("straight-line words / read-free / output independent:", total, accepted, independent)

    # Frame-natural double application and an isolated but non-natural constant.
    doubled = leak = const_fail = 0
    for p in signed_frames(2):
        for f in product(range(4), repeat=4):
            g = transport(p, f)
            for x in range(4):
                good = p[f[f[x]]]
                assert g[g[p[x]]] == good
                doubled += 1
                leak += (good ^ (p[0] & 1)) != good
                const_fail += p[0] != 0
    assert (doubled, leak, const_fail) == (8192, 4096, 6144)
    print("double application, ambient failures, isolated constant failures:",
          doubled, leak, const_fail)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    graph_test()
    complete_test()
    b26_controls()
    isolation()

