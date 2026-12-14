"""Checks for passive exchanges of entire levels on an energy shell.

The clock chooses independently of the records. We compare visible levels
with the commitment obtained by replaying its trajectory. Standard library,
Python 3.10+. All tests are exact; decimal displays are for readability.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

from exchange_capacity import shell


def swap(row, i, j):
    x = list(row)
    x[i], x[j] = x[j], x[i]
    return tuple(x)


def extremal(words, origin):
    # At a physical site, maximize TV from the average cell of the same
    # store over every uniform K-word installation, K maximal. For each
    # event, taking the K largest scores is an exact discrete optimizer.
    n = len(origin)
    assert sum(origin) == 1 and min(origin) >= 0
    M = len(words)
    K = 1 << (M.bit_length()-1)
    v = [p-F(1, n) for p in origin]
    concentration = sum(z*z for z in v)
    best = F(0)
    for event in product((0, 1), repeat=4):
        scores = [sum(w for w, level in zip(v, x) if event[level]) for x in words]
        best = max(best, sum(sorted(scores, reverse=True)[:K])/K)
    bound = F(n*(M-K), 4*(n-1)*K)*concentration
    assert best*best <= bound
    assert (best == 0) == (K == M or concentration == 0)
    return best


def joint_check():
    # Direct propagation of every word versus only the origin of each
    # site's outcome. Nonproduct initial law, total energy fixed at n.
    n = 5
    edges = [(i, i+1) for i in range(n-1)]
    words = [x for x in product(range(4), repeat=n) if sum(x) == n]
    K = 1 << (len(words).bit_length()-1)
    raw = {x: F(1, K) for x in words[:K]}

    def counts(law):
        return [[sum(q for x, q in law.items() if x[i] == a)
                 for a in range(4)] for i in range(n)]

    initial = counts(raw)
    ancestry = [tuple(F(i == j) for j in range(n)) for i in range(n)]
    for _ in range(7):
        observed = counts(raw)
        for i, row in enumerate(ancestry):
            for a in range(4):
                assert observed[i][a] == sum(row[j]*initial[j][a] for j in range(n))
        out = defaultdict(F)
        new = [[F(0)]*n for _ in range(n)]
        for i, j in edges:
            for x, mass in raw.items():
                out[swap(x, i, j)] += mass/len(edges)
            for k, row in enumerate(swap(ancestry, i, j)):
                for a, z in enumerate(row):
                    new[k][a] += z/len(edges)
        ancestry, raw = new, dict(out)
    print("One-site predictions match all marginals of the propagated joint law.")


def sweep_test():
    n = 6
    words = [x for x in product(range(4), repeat=n) if sum(x) == n]
    assert len(words) == shell(n, n) == 336
    tagged = tuple(range(n))
    origins = []
    # Apply disjoint even edges then disjoint odd edges, once per sweep.
    for _ in range(n):
        origins.append(tagged)
        for parity in (0, 1):
            for i in range(parity, n-1, 2):
                tagged = swap(tagged, i, i+1)
    assert tagged == tuple(range(n))
    assert all(set(row) == set(range(n)) for row in zip(*origins))
    for k in (1, 2, 3, 6):
        p = [F(sum(order[0] == j for order in origins[:k]), k) for j in range(n)]
        best = extremal(words, p)
        print("Unresolved phases", k, "maximum TV from the same store mean:", best)

    # An unknown phase permits multiple previous messages. A public phase
    # permits perfect replay, although the visible unconditioned level mixes.
    candidates = defaultdict(set)
    for x in words:
        for perm in origins:
            y = tuple(x[i] for i in perm)
            candidates[y].add(x)
            assert tuple(y[perm.index(i)] for i in range(n)) == x
    assert max(map(len, candidates.values())) == n
    assert any(len({x[0] for x in prior}) == 4 for prior in candidates.values())
    classes = Counter(tuple(sorted(x)) for x in words)
    assert max(classes.values()) == 120
    print("Full shell: 6 possible original words after unknown sweep phase,"
          " up to 120 after arbitrary adjacent swaps.")


def rate_test():
    # Stationary drift identities on paths. z_i is a centered event
    # probability. Flux conservation means a compensating controller must
    # provide -Lz. Scaling down a single bridge lowers the required flux.
    n = 6
    for values in product((-1, 0, 1), repeat=n):
        z = [F(x, 4)-F(sum(values), 4*n) for x in values]
        norm = sum(x*x for x in z)
        # Minimum mass correction in the first-moment equation for unit
        # edge rates. A realizable controller might have to pay more.
        drift = [sum(z[j]-z[i] for j in (i-1, i+1) if 0 <= j < n) for i in range(n)]
        mass = sum(abs(x) for x in drift)
        assert sum(drift) == 0
        assert max(abs(x-y) for x, y in zip(z, z[1:])) <= mass/2
        assert max(map(abs, z))**3 <= 4*norm*mass
    # A single boundary separates a marked site from the other cells.
    # Vetoing that swap preserves arbitrary laws invariant in the bulk.
    for rate in (F(1), F(1, 10), F(1, 1000)):
        bias = F(1, 5)
        drift = [-rate*bias, rate*bias]+[0]*(n-2)
        assert sum(map(abs, drift)) == 2*rate*bias
    print("729 drift tests passed. A vanishing contact removes the rate floor.")


if __name__ == "__main__":
    joint_check()
    sweep_test()
    rate_test()
