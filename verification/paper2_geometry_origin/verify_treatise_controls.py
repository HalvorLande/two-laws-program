"""Small finite countermodels for the Tick 18 treatise. No physical priors assumed."""
from fractions import Fraction as F
from itertools import combinations, permutations, product


def register_test():
    # Rows: singleton 0, singleton 1, then full support marked 0 or 1.
    # Columns: answers on {0} and {1}. Normalization fixes empty and full.
    # Each question is used on all events. No support side channel.
    questions = [((1, 0), (0, 1), w, w[::-1]) for w in product(range(2), repeat=2)]
    def kernel(q):
        return frozenset((i, j) for i, j in combinations(range(len(q)), 2)
                         if q[i] == q[j])
    assert len(set(map(kernel, questions))) == 3
    assert all(kernel(q) for q in questions)
    mark, meets = questions[2], questions[3]
    assert kernel(mark) == {(0, 2), (1, 3)}
    assert kernel(meets) == {(2, 3)}
    assert not kernel(list(zip(mark, meets)))
    assert not kernel(mark[2:])  # fixed full support
    print("d=1 on two labels: 4 questions / 3 classes / minimum 2 jointly, 1 if full")

    # A derived eligibility field may still be lost at a forgetting map.
    # Rule: retain all if flag set, only the default otherwise.
    rows = [(frozenset((0, 1)), 0, 0, flag) for flag in range(2)]
    def eligible(x, mark, default, flag):
        return x if flag else frozenset((default,))
    assert all(r[1] in eligible(*r) for r in rows)
    assert len({r[:2] for r in rows}) == 1 and len({eligible(*r) for r in rows}) == 2


def symmetry_test():
    # Normalized monotone and invariant to relabeling on a fixed domain size.
    # Surjecting three labels to two can still change the answer.
    def q(n, mark, event):
        return bool(event) if n == 3 else mark in event
    for n in (1, 2, 3):
        events = [set(t) for k in range(n+1) for t in combinations(range(n), k)]
        for a in range(n):
            assert not q(n, a, set()) and q(n, a, set(range(n)))
            for b in events:
                assert all(q(n, a, b) <= q(n, a, c) for c in events if b <= c)
                for g in permutations(range(n)):
                    assert q(n, a, b) == q(n, g[a], {g[i] for i in b})
    f = (0, 1, 1)
    event = {1}
    assert q(3, 0, {i for i in range(3) if f[i] in event})
    assert not q(2, f[0], event)

    # Single pre-choice input. Every indicated permutation fixes the input.
    def fixed(n, group):
        return {i for i in range(n) if all(g[i] == i for g in group)}
    assert not fixed(2, list(permutations(range(2))))
    assert fixed(3, [(0, 1, 2), (1, 0, 2)]) == {2}
    assert not fixed(3, list(permutations(range(3))))
    print("permutation test weaker than surjections; third option fixed by swap only")


def two_steps():
    # Pre-choice data: two full binary supports, with a common global label swap.
    # Eight equally weighted *additional* seeds. First bit is an orientation.
    # A deterministic rule reads an orientation a and an invariant index j.
    histories = list(product(range(2), repeat=2))
    def distribution(keep):
        def path(a, j):
            return (a, a if j < keep else 1-a)
        seeds = list(product(range(2), range(4)))
        for a, j in seeds:
            assert path(1-a, j) == tuple(1-x for x in path(a, j))
        paths = [path(*s) for s in seeds]
        weights = {h: F(paths.count(h), len(seeds)) for h in histories}
        assert all(w > 0 and weights[1-a, 1-b] == w for (a, b), w in weights.items())
        for i in (0, 1):
            assert sum(w for h, w in weights.items() if h[i] == 0) == F(1, 2)
        return weights
    fair, persistent = map(distribution, [2, 3])
    assert set(fair.values()) == {F(1, 4)}
    assert persistent[0, 0] == F(3, 8)
    assert persistent[0, 1] == F(1, 8)
    assert persistent[0, 0] != persistent[0, 1]  # separate second swap would fail
    print("same support and fair marginals; P(00) =", fair[0, 0], "or", persistent[0, 0])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    register_test()
    symmetry_test()
    two_steps()
