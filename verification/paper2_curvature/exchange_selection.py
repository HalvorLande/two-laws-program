"""Which equilibria are forced by an audited transfer service?

Only the two record cells exchange energy. The append-only log and clock are
external resources. No stochastic rule is attributed to Law 2. The uniform
choice below is one extra protocol. Python 3.10+, standard library.
"""
from fractions import Fraction as F
from itertools import permutations, product


def normalize(row):
    return tuple(x/F(sum(row)) for x in row)


def flow(p, transition):
    return tuple(tuple(x*q for q in row) for x, row in zip(p, transition, strict=True))


def stationary(p, transition):
    return tuple(map(sum, zip(*flow(p, transition), strict=True))) == p


def reversible(p, transition):
    f = flow(p, transition)
    return f == tuple(zip(*f, strict=True))


def uniform_rivals(neighbors):
    return tuple(normalize([int(j in r) for j in range(len(neighbors))]) for r in neighbors)


def clock_test():
    # Every point i represents the pair (i,3-i), all levels individually
    # named. One transfer of size 1 or 2 is required per receipt.
    s = range(4)
    edges = [{j for j in s if 1 <= abs(j-i) <= 2} for i in s]
    assert all(i in edges[j] for i in s for j in edges[i])
    degree = [len(r) for r in edges]
    assert degree == [2, 3, 3, 2]
    greedy = [{j for j in r if degree[j] == max(degree[k] for k in r)} for r in edges]
    assert greedy == [{1, 2}, {2}, {1}, {1, 2}]
    # Greedy visits the central pair forever. A positive law that gives
    # weight to all options instead yields the embedded jump chain.
    event = uniform_rivals(edges)
    p = normalize(degree)
    uniform = normalize([1]*4)
    assert stationary(p, event) and reversible(p, event)
    assert not stationary(uniform, event)
    assert p[1]**2 != p[0]*p[2]  # violates the three-level Gibbs relation
    # Same embedded chain, now sample independent unit-rate clocks per
    # directed edge. Uniformization at rate 3 adds null clock ticks only.
    tick = tuple(tuple(F(degree[i], 3)*event[i][j] +
                       int(i == j)*(1-F(degree[i], 3)) for j in s) for i in s)
    assert stationary(uniform, tick) and reversible(uniform, tick)
    assert all(tick[i][j]/(1-tick[i][i]) == event[i][j]
               for i in s for j in edges[i])
    # Any positive target p is possible by changing mean holding times,
    # without changing the accepted moves or their relative probabilities.
    for weights in product(range(1, 6), repeat=4):
        target = normalize(weights)
        dwell = [target[i]/degree[i] for i in s]
        assert normalize([dwell[i]*p[i] for i in s]) == target

    # Presentation covariance under all renamings of the four configurations.
    for rename in permutations(s):
        renamed = [None]*4
        for i in s:
            renamed[rename[i]] = {rename[j] for j in edges[i]}
        kernel = uniform_rivals(renamed)
        assert all(kernel[rename[i]][rename[j]] == event[i][j] for i, j in product(s, repeat=2))
    print("Greedy core 1 <-> 2. Reversible event weights 2:3:3:2, clock weights 1:1:1:1.")


def circulation():
    # One excitation on three ports. All arcs carry positive traffic.
    # Increment the public register modulo 3 with probability 3/4, else
    # decrement. The orientation of the register travels with a relabeling.
    p = (F(1, 3),)*3
    t = tuple(tuple((F(0), F(3, 4), F(1, 4))[(j-i) % 3] for j in range(3))
              for i in range(3))
    assert stationary(p, t) and not reversible(p, t)
    f = flow(p, t)
    assert all(f[i][(i+1) % 3]-f[(i+1) % 3][i] == F(1, 6) for i in range(3))
    print("All six arcs used, uniform stationary law, clockwise current 1/6 per edge.")


if __name__ == "__main__":
    clock_test()
    circulation()
