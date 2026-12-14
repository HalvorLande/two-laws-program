"""Local reversible exchange tickets versus a finite streaming observer.

Exact arithmetic for reachability, memory and contraction. Terminal decimals
are displays. The general argument is in history_equilibrium.md.
Python 3.10+, stdlib. Use assertions.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import permutations, product


def sectors(n):
    table = [[] for _ in range(3*n+1)]
    for x in product(range(4), repeat=n):
        table[sum(x)].append(x)
    return table


def local_gates(words, swaps_only=False):
    """Uniform ticket among idle and each allowed gate on a path.

    At a fixed pair total, interchange two consecutive ordered splittings,
    doing nothing on every other input. All choices are input-independent.
    """
    ids = {x: k for k, x in enumerate(words)}
    gates = [tuple(range(len(words)))]
    for i in range(len(words[0])-1):
        for a, b in ([(None, None)] if swaps_only else product(range(3), range(1, 4))):
            rev = {}
            if not swaps_only:
                rev = {(a,b): (a+1,b-1), (a+1,b-1): (a,b)}
            pi = []
            for x in words:
                pair = x[i:i+2]
                new = pair[::-1] if swaps_only else rev.get(pair, pair)
                pi.append(ids[x[:i]+new+x[i+2:]])
            assert all(pi[j] == k for k, j in enumerate(pi))
            gates.append(tuple(pi))
    return gates


def orbit(gates, pair):
    # Common ticket on both copies. Independent tickets would test a
    # different property and could miss a protected relation.
    seen = {pair}
    queue = deque(seen)
    depth = {pair: 0}
    while queue:
        a, b = queue.popleft()
        for g in gates:
            y = g[a], g[b]
            if y not in seen:
                seen.add(y)
                depth[y] = depth[a,b]+1
                queue.append(y)
    return len(seen), max(depth.values())


def transitivity():
    checked = 0
    for n in range(2, 6):
        configs = sectors(n)
        for words in configs:
            M = len(words)
            if M == 1:
                continue
            gates = local_gates(words)
            assert orbit(gates, (0, 1))[0] == M*(M-1)
            assert orbit(gates, (0, 0))[0] == M
            checked += 1
        words = configs[n]
        M = len(words)
        print("n =", n, "energy =", n, "words =", M,
              "ordered distinct pairs reached =", M*(M-1))
        # Swaps cannot leave the all-ones word.
        i = words.index((1,)*n)
        assert orbit(local_gates(words, True), (i, i))[0] == 1
    print("Both orbits checked on", checked, "nontrivial shells through n=5.")


def kept_fraction(vectors, labels):
    """Mean squared conditional norm, divided by the mean squared norm."""
    n = len(vectors[0])
    sums, sizes = {}, Counter(labels)
    for y, v in zip(labels, vectors, strict=True):
        row = sums.setdefault(y, [0]*n)
        for i, x in enumerate(v):
            row[i] += x
    kept = sum(F(sum(x*x for x in row), sizes[y]) for y, row in sums.items())
    return kept/sum(x*x for v in vectors for x in v)


def uniform_block():
    # Three shell states at total two. Every deterministic binary
    # observation of all six permutations, including constant outputs.
    shuffles = list(permutations(range(3)))
    for base in ((2, -1, -1), (1, 0, -1), (-2, -3, 5)):
        v = [tuple(base[i] for i in g) for g in shuffles]
        best = max(kept_fraction(v, y) for y in product(range(2), repeat=6))
        assert best <= F(1, 2)
        if base[0] == 2:
            assert best == F(1, 2)
    # Sharp one-block example for all D on M=5. A point mass is sent
    # uniformly to M positions, with the position partitioned into D bins.
    M = 5
    v = [[M*int(i == j)-1 for j in range(M)] for i in range(M)]
    for D in range(1, M+1):
        assert kept_fraction(v, [i % D for i in range(M)]) == F(D-1, M-1)
    print("Uniform block: all 64 binary encoders checked for three contrasts."
          " One-block constant attained for D=1..5 at M=5.")


def pair_kernel(gates):
    M = len(gates[0])
    rows = []
    for i, j in product(range(M), repeat=2):
        row = Counter(g[i]*M+g[j] for g in gates)
        assert all((a//M == a % M) == (i == j) for a in row)
        rows.append(row)
    assert all(rows[j][i] == w for i, row in enumerate(rows) for j, w in row.items())
    return rows


def error_bounds(rows, M, G, lengths):
    """Certified operator bound by the maximum absolute row sum.

    The two invariant blocks are the diagonal and the ordered off-diagonal.
    Keep numerators of T^L exactly over the common denominator G^L.
    """
    N = len(rows)
    distributions = [[int(i == j) for j in range(N)] for i in range(N)]
    groups = [[j for j in range(N) if (j//M == j%M) == flag] for flag in (True, False)]
    # Each row mixes only over the few immediate neighbors.
    sparse = [tuple(row.items()) for row in rows]
    den = 1
    result = {}
    for t in range(1, max(lengths)+1):
        nxt = []
        for row in sparse:
            new = [0]*N
            for j, count in row:
                src = distributions[j]
                for k, z in enumerate(src):
                    new[k] += count*z
            nxt.append(new)
        distributions = nxt
        den *= G
        if t not in lengths:
            continue
        values = []
        for group in groups:
            m = len(group)
            assert all(sum(distributions[i][j] for j in group) == den for i in group)
            err = max(sum(abs(m*distributions[i][j]-den) for j in group) for i in group)
            values.append(F(err, m*den))
        result[t] = values
    return result


def finite_clock():
    # M=10 words, 1+9*2=19 equally likely gates. No sampling of histories.
    words = sectors(3)[3]
    gates = local_gates(words)
    M, G = len(words), len(gates)
    assert (M,G) == (10,19)
    bounds = error_bounds(pair_kernel(gates), M, G, (32, 64, 128, 256, 512))
    for L, (single, off) in bounds.items():
        # sqrt(D-1) <= 3 for D<=10. Using 3 makes this a rational bound.
        rho = single**2 + F(7, 9) + 3*max(single, off)
        print(f"  L={L:3d} diagonal {float(single):.7g}, off-diagonal {float(off):.7g},"
              f" D=8 contraction bound {float(rho):.8f}")
    assert rho < F(4, 5)
    assert single**2 + F(8, 9) + 3*max(single, off) < F(9,10)
    # Worst-case excess expected posterior TV <= 1/2 sqrt((M-1)*rho^blocks).
    blocks = 1
    while (M-1)*rho**blocks >= F(4, 10000):
        blocks += 1
    print("D<=8, certified expected joint TV <0.01 after", L*blocks, "ticks.")


if __name__ == "__main__":
    transitivity()
    uniform_block()
    finite_clock()
