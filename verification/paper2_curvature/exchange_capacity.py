"""How much of an energy shell can independent questions actually use?

All matching and shell computations are exact. Floating point is used only
to display distances and rates for the limiting Gibbs law. The scaling
proofs, including the bound for every sufficiently large m, are in
exchange_equilibrium.md. Python 3.10+, standard library, assertions on.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, log


def neighbors(x):
    for i, a in enumerate(x):
        if a == 0:
            continue
        for j, b in enumerate(x):
            if i != j and b < 3:
                y = list(x)
                y[i] -= 1
                y[j] += 1
                yield tuple(y)


def one_step(x, y):
    return (sum(x) == sum(y) and min(y) >= 0 and max(y) <= 3 and
            sum(abs(a-b) for a, b in zip(x, y, strict=True)) == 2)


def extend(old, fresh):
    assert len(old) == len(fresh)
    assert all(one_step(x, y) for x, y in zip(old, fresh, strict=True))
    new = old + fresh
    assert len(set(new)) == len(new)
    return new


def all_doublings(code):
    """Enumerate fresh partners in increasing order of the old words."""
    rows = [set(neighbors(x))-code for x in sorted(code)]
    if any(not row for row in rows):
        return
    for images in product(*rows):
        if len(set(images)) == len(code):
            yield code.union(images)


def small_shell():
    def word(text):
        return tuple(map(int, text))

    words = {x for x in product(range(4), repeat=3) if sum(x) == 3}
    assert len(words) == 10
    start = [word("210")]
    pair = extend(start, [word("111")])
    a = extend(pair, list(map(word, ("300", "120"))))
    b = extend(pair, list(map(word, ("120", "012"))))
    exits = [set(neighbors(x))-set(a) for x in a]
    assert all(exits) and exits[0] == exits[2] == {word("201")}
    assert not list(all_doublings(frozenset(a)))
    long = extend(b, list(map(word, ("201", "021", "030", "003"))))
    assert len(long) == 8 and not list(all_doublings(frozenset(long)))

    @lru_cache(None)
    def terminals(code):
        if 2*len(code) > len(words):
            return Counter({len(code).bit_length()-1: 1})
        children = list(all_doublings(code))
        if not children:
            return Counter({len(code).bit_length()-1: 1})
        return sum((terminals(child) for child in children), Counter())

    counts = terminals(frozenset(pair))
    assert set(counts) == {2, 3}
    print("After 210 -> 111, maximal matching histories by bits:", dict(sorted(counts.items())))

    # Check closed-neighborhood intersection bound on all small shells.
    for n in (2, 3, 4):
        vertices = list(product(range(4), repeat=n))
        closed = {x: {x, *neighbors(x)} for x in vertices}
        for x, y in combinations(vertices, 2):
            assert len(closed[x] & closed[y]) <= 2*n


def jam(m):
    """Grow the rook construction from a single word, verifying each edge."""
    assert m > 0 and m & (m-1) == 0
    x = (3,)*m + (0,)*(2*m)

    def cell(i, j, amount=1):
        y = list(x)
        y[i] -= amount
        y[m+j] += amount
        return tuple(y)

    coords = [(0, 0)]
    code = [x]
    a = b = 1
    while a < m or b < 2*m:
        offsets = (a, 0) if a < m else (0, b)
        di, dj = offsets
        new = [(i+di, j+dj) for i, j in coords]
        code = extend(code, [cell(i, j) for i, j in new])
        coords += new
        a, b = a+di, b+dj
    assert len(code) == 2*m*m
    code = extend(code, [cell(0, 0)] + [cell(i, j, 2) for i, j in coords[1:]])
    assert not set(neighbors(x))-set(code)  # root alone fails the matching test
    assert len(code) == 4*m*m
    counts = Counter(z for row in code for z in row)
    assert counts[1] == counts[2] == len(code)-1
    assert all(sum(row) == 3*m for row in code)
    return len(code).bit_length()-1


def triple_product():
    # A reusable pair of independent slots at each disjoint triple.
    # Check full product explicitly at small m. The large m count follows
    # by disjoint composition; no exponential table is allocated there.
    x, a, b, c = (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0)
    table = extend(extend([x], [a]), [b, c])
    for m in range(1, 6):
        old = [x*m]
        for i in range(m):
            for move in ({x: a}, {x: b, a: c}):
                old = extend(old, [w[:3*i] + move[w[3*i:3*i+3]] + w[3*i+3:] for w in old])
        assert set(old) == {sum(t, ()) for t in product(table, repeat=m)}
        assert len(old) == 4**m


def intersection_test(m):
    # Enumerate degree by occupancy, not individual words.
    n = 3*m
    d = 2*m*m
    degrees = []
    for c3 in range(m+1):
        for c2 in range((n-3*c3)//2+1):
            c1 = n-3*c3-2*c2
            degrees.append((c1+c2+c3)*(n-c3)-c1-c2)
    assert min(degrees) == d
    assert (d+1)*2-2*n >= d+2
    assert (d+1)*3-6*n >= 2*d


def shell(n, total):
    """Coefficient of (1+z+z^2+z^3)^n by inclusion/exclusion."""
    if total < 0 or total > 3*n:
        return 0
    if not n:
        return int(total == 0)
    return sum((-1)**k*comb(n, k)*comb(total-4*k+n-1, n-1)
               for k in range(total//4+1))


class Routed:
    """Enumerative code with the corner word at zero under descending order.

    The recurrence computes an index among words on the fixed shell.
    No array of all configurations or possible answers is required.
    """
    def __init__(self, n):
        self.n = n
        self.rows = [[1]+[0]*n]
        for _ in range(n):
            previous = self.rows[-1]
            self.rows.append([sum(previous[max(0, j-3):j+1]) for j in range(n+1)])
        self.size = self.rows[n][n]
        self.bits = self.size.bit_length()-1
        assert self.size == shell(n, n)

    def rank(self, word):
        total, value = self.n, 0
        assert len(word) == self.n and sum(word) == total
        for pos, level in enumerate(word):
            assert 0 <= level <= 3
            row = self.rows[self.n-1-pos]
            value += sum(row[total-a] for a in range(level+1, min(3, total)+1))
            total -= level
        return value

    def decode(self, index):
        assert 0 <= index < self.size
        total, word = self.n, []
        for pos in range(self.n):
            row = self.rows[self.n-1-pos]
            for a in range(min(3, total), -1, -1):
                width = row[total-a]
                if index < width:
                    word.append(a)
                    total -= a
                    break
                index -= width
        assert total == index == 0
        return tuple(word)

    def prefix(self, size):
        """Totals of each level over all positions and at the first cell
        in the first size codewords, without listing the exponentially many.
        A complete suffix block of length l has l identical marginals.
        """
        assert 1 <= size < self.size
        end = self.decode(size)
        counts, head, prefix = [0]*4, [0]*4, [0]*4
        total = self.n
        for i, current in enumerate(end):
            length = self.n-1-i
            for a in range(current+1, min(3, total)+1):
                rest = total-a
                weight = self.rows[length][rest]
                if not weight:
                    continue
                head[end[0] if i else a] += weight
                for b in range(4):
                    counts[b] += (prefix[b]+(a == b))*weight
                    if length and rest >= b:
                        counts[b] += length*self.rows[length-1][rest-b]
            prefix[current] += 1
            total -= current
        assert sum(counts) == sum(i*c for i, c in enumerate(counts)) == self.n*size
        assert sum(head) == size
        return counts, head

    def toggle(self, word, k):
        # Reversible on the whole shell. Only called explicitly by clients.
        r = self.rank(word)
        return self.decode(r ^ (1 << k)) if r < 2**(k+1) else word


def route(x, y):
    # Internal scratch state is private. The published record is unchanged
    # until the new answer is ready. Each primitive step has an inverse.
    donors = [i for i, (a, b) in enumerate(zip(x, y)) for _ in range(a-b)]
    receivers = [i for i, (a, b) in enumerate(zip(x, y)) for _ in range(b-a)]
    assert len(donors) == len(receivers) <= sum(x)
    z = list(x)
    for i, j in zip(donors, receivers, strict=True):
        assert 0 < z[i] <= 3 and 0 <= z[j] < 3
        z[i] -= 1
        z[j] += 1
    assert tuple(z) == y
    return len(donors)


def routed_test():
    for n in range(1, 9):
        code = Routed(n)
        legal = [w for w in product(range(3, -1, -1), repeat=n) if sum(w) == n]
        assert len(legal) == code.size
        size = 2**code.bits
        if size < code.size:
            counts, head = code.prefix(size)
            assert Counter(dict(enumerate(counts))) == Counter(z for word in legal[:size] for z in word)
            assert Counter(dict(enumerate(head))) == Counter(word[0] for word in legal[:size])
        for r, x in enumerate(legal):
            assert x == code.decode(r) and r == code.rank(x)
            for k in range(code.bits):
                y = code.toggle(x, k)
                assert code.toggle(y, k) == x
                route(x, y)
                if r < 2**k:
                    assert code.rank(y) == r+2**k
    n = 192
    code = Routed(n)
    root = (3,)*(n//3)+(0,)*(2*n//3)
    assert code.decode(0) == root and code.bits == 350
    longest = 0
    for k in range(code.bits):
        for r in {0, 2**k-1, 2**k//3}:
            x = code.decode(r)
            y = code.toggle(x, k)
            assert code.rank(y) == r+2**k and code.toggle(y, k) == x
            longest = max(longest, route(x, y))
    counts, head = code.prefix(2**code.bits)
    for name, profile in (("Average", counts), ("First cell", head)):
        law = [c/sum(profile) for c in profile]
        print(name, *(f"{z:.8f}" for z in law),
              "TV", f"{sum(abs(z-p) for z,p in zip(law, gibbs()))/2:.8f}")
    print("Routed code: exhaustive through n=8, n=192 samples at all 350 bits.",
          "Longest sampled route:", longest)


def gibbs():
    # Mean energy 1 implies 2r^3+r^2=1 and p_i proportional to r^i.
    a, b = 0., 1.
    for _ in range(60):
        r = (a+b)/2
        if 2*r**3+r*r < 1:
            a = r
        else:
            b = r
    return [r**i/sum(r**j for j in range(4)) for i in range(4)]


def local_bias():
    # The identity p_{n+1}(1) = M_n/M_{n+1} also proves the asymptotic
    # obstruction in the note. This sweep checks finite instances only.
    last = None
    seen = 0
    for n in range(48, 385):
        total = shell(n, n)
        size = 1 << (total.bit_length()-1)
        p0, p1, p2 = (shell(n-1, n-i) for i in range(3))
        assert p1 == shell(n-1, n-1)
        # The descending rank order omits only an end interval of ranks.
        q0 = max(0, p0+size-total)
        if last is not None:
            assert 2*25*p1 < 23*total and 25*total < 4*23*p1
            assert 25*size <= 23*total or 25*last <= 23*p1
        if 25*size <= 23*total:
            seen += 1
            assert 20*(size*p0-total*q0) > total*size
            # If 0 occurs, blocks 1 and 2 occur in full. A nonzero
            # entropy derivative is certified without computing a log.
            assert not q0 or p1**2 > q0*p2
        last = size
    assert seen == 299
    print("First-cell bias vs full shell > 0.05 on at least", seen, "of 337 shells, n=48..384.")


def compare():
    for n in range(1, 7):
        histogram = Counter(sum(word) for word in product(range(4), repeat=n))
        assert all(shell(n, e) == histogram[e] for e in range(3*n+1))
    p = gibbs()
    entropy = -sum(z*log(z) for z in p)
    print("Gibbs at mean 1:", *(f"{z:.8f}" for z in p))
    print(" n  jam  product  routed  shell-TV  jam-TV  per-site KL budget (nats)")
    for m in (1, 2, 4, 8, 16, 32, 64):
        n = 3*m
        k = jam(m)
        if m >= 16:
            intersection_test(m)
        total = shell(n, n)
        routed = total.bit_length()-1
        assert 2**routed <= total < 2**(routed+1) and routed >= 2*m
        marg = [shell(n-1, n-i) for i in range(4)]
        assert sum(marg) == total and sum(i*x for i, x in enumerate(marg)) == total
        tv = sum(abs(z/total-w) for z, w in zip(marg, p))/2
        t = (1-2.**(-k))/n
        jam_tv = sum(abs(z-w) for z, w in zip((2/3-t, t, t, 1/3-t), p))/2
        budget = entropy-routed*log(2)/n
        print(f"{n:3d} {k:4d} {2*m:8d} {routed:7d} {tv:9.6f} {jam_tv:7.5f} {budget:10.7f}")


if __name__ == "__main__":
    small_shell()
    triple_product()
    routed_test()
    local_bias()
    compare()
