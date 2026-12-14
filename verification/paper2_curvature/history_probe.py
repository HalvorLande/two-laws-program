"""A finite equal-energy probe of recoverable records. Python 3.10+, stdlib.

The four levels 0..3 occur once each on a square. The word at commitment
is x XOR i at site i. Distinct squares can hold independent two-bit words.
A fair ticket per axis swaps both parallel edges or neither. After a batch
each isolated site must return its original level with zero error.

The sampled carriers are the active level, a protected four-state record
with its complementary level, and (in the control) a trit and its complement.
These have fixed energy budgets. A randomizer's spent ticket is outside the
probe unless explicitly retained. The calculated response is the Shannon
entropy derivative on this finite support, not a prediction for gravity.
"""

from collections import Counter, deque
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from operator import xor


LEVELS = range(4)
MODES = ("undo", "copy", "track")
WEIGHTS = (3, 1, 1, 3)          # p_t = (WEIGHTS + t*DIRECTION)/8
DIRECTION = (1, -1, -1, 1)     # full support for -3 < t < 1
EDGES = [(i, i ^ bit) for bit in (1, 2) for i in LEVELS if not i & bit]


def word(x):
    return tuple(x ^ i for i in LEVELS)


def swap(w, i, j):
    z = list(w)
    z[i], z[j] = z[j], z[i]
    return tuple(z)


def sweep(w, ticket):
    for bit in (1, 2):
        if ticket & bit:
            for i, j in EDGES:
                if i ^ j == bit:
                    w = swap(w, i, j)
    return w


def schedule():
    # Minimum edge swaps to restore the entire initial word.
    dist = {word(0): 0}
    queue = deque(dist)
    while queue:
        w = queue.popleft()
        for u, v in EDGES:
            z = swap(w, u, v)
            if z not in dist:
                dist[z] = dist[w]+1
                queue.append(z)
    assert len(dist) == 24
    assert [dist[word(s)] for s in LEVELS] == [0, 2, 2, 4]
    for length in range(1, 6):
        counts = Counter()
        for tickets in product(LEVELS, repeat=length):
            s = reduce(xor, tickets)
            counts[s] += 1
            for x in LEVELS:
                final = reduce(sweep, tickets, word(x))
                assert final == word(x ^ s) and sweep(final, s) == word(x)
        assert all(counts[s] == 4**(length-1) for s in LEVELS)
    print("A batch of t sweeps uses 2t random bits; 2 bits specify its net action.")
    print("Undo all four levels: mean 2 edge swaps, worst 4. Copy and track: 0.")


def visible(mode, x, s):
    """Active level and side record at a site whose original level was x."""
    y = x ^ s
    return {"undo": (x, s), "copy": (y, x), "track": (y, s)}[mode]


def read(mode, y, r):
    return {"undo": y, "copy": r, "track": y ^ r}[mode]


def local_rights():
    for mode in MODES:
        states = set()
        for x, s in product(LEVELS, repeat=2):
            active, memories = zip(*(visible(mode, x ^ i, s) for i in LEVELS))
            assert sum(active) + sum(r+(3-r) for r in memories) == 18
            assert tuple(read(mode, y, r) for y, r in zip(active, memories)) == word(x)
            states.add((active[0], memories[0]))
        assert len(states) == 16
    # Without restoring the active levels, each final local value is
    # compatible with four committed values. Four side states are necessary.
    for y in LEVELS:
        assert {x for x, s in product(LEVELS, repeat=2) if x ^ s == y} == set(LEVELS)
    print("All isolated reads exact. Square energy 6 + 4*3 = 18 in every mode.")


def response(view, factor, tickets=1, weights=WEIGHTS):
    """Prove dH/dt = -factor*ln(3)/4 without floating-point logarithms."""
    mass, slope = Counter(), Counter()
    for x, s, ticket in product(LEVELS, LEVELS, range(tickets)):
        z = view(x, s, ticket)
        mass[z] += weights[x]
        slope[z] += DIRECTION[x]
    den = 8*4*tickets
    assert sum(mass.values()) == den and sum(slope.values()) == 0
    # With masses m_i/den and tangents v_i/den, exp(-den*dH) = prod m_i^v_i.
    ratio = F(1)
    for z, m in mass.items():
        ratio *= F(m)**slope[z]
    power = F(factor)*den/4
    assert power.denominator == 1 and ratio == F(3)**int(power)
    return mass, slope


def best_read(view):
    """Bayes success of guessing x at t=0 from a specified tracker probe."""
    joint = Counter()
    for x, s in product(LEVELS, repeat=2):
        joint[view(x, s, 0), x] += WEIGHTS[x]
    outputs = {z for z, _ in joint}
    return F(sum(max(joint[z, x] for x in LEVELS) for z in outputs), 32)


def probes():
    print("Probe factors in units of -ln(3)/4: level, side, joint, decoded")
    for mode, factors in zip(MODES, ((1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 1, 1))):
        joint = lambda x, s, _: visible(mode, x, s)
        views = [lambda x, s, t: joint(x, s, t)[0],
                 lambda x, s, t: joint(x, s, t)[1],
                 joint, lambda x, s, t: read(mode, *joint(x, s, t))]
        for view, factor in zip(views, factors):
            response(view, factor)
            # Same preparation at the uniform reference has zero slope.
            response(view, 0, weights=(2, 2, 2, 2))
        for site in LEVELS:
            assert sum(WEIGHTS[x]*(x ^ site) for x in LEVELS) == 12
            assert sum(DIRECTION[x]*(x ^ site) for x in LEVELS) == 0
        print(f"  {mode:5} {factors}")

    # At the tracker, x is the XOR of the two two-bit symbols. Its bias
    # is carried entirely by the parity of all four bits.
    for size in range(4):
        for positions in combinations(range(4), size):
            def partial(x, s, _):
                w = 4*(x ^ s)+s
                return tuple((w >> i) & 1 for i in positions)
            p, v = response(partial, 0)
            assert len(p) == 2**size and len(set(p.values())) == 1
            assert not any(v.values())
    # Two one-bit address summaries give opposite rankings for Bayes
    # accuracy and entropy response. Neither discharges an exact right.
    coordinate = lambda x, s, _: (x ^ s, s & 1)
    parity = lambda x, s, _: (x ^ s, s.bit_count() % 2)
    response(coordinate, 0)
    response(parity, 1)
    assert best_read(lambda x, s, _: x ^ s) == F(3, 8)
    assert best_read(coordinate) == F(3, 4)
    assert best_read(parity) == F(1, 2)
    print("Track: all 15 strict bit subsets uniform. One address bit gives")
    print("  (Bayes success, slope factor): coordinate (3/4,0), parity (1/2,1).")

    # An independent flag discloses the tracker address on k out of 8
    # tickets. Keeping the flag makes the derivative exactly proportional.
    for k in range(9):
        response(lambda x, s, t: (x ^ s, s if t < k else None), F(k, 8), 8)
    print("Flagged address disclosure: factors k/8 for all k=0..8.")


def degeneracy():
    # Same three-level hardware in each case. A second cell carries 2-j.
    # Choose centered active labels, keeping both mean energies at one.
    labels = {1: (1,), 2: (0, 2), 3: (0, 1, 2)}
    for g, factor in (((2, 2, 2, 2), 1), (WEIGHTS, 0), ((1, 3, 3, 1), 2)):
        assert sum(g) == 8
        for x in LEVELS:
            assert sum(labels[g[x]]) == g[x]
        for mode in MODES:
            def installed(x, s, t):
                return (*visible(mode, x, s), labels[g[x]][t % g[x]])

            def extended(x, s, t):
                return (*installed(x, s, t), t // g[x])

            p, _ = response(installed, factor, 6)
            assert len(p) == 32
            assert (len(set(p.values())) == 1) == (factor == 0)
            # The missing quotient completes the six-ticket history.
            full, _ = response(extended, 1, 6)
            assert len(full) == 96
        print(f"Local multiplicities {g}: factor {factor}, with ticket quotient 1.")


if __name__ == "__main__":
    schedule()
    local_rights()
    probes()
    degeneracy()
