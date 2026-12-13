"""Exact finite-record checks on a supplied 1+1 Minkowski diamond.

Run with Python 3.10+ and the standard library. No random draws, data files
or writes. The finite cells are external observations of ordinary points.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, log2


DEPTH = 6  # incoming bits per null coordinate of one event
N = 1 << DEPTH
M = N * N
P = G = 64  # explicit dimensions of the pointer and intermediate channel
RANK = min(P, G)


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def leading(bits):
    """Mask of the first 'bits' binary digits on one axis."""
    return N - (N >> bits)


def partition(mask):
    """Fine cell indices consistent with each possible register value."""
    groups = {}
    for i in range(N):
        groups.setdefault(i & mask, []).append(i)
    return groups


def endpoint_witnesses(indices):
    """Interior coordinates in units of 1/(4N), in actual cells of this label."""
    return 4 * min(indices) + 1, 4 * max(indices) + 3


def certified_signs(mask):
    """Exact counts for the sign of the second point minus the first point.

    A zero output means the sign cannot be certified. For interlaced cells,
    even a large number of separated pieces counts as one message.
    """
    sets = list(partition(mask).values())
    counts = Counter()
    for a, b in product(sets, repeat=2):
        sign = int(max(a) < min(b)) - int(max(b) < min(a))
        possible = {(v > u) - (v < u)
                    for u in endpoint_witnesses(a) for v in endpoint_witnesses(b)}
        check(possible == {sign} if sign else {-1, 1} <= possible,
              "each ambiguous answer needs witnesses for both strict signs")
        counts[sign] += len(a) * len(b)
    check(sum(counts.values()) == N**2, "all ordered pairs represented")
    return counts


def coverage(u_counts, v_counts):
    """Directed timelike, spacelike and unknown counts for independent points."""
    result = Counter()
    for i, j in product((-1, 0, 1), repeat=2):
        if not i or not j:
            answer = "unknown"
        elif i != j:
            answer = "spacelike"
        else:
            answer = "future" if i == 1 else "past"
        result[answer] += u_counts[i] * v_counts[j]
    check(result["future"] == result["past"], "time-reversal count")
    check(result["spacelike"] == 2 * result["future"], "null-coordinate product")
    check(sum(result.values()) == M * M, "all event pairs represented")
    return 1 - F(result["unknown"], M * M)


def decode(masks):
    """Basis readout, then guess a most probable *fine* label, uniform prior."""
    words = {}
    for i, j in product(range(N), repeat=2):
        word = i & masks[0], j & masks[1]
        words.setdefault(word, []).append((i, j))
    check(len(words) <= RANK, "orthogonal word code fits both stages")
    by_size = Counter(map(len, words.values()))
    correct = 0
    for alternatives in words.values():
        guess = alternatives[0]  # all members have equal conditional probability
        correct += sum(guess == label for label in alternatives)
    check(correct == len(words), "one exact fine guess per measured word")
    return F(correct, M), by_size


def check_readout_refinements():
    """Diagonal POVM controls with more outcomes than occupied dimensions."""
    # Split each basis effect into two effects of trace 1/3 and 2/3.
    traces = [F(1, 3), F(2, 3)] * RANK
    check(len(traces) > RANK and sum(traces) == RANK, "split basis POVM")
    lower = F(0)
    for t in traces:
        probability = t / RANK  # uniform basis words
        area = probability / t
        check(area == F(1, 8)**2, "splitting leaves each support unchanged")
        lower += probability * F(1, 8) / 2
    check(lower == F(1, 16), "trace-weighted bound unaffected by splitting")

    # Adding independent uniform readout noise to the six-bit basis
    # supplies a positive probability for every report given every word.
    noise = F(1, 10**6)
    for word in range(RANK):
        row = [(1 - noise) * (i == word) + noise / RANK for i in range(RANK)]
        check(min(row) > 0 and sum(row) == 1, "no zero-error support left")


def check_codebook():
    # The leading purity proxy here uses n_p = log2(P), n_g = log2(G).
    # This calibration is an extra assumption, independent of our decoder.
    floor = F(1, P) + F(1, G)
    check(floor == F(1, 32) and F(1, 32) / (F(1, 32) + floor) == F(1, 2),
          "half slope in the leading model")
    print(f"leading K_cap = {-log2(floor):g}, rank = {RANK}, fine cells = {M}")
    signs = {mask: certified_signs(mask) for mask in range(N)}
    print("bits   (u,v)    exact fine guess   certified   unresolved   selectors   optima")
    for budget in range(7):
        a, b = budget // 2, (budget + 1) // 2
        prefix = leading(a), leading(b)
        suffix = (1 << a) - 1, (1 << b) - 1
        q = (1 - F(1, 1 << a)) * (1 - F(1, 1 << b))
        scores = {(u, v): coverage(signs[u], signs[v])
                  for u, v in product(range(N), repeat=2)
                  if u.bit_count() + v.bit_count() == budget}
        check(len(scores) == comb(2 * DEPTH, budget), "all bit selectors")
        check(scores[prefix] == max(scores.values()) == q, "balanced prefix optimum")
        check(scores[suffix] == 0, "trailing digits give no strict certificate")
        fine_guess, loads = decode(prefix)
        check((fine_guess, loads) == decode(suffix), "identical code multiplicities")
        check(fine_guess == F(1 << budget, M) <= F(RANK, M), "dimension bound")
        check(min((1 - s)**2 for s in scores.values()) >= F(1, 4 << budget),
              "general lower bound on squared probability of abstention")
        check((q >= F(3, 4)) == (budget == 6), "declared coverage target")
        print(f"{budget:4}    ({a},{b}) {str(fine_guess):>15} {str(q):>13}"
              f" {str(1-q):>12} {len(scores):>11} {list(scores.values()).count(q):>8}")
        if budget in (5, 6):
            check({pair for pair, score in scores.items() if score == q}
                  == {prefix, prefix[::-1]}, "all best digit selectors identified")
            print(f"        trailing digits instead: certified = {scores[suffix]}")

    # For two possible first points in a half-size quadrant, count where
    # exactly one sign changes for the second point. The analytic proof
    # also applies to non-product encoders and non-grid first points.
    for du, dv in product(range(N // 2 + 1), repeat=2):
        cells = du * (N - dv) + dv * (N - du)
        check(cells >= N * max(du, dv), "one-strip disagreement bound")

    # At six bits the two records refer to the same point. Both project
    # from a joint refinement, but that refinement has 4096 distinct labels.
    high, low = leading(3), 7
    joined = {((i & high, j & high), (i & low, j & low))
              for i, j in product(range(N), repeat=2)}
    check(len(joined) == M > RANK, "no lossless joint label in one register")
    for (i, j), (s, t) in joined:
        check(((i | s) & high, (j | t) & high) == (i, j) and
              ((i | s) & low, (j | t) & low) == (s, t), "both projections")


def check_amplitudes():
    """Separate nonuniform preparation psi = sqrt(3) u on the same chart.

    Integrate quadratic polynomials exactly. The v integral contributes 1.
    No uniform-prior rank formula is applied to this preparation.
    """
    print("\naxis bins   L2 error squared   density L1   normalized TV upper bound")
    for level in range(DEPTH + 1):
        n = 1 << level
        h = F(1, n)
        total = approx_mass = squared_error = l1 = F(0)
        for i in range(n):
            a, b = i * h, (i + 1) * h
            c = (a + b) / 2
            total += b**3 - a**3
            approx_mass += 3 * c**2 * h
            squared_error += (b - c)**3 - (a - c)**3
            # Split the integral of |3u^2 - 3c^2| at c.
            l1 += 3*c*c*(c-a) - (c**3-a**3) + (b**3-c**3) - 3*c*c*(b-c)
            # Positive change dmu'=(1+u)^2 dmu. Simpson integration is exact
            # after cancellation of the half-density derivative factors.
            transformed = sum(w * 3 * (u / (1 + u))**2 * (1 + u)**2
                              for u, w in ((a, 1), (c, 4), (b, 1))) * h / 6
            check(transformed == b**3 - a**3, "change of reference measure")
        check(total == 1 and squared_error == h*h/4 == 1-approx_mass, "L2 error")
        check(l1 == 3*h/4, "L1 error")
        tv_bound = (l1 + 1 - approx_mass) / 2
        print(f"{n:9} {str(squared_error):>18} {str(l1):>12} {str(tv_bound):>27}")


if __name__ == "__main__":
    check_codebook()
    check_readout_refinements()
    check_amplitudes()
    print("All exact finite checks passed.")
