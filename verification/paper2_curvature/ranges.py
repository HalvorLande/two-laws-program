"""Certified timing-only checks for ranges.md. Python 3.10+, standard library."""
from fractions import Fraction as F
from math import isqrt


N = 12
STEP = F(2, 1 << N)
ETA = F(1, 128)
BIN_ERROR = 5 * STEP / 3
UNIT = 1 << 56
SQRT2 = F(isqrt(2 * UNIT**2), UNIT)
SQRT2_HI = SQRT2 + F(1, UNIT)
assert SQRT2**2 <= 2 < SQRT2_HI**2


def cos_bounds(x):
    """Consecutive Taylor partial sums enclose cos(x) on [0,2]."""
    assert 0 <= x <= 2
    term = total = F(1)
    for j in range(1, 15):
        term *= -x*x / (2*j*(2*j-1))
        total += term
    return total - term, total


def side_bounds(r):
    """On the unit sphere cos(side) = cos(r)^2."""
    low, high = F(0), F(2)
    a, b = cos_bounds(r)
    assert a > 0
    for _ in range(52):
        mid = (low + high)/2
        c, d = cos_bounds(mid)
        if c > b*b:
            low = mid
        elif d < a*a:
            high = mid
        else:
            raise ArithmeticError("increase Taylor precision")
    return low, high


def bins(length, dispersion):
    """Enclose both exact readings within single quantizer cells."""
    lo, hi = length
    out = []
    for ratio in (1, 2):
        shift = dispersion / ratio**2
        k = (lo + shift) // STEP
        assert 0 <= k < 1 << N and k == (hi + shift) // STEP
        out.append(k)
    return tuple(out)


def interval(words, eta=ETA):
    a, b = words
    lo = (4*b - a - 1)*STEP/3
    hi = (4*b - a + 4)*STEP/3
    assert hi - lo == BIN_ERROR
    return max(0, lo - eta), hi


def reject(edges):
    """First four links are sides. The last two are diagonals."""
    assert len(edges) == 6
    return sum(lo**2 for lo, _ in edges[4:]) > sum(hi**2 for _, hi in edges[:4])


def ring(r, expected):
    s0, s1 = side_bounds(r)
    d = 2*r
    assert d < 2*s0  # strict triangle inequality for all four triples
    g0, g1 = d - SQRT2_HI*s1, d - SQRT2*s0
    t0, t1 = g0/(1+SQRT2_HI), g1/(1+SQRT2)
    assert 0 < g0 <= g1
    assert (g1 <= ETA or g0 > ETA) and (t1 <= ETA or t0 > ETA)

    # Independent dispersion coefficients at all six links. Put the nuisance
    # achromatic delay on the sides only, unfavorable for the curved model.
    b = [F(i, 63) for i in range(1, 7)]
    worst = [(s0+ETA, s1+ETA)]*4 + [(d, d)]*2
    records = [bins(x, y) for x, y in zip(worst, b)]
    result = reject([interval(pair) for pair in records])
    if g1 <= ETA:
        # Clean sphere vs flat square of side s, delayed diagonal g.
        flat = (SQRT2*s0+g0, SQRT2_HI*s1+g1)
        for coeff in b[4:]:
            assert bins(flat, coeff) == bins((d, d), coeff)
        regime = "clean mimic"
    elif t1 <= ETA:
        # Delayed sphere vs flat square of side s+t, delayed diagonal t.
        flat = (SQRT2*(s0+t0)+t0, SQRT2_HI*(s1+t1)+t1)
        for coeff in b[4:]:
            assert bins(flat, coeff) == bins((d, d), coeff)
        ambiguous = [(s0+t0, s1+t1)]*4 + [(d, d)]*2
        assert not reject([interval(bins(x, y)) for x, y in zip(ambiguous, b)])
        regime = "delayed overlap"
    else:
        assert t0 > ETA + BIN_ERROR and result
        regime = "robust rejection"
    assert regime == expected
    print(f"r={str(r):>3}  gap={float(g0):.8f}  {regime}")


def flat_control():
    # Real flat square. A single frequency with unmodelled dispersion
    # rejects it incorrectly. Paired frequency records admit the square.
    side = F(1, 2)
    diag = (SQRT2*side, SQRT2_HI*side)
    reports = [bins((side, side), F(0))]*4 + [bins(diag, F(1, 16))]*2
    raw = [(max(0, i*STEP-ETA), (i+1)*STEP) for i, _ in reports]
    assert reject(raw) and not reject([interval(pair) for pair in reports])
    print("Flat control: one-band false rejection removed by paired readout.")


if __name__ == "__main__":
    print(f"{12*N} bits per square, eta={ETA}, corrected width={BIN_ERROR}")
    ring(F(1, 4), "clean mimic")
    ring(F(3, 8), "delayed overlap")
    ring(F(1, 2), "robust rejection")
    flat_control()
