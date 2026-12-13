"""Check the radar protocol in radar.md. Python 3.10+, standard library only.

Coordinates occur in the fixture, the sensor simulator and the truth test.
The decoder receives six calibration words and four words per event (five
in the alternative where every raw timing is published).
All bounds, branch decisions and checks use integers or rational arithmetic.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

EDGES = tuple(combinations(range(4), 2))
UNIT = F(1)


def check(test, label):
    if not test:
        raise AssertionError(label)


def floor_root(x, bits):
    """Dyadic lower bound on sqrt(x), including for irrational ranges."""
    return F(isqrt((x.numerator << (2 * bits)) // x.denominator), 1 << bits)


@dataclass(frozen=True)
class Band:
    lo: F
    hi: F

    def __add__(self, y):
        return Band(self.lo + y.lo, self.hi + y.hi)

    def __sub__(self, y):
        return Band(self.lo - y.hi, self.hi - y.lo)

    def __mul__(self, y):
        ends = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Band(min(ends), max(ends))

    def divide(self, y):
        check(y.lo > 0, "positive pivot required")
        return self * Band(UNIT / y.hi, UNIT / y.lo)

    def square(self):
        a, b = self.lo**2, self.hi**2
        return Band(0 if self.lo <= 0 <= self.hi else min(a, b), max(a, b))

    def root(self, n):
        check(self.lo >= 0, "square root domain")
        step = F(1, 1 << (n + 4))
        lo, hi = (floor_root(t, n + 4) for t in (self.lo, self.hi))
        return Band(lo, hi if hi**2 == self.hi else hi + step)


ZERO, HALF = Band(0, 0), Band(F(1, 2), F(1, 2))


def child(bounds, k, right):
    """Nested overlapping intervals. Input/output here are normalized."""
    h = F(1, 1 << k)
    w = h * (1 + (1 - h) / 16)
    if right:
        return Band(bounds.hi - w, bounds.hi)
    return Band(bounds.lo, bounds.lo + w)


def encode(n, approximate):
    bounds, word = Band(F(0), UNIT), 0
    for k in range(1, n + 1):
        right = 2 * approximate(2*k + 5) >= bounds.lo + bounds.hi
        word = 2*word + int(right)
        bounds = child(bounds, k, right)
    return word


def decode(word, n, low=0, span=4):
    check(0 <= word < 1 << n, "word budget")
    bounds = Band(F(0), UNIT)
    for k in range(1, n + 1):
        bounds = child(bounds, k, (word >> (n-k)) & 1)
    return Band(low + span*bounds.lo, low + span*bounds.hi)


# Sensor simulator. The fixture supplies exact squared ranges to the timing
# model only. The local arithmetic operates on finite, truncated times.
def dist2(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


def survey(anchors, n, raw=False):
    def edge(d2):
        check(0 <= d2 < 4, "edge range")
        if raw:
            return int(floor_root(d2, n-1) * (1 << (n-1)))
        return encode(n, lambda m: floor_root(d2, m)**2 / 4)
    return tuple(edge(dist2(anchors[i], anchors[j])) for i, j in EDGES)


def sense(anchors, event, n, raw=False):
    t, x = event
    r2 = tuple(dist2(x, a) for a in anchors)
    check(max(r2) < 4 and 0 <= t < 1, "instrument range")
    # For these fixtures t is exactly on every guard grid. This simulates
    # station 0 truncating ONE timestamp t+r_0, without access to t or r_0.
    check((128*t).denominator == 1, "timestamp fixture")
    if raw:
        scale = 1 << (n-2)
        check((t*scale).denominator == 1, "raw timestamp fixture")
        stamp = int((t + floor_root(r2[0], n-2))*scale)
        return (stamp,) + tuple(int(floor_root(q, n-1)*2*scale) for q in r2)
    receipt = encode(n, lambda m: (t + floor_root(r2[0], m)) / 4)

    def difference(q):
        return encode(n, lambda m: (4 + floor_root(r2[0], m)**2
                                    - floor_root(q, m)**2) / 8)
    return (receipt,) + tuple(difference(q) for q in r2[1:])


# Public decoder. No clock other than station 0 contributes absolute times.
def raw_band(word, n, span):
    check(0 <= word < 1 << n, "raw word budget")
    step = F(span, 1 << n)
    return Band(word*step, (word+1)*step)


def calibrate(words, n, raw=False):
    def edge(w):
        return raw_band(w, n, 2).square() if raw else decode(w, n)
    d = dict(zip(EDGES, map(edge, words), strict=True))
    s = [d[0, j] for j in range(1, 4)]
    L = []
    for i in range(3):
        row = []
        for j in range(i):
            gij = HALF * (s[i] + s[j] - d[j+1, i+1])
            z = gij - sum((a*b for a, b in zip(row, L[j])), ZERO)
            row.append(z.divide(L[j][j]))
        pivot = s[i] - sum((a.square() for a in row), ZERO)
        if pivot.lo <= 0:
            return None
        row.append(pivot.root(n))
        if row[-1].lo <= 0:
            return None
        L.append(row)
    return s, L


def norm(vector, n):
    return sum((a.square() for a in vector), ZERO).root(n)


def locate(frame, words, n, raw=False):
    s, L = frame
    if raw:
        receipt = raw_band(words[0], n, 4)
        squares = [raw_band(w, n, 2).square() for w in words[1:]]
        differences = [squares[0] - a for a in squares[1:]]
    else:
        receipt = decode(words[0], n)
        differences = [decode(w, n, -4, 8) for w in words[1:]]
    q = []
    for i, delta in enumerate(differences):
        b = HALF * (s[i] + delta)
        z = b - sum((a*b for a, b in zip(L[i], q)), ZERO)
        q.append(z.divide(L[i][i]))
    return receipt - norm(q, n), q


def compare(first, second, n):
    t, x = first
    s, y = second
    dt = s - t
    r = norm((a-b for a, b in zip(y, x)), n)
    if dt.lo > r.hi:
        return "future"
    if -dt.hi > r.hi:
        return "past"
    if max(-dt.lo, dt.hi) < r.lo:
        return "spacelike"
    return "unknown"


def truth(first, second):
    t, x = first
    s, y = second
    gap = (s-t)**2 - dist2(x, y)
    if gap == 0:
        return "unknown"  # null or coincident
    if gap < 0:
        return "spacelike"
    return "future" if s > t else "past"


def relabel(x):
    a, b, c = x
    return (2-c, b-3, a+5)


def run():
    anchors = ((0, 0, 0), (1, 0, 0), (F(1, 4), 1, 0), (0, F(1, 4), 1))
    sites = list(product((F(1, 8), F(5, 8)), repeat=3))
    sites += [(F(i, 32), F(7*i % 32, 32), F(3*i % 32, 32))
              for i in range(1, 16, 2)]
    events = list(product((F(i, 8) for i in (0, 2, 4, 7)), sites))
    exact = [truth(x, y) for x, y in product(events, repeat=2)]
    print(f"{len(events)} events, {len(exact)} ordered pairs")
    print("Exact (unknown = null or coincident):", dict(Counter(exact)))
    prior, prior_n = (), 0
    old = ["unknown"] * len(exact)
    print("depth | calibration bits | bits/event | certified | unresolved")
    for n in (4, 6, 8, 10, 12, 14, 16):
        calibration = survey(anchors, n)
        reports = [sense(anchors, x, n) for x in events]
        check(len(calibration) == 6 and all(len(w) == 4 for w in reports),
              "number of words")
        stream = calibration + tuple(w for record in reports for w in record)
        check(all(0 <= word < 1 << n for word in stream), "payload length")
        if prior:
            check(tuple(w >> (n-prior_n) for w in stream) == prior,
                  "prefix retained")
        prior, prior_n = stream, n
        moved = tuple(map(relabel, anchors))
        check(survey(moved, n) == calibration, "survey under change of axes")
        check([sense(moved, (t, relabel(x)), n) for t, x in events] == reports,
              "event reports under change of axes")
        frame = calibrate(calibration, n)
        if frame is None:
            answers = ["unknown"] * len(exact)
        else:
            points = [locate(frame, w, n) for w in reports]
            answers = [compare(x, y, n) for x, y in product(points, repeat=2)]
        for a, b, c in zip(old, answers, exact):
            check(a == "unknown" or a == b, "earlier certificate lost")
            check(b == "unknown" or b == c, "false certificate")
        old = answers
        u = answers.count("unknown")
        print(f"{n:5} | {6*n:16} | {4*n:10} | {len(exact)-u:9} | {u:10}")
    check(answers == exact, "every strict pair resolved at final depth")

    raw_frame = calibrate(survey(anchors, n, raw=True), n, raw=True)
    raw_records = [sense(anchors, x, n, raw=True) for x in events]
    check(all(len(w) == 5 for w in raw_records), "raw timing count")
    raw_points = [locate(raw_frame, w, n, raw=True) for w in raw_records]
    raw_answers = [compare(x, y, n) for x, y in product(raw_points, repeat=2)]
    check(raw_answers == exact, "raw timing decoder at final depth")
    print(f"All five timings retained ({5*n} bits/event) at final depth: PASS")

    plane = tuple((i, j, F(1, 2)) for i, j in product((0, 1), repeat=2))
    x = F(1, 4), (F(1, 2), F(1, 2), F(1, 4))
    y = F(1, 2), x[1]
    mirror = F(1, 2), (F(1, 2), F(1, 2), F(3, 4))
    check(truth(x, y) == "future" and truth(x, mirror) == "spacelike",
          "opposite outcomes under reflection")
    check(sense(plane, y, n) == sense(plane, mirror, n), "mirror ambiguity")
    check(calibrate(survey(plane, n), n) is None, "degenerate survey")
    print("PASS: prefixes, rigid relabelling, strict certificates, mirror control")


if __name__ == "__main__":
    run()
