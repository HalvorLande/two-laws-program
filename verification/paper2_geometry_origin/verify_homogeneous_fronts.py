"""Integer controls for homogeneous_fronts.md (Python 3.10+, standard library)."""

from collections import deque
from fractions import Fraction as F
from itertools import product
from math import isqrt


def arc():
    """Finite certificates of admissible backgrounds for the slow validator."""
    count = 0
    for den in range(1, 8):
        for num in range(den + 1):
            p = F(num, den)
            period = den**2

            def cell(x, z):
                a = int((z+1)*p) - int(z*p)
                b = int((x+1)*p) - int(x*p)
                q = int((z+1)*p*p) - int(z*p*p)
                flux = []
                for h, dh, base in ((z, 1, int(p*z)), (int(p*z), a, int(p*p*z))):
                    # Add a divergence-free curl of the fractional part.
                    k = (x*p*h) % 1
                    u = base - p*h + (p*(x+1)*h) % 1 - k
                    v = dh*((x*p) % 1) - (p*x*(h+dh)) % 1 + k
                    assert all(w.denominator == 1 and abs(w) <= 2 for w in (u, v))
                    flux.append((int(u), int(v)))
                return a, b, q, flux

            table = {(x, z): cell(x, z) for x, z in product(range(period), repeat=2)}
            for (x, z), (a, b, q, flux) in table.items():
                up = table[x, (z+1) % period]
                right = table[(x+1) % period, z]
                assert up[1] == b and (right[0], right[2]) == (a, q)
                for j, source in enumerate((a-b, q-a*b)):
                    assert up[3][j][0]-flux[j][0]+right[3][j][1]-flux[j][1] == source
                count += 1
            x = t = 0
            for z in range(1, period + 1):
                a, _, q, _ = table[x % period, z % period]
                x += a
                t += 1 + q
            assert (F(x, t), F(period, t)) == (p/(1+p*p), 1/(1+p*p))
            assert 2*p*x + (1-p*p)*period == t
    print("Validated flux tiles:", count)


def timer():
    """Ripple carries, and the pipelined comparison at the origin."""
    width = 11
    bits, carry = [0]*width, [0]*width
    targets = (100, 157, 259, 511, 512, 1023, 1892)
    pipelines = {v: [False]*width for v in targets}
    for t in range(1, 2**width):
        old = bits
        bits = [1-old[0]] + [old[j] ^ carry[j-1] for j in range(1, width)]
        carry = [old[0]] + [old[j] & carry[j-1] for j in range(1, width)]
        for j in range(width):
            assert bits[j] == (max(t-j, 0) >> j) & 1
        for v, prev in pipelines.items():
            now = [(bits[j] == ((v-2*j) >> j) & 1) and
                   (j == width-1 or prev[j+1]) for j in range(width)]
            if t >= 2*width:
                assert now[0] == (v == t)
            pipelines[v] = now
    print("Pipelined clock:", len(targets), "targets over", t, "ticks")


def fanout():
    """Reversible delay lines on a torus before the first wrap."""
    size = 23
    source = {(0, 0)}
    delays = (3, 2)
    lines = [[set() for _ in range(w)] for w in delays]

    def move(sites, axis, delta):
        return {((x+delta*(axis == 0)) % size, (y+delta*(axis == 1)) % size)
                for x, y in sites}

    for t in range(22):
        old = [row.copy() for row in lines]
        packet = source if t in (0, 7) else set()
        for i, row in enumerate(lines):
            packet = move(row.pop(), i, 1) ^ packet
            row.insert(0, packet)
        assert packet == {(x, y) for x, y in product(range(size), repeat=2)
                          if t-3*x-2*y in (0, 7)}
        back = [row.copy() for row in lines]
        for i in (1, 0):
            tap = back[0][0] if i else (source if t in (0, 7) else set())
            back[i].append(move(back[i].pop(0) ^ tap, i, -1))
        assert back == old
    print("Reversible routing: 22 forward/inverse steps")


def events(d, n, R):
    """One complete scale. n is a power of two. All calculations are integer."""
    M = (2*n)**(d+1)
    D, Q = M**3, 4*M**5
    assert R >= n*n*Q and R % n == 0
    stamps = [set() for _ in range(1+3*d)]
    tags = set()
    for i in range(n, 2*n):
        r = R*i//n
        for u in product(range(n+1), repeat=d):
            if max(u) != n:
                continue
            index = i
            for coord in u:
                index = index*2*n + coord
            tag = D*int(bin(index)[2:], 3)
            assert 0 <= tag < Q//4 and tag not in tags
            tags.add(tag)
            norm2 = sum(c*c for c in u)
            point = [Q*isqrt((r*c)**2//(Q*Q*norm2)) for c in u]
            t = 8*d*r + tag
            a0 = t-sum(point)
            row = [a0] + [a0-w*c for c in point for w in (1, 2, 4)]
            for stream, value in zip(stamps, row):
                assert value >= (8*d-d-4)*R and value % Q == tag
                assert value not in stream
                stream.add(value)
            assert (r-d*Q)**2 <= sum(x*x for x in point) <= r*r
    for stream in stamps:
        seq = sorted(stream)
        assert min(y-x for x, y in zip(seq, seq[1:])) >= D
    # Reconstruct every possible local coincidence, allowing mixed indices.
    # Drop the fourth gate here: even the first three within a scale suffice.
    for a0 in stamps[0]:
        for j in range(d):
            options = [a0-v for v in stamps[1+3*j]
                       if v <= a0 and 2*v-a0 in stamps[2+3*j]]
            assert len(options) == 1
            assert a0-4*options[0] in stamps[3+3*j]
    return len(tags)


def balls():
    """Explicit labelled induced edges, including the strict-boundary failure."""
    cases = 0
    for L in (6, 7, 8, 9, 10, 11):
        R = L//3
        for mask in range(8):
            shifts = [1] + [L**j for j in (1, 2, 3) if mask & (1 << (j-1))]
            origin = (0,)*len(shifts)
            coords = {0: origin}
            queue = deque([0])
            while queue:
                s = queue.popleft()
                v = coords[s]
                for j, h in enumerate(shifts):
                    for sign in (-1, 1):
                        point = list(v)
                        point[j] += sign
                        point = tuple(point)
                        w = (s + sign*h) % L**4
                        if sum(map(abs, point)) <= R:
                            if w not in coords:
                                coords[w] = point
                                queue.append(w)
                            assert coords[w] == point
            for s, v in coords.items():
                for j, h in enumerate(shifts):
                    for sign in (-1, 1):
                        w = (s + sign*h) % L**4
                        if w in coords:
                            assert all(b-a == sign*(i == j)
                                       for i, (a, b) in enumerate(zip(v, coords[w])))
            cases += 1
    # The highest shift alone winds after L uses. At L=2R+1,
    # opposite radius-R endpoints are distinct but become neighbours.
    for R in range(1, 10):
        L = 2*R + 1
        assert ((R+1)*L**3) % L**4 == (-R*L**3) % L**4
    print("Induced balls:", cases, "menus. Wrap controls: 9")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    arc()
    timer()
    fanout()
    for d, n in ((2, 2), (2, 4), (2, 8), (2, 16), (3, 2), (3, 4), (3, 8)):
        k = (5*(d+1)+3)*(n.bit_length()-1) + 5*(d+1)+2
        print("Pulse coincidences", d, n, events(d, n, 2**k))
    balls()
