"""A29. Exact finite controls for DynamicFrames and an independent B25 cross-check."""
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import sys

if not __debug__ or not sys.flags.dont_write_bytecode:
    raise SystemExit("Use python -B with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verification.probes_b import blind_frame_composition_and_grokking_cost_probe as b25


def width(n):
    return (n - 1).bit_length()


def comp(g, f):
    return tuple(g[y] for y in f)


def transport(p, f):
    # Fill the whole output row by the commuting square, without inverting p.
    out = [None] * len(p)
    for x, y in enumerate(p):
        out[y] = p[f[x]]
    return tuple(out)


def signed(k):
    return [tuple(sum((((x >> j) & 1) << i) for i, j in enumerate(perm)) ^ mask
                  for x in range(1 << k))
            for perm in permutations(range(k)) for mask in range(1 << k)]


def advice(k):
    n = 1 << k
    group = signed(k)
    assert len(set(group)) == len(group) == n * factorial(k)
    # A reversible transposition of 0 and 1, fixing all other words.
    fresh = (1, 0) + tuple(range(2, n))
    complement = lambda p: tuple(y ^ (n-1) for y in p)
    def signature(p):
        return b"".join(bytes(transport(p, f)) for f in group)
    names = {p: signature(p) for p in group}
    extended = {(names[p], transport(p, fresh)) for p in group}
    assert all(names[p] == names[complement(p)] for p in group)
    assert len(set(names.values())) == len(group)//2
    assert len(extended) == len(group)
    translations = group[:n]
    assert len({tuple(transport(p, m) for m in translations) for p in group}) == factorial(k)
    print("K", k, "frame classes for translations, signed rules, plus transposition:",
          factorial(k), len(group)//2, len(extended),
          "| signed/extended frame bits", width(len(group)//2), width(len(extended)))
    # Preselected extensional examples. Row zero gives the output signs.
    probes = [0] + [sum(((j >> bit) & 1) << j for j in range(k)) for bit in range(width(k))]
    assert len({tuple(f[x] for x in probes) for f in group}) == len(group)
    assert all(len({tuple(f[x] for x in tests) for f in group}) < len(group)
               for tests in combinations(range(n), len(probes)-1))
    print("fixed examples", probes, "bits", k * len(probes), "index bits", width(len(group)))


def cross(k):
    import numpy as np
    rules, states = b25.all_frames(k), b25.all_states(k)
    lookup = {s: j for j, s in enumerate(states)}
    def matrix(r):
        perm, flips = r
        return tuple(lookup[tuple(s[i] ^ b for i, b in zip(perm, flips))] for s in states)
    square, direct = [], []
    moved = 0
    for p, f in product(rules, repeat=2):
        row = transport(matrix(p), matrix(f))
        square.append(row)
        direct.append(tuple(lookup[b25.conj(p, f, s)] for s in states))
        moved += sum(x != y for x, y in zip(row, matrix(f)))
    assert square == direct
    # Exhaust every combination of the two stages and the input, in blocks.
    a, b = np.asarray(square, dtype=np.uint8), np.asarray(direct, dtype=np.uint8)
    count = 0
    for start in range(0, len(a), 64):
        second = a[start:start+64, a]
        expected = b[start:start+64, b]
        assert np.array_equal(second, expected)
        count += second.size
    assert count == len(rules)**4 * len(states)
    if k == 2:
        assert moved * len(rules)**2 == 6144
    print("K", k, "paired compositions", count, "A changes under its frame", moved*len(a))


def dynamic():
    # All total functions on four states as two-bit output truth tables.
    fs = list(product(range(4), repeat=4))
    frames = signed(2)
    for p in frames:
        lifted = {f: transport(p, f) for f in fs}
        assert len(set(lifted.values())) == len(fs)
        for f, g in product(fs, repeat=2):
            assert lifted[comp(g, f)] == comp(lifted[g], lifted[f])
    # For two independently chosen frames the correct action of a later
    # change of bus coordinates h is a simultaneous left action on both.
    for p, q, h, f, g in product(frames, repeat=5):
        old = comp(transport(q, g), transport(p, f))
        new = comp(transport(comp(h, q), g), transport(comp(h, p), f))
        assert new == transport(h, old)
    # Same callback under a common frame used twice, including non-bijections.
    for f, p in product(fs, frames):
        assert transport(p, comp(f, f)) == comp(transport(p, f), transport(p, f))
    # A hidden read of the external frame can violate the wrapper contract.
    identity, flip = frames[:2]
    assert transport(identity, identity) == identity
    assert transport(flip, flip) != transport(flip, identity)
    print("4-state operations", len(fs), "same-frame compositions", 8*len(fs)**2,
          "independent-frame bus changes", len(frames)**5)


def raw(k, data, state):
    # Any finite bitstring. Split into (mode, a, b) with a,b K-bit literals.
    # Ignore an incomplete final instruction. No branch reads the frame.
    size = 2*k+1
    for start in range(0, len(data)-size+1, size):
        mode = data[start]
        a = int(data[start+1:start+1+k], 2)
        b = int(data[start+1+k:start+size], 2)
        if state == a:
            state = b
        elif mode == '1' and state == b:
            state = a
    return state


def closure():
    # Independent dynamic submissions. Search for a program realizing every
    # four-state transformation. Record one shortest program per behavior.
    k, n = 2, 4
    identity = tuple(range(n))
    def reachable(modes):
        instructions = [f"{mode}{a:02b}{b:02b}" for mode in modes
                        for a, b in product(range(n), repeat=2)]
        seen = {identity: ""}
        frontier = [identity]
        for f in frontier:
            for instr in instructions:
                out = tuple(raw(k, instr, y) for y in f)
                if out not in seen:
                    seen[out] = seen[f] + instr
                    frontier.append(out)
        return seen
    assert len(reachable("1")) == 24
    programs = reachable("01")
    assert set(programs) == set(product(range(n), repeat=n))
    frames = signed(k)
    for f, word in programs.items():
        for p in frames:
            for x in range(n):
                # Input is in the bus frame. Loader runs the original word locally.
                y = p[x]
                assert p[raw(k, word, p.index(y))] == p[f[x]]
                assert p[raw(k, word + "011", p.index(y))] == p[f[x]]
    # The collapsed frame pair first separates under ONE five-bit reversible word.
    flip = tuple(x ^ 3 for x in identity)
    assert all(transport(flip, f) == f for f in frames)
    new = tuple(raw(2, "10001", x) for x in identity)
    assert new == (1, 0, 2, 3)
    assert (new[0], transport(flip, new)[0]) == (1, 0)
    print("raw closure: permutations 24, all maps 256, longest shortest program",
          max(map(len, programs.values()))//5, "instructions")


def costs():
    overheads = (0, 8, 16, 32, 64, 128)
    assert [next(k for k in range(1, 20) if 3*k-1+c < 2**k+4)
            for c in overheads] == [1, 4, 5, 6, 7, 8]
    for k in (2, 3, 4):
        size = (1 << k) * factorial(k)
        cells = size * (1 << k)
        print("two editable tables", k, "bits", 2*k*cells, "cell probes", 2*cells)
    assert 1028 < 157*7  # ratio below 7 at K=10, control overhead 128


if __name__ == "__main__":
    for k in (2, 3, 4):
        advice(k)
    for k in (2, 3):
        cross(k)
    dynamic()
    closure()
    costs()
