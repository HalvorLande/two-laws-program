"""Sprint 6, turn 27. A cube lattice of fixed things (Gemini, turn 26), as a world that lacks only 0f.

Each thing is a spin that never moves. Neighbours along x, y and z act on each other by J S.S + K S_a S_a, where a is the way from the one to the other.
So facing some way is facing a way in space, and there are three dimensions. Two questions are left:
1. Are all ways in space alike when the lattice is large? *Not with Gemini's coupling:* a long wave along an edge costs more than one along a diagonal, by a share that does not shrink.
2. Can that be mended? *Yes, for long waves:* with neighbours across the faces as well, in the right proportion. Then the ways differ less and less, the longer the wave.
What this does not settle: whether such a long wave is itself a thing that moves.

Usage: python -B -X utf8 -W error s6_t027_fixed_things_in_three_dimensions.py
"""
import itertools
import sys

import numpy as np

results = []


def check(name, ok, note=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{note}]" if note else ""))


J, K = 1., .5
edges = [np.array(b) for b in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, b)) == 1]
faces = [np.array(b) for b in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, b)) == 2]


def cost(way, lean, length, bonds):
    """Cost per thing of a small wave, over (1 / length)^2. It runs along `way`, and the things lean along `lean`. Each bond has a weight, and acts by J and K."""
    q = 2 * np.pi / length * np.array(way) / np.linalg.norm(way)
    e = np.array(lean) / np.linalg.norm(lean)
    return sum(w * (1 - np.cos(q @ b)) * (J + K * (e @ b) ** 2 / (b @ b)) for w, group in bonds for b in group) * length ** 2


def spread(length, bonds):
    """How much the cost differs between ways in space, for waves that lean along their way, and for those that lean across it."""
    ways = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 2, 3), (0, 1, 3)]
    along = [cost(w, w, length, bonds) for w in ways]
    across = [cost(w, np.cross(w, o), length, bonds) for w in ways for o in ((0, 0, 1), (1, -1, 0), (2, 1, 5)) if np.linalg.norm(np.cross(w, o)) > 0]
    return max(np.ptp(v) / np.mean(v) for v in (along, across))


gemini = [(1., edges)]
first = [spread(n, gemini) for n in (10, 100, 1000)]
check("With neighbours along the edges only, ways in space differ, and that does not shrink with the size", min(first) > .2 and abs(first[2] - first[1]) < 1e-3, ", ".join(f"{x:.3f}" for x in first))
check("Exactly: (J + K) along an edge against (J + K/3) along a diagonal", abs(cost((1, 0, 0), (1, 0, 0), 1e3, gemini) / cost((1, 1, 1), (1, 1, 1), 1e3, gemini) - (J + K) / (J + K / 3)) < 1e-4)
share = 1.                                                                             # weight of a neighbour across a face, against one along an edge
mended = [(1., edges), (share, faces)]
second = [spread(n, mended) for n in (10, 100, 1000)]
check("With neighbours across the faces, just as strong, the difference falls with the square of the length", second[1] < 1e-2 * second[0] * 1.5 and second[2] < 1e-2 * second[1] * 1.5 and second[2] < 1e-4, ", ".join(f"{x:.1e}" for x in second))
off = [spread(1000, [(1., edges), (s, faces)]) for s in (.5, 2.)]
check("Only in that proportion", min(off) > .01, ", ".join(f"{x:.3f}" for x in off))
turns = [np.array(m) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3) for m in [np.diag(s)[list(p)]] if np.linalg.det(m) > 0]
points = np.random.default_rng(0).normal(size=(4000, 3))
points /= np.linalg.norm(points, axis=1)[:, None]
miss = min(np.degrees(np.arccos(np.max(points[1000:] @ np.array([t @ s for t in turns]).T, axis=1).min())) for s in points[:300])
check("Exact are only 24 turns. From the best start they miss some way by more than 25 degrees", len(turns) == 24 and miss > 25, f"{miss:.0f} degrees")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
