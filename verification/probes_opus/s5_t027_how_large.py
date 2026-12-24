"""Sprint 5, turns 27 and 29. Can (L) be had from the laws? No.

Part 1  Rooms that go over into each other without loss. For two parts that make up everything, the chance up and the chance down stand to each
        other as the ways of the two. For three rooms this need not hold pair by pair (Gemini, turn 28).
Part 2  IF there is always a larger room, every size is passed, and the share of time in rooms below any size goes to nothing.
Part 3  IF the list of built-in lengths has an end, the widest window grows with the room.
Part 4  Two lawful worlds without (L): a finite whole, and a tower of lengths that one number makes (Gemini, turn 28). So neither "if" follows.
Part 5  Numbers for our own room.

Run:  python -B -X utf8 -W error s5_t027_how_large.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Up and down")
off, seen = 0., 0
for _ in range(40):
    sizes = np.cumprod(rng.integers(2, 5, 4))                                     # four rooms, each a few times larger than the one before
    room = np.repeat(np.arange(4), sizes)
    n = len(room)
    edge = np.concatenate([[0], np.cumsum(sizes)])
    step = np.arange(n)
    for a in range(4):                                                            # stir each room
        step[edge[a]:edge[a + 1]] = rng.permutation(np.arange(edge[a], edge[a + 1]))
    for a in range(3):                                                            # and let some ways of neighbours change places
        k = int(rng.integers(1, sizes[a] + 1))
        x = rng.choice(np.arange(edge[a], edge[a + 1]), k, replace=False)
        y = rng.choice(np.arange(edge[a + 1], edge[a + 2]), k, replace=False)
        step[x], step[y] = step[y].copy(), step[x].copy()
    for a in range(3):
        out = np.sum((room <= a) & (room[step] > a))
        back = np.sum((room > a) & (room[step] <= a))
        off = max(off, abs(out - back))
        seen += out
check("Whatever the lossless step: as many ways go up out of the smaller rooms as come down into them", off == 0 and seen > 0, f"40 worlds, {seen} ways that go up")


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


worst = 0.
for _ in range(20):
    small, large = int(rng.integers(2, 8)), int(rng.integers(8, 40))
    U = turn(small + large)
    up = (abs(U[small:, :small]) ** 2).sum() / small
    down = (abs(U[:small, small:]) ** 2).sum() / large
    worst = max(worst, abs(up / down / (large / small) - 1))
check("In quantum theory, too: chance up / chance down = (ways of the larger) / (ways of the smaller), where all ways of a room are alike", worst < 1e-9, f"{worst:.0e}")

go = np.array([1, 3, 4, 0, 2, 5])                                                  # Gemini's three rooms, with one, two and three ways
where = np.array([0, 1, 1, 2, 2, 2])
odds = np.array([[np.mean(where[go[where == a]] == b) for b in range(3)] for a in range(3)])
check("Three rooms can go round: from the first to the second always, and never straight back. Below against above it still holds", odds[0, 1] == 1 and odds[1, 0] == 0 and abs(odds[0, 1:].sum() / (np.sum(where[go[where > 0]] == 0) / 5) - 5) < 1e-12)
ways = np.array([1, 2, 3]) / 6
check("And the share of time in a room goes with its ways, also when they go round", np.allclose(ways @ odds, ways))
least = max((odds[a, b] / min(1, ways[b] / ways[a])) for a in range(3) for b in range(3) if ways[b] < ways[a])
check("The bound of row shrink holds pair by pair, too", least <= 1 + 1e-12, f"at most {least:.2f} of what it allows")

print("--- 2. If there is always a larger room")


def chain(S, up):
    """Rooms in a row. Room n holds S[n]. The chance up is given, the chance down follows from part 1."""
    n = len(S)
    P = np.zeros((n, n))
    for a in range(n - 1):
        P[a, a + 1] = up[a]
        P[a + 1, a] = up[a] * np.exp(S[a] - S[a + 1])
    P[np.arange(n), np.arange(n)] = 1 - P.sum(1)
    return P


slowest, shares = 0., []
for _ in range(30):
    M = 14
    S = np.cumsum(rng.uniform(.3, 3, M))
    kind = int(rng.integers(3))
    up = [rng.uniform(.01, .4, M), .4 * np.exp(-S / 3), .3 / (1 + np.arange(M)) ** 2][kind]    # the chance up may get smaller and smaller
    P = chain(S, up)
    N = 7
    inside = P[:N, :N]                                                            # to stay among the first seven rooms
    slowest = max(slowest, abs(np.linalg.eigvals(inside)).max())
    for m in (8, 10, 12, 14):
        w, v = np.linalg.eig(chain(S[:m], up[:m]).T)
        rest = np.real(v[:, np.argmin(abs(w - 1))])
        rest /= rest.sum()
        shares.append((m, rest[:N].sum(), np.exp(S[:N]).sum() / np.exp(S[:m]).sum()))
check("The chance to stay below any size falls at every step by a fixed share. So every size is passed, however small the chance up", slowest < 1, f"slowest: x {slowest:.6f} per step")
check("The share of time in the first seven rooms is their share of all ways", max(abs(a - b) for _, a, b in shares) < 1e-6)
by = {m: np.mean([a for k, a, _ in shares if k == m]) for m in (8, 10, 12, 14)}
check("So it goes to nothing when there is always a larger room", by[14] < by[12] < by[10] < by[8] and by[14] < .02, ", ".join(f"{m} rooms: {x:.4f}" for m, x in by.items()))

print("--- 3. If the list of lengths has an end")


def window(lengths, top):
    """The widest window, as a power of ten, between 0 and `top`, with built-in lengths at the places given."""
    marks = np.sort(np.concatenate([[0, top], [x for x in lengths if 0 < x < top]]))
    return np.diff(marks).max()


least = {}
for top in (10, 30, 61, 200, 1000):
    k = 6
    lists = [rng.uniform(0, top, k) for _ in range(300)] + [np.arange(1, k + 1) * top / (k + 1)]
    least[top] = min(window(x, top) for x in lists)
check("With k built-in lengths between the shortest one and the room, there is a window of at least (room / shortest)^(1/(k+1)). It grows with the room", all(abs(x - top / 7) < 1e-9 for top, x in least.items()), "k = 6: " + ", ".join(f"10^{t}: 10^{x:.1f}" for t, x in least.items()))

print("--- 4. Two lawful worlds without (L)")
for name, ratio in (("ten", 10.), ("22.7, as for three atoms", 22.7)):
    inside = {top: int(top / np.log10(ratio)) + 1 for top in (10, 61, 200, 1000)}   # finitely many lengths fit into any room
    tower = [window(np.arange(0, 5000) * np.log10(ratio), top) for top in inside]
    check(f"One number makes a tower of lengths without an end, each larger by {name}. No room ever has a wider window than that", max(tower) <= np.log10(ratio) + 1e-9, "lengths that fit: " + ", ".join(f"10^{t}: {k}" for t, k in inside.items()))
kept = []
for _ in range(40):
    D = int(rng.choice([16, 64, 256]))
    share = abs(turn(D)[0]) ** 2                                                   # a pure start, seen in the ways that the step only turns
    kept.append(np.log(D * share.max()))                                          # the mean state over an endless time has these odds
check("A finite whole that lasts for ever still keeps a little order: how much there is of each kind of turning. So it obeys 0h", min(kept) > .5 and max(kept) < 4, f"{min(kept):.1f} to {max(kept):.1f}, out of up to {np.log(256):.1f}")
S = np.cumsum(np.full(7, np.log(4)))
P = chain(S, np.full(7, .2))
rest = np.linalg.matrix_power(P.T, 4000) @ np.eye(7)[0]
check("A finite whole with a largest room, of seven times two bits: it is there most of the time and never gets further", rest[-1] > .7 and abs(rest.sum() - 1) < 1e-9, f"{rest[-1]:.2f} of the time")

print("--- 5. Our own room")
eV = 11604.5                                                                       # kelvin
dark = 2.25e-3                                                                     # fourth root of the density of dark energy, in eV. From memory
warm = dark * (30 / (np.pi ** 2 * 2)) ** .25 * eV
check("If our own room went over into a much larger one, its dark energy would become light of about 29 K", 27 < warm < 31, f"{warm:.0f} K")
R, metre = 8.2e60, 1.616e-35
gap = np.log10(1.3e26 / 4e-6)
check("The widest window that we know lies between the lightest matter we know, a few thousandths of a millimetre, and the room: about 31 powers of ten. The bound with 25 lengths gives only 2", 30 < gap < 33 and 2 < np.log10(R) / 26 < 3, f"10^{gap:.0f} against 10^{np.log10(R) / 26:.1f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
