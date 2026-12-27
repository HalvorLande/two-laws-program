"""Sprint 23, turn 1 (Opus). P3: a whole small world without any dice. One way to be at the start, one rule for all moments and all patches, nothing lost.

A patch is (x, k): its size x in bits, and which of its 2^x ways it is, k. A world is a tree of patches. One step, the same for every patch and at every moment:
  swap   k = ..11 at size x  <->  k = ..000 at size x+1     (a quarter of the ways go up, an eighth go down)
  stir   k -> a one-to-one map of the ways of that size
  part   if k has a certain pattern (share 1/C of all ways): a second patch of the same size comes forth, in a way set by k
Size is the only thing two patches keep in common. When a patch reaches the size X, it goes over into the last room. X is put in by hand.
Growth per crossing (the mean time to part, C steps): n = C ln2 / 8 natural units.

Part 1  Nothing is lost: the rule can be run back from any later world to the start.
Part 2  From one way to be: is growth as by chance?
Part 3  Ends: how far apart do two patches end that parted long ago?   Row *spots*: 2/n per crossing.
Part 4  Too few units per crossing, and the first growth never ends: 'patches per crossing' x <e^(-change/2)> = 1.
Part 5  After the end: does order show place by place?

Run:  python -B -X utf8 -W error s23_t001_first_room_world.py [seed]
"""
import random
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
dice = random.Random(SEED)                                                                  # picks the rule. The world itself has no dice
results = []
LN2 = np.log(2)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


class Rule:
    def __init__(self, share):
        """share: how many of 1024 patterns make a patch part. C = 2048/share."""
        self.A, self.B, self.A2, self.B2 = (dice.getrandbits(64) | 1 for _ in range(4))
        self.share, self.C = share, 2048 / share

    def swap(self, x, k):
        if x > 2:
            if k & 3 == 3:
                return x + 1, (k >> 2) << 3
            if k & 7 == 0:
                return x - 1, ((k >> 3) << 2) | 3
            return x, k
        return {(0, 0): (1, 0), (1, 0): (0, 0), (1, 1): (2, 0), (2, 0): (1, 1), (2, 3): (3, 0)}.get((x, k), (x, k))

    def stir(self, x, k, a, b):
        k = (k * a + b) & ((1 << x) - 1)
        return k ^ (k >> (x // 2 + 1))

    def unstir(self, x, k, a, b):
        s, y = x // 2 + 1, k
        for _ in range(2):                                                                   # s > x/2, so once is enough and twice does no harm
            y = k ^ (y >> s)
        return ((y - b) * pow(a, -1, 1 << x)) & ((1 << x) - 1) if x else 0

    def parts(self, x, k):
        return x > 12 and k & 3 in (1, 2) and (k >> 3) & 1023 < self.share

    def forth(self, x, k):
        x, k = self.swap(x, k)
        return x, self.stir(x, k, self.A, self.B)

    def back(self, x, k):
        return self.swap(x, self.unstir(x, k, self.A, self.B))

    def twin(self, x, k):
        return x, self.stir(x, k ^ (k >> 1), self.A2, self.B2)

    def line(self, x, k, t, X, born):
        """Follow one patch until it has the size X. Every patch that comes forth on the way is put into `born`."""
        A, B, share, parts = self.A, self.B, self.share, 0
        mask, s = (1 << x) - 1, x // 2 + 1
        while x < X:
            low = k & 3
            if low == 3 or k & 7 == 0 or x < 3:
                x, k = self.swap(x, k)
                mask, s = (1 << x) - 1, x // 2 + 1
            elif low and (k >> 3) & 1023 < share and x > 12:
                born.append((*self.twin(x, k), t + 1))
            k = (k * A + B) & mask
            k ^= k >> s
            t += 1
        return t, k


def begin(share, to=20, limit=4000):
    """A rule under which the one way to be at the start gets as far as the size `to`. Returns it, how long that took, and how many rules went round in a small circle instead."""
    lost = 0
    while True:
        rule = Rule(share)
        x = k = t = 0
        while x < to and t < limit:
            x, k = rule.forth(x, k)
            t += 1
            if (x, k) == (0, 0):
                break
        if x >= to:
            return rule, t, lost
        lost += 1


# ---------------------------------------------------------------- 1
print("--- 1. Nothing is lost")
rule, _, _ = begin(128)
image = {rule.forth(x, k) for x in range(9) for k in range(1 << x)}
check("On all 511 ways up to size 8 the rule for one patch takes different ways to different ways, and it can be run back", len(image) == 511 and all(rule.back(*rule.forth(x, k)) == (x, k) for x in range(12) for k in range(1 << x)), f"{len(image)} images")
world, past = {"": (0, 0)}, []
for t in range(420):
    past.append(world)
    new = {}
    for a, (x, k) in world.items():
        if rule.parts(x, k):
            new[a + "0"], new[a + "1"] = rule.forth(x, k), rule.twin(x, k)
        else:
            new[a] = rule.forth(x, k)
    world = new
    if len(world) > 1500:
        break
steps, most = len(past), len(world)
right = True
while past:
    old = {}
    for a, w in world.items():
        before = rule.back(*w)
        if a.endswith("0") and rule.parts(*before):
            right &= world.get(a[:-1] + "1") == rule.twin(*before)
            old[a[:-1]] = before
    for a, w in world.items():
        if a[:-1] not in old or not a:
            old[a] = rule.back(*w)
    world = old
    right &= world == past.pop()
check("The whole world, too: from its last moment back to the one way to be at the start, every world in between comes out right", right and world == {"": (0, 0)}, f"{steps} steps, up to {most} patches")

# ---------------------------------------------------------------- 2
print("--- 2. Growth without dice")
lost = [begin(16)[2] for _ in range(60)]
check("Some rules never get away: the start goes round in a small circle. That is part (4) of row *pasts*, and it is where few ways make chance fail", 0 < sum(lost) < 200, f"{sum(lost)} of {sum(lost) + 60} rules")
rule, _, _ = begin(16)
x = k = 0
while x < 20:
    x, k = rule.forth(x, k)
track = [x]
for _ in range(400000):
    x, k = rule.forth(x, k)
    track.append(x)
    if x > 1200:
        break
jump = np.diff(track)
T = len(jump)
up, down = (jump == 1).mean(), (jump == -1).mean()
err = (.25 / T) ** .5
check("One patch, followed for long: up in 1/4 of the steps and down in 1/8, as the counting says. So <e^(-change)> = 1", abs(up - .25) < 5 * err and abs(down - .125) < 5 * err and abs(1 - up - down + up / 2 + 2 * down - 1) < 8 * err, f"{T} steps: {up:.4f}, {down:.4f}, <e^(-change)> = {1 - up / 2 + down:.4f}")
wide = [(np.array(track[s:]) - np.array(track[:-s])) for s in (1, 10, 50)]
check("No step hangs on an earlier one, as far as this shows: the squared spread grows like the number of steps", all(abs(w.var() / (s * wide[0].var()) - 1) < 12 * (2 * s / T) ** .5 + .01 for w, s in zip(wide, (1, 10, 50))), ", ".join(f"{s} steps: {w.var() / s:.4f}" for w, s in zip(wide, (1, 10, 50))))
print(f"      growth per step {jump.mean() * LN2:.4f}, half the squared spread {jump.var() * LN2 ** 2 / 2:.4f}. They differ by 4 % since a piece of ln 2 is not small")

# ---------------------------------------------------------------- 3
print("--- 3. The end")
MU, VAR = 1 / 8, 3 / 8 - 1 / 64                                                            # per step, in bits
found = []
for share, crossings in ((2, 6.8), (8, 7.4), (16, 7.4)):                                    # C = 1024, 256, 128
    n = 2048 / share * MU * LN2
    X = int(20 + crossings * n / LN2)
    pairs, patches = [], 0
    for _ in range(4):
        rule, _, _ = begin(share)
        lines, todo = [], [(0, 0, 0, None)]
        while todo and len(lines) < 2500:
            x, k, t, parent = todo.pop()
            born = []
            t_end, _ = rule.line(x, k, t, X, born)
            if parent is not None:
                pairs.append((X - x, t_end - lines[parent]))
            lines.append(t_end)
            todo += [(*b, len(lines) - 1) for b in born]
        patches += len(lines)
    L, gap = np.array(pairs, float).T
    each = gap ** 2 / 2 / rule.C ** 2                                                       # squared error of one patch, in crossings
    since = L * LN2 / n                                                                       # crossings from parting to the end
    exact = VAR / MU ** 2 / rule.C                                                            # what the walk gives per crossing, against 2/n for small pieces
    far = since > 2
    found.append((n, patches, *(each[w].sum() / since[w].sum() / (2 / n) for w in (since > 0, far, ~far)), exact / (2 / n)))
check("Two patches end apart by sqrt(2/n) crossings each, for each crossing since they parted. No dice were thrown", all(abs(f[2] / f[5] - 1) < .2 for f in found), "; ".join(f"n = {f[0]:.0f}, {f[1]} patches in 4 worlds: {f[2]:.2f} x 2/n" for f in found))
check("Early partings and late ones give the same per crossing", all(.6 < f[3] < 1.5 and .8 < f[4] < 1.25 for f in found), "; ".join(f"more than 2 crossings: {f[3]:.2f}, less: {f[4]:.2f}" for f in found))

# ---------------------------------------------------------------- 4
print("--- 4. Does it ever end?")


def living(share, X, limit, cap):
    """All patches step by step. How many are still growing at each moment."""
    rule, _, _ = begin(share)
    x = k = 0
    while x < 14:
        x, k = rule.forth(x, k)
    now, count, ended = [(x, k)], [], 0
    for _ in range(limit):
        new = []
        for x, k in now:
            if rule.parts(x, k):
                new.append(rule.twin(x, k))
            x, k = rule.forth(x, k)
            if x < X:
                new.append((x, k))
            else:
                ended += 1
        now = new
        count.append(len(now))
        if not now or len(now) > cap:
            break
    return np.array(count), ended


half = 1 - 1 / 4 - 1 / 8 + 2 ** -.5 / 4 + 2 ** .5 / 8
theta = np.linspace(0, 1, 1001)
curve = 1 - 3 / 8 + 2 ** -theta / 4 + 2 ** theta / 8
crit = 1 / (1 / half - 1)
check("The odds to be still below X fall like <e^(-change/2)>^steps, and 1/2 is the best power because up and down differ by e^change", abs(curve.min() - half) < 1e-9 and abs(theta[curve.argmin()] - .5) < 1e-9, f"{half:.5f} per step. For small pieces e^(-n/4) per crossing")
size = 400
walk = np.diag(np.full(size, 5 / 8)) + np.diag(np.full(size - 1, 32 ** -.5), -1) + np.diag(np.full(size - 1, 32 ** -.5), 1)    # weighed so that it is symmetric: root of 1/4 x 1/8
check("The largest eigenvalue of the walk that is stopped at X says the same", abs(np.linalg.eigvalsh(walk)[-1] - half) < 1e-4, f"{np.linalg.eigvalsh(walk)[-1]:.5f} for 400 sizes")
fast = [living(24, 30, 6000, 6000) for _ in range(6)]
slow = [living(96, 30, 6000, 6000) for _ in range(6)]
wild_ones = [(len(c), e) for c, e in slow if c[-1] > 6000]
check("Many units per crossing: the growing ends everywhere, for good. Few: in most worlds the patches that still grow become more and more, although patches end all the time", all(c[-1] == 0 for c, _ in fast) and len(wild_ones) >= 3 and sum(e for _, e in wild_ones) > 3000,
      f"n = {2048 / 24 * MU * LN2:.1f}: over in 6 of 6 worlds, after {max(len(c) for c, _ in fast)} steps at most; n = {2048 / 96 * MU * LN2:.1f}: more than 6000 still growing in {len(wild_ones)} of 6, after {sum(e for _, e in wild_ones)} have ended")
check("The border is n = 4 when a patch becomes e patches per crossing", abs(crit * MU * LN2 - 4) < .1, f"{crit * MU * LN2:.2f} here with pieces of ln 2, 4 for small ones. With three directions a patch becomes e^3 patches, and the border is n = 12")

# ---------------------------------------------------------------- 5
print("--- 5. After the end")
X, more, ways = 220, 220, []
while len(ways) < 300:                                                                       # one world with one start. A rule that makes too few patches to count over is passed by
    rule, _, _ = begin(8)
    todo, ways = [(0, 0, 0)], []
    while todo and len(ways) < 1500:
        born = []
        _, k = rule.line(*todo.pop(), X, born)
        ways.append(k)
        todo += born
N = len(ways)
wild = Rule(8)


def shows(rows):
    """Sum over places of ln 2 - openness, counted over the patches, less what chance alone would show with so few patches."""
    p = rows.mean(0).clip(1e-12, 1 - 1e-12)
    h = -p * np.log(p) - (1 - p) * np.log(1 - p)
    return (LN2 - h - np.where((p > 1e-9) & (p < 1 - 1e-9), 1 / 2 / len(rows), 0)).sum()


bits = lambda ks, width: np.array([[(k >> i) & 1 for i in range(width)] for k in ks], np.uint8)
row = np.concatenate([bits(ways, X), np.zeros((N, more), np.uint8)], axis=1)
mixed = []
for k in ways:
    for _ in range(12):
        k = wild.stir(X + more, k, wild.A, wild.B)
    mixed.append(k)
laid, stirred = shows(row), shows(bits(mixed, X + more))
check("Each patch goes over into a room with twice as many places. If the new places come in one by one, each settled, their order shows. If the act knows no places, none does. The whole is settled in both cases", laid > .97 * more * LN2 and stirred < .05 * more * LN2 and len(set(ways)) == N, f"{N} patches, {more} new places that can show {more * LN2:.0f}: {laid:.1f} against {stirred:.1f}")
gate = np.array([dice.sample(range(8), 8) for _ in range(40)])


def local(rows, layers):
    """Each layer: every three neighbours change by a fixed one-to-one map of their eight ways."""
    rows = rows.copy()
    w = rows.shape[1]
    for g in range(layers):
        at = np.arange(g % 3, w - 2, 3)
        code = rows[:, at] * 4 + rows[:, at + 1] * 2 + rows[:, at + 2]
        out = gate[(at + g) % 40, code]
        rows[:, at], rows[:, at + 1], rows[:, at + 2] = out >> 2, (out >> 1) & 1, out & 1
    return rows


between = np.zeros_like(row)
between[:, ::2], between[:, 1::2] = row[:, :X], row[:, X:]
table = {name: [shows(local(r, g)) / (more * LN2) for g in (0, 2, 6, 20)] for name, r in (("next to each other", between), ("in a block of their own", row))}
check("Then each place stirs with its neighbours. New places that lie between old ones lose their order in some layers. In a block of their own they keep it until the news from the border has come", table["next to each other"][3] < .05 and table["in a block of their own"][3] > .6,
      "; ".join(f"{k}: " + ", ".join(f"{v:.0%}" for v in vs) for k, vs in table.items()) + " after 0, 2, 6, 20 layers")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
