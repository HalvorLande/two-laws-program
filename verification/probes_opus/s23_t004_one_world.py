"""Sprint 23, turn 4 (Opus). P1 and P3: what is left of turn 1 after Astra's corrections W8 to W14.

Part 1  W12: one and the same world now meets all demands at once. No world is picked, no tree is cut short.
Part 2  W12: run back from its end to its start.
Part 3  W12: the border with the right count of children (a patch parts only when its size stays), and with few sizes.
Part 4  W8: the bound for slow stirring with the angle itself cut off.

Run:  python -B -X utf8 -W error s23_t004_one_world.py [seed]
"""
import random
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
dice = random.Random(1000 + SEED)                                                             # picks the rules. The worlds have no dice
results = []
LN2 = np.log(2)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


class Rule:
    """The rule of turn 1: a patch is (size x, way k). Swap sizes, stir, part. Share/2048 of all ways part."""

    def __init__(self, share):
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
        for _ in range(2):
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


def whole(share, X):
    """Every patch from the one start to the size X. None if the start goes round in a circle (a proof that it never leaves)."""
    rule, lines, todo = Rule(share), [], [(0, 0, 0, None, 0)]
    while todo:
        x, k, t, parent, born_at = todo.pop()
        me, first = len(lines), (x, k)
        lines.append(None)
        while x < X:
            if rule.parts(x, k):
                todo.append((*rule.twin(x, k), t + 1, me, X - x))
            x, k = rule.forth(x, k)
            t += 1
            if (x, k) == first and parent is None:
                return rule, None
        lines[me] = (t, k, parent, born_at)
    return rule, lines


# ---------------------------------------------------------------- 1
print("--- 1. One world, all demands")
MU, VAR, share = 1 / 8, 3 / 8 - 1 / 64, 16
C = 2048 / share
n = C * MU * LN2
X = int(20 + 6.5 * n / LN2)
worlds, circles = [], 0
while len(worlds) < 12:
    rule, lines = whole(share, X)
    if lines is None:
        circles += 1
    else:
        worlds.append((rule, lines))
count = [len(w) for _, w in worlds]
print(f"      n = {n:.1f} per crossing, end at size {X}. {circles} rules went round in a circle at the start. The next 12 are all shown, none left out")
check("In each of the 12 worlds the first growth ends everywhere, for good. Followed to the last patch, nothing cut short", all(all(l is not None for l in w) for _, w in worlds), f"patches: {sorted(count)}")


def scatter(lines):
    rows = np.array([(born, t - lines[parent][0]) for t, _, parent, born in lines if parent is not None], float)
    return (rows[:, 1] ** 2 / 2 / C ** 2).sum(), (rows[:, 0] * LN2 / n).sum(), len(rows)


def shows(ks, width):
    """Order in sight place by place, less what chance alone shows with so few patches."""
    rows = np.array([[(k >> i) & 1 for i in range(width)] for k in ks], float)
    p = rows.mean(0).clip(1e-12, 1 - 1e-12)
    h = -p * np.log(p) - (1 - p) * np.log(1 - p)
    return (LN2 - h - np.where((p > 1e-9) & (p < 1 - 1e-9), .5 / len(rows), 0)).sum()


rows = []
for rule, w in worlds:
    if len(w) < 200:
        continue
    a, b, m = scatter(w)
    ks = [l[1] for l in w]
    laid = shows(ks, 2 * X) / X / LN2                                                          # the last room: X old places and X new ones, laid out one by one
    mixed = []
    for k in ks:
        for _ in range(12):
            k = rule.stir(2 * X, k, rule.A2, rule.B2)
        mixed.append(k)
    rows.append((len(w), a / b / (2 / n), laid, shows(mixed, 2 * X) / X / LN2, len(set(ks)) == len(ks)))
total = sum(scatter(w)[0] for _, w in worlds if len(w) > 1) / sum(scatter(w)[1] for _, w in worlds if len(w) > 1) / (2 / n)
check("In the same worlds: ends are apart by 2/n per crossing. One world with few hundred patches scatters around it, all together agree", abs(total - 1) < .2 and all(.5 < r[1] < 1.6 for r in rows), f"all 12: {total:.2f} x 2/n; single worlds with 200 patches or more: " + ", ".join(f"{r[1]:.2f}" for r in rows))
check("In the same worlds: after the end the new places show their order if they are laid out one by one, and hide it if not", all(r[2] > .95 and r[3] < .1 for r in rows), f"{min(r[2] for r in rows):.0%} to {max(r[2] for r in rows):.0%} against {max(r[3] for r in rows):.0%} at most")

# ---------------------------------------------------------------- 2
print("--- 2. Back to the start")
rule, lines = min((w for w in worlds if len(w[1]) > 20), key=lambda w: len(w[1]))
last = max(l[0] for l in lines)
# A world at its end: for each patch its way k and how long ago it ended
here = {i: (X, lines[i][1]) for i in range(len(lines))}
alive, merged = set(range(len(lines))), 0
for t in range(last, 0, -1):
    before = {i: rule.back(*here[i]) if lines[i][0] >= t else here[i] for i in alive}
    for i in sorted(alive, reverse=True):
        q = lines[i][2]
        if q in alive and lines[q][0] >= t and rule.parts(*before[q]) and rule.twin(*before[q]) == here[i]:
            alive.discard(i)
            merged += 1
    here = {i: before[i] for i in alive}
check("Run back step by step from the last moment, all patches at once: each twin goes back into the patch it came from, and one patch in its one way is left", alive == {0} and here[0] == (0, 0) and merged == len(lines) - 1, f"{len(lines)} patches, {last} steps. The age of an ended patch is a clock of the last room, without an upper bound")

# ---------------------------------------------------------------- 3
print("--- 3. The border")
h = 5 / 8 + 2 * (1 / 32) ** .5
right_C, old_C = 1 / (1 - h), 1 / (1 / h - 1)
check("A patch parts only while its size stays, so the count of patches goes with h + 1/C and not with h(1 + 1/C). The border moves a little", abs(right_C * MU * LN2 - 4.04) < .01 and abs(old_C * MU * LN2 - 3.95) < .01, f"n = {right_C * MU * LN2:.3f} instead of {old_C * MU * LN2:.3f}, for new random ways at each step and endlessly many sizes")
border = {}
for sizes in (16, 40, 120, 400):
    M = np.diag(np.full(sizes, 5 / 8)) + np.diag(np.full(sizes - 1, 32 ** -.5), 1) + np.diag(np.full(sizes - 1, 32 ** -.5), -1)
    border[sizes] = MU * LN2 / (1 - np.linalg.eigvalsh(M)[-1])
check("With few sizes below the end the border lies lower", list(border.values()) == sorted(border.values()) and border[16] < 3.3 and abs(border[400] - 4.04) < .02, ", ".join(f"{k} sizes: {v:.2f}" for k, v in border.items()) + ". All this is for the mean. That one world goes on forever does not follow")

# ---------------------------------------------------------------- 4
print("--- 4. Slow stirring")
Z, X2 = np.diag([1., -1.]), np.array([[0, 1.], [1, 0]])
entropy = lambda p: float(-(p[p > 1e-15] * np.log(p[p > 1e-15])).sum())


def bound(a, q=2):
    a = min(a, np.arccos(q ** -.5))
    y = np.sin(a) ** 2
    return np.log(q) - (entropy(np.array([y, 1 - y])) + y * np.log(q - 1))


bell = np.array([1, 0, 0, 1]) / 2 ** .5
order = LN2 - entropy(np.linalg.eigvalsh(np.outer(bell, bell).reshape(2, 2, 2, 2).trace(axis1=1, axis2=3)))
wrong = LN2 - entropy(np.array([np.sin(np.pi) ** 2, np.cos(np.pi) ** 2]))
check("Astra's counterexample: a pair that shares all, and then waits until the angle is pi. Turn 1 as written asked for full order. With the angle cut off at 45 degrees the bound says nothing, as it must", wrong > .69 and order < 1e-12 and bound(np.pi) < 1e-12, f"order {order:.1e}, turn 1 {wrong:.2f}, now {bound(np.pi):.1e}")
rng = np.random.default_rng(SEED)
bad, near = 0, 9.
for _ in range(400):
    H = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    H = (H + H.conj().T) / 2
    t = rng.random() * 1.2
    e, u = np.linalg.eigh(H)
    half = (np.linalg.eigvalsh(H).max() - np.linalg.eigvalsh(H).min()) / 2                    # H acts on both places, and a shift of H does nothing
    v = u @ (np.exp(-1j * e * t) * u[0].conj())
    s = LN2 - entropy(np.linalg.eigvalsh(np.outer(v, v.conj()).reshape(2, 2, 2, 2).trace(axis1=1, axis2=3)).clip(0, 1))
    b = bound(half * t)
    bad += s < b - 1e-10
    near = min(near, s - b)
check("The corrected bound holds for 400 random pairs of places", bad == 0, f"closest approach {near:.4f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
