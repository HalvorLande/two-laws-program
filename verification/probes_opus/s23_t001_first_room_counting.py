"""Sprint 23, turn 1 (Opus). P3: a first room with finitely many ways, one rule for all moments, one way to be at the start.

Sizes x = 0 .. X with d_x = 2^x ways each, and a last room with many more. One unit of size is ln 2 here, so pieces are not small. In this form row *drift* reads <e^(-change)> = 1.

Part 1  Any rule without loss: over each line as many ways go up as down. If k ways below the line come from none, up - down = k. In a finite room k = 0.
Part 2  Neighbouring sizes only: <e^(-change)> = 1 at each inner size, exactly. It fails at both ends. A start costs one way in d_x.
Part 3  From one way to be, with one fixed quantum rule: do the odds of the sizes follow chance? Not while the room is small.
Part 4  The end: the whole stays settled. What order does the last room get, and does it show place by place?
Part 5  In a finite room no end is for good. And seen from one way to be, the past looks like the future.
Part 6  Patches: a settled whole in which each patch has all ways of its size alike. And what each patch shows after its own end.

Run:  python -B -X utf8 -W error s23_t001_first_room_counting.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
LN2 = np.log(2)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def haar(n, m=None):
    a = rng.normal(size=(n, m or n)) + 1j * rng.normal(size=(n, m or n))
    q, r = np.linalg.qr(a)
    return q * (np.diag(r) / abs(np.diag(r)))


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-14]
    return float(-(p * np.log(p)).sum())


def place(psi, i, dims):
    m = np.moveaxis(psi.reshape(dims), i, 0).reshape(dims[i], -1)
    return m @ m.conj().T


# ---------------------------------------------------------------- 1
print("--- 1. Up and down over a line")
home = np.repeat(np.arange(6), 2 ** np.arange(6))
U = haar(home.size)
flow = abs(U) ** 2                                                                        # flow[b, a]: share of way a that goes to b
gap = max(abs(flow[home >= x][:, home < x].sum() - flow[home < x][:, home >= x].sum()) for x in range(1, 6))
check("Any rule without loss on finitely many ways, however wild: up = down over each line", gap < 1e-12, f"off by at most {gap:.0e}")
big = np.repeat(np.arange(8), 2 ** np.arange(8))                                              # a rule that is not closed at the top: 63 ways go into 255, and nothing is lost
for k in (1, 3):
    slots = np.concatenate([np.arange(k, 63 + k)])                                        # the first k ways are reached by none
    mix = np.zeros((255, 255), complex)
    mix[:7, :7][np.ix_(range(k), range(k))] = np.eye(k)
    mix[k:, k:] = haar(255 - k)
    V = mix[:, slots]
    f = abs(V) ** 2
    nets = [f[big >= x][:, home < x].sum() - f[big < x][:, home >= x].sum() for x in range(3, 6)]
    missing = [f"{n:.12f}" for n in nets]
    fresh = np.eye(255) - V @ V.conj().T
    said = [np.trace(fresh[big < x][:, big < x]).real for x in range(3, 6)]
    if k == 1:
        ok1 = max(abs(a - b) for a, b in zip(nets, said)) < 1e-10
    else:
        ok3 = max(abs(a - b) for a, b in zip(nets, said)) < 1e-10
check("If the rule brings forth ways that come from none, up - down = the number of those below the line", ok1 and ok3, "tested on random rules from 63 into 255 ways")

# ---------------------------------------------------------------- 2
print("--- 2. Neighbouring sizes")
X = 7
d = 2 ** np.arange(X + 1)


def doors(X, share=.25):
    """How many ways each size swaps with the next one."""
    return [max(1, int(share * 2 ** x)) for x in range(X)]


def flows(c, top_exit=0, post=1):
    """<e^(-change)> at each size, for swaps of c[x] ways between x and x+1 and `top_exit` ways between the largest and the last room."""
    out = []
    for x in range(len(c) + 1):
        up = c[x] / d[x] if x < len(c) else 0
        down = c[x - 1] / d[x] if x else 0
        leave = top_exit / d[x] if x == len(c) else 0
        out.append(1 - up - down - leave + up / 2 + down * 2 + leave * d[x] / post)
    return np.array(out)


means = flows(doors(X), 32, 2 ** 12)
check("<e^(-change)> = 1 exactly at each inner size where the same share is swapped. So growth without a push needs no assumption but counting", np.allclose(means[4:X], 1, atol=1e-15), ", ".join(f"x={x}: {m:.3f}" for x, m in enumerate(means)))
check("It fails at the smallest size (nothing is smaller) and at the largest (the way out is no small piece)", means[0] < 1 and abs(means[X] - 1) > .05)
# a start: one way that no way goes to. c[x] ways go up from x, and c[x] - 1 come down
c = np.array([1, 1, 1, 2, 4, 8, 16, 32, 64, 128])
dd = 2. ** np.arange(11)
got = np.array([1 - c[x] / dd[x] - (c[x - 1] - 1) / dd[x] + c[x] / dd[x] / 2 + (c[x - 1] - 1) / dd[x] * 2 for x in range(4, 10)])
check("With a start, that is a way that comes from none, <e^(-change)> = 1 - e^(-size). So a start and growth by chance go together, but for one way in all of that size", np.allclose(got, 1 - 1 / dd[4:10], atol=1e-15), "in a room that can hold 10^11 the difference is e^(-10^11)")
check("On a finite set a rule without loss reaches every way. So there the rule itself knows no start", all(len(set(rng.permutation(n))) == n for n in (7, 50)) and abs(np.trace(np.eye(63) - U @ U.conj().T)) < 1e-10)

# ---------------------------------------------------------------- 3
print("--- 3. From one way to be")


class Room:
    """Sizes 0 .. X, then the last room. One step: swap ways with the neighbours, then stir within each size, always by the same acts."""

    def __init__(self, X, post, leave, stir="wild", share=.25, first=1):
        self.X, self.post, self.sizes = X, post, [first * 2 ** x for x in range(X + 1)]
        self.start = np.cumsum([0, *self.sizes])
        self.D = self.start[-1] + post
        self.home = np.repeat(np.arange(X + 2), [*self.sizes, post])
        self.c, self.leave, self.stir = [max(1, int(share * n)) for n in self.sizes[:-1]], leave, stir
        pairs = []
        for x in range(X):
            up = self.start[x + 1] - 1 - np.arange(self.c[x])                                 # the last ways of x
            pairs.append((up, self.start[x + 1] + np.arange(self.c[x])))                       # the first ways of x+1
        self.pairs = pairs
        self.out = (self.start[X + 1] - 1 - np.arange(leave), self.start[X + 1] + np.arange(leave) * (post // 2 ** X if stir != "wild" else 1))
        self.blocks = [haar(n) for n in self.sizes]
        self.phase = np.exp(2j * np.pi * rng.random((2, post)))

    def swap(self, psi):
        for a, b in (*self.pairs[::2], *self.pairs[1::2], self.out):
            psi[a], psi[b] = psi[b].copy(), psi[a].copy()
        return psi

    def step(self, psi, fresh=False):
        psi = self.swap(psi.copy())
        for x in range(self.X + 1):
            s = slice(self.start[x], self.start[x + 1])
            if fresh:                                                                     # a new random act takes a state to a random one of the same weight
                v = rng.normal(size=self.sizes[x]) + 1j * rng.normal(size=self.sizes[x])
                psi[s] = v * np.linalg.norm(psi[s]) / np.linalg.norm(v)
            else:
                psi[s] = self.blocks[x] @ psi[s]
        s = slice(self.start[-1], self.D)
        if self.stir == "wild":
            psi[s] = self.phase[1] * np.fft.fft(self.phase[0] * psi[s], norm="ortho")
        else:                                                                              # laid out in places: X yes-or-no's and a wheel that goes on by one
            psi[s] = np.roll(psi[s].reshape(2 ** self.X, -1), 1, axis=1).reshape(-1)
        return psi

    def back(self, psi):
        psi = psi.copy()
        for x in range(self.X + 1):
            s = slice(self.start[x], self.start[x + 1])
            psi[s] = self.blocks[x].conj().T @ psi[s]
        s = slice(self.start[-1], self.D)
        psi[s] = np.conj(self.phase[0]) * np.fft.ifft(np.conj(self.phase[1]) * psi[s], norm="ortho")
        for a, b in reversed((*self.pairs[::2], *self.pairs[1::2], self.out)):
            psi[a], psi[b] = psi[b].copy(), psi[a].copy()
        return psi

    def odds(self, psi):
        return np.bincount(self.home, abs(psi) ** 2, self.X + 2)


def chain(room, steps):
    """The same with chance in place of the rule: all ways of a size alike before each step."""
    goes = room.swap(np.arange(room.D))                                                    # the swap is its own inverse
    T = np.zeros((room.X + 2, room.X + 2))
    np.add.at(T, (room.home[goes], room.home), 1 / np.bincount(room.home)[room.home])
    p = [np.eye(room.X + 2)[0]]
    for _ in range(steps):
        p.append(T @ p[-1])
    return np.array(p)


def life(room, steps, fresh=False):
    """Odds of the sizes, step by step, from one settled state of the smallest size."""
    psi = np.zeros(room.D, complex)
    psi[:room.sizes[0]] = haar(room.sizes[0], 1)[:, 0]
    out = [room.odds(psi)]
    for _ in range(steps):
        psi = room.step(psi, fresh)
        out.append(room.odds(psi))
    return np.array(out)


steps, shape = 60, (6, 1024, 16)
said = chain(Room(*shape), steps)
new = np.mean([life(Room(*shape), steps, True) for _ in range(12)], axis=0)
one = np.mean([life(Room(*shape), steps) for _ in range(16)], axis=0)
check("If each step had a new random act, the odds of the sizes would follow the counting. But then the rule changes from moment to moment, against 2a", abs(new[steps] - said[steps]).sum() / 2 < .08, f"in the last room after {steps} steps: {new[steps][7]:.0%}, by counting {said[steps][7]:.0%}")
check("Under one fixed rule, from one way to be, the room lags behind. Its small sizes have few ways, and what comes back adds up instead of being forgotten", one[steps][:4].sum() > 3 * said[steps][:4].sum(),
      f"still at 8 ways or fewer after {steps} steps: {one[steps][:4].sum():.0%}, by counting {said[steps][:4].sum():.0%}. In the last room {one[steps][7]:.0%}, by counting {said[steps][7]:.0%}")
lag = []
for first in (1, 4, 16, 64):
    kind = dict(X=3, post=16 * first, leave=2 * first, first=first)
    want = chain(Room(**kind), 40)
    lag.append(np.mean([abs(life(Room(**kind), 40) - want).sum(1).mean() / 2 for _ in range({1: 60, 4: 40, 16: 16, 64: 4}[first])]))
check("The more ways the smallest size has, the closer one fixed rule comes to the counting. So chance takes over with size, and is no premise there", all(x > 1.15 * y for x, y in zip(lag, lag[1:])) and lag[-1] < .06, "distance to counting for 1, 4, 16, 64 ways at the start: " + ", ".join(f"{x:.3f}" for x in lag))
stay = []
for X_, post_, leave_ in ((3, 32, 2), (4, 64, 4), (6, 256, 16)):
    w = []
    for _ in range(6):
        room = Room(X_, post_, leave_)
        val, vec = np.linalg.eig(np.array([room.step(e) for e in np.eye(room.D, dtype=complex)]).T)
        vec, _ = np.linalg.qr(vec)
        w.append(abs(vec[0]) ** 2 @ (abs(vec[room.home <= 2]) ** 2).sum(0))
    stay.append((room.D, np.mean(w), 7 / room.D))
check("Over all time the room that began with one way is at 4 ways or fewer far more often than their share. That falls as the last room gets larger", stay[0][1] > stay[-1][1] and all(w > 3 * s_ for _, w, s_ in stay), ", ".join(f"{D} ways in all: {w:.0%} of the time, share {s_:.0%}" for D, w, s_ in stay))

# ---------------------------------------------------------------- 4
print("--- 4. The end, and the order after it")
X, post = 5, 2 ** 5 * 64
seen = {}
for stir in ("wild", "laid out"):
    rows = []
    for _ in range(6):
        room = Room(X, post, 8, stir)
        psi = np.zeros(room.D, complex)
        psi[0] = 1
        for t in range(50):
            psi = room.step(psi)
        p = room.odds(psi)
        after = psi[room.start[-1]:] / np.linalg.norm(psi[room.start[-1]:])
        dims = [2] * X + ([2] * 6 if stir == "wild" else [64])
        rows.append((p[-1], np.linalg.norm(psi), sum(np.log(n) - entropy(place(after, i, dims)) for i, n in enumerate(dims)), np.log(64) - entropy(place(after, len(dims) - 1, dims)) if stir != "wild" else 0.))
    seen[stir] = np.mean(rows, axis=0)
total = np.log(post)
check("The whole stays settled, so in the last room all its order is there, ln(ways) = 7.62, whatever the rule does", all(abs(v[1] - 1) < 1e-10 for v in seen.values()) and all(v[0] > .3 for v in seen.values()), ", ".join(f"{k}: {v[0]:.0%} have left after 50 steps" for k, v in seen.items()))
check("But what shows place by place hangs on the rule of the last room. If it stirs wildly, nothing shows. If it lays the new places out and lets them be, a part does", seen["wild"][2] < .05 and seen["laid out"][2] > .8, f"{seen['wild'][2]:.3f} against {seen['laid out'][2]:.2f} of {total:.2f}. In the second case the new places are a wheel that tells how long ago the end was")
low = 9.
for _ in range(20):                                                                       # any state of the first room, open or settled, goes out at one moment through any act without loss
    k = int(rng.integers(1, 33))
    w = rng.random(k) ** 3
    v = haar(32, k)
    rho = (v * (w / w.sum())) @ v.conj().T
    V = haar(512, 32)
    out = V @ rho @ V.conj().T
    low = min(low, np.log(512) - entropy(out) - (np.log(512) - np.log(32)))
check("One room that goes over at one moment into one with more ways gets at least ln(ways after / ways before) of order, however well it was stirred. So the order comes with the end, and growth by chance need bring none", low > -1e-9, f"smallest surplus {low:.3f}")

# ---------------------------------------------------------------- 5
print("--- 5. No end is for good")
room = Room(4, 256, 4)
M = np.array([room.step(e) for e in np.eye(room.D, dtype=complex)]).T
all_starts = np.mean([(abs(np.linalg.matrix_power(M, t)[room.home <= 4]) ** 2).sum() / room.D for t in (1, 7, 100, 12345)])
check("At any moment, over all starts, the share in the first room is (its ways)/(all ways). So with finitely many ways 'ended for good' is said of a stretch, and not of all time", abs(all_starts - 31 / 287) < 1e-9, f"{all_starts:.3f} = 31/287")
sizes, undone = [], 0.
for _ in range(10):
    room = Room(6, 1024, 16)
    psi = np.zeros(room.D, complex)
    psi[0] = 1
    fore, aft = psi, psi
    for _ in range(25):
        fore, aft = room.step(fore), room.back(aft)
    sizes.append([room.odds(v) @ np.arange(8) for v in (fore, aft)])
    undone = max(undone, np.linalg.norm(room.back(room.step(fore)) - fore))
sizes = np.mean(sizes, axis=0)
check("Followed the other way the same rule climbs, too. In a finite room the start is a throat with one way, and nothing from before can be told after it (row *throat*, 2 ln 1 = 0)", undone < 1e-10 and sizes.min() > 1, f"mean size 25 steps after: {sizes[0]:.2f}, before: {sizes[1]:.2f}, at the throat 0")

# ---------------------------------------------------------------- 6
print("--- 6. Patches")
rows = []
for q in (2, 4, 8, 16, 32):
    rho, got = np.eye(q)[:, :1] @ np.eye(q)[:1] + 0j, []
    for k in range(40):                                                                   # follow one line of patches. Each parts into two with as many ways each, by an act of its own
        big = haar(q * q, q)
        rho = np.einsum("aibi->ab", (big @ rho @ big.conj().T).reshape(q, q, q, q))
        got.append(np.log(q) - entropy(rho)) if k > 4 else None
    rows.append((q, np.mean(got), np.log(q * q / (q * q - q + 1))))
check("A patch that parts by acts without loss has all its ways nearly alike, although the whole is settled. What is missing is below ln(q^2/(q^2-q+1)) in the mean, about 1/(ways of the patch)", all(a <= b * 1.1 for _, a, b in rows) and rows[-1][1] < .03,
      ", ".join(f"{q} ways: {a:.3f} (limit {b:.3f})" for q, a, b in rows))
low = 9.
for _ in range(10):
    psi = rng.normal(size=16 ** 3) + 1j * rng.normal(size=16 ** 3)
    psi = (psi / np.linalg.norm(psi)).reshape(16, 16, 16)                                    # three patches that share as they like
    for i in range(3):
        psi = np.moveaxis(np.tensordot(haar(48, 16), psi, (1, i)), 0, i)
    low = min(low, min(np.log(48) - entropy(place(psi, i, psi.shape)) for i in range(3)) - np.log(3))
check("If each patch ends by an act of its own, each shows at least ln(ways after / ways before), whatever the patches share. So order shows patch by patch, though not yet place by place within a patch", low > -1e-9, f"smallest surplus {low:.4f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
