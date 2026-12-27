"""Sprint 17, turn 1 (Opus). L1: a finite room that HAS a start and then lasts for ever. Do its records stay true?

The room: a fact F (1 place), a paper W (m places, blank = 0...0), order Q (k places, all 0 at the start), the rest B (b places).
One tick: the paper is read into (F = 1 flips all of W: a real copying act inside the room), then everything is stirred by exp(-i eps G).
Start: F = 1, W blank, Q in order, B settled. The room is settled at every moment (row 1), D = 2^(1+m+k+b).
  trace      W = 1...1 after the reading                              cost about m bits
  true past  just before the reading: F = 1, W blank, Q in order      so chance = 2^-(k+1)
  copying    just before the reading: F = 1, W blank                  "a new copy is made", whatever Q is

Part 1  Uniform weight for all moments. The share of true records, and when it is lost.
Part 2  What the endless mean keeps of the start: a lot for the whole room, nothing for a paper.
Part 3  Kept charges: much order is kept, and it pays for nothing but the charge.
Part 4  Two rooms whose records stay true for ever (so D alone gives no no-go).
Part 5  Count acts of copying instead of moments, gross and net (Boddy, Carroll, Pollack).
Part 6  Other weights: a memoryless one, and "what cannot be told apart counts once" (1a).
Part 7  Our own room, in numbers.

Run:  python -B -X utf8 -W error s17_t001_endless_room.py [seed]
"""
import sys
from math import comb

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
GAMMA = np.euler_gamma


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def gue(n):
    g = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (g + g.conj().T) / (2 * np.sqrt(2 * n))                          # levels between about -1 and 1


def levels_of(U):
    """Angles and states of a unitary, by way of a Hermitian matrix with the same states."""
    a = rng.uniform(.3, 1.2)
    H = np.cos(a) * (U + U.conj().T) / 2 + np.sin(a) * (U - U.conj().T) / 2j
    _, V = np.linalg.eigh(H)
    z = np.einsum("ij,ij->j", V.conj(), U @ V)
    assert abs(abs(z) - 1).max() < 1e-7
    return np.angle(z), V


class Room:
    def __init__(self, m, k, b, eps):
        self.m, self.k, self.b = m, k, b
        self.D = D = 2 ** (1 + m + k + b)
        i = np.arange(D)
        F = i >> (m + k + b)
        W = (i >> (k + b)) & (2 ** m - 1)
        Q = (i >> b) & (2 ** k - 1)
        full = 2 ** m - 1
        self.copying = (F == 1) & (W == 0)
        self.erasing = (F == 1) & (W == full)
        self.true = self.copying & (Q == 0)
        self.trace = self.copying | ((F == 0) & (W == full))                # W = 1...1 after the reading
        e, G = np.linalg.eigh(gue(D))
        S = (G * np.exp(-1j * eps * e)) @ G.conj().T
        read = np.where(F == 1, i ^ (full << (k + b)), i)
        self.th, self.V = levels_of(S[:, read])                             # first read, then stir
        self.c = self.V[int(np.nonzero(self.true)[0][0])].conj()            # the start: one settled state
        self.w = abs(self.c) ** 2
        self.mean = abs(self.V) ** 2 @ self.w                               # diagonal of the mean state over all moments

    def odds(self, T, *sets, t0=0):
        """odds of each set at the ticks t0 ... t0+T-1"""
        out = [np.empty(T) for _ in sets]
        rows = np.nonzero(np.any(sets, axis=0))[0]
        A = self.V[rows] * self.c
        for s in range(0, T, 1024):
            t = np.arange(s, min(T, s + 1024))
            p = abs(A @ np.exp(1j * np.outer(self.th, t + t0))) ** 2
            for o, x in zip(out, sets):
                o[t] = p[x[rows]].sum(0)
        return out


print("--- 1. All moments count alike")
print("       m   ways   share of true records in the first 4 ticks, after 2^13 ticks, for ever   chance    half lost at tick   early weight / late rate")
cross, early_ok, late_ok, forecast = [], [], [], []
for m in (2, 3, 4, 5):
    reps = 2 if m == 5 else 4
    got = []
    for _ in range(reps):
        r = Room(m, 2, 2, .5)
        T = 2 ** 13
        a, p = r.odds(T, r.true, r.trace)
        share = np.cumsum(a) / np.cumsum(p)
        abar, pbar = r.mean[r.true].sum(), r.mean[r.trace].sum()
        late = abar / pbar
        half = (1 + late) / 2
        n_half = np.nonzero(share < half)[0][0] + 1
        A = np.sum(a[:n_half] - abar)
        got.append((share[3], share[-1], late, n_half, A / (pbar - abar)))
    g = np.array(got)
    med = np.median(g, axis=0)
    cross.append(med[3])
    early_ok.append(g[:, 0].min())
    late_ok.append(abs(g[:, 1] - g[:, 2]).max())
    forecast.append(np.median(g[:, 3] / g[:, 4]))
    print(f"       {m}   {r.D:5d}   {med[0]:.3f}   {med[1]:.3f}   {med[2]:.3f}   {2.0 ** -3:.3f}   {med[3]:6.0f}   {med[4]:6.0f}")
false_early = 1 - np.array(early_ok)
check("Early, nearly every record is true, and the false ones become rarer with each place of the paper", all(np.diff(false_early) < 0) and false_early[-1] < .03, "false: " + ", ".join(f"{x:.3f}" for x in false_early))
check("In the end the share is that of the mean state, whatever the start was", max(late_ok) < .1, f"largest difference after 2^13 ticks {max(late_ok):.3f}")
slope = np.polyfit([2, 3, 4, 5], np.log2(cross), 1)[0]
check("The moment when half is lost doubles with each place of the paper: about e^K, K = cost of the trace", .6 < slope < 1.4, f"log2 rises by {slope:.2f} per place")

excess = []
for b in (1, 2, 3, 4):
    q = [Room(2, 2, b, 3.) for _ in range(8 if b < 4 else 3)]
    excess.append(np.mean([x.mean[x.true].sum() / x.mean[x.trace].sum() for x in q]) * 8)
even = [(1 + 2.0 ** -b) / (1 + 2.0 ** -(b + 3)) for b in (1, 2, 3, 4)]
check("With more ways in the rest of the room the share for ever goes to chance, as 1 + 1/(ways of the true past): only the return of the start itself is left over", max(abs(np.array(excess) / even - 1)) < .15 and excess[-1] < 1.2, "share / chance " + ", ".join(f"{x:.2f}" for x in excess) + ", forecast " + ", ".join(f"{x:.2f}" for x in even))

print("--- 2. What the endless mean keeps of the start")
D = 1024
_, V = np.linalg.eigh(gue(D))
starts = np.linalg.qr(rng.normal(size=(D, 40)) + 1j * rng.normal(size=(D, 40)))[0]
w = abs(V.conj().T @ starts) ** 2
S = -(w * np.log(w)).sum(0)
kept, most = np.log(D) - S, np.log(D * w.max(0))
check("Order kept by a stirring room: log D - S(mean) = 1 - gamma = 0.4228 natural units, however large the room", abs(kept.mean() - (1 - GAMMA)) < .02, f"{kept.mean():.4f}")
check("Counted by the most likely way it is log(log D + gamma)", abs(most.mean() - np.log(np.log(D) + GAMMA)) < .1, f"{most.mean():.3f}, forecast {np.log(np.log(D) + GAMMA):.3f}")
tv = np.mean([abs(w[:, i] - w[:, i + 1]).sum() / 2 for i in range(0, 40, 2)])
check("Two starts can be told apart at an unknown late moment with odds 3/4 by who measures the WHOLE room in its own levels (distance 1/2, not 0)", abs(tv - .5) < .02, f"distance {tv:.3f}")
print("       places in the record   ways left out   distance of the two records in the mean   0.60 / (ways left out)")
ratio = []
for q in (3, 4, 5, 6, 7):
    dr, de = 2 ** q, D // 2 ** q
    psi = V.T.reshape(D, dr, de)
    ds = []
    for i in range(0, 12, 2):
        x = (w[:, i] - w[:, i + 1])[:, None, None] * psi
        delta = np.tensordot(x, psi.conj(), axes=([0, 2], [0, 2]))
        ds.append(abs(np.linalg.eigvalsh(delta)).sum() / 2)
    f = 8 / (3 * np.pi) / np.sqrt(2) / de
    ratio.append(np.mean(ds) / f)
    print(f"       {q}                      {de:4d}            {np.mean(ds):.5f}                                   {f:.5f}")
check("A record that leaves out d ways of the room tells the two starts apart by 0.60/d only. The room remembers for ever, a paper does not", max(abs(np.array(ratio) - 1)) < .15, f"measured / forecast {min(ratio):.2f} to {max(ratio):.2f}")

print("--- 3. Kept charges")
n = 12
bits = (np.arange(2 ** n)[:, None] >> np.arange(n)) & 1
charge = bits.sum(1)
place = bits[:, 0].astype(float)
sector = {}
for q in (3, 4):
    idx = np.nonzero(charge == q)[0]
    _, v = np.linalg.eigh(gue(len(idx)))
    sector[q] = (idx, v)


def late_place(q, start):
    idx, v = sector[q]
    c = abs(v[list(idx).index(start)]) ** 2
    late = abs(v) ** 2 @ c
    order = n * np.log(2) + (c * np.log(c)).sum()
    return late @ place[idx], order


same, other, order = [], [], []
for s1, s2, s3 in ((0b111, 0b111000000000, 0b1111), (0b1011, 0b110100000000, 0b11011), (0b10101, 0b101010000000, 0b110101)):
    (p1, o1), (p2, _), (p3, _) = late_place(3, s1), late_place(3, s2), late_place(4, s3)
    same.append(abs(p1 - p2)); other.append(p3 - p1); order.append(o1)
check("Three charges on twelve places: more than 3 natural units of order are kept for ever, and a place still says nothing of WHICH start it was", np.mean(order) > 3 and np.mean(same) < .02, f"order {np.mean(order):.2f}, distance {np.mean(same):.4f}")
check("If the starts differ by one charge, one place of n tells them apart by 1/n: a charge says how much, thinly spread", abs(np.mean(other) - 1 / n) < .03, f"{np.mean(other):.3f}, 1/n = {1 / n:.3f}")

print("--- 4. Rooms whose records stay true")
q = 128
late = []
for says in (0, 1):                                                         # fact copied once, then a rule that never changes the paper
    c = np.zeros(4 * q, complex)
    c[(3 * says) * q] = 1                                                   # |fact = paper = says>
    weight = np.zeros(4 * q)
    for j in range(4):
        _, v = np.linalg.eigh(gue(q) + j * np.eye(q))
        weight[j * q:(j + 1) * q] = abs(v) ** 2 @ abs(v.conj().T @ c[j * q:(j + 1) * q]) ** 2
    late.append(weight.reshape(2, 2, q).sum(2)[:, 1].sum())
check("Written in something that the rule never changes: true for ever, in a finite room with a start", late[1] > 1 - 1e-9 and late[0] < 1e-9, f"odds {late[1] / sum(late):.3f}")
c = np.zeros(1024); c[:2] = 1 / np.sqrt(2)                                  # two levels, half a turn apart: goes from 'blank' to 'written' and back
order2 = np.log(1024) - np.log(2)
psi = lambda t: np.array([1, np.exp(-1j * np.pi * t)]) / np.sqrt(2)
blank = np.array([1, 1]) / np.sqrt(2)
turns = [abs(blank @ psi(t)) ** 2 for t in (0, 1, 2, 3)]
check("The smallest circle: two levels are enough to write and to unwrite for ever, and log D - log 2 of order is kept", np.allclose(turns, [1, 0, 1, 0]), f"order {order2:.2f} of {np.log(1024):.2f}")

print("--- 5. Counting acts of copying")
print("       ways of 'copying'   gross rate   chance   net rate   net/gross   forecast   1/sqrt(pi r)")
quot, fore, gross_ok, grows = [], [], [], []
for k, b in ((1, 1), (1, 2), (2, 2), (2, 3), (3, 3)):
    qs = []
    for _ in range({2: 60, 3: 40, 4: 16, 5: 6, 6: 3}[k + b]):
        r = Room(2, k, b, 3.)
        T = 2048
        x, y = r.odds(T, r.copying, r.erasing, t0=10 ** 6)
        gross, net = x.mean(), np.clip(x - y, 0, None).mean()
        first, second = np.clip(x - y, 0, None)[:T // 2].sum(), np.clip(x - y, 0, None)[T // 2:].sum()
        grows.append(second / first)
        gross_ok.append(gross * 8 / (1 + 2.0 ** -(k + b)))
        qs.append(net / gross)
    ways = 2 ** (k + b)
    quot.append(np.mean(qs)); fore.append((ways * comb(2 * ways, ways) / 4 ** ways + .5) / (ways + 1))
    print(f"       {ways:3d}                 {gross:.4f}       {1 / 8:.4f}   {net:.5f}    {np.mean(qs):.3f}       {fore[-1]:.3f}      {1 / np.sqrt(np.pi * ways):.3f}")
check("A million ticks after the start the reading still makes new copies, at the rate of chance. Nothing in a finite closed room stops it", .8 < np.mean(gross_ok) < 1.2, f"rate / chance {np.mean(gross_ok):.2f}")
ratio5 = np.array(quot) / np.array(fore)
check("Counting only copies gained over copies lost makes the late rate smaller: by [r C(2r,r)/4^r + 1/2]/(r+1), about 1/sqrt(pi r), r = ways with the copy. This is for large r: rooms with r = 4 give up to a sixth more", max(abs(ratio5[-2:] - 1)) < .1 and max(ratio5) < 1.25 and min(ratio5) > .9, "measured / forecast " + ", ".join(f"{x:.2f}" for x in ratio5))
check("But it does not go to zero: the net count grows evenly without end, so it overtakes any finite number of true copies", .8 < min(grows) and max(grows) < 1.25, f"second half / first half {min(grows):.2f} to {max(grows):.2f}")
r = Room(2, 2, 2, 3.)
U = (r.V * np.exp(1j * r.th)) @ r.V.conj().T
P, R = np.diag(r.copying.astype(float)), np.diag(r.trace.astype(float))
one = np.eye(r.D)
cross_term = abs(np.trace(R @ U @ P @ (one / r.D) @ (one - P) @ U.conj().T))
step = np.trace(R @ U @ P @ U.conj().T @ R).real / r.D
net0 = abs(r.copying.sum() - r.erasing.sum()) / r.D
rho0 = np.outer(r.V @ r.c, (r.V @ r.c).conj())
start_moves = np.linalg.norm(U @ rho0 @ U.conj().T - rho0)
late_state = (r.V * np.exp(1j * r.th * 10 ** 6)) @ r.c
rho1 = np.outer(late_state, late_state.conj())
late_moves = np.linalg.norm(U @ rho1 @ U.conj().T - rho1)
check("In the exactly even state 1/D the two-step histories are consistent to the last digit and carry positive odds, while the net count is exactly zero. So it is not consistency that decides, but what one counts", cross_term < 1e-12 and abs(step / (1 / 8 / 4) - 1) < .3 and net0 == 0, f"cross term {cross_term:.0e}, odds {step:.4f}, net {net0:.0f}")
check("A closed room with a start never gets to that state: the size of its change per tick is kept exactly", abs(late_moves - start_moves) < 1e-8 and start_moves > .1, f"{start_moves:.6f} at the start, {late_moves:.6f} after 10^6 ticks")

print("--- 6. Other weights")
r = Room(4, 2, 2, .5)
T = 2 ** 13
a, p = r.odds(T, r.true, r.trace)
abar, pbar = r.mean[r.true].sum(), r.mean[r.trace].sum()
t = np.arange(T)


def memoryless(g):
    x, tail = np.exp(-g * t), np.exp(-g * T) / g
    return (x @ a + tail * abar) / (x @ p + tail * pbar)


gs = np.geomspace(1e-5, .3, 200)
shares = np.array([memoryless(g) for g in gs])
late = abar / pbar
mid = gs[np.argmin(abs(shares - (1 + late) / 2))]
A = np.sum((a - abar)[:200])
check("With a memoryless weight e^(-gt) the records are safe if g is well above (late rate)/(early weight), and lost if it is well below", memoryless(20 * mid) > .85 and memoryless(mid / 50) < late + .1 and .2 < mid / ((pbar - abar) / A) < 5, f"half at g = {mid:.1e}, forecast {(pbar - abar) / A:.1e}")
f1, f2 = 1.0, (np.sqrt(5) - 1) / 2
tt = np.arange(400000)
x1, x2 = (f1 * tt / 7.3) % 1, (f2 * tt / 7.3) % 1
value = (abs(np.sqrt(.5) + np.sqrt(.3) * np.exp(2j * np.pi * x1) + np.sqrt(.2) * np.exp(2j * np.pi * x2)) ** 2 / 3)
cell = (x1 * 60).astype(int) * 60 + (x2 * 60).astype(int)
_, first_seen = np.unique(cell, return_index=True)
check("Counting each distinguishable state of the room once (1a) gives the same mean: the path fills its torus evenly", abs(value[first_seen].mean() - value.mean()) < .01 and len(first_seen) == 3600, f"{value[first_seen].mean():.4f} and {value.mean():.4f}, {len(first_seen)} states")

print("--- 7. Our own room")
lP, hbar, cc = 1.616e-35, 1.0546e-34, 2.998e8
Rl = 1.66e26                                                                # radius of the last room, from the measured dark energy
N = np.pi * Rl ** 2 / lP ** 2
K = 2 * np.pi * 1.5 * cc * Rl / hbar                                        # a thinker of 1.5 kg (Sprint 5)
print(f"       N = {N:.2e}, cost of a false thinker K = {K:.2e} natural units")
print(f"       all moments alike or gross copying: lost after 10^({K / np.log(10):.1e}) Planck times;  net copying: 10^({(N + K) / 2 / np.log(10):.1e})")
print(f"       order kept by a stirring room 0.42, by the most likely way log N = {np.log(N):.0f} natural units, against K = {K:.0e}")
check("The kept order of a stirring room pays for nothing of the size of a memory, and both times are finite", np.log(N) < 1e-60 * K and K < N, f"log N / K = {np.log(N) / K:.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
