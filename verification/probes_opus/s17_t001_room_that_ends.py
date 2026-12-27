"""Sprint 17, turn 1 (Opus). L2a: how nearly does "kept" (II.22) hold in a room that ends, and does a hole still give back what fell in?

Part 1  A room of D1 ways that decays into a larger one of D2 >> D1, by one unitary rule for both. Error in odds, seen from inside.
Part 2  The same error for questions that nobody inside can ask: a root instead of a line.
Part 3  What "kept" itself can still prove when the life is finite. A conveyor obeys one unitary rule, looks alike at every tick, and loses facts:
        up to s N/T per wait s with a fixed end T, and up to (e^(g s) - 1) N with a memoryless end of rate g. N = all that the life can meet.
Part 4  The life of a hole (Page's curve) in a room that may end, and in a room that sheds loose worlds.
Part 5  Loose worlds (18b): "k = 1" is proved for worlds that never touched us, and not for those that come off. A ring in an ENDLESS room.
Part 6  Numbers for our room.

Run:  python -B -X utf8 -W error s17_t001_room_that_ends.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
L2 = np.log(2)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def cgauss(*shape):
    return (rng.normal(size=shape) + 1j * rng.normal(size=shape)) / np.sqrt(2)


def haar(n):
    q, r = np.linalg.qr(cgauss(n, n))
    return q * (np.diag(r) / abs(np.diag(r)))


def ent(p):
    p = np.asarray(p, float)
    p = p[p > 1e-15]
    return float(-(p * np.log(p)).sum())


print("--- 1. A room that decays into a larger one, by one unitary rule")
D1, D2 = 8, 1100
gap = 2 / D2


def decaying(rate):
    H = np.zeros((D1 + D2, D1 + D2), complex)
    g = cgauss(D1, D1)
    H[:D1, :D1] = .1 * (g + g.conj().T) / 2
    H[range(D1, D1 + D2), range(D1, D1 + D2)] = np.linspace(-1, 1, D2)
    V = cgauss(D1, D2) * np.sqrt(rate * gap / (2 * np.pi))                   # golden rule: rate = 2 pi v^2 / gap
    H[:D1, D1:], H[D1:, :D1] = V, V.conj().T
    return np.linalg.eigh(H)


worst, stay, inside, least, full_ok, shift_ok = 0, [], [], [], 0, 0
print("       rate x time   odds that the room is still there   e^(-rate x time)   distance of two facts, inside   largest error of a question inside   bound")
for rate in (.002, .01):
    e, V = decaying(rate)
    for t in (20., 60., 150.):
        U = (V * np.exp(-1j * e * t)) @ V[:D1].conj().T                     # where the D1 ways of the room are at time t
        K = U[:D1]                                                          # the part that is still in the room
        a, s, b = np.linalg.svd(K)
        W = a @ b                                                           # the rule of the room itself
        p = 1 - s[-1] ** 2                                                  # largest odds of an end
        bound = 2 * (1 - np.sqrt(1 - p))
        err = 0
        for _ in range(60):
            q = haar(D1)[:, :int(rng.integers(1, D1 + 1))]
            Q = q @ q.conj().T
            err = max(err, abs(np.linalg.eigvalsh(W.conj().T @ Q @ W - K.conj().T @ Q @ K)).max())
        r0, r1 = K[:, :4] @ K[:, :4].conj().T / 4, K[:, 4:] @ K[:, 4:].conj().T / 4
        dist = abs(np.linalg.eigvalsh(r0 - r1)).sum() / 2
        whole = np.linalg.norm(U.conj().T @ U - np.eye(D1))
        full_ok = max(full_ok, whole)
        alive = (s ** 2).mean()
        stay.append(alive / np.exp(-rate * t)); inside.append(dist / alive); least.append(dist / s[-1] ** 2)
        worst = max(worst, err / bound)
        l0, l1 = np.trace(r0).real, np.trace(r1).real
        shift_ok = max(shift_ok, abs(l0 / (l0 + l1) - .5) - .5 * np.tanh(np.log(s[0] / s[-1])))
        print(f"       {rate * t:5.2f}         {alive:.4f}                              {np.exp(-rate * t):.4f}             {dist:.4f}                         {err:.4f}                                {bound:.4f}")
check("The room decays at the golden-rule rate while nothing is lost in the whole", max(abs(np.array(stay) - 1)) < .25 and full_ok < 1e-9, f"measured / e^(-rate t): {min(stay):.2f} to {max(stay):.2f}, loss in the whole {full_ok:.0e}")
check("Inside, no question has odds that differ by more than 2(1 - sqrt(1-p)) = p + p^2/4 + ... from those of an endless room, p = largest odds of an end by then", worst < 1 + 1e-9, f"largest error / bound {worst:.2f}")
check("The distance of two facts inside is never below the least odds of still being there, 1 - p. It is just the odds of being there if all contents end the room at one rate", min(least) > 1 - 1e-9 and min(inside) > .9, f"distance / (1-p), least {min(least):.3f}; distance / mean odds, least {min(inside):.3f}")
check("If different contents end the room at different rates, the odds of what fell in shift among the survivors by at most tanh(difference x time/2)/2", shift_ok < 1e-9)
e, V = decaying(.05)
weight = abs(V[:D1]) ** 2
back = np.mean((weight @ weight.T).sum(0))                                  # mean weight in the room over an endless time
check("If the whole is finite, this end is no end: over an endless time the small room comes back with odds that do not vanish. A memoryless end needs an endless outside", back > .5 * D1 / (D1 + D2), f"mean odds of being in the small room {back:.4f}, even share {D1 / (D1 + D2):.4f}, e^(-rate t) would give 0")

print("--- 2. A line for questions inside, a root for questions that nobody inside can ask")
ratio = []
for p in (1e-4, 1e-3, 1e-2, 1e-1):
    psi, chi = cgauss(6), cgauss(6)
    psi, chi = psi / np.linalg.norm(psi), chi / np.linalg.norm(chi)
    now, ideal = np.r_[np.sqrt(1 - p) * psi, np.sqrt(p) * chi], np.r_[psi, 0 * chi]
    d = np.outer(now, now.conj()) - np.outer(ideal, ideal.conj())
    across = abs(np.linalg.eigvalsh(d)).sum() / 2
    d[:6, 6:] = 0; d[6:, :6] = 0
    within = abs(np.linalg.eigvalsh(d)).sum() / 2
    ratio.append((within / p, across / np.sqrt(p)))
check("Distance from the endless room: exactly p for all who ask 'here' or 'there', sqrt(p) only for who compares the two branches", np.allclose(ratio, 1), "p = 1e-4 ... 1e-1")

print("--- 3. What 'kept' itself still proves in a life that ends: the conveyor")


def conveyor(n, out, T, windows):
    """n places in the room, `out` places outside, on a ring. Each tick: place 0 of the room changes places with place 0 of the ring, then both turn by one.
    One and the same shuffle at every tick, so unitary; all contents alike, so the room looks the same at every tick. Which facts can be asked when?"""
    room, ring = list(range(n)), list(range(n, n + out))
    here = np.zeros((T + 1, n + out), bool)
    here[0, room] = True
    for t in range(1, T + 1):
        room[0], ring[0] = ring[0], room[0]
        room, ring = room[1:] + room[:1], ring[1:] + ring[:1]
        here[t, room] = True
    from_on = np.flip(np.logical_or.accumulate(np.flip(here, 0), 0), 0)      # can be asked at some tick from t on
    return {s: np.array([(here[t] & ~from_on[t + s]).sum() for t in range(0, T - s + 1)]) for s in windows}


tight, broken, endless, every = [], 0, [], []
for n in (3, 5, 8):
    for out in (20, 60, 200):
        for T in (out // 2, out - n - 1, 3 * out):
            for s, lost in conveyor(n, out, T, (1, 2)).items():
                blocks = lost[:(T // s) * s:s]
                total = blocks.sum()
                broken += total > n + out                                   # the losses of all waits together fit into the ways of the whole life
                if T == out - n - 1 and s == 1:
                    every.append((lost.min(), lost.max()))
                    tight.append(total * 1.0 / (n + out))
                if T == 3 * out:
                    endless.append(lost[:2 * out - 2 * n].max())
check("All waits together lose no more facts than the whole life can meet (N): so s N/T per wait on average", broken == 0)
check("The bound is reached: the conveyor loses one fact in EVERY tick, and all its ticks look alike to who is inside", set(every) == {(1, 1)} and max(tight) > .95, f"lost / N = {max(tight):.2f} for the longest ring")
check("If the life goes on past one round of the ring, all that has left comes by again: this is what 'kept' says", max(endless) == 0)
best, over = 0, 0
for n, out in ((3, 20), (3, 60), (5, 200)):
    room, ring = list(range(n)), list(range(n, n + out))
    T = 4 * (n + out)
    here = np.zeros((T + 1, n + out), bool)
    here[0, room] = True
    for t in range(1, T + 1):
        room[0], ring[0] = ring[0], room[0]
        room, ring = room[1:] + room[:1], ring[1:] + ring[:1]
        here[t, room] = True
    nxt = np.full((T + 2, n + out), 10 ** 9)
    for t in range(T, -1, -1):
        nxt[t] = np.where(here[t], t, nxt[t + 1])                           # when the fact is next in the room
    span = range(0, 2 * out)
    for g in (.3 / out, 1 / out, 3 / out, 10 / out):
        for wait in (1, 3):
            loss = np.mean([(1 - np.exp(-g * (nxt[t + wait] - t - wait)))[here[t]].sum() for t in span])
            limit = (np.exp(g * wait) - 1) * (n + out)
            over += loss > limit * (1 + 1e-9)
            best = max(best, loss / limit)
check("Memoryless end of rate g: a fact comes back only if the room lasts until then. The loss per wait is at most (e^(g s) - 1) N, not g s", over == 0 and best > .6, f"loss / bound up to {best:.2f}")

print("--- 4. The life of a hole")


def life(n, loose=0):
    """n places of hole, a book of one place that is paired with a list outside. Each step stirs the hole and sends one place out,
    the `loose` first ones into loose worlds. Returns entropies of the radiation, and what list and radiation share, after each step."""
    psi = np.zeros((2, 2 ** n), complex)
    psi[0, 0] = psi[1, 1] = 1 / np.sqrt(2)
    psi = psi.reshape(2, 1, 1, 2 ** n)                                      # list, loose, radiation, hole
    S, I = [0.], [0.]
    lost = set(rng.permutation(n)[:loose])
    for step in range(n):
        h = psi.shape[3]
        psi = psi @ haar(h).T
        a, l, r, _ = psi.shape
        psi = psi.reshape(a, l, r, 2, h // 2)
        psi = (psi.transpose(0, 1, 3, 2, 4).reshape(a, 2 * l, r, h // 2) if step in lost else psi.reshape(a, l, 2 * r, h // 2))
        a, l, r, h = psi.shape
        s = lambda axes: ent(np.linalg.svd(np.transpose(psi, axes + [x for x in range(4) if x not in axes]).reshape(int(np.prod([psi.shape[x] for x in axes])), -1), compute_uv=False) ** 2)
        S.append(s([2])); I.append(s([0]) + s([2]) - s([0, 2]))
    return np.array(S), np.array(I)


excess, forecast, info, sizes = [], [], [], (4, 6, 8, 9)
print("       places   largest openness of the radiation   at the end   excess at the end if the room may end (rate x life = 0.01)   (rate x life) x mean curve")
for n in sizes:
    curves = [life(n) for _ in range(6 if n < 9 else 3)]
    S, I = np.mean([c[0] for c in curves], 0), np.mean([c[1] for c in curves], 0)
    x = .01
    end = np.exp(-x * np.arange(n) / n) - np.exp(-x * np.arange(1, n + 1) / n)   # odds that the room ends in step j
    alive = 1 - end.sum()
    mix = end @ S[:-1] + alive * S[-1]                                      # who has kept a note of whether and when it ended
    excess.append(mix); forecast.append(x * S[:-1].mean()); info.append((alive * I[-1] / (2 * L2), S[-1]))
    print(f"       {n}        {S.max() / L2:.2f} bits                           {S[-1] / L2:.2f}         {mix / L2:.4f} bits                                              {forecast[-1] / L2:.4f}")
check("In a room that is still there the curve comes down to the openness of the book alone, and list and radiation share all of it", all(abs(b - L2) < 1e-6 for _, b in info) and min(a for a, _ in info) > .989, f"shared, with the odds of an end counted: {min(a for a, _ in info):.4f} of 1")
exc = np.array(excess) - L2
fc = np.array(forecast) - .01 * L2
check("The odds of getting the book back fail by rate x life. The openness fails by (rate x life) x (mean height of the curve), which grows with the hole", np.allclose(exc, fc, rtol=.05) and exc[-1] > 2 * exc[0], "excess " + ", ".join(f"{x / L2:.4f}" for x in exc) + " bits")
n = 9
print("       of 9 places, into loose worlds   radiation at the end, bits   shared by list and radiation (1 = all)")
table = []
for k in range(0, 8):
    c = [life(n, k) for _ in range(5)]
    table.append((np.mean([x[0][-1] for x in c]) / L2, np.mean([x[1][-1] for x in c]) / (2 * L2)))
    print(f"       {k}                                {table[-1][0]:.2f}                        {table[-1][1]:.3f}")
check("Loose worlds that take l places leave the radiation open by l places more: the account does not close", all(abs(table[k][0] - 1 - k) < .35 for k in (0, 1, 2, 3)), ", ".join(f"{a:.2f}" for a, _ in table[:4]))
check("But a small book comes back all the same, as long as less than half of the hole has gone to loose worlds, if the hole stirs well", table[2][1] > .95 and table[1][1] > .99 and table[7][1] < .1, f"{table[1][1]:.3f}, {table[2][1]:.3f}, {table[3][1]:.3f} for 1, 2, 3 places; {table[7][1]:.3f} for 7")

print("--- 5. Loose worlds")
bad = 0
for _ in range(200):
    k, rest = int(rng.integers(2, 6)), int(rng.integers(2, 9))
    m = cgauss(k, rest) * rng.exponential(size=(k, 1))
    p = np.linalg.svd(m / np.linalg.norm(m), compute_uv=False) ** 2
    bad = max(bad, abs(np.log(k) - ((np.log(k) - ent(p)) + ent(p))))        # lack of openness + half of what it shares (settled whole)
    assert ent(p) <= np.log(min(k, rest)) + 1e-9
k = 4
room = np.eye(16) / 4                                                       # empty room of 16 ways, paired with as many outside: open (E), the whole settled (0a)
psi = room.reshape(k, 4 * 16)                                               # two places of it come off as a world of their own
p = np.linalg.svd(psi, compute_uv=False) ** 2
lack, half_shared = np.log(k) - ent(p), ent(p)
check("A world of 4 ways that comes off an empty room is as open as it can be (E), the whole is settled (0a), and what it shares it has brought with it (2c). So none of the three gives k = 1", lack < 1e-9 and abs(half_shared - np.log(4)) < 1e-9, f"lack {lack:.0e}, half of what is shared {half_shared / L2:.2f} bits")
check("The safety margin of 18b (errors below log 2) is then missed at once, so 'k = 1' does not exclude such a world", lack + half_shared > L2)

n, out = 4, 40
room, ring = list(range(n)), list(range(n, n + out))
step = np.empty(n + out, int)                                               # one tick, as a shuffle of places
place = np.arange(n + out)
swapped = place.copy(); swapped[[0, n]] = [n, 0]
for i in range(n + out):
    j = swapped[i]
    step[i] = (j - 1) % n if j < n else n + (j - n - 1) % out
where, away = 0, 0                                                          # the book lies in place 0
visits = []
for t in range(1, 40 * (n + out)):
    where = step[where]
    if where < n:
        visits.append(t)
first = visits[0]
check("The ring in an ENDLESS room: one lossless rule for all ticks, all ways alike stays all ways alike (E), and every fact can be asked again from every tick on (kept). Yet the book is away for a whole round. So 'kept' says that it returns, and not that it returns before the hole is gone", sorted(step) == list(range(n + out)) and first >= out - 1 and visits[-1] > 38 * (n + out), f"back after {first} ticks, and again and again")

print("--- 6. Our room, in Planck units")
R = 1.66e26 / 1.616e-35
N = np.pi * R ** 2
K = 2 * np.pi * 1.5 * 2.998e8 * 1.66e26 / 1.0546e-34
top = K / np.log(10)
print(f"       N = {N:.1e}.  False thinkers win after 10^({top:.1e})")
print("       T = length of the room's life, or 1/rate. Each entry is what T must be large against")
print("       hole            S          its life   nothing hides: odds   nothing hides: account to 1 unit   'kept' alone: a small book   'kept' alone: every bit")
low = []
for name, M in (("one sun", 1.989e30 / 2.176e-8), ("M87", 6.5e9 * 1.989e30 / 2.176e-8), ("largest", R / (3 * np.sqrt(3)))):
    S, life_ = 4 * np.pi * M ** 2, 5120 * np.pi * M ** 3
    row = (life_, life_ * S / 4, 2 * N * life_ / S, N * life_ / L2)
    low.append(np.log10(max(row)))
    print(f"       {name:8s}   {S:.1e}    {life_:.1e}   {row[0]:.1e}               {row[1]:.1e}                            {row[2]:.1e}                      {row[3]:.1e}")
check("'Longer than the hole' is enough if nothing hides. For 'kept' to exclude hiding, the room must be longer by N/S for a small book and by N for every bit. All of it still fits below the time of false thinkers", max(low) < 1e-60 * top, f"10^{max(low):.0f} against 10^({top:.0e})")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
