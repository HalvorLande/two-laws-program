"""Sprint 6, turn 3. Go-betweens with memory, open totals, open order, and change instead of steps.

Part 1  The least blur of any settled go-between, also with memory and also if only one side is pushed.
Part 2  What the edge can read: the totals stay, the tide is left.
Part 3  A superposition of different totals shows only against something at hand that is open in the same total.
Part 4  Which of two events came first can be open. But no game that needs more than a coin toss about it can be won.
Part 5  A life measured by how much changes, and not counted in steps.
Part 6  A room of many ways goes over into one of few with small odds, after any time.

Run:  python -B -X utf8 -W error s6_t003_totals_order_and_change.py [seed]
"""
import itertools
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def rand_unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def rand_h(n):
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (a + a.conj().T) / 2


print("--- 1. Any settled go-between")
sg = np.array([1, -1])


def left(kraus):
    """What is left of the superpositions, if each case k multiplies the four alternatives by kraus[k]. Table of 4 by 4."""
    k = np.array([x.ravel() for x in kraus])
    return k.T @ k.conj()


def one_shot(t, g, side):
    """Read one mass with strength t, keep plus or minus in memory, turn the other by g."""
    out = []
    for m in (1, -1):
        read, push = np.sqrt((1 + m * t * sg) / 2), np.exp(-1j * g * m * sg)
        out.append(np.outer(read, push) if side == 0 else np.outer(push, read))
    return out


def numbers(c):
    a, b = (c[0, 2] + c[3, 1]) / 2, (c[0, 1] + c[3, 2]) / 2                        # mean over turning both masses over
    return abs(a), abs(b), np.angle(a), np.angle(b)


def least(a, b, al, be):
    return abs(a + b * np.exp(1j * (al - be))) + abs(a - b * np.exp(1j * (al + be)))


def shared(c):
    return np.linalg.eigvalsh(c.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4) / 4).min()


top, below, sep = 0., 9., True
for _ in range(1500):
    kinds = []
    for _ in range(rng.integers(1, 4)):                                            # a common coin says which of these is played
        c = np.ones((4, 4), complex)
        for _ in range(rng.integers(1, 6)):
            w = rng.choice([1, .3])
            c = c * left(one_shot(rng.uniform(-1, 1) * w, rng.uniform(-1, 1) * w, rng.integers(2)))
        kinds.append(c)
    c = np.tensordot(rng.dirichlet(np.ones(len(kinds))), np.array(kinds), 1)
    a, b, al, be = numbers(c)
    top = max(top, least(a, b, al, be))
    sep &= shared(c) > -1e-12
check("|a + b e^i(x - y)| + |a - b e^i(x + y)| never exceeds 2, whatever it remembers and whichever side it pushes", sep and top <= 2 + 1e-12, f"largest {top:.6f}")
bad = seen = 0
while seen < 3000:
    a, b, al, be, cc = *rng.uniform(0, 1, 2), *rng.uniform(-1.5, 1.5, 2), rng.uniform(-1, 1)
    z = np.eye(4, dtype=complex)
    z[0, 2], z[3, 1], z[0, 1], z[3, 2] = a * np.exp(1j * al), a * np.exp(1j * al), b * np.exp(1j * be), b * np.exp(1j * be)
    z[0, 3] = z[1, 2] = cc
    z = np.where(abs(z) > 0, z, z.conj().T)
    if np.linalg.eigvalsh(z).min() < 0:
        continue
    seen += 1
    bad += least(a, b, al, be) > 2 + 1e-9 and shared(z) > -1e-12
check("Above 2 the two masses are always entangled", bad == 0, f"{seen} cases")
c = left(one_shot(.6, .5, 0))
a, b, al, be = numbers(c)
ratio = np.sinh(-np.log(a)) * np.sinh(-np.log(b)) / np.sin(be) ** 2
check("The go-between of turn 2 beats the rule for separate blur. But it pushes one mass only, and the other feels nothing", ratio < .5 and abs(al) < 1e-12 and abs(be) > .1, f"ratio {ratio:.2f}, turns {al:.2f} and {be:.2f}")
phi = -.314
e = 1 / (1 + abs(np.sin(phi / 2)))
check("If both pull alike and blur alike: a (1 + |sin(phi/2)|) <= 1. For the two small masses the least blur is 0.145", abs(least(e, e, phi / 2, phi / 2) - 2) < 1e-12 and abs(-np.log(e) - .1453) < 1e-3)

print("--- 2. What the edge can read")
H, m, M, dt = .05, 1., 7., 1e-3
x, X, vx, vX, spent = 0., 0., 0., 0., 0.
force = lambda t: .3 * np.sin(np.pi * t / 5) ** 2 * np.sign(5 - t)                 # a motor inside the laboratory. Out it goes, and it brakes
energy = lambda: (m * vx ** 2 + M * vX ** 2 - H ** 2 * (m * x ** 2 + M * X ** 2)) / 2
for k in range(10000):
    F = force((k + .5) * dt)
    vx, vX = vx + dt / 2 * (H ** 2 * x + F / m), vX + dt / 2 * (H ** 2 * X - F / M)
    x, X = x + dt * vx, X + dt * vX
    spent += F * (vx - vX) * dt
    vx, vX = vx + dt / 2 * (H ** 2 * x + F / m), vX + dt / 2 * (H ** 2 * X - F / M)
check("In a room with dark energy the thing alone changes its energy when it moves", abs(energy()) > .01 and abs(x) > 1, f"{energy():.3f} at x = {x:.2f}")
check("But the motor has paid it. The total stays, and so does the centre of mass", abs(energy() - spent) < 1e-5 and abs(m * x + M * X) < 1e-9)
G, hb, c0 = 6.674e-11, 1.0546e-34, 2.998e8
lp2, R = hb * G / c0 ** 3, 1.6e26
mp = (hb * c0 / G) ** .5
for name, mass, d in (("two small masses", 1e-14, 2.5e-4), ("1 g over 1 m", 1e-3, 1.)):
    tide = G * mass * d ** 2 / (c0 ** 2 * R ** 3)                                  # how much a piece of the edge is stretched. Its size stays (s6_t021_pages, part 3)
    seen, flux = tide ** 2 * R ** 2 / lp2, (mass / mp) ** 2 * (d / R) ** 4
    print(f"      {name}: a piece of the edge is stretched by {tide:.1e}; ripples through the edge in one crossing {flux:.1e}")
    check("What the edge can learn from its shape is the number of ripples that reach it", abs(seen / flux - 1) < 1e-3 and flux < 1e-90)

print("--- 3. Different totals")
for n in (1, 2, 5, 20):
    hop = np.diag(np.ones(n - 1), 1) + np.diag(np.ones(n - 1), -1) if n > 1 else np.zeros((1, 1))
    w, v = np.linalg.eigh(hop)
    partner = abs(v[:, -1])
    joint = np.zeros((2, n + 1), complex)                                          # the thing has total 0 or 1, the partner n - 1 ... 0. Sorted by the sum
    joint[0, :n], joint[1, 1:] = partner / 2 ** .5, partner / 2 ** .5
    shows = 2 * abs((joint[0] * joint[1].conj()).sum())                            # coherence that does not change if everything is moved together
    check(f"Partner with {n} level{'s' if n > 1 else ''}: at most cos(pi/{n + 1}) of the superposition shows", abs(shows - np.cos(np.pi / (n + 1))) < 1e-9 and abs(w[-1] / 2 - np.cos(np.pi / (n + 1))) < 1e-9, f"{shows:.3f}")

print("--- 4. Which came first")


def tool(n):
    """Something someone does, with setting s and answer r: n by n, all answers together lose nothing."""
    out = {}
    for s in (0, 1):
        v = rand_unitary(2 * n)[:, :n]
        out[s] = [v[:n], v[n:]]
    return out


def first_open(A, B, psi1, psi2, x, y, a, b, W):
    """Space is in two ways: in one A acts before B, in the other after. Both branches at the end, as one vector."""
    return np.concatenate([B[y][b] @ W @ A[x][a] @ psi1, A[x][a] @ W @ B[y][b] @ psi2])


best, one_way = 0., 0.
for _ in range(400):
    n = 4
    A, B, W = tool(n), tool(n), rand_unitary(n)
    q = rng.uniform()
    p1, p2 = [np.sqrt(z) * (lambda v: v / np.linalg.norm(v))(rng.normal(size=n) + 1j * rng.normal(size=n)) for z in (q, 1 - q)]
    p = np.array([[[[np.linalg.norm(first_open(A, B, p1, p2, x, y, a, b, W)) ** 2 for b in (0, 1)] for a in (0, 1)] for y in (0, 1)] for x in (0, 1)])
    best = max(best, sum(p[x, y, y, x] for x in (0, 1) for y in (0, 1)) / 4)
    alone = lambda u, v: np.array([[[[np.linalg.norm(first_open(A, B, u, v, x, y, a, b, W)) ** 2 for b in (0, 1)] for a in (0, 1)] for y in (0, 1)] for x in (0, 1)])
    in_one, in_other = alone(p1, 0 * p2), alone(0 * p1, p2)                        # each way of space by itself
    one_way = max(one_way, np.ptp(in_one.sum(3), axis=1).max(), np.ptp(in_other.sum(2), axis=0).max(), abs(in_one + in_other - p).max())
check("In each way of space the one who acts first knows nothing of the other, and the odds of the two ways add up", one_way < 1e-12)
I2, SX, SZ = np.eye(2), np.array([[0, 1], [1, 0]]), np.diag([1., -1])
send = {s: [np.outer(I2[s], I2[r]) for r in (0, 1)] for s in (0, 1)}               # read what comes, send on the own setting
p1 = np.array([1, 0]) / 2 ** .5
win = sum(np.linalg.norm(first_open(send, send, p1, p1, x, y, y, x, I2)) ** 2 for x in (0, 1) for y in (0, 1)) / 4
check("So nobody wins 'guess the other's setting' more than half the time, and a half can be reached", best <= .5 + 1e-12 and abs(win - .5) < 1e-12, f"best of 400 tries {best:.3f}")


def order_question(P, Q):
    """Afterwards someone asks whether space is in the sum of the two ways. Odds of yes."""
    psi = np.array([1, 0]) / 2 ** .5
    u, v = Q @ P @ psi, P @ Q @ psi
    return np.linalg.norm(u + v) ** 2 / 2


check("But the order is really open: one question tells for sure whether the two acts commute", abs(order_question(SX, SX) - 1) < 1e-12 and order_question(SX, SZ) < 1e-12)
wait = lambda mass, d: 2.998e8 * d ** 2 / (6.674e-11 * mass)                        # until two clocks differ by the time light takes from one to the other
check("Gravity can open the order, but it takes long", wait(1, .1) / 3.156e16 > 1 and wait(1e-14, 2e-4) > 1e24, f"1 kg, 0.1 m: {wait(1, .1) / 3.156e16:.1f} billion years")
kron = lambda *f: np.linalg.multi_dot([np.eye(16)] + [np.kron(np.kron(np.kron(*g[:2]), g[2]), g[3]) for g in f])
odd = (np.eye(16) + (kron((I2, SZ, SZ, I2)) + kron((SZ, I2, SX, SZ))) / 2 ** .5) / 4        # Oreshkov, Costa and Brukner 2012. A in, A out, B in, B out
ket = lambda s, ax: np.linalg.eigh(ax)[1][:, 1 - s]
proj = lambda v: np.outer(v, v.conj())
wins = 0.
for a, b, bp, x, y in itertools.product((0, 1), repeat=5):                         # setting a of A, b of B, bp says who has to guess whom
    alice = np.kron(proj(ket(x, SZ)), proj(ket(a, SZ)))
    if bp:
        bob = np.kron(proj(ket(y, SZ)), I2 / 2)                                    # B guesses a
    else:
        bob = np.kron(proj(ket(y, SX)), proj(ket(b ^ y, SZ)))                      # A guesses b
    good = (y == a) if bp else (x == b)
    wins += good * np.trace(odd @ np.kron(alice, bob)).real / 8
check("A world in which order is not open but missing would win such a game more often than 3/4. It is not one of ours", abs(wins - (2 + 2 ** .5) / 4) < 1e-9, f"{wins:.3f}")

print("--- 5. Change instead of steps")
D = 6
h = rand_h(D)
h *= 2 / np.ptp(np.linalg.eigvalsh(h))
E, V = np.linalg.eigh(h)
start = rng.normal(size=D) + 1j * rng.normal(size=D)
start /= np.linalg.norm(start)
at = lambda t: V @ (np.exp(-1j * E * t) * (V.conj().T @ start))
far = lambda u, v: float(np.arccos(min(1., abs(np.vdot(u, v)))))                   # how well two moments can be told apart
length = lambda ts: sum(far(at(s), at(t)) for s, t in zip(ts, ts[1:]))
spread = np.sqrt((abs(V.conj().T @ start) ** 2 * E ** 2).sum() - (abs(V.conj().T @ start) ** 2 * E).sum() ** 2)
fine = np.linspace(0, 1, 2001)
check("Under one rule for all moments equal times change it by equal amounts", abs(length(fine) - spread) < 1e-4 * spread and abs(length(np.linspace(7, 8, 2001)) - spread) < 1e-4 * spread)
zeno = [1 / n for n in range(1, 3000)][::-1]
check("A past from 0 to 1 without its 0, in ever smaller steps: endlessly many steps, but the change is finite", length(zeno) <= spread + 1e-9 and length(zeno[:1500]) < .01 * spread, f"{len(zeno) - 1} steps, change {length(zeno):.3f}. The first half of them: {length(zeno[:1500]):.4f}")
check("So towards 0 it comes as close as one likes to one state", all(far(at(t), start) < 2 * spread * t + 2e-8 for t in (.1, 1e-3, 1e-5)))
run = lambda t0: length(np.linspace(np.log(t0), 0, 4001))                           # a rule that goes like 1/t is one rule for all moments by the clock ln t
check("Where ever more happens towards 0, as with a rule that goes like 1/t, the change is endless", abs(run(1e-4) / run(1e-2) - 2) < 1e-2 and abs(run(1e-8) / run(1e-4) - 2) < 1e-2, "it grows like ln(1/t)")
offsets = 1 / np.arange(1., 200.)                                                  # lives in steps of 1, each with its own first step
six = all(np.count_nonzero(abs(V.conj().T @ at(o)) > 1e-9) == D for o in offsets)
check("Lives in steps, each shifted a little: every life has a first step, there are six ways at each, and before each lies another", six and all((offsets < o).any() for o in offsets[:-1]))
u6 = [at(t) for t in (.2, .5, 1.)]
iso = start[:, None] @ np.ones((1, 1))                                             # from one way to six, by the rule
u1 = [V @ np.diag(np.exp(-1j * E * t)) @ V.conj().T @ iso[:, 0] for t in (.2, .5, 1.)]
check("A start in one of six ways, and one with one way and a first step of the rule, are the same at every moment after", np.allclose(u6, u1))
o1 = rng.dirichlet(np.ones(D))
mix = V @ np.diag(np.exp(-1j * E * .7)) @ V.conj().T @ np.diag(o1) @ (V @ np.diag(np.exp(-1j * E * .7)) @ V.conj().T).conj().T
ent = lambda r: float(-(lambda w: (w[w > 1e-13] * np.log(w[w > 1e-13])).sum())(np.linalg.eigvalsh(r)))
check("Openness stays the same under the rule. So if the room shares, it did so at every moment before, and never began to", abs(ent(mix) - ent(np.diag(o1))) < 1e-9 and ent(mix) > 0)
turns = np.sort(np.concatenate([np.arange(0, 400, .5), rng.uniform(0, .5, 4000)]))          # moments picked very unevenly
weight = np.gradient(turns)
mean = sum(w * np.outer(at(t), at(t).conj()) for t, w in zip(turns, weight)) / weight.sum()
count = sum(np.outer(at(t), at(t).conj()) for t in turns) / len(turns)
true = V @ np.diag(abs(V.conj().T @ start) ** 2) @ V.conj().T
check("In an endless life the mean by change does not hang on which moments one picks", abs(mean - true).max() < .02 and abs(count - true).max() > .05, f"off by {abs(mean - true).max():.3f}. If each picked moment counted as one: {abs(count - true).max():.3f}")

print("--- 6. From many ways to few")
worst = 0.
for _ in range(200):
    U = np.linalg.eigh(rand_h(18))
    t = rng.exponential(3.)
    U = U[1] @ np.diag(np.exp(-1j * U[0] * t)) @ U[1].conj().T
    worst = max(worst, (abs(U[16:, :16]) ** 2).sum() / 16)
check("After any time at all, the odds to be found in the small room are at most the ratio of the ways", worst <= 2 / 16 + 1e-12, f"largest {worst:.4f}, ratio {2 / 16}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
