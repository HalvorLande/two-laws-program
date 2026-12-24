"""Sprint 5, turn 33. A second fresh reader read the pages as they were mended in turn 31. Each find is checked here, and so is each repair.

Part 1  Heat: "has not met before" is the wrong condition. "Shares nothing yet" is the right one.
Part 2  Heat in a growing room: what is open place by place = what has come in open + what is shared.
Part 3  The rule as a ground. If it is none for what a step brings forth, there is never any order, and 0h fails in every world.
        If it is one for what it only lets stand, an eternal room can have order for ever. So: a ground for what it brings about, and not for what it keeps.
Part 4  A constant step leaves no account, whatever state it brings out. So 0h excludes it without asking which state is preferred.
Part 5  Shrink: order must be counted by the most likely way.
Part 6  Numbers: how long the first room lasted, and how exactly a trace must be kept in the last room.

Run:  python -B -X utf8 -W error s5_t033_second_reader.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def H(p):
    p = np.asarray(p, float).reshape(-1)
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


def each(p):
    return [H(p.sum(tuple(j for j in range(p.ndim) if j != i))) for i in range(p.ndim)]


print("--- 1. Who meets")
p = np.zeros((2, 2, 2))
p[0, 0, 0] = p[1, 1, 1] = .5                                                       # a fair bit C, copied to A and then to B, which have never met
q = np.zeros_like(p)
for c in (0, 1):
    q[c, c, c ^ c] = .5                                                            # A and B meet for the first time: B becomes A xor B
shared = each(p)[1] + each(p)[2] - H(p.sum(0))
check("Two that have never met, but have a past in common, can lower the heat", sum(each(p)) == 3 and sum(each(q)) == 2 and shared == 1, "from 3 bits to 2; they shared 1")
lost, free = -9., 9.
for _ in range(400):
    k = int(rng.integers(2, 4))
    x = rng.dirichlet(np.ones(2 ** k) * .3).reshape((2,) * k)
    go = rng.permutation(2 ** k)
    y = np.zeros(2 ** k)
    y[go] = x.reshape(-1)
    y = y.reshape((2,) * k)
    lost = max(lost, sum(each(x)) - sum(each(y)) - (sum(each(x)) - H(x)))
    apart = np.ones(1)
    for _ in range(k):
        apart = np.multiply.outer(apart, rng.dirichlet(np.ones(2)))
    apart = apart.reshape((2,) * k)
    z = np.zeros(2 ** k)
    z[go] = apart.reshape(-1)
    free = min(free, sum(each(z.reshape((2,) * k))) - sum(each(apart)))
check("A meeting lowers it by at most what those who meet share. If they share nothing yet, it cannot fall", lost < 1e-9 and free > -1e-9, "400 meetings of each kind")

print("--- 2. A growing room")
off = 0.
for _ in range(60):
    state, came = np.ones(1).reshape((1,)), 0.
    for _ in range(6):
        if rng.random() < .5:
            new = np.array([1., 0.])                                               # from within
        else:
            new = np.array([.5, .5])                                               # a stranger
            came += 1
        state = np.multiply.outer(state, new)
        flat = state.reshape(-1)
        state = flat[rng.permutation(len(flat))].reshape(state.shape)              # all is stirred
        together = H(state)
        off = max(off, abs(together - came), abs(sum(each(state)) - came - (sum(each(state)) - together)))
check("What is open place by place = what has come in open + what is shared", off < 1e-9)

print("--- 3. The rule as a ground")


def grow(D, k):
    q, r = np.linalg.qr(rng.normal(size=(D * k, D)) + 1j * rng.normal(size=(D * k, D)))
    return q * (np.diag(r) / abs(np.diag(r)))


def order(rho):
    w = np.linalg.eigvalsh(rho)
    return np.log2(len(rho)) - H(w)


mean, one = np.zeros((8, 8), complex), None
for i in range(6000):
    v = np.ones((1, 1), complex)
    for D in (1, 2, 4):
        v = grow(D, 2) @ v
    mean += v @ v.conj().T / 6000
    one = v @ v.conj().T if i == 0 else one
check("If the rule tells nothing, all rules count alike, and there is no order after any number of steps. With one rule the room is in order", order(mean) < .01 and abs(order(one) - 3) < 1e-9, f"{order(mean):.4f} against {order(one):.0f} bits")
rule = np.array([0, 2, 3, 1])                                                      # one state stays, three go round
weights = np.array([.7, .1, .1, .1])
moves = [m for m in __import__("itertools").permutations(range(4)) if all(m[rule[i]] == rule[m[i]] for i in range(4))]
stays = all(np.allclose(weights[list(m)], weights) for m in moves)
check("An eternal room: the rule tells the state that stays from those that go round. So uneven weights can stand for ever, with order", np.allclose(weights[rule], weights) and stays and .6 < 2 - H(weights) < .7, f"{2 - H(weights):.2f} bits; {len(moves)} moves keep the rule")
within, mixed = [], []
for _ in range(100):
    v, w, D = np.ones((1, 1), complex), np.ones((1, 1), complex), 1
    for k in rng.integers(2, 4, size=3):
        v = grow(D, k) @ v                                                         # from within: the rule gives it all
        w = np.kron(w, np.eye(k) / k) if rng.random() < .5 or D == 1 else np.kron(w, np.diag(np.eye(k)[0]))
        u = grow(D * k, 1)
        w, D = u @ w @ u.conj().T, D * k                                           # here at least the first comes from outside
    within.append(abs(order(v @ v.conj().T) - np.log2(D)))
    mixed.append(np.log2(D) - order(w))
check("Whatever the rule is, a room that has grown from within holds all the order it can. With strangers it never does", max(within) < 1e-9 and min(mixed) > .99, "100 rules")
stand = []
for _ in range(200):
    a = rng.random()
    w = np.array([a, *[(1 - a) / 3] * 3])
    stand.append(np.allclose(w[rule], w))
lossless = []
for _ in range(100):
    u = grow(4, 1)
    lossless.append(np.abs(u @ (np.eye(4) / 4) @ u.conj().T - np.eye(4) / 4).max())
check("But the rule lets every such weight stand, and any rule without loss lets the even one stand. So it does not say which", all(stand) and max(lossless) < 1e-12 and 2 - H(np.full(4, .25)) == 0, "200 weights, 100 rules")
new = [abs(order(np.outer(v := grow(1, 4)[:, 0], v.conj())) - 2) for _ in range(20)]
check("A step that brings new ways forth does say which: it puts them in one state, and no other", max(new) < 1e-9)

print("--- 4. The constant step")
def tells(step):
    """A fact of two ways is put into a blank room of four, and then the step comes. How much the room then tells of the fact, in bits."""
    joint = np.zeros((2, 4))
    for c in (0, 1):
        joint[c, c] = .5                                                           # the account, before the step
    joint = joint @ step                                                           # row = from, column = to
    return H(joint.sum(0)) + H(joint.sum(1)) - H(joint)


constant = [tells(np.tile(rng.dirichlet(np.ones(4) * .3), (4, 1))) for _ in range(50)]
keeps = [tells(np.eye(4)[rng.permutation(4)]) for _ in range(50)]
check("After a constant step the room tells nothing of the fact, whatever state it brings out. After a step without loss it tells all", max(constant) < 1e-12 and min(keeps) > 1 - 1e-12, "50 steps of each kind")

print("--- 5. Shrink")
D, d = 1024, 1
w = np.full(D, .5 / (D - 1))
w[0] = .5
by_openness, by_likeliest = 2. ** (np.log2(D) - H(w)) * d / D, D * w.max() * d / D
check("Counted by openness the bound can fail. Counted by the most likely way it holds", w[0] > 10 * by_openness and w[0] <= by_likeliest + 1e-12, f"chance {w[0]:.1f}; {by_openness:.3f} against {by_likeliest:.1f}")

print("--- 6. Numbers")
lp, eV = 1.616e-35, 1.2209e28
last, now = 1.65e26 / lp, 1.4e26 / lp
R0 = np.sqrt(2e11 / np.pi)
hold = lambda R: np.pi * R ** 2
quarter, sixth = np.log(hold(last) / hold(R0)) / 4, np.log(hold(last) / hold(R0)) / 6
T = (3 / (8 * np.pi * R0 ** 2) * 30 / (np.pi ** 2 * 106.75)) ** .25
smaller = (3.91 / 106.75) ** (1 / 3) * (2.35e-4 / eV) / T                          # all lengths then, against now
own = np.log(smaller * last / R0)
check("How long the first room lasted: 64 crossings if heat ruled throughout, 43 if dust did, and about 61 with our own history", abs(quarter - 64) < 1 and abs(sixth - 43) < 1 and 60 < own < 63, f"{quarter:.1f}, {sixth:.1f}, {own:.1f}")
tens = hold(last) / 2 / np.log(10)
check("A trace in the last room must be kept to one part in 10^(7 x 10^121)", 6.5e121 < tens < 7.5e121, f"{tens:.2g}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
