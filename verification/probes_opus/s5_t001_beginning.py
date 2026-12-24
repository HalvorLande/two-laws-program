"""Sprint 5, turn 1. What the laws of Sprint 4 already say about a beginning, and where they stop.

Part 1  A throat: what comes after can share at most 2 ln d with what came before, d being the number of ways of the throat.
Part 2  A room of fixed size: everything returns, and nothing tells before from after.
Part 3  Records in such a room are worthless: a false record is cheaper than the history it speaks of.
Part 4  A record needs something blank to write on. A room that grows by blank ways has an arrow, a full one has none.
Part 5  The numbers of our own universe.

Run:  python -B -X utf8 -W error s5_t001_beginning.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def openness(rho):
    e = np.linalg.eigvalsh(rho)
    e = e[e > 1e-13]
    return float(-(e * np.log(e)).sum())


# ---------------------------------------------------------------- 1
print("--- 1. A throat")


def through(D, d, lost):
    """D ways, each tied to one of D marks outside, go through a throat with d ways. 'lost' ways are left behind.
    Gives what the marks share with all that comes out."""
    v = unitary(max(D, d * lost))[:, :D]                                     # D ways into throat x left behind
    psi = v[:d * lost].reshape(d, lost, D) / np.sqrt(D)                      # throat, left behind, marks
    out = np.einsum("alm,bln->ambn", psi, psi.conj()).reshape(d * D, d * D)
    a = np.einsum("alm,blm->ab", psi, psi.conj())
    m = np.einsum("alm,aln->mn", psi, psi.conj())
    guess = sum(np.linalg.eigvalsh(D * np.einsum("al,bl->ab", psi[:, :, k], psi[:, :, k].conj()))[-1] for k in range(D)) / D
    return openness(a) + openness(m) - openness(out), guess


D = 12
shared = {d: max(through(D, d, l)[0] for l in range(int(np.ceil(D / d)), D + 1) for _ in range(3)) for d in (1, 2, 3, 4, 6)}
wide = through(D, D, 1)[0]
check("What comes out of a throat with d ways shares at most 2 ln d with what went in. With one way it shares nothing. A throat as wide as the room loses nothing",
      all(v <= 2 * np.log(d) + 1e-9 for d, v in shared.items()) and shared[1] < 1e-9 and shared[6] > .8 * 2 * np.log(6) and abs(wide - 2 * np.log(D)) < 1e-9,
      ", ".join(f"d = {d}: {v:.2f} of {2 * np.log(d):.2f}" for d, v in shared.items()))


def best_guess(D, d):
    """D alternatives, d places to go. The best that anyone can do afterwards, for every way to send them (counted, no quantum help)."""
    to = rng.integers(0, d, size=(2000, D))
    return max(len(set(t)) for t in to) / D


check("So of D alternatives before, at most d can be told apart after: the best guess is right in a share d/D of all cases",
      all(abs(best_guess(8, d) - d / 8) < 1e-12 for d in (1, 2, 3)), "d/D = 1/8, 2/8, 3/8 reached and never passed")

# ---------------------------------------------------------------- 2
print("--- 2. A room of fixed size")
N = 9                                                                         # 2 x 9 cells: all 2^18 states, one law that can be undone
rule = (int(rng.choice([30, 45, 22, 122, 54, 126])) >> np.arange(8)) & 1             # laws that stir well
half = np.arange(2 ** N)
bits = (half[:, None] >> np.arange(N)) & 1
push = (rule[4 * np.roll(bits, 1, 1) + 2 * bits + np.roll(bits, -1, 1)] << np.arange(N)).sum(1)
now, before = np.divmod(np.arange(4 ** N), 2 ** N)
step = (push[now] ^ before) * 2 ** N + now                                    # next = push(now) xor before
mirror = before * 2 ** N + now
count = bits.sum(1)
macro = count[now] * (N + 1) + count[before]                                  # what a coarse look can see
ways = np.bincount(macro, minlength=(N + 1) ** 2)
S = np.log(ways[macro])
undone = np.empty_like(step)
undone[step] = np.arange(4 ** N)
check("One law on 18 cells that never makes two states into one. The film run backwards obeys the same law", (np.sort(step) == np.arange(4 ** N)).all() and (mirror[step[mirror]] == undone).all(), f"rule {''.join(map(str, rule))}")

low = np.flatnonzero(S < np.quantile(S, .002))
low = np.union1d(low, mirror[low])
fore, back, x, y = [], [], low.copy(), low.copy()
for _ in range(25):
    fore.append(S[x].mean())
    back.append(S[y].mean())
    x, y = step[x], undone[y]
check("In a room where nothing is settled: if it is in order now, there will most likely be less order later, and there was most likely less order earlier. The two curves are the same",
      np.allclose(fore, back, atol=1e-12) and np.mean(fore[8:]) > fore[0] + 2, f"openness now {fore[0]:.2f}, 10 steps later {fore[10]:.2f}, 10 steps earlier {back[10]:.2f}, mean of all {S.mean():.2f}")

b = np.flatnonzero(macro == macro[rng.integers(4 ** N)])
in_a, in_b = np.zeros(4 ** N, bool), np.zeros(4 ** N, bool)
in_a[low], in_b[b] = True, True
check("As many histories go from order to a given state as from that state (seen in the mirror) to order: no film of the empty room tells which way it runs",
      all(abs((in_a & in_b[g_]).mean() - (in_b[mirror] & in_a[mirror][g_]).mean()) < 1e-15 for g_ in [step, step[step], step[step[step]]]))

label = -np.ones(4 ** N, int)
cycles = 0
for s0 in range(4 ** N):
    if label[s0] < 0:
        x_ = s0
        while label[x_] < 0:
            label[x_] = cycles
            x_ = step[x_]
        cycles += 1
size = np.bincount(label)
first_back = np.zeros(len(low), int)
x, waiting, t = step[low], np.ones(len(low), bool), 1
while waiting.any() and t < 50000:
    hit = waiting & np.isin(x, low)
    first_back[hit] = t
    waiting &= ~hit
    x, t = step[x], t + 1
share = size[np.unique(label[low])].sum() / len(low)
check("Order always comes back. The mean time is one over its share of the states that lie on the same films (Kac)", abs(first_back.mean() - share) < 1e-9, f"{first_back.mean():.1f} steps, 1/share {share:.1f}")

# ---------------------------------------------------------------- 3
print("--- 3. Records in a room where nothing is settled")
T = 6
start = np.flatnonzero((now == 1) & (before == 0))                            # one state: a single cell is on, long ago
true_now = start.copy()
for _ in range(T):
    true_now = step[true_now]
rows = []
for cells in (2, 4, 6, 8):
    mask = 2 ** cells - 1
    record = np.flatnonzero((now & mask) == (now[true_now[0]] & mask))        # all states that hold the same record
    past = record.copy()
    for _ in range(T):
        past = undone[past]
    rows.append((cells, len(record), int((past == start[0]).sum())))
assert step[start[0]] != start[0]
check("Of all that hold a record of an ordered past, the share that really had it is 2^(bits of the record − bits of the past). The smaller the record, the worse",
      all(n == 2 ** (2 * N - c) and k == 1 for c, n, k in rows), ", ".join(f"record of {c} bits: 1 in {n}" for c, n, _ in rows))

# ---------------------------------------------------------------- 4
print("--- 4. Something blank to write on")
cnot = np.eye(4)[[0, 1, 3, 2]].reshape(2, 2, 2, 2)
zero = np.diag([1., 0])


def written(paper):
    """A fact with even odds is copied onto a paper. How much does the paper then tell about it?"""
    joint = np.zeros((2, 2, 2, 2), complex)
    for f in (0, 1):
        for i in (0, 1):
            for j in (0, 1):
                joint[f, i ^ f, f, j ^ f] += paper[i, j] / 2
    rho = joint.reshape(4, 4)
    return openness(np.einsum("abcb->ac", joint)) + openness(np.einsum("abad->bd", joint)) - openness(rho)


warmth = [0, .5, 1, 2, 5, 10]                                                 # cost of the way that is not blank, in units of the warmth
told = [written(np.diag([1, np.exp(-k)]) / (1 + np.exp(-k))) for k in warmth]
exact = [np.log(2) - openness(np.diag([1, np.exp(-k)]) / (1 + np.exp(-k))) for k in warmth]
check("A record tells as much as the paper was blank: ln 2 − (openness of the paper). An even paper takes no record",
      np.allclose(told, exact) and told[0] < 1e-12 and told[-1] > .69 and (np.diff(told) > 0).all(), ", ".join(f"cost {k}: {v:.3f}" for k, v in zip(warmth, told)))

LAST = 10


def act(psi, u, i):
    n = psi.ndim
    psi = np.tensordot(u.reshape(2, 2, 2, 2), psi, axes=((2, 3), (i, i + 1)))
    return np.moveaxis(psi, (0, 1), (i, i + 1)) if n > 1 else psi


def places(psi):
    out = []
    for i in range(1, psi.ndim):
        m = np.moveaxis(psi, i, 0).reshape(2, -1)
        out.append(openness(m @ m.conj().T))
    return out


psi = np.eye(2, dtype=complex) / np.sqrt(2)                                   # a mark outside, and one place that shares with it
film, sums = [], [sum(places(psi))]
for n in range(2, LAST + 1):
    psi = np.multiply.outer(psi, np.array([1, 0], complex))
    turn = []
    for i in range(n - 1, 0, -1):
        u = unitary(4)
        turn.append((u, i))
        psi = act(psi, u, i)
    film.append(turn)
    sums.append(sum(places(psi)))
sums = np.array(sums)
check("A room that starts with one open bit and grows by blank places: the openness that a look at one place after the other finds grows at every step, while nothing is lost",
      (np.diff(sums) > 0).all(), ", ".join(f"{v / np.log(2):.1f}" for v in sums) + f" bits for 1 to {LAST} places")

undo = psi.copy()
for turn in film[::-1]:
    for u, i in turn[::-1]:
        undo = act(undo, u.conj().T, i)
    keep = np.moveaxis(undo, -1, 0)
    assert abs(keep[1]).max() < 1e-10
    undo = keep[0]
other = rng.normal(size=(2,) * (LAST + 1)) + 1j * rng.normal(size=(2,) * (LAST + 1))
other /= np.linalg.norm(other)
for u, i in film[-1][::-1]:
    other = act(other, u.conj().T, i)
m = np.moveaxis(other, -1, 0).reshape(2, -1)
left_open = openness(m @ m.conj().T) / np.log(2)
check("The film backwards: from exactly that state the places become blank again. From any other state the place that has to go still shares almost a whole bit, so it cannot go without loss",
      abs(abs(np.vdot(undo, np.eye(2) / np.sqrt(2))) - 1) < 1e-9 and left_open > .9, f"{left_open:.3f} bits left in the place; blank for 1 in 2^{LAST - 1} of the ways")
even = [n * np.log(2) for n in range(1, LAST + 1)]
check("If the new places come in even instead of blank, the room is full at every moment: no gap between what is open and what could be, and no record can be made",
      all(sums[n] < even[n] - 1e-6 for n in range(1, LAST)) and written(np.eye(2) / 2) < 1e-12)

# ---------------------------------------------------------------- 5
print("--- 5. Our own universe")
ell, c, hbar, kB, G, year = 1.616255e-35, 2.99792458e8, 1.054571817e-34, 1.380649e-23, 6.6743e-11, 3.156e7
H0, Om, Or = 67.4e3 / 3.0857e22, .315, 9.2e-5
OL = 1 - Om - Or
T0, mP = 2.7255, np.sqrt(hbar * c / G) * c ** 2 / kB                          # kelvin
s0 = 2 * np.pi ** 2 / 45 * 3.91 * (kB * T0 / (hbar * c)) ** 3                 # openness of light and neutrinos, per volume
room = lambda R: np.pi * (R / ell) ** 2
R_end = c / (H0 * np.sqrt(OL))
rows = []
for name, z in (("light set free", 1090.), ("today", 0.)):
    R = c / (H0 * np.sqrt(Om * (1 + z) ** 3 + Or * (1 + z) ** 4 + OL))
    rows.append((name, R, room(R), s0 * (1 + z) ** 3 * 4 * np.pi / 3 * R ** 3))
filled = lambda T, g: 4 / 3 * 2 * np.pi ** 2 / 45 * g * T ** 3 / (np.sqrt(8 * np.pi ** 3 / 90 * g) * T ** 2)     # T in Planck units: heat in the room / what the room can hold
full_at = 1 / filled(1., 106.75)
for name, T, g_ in (("one second", 1e10 / mP, 10.75), ("weak force freezes", 1.8e15 / mP, 106.75)):
    R = 1 / (np.sqrt(8 * np.pi ** 3 / 90 * g_) * T ** 2) * ell
    rows.insert(-2, (name, R, room(R), filled(T, g_) * room(R)))
rows.sort(key=lambda r: r[1])
for name, R, cap, heat in rows:
    print(f"       {name:20s} room {R:9.2e} m   can hold {cap:8.1e}   holds {heat:8.1e} of heat   share {heat / cap:7.1e}   warmth of an empty room of this size {hbar * c / (2 * np.pi * R * kB):8.1e} K")
check("The room of our universe can hold ever more, and is ever less full. Going back, it is full of heat when it is of the smallest size",
      all(a_[2] < b_[2] and a_[3] / a_[2] > b_[3] / b_[2] for a_, b_ in zip(rows, rows[1:])) and .1 < full_at < 1, f"full at {full_at:.2f} of the Planck warmth, with 107 sorts of ways")
R_ = 10 ** rng.uniform(1, 60)                                                 # any size, in Planck lengths; any number of sorts of ways
sorts = rng.uniform(1, 1e4)
T_ = (1 / (np.sqrt(8 * np.pi ** 3 / 90 * sorts) * R_)) ** .5
own = 1 / (2 * np.pi * R_)
at_full = filled(T_, sorts) / (4 / 3 * own / T_)
check("A flat room with nothing but heat is full to the share 4/3 x (warmth of an empty room of this size) / (warmth of the heat), whatever sorts of heat there are. So it is full just when the heat is as warm as the room itself",
      abs(at_full - 1) < 1e-9, f"tried at size {R_:.0e}, {sorts:.0f} sorts")
S_end, heat_now = room(R_end), rows[-1][3]
brain = 2 * np.pi * 1.5 * c * R_end / hbar
check("In the empty room at the end, a thinking thing of 1.5 kg costs 10^69, all that we see around us some 10^122. False memories win by far",
      1e69 < brain < 1e70 and 1e121 < S_end < 1e123, f"room {S_end:.1e}, brain {brain:.1e}, ratio of the costs {S_end / brain:.0e}")
wide_ = np.sqrt(heat_now / np.pi) * ell
check("If a world like ours had gone through a throat with nothing lost, the throat had to be at least as large as the edge that counts its heat",
      1e8 < wide_ < 1e10, f"radius {wide_:.1e} m for the heat in our room")
one_bit = np.sqrt(np.log(2) / np.pi)
check("The smallest room in which something is open has one bit. If area still counted there, its radius would be half a Planck length, and its own warmth a third of the Planck warmth. (L) does not hold there: only an indication",
      abs(one_bit - .47) < .01 and abs(1 / (2 * np.pi * one_bit) - .339) < .01, f"{one_bit:.2f} and {1 / (2 * np.pi * one_bit):.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
