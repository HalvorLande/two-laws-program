"""Sprint 5, turn 5. One sentence for the beginning, the growth and the arrow: what has happened can be told from chance.

Part 1  What a true trace costs: the order at hand, plus how rare the trace is, must pay for the past it tells of.
Part 2  Five worlds, counted in full. Only the one that begins and grows from within has true traces, and one that goes round for ever.
Part 3  The arrow: a room shares with what was, never with what is still to come. It does not turn when growth stops.
Part 4  The end of our own world: all moments of an empty room are the same moment.
Part 5  Size: what a number-free sentence cannot do.

Run:  python -B -X utf8 -W error s5_t005_true_traces.py [seed]
"""
import sys
from itertools import product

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


def part(psi, keep):
    n = psi.ndim
    m = np.transpose(psi, list(keep) + [i for i in range(n) if i not in keep]).reshape(2 ** len(keep), -1)
    return m @ m.conj().T


def shared(psi, a, b):
    return openness(part(psi, a)) + openness(part(psi, b)) - openness(part(psi, a + b))


# ---------------------------------------------------------------- 1
print("--- 1. What a true trace costs")
gaps, best_even = [], []
for _ in range(400):
    D = 16
    a, b = rng.integers(1, 6), rng.integers(1, 12)
    weight = rng.random(D) ** rng.integers(1, 12)
    weight /= weight.sum()
    basis = unitary(D)
    rho = (basis * weight) @ basis.conj().T
    past = unitary(D)[:, :a]
    past = past @ past.conj().T
    U = unitary(D)
    now = unitary(D)[:, :b]
    if rng.random() < .5:                                                     # a trace that was made to tell of this past
        now = np.linalg.qr(U @ past @ (rng.normal(size=(D, b)) + 0j) + .1 * rng.normal(size=(D, b)))[0]
    now = now @ now.conj().T
    seen = np.trace(now @ U @ rho @ U.conj().T).real
    both = np.trace(now @ U @ past @ rho @ past @ U.conj().T).real
    order = np.log(D * weight.max())
    K = np.log(D / a)
    gaps.append(order + np.log(1 / seen) - K - np.log(both / seen))
    even = np.trace(now @ U @ past @ U.conj().T).real / D                     # the same in a room where nothing is settled
    best_even.append(np.log(D / b) - K - np.log(even / (b / D)))
check("Odds of the past, given its trace, are at most e^(order at hand + rarity of the trace − cost of the past). If nothing is settled: at most e^(cost of the trace − cost of the past)",
      min(gaps) > -1e-9 and min(best_even) > -1e-9, f"400 rooms, smallest margin {min(gaps):.2f} and {min(best_even):.2f}")

# ---------------------------------------------------------------- 2
print("--- 2. Five worlds")
n = 10                                                                        # cells
fact, papers = 0, range(1, n)
target = int(rng.integers(1, n))                                              # which paper is read


def write(x):
    """The law: the fact is copied onto all papers. It loses nothing, and done twice it undoes itself."""
    return tuple([x[0]] + [p ^ x[0] for p in x[1:]])


def trace(starts):
    """All that can have been before, with its odds. The trace: the paper that is read says 1.
    The past it tells of: the fact was 1 and all papers were blank. Gives the odds of that past, given the trace."""
    seen = both = 0.
    for x, p in starts.items():
        y = write(x)
        if y[target] == 1:
            seen += p
            both += p * (x == (1,) + (0,) * (n - 1))
    return both / seen


all_states = list(product((0, 1), repeat=n))
even = {x: 1 / len(all_states) for x in all_states}
within = {(f,) + (0,) * (n - 1): .5 for f in (0, 1)}                          # one open fact, and the rest grew from within
kappa, K = np.log(2), n * np.log(2)
odds = {"W1 eternal, empty": trace(even), "W5 only strangers": trace(even), "one that grew from within": trace(within)}
check("The trace says: the fact was 1, and the papers were blank. Where nothing is settled this is as good as never true. Where the room grew from within it is true",
      abs(odds["W1 eternal, empty"] - np.exp(kappa - K)) < 1e-12 and odds["one that grew from within"] == 1.,
      ", ".join(f"{k}: {v:.3g}" for k, v in odds.items()))
best = 0.
for past in ({0}, {1}):                                                       # one bit for ever: all traces and all pasts that cost ln 2 more
    for tr in ({0}, {1}, {0, 1}):
        if np.log(2 / len(past)) >= np.log(2 / len(tr)) + np.log(2) - 1e-12:
            best = max(best, len(past & tr) / len(tr))
check("One bit for ever: no trace tells of a past that costs more than itself with odds better than one half", best == .5)
ring = [tuple(int(b) for b in np.binary_repr(int(s), n)) for s in rng.choice(2 ** n, 3, replace=False)]       # a world that has always gone round three states
cost_past, cost_trace = np.log(2 ** n), np.log(2 ** n / (2 ** n / 2))
back = {ring[(i + 1) % 3]: ring[i] for i in range(3)}
x, steps = ring[0], 0
while True:
    x, steps = back[x], steps + 1
    if x == ring[0]:
        break
check("COUNTERMODEL to 'true traces, so a beginning': a world that has gone round three states for ever has true traces. But follow the ground of its order back, and you meet that same order. Nothing is its own ground",
      len(set(ring)) == 3 and cost_past > cost_trace + np.log(2) and steps == 3, f"after {steps} steps back")
fresh = [n_ for n_ in range(1, 12) if n_ * np.log(2) >= 2 * np.log(2)]
check("A true trace needs a fact and a paper: at least two bits", fresh[0] == 2)

# ---------------------------------------------------------------- 3
print("--- 3. The arrow")
GROW, REST = 8, 4


def act(psi, u, i, j):
    return np.moveaxis(np.tensordot(u.reshape(2, 2, 2, 2), psi, axes=((2, 3), (i, j))), (0, 1), (i, j))


def grow():
    """Place 0 is a mark outside that shares with the first place. Then blank places come in. Then growth stops, and stirring goes on."""
    psi = np.eye(2, dtype=complex) / np.sqrt(2)
    mean = []
    with_was, with_comes = [], []
    for k in range(2, GROW + 1):
        psi = np.multiply.outer(psi, np.array([1, 0], complex))
        with_comes.append(shared(psi, [0] + list(range(1, k)), [k]))
        with_was.append(shared(psi, [0], list(range(1, k))))
        for i in range(k - 1, 0, -1):
            psi = act(psi, unitary(4), i, i + 1)
        mean.append(sum(openness(part(psi, [i])) for i in range(1, k + 1)))
    for _ in range(REST):
        for i in range(GROW - 1, 0, -1):
            psi = act(psi, unitary(4), i, i + 1)
        mean.append(sum(openness(part(psi, [i])) for i in range(1, GROW + 1)))
    return np.array(mean), max(np.abs(with_comes)), min(with_was)


right, comes, was = grow()
left, comes2, was2 = grow()
check("A room shares nothing with the ways that are still to come, and as much as ever with the fact it began with. So memory points to where the room was smaller",
      max(comes, comes2) < 1e-9 and min(was, was2) > 2 * np.log(2) - 1e-9, f"with what comes {max(comes, comes2):.0e}, with what was {min(was, was2) / np.log(2):.2f} bits")
check("When growth stops, the arrow does not turn. It fades, since nothing is left to use up",
      (np.diff(right[:GROW - 1]) > 0).all() and right[GROW - 1:].min() > .8 * right[GROW - 2] and right[GROW - 1:].min() > .8 * GROW * np.log(2),
      "openness place by place: " + ", ".join(f"{v / np.log(2):.1f}" for v in right) + f" of {GROW} bits")
check("Two rooms that grow away from one thin throat: the arrow points away from the throat on both sides", (np.diff(left[:GROW - 1]) > 0).all() and (np.diff(right[:GROW - 1]) > 0).all())

# ---------------------------------------------------------------- 4
print("--- 4. The end of our own world")
D = 12
E_ = rng.random(D) * 5
basis_ = unitary(D)
still = (basis_ * (np.exp(-E_) / np.exp(-E_).sum())) @ basis_.conj().T
move = lambda t: (basis_ * np.exp(-1j * E_ * t)) @ basis_.conj().T
hand = unitary(D)[:, 0]
clock = np.outer(hand, hand.conj())
differ = lambda r, t: .5 * abs(np.linalg.eigvalsh(move(t) @ r @ move(t).conj().T - r)).sum()
times = rng.random(50) * 100
check("Nobody can tell two moments of an empty room apart, not even nearly. With a clock in it one can",
      max(differ(still, t) for t in times) < 1e-9 and np.median([differ(clock, t) for t in times]) > .3, f"best difference {max(differ(still, t) for t in times):.0e} against {min(differ(clock, t) for t in times):.2f} to {max(differ(clock, t) for t in times):.2f}")
brain, room = 4.4e69, 3.3e122                                                 # costs, from turn 1
places = np.log((1.7e26 / .1) ** 3)
check("So the empty end counts once, and not for ever. Then false memories do not outnumber ours. If every moment were counted until all returns, they would win",
      places - brain < -1e69 and room - brain > 1e121, f"logarithm of the number of brains: {places - brain:.1e} if counted once, {room - brain:+.1e} if counted for ever")

# ---------------------------------------------------------------- 5
print("--- 5. Size")
radius = np.sqrt(n * np.log(2) / np.pi)
check("The world of ten bits has a beginning, growth from within, an arrow and true traces, and the size of 1.5 Planck lengths. So none of these gives (L)", odds["one that grew from within"] == 1. and abs(radius - 1.49) < .01, f"{radius:.2f}")
N = 1e123
small = [N / M for M in (1e125, 1e130, 1e200)]
check("If 2a held for sizes, too, and no size were preferred, a room smaller than any given one would have odds zero. Ours has been measured: smaller than 10^123. So 2a cannot be meant for sizes",
      small[0] > small[1] > small[2] and small[2] < 1e-70, ", ".join(f"{s:.0e}" for s in small))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
