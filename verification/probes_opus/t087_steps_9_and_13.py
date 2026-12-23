"""Turn 87 (Opus). Steps 9 and 13: does the chain deliver every hypothesis of the theorem by Guido and Longo?

1. Hidden labels: a charge that can be made in pairs has finitely many of them.
2. How many identical particles fit into one state.
3. Only finitely many kinds of charge fit under a given bound. Two tempting shortcuts fail.
4. A kind of charge cannot change gradually, so a moving charge is still the same charge.
5. The mirror image has the same energy.
   Which hypothesis comes from where.

Run: python -B -X utf8 -W error verification/probes_opus/t087_steps_9_and_13.py
"""
import itertools
import math

import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(87)

# ---------------------------------------------------------------- 1
print("1. Hidden labels")


def spin(d):
    """Generators of rotations on d hidden states."""
    j = (d - 1) / 2
    m = j - np.arange(d)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(m).astype(complex)]


def unitary(d):
    return np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))[0]


def neutral(generators):
    """All states of a charge and an opposite charge that no generator changes. The hidden states of the opposite charge are named in a random way."""
    d = len(generators[0])
    names = unitary(d)
    rows = np.concatenate([np.kron(g, np.eye(d)) + np.kron(np.eye(d), names @ -g.conj() @ names.conj().T) for g in generators])
    _, size, basis = np.linalg.svd(rows)
    return [v.conj().reshape(d, d) for v in basis[np.sum(size > 1e-9) :]]


count, spread, swap, rotations = [], [], [], []
for d in (2, 3, 4, 5, 7):
    u = unitary(d)
    states = neutral([u @ g @ u.conj().T for g in spin(d)])
    pair = states[0]
    x, y, z = spin(d)
    rotations.append(np.max(np.abs(x @ y - y @ x - 1j * z)))
    count.append(len(states))
    spread.append(np.ptp(np.linalg.svd(pair, compute_uv=False) ** 2) + abs(np.linalg.svd(pair, compute_uv=False)[0] ** 2 - 1 / d))
    # charge 1 and pair (2, 3): how likely is it that 1 and 2 are found as a neutral pair, with 3 left over as the charge?
    change = np.einsum("ab,cb->ac", pair, pair.conj())
    swap.append(np.max(np.abs(change - np.eye(d) / d)))
check("a neutral pair is spread evenly over the hidden states: each has weight 1/d", set(count) == {1} and max(spread + rotations) < 1e-12)
check("so a charge can change its partner, with amplitude 1/d", max(swap) < 1e-12)


def endless(cutoff, k=0.75):
    """The same for a hidden label without end (a unitary family of states 0, 1, 2, ...), cut off for the computer. Largest weight of a neutral pair."""
    n = np.arange(cutoff - 1)
    up = np.diag(np.sqrt((n + 1) * (n + 2 * k)), -1)
    known = cutoff - 1                                                         # leave out the equations that the cut-off spoils
    every = [e.reshape(cutoff, cutoff) for e in np.eye(cutoff**2)]
    energy = np.diag(np.arange(cutoff) + k)
    rows = [np.stack([part(g @ e - e @ g).reshape(-1) for e in every], axis=1) for g, part in ((up, lambda m: m[:, :known]), (up.T, lambda m: m[:known]), (energy, lambda m: m))]
    size, basis = np.linalg.svd(np.concatenate(rows))[1:]
    v = basis[np.sum(size > 1e-9) :]
    family = np.max(np.abs((up.T @ up - up @ up.T - 2 * energy)[:known, :known])) < 1e-9
    return len(v) if family else 0, np.max(np.abs(v[0]) ** 2)


tops = [endless(c) for c in (4, 8, 16)]
check("with endlessly many hidden states the even spread cannot add up to one: no neutral pair, so such a charge can never be made", all(t[0] == 1 and abs(t[1] * c - 1) < 1e-9 for t, c in zip(tops, (4, 8, 16))), f"weight of each state {', '.join(f'{t[1]:.3f}' for t in tops)} for 4, 8, 16 states")

# ---------------------------------------------------------------- 2
print("\n2. How many fit into one state")


def places(n, labels, sign):
    """Number of states of n identical particles in one and the same place, with a hidden label. sign -1: the total state changes sign under exchange."""
    size = labels**n
    total = np.zeros((size, size))
    for order in itertools.permutations(range(n)):
        inversions = sum(order[i] > order[j] for i in range(n) for j in range(i + 1, n))
        moved = np.zeros((size, size))
        for index, digits in enumerate(itertools.product(range(labels), repeat=n)):
            moved[int(np.ravel_multi_index([digits[i] for i in order], (labels,) * n)), index] = 1
        total += (sign**inversions) * moved
    return int(np.linalg.matrix_rank(total / math.factorial(n)))


table = {d: [places(n, d, -1) for n in (1, 2, 3, 4)] for d in (1, 2, 3)}
check("with the minus sign, at most d particles fit into one state. Only without a hidden label is it one", all(table[d] == [math.comb(d, n) for n in (1, 2, 3, 4)] for d in table), f"{table}")
check("with the plus sign there is no limit", min(places(n, d, 1) for n in (1, 2, 3, 4) for d in (1, 2, 3)) >= 1)
mean = []
for d in (1, 2, 3, 5):
    exchange = np.zeros((d * d, d * d))
    for a, b in itertools.product(range(d), repeat=2):
        exchange[b * d + a, a * d + b] = 1
    mean.append(abs(np.trace(exchange.reshape(d, d, d, d), axis1=0, axis2=2) / d - np.eye(d) / d).max())
check("seen from outside, an exchange has the size 1/d and one clear sign", max(mean) < 1e-14)

# ---------------------------------------------------------------- 3
print("\n3. Finitely many kinds of charge")


def entropy(p):
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))


def told_apart(q, p):
    use = q > 0
    return float(np.sum(q[use] * np.log(q[use] / p[use]))) if np.all(p[use] > 0) else math.inf


worst = math.inf
for _ in range(3000):
    n = rng.integers(2, 9)
    q, p = rng.dirichlet(np.full(n, rng.choice([0.2, 1, 5]))) + 1e-12, rng.dirichlet(np.full(n, rng.choice([0.2, 1, 5]))) + 1e-12
    q, p = q / q.sum(), p / p.sum()
    event = rng.random(n) < 0.5
    if event.any():
        worst = min(worst, math.log(p[event].sum()) + (told_apart(q, p) + math.log(2)) / q[event].sum())
check("what a state shows with probability a, the vacuum shows with probability at least exp(-(c + ln 2) / a)", worst >= 0, f"3000 random pairs, the closest misses the bound by a factor {math.exp(worst):.2f}")

REACH = 24


def fluctuation(rate):
    """Charge of a region in the vacuum when pairs across its edge come and go: difference of two Poisson numbers."""
    x = np.arange(4 * REACH)
    poisson = np.exp(-rate + x * math.log(rate) - np.array([math.lgamma(i + 1) for i in x]))
    full = np.correlate(poisson, poisson, "full")
    middle = len(full) // 2
    return full[middle - REACH : middle + REACH + 1]


bound, naive, growth = [], [], []
for rate in (0.1, 0.5, 2.0):
    one = fluctuation(rate)
    c = told_apart(np.roll(one, 1)[1:], one[1:])                               # one unit of one kind of charge is added
    for kinds in (1, 2, 3, 5, 8):
        top = one.max() ** kinds                                               # most likely outcome of all labels together
        next_to = one[REACH + 1] * one[REACH] ** (kinds - 1)                    # the vacuum shows the same labels, but with one unit of one kind more
        bound.append(math.log(next_to) >= -(c + math.log(2)) / top and kinds * next_to <= 1 and math.log(kinds) <= (c + math.log(2)) / top)
        naive.append(kinds <= math.exp(c))
        growth.append(top >= math.exp(-kinds * entropy(one)))
check("so the vacuum shows a label of its own for each kind, each with at least this probability. They add up to at most one, so the number of kinds is limited", all(bound))
check("shortcut 1 fails: 'kinds that can be told apart are at most exp(c)'. The vacuum itself is full of them (Casini's point)", not all(naive), f"{naive.count(False)} of {len(naive)} cases break it")
check("finite entropy gives such a label: the most likely one has at least probability exp(-entropy)", all(growth))
two = np.outer(fluctuation(0.5), fluctuation(0.5))
check("each further kind adds its share of entropy, so endlessly many kinds would need endless entropy on one side of a cut", abs(entropy(two) - 2 * entropy(fluctuation(0.5))) < 1e-9 and entropy(fluctuation(0.5)) > 1)
fine = []
for step in (0.1, 0.01, 0.001):
    x = np.arange(-12, 12, step)
    vacuum = np.exp(-x * x / 2) * step / math.sqrt(2 * math.pi)
    moved = [told_apart(np.exp(-((x - q) ** 2) / 2) * step / math.sqrt(2 * math.pi), vacuum) for q in (0.3, 0.301, 1.0)]
    fine.append((entropy(vacuum), max(abs(m - q * q / 2) for m, q in zip(moved, (0.3, 0.301, 1.0)))))
check("shortcut 2 fails: a bound c alone is not enough. A smoothly spread charge allows a continuum of kinds, but its entropy has no limit", max(f[1] for f in fine) < 1e-6 and min(fine[i + 1][0] - fine[i][0] for i in range(2)) > 2, f"entropy {', '.join(f'{f[0]:.1f}' for f in fine)} for ever finer readings")


def told_by_side(shape, stretch=1.0, end=None):
    """Charged state of a free current, seen from the half line x > 0 or from the piece between 0 and `end`: pi x sum of weight(x) x density^2."""
    x = np.linspace(0, 60, 600001)
    density = stretch * shape(stretch * x)
    weight = x if end is None else np.clip(x * (end - x) / end, 0, None)
    return math.pi * np.sum(weight * density**2) * (x[1] - x[0])


bump = lambda x: np.exp(-((x - 5) ** 2)) * (1 + 0.3 * np.sin(3 * x))
values = [told_by_side(bump, s) for s in (0.5, 1.0, 1.7, 3.0)]
check("a boost of the charge does not change how well its own side can tell it from the vacuum, and a smaller region tells less", np.ptp(values) < 1e-6 * values[0] and told_by_side(bump, 1.0, 12.0) < values[0], f"c = {values[1]:.3f} at every speed")

# ---------------------------------------------------------------- 4
print("\n4. No gradual change")
back = []
for m in (1, 2, 3, 4, 5):
    for step in itertools.permutations(range(m)):
        kind = 0
        for _ in range(math.factorial(m)):
            kind = step[kind]
        back.append(kind == 0)
check("if repeated small steps meet only m kinds, then m! of them lead back to the first kind", all(back), f"all {len(back)} ways to permute up to 5 kinds")

# ---------------------------------------------------------------- 5
print("\n5. The mirror image")
n = 6
basis = unitary(n)
energies = np.sort(rng.uniform(1, 3, size=n))
hamiltonian = basis @ np.diag(energies) @ basis.conj().T
turn = unitary(n)
evolve = lambda h, t: (lambda w, v: (v * np.exp(1j * w * t)) @ v.conj().T)(*np.linalg.eigh(h))
mirrored = lambda t: turn @ evolve(hamiltonian, -t).conj() @ turn.conj().T      # antiunitary: also takes the complex conjugate
plain = lambda t: turn @ evolve(hamiltonian, -t) @ turn.conj().T                # an ordinary unitary mirror
spectrum = lambda shift: np.sort(np.linalg.eigvalsh((shift(1e-4) - shift(-1e-4)) / 2e-4 / 1j))
check("a mirror that turns time round and phases too gives the same energies. Without the phases they would be negative, against step 6", np.max(np.abs(spectrum(mirrored) - energies)) < 1e-6 and np.max(spectrum(plain)) < 0)

# ---------------------------------------------------------------- bookkeeping
print("\n   Which hypothesis comes from where")
hypotheses = {
    "observables in separate regions do not disturb each other": ["V1"],
    "one vacuum, and nothing splits off": ["V3", "vac"],
    "large regions are put together from small ones": ["parts"],
    "from any region the vacuum reaches everything": ["vac", "parts", 11],
    "flows of flat sides move all regions as boosts do": [11],
    "the charge fits into a bounded region": ["short"],
    "it can be anywhere": [11],
    "finitely many hidden states": ["vac", "short"],
    "a moved charge is the same charge": ["C1", "V3", 11],
}
extra = {13: {"only one sign is left for a full turn": [12]}}
listed = {9: {11, "C1", "V1", "V3", "vac", "short", "parts"}, 13: {11, 12, "C1", "V1", "V3", "vac", "short", "parts"}}
got = {9: set(sum(hypotheses.values(), []))}
got[13] = got[9] | set(sum(extra[13].values(), []))
for what, needs in {**hypotheses, **extra[13]}.items():
    print(f"      {what}: {', '.join(map(str, needs))}")
check("every hypothesis has a source, and the sources are what the two pages list for steps 9 and 13", got == listed and all(hypotheses.values()))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
