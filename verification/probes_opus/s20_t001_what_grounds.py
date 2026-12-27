"""Sprint 20, turn 1 (Opus). M3: when is a rule a ground for the state of a room?

A GROUNDING F gives each rule the state that the rule alone is a ground for. Three demands:
  (S) nothing is its own ground: in a closed room without a start F depends on the rule and on nothing else       2a, 2c
  (N) names are no ground: rename the ways so that all odds stay the same, and F is renamed along                  1a, 2a
      By Wigner such renamings are the unitary ones (N1) and the ones with a mirror, psi -> psi* (N2).
  (P) parts that never touched share nothing, and each is as if alone: F(H1 + H2) = F(H1) x F(H2)                   2c
THEOREM. For a lossless rule on D ways, (S), (N), (P) leave only F = 1/D: all ways alike.
Proof. Two levels with the gap x: H' = diag(0, x). Swap the levels, mirror, and move the zero of energy: H' again. So F(H') = 1/2 (N).
Let H have levels i, k with E_i - E_k = x. Beside H', the ways |i,0> and |k,x> have the same energy, so swapping them renames
nothing that the rule can tell (N). With (P): p_i /2 = p_k /2.                                                               qed
The same with U = exp(-iH) and gaps on a circle. For reversible rooms of the everyday kind (permutations) a ring clock does it alone.

Part 1  Names alone do not do it: five groundings and what each of them fails.
Part 2  The theorem, tested.
Part 3  Ring clock: every permutation of up to 6 ways looks like standing still, in other names.
Part 4  Each demand is needed: what is left if one is dropped.
Part 5  What a rule brings about: log D_out - S(E(1/d_in)).
Part 6  Attack (a): a lossy rule grounds order in an endless room. What pays for it?
Part 7  Attack (b): the one vector that the rule leaves alone.
Part 8  Attack (c): the rule itself has no ground. What does that cost?
Part 9  Without a start the weighing of moments drops out of "ends".

Run:  python -B -X utf8 -W error s20_t001_what_grounds.py [seed]
"""
import sys
from itertools import permutations
from math import comb, gcd, log

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def haar(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def herm(n):
    g = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (g + g.conj().T) / 2


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-13]
    return float(-(p * np.log(p)).sum())


def dist(a, b):
    return np.abs(np.linalg.eigvalsh(a - b)).sum() / 2


def by_levels(weight):
    def F(H):
        e, V = np.linalg.eigh(H)
        w = weight(e)
        return (V * (w / w.sum())) @ V.conj().T
    return F


# ---------------------------------------------------------------- Part 1
print("\nPart 1. Five groundings that depend on the rule alone")
beta = .8
two_ends = lambda e: ((e < e.min() + 1e-9) * 1.0) / (e < e.min() + 1e-9).sum() + ((e > e.max() - 1e-9) * 1.0) / (e > e.max() - 1e-9).sum()
F = {
    "all alike": by_levels(lambda e: np.ones(len(e))),
    "lowest level": by_levels(lambda e: (e < e.min() + 1e-9) * 1.0),
    "warm (beta)": by_levels(lambda e: np.exp(-beta * (e - e.min()))),
    "lowest + highest": by_levels(two_ends),
    "lonely levels": by_levels(lambda e: 1 + ((e[:, None] - e[None, :]) ** 2).mean(1)),
}
one = np.eye


def fails(G):
    n1 = n2 = zero = parts = 0
    for _ in range(12):
        a, b = int(rng.integers(2, 5)), int(rng.integers(2, 4))
        H, K, W = herm(a), herm(b), haar(a)
        n1 = max(n1, dist(G(W @ H @ W.conj().T), W @ G(H) @ W.conj().T))
        zero = max(zero, dist(G(H + 1.7 * one(a)), G(H)))
        n2 = max(n2, dist(G(-H.conj()), G(H).conj()))               # psi -> psi*: e^{-iHt} becomes e^{-i(-H*)t}
        parts = max(parts, dist(G(np.kron(H, one(b)) + np.kron(one(a), K)), np.kron(G(H), G(K))))
    return [x > 1e-7 for x in (n1, zero, n2, parts)]


table = {k: fails(G) for k, G in F.items()}
names = ("N1 names", "zero of energy", "N2 mirror", "P parts")
for k, v in table.items():
    H = np.diag([0, .4, 1.0, 2.3])
    print(f"      {k:17s} order at 4 levels {log(4) - entropy(F[k](H)):.2f}   fails: {', '.join(n for n, x in zip(names, v) if x) or 'nothing'}")
check("Names alone leave order without a start: the rule tells its own levels apart, and 'the lowest', 'the lonely ones' are all covariant",
      not any(table[k][0] or table[k][1] for k in F))
check("Only 'all alike' passes everything. 'Lowest' and 'warm' fail the mirror, 'lowest + highest' and 'lonely' fail the parts",
      table["all alike"] == [False] * 4 and table["lowest level"][2] and table["warm (beta)"][2] and table["lowest + highest"][3]
      and table["lonely levels"][3] and not table["warm (beta)"][3] and not table["lowest + highest"][2] and not table["lonely levels"][2])

# ---------------------------------------------------------------- Part 2
print("\nPart 2. The theorem")
ok = True
for x in rng.normal(size=50) * 3:
    H2 = np.diag([0, x]).astype(complex)
    X = np.array([[0, 1], [1, 0]])
    ok &= np.allclose(-(X @ H2.conj() @ X) + x * one(2), H2)
check("Two levels: swap, mirror, move the zero, and the rule is the same again. So neither level is preferred", ok)


def freedom(levels, circle):
    """Dimension of the set of weights p on the levels that pass (N) for the joint room with every two-level room of a matching gap."""
    D = len(levels)
    rows = []
    for i in range(D):
        for k in range(D):
            if i == k:
                continue
            x = levels[i] - levels[k]
            joint = [(levels[j] + b * x, j) for j in range(D) for b in (0, 1)]
            for s in range(2 * D):
                for r in range(s):
                    gap = joint[s][0] - joint[r][0]
                    if circle:
                        gap = (gap + np.pi) % (2 * np.pi) - np.pi
                    if abs(gap) < 1e-9:
                        row = np.zeros(D)
                        row[joint[s][1]] += 1
                        row[joint[r][1]] -= 1
                        rows.append(row)
    return D - np.linalg.matrix_rank(np.array(rows))


check("Random rules with 2 to 7 levels, with time that flows and with time in steps: one solution is left, all ways alike",
      all(freedom(rng.normal(size=d), False) == 1 and freedom(rng.uniform(0, 2 * np.pi, d), True) == 1 for d in range(2, 8) for _ in range(5)))
H = herm(3)
e, V = np.linalg.eigh(H)
x = e[2] - e[0]
J = np.kron(H, one(2)) + np.kron(one(3), np.diag([0, x]))
a, b = np.kron(V[:, 2], [1, 0]), np.kron(V[:, 0], [0, 1])
swap = one(6) - np.outer(a - b, (a - b).conj())
check("The swap of |i,0> and |k,x> is a renaming that the joint rule does not notice", np.allclose(swap @ J @ swap.conj().T, J) and np.allclose(swap @ swap.conj().T, one(6)))

# ---------------------------------------------------------------- Part 3
print("\nPart 3. A ring clock beside a room that goes round")
seen, good = 0, True
for n in range(1, 7):
    for pi in permutations(range(n)):
        N, powers = 1, [tuple(range(n))]
        while True:
            nxt = tuple(pi[y] for y in powers[-1])
            if nxt == powers[0]:
                break
            powers.append(nxt)
        N = len(powers)
        # W: (x, k) -> (pi^k x, k).  Is  W o (stand still, clock) = (pi, clock) o W ?
        good &= all(powers[(k + 1) % N][x] == pi[powers[k][x]] for x in range(n) for k in range(N))
        seen += 1
check("(rule, clock) = (stand still, clock) in other names, for every permutation of up to 6 ways. So 'the one that stands still' is a name, too",
      good, f"{seen} rules. Standing still has all ways alike (N1), a ring clock has no first mark (N1), then (P)")
D = 5
V = haar(D)
U7 = (V * np.exp(2j * np.pi * rng.integers(0, 7, D) / 7)) @ V.conj().T
C = np.roll(one(7), 1, axis=0)
Wq = sum(np.kron(np.linalg.matrix_power(U7, k), np.diag(one(7)[k])) for k in range(7))
check("The same for a quantum rule that comes back after 7 ticks", np.allclose(Wq @ np.kron(one(D), C) @ Wq.conj().T, np.kron(U7, C)))

# ---------------------------------------------------------------- Part 4
print("\nPart 4. Is each demand needed?")
fr = lambda a, b: (a + b * np.sqrt(2)) % 1.0                         # angles in turns, a rational, b an integer
sets = [[(rng.integers(0, 8) / 8, int(rng.integers(-3, 4))) for _ in range(int(rng.integers(2, 5)))] for _ in range(40)]
wt = lambda s: np.exp(-.3 * np.array([b for _, b in s])) / np.exp(-.3 * np.array([b for _, b in s])).sum()
ok = all(np.allclose(wt([(p[0] + q[0], p[1] + q[1]) for p in s for q in t]), np.outer(wt(s), wt(t)).ravel()) for s in sets for t in sets[:10])
near = (fr(99, -70), fr(0, 0))
check("Without the mirror (N2), with time in steps: only wild groundings survive. Angle a + b sqrt 2, weight e^(-0.3 b), keeps N1 and P",
      ok and abs(near[0] - near[1]) < .006, f"two rules {abs(near[0] - near[1]):.4f} turns apart get weights 1 : e^21. Whoever asks that near rules give near odds is rid of them")
check("Without the mirror (N2), with time that flows: a temperature shared by all endless rooms passes N1 and P", table["warm (beta)"] == [False, False, True, False],
      "that nothing else does, if near rules give near odds, is proved on paper; 'lowest level' is its cold end")
check("Without the parts (P): 'lonely levels' is smooth, blind to names, to the zero and to the mirror, and brings order", log(4) - entropy(F["lonely levels"](np.diag([0, .4, 1., 2.3]))) > .02)
v1, v2 = herm(2), herm(2)
e1, e2 = np.linalg.eigh(v1)[1], np.linalg.eigh(v2)[1]
stack = []
for ev in (e1, e2):                                                   # states on the pair {|i,0>, |k,x>} that commute with each of two tiny couplings
    s = ev @ np.diag([1, -1]) @ ev.conj().T
    stack.append(np.kron(s, one(2)) - np.kron(one(2), s.T))
check("Whoever does not grant names that mix the two rooms can use a coupling as weak as one likes: two such couplings leave only 'alike'",
      4 - np.linalg.matrix_rank(np.vstack(stack), tol=1e-9) == 1, "needs: near rules give near odds")
go = np.empty(1024, int)                                              # way = fact * 512 + nine papers. A lossless rule with a circle of three
ring3 = [512, 512 + 256 + 7, 5]                                       # fact 1 and all papers blank -> first paper says 1 -> something else -> back
others = np.setdiff1d(np.arange(1024), ring3)
go[others] = rng.permutation(others)
go[ring3] = ring3[1:] + ring3[:1]
says = lambda y: (y >> 8) & 1 == 1                                    # the trace: the first paper says 1
on_circle = [y for y in ring3 if says(go[y])]
everywhere = [y for y in range(1024) if says(go[y])]
check("Without (S), a circle of 3 ways out of 1024 is its own ground: the trace 'a tick ago the fact was 1 and all was blank' is true for sure",
      len(set(go)) == 1024 and on_circle == [512] and everywhere.count(512) == 1 and len(everywhere) == 512, f"odds {1 / len(on_circle):.0f}, chance 1/{len(everywhere)}")

# ---------------------------------------------------------------- Part 5
print("\nPart 5. What a rule brings about, whatever was there before")


def brought(E, d_in):
    out = E(one(d_in) / d_in)
    return log(len(out)) - entropy(out)


def birth(d, D):
    V = haar(D)[:, :d]
    return lambda r: V @ r @ V.conj().T


U = haar(6)
coin = [haar(6) for _ in range(4)]
q = .3
cool = lambda r: (1 - q) * r + q * np.trace(r) * np.diag([1.0, 0, 0, 0, 0, 0])
vals = {"stir (lossless)": brought(lambda r: U @ r @ U.conj().T, 6), "coin among stirs": brought(lambda r: sum(c @ r @ c.conj().T for c in coin) / 4, 6),
        "stranger with 3 ways": brought(lambda r: np.kron(r, one(3) / 3), 6), "one way -> 6": brought(birth(1, 6), 1), "2 ways -> 6": brought(birth(2, 6), 2),
        "cooling": brought(cool, 6)}
check("Stirring, tossing coins and strangers bring none. Growth from d to D ways brings log(D/d). Cooling brings some",
      max(abs(vals[k]) for k in ("stir (lossless)", "coin among stirs", "stranger with 3 ways")) < 1e-9 and abs(vals["one way -> 6"] - log(6)) < 1e-9
      and abs(vals["2 ways -> 6"] - log(3)) < 1e-9 and vals["cooling"] > .1, ", ".join(f"{k} {v:.3f}" for k, v in vals.items()))
b1, b2 = birth(2, 4), birth(4, 12)
check("For growth without loss it adds up step by step", abs(brought(lambda r: b2(b1(r)), 2) - log(2) - log(3)) < 1e-9)

# ---------------------------------------------------------------- Part 6
print("\nPart 6. Attack (a): a lossy rule in an endless room")
n = 1024
fall = np.array([rng.integers(0, max(x, 1)) for x in range(n)])       # every state above 2 falls to a lower one
fall[:3] = [1, 2, 0]                                                  # and at the bottom three go round
x = np.arange(n)
for _ in range(400):
    x = fall[x]
stay = np.bincount(x, minlength=n)
check("Every state falls onto the same circle of three. So the rule alone grounds log(1024/3) of order, for ever and without a start", set(np.flatnonzero(stay)) == {0, 1, 2},
      f"order {log(1024 / 3):.2f}. The claim 'only a start grounds order' needs that nothing is lost")
M, r = 12, 3                                                          # the room has r bits, a closed ring of M slots has blanks
hist = []
for trial in range(200):
    room, ring = rng.integers(0, 2 ** r), [0] * M
    row = []
    for tick in range(40):
        room, ring[tick % M] = ring[tick % M], room                   # one lossless rule: swap with the slot, turn the ring
        row.append(room)
    hist.append(row)
hist = np.array(hist)
dirty = (hist != 0).mean(0)
check("In a closed whole the blanks run out: a room cooled by 12 blank slots is clean for 12 ticks, and then its own dirt is back", dirty[:M].max() == 0 and dirty[M] > .7,
      f"dirty at tick 13 with odds {dirty[M]:.2f}")
big = haar(24)
out = (big @ (one(24) / 24) @ big.conj().T).reshape(4, 6, 4, 6).trace(axis1=1, axis2=3)
check("And if the whole has no ground for its blanks (theorem), the room in it has none either: 1/d", np.allclose(out, one(4) / 4),
      "cooling for ever takes new settled ways at each tick, so a room so far without bound (against 'pasts', step 2)")

# ---------------------------------------------------------------- Part 7
print("\nPart 7. Attack (b): the one vector that the rule leaves alone")
V, ang = haar(4), np.array([0, 1.0, 2.2, 4.0])
rule = lambda c: (V * np.exp(1j * (ang + c))) @ V.conj().T
fixed = lambda U: V[:, np.argmin(abs(np.diag(V.conj().T @ U @ V) - 1))]
rho = haar(4) @ np.diag([.4, .3, .2, .1]) @ one(4)
rho = rho @ rho.conj().T
same = np.allclose(rule(0) @ rho @ rule(0).conj().T, rule(-2.2) @ rho @ rule(-2.2).conj().T)
check("U and cU do the same to every state, and leave another vector alone. So 'the fixed vector' is a name (1a)", same and abs(np.vdot(fixed(rule(0)), fixed(rule(-2.2)))) < 1e-9)

# ---------------------------------------------------------------- Part 8
print("\nPart 8. Attack (c): the rule has no ground")
g = (1 + 5 ** .5) / 2
ico = np.array([[0, s1, s2 * g] for s1 in (1, -1) for s2 in (1, -1)])
ico = np.vstack([ico, ico[:, [2, 0, 1]], ico[:, [1, 2, 0]]]) / (1 + g * g) ** .5      # 12 directions, exact means up to degree 5
paulis = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
ok, row = True, []
for m in range(1, 6):
    tot = 0
    for v in ico:
        q1 = (one(2) + np.einsum("i,ijk->jk", v, paulis)) / 2
        big = np.ones((1, 1))
        for _ in range(m):
            big = np.kron(big, q1)
        tot = tot + big / 12
    once = tot if m == 1 else once
    S = entropy(tot)
    row.append(m * log(2) - S)
    ok &= abs(S - log(m + 1)) < 1e-9
check("m places born one by one by ONE rule that nobody knows, all rules alike: openness log C(m+k-1, k-1) and not m log k (k = 2)", ok,
      "order " + ", ".join(f"{v:.2f}" for v in row) + f" for m = 1 to 5, full {5 * log(2):.2f}")
share = {m: 1 - log(comb(m + 3, 3)) / (m * log(4)) for m in (1, 10, 100, 10 ** 4)}
check("The missing ground is paid once: about (k-1) log m in all, while order grows like m log k", share[1] < 1e-12 and share[10 ** 4] > .998,
      "share of full order, k = 4: " + ", ".join(f"m = {m}: {v:.3f}" for m, v in share.items()))
check("With a new unknown rule at every step there is none. So what grounds order is that the rule stays the same (2a), not which rule it is", 
      abs(3 * log(2) - entropy(np.kron(np.kron(once, once), once))) < 1e-9 and row[2] > .6, f"three births: order 0 against {row[2]:.2f} with one and the same rule")

# ---------------------------------------------------------------- Part 9
print("\nPart 9. 'ends' without weighing the moments")
D, s = 6, 4
U = haar(D)
Us = np.linalg.matrix_power(U, s)
Q1, Q2 = haar(D), haar(D)
A, E = Q1[:, :2] @ Q1[:, :2].conj().T, Q2[:, :3] @ Q2[:, :3].conj().T
B = one(D) - A
hist = lambda X, r: np.trace(E @ Us @ X @ r @ X @ Us.conj().T).real   # X at the earlier moment, E now
chance = hist(A, one(D) / D) / (hist(A, one(D) / D) + hist(B, one(D) / D))
starts = haar(D)
worst, given = 0, []
for kind in range(6):
    w = rng.exponential(size=40) ** 4
    w /= w.sum()
    num = den = 0
    for t in range(40):
        Ut = np.linalg.matrix_power(U, t)
        for j in range(D):                                            # nothing says which way it was: all alike
            r = np.outer(Ut @ starts[:, j], (Ut @ starts[:, j]).conj()) / D
            num, den = num + w[t] * hist(A, r), den + w[t] * (hist(A, r) + hist(B, r))
    worst = max(worst, abs(num / den - chance))
    nn = dd = 0
    for t in range(40):
        v = np.linalg.matrix_power(U, t) @ starts[:, 0]
        r = np.outer(v, v.conj())
        nn, dd = nn + w[t] * hist(A, r), dd + w[t] * (hist(A, r) + hist(B, r))
    given.append(nn / dd)
check("If nothing says which path the endless room is on, every weighing of its moments gives chance, even or not", worst < 1e-12, f"6 weighings, largest difference {worst:.0e}")
check("If the path is taken as given (its own ground), the weighing matters", np.ptp(given) > 1e-3, "odds " + ", ".join(f"{v:.3f}" for v in given) + f", chance {chance:.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
