"""Sprint 19, turn 4 (Opus). C1: what the set 3-4-5-0 on a line can and cannot show.

Waves on a line: n kinds to the left with charges a, n to the right with charges b, sum a^2 = sum b^2. A local operator is a list l of whole numbers (how often each wave is made).
 Turning number (left minus right squares) l*l, exchange sign (-1)^(l*l), charge t.l. Two lists commute at a distance up to the sign (-1)^(l*l l'*l'), and pass each other with l*l'.
CLAIM. There are n pairs (u_i, v_i) of such lists, all orthogonal, u_i*u_i = 1, v_i*v_i = -1, that make up the whole lattice, with charge(u_i) = charge(v_i).
 So the same operators, with the same charges and signs, are those of n ordinary kinds that have the same charge on both sides. Left and right charges differ only by strong forces.
 Why: t* (t with the right side turned) has length 0, so it lies in its own complement. The complement divided by t* is again such a lattice, smaller by one pair. (Known list of indefinite unimodular lattices.)

Part 1 The change of variables, for six sets.  Part 2 The gapping terms are the ordinary mass terms.  Part 3 The dimension of every allowed term.
Part 4 Gemini's cell (turn 3): which of its terms can make a gap on a line, all charges, and the test for a sea.

Run:  python -B -X utf8 -W error s19_t004_disguise.py
"""
import itertools

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Ordinary kinds in disguise")


def find(L, R, box):
    n = len(L)
    t, eta = np.array(L + R), np.array([1] * n + [-1] * n)
    g = np.array(list(itertools.product(range(-box, box + 1), repeat=2 * n)))
    sq, q = (g * g) @ eta, g @ t
    for want in ([1] + [0] * (n - 1), [1, 1] + [0] * (n - 2)):
        U, V = ({c: g[(sq == s) & (q == c)] for c in set(want)} for s in (1, -1))
        for X in (U, V):
            for c in X:
                X[c] = X[c][np.argsort((X[c] ** 2).sum(1), kind="stable")][:4000]

        def go(i, us, vs):
            if i == n:
                return us, vs
            A, B = U[want[i]], V[want[i]]
            for w in us + vs:
                A, B = A[(A * eta) @ w == 0], B[(B * eta) @ w == 0]
            for u in A[:12]:
                for v in B[(B * eta) @ u == 0][:12]:
                    r = go(i + 1, us + [u], vs + [v])
                    if r:
                        return r

        r = go(0, [], [])
        if r:
            return want, np.array(r[0] + r[1])


def minors(l):
    l = np.array(l)
    return int(np.gcd.reduce([round(np.linalg.det(l[:, list(c)])) for c in itertools.combinations(range(l.shape[1]), len(l))]))


sets = [([3, 4], [5, 0], 3), ([1, 7], [5, 5], 3), ([1, 8], [4, 7], 9), ([1, 1, 1, 1], [2, 0, 0, 0], 1), ([2, 2, 1], [3, 0, 0], 2), ([2, 3, 6], [7, 0, 0], 3)]
found, ok = {}, True
for L, R, box in sets:
    n, (want, W) = len(L), find(L, R, box)
    eta = np.diag([1] * n + [-1] * n)
    ok &= (W @ eta @ W.T == eta).all() and abs(round(np.linalg.det(W))) == 1 and (W @ np.array(L + R) == np.array(want * 2)).all()
    found[tuple(L + R)] = want, W
    print(f"     {L} | {R}: ordinary charges {want}, left lists {W[:n].tolist()}, right lists {W[n:].tolist()}")
check("Six sets that differ left and right are ordinary kinds in other variables. Checked in whole numbers: signs, passing, charges, and nothing left out", ok)

print("--- 2. The gapping terms")
want, W = found[3, 4, 5, 0]
eta = np.array([1, 1, -1, -1])
mass = [W[0] - W[2], W[1] - W[3]]
ww = [np.array([1, -2, 1, 2]), np.array([2, 1, -2, 1])]
null = lambda ls: all((a * eta) @ b == 0 for a in ls for b in ls)
check("The two ordinary mass terms are neutral, can be fixed together, and leave one single lowest state (common factor 1)", null(mass) and all(l @ [3, 4, 5, 0] == 0 for l in mass) and minors(mass) == 1, f"{[l.tolist() for l in mass]}")
check("The same holds for the pair (1,-2,1,2), (2,1,-2,1) known from the literature", null(ww) and all(l @ [3, 4, 5, 0] == 0 for l in ww) and minors(ww) == 1)

print("--- 3. Which allowed terms are strong at long lengths?")
g = np.array(list(itertools.product(range(-6, 7), repeat=4)))
t = np.array([3, 4, 5, 0])
use = g[(g @ t == 0) & ((g * g) @ eta == 0) & (abs(g).sum(1) > 0)]
dims = (use ** 2).sum(1) / 2
check("Nearly free 3-4-5-0: the strongest neutral term without spin has dimension 5, far above 2. So these waves stay light by themselves", dims.min() == 5, f"{(dims == 5).sum()} terms with dimension 5, next {np.sort(np.unique(dims))[1]:.0f}")
M = np.array(ww, float)                                                              # the two terms are orthogonal and of equal length also in the plain sense
y = np.log(5 / 2) / 2
boost = np.eye(4) + (np.exp(-y) - 1) * M.T @ M / 10 + (np.exp(y) - 1) * (M * eta).T @ (M * eta) / 10
moved = M @ boost
check("Forces between the mirror waves can bring both terms down to dimension 2 together: a stretch by e^y with y = ln(2.5)/2 = 0.46. Weak forces cannot", np.allclose(boost @ np.diag(eta) @ boost.T, np.diag(eta)) and np.allclose((moved ** 2).sum(1) / 2, 2), f"dimensions {np.round((moved ** 2).sum(1) / 2, 6).tolist()}")

print("--- 4. The cell of turn 3")
cell = {"O1 as built (1,-2;1,0)": [1, -2, 1, 0], "O2 (-2,-1;2,+1)": [-2, -1, 2, 1], "O2 (-2,-1;2,-1)": [-2, -1, 2, -1], "O1 with two neutral ones (1,-2;1,2)": [1, -2, 1, 2]}
turning = {n: int((np.array(l) ** 2) @ eta) for n, l in cell.items()}
check("O1 in the cell has no partner f0 and so has turning number 4, spin 2. On a line it cannot make a gap by itself. With two f0 it can", turning["O1 as built (1,-2;1,0)"] == 4 and all(v == 0 for n, v in turning.items() if "built" not in n), str(turning))

S, F = 3, 4
pairs = [(0, 1), (1, 2), (0, 2)]
idx = lambda s, f: 4 * s + f
terms = [(complex(1 + .31 * a - .17 * p[0] + .23 * b, .19 * (a - b)), [(idx(a, 0), 1), (idx(p[0], 1), 0), (idx(p[1], 1), 0), (idx(b, 2), 1)]) for a in range(S) for p in pairs for b in range(S)]
rng = np.random.default_rng(19)
for p in pairs:
    for s4 in range(S):
        for r in pairs:
            for s0 in range(S):
                for d in (0, 1):
                    terms.append((complex(rng.normal(0, .4), rng.normal(0, .4)), [(idx(p[0], 0), 0), (idx(p[1], 0), 0), (idx(s4, 1), 0), (idx(r[0], 2), 1), (idx(r[1], 2), 1), (idx(s0, 3), d)]))
st = np.arange(4096)
occ = (st[:, None] >> np.arange(12)) & 1
H = np.zeros((4096, 4096), complex)
for c, ops in terms:
    s, sg, live = st.copy(), np.ones(4096), np.ones(4096, bool)
    for m, d in reversed(ops):
        live &= ((s >> m) & 1) == 1 - d
        sg *= (-1.) ** (((s[:, None] >> np.arange(12)) & 1)[:, :m].sum(1))
        s = s ^ (1 << m)
    i = np.flatnonzero(live)
    H[s[i], i] += c * sg[i]; H[i, s[i]] += np.conj(c) * sg[i]
charge = occ @ np.tile([3, 4, 5, 0], 3) - 18
hub = -1.5 * sum(occ[:, idx(s, 0)] * occ[:, idx(s, 1)] for s in range(S)) - 1.2 * sum(occ[:, idx(a, 3)] * occ[:, idx(b, 3)] for a, b in pairs)
low = {}
for q in np.unique(charge):
    i = np.flatnonzero(charge == q)
    low[int(q)] = np.linalg.eigvalsh(H[np.ix_(i, i)] + np.diag(hub[i]))[:2]
order = sorted(low, key=lambda q: low[q][0])
print("     lowest level by charge: " + ", ".join(f"Q = {q:+d}: {low[q][0]:.3f}" for q in order[:6]))
check("Turn 3's number for Q = 0 comes out again", abs(low[0][0] + 14.3165) < 1e-3 and abs(low[0][1] - low[0][0] - 1.3443) < 1e-3)
gap_all = low[order[1]][0] - low[order[0]][0]
check("Q = 0 is the lowest over all charges. But the next level has another charge, and lies much closer than the gap inside Q = 0", order[0] == 0 and gap_all < .5 * (low[0][1] - low[0][0]), f"Q = {order[1]:+d} at {gap_all:.3f}, against {low[0][1] - low[0][0]:.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
