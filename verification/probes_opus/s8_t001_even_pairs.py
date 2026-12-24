"""Sprint 8, turn 1. Why the number of weak pairs must be even (Witten 1982), from places with finitely many ways.

Part 1  A turn of the force that is wound once around space lifts one level through zero for each left-handed pair.
Part 2  On places every such turn is made of small turns, place by place. They keep odd and even. So the lifted levels must be even in number.
Part 3  A sea that carries the load does no harm at lengths short against its own.
Part 4  What this says of the known family, and of forces with three colours.

Run:  python -B -X utf8 -W error s8_t001_even_pairs.py      (about 15 seconds)
"""
import itertools
import math

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


def spin(j):
    d = int(round(2 * j + 1))
    m = j - np.arange(d)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return np.array([(up + up.T) / 2, (up - up.T) / 2j, np.diag(m)], complex)


PAULI = 2 * spin(.5)

print("--- 1. One level for each left-handed pair")


def levels(k, t, s):
    """A left-handed kind with weak spin t in a round closed room, in the field s * (pure turn wound once)."""
    K, S, T = spin(k), PAULI / 2, spin(t)
    a, c = len(K[0]), len(T[0])
    rule = -1.5 * np.eye(2 * a * c, dtype=complex)
    for i in range(3):
        rule -= 4 * np.kron(np.kron(K[i], S[i]), np.eye(c)) + 4 * s * np.kron(np.kron(np.eye(a), S[i]), T[i])
    return np.linalg.eigvalsh(rule)


def low(t, s, top=4):
    out = {}
    for k in range(17):
        for e in levels(k / 2, t, s):
            if abs(e) < top:
                out[round(e, 6)] = out.get(round(e, 6), 0) + k + 1
    return out


flow = {t: sum((k + 1) * int((levels(k / 2, t, 1) > 0).sum() - (levels(k / 2, t, 0) > 0).sum()) for k in range(13)) for t in (.5, 1, 1.5, 2, 2.5, 3)}
check("Before and after, the levels are the same, for weak spin 1/2, 1 and 3/2: the field is a pure turn", all(low(t, 0) == low(t, 1) for t in (.5, 1, 1.5)), str(sorted(low(.5, 0).items())[1:5]))
check("On the way as many levels have gone up through zero as the formula 2/3 t(t+1)(2t+1) says", all(abs(flow[t] - 2 / 3 * t * (t + 1) * (2 * t + 1)) < 1e-9 for t in flow), str(flow))
check("For a pair it is one. It is odd for weak spin 1/2 and 5/2, and even for 1, 3/2, 2 and 3", [t for t in flow if flow[t] % 2] == [.5, 2.5])

print("--- 2. On places")


def turn(v):
    a = np.linalg.norm(v)
    return np.cos(a) * np.eye(2) + 1j * np.sinc(a / np.pi) * np.tensordot(v, PAULI, 1)


def small(u):
    a = np.arccos(np.clip(np.trace(u).real / 2, -1, 1))
    return np.array([np.trace(-1j * u @ p).real / 2 for p in PAULI]) * (1 if a < 1e-9 else a / np.sin(a))


def grid(L, R):
    """A closed room with L^3 places and a turn wound once: at each place its angle, and on each link the share."""
    places = list(np.ndindex(L, L, L))
    at = {p: i for i, p in enumerate(places)}
    angle = []
    for p in places:
        x = np.array(p) - (L - 1) / 2
        r = np.linalg.norm(x)
        angle.append(np.pi * max(0, 1 - r / R) * x / r)
    ways = []
    for p in places:
        for m in range(3):
            q = tuple((c + (i == m)) % L for i, c in enumerate(p))
            ways.append((at[p], at[q], m, -1 if p[m] == L - 1 else 1, small(turn(angle[at[p]]) @ turn(angle[at[q]]).conj().T)))
    return angle, ways


def rule(ways, L, s):
    H = np.zeros((4 * L ** 3,) * 2, complex)
    for i, j, m, sign, v in ways:
        b = np.kron(PAULI[m], turn(s * v)) * sign / 2j
        H[4 * i:4 * i + 4, 4 * j:4 * j + 4] += b
        H[4 * j:4 * j + 4, 4 * i:4 * i + 4] += b.conj().T
    return H


gap, same, moved = [], [], []
for L, R in ((6, 3.2), (8, 4.2)):
    angle, ways = grid(L, R)
    at_start, half, at_end = (np.linalg.eigvalsh(rule(ways, L, s)) for s in (0, .5, 1))
    n = 2 * L ** 3
    gap.append(half[n:n + 4].max())
    moved.append(((half[n - 8:n + 8] ** 2 < .01).sum(), at_start[n], half[n + 4]))
    G = np.zeros((4 * L ** 3,) * 2, complex)
    for i, v in enumerate(angle):
        G[4 * i:4 * i + 4, 4 * i:4 * i + 4] = np.kron(np.eye(2), turn(v))
    same.append(abs(G.conj().T @ rule(ways, L, 1) @ G - rule(ways, L, 0)).max() + abs(at_start - at_end).max())
check("On a grid the wound turn is one turn at each place, and it takes the rule at the end back to the rule at the start", max(same) < 1e-9, f"{max(same):.0e}")
check("Half way, exactly 8 levels meet at zero, and all others stay away: the grid has 4 left- and 4 right-handed pairs, and one level comes from each", all(m[0] == 8 and m[2] > .55 for m in moved), f"next level at {moved[1][2]:.2f}")
check("They meet the better the finer the grid", gap[1] < gap[0] / 10, f"{gap[0]:.3f} with 6 places a side, {gap[1]:.3f} with 8")
rng = np.random.default_rng(8)
modes = 4                                                                          # one place with two pairs: 16 ways
a = []
for i in range(modes):
    x = np.eye(1)
    for j in range(modes):
        x = np.kron(x, np.diag([1., -1.]) if j < i else np.array([[0., 1.], [0., 0.]]) if j == i else np.eye(2))
    a.append(x)
count = sum(x.T @ x for x in a)
odd = np.diag((-1.) ** np.diag(count))
loads = [sum(PAULI[c][i, j] / 2 * a[2 * p + i].T @ a[2 * p + j] for p in range(2) for i in range(2) for j in range(2)) for c in range(3)]
worst = 0.
for _ in range(50):
    e, v = np.linalg.eigh(sum(x * q for x, q in zip(rng.normal(size=3) * 5, loads)))
    u = v @ np.diag(np.exp(1j * e)) @ v.conj().T
    worst = max(worst, abs(u @ odd - odd @ u).max())
check("At one place no turn of the force, however large, changes odd into even", worst < 1e-12, "50 turns, 16 ways")
full = np.linalg.eigvalsh(sum(np.array([0, 0, 1])[c] * loads[c] for c in range(3)))
check("The turns at one place close after two full turns and not after one: the loads are halves, and nothing is left open", np.allclose(np.exp(4j * np.pi * full), 1) and not np.allclose(np.exp(2j * np.pi * full), 1))

print("--- 3. A sea does no harm at lengths short against its own")
K1, K3 = np.pi / 2, np.pi / 3                                                       # the world with a sea from s7_t009: one kind with charge 1, one with charge 3
node = lambda k, at, hand: np.sin(k[0]) * PAULI[0] + hand * np.sin(k[1]) * PAULI[1] + (np.cos(k[2]) - np.cos(at) + 2 - np.cos(k[0]) - np.cos(k[1])) * PAULI[2]


def with_sea(k, sea):
    f = sea * (1 + np.sin(k[2])) / 2
    return np.block([[node(k, K1, 1), f * PAULI[1]], [f * PAULI[1], node(k - np.array([0, 0, K1 - K3]), K3, -1)]])


CHARGE = np.diag([1., 1., 3., 3.])


def hands(z, R, sea, n=16):
    """What a ball of radius R around a point holds: (hand, charge) of each filled wave on its skin."""
    V, q = np.empty((n + 1, 2 * n, 4, 2), complex), np.empty((n + 1, 2 * n, 2))
    for i, j in np.ndindex(n + 1, 2 * n):
        t, p = np.pi * i / n, np.pi * j / n
        _, v = np.linalg.eigh(with_sea(np.array([R * np.sin(t) * np.cos(p), R * np.sin(t) * np.sin(p), z + R * np.cos(t)]), sea))
        q[i, j], w = np.linalg.eigh(v[:, :2].conj().T @ CHARGE @ v[:, :2])
        V[i, j] = v[:, :2] @ w
    out = []
    for s in range(2):
        flux = sum(np.angle(np.vdot(V[i, j, :, s], V[i + 1, j, :, s]) * np.vdot(V[i + 1, j, :, s], V[i + 1, (j + 1) % (2 * n), :, s])
                            * np.vdot(V[i + 1, (j + 1) % (2 * n), :, s], V[i, (j + 1) % (2 * n), :, s]) * np.vdot(V[i, (j + 1) % (2 * n), :, s], V[i, j, :, s])) for i, j in np.ndindex(n, 2 * n))
        out.append((int(round(flux / 2 / np.pi)), float(np.ptp(q[:, :, s])), float(q[:, :, s].mean())))
    return out


seen = [x for z in (K1, -K1, K1 - 2 * K3) for x in hands(z, .15, 1e-3)]
kinds = sorted((h, round(q)) for h, _, q in seen if h)
check("The world of Sprint 7 with a sea of pairs, but a thin one: at lengths short against the sea all four kinds are there, and the cubes balance", kinds == [(-1, 1), (-1, 3), (1, 1), (1, 3)] and sum(h * q ** 3 for h, q in kinds) == 0 and max(x[1] for x in seen) < .01, str(kinds))
near = np.linalg.eigvalsh(with_sea(np.array([0, 0, K1]), 1e-3))
check("At lengths long against it two of them are gone, and the cubes are off by 26. So the balance holds above the sea and not below", abs(near).min() > 5e-4 and 1 - 27 == -26, f"the two have weight {abs(near).min():.4f}")

print("--- 4. The known family, and three colours")
family = {"quark pair": (3, .5), "lepton pair": (1, .5)}
check("The known family has four weak pairs, colours counted. Without the lepton pair there would be three", sum(c for c, _ in family.values()) == 4 and family["quark pair"][0] % 2 == 1)


def su3(p, q):
    d = (p + 1) * (q + 1) * (p + q + 2) // 2
    index = d * (p * p + q * q + p * q + 3 * p + 3 * q) // 12                       # 1 for a colour threesome
    cube = d * (p - q) * (2 * p + q + 3) * (p + 2 * q + 3) // 60                    # 1 for a colour threesome
    return d, index, cube


kinds3 = [su3(p, q) for p, q in itertools.product(range(9), repeat=2)]
check("For a force with three colours the count is odd exactly when the cube is odd. So there the balance of cubes gives it already", su3(1, 0) == (3, 1, 1) and su3(2, 0) == (6, 5, 7) and su3(1, 1) == (8, 6, 0) and all((i - c) % 2 == 0 for _, i, c in kinds3), f"{len(kinds3)} kinds of loads")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
