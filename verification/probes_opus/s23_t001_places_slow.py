"""Sprint 23, turn 1 (Opus). P1(b): settled when it comes in, and stirred slowly. A bound that holds for every rule, not only for typical ones.

Let place i come in with angle a0 to the nearest state in which it is settled for itself, and let J_i(t) be the sum of the norms of all terms that touch it.
Then  largest weight of rho_i >= cos^2(a),  a = a0 + integral of J_i,  and with x = sin^2(a) <= 1 - 1/q
      order of place i >= f(a) = ln q - h(x) - x ln(q-1).
Proof: leave out the terms that touch i. The two runs drift apart by an angle of at most the integral of J_i, and the run without them keeps i settled for itself.

Part 1  The bound on random rules, also with terms that change in time and with terms between many places.
Part 2  It is sharp for every q.
Part 3  A growing room: places of different ages. Order per place >= mean of f(J x age). With steady growth at rate G per place this depends on G/J only.
Part 4  A growing row of yes-or-no's, followed exactly.
Part 5  What the bound does not say: a rule without growth can keep its order too, if it is not a stirring one.

Run:  python -B -X utf8 -W error s23_t001_places_slow.py [seed]
"""
import sys

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def order(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-15]
    return np.log(rho.shape[0]) + float((p * np.log(p)).sum())


def f(a, q=2):
    """Least order of a place whose state is at the angle a from one in which it is settled for itself."""
    x = np.sin(np.minimum(a, np.pi / 2)) ** 2
    x = np.minimum(x, 1 - 1 / q)
    h = -np.where(x > 0, x * np.log(np.maximum(x, 1e-300)), 0) - (1 - x) * np.log1p(-x)
    return np.log(q) - h - x * np.log(q - 1)


def place(psi, i, q, N):
    m = np.moveaxis(psi.reshape([q] * N), i, 0).reshape(q, -1)
    return m @ m.conj().T


def term(n):
    """Random term with norm 1."""
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    a = a + a.conj().T
    return a / np.abs(np.linalg.eigvalsh(a)).max()


def act(psi, g, i, k, q, N):
    """Apply g on the places i .. i+k-1."""
    return np.einsum("ij,ajb->aib", g, psi.reshape(q ** i, q ** k, -1)).reshape(-1)


def settled(q):
    v = rng.normal(size=q) + 1j * rng.normal(size=q)
    return v / np.linalg.norm(v)


# ---------------------------------------------------------------- 1
print("--- 1. Any rule")
margin, near = 9., 0.
for q, N, reach in ((2, 6, 2), (2, 6, 3), (3, 4, 2), (4, 3, 2)):
    for _ in range(6):
        psi = np.array([1.])
        for _ in range(N):
            psi = np.kron(psi, settled(q))
        dt, spent = .02, np.zeros(N)
        H = [(i, rng.uniform(0, 1), term(q ** reach), term(q ** reach), rng.uniform(0, 5)) for i in range(N - reach + 1)]
        for k in range(60):
            for i, J, A, B, w in H:                                                        # a rule that changes in time. The split into small acts is itself such a rule, so the bound is tested without any error of steps
                h = np.cos(w * k * dt) * A + np.sin(w * k * dt) * B
                h *= J / max(np.abs(np.linalg.eigvalsh(h)).max(), 1e-9)
                psi = act(psi, expm(-1j * dt * h), i, reach, q, N)
                spent[i:i + reach] += J * dt
            if k % 6 == 5:
                got = np.array([order(place(psi, i, q, N)) for i in range(N)])
                said = f(spent, q)
                margin = min(margin, (got - said).min())
                near = max(near, np.max(np.where(said > 0, said / got, 0)))
check("Order of a place >= f(sum of all that has touched it), for random rules on 2, 3 and 4 levels, with terms on two and three places", margin > -1e-10, f"smallest margin {margin:.4f}; the bound gives up to {near:.0%} of what is there")
q, N, worst = 2, 6, 9.
for _ in range(30):                                                                      # a place that comes in with something shared already
    psi = np.array([1.])
    for _ in range(N):
        psi = np.kron(psi, settled(q))
    psi = act(psi, expm(-1j * rng.uniform(0, .5) * term(16)), 1, 4, q, N)
    a0 = [np.arccos(np.sqrt(min(1., np.linalg.eigvalsh(place(psi, i, q, N))[-1]))) for i in range(N)]
    J, t = rng.uniform(0, 1, N - 1), .3
    H = sum(np.kron(np.kron(np.eye(2 ** i), J[i] * term(4)), np.eye(2 ** (N - 2 - i))) for i in range(N - 1))
    psi = expm(-1j * t * H) @ psi
    touch = np.concatenate([[0], J]) + np.concatenate([J, [0]])
    worst = min(worst, min(order(place(psi, i, q, N)) - float(f(a0[i] + t * touch[i])) for i in range(N)))
check("The same when it shares something at the start: the angles add up", worst > -1e-10, f"smallest margin {worst:.4f}")

# ---------------------------------------------------------------- 2
print("--- 2. Sharp")
gap = 0.
for q in (2, 3, 5):
    a, b = np.zeros(q * q), np.zeros(q * q)
    a[0] = 1
    b[[k * (q + 1) for k in range(1, q)]] = (q - 1) ** -.5
    H = np.outer(a, b) + np.outer(b, a)                                                  # norm 1. Takes 00 to the even mixture of 11, 22, ...
    for t in np.linspace(.05, np.arcsin((1 - 1 / q) ** .5), 7):
        gap = max(gap, abs(order(place(expm(-1j * t * H) @ a, 0, q, 2)) - float(f(t, q))))
check("One term of norm 1 between two places reaches the bound at all times, for 2, 3 and 5 levels", gap < 1e-12, "all is gone at J x age = " + ", ".join(f"{np.arcsin((1 - 1 / q) ** .5):.3f} (q={q})" for q in (2, 3, 5)))

# ---------------------------------------------------------------- 3
print("--- 3. Places of different ages")


def kept(g, q=2):
    """Order per place, over ln q, at least, if the number of places grows like exp(G t), new ones come in settled, and g = G/J."""
    top = np.arcsin((1 - 1 / q) ** .5)
    return quad(lambda a: g * np.exp(-g * a) * float(f(a, q)), 0, top)[0] / np.log(q)


vals = {g: kept(g) for g in (.01, .1, .3, 1., 3., 10., 100.)}
c = quad(lambda a: float(f(a)), 0, np.pi / 4)[0] / np.log(2)
check("With steady growth G per place, order per place never falls below a number that hangs on G/J only. The number of places drops out", all(x < y for x, y in zip(vals.values(), list(vals.values())[1:])) and vals[100.] > .95, ", ".join(f"G/J={g:g}: {v:.1%}" for g, v in vals.items()))
check("If growth is slow it is still there, in proportion to G/J", abs(kept(1e-3) / (1e-3 * c) - 1) < 1e-2, f"{c:.3f} x G/J of ln 2. It comes from the few that are young")
ages = lambda t, p: f(1. * (t - (t + 1.) * rng.random(200000) ** (1 / p) + 1.))             # places that came in at times s with N(s) = (1+s)^p, J = 1
slow = [np.mean(ages(t, 3.)) / np.log(2) for t in (10., 30., 100., 300.)]
check("If the room grows only like a power of time and J stays, the share of the young ones goes to nothing, and the bound with it", all(a > 2 * b for a, b in zip(slow, slow[1:])), ", ".join(f"t={t}: {s:.3f}" for t, s in zip((10, 30, 100, 300), slow)))
frozen = lambda p, m, t: quad(lambda s: p * s ** (p - 1) * float(f(.3 * (s ** (1 - m) - t ** (1 - m)) / (m - 1) if m > 1 else .3 * np.log(t / s))), 1, t)[0] / t ** p / np.log(2)
check("If J falls like 1/t or faster, it stays for good. That is 'the rate of stirring is below the rate of growth'", frozen(3., 1., 300.) > .3 and abs(frozen(3., 1., 3000.) / frozen(3., 1., 300.) - 1) < .01 and frozen(3., 2., 3000.) > .99,
      f"J = 0.3/t: {frozen(3., 1., 300.):.2f}, J = 0.3/t^2: {frozen(3., 2., 3000.):.3f}")

# ---------------------------------------------------------------- 4
print("--- 4. A growing row, followed exactly")


def grow(J, top, every):
    """Yes-or-no's in a row. A new one comes in settled every `every` units of time, next to a random place. Then all neighbours act on each other with strength J each."""
    psi, born, clock = settled(2), [0.], 0.
    for _ in range(top - 1):
        N, at = len(born), int(rng.integers(0, len(born)))
        t = np.einsum("aib,j->aijb", psi.reshape(2 ** at, 2, -1), settled(2))
        psi, N = t.reshape(-1), N + 1
        born.insert(at + 1, clock)
        for k in range(int(round(every / .05))):
            for i in range(N - 1):
                psi = act(psi, expm(-1j * .05 * J * term(4)) if J else np.eye(4), i, 2, 2, N)
        clock += every
    return [order(place(psi, i, 2, len(born))) for i in range(len(born))], [clock - b for b in born]


low = 9.
for J in (.1, .5, 2.):
    for _ in range(3):
        got, age = grow(J, 9, .2)
        low = min(low, min(g - float(f(2 * J * a)) for g, a in zip(got, age)))
check("Each place obeys the bound with its own age, and two neighbours at most", low > -1e-10, f"smallest margin {low:.4f}")

# ---------------------------------------------------------------- 5
print("--- 5. Enough, but not needed")
Z = np.diag([1., 1, 1, -1])
psi = np.zeros(2 ** 6)
psi[0] = 1
for _ in range(50):
    for i in range(5):
        psi = act(psi, expm(-1j * .7 * Z), i, 2, 2, 6)
check("A rule can touch strongly for ever and share nothing, if the places lie as it likes. So 'slow' is enough and not needed", min(order(place(psi, i, 2, 6)) for i in range(6)) > np.log(2) - 1e-12, "J x age = 70, order untouched")
bell = np.zeros(4)
bell[[0, 3]] = 2 ** -.5
other = np.array([[1, 0, 0, 1], [0, 1, 1, 0], [0, 1, -1, 0], [1, 0, 0, -1]]) / 2 ** .5             # rows: another way to cut the same four ways into two places
new = other @ bell
check("What shows depends on what the places are. Cut the same settled state in another way, and a state without any becomes one with all", order(place(bell, 0, 2, 2)) < 1e-12 and order(place(new, 0, 2, 2)) > np.log(2) - 1e-12 and np.allclose(other @ other.T, np.eye(4)))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
