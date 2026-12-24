"""Sprint 6, turn 1. A mass in two places, and what stands between it and another mass.

Part 1  What stays settled gives no answer, if nothing is lost.
Part 2  What answers and stays settled blurs. How much, exactly.
Part 3  A field that answers to the mean of the energy breaks the mixing of odds.
Part 4  Area answers alternative by alternative, not in the mean. And why the edge keeps no copy.
Part 5  Noise of a settled thing gives as much energy as it takes. The empty room gives none.
Part 6  Numbers for two small masses.

Run:  python -B -X utf8 -W error s6_t001_two_places_at_once.py [seed]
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


def bits(p):
    p = np.asarray(p)[np.asarray(p) > 1e-14]
    return float(-(p * np.log2(p)).sum()) + 0.


def openness_of_first(psi, dims):
    return bits(np.linalg.svd(psi.reshape(dims), compute_uv=False) ** 2)


def rand_state(*shape):
    v = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return v / np.linalg.norm(v)


print("--- 1. What stays settled gives no answer")
agree, answering, least = True, 0, 9.
M, Q = 2, 3
for perm in itertools.permutations(range(M * Q)):                                  # every lossless step that takes clear cases to clear cases
    lands = [[perm[m * Q + q] // Q for q in range(Q)] for m in range(M)]
    answers = any(len(set(row)) > 1 for row in lands)                              # does the go-between end elsewhere for another q?
    worst = 0.
    for m in range(M):
        psi = np.zeros(M * Q)
        psi[[perm[m * Q + q] for q in range(Q)]] = Q ** -.5                        # q open between all its alternatives
        worst = max(worst, openness_of_first(psi, (M, Q)))
    agree &= answers == (worst > 1e-9)
    if answers:
        answering += 1
        least = min(least, worst)
check("Of all 720 such steps, the go-between stays settled in exactly those where it gives no answer", agree and answering == 720 - 2 * 36, f"{answering} answer. In them it is open by {least:.2f} bits or more")

print("--- 2. What answers and stays settled blurs")
worst = -1.
for _ in range(300):
    left, right = rand_state(5, 7), rand_state(5, 7)                               # go-between and everything that holds a copy, for each place of the mass
    pl, pr = (abs(left) ** 2).sum(1), (abs(right) ** 2).sum(1)
    worst = max(worst, abs(np.vdot(left, right)) - np.sqrt(pl * pr).sum())
copies = np.linalg.qr(rng.normal(size=(7, 7)))[0][:5]                               # one clear copy for each case of the go-between
odds_l, odds_r = rng.dirichlet(np.ones(5)), rng.dirichlet(np.ones(5))
exact = abs(np.vdot(np.sqrt(odds_l)[:, None] * copies, np.sqrt(odds_r)[:, None] * copies)) - np.sqrt(odds_l * odds_r).sum()
check("Between two places no more is left than the overlap of the two sets of odds of the go-between, and so much can be left", worst <= 1e-12 and abs(exact) < 1e-12, f"largest excess {worst:.2f}, best case {exact:.0e}")

SX, SY, SZ, ID = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]), np.eye(2)


def pair(va, vb, vp, vm, phi):
    """Two masses, each open between two places. Turned by phi, blurred by va, vb, and by vp or vm when both differ."""
    r = np.zeros((4, 4), complex)
    s = (1, -1)
    for a, b, c, d in itertools.product((0, 1), repeat=4):
        blur = 1. if a == c and b == d else va if b == d else vb if a == c else vp if a == b else vm
        r[2 * a + b, 2 * c + d] = blur * np.exp(1j * phi / 4 * (s[a] * s[b] - s[c] * s[d])) / 4
    return r


def shared(r):
    """Least eigenvalue after turning one half over. Below zero exactly if the two are entangled (two times two alternatives)."""
    return np.linalg.eigvalsh(r.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)).min()


wrong = tried = entangled = 0
while tried < 3000:
    va, vb, vp, vm = rng.uniform(0, 1, 4) if rng.random() < .5 else np.exp(-rng.exponential(.15, 4))
    phi = rng.uniform(-np.pi, np.pi)
    if np.linalg.eigvalsh(pair(va, vb, vp, vm, 0)).min() < 0:
        continue
    tried += 1
    x = 4 * va * vb * np.sin(phi / 2) ** 2
    rule = (1 - vp) * (1 - vm) < (va - vb) ** 2 + x or (1 + vp) * (1 + vm) < (va + vb) ** 2 - x
    e = shared(pair(va, vb, vp, vm, phi))
    entangled += e < 0
    wrong += rule != (e < 0) and abs(e) > 1e-9
check("The rule for any blur, also a common one, says right when two masses are entangled", wrong == 0 and 300 < entangled < 2700, f"{tried} cases, {entangled} entangled")
wrong = 0
for _ in range(3000):
    ga, gb, phi = *rng.exponential(.4, 2), rng.uniform(-np.pi, np.pi)
    e = shared(pair(np.exp(-ga), np.exp(-gb), np.exp(-ga - gb), np.exp(-ga - gb), phi))
    wrong += (np.sinh(ga) * np.sinh(gb) < np.sin(phi / 2) ** 2) != (e < 0) and abs(e) > 1e-9
check("With a blur of its own for each: entangled exactly if sinh A x sinh B < sin^2(phi/2)", wrong == 0)


def settled_go_between(rounds):
    """It reads one mass (strength t), writes down plus or minus, and turns the other by +g or -g. And the other way round."""
    one, both = 1. + 0j, 1.
    for t, g in rounds:
        one *= np.sqrt(1 - t * t) * (np.cos(2 * g) + 1j * t * np.sin(2 * g))
        both *= (np.sqrt(1 - t * t) * np.cos(2 * g)) ** 2
    return abs(one), both, 2 * np.angle(one)


low, never = 9., True
for _ in range(2000):
    v, both, phi = settled_go_between([(rng.uniform(-1, 1) * w, rng.uniform(-1, 1) * w) for w in [rng.choice([1, .3, .05])] for _ in range(rng.integers(1, 9))])
    need = 4 * v * v * np.sin(phi / 2) ** 2
    have = (1 - both) ** 2
    never &= have >= need - 1e-12 and shared(pair(v, v, both, both, phi)) > -1e-12
    if need > 1e-8:
        low = min(low, have / need)
v, both, phi = settled_go_between([(.02, .01)] * 500)
best = np.sinh(-np.log(v)) / np.sin(phi / 2)
check("A go-between that stays settled never entangles, and always blurs enough", never and low >= 1 - 1e-9, f"least blur / needed blur: {low:.3f}")
check("The best one blurs no more than it must, as long as the turn is small", 1 <= best < 1.05, f"turn {phi:.2f}, blur / least blur {best:.3f}")

print("--- 3. A field that answers to the mean of the energy")
turn = .7
plus = np.array([1, 1]) / 2 ** .5
odds = {}
for asked, means in {"where": (1, -1), "the other question": (0, 0)}.items():      # a third thing, entangled with the first mass, is asked far away
    rho = sum(.5 * np.outer(b, b.conj()) for m in means for b in [np.exp(-1j * turn * m * np.array([1, -1])) * plus])
    odds[asked] = float((plus @ rho @ plus).real)
check("If this field jumps to what has been found, it shows here what somebody asks far away", abs(odds["where"] - odds["the other question"]) > .3, ", ".join(f"{k}: {v:.2f}" for k, v in odds.items()))
lin = {}
for asked, kets in {"where": np.eye(2), "the other question": np.array([[1, 1], [1, -1]]) / 2 ** .5}.items():
    rho = 0
    for k in kets:                                                                 # state of the first mass, for this answer
        psi = (k[:, None] * plus[None, :]).ravel() * np.exp(-1j * turn * np.array([1, -1, -1, 1]))
        rho = rho + .5 * np.outer(psi, psi.conj())
    lin[asked] = np.trace(rho.reshape(2, 2, 2, 2), axis1=0, axis2=2)
check("If each alternative has its own field, it does not show", np.allclose(*lin.values()))

print("--- 4. Area answers alternative by alternative")
D, heat = 10 ** 6, np.array([0., 1.3, 4.1, 6.])                                    # four alternatives, with what each costs
p = np.exp(-heat) / np.exp(-heat).sum()
area = np.log(D * p)                                                               # room left for the edge: W(m) = D p(m), from row G
state = np.array([.5, 0, .5, 0])                                                   # open between two of them
mean = lambda x: float(state @ x)
check("Area + heat is one number, whatever the alternative", np.ptp(area + heat) < 1e-9)
check("So an open place of the mass makes the area open, by as much", abs((mean(area ** 2) - mean(area) ** 2) - (mean(heat ** 2) - mean(heat) ** 2)) < 1e-9 and mean(area ** 2) - mean(area) ** 2 > 1)
X, Y = [(lambda a: a + a.conj().T)(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))) for _ in range(2)]
gap = np.linalg.eigvalsh(X - Y)
check("Two questions with the same mean in every state are the same question", max(abs(gap)) > .1 and abs(np.linalg.eigh(X - Y)[1][:, -1].conj() @ (X - Y) @ np.linalg.eigh(X - Y)[1][:, -1] - gap[-1]) < 1e-9, "two different ones differ by the largest eigenvalue of X - Y in one state")


def left_over(w1, w2):
    """The edge has w1 ways in one branch and w2 in the other, all alike and shared with the far side. What is left between the branches."""
    a, b = np.eye(w2)[:, :w1] / w1 ** .5, np.eye(w2) / w2 ** .5
    return np.linalg.svd(a.T @ b, compute_uv=False).sum() if w1 != w2 else 1.


check("If the edge noticed the place, only the root of the ratio of ways would be left between the branches", abs(left_over(8, 32) - .5) < 1e-9 and abs(left_over(16, 16) - 1) < 1e-9)

print("--- 5. Who gives energy, and who takes it")
n = 6
rates = rng.uniform(0, 1, (n, n))
rates -= np.diag(rates.sum(0))                                                     # a settled thing that jumps by chance
w, vec = np.linalg.eig(rates)
stay = np.real(vec[:, np.argmax(w.real)])
stay /= stay.sum()
f = rng.normal(size=n)
f -= f @ stay
spec = lambda om: 2 * np.real(f @ np.linalg.solve(1j * om * np.eye(n) - rates + np.outer(stay, np.ones(n)), f * stay))
check("Noise of a settled thing gives as much as it takes", all(abs(spec(o) - spec(-o)) < 1e-9 * abs(spec(o)) + 1e-12 and spec(o) > 0 for o in (.3, 1., 4.)))
levels = 12
H = (lambda a: a + a.T)(rng.normal(size=(levels, levels)))
E, V = np.linalg.eigh(H)
F = V.T @ (lambda a: a + a.T)(rng.normal(size=(levels, levels))) @ V
gives = sum(F[k, 0] ** 2 for k in range(1, levels) if E[0] - E[k] > 0)
check("A thing in its lowest state takes, and never gives", gives == 0 and sum(F[1:, 0] ** 2) > 0)

print("--- 6. Two masses of 10^-14 kg, open over 0.25 mm, 0.2 mm apart, for 2.5 s")
G, hb, c = 6.674e-11, 1.0546e-34, 2.998e8
lp2, mp, tp = hb * G / c ** 3, (hb * c / G) ** .5, (hb * G / c ** 5) ** .5
m, dx, near, T = 1e-14, 2.5e-4, 2e-4, 2.5
mid = near + dx
phi = G * m * m * T / hb * (2 / mid - 1 / near - 1 / (mid + dx))
need = np.arcsinh(abs(np.sin(phi / 2)))
print(f"      turn {phi:.3f}; a settled go-between must blur each by {need:.3f} in this time")
check("The turn is large enough to see, and the least blur is a sixth", .3 < abs(phi) < .33 and .15 < need < .16)
lab = 1.                                                                           # metres from the mass to the middle of its laboratory
om = np.linspace(1e-3, 400, 400001)
part = lambda k: np.sinc((om + k) / (2 * np.pi)) * np.exp(1j * (om + k) / 2)
st = 3 / 8 * part(0) - 1 / 4 * (part(2 * np.pi) + part(-2 * np.pi)) + 1 / 16 * (part(4 * np.pi) + part(-4 * np.pi))    # sin^4, opened and closed again
integral = (om ** 5 * abs(st) ** 2).sum() * (om[1] - om[0])
quanta = G / (5 * np.pi * hb * c ** 5) * 2 / 3 * (2 * m * lab * dx) ** 2 * integral / T ** 4
blur = np.e * quanta / 2
print(f"      ripples sent out {quanta:.1e}; blur that row 16 allows {blur:.1e}")
check("The empty room blurs less than a settled go-between must, by more than 50 powers of ten", need / blur > 1e50, f"{np.log10(need / blur):.0f} powers of ten")
check("So gravity entangles the two", np.sinh(blur) ** 2 < np.sin(phi / 2) ** 2)
size = (3 * m / (4 * np.pi * 3500)) ** (1 / 3)
collapse = G * m * m * (1.2 / size - 1 / dx) * T / hb
check("A collapse by gravity's own energy would blur far more than that", collapse > 100, f"{collapse:.0f} in this time")
step = 8 * np.pi * G * m * dx / c ** 2
molecule = 8 * np.pi * G * 25000 * 1.66e-27 * 5e-7 / c ** 2
check("Between the two places an area is open by many Planck areas, for a large molecule, too", step / lp2 > 1e26 and molecule / lp2 > 1e15, f"{step / lp2:.1e} and {molecule / lp2:.1e}")
cost = 2 * np.pi * 25000 * 1.66e-27 * c * 5e-7 / hb
check("If the edge noticed the place of that molecule, nothing would be left. But such molecules are seen to interfere", cost > 1e14, f"exp(-{cost / 2:.0e})")
check("The two light cones differ by less than a Planck time as long as the mass is well below the Planck mass", 4 * G * m / c ** 3 < tp and abs(G * mp / c ** 3 - tp) < 1e-3 * tp, f"{4 * G * m / c ** 3 / tp:.0e} Planck times")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
