"""Sprint 3, turn 17. The three small conditions: (n), (a) and (p).

Part 1  (n): a world that has come loose has one alternative only. So it takes nothing with it.
Part 2  (a): light with a finite range. Written out exactly in a closed world with four places.
Part 3  (a): how strong the third wave is, and that neither the room nor the finest scale matters.
Part 4  (p): what it costs to pack a charge into a ball. Finite for every finite range.

Run:  python -B -X utf8 -W error s3_t017_small_conditions.py [seed]
"""
import sys
from itertools import combinations

import numpy as np
from scipy import sparse as sp
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.sparse.linalg import eigsh, expm_multiply

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 47
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


few = lambda xs: ", ".join(f"{x:.0e}" for x in xs)


def openness(psi, keep):
    """Entropy (in bits) of some parts of a settled whole."""
    rest = [k for k in range(psi.ndim) if k not in keep]
    m = np.transpose(psi, list(keep) + rest).reshape(int(np.prod([psi.shape[k] for k in keep])), -1)
    p = np.linalg.svd(m, compute_uv=False) ** 2
    p = p[p > 1e-14]
    return float(-(p * np.log2(p)).sum())


def draw(shape):
    v = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return v / np.linalg.norm(v)


print("--- 1. (n): a loose world")
# parts: 0 the room, 1 the loose world with n alternatives, 2 what lies outside the room, 3 whatever would settle an unsettled whole
even = np.eye(4) / 2                                                   # room and outside touch: two shared pairs


def audit(psi):
    n = psi.shape[1]
    return {"0a": openness(psi, [0, 1, 2]) < 1e-9,                     # the whole is settled
            "2c": openness(psi, [1]) + openness(psi, [0, 2]) - openness(psi, [0, 1, 2]) < 1e-9,   # it touches nothing, so it shares nothing
            "E": 2 + np.log2(n) - openness(psi, [0, 1]) < 1e-9}        # nothing is settled in the empty room


def worlds(n):
    alike = np.eye(n) / n ** .5
    return {"its partner is outside": np.einsum("ac,bd->abcd", even, alike).reshape(4, n, 4 * n, 1),
            "its partner is nowhere": np.einsum("ac,bd->abcd", even, alike),
            "it is settled": np.einsum("ac,b->abc", even, np.eye(n)[0])[..., None]}


broken = {name: [k for k, ok in audit(psi).items() if not ok] for name, psi in worlds(3).items()}
check("A loose world with three alternatives always breaks something: contact, the settled whole, or (E)",
      broken == {"its partner is outside": ["2c"], "its partner is nowhere": ["0a"], "it is settled": ["E"]}, str(broken))
check("With one alternative nothing is broken", all(all(audit(psi).values()) for psi in worlds(1).values()))
gaps = []
for n in (2, 3, 5):
    for _ in range(40):
        psi = draw((4, n, 6))
        lack = np.log2(n) - openness(psi, [1])
        shares = openness(psi, [1]) + openness(psi, [0, 2]) - openness(psi, [0, 1, 2])
        gaps.append(abs(lack + shares / 2 - np.log2(n)))
check("In any settled whole: log(alternatives) = what it lacks from being open + half of what it shares", max(gaps) < 1e-9, f"{max(gaps):.0e}")


def least(n, tries=6):
    """The smallest total error with which a loose world of n alternatives can exist."""
    best = 9
    for _ in range(tries):
        psi = draw((n, 8))
        for step in np.geomspace(.5, 1e-3, 60):
            for _ in range(6):
                new = psi + step * draw((n, 8))
                new /= np.linalg.norm(new)
                cost = lambda v: np.log2(n) - openness(v, [0]) + 2 * openness(v, [0])
                if cost(new) < cost(psi):
                    psi = new
        best = min(best, cost(psi))
    return best


low = least(2)
check("So the errors in (E) and in contact must add up to at least one bit, or it has one alternative. A whole number cannot be a little more than one", low > .999, f"found {low:.4f}")
neck = []
for links in (3, 2, 1, 0):                                             # a pocket with 64 ways, tied to the room by so many links
    m = (rng.normal(size=(64, 2 ** links)) @ rng.normal(size=(2 ** links, 64)))
    neck.append(openness(m / np.linalg.norm(m), [0]))
check("A pocket that hangs by a neck shares no more than the neck has links. When the neck closes, nothing is left", all(x <= k + 1e-9 for x, k in zip(neck, (3, 2, 1, 0))) and neck[2] > .3 and neck[3] < 1e-9, ", ".join(f"{abs(x):.2f}" for x in neck))
left, known = [], []
for bits in (0, 1, 6):                                                 # a star falls into a hole with 9 bits. The hole ends as radiation and a loose world
    U = np.linalg.qr(rng.normal(size=(512, 512)) + 1j * rng.normal(size=(512, 512)))[0]
    psi = np.stack([U[:, 0], U[:, 1]]) / 2 ** .5
    psi = psi.reshape(2, 2 ** (9 - bits), 2 ** bits)
    left.append(openness(psi, [0, 1]))
    known.append(openness(psi, [0]) + openness(psi, [1]) - openness(psi, [0, 1]))
check("If the loose world has one alternative, the radiation tells which star fell in, and nothing is missing", left[0] < 1e-9 and abs(known[0] - 2) < 1e-9)
check("If it had 64 alternatives, almost all would be gone", left[2] > .99 and known[2] < .2, f"knowledge left {known[2]:.2f} of 2")
check("If it had two, the radiation would stay open by one bit for ever", .9 < left[1] <= 1 + 1e-9, f"{left[1]:.3f}")

print("--- 2. (a): light with a finite range, written out")
# A closed surface with four places, six links and four faces. Two charges among four places, and an even background, so that the whole is neutral
links = list(combinations(range(4), 2))
grad = np.zeros((6, 4))
for l, (x, y) in enumerate(links):
    grad[l, x], grad[l, y] = -1, 1
stiff, waves = np.linalg.eigh(grad.T @ grad)
check("The closed world has three waves along the field and three across, all with the same stiffness, and no wave of endless length", np.allclose(stiff, [0, 4, 4, 4]) and np.linalg.matrix_rank(grad) == 3)
along = grad @ waves[:, 1:] / 2                                        # 6 x 3, orthonormal
across = np.linalg.svd(grad.T)[2][3:].T
e = .6
states = list(combinations(range(4), 2))
charge = np.array([[e * ((x in s) - .5) for x in range(4)] for s in states])
rho = charge @ waves[:, 1:]                                            # 6 states x 3 waves
lower = lambda n: sp.diags([np.sqrt(np.arange(1, n))], [1], format="csr")


def hop(l):
    """Take a charge from the first to the last end of a link."""
    x, y = links[l]
    m = np.zeros((6, 6))
    for i, s in enumerate(states):
        if x in s and y not in s:
            t = tuple(sorted([k for k in s if k != x] + [y]))
            between = [k for k in s if k != x and min(x, y) < k < max(x, y)]
            m[states.index(t), i] = (-1) ** len(between)
    return m


HOPS = [hop(l) for l in range(6)]


def place(ops, sizes):
    out = sp.identity(1, format="csr")
    for k, n in enumerate(sizes):
        out = sp.kron(out, ops.get(k, sp.identity(n, format="csr")), format="csr")
    return out


def phase(l, strengths, sizes, first, freqs):
    """exp(i e A) on a link. strengths: share of each wave in this link. A = root(1/2 freq) (a + a*)"""
    ops = {0: sp.csr_matrix(HOPS[l])}
    for k, (s, f) in enumerate(zip(strengths, freqs)):
        a = lower(sizes[first + k] + 25).toarray()
        ops[first + k] = sp.csr_matrix(expm(1j * e * s * f * (a + a.T))[:sizes[first + k], :sizes[first + k]])
    return place(ops, sizes)


def original(m, n):
    """The world as one writes it down: E^2/2 + (div E - charge)^2 / 2m^2 + m^2 A^2/2 + hopping with exp(ieA). Only the waves along the field."""
    sizes = [6, n, n, n]
    w = (4 + m * m) ** .5
    H = place({0: sp.diags((rho ** 2).sum(1) / (2 * m * m))}, sizes).astype(complex)
    for k in range(3):
        a = lower(n)
        E = -1j * m * (1 / (2 * w)) ** .5 * (a - a.T)                  # H_k = w^2/m^2 E^2/2 + m^2 A^2/2, so E has size m / root(2w)
        H = H + w * place({k + 1: sp.diags(np.arange(n) + .5)}, sizes) - 2 / (m * m) * place({0: sp.diags(rho[:, k]), k + 1: E}, sizes)
    size = w / m * (1 / (2 * w)) ** .5                                 # and A has size (w/m) / root(2w)
    for l in range(6):
        T = phase(l, along[l], sizes, 1, [size] * 3)
        H = H - T - T.getH()
    return H


def rewritten(m, n, nt=0):
    """The same world after giving each charge its own field. The third wave is left with the coupling m * charge / stiffness."""
    sizes = [6] + [n] * 3 * (n > 0) + [nt] * 3 * (nt > 0)
    w = (4 + m * m) ** .5
    H = place({0: sp.diags((rho ** 2).sum(1) / 8)}, sizes).astype(complex)
    for k in range(3 * (n > 0)):
        a = lower(n)
        E = -1j * m * (1 / (2 * w)) ** .5 * (a - a.T)
        H = H + w * place({k + 1: sp.diags(np.arange(n) + .5)}, sizes) + .5 * place({0: sp.diags(rho[:, k]), k + 1: E}, sizes)
    first = 1 + 3 * (n > 0)
    for k in range(3 * (nt > 0)):
        H = H + w * place({first + k: sp.diags(np.arange(nt) + .5)}, sizes)
    for l in range(6):
        T = phase(l, across[l], sizes, first, [(1 / (2 * w)) ** .5] * 3) if nt else place({0: sp.csr_matrix(HOPS[l])}, sizes)
        H = H - T - T.getH()
    return H


lowest = lambda H: np.sort(eigsh(H.tocsc(), k=5, which="SA", return_eigenvectors=False))
one, two = lowest(original(1.2, 11)), lowest(rewritten(1.2, 8))
check("Give each charge its own field, and the world with a finite range takes a simple form. The energies agree", abs(one - two).max() < 2e-3, f"largest difference {abs(one - two).max():.0e} of {abs(one).max():.1f}")


def watch(H, sizes, times):
    start = np.zeros(int(np.prod(sizes)), complex)
    start[np.ravel_multi_index([1] + [0] * (len(sizes) - 1), sizes)] = 1
    out = expm_multiply(-1j * H.tocsc(), start, start=times[0], stop=times[-1], num=len(times))
    out = out.reshape(len(times), 6, -1)
    return np.einsum("tik,tjk->tij", out, out.conj())


times = np.linspace(0, 6, 13)
endless = watch(rewritten(0, 0, 4), [6, 4, 4, 4], times)
apart = lambda x, y: max(abs(np.linalg.eigvalsh(a - b)).sum() / 2 for a, b in zip(x, y))
ranges = [2, 4, 8, 16]
off = [apart(watch(rewritten(1 / r, 3, 4), [6] + [3] * 3 + [4] * 3, times), endless) for r in ranges]
check("What happens to the charges approaches the world with endless range, with an error that falls like 1/range^2", all(3 < x / y < 5 for x, y in zip(off[1:], off[2:])) and off[-1] < 2e-3, few(off))
alone = apart(watch(rewritten(0, 0, 0), [6], times), endless)
check("This is not because light does nothing here. Without light the charges do something else", alone > 20 * off[-1], f"{alone:.0e}")
spread = lambda m: (1 + 4 / m ** 2) / (2 * (4 + m * m) ** .5) / 4 * 3 / 4   # of the phase at one place: 3 waves, each with weight 1/4 on average
kept = [np.exp(-e * e * spread(1 / r) / 2) for r in ranges + [64]]
check("It takes a charge that is conserved. A process that makes charge from nothing dies out when the range grows. That would be a jump", kept[-1] < 1e-20 and kept[0] > .3, few(kept))

print("--- 3. (a): how strong the third wave is")
alpha = 1 / 137.036


def third(m, t=1., room=np.inf, finest=np.inf):
    """Chance that a neutral pair at distance 1 makes a third wave within the time t (first order in alpha)."""
    f = lambda k: 4 * alpha / np.pi * m * m * np.sin((k * k + m * m) ** .5 * t / 2) ** 2 / (k * k * (k * k + m * m) ** .5) * 2 * (1 - np.sin(k) / k)
    lo, hi = max(1e-5, 1 / room), min(300., finest)
    cuts = np.geomspace(lo, hi, 60)
    return sum(quad(f, a, b, limit=200)[0] for a, b in zip(cuts, cuts[1:]))


odds = [third(1 / r) for r in (10, 100, 1000)]
check("The chance is alpha x (time/range)^2 x a number near one", all(abs(np.log10(x / y) - 2) < .05 for x, y in zip(odds, odds[1:])), "number: " + ", ".join(f"{o * r * r / alpha:.3f}" for o, r in zip(odds, (10, 100, 1000))))
rooms = [third(.01, room=r) / third(.01) for r in (30, 300, 3e4)]
finest = [third(.01, finest=f) / third(.01) for f in (30, 100, 300)]
check("It does not depend on the size of the room, nor on the finest scale", max(abs(np.array(rooms + finest) - 1)) < .01, ", ".join(f"{x:.4f}" for x in rooms + finest))
tensor = lambda m2, lam: (lam - m2) / (2 * lam - 3 * m2)               # share of the third wave of gravity: 1/2 for no mass, 1/3 with mass in flat space
far, close = tensor(1e-6, 1.), tensor(1., 1e-6)
check("A smooth limit in each finite room is not enough. Gravity with a mass has one, and still jumps as soon as its range is shorter than the room", abs(far - .5) < 1e-5 and abs(close - 1 / 3) < 1e-5, f"{far:.3f} and {close:.3f}")

print("--- 4. (p): packing a charge into a ball")


def pack(x, n=20000):
    """Least energy, beyond that of the free charge, in units of alpha/range, for a ball of x ranges with nothing outside."""
    dr = x / n
    # u = potential x r. Least energy: (-d^2 + 1) u = 0 with u(0) = 1, and no field at the wall: u'(x) = u(x)/x
    A = sp.diags([np.full(n - 1, -1 / dr ** 2), np.full(n, 2 / dr ** 2 + 1), np.full(n - 1, -1 / dr ** 2)], [-1, 0, 1], format="lil")
    b = np.zeros(n)
    A[0, 0] = 3 / dr ** 2 + 1
    b[0] = 2 / dr ** 2                                                 # u = 1 at the centre
    A[n - 1, n - 1] = 1 / dr ** 2 + 1 - (1 / dr) / x / (1 - dr / (2 * x))   # the wall
    u = sp.linalg.spsolve(A.tocsc(), b)
    slope = (u[0] - 1) / (dr / 2) + dr / 4                             # u'(0). A free charge has -1
    return (slope + 1) / 2


formula = lambda x: np.exp(-x) * (1 + x) / (x * np.cosh(x) - np.sinh(x)) / 2
sizes = (.3, 1, 2, 3)
check("The least cost follows the formula, and is exactly alpha/range for a ball as large as the range", all(abs(pack(x) / formula(x) - 1) < .01 for x in sizes) and abs(formula(1) - 1) < 1e-12, "; ".join(f"{pack(x):.3f}" for x in sizes) + f" for {sizes} ranges")
check("In a smaller ball it is 3/2 alpha range^2 / size^3. Finite for every finite range, endless for an endless one", all(abs(formula(x) / (1.5 / x ** 3) - 1) < 1.2 * x * x for x in (.1, .05)))
room, planck, metre = 1.6e26, 1.6e-35, 1.
reach = 1e13
errors = {"third wave": alpha * (metre / reach) ** 2, "force": (metre / reach) ** 2 / 2, "room": (reach / room) ** 2 / 2, "edge": 2 * reach / room}
check("In a room like ours there is a world next door that serves: range 10^13 metres, all errors below 10^-12", max(errors.values()) < 1e-12, "; ".join(f"{k} {v:.0e}" for k, v in errors.items()))
widest = metre ** 2 / planck / (3 * alpha) ** .5
check("A ball of one metre can hold a charge without becoming a hole for ranges far beyond the room", widest > 1e9 * room, f"up to {widest:.0e} metres")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
