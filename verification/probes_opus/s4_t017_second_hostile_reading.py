"""Sprint 4, turn 17. A second hostile reading: all 40 rows, the known theorems they lean on, and the numbers.

Part 1  The flow of a side: the old proof forgot charge. Two half turns close the hole.
Part 2  Where the factor 2 pi comes from, and a measurement of it in a short chain of places.
Part 3  Relativity for all matter: what must be true of the empty state, and why inner changes split off.
Part 4  No finite room has exact changes of speed. How nearly can it have them?
Part 5  All numbers for one metre again, from one list of constants.
Part 6  The chain: every arrow, every known theorem with what it needs, every name in Agda, and what the first row ("odds") takes "open" to mean.

Run:  python -B -X utf8 -W error s4_t017_second_hostile_reading.py [seed]
"""
import itertools
import re
import sys
from pathlib import Path

import mpmath as mp
import numpy as np

from s3_pages import first

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
ROOT = Path(__file__).resolve().parents[2]
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def kernel(*conditions):
    """Number of independent solutions of linear conditions."""
    a = np.concatenate(conditions)
    return int(a.shape[1] - np.linalg.matrix_rank(a, tol=1e-9 * max(1, abs(a).max())))


print("--- 1. What may stand beside the boost in the flow of a side?")
eta = np.diag([1., -1, -1, -1])


def affine(m, a):
    out = np.zeros((5, 5))
    out[:4, :4], out[:4, 4] = m, a
    return out


pairs = list(itertools.combinations(range(4), 2))
turns = []
for a, b in pairs:                                                                    # boosts (0, i) and turns (i, j)
    m = np.zeros((4, 4))
    m[a, b], m[b, a] = 1, -1
    turns.append(affine(m @ eta, np.zeros(4)))
shifts = [affine(np.zeros((4, 4)), np.eye(4)[i]) for i in range(4)]
base = np.array([g.ravel() for g in turns + shifts])


def acts(f, charges):
    """A linear map on the totals (6 + 4 of space, and charges, which no move changes) as a matrix on their strengths."""
    space = np.array([np.linalg.lstsq(base.T, f(g).ravel(), rcond=None)[0] for g in turns + shifts]).T
    return space


def rule(kind, charges, g):
    """What a condition says about the 10 + charges strengths. 'same': the shift or boost g changes nothing. 'flip': the half turn g turns the sign round."""
    top = acts((lambda x: g @ x - x @ g) if kind == "same" else (lambda x: g @ x @ np.linalg.inv(g) + x), charges)
    low = np.zeros((charges, charges)) if kind == "same" else 2 * np.eye(charges)
    out = np.zeros((10 + charges, 10 + charges))
    out[:10, :10], out[10:, 10:] = top, low
    return out


half = lambda *flip: affine(np.diag([1.] + [-1. if i in flip else 1. for i in (1, 2, 3)]), np.zeros(4)) + np.diag([0, 0, 0, 0, 1.])
half_turns = [half(1, 3), half(1, 2)]                                                 # about the two axes that lie in the cut
swaps = all(np.allclose(t @ turns[pairs.index((0, 1))] @ np.linalg.inv(t), -turns[pairs.index((0, 1))]) for t in half_turns)
left = {}
for n in (0, 1, 3):
    shift = [rule("same", n, s) for s in shifts]
    along = [rule("same", n, turns[pairs.index((0, 1))]), rule("same", n, turns[pairs.index((2, 3))])]   # the boost along the side, and turns about the axis across the cut
    flips = [rule("flip", n, t) for t in half_turns]
    left[n] = [10 + n, kernel(*shift), kernel(*shift, *along), kernel(*shift, *along, *flips), kernel(*shift, *flips), kernel(*flips)]
check("The old proof lets one thing through for every kind of charge: 'flow = 2 pi boost + number x charge' adds up, depends on the totals only and does not change under shifts",
      all(left[n][2] == n for n in left), "; ".join(f"{n} charges: {left[n][0]} strengths, after shifts {left[n][1]}, after moves along the side {left[n][2]}" for n in left))
check("Half turns about the two axes in the cut change the two sides. The flow and the boost change sign, a charge does not. Then nothing is left",
      swaps and all(left[n][3] == 0 for n in left), f"left: {[left[n][3] for n in left]}. Half turns without shifts and boosts are not enough: {[left[n][5] for n in left]}; without the boost {[left[n][4] for n in left]}")


def flux_forms(n):
    """Linear maps from the totals to a direction in space and time that turn, move and shift as they should."""
    rows = []
    for g in turns + shifts:
        ad = np.zeros((10 + n, 10 + n))
        ad[:10, :10] = acts(lambda x: g @ x - x @ g, n)
        rows.append(np.kron(np.eye(4), ad) - np.kron(g[:4, :4].T, np.eye(10 + n)))
    return kernel(*rows)


check("The same question to the cone: what a body does far away is a direction in space and time. Charge cannot give one, so there the old proof was complete", [flux_forms(n) for n in (0, 1, 3)] == [1, 1, 1], "one number f, with 0, 1 or 3 kinds of charge")


print("--- 2. The factor 2 pi")
one = mp.mpf(1)


def chain(N, second, dps, push=0):
    """N places in a row, half full of things that hop to the next place, and to the next but one with strength `second`.
    The flow of the right half (minus that of the left half) in the state of lowest energy, against the boost along the right half.
    `push`: give the pairs across the cut another weight, so that the flow gets a charge in it."""
    mp.mp.dps = dps
    h = mp.matrix(N, N)
    for d, t in ((1, -one / 2), (2, mp.mpf(second))):
        for i in range(N - d):
            h[i, i + d] = h[i + d, i] = t
    e, V = mp.eigsy(h)
    order, c = sorted(range(N), key=lambda i: e[i]), N // 2
    full = V.copy()
    sea = mp.matrix(N, c)
    for i in range(N):
        for j in range(c):
            sea[i, j] = V[i, order[j]]
    if push:
        w, U = mp.eigsy(sea[c:N, 0:c] * sea[c:N, 0:c].T)
        new = mp.matrix(N, c)
        for j in range(c):
            near = sea * (sea[c:N, 0:c].T * U[0:c, j]) / mp.sqrt(w[j])                  # the pair of waves that share this one across the cut
            n = 1 / (mp.exp(mp.log((1 - w[j]) / w[j]) + push) + 1)
            for i in range(N):
                new[i, j] = near[i] * (mp.sqrt(n / w[j]) if i >= c else mp.sqrt((1 - n) / (1 - w[j])))
        sea = new
    C = sea * sea.T
    k, low = mp.matrix(N, N), one
    for a, b, sign in ((c, N, 1), (0, c, -1)):
        w, U = mp.eigsy(C[a:b, a:b])
        low = min(low, min(w), 1 - max(w))
        part = U * mp.diag([mp.log((1 - x) / x) for x in w]) * U.T
        for i in range(b - a):
            for j in range(b - a):
                k[a + i, a + j] = sign * part[i, j]
    mu = (e[order[c]] + e[order[c - 1]]) / 2
    far = lambda x: (N + 1) / mp.pi * mp.sin(mp.pi * (x - mp.mpf(N - 1) / 2) / (N + 1))   # distance from the cut, as a row with two ends has it
    B = mp.matrix(N, N)
    for i in range(N):
        for j in range(N):
            B[i, j] = (h[i, j] - (mu if i == j else 0)) * far(mp.mpf(i + j) / 2)
    speed = (e[order[c]] - e[order[c - 1]]) * (N + 1) / mp.pi
    el = lambda M, a, b: (full[0:N, order[a]].T * M * full[0:N, order[b]])[0]
    ratio = [el(k, a, a + 1) / el(B, a, a + 1) * speed for a in (c, c - 2)]
    turned = max(abs(k[i, j] + k[N - 1 - i, N - 1 - j]) for i in range(N) for j in range(N))
    quiet = mp.norm(k * C - C * k)
    return [float(x) for x in ratio], float(turned), float(quiet), k, float(low)


rows = {N: chain(N, 0, 60 + 3 * N) for N in (8, 12, 16, 24)}
miss = {N: abs(r[0][0] / 2 / np.pi - 1) for N, r in rows.items()}
rate = np.log(miss[12] / miss[24]) / np.log(2)
check("In a row of places, the flow of one half is 2 pi times the boost along it. How distance counts in a row with two ends is put in. The number is not. The longer the row, the better",
      miss[24] < 2e-5 and all(miss[a] > miss[b] for a, b in ((8, 12), (12, 16), (16, 24))) and rate > 3, "; ".join(f"{N} places: {r[0][0]:.6f}" for N, r in rows.items()) + f"; 2 pi = {2 * np.pi:.6f}; the misfit falls like 1/length^{rate:.1f}")
skew = {N: chain(N, .1, 60 + 3 * N) for N in (8, 16, 24)}
mean = {N: np.mean(r[0]) for N, r in skew.items()}
check("The same when things and gaps are not mirror images: the mean of both still gives 2 pi, and the half turn still changes the sign of the flow exactly, so no charge stands in it",
      abs(mean[24] / 2 / np.pi - 1) < 5e-3 and max(r[1] for r in skew.values()) < 1e-50 and np.ptp(skew[24][0]) < .7 * np.ptp(skew[8][0]), "; ".join(f"{N} places: {r[0][0]:.3f} and {r[0][1]:.3f}, mean {mean[N]:.3f}" for N, r in skew.items()) + f"; sign misfit {max(r[1] for r in skew.values()):.0e}")
clean, loaded = chain(12, .1, 90), chain(12, .1, 90, push=mp.mpf(7) / 10)
extra = max(abs(loaded[3][i, j] - clean[3][i, j] - (mp.mpf(7) / 10 if i == j else 0)) for i in range(12) for j in range(12))
check("The hole was real: give the pairs across the cut another weight for charge. The new state is settled as a whole, its flow leaves it alone and is the old flow plus 0.7 x charge. Only the half turn notices",
      extra < 1e-40 and loaded[2] < 1e-40 and abs(loaded[1] - 1.4) < 1e-12, f"misfit {float(extra):.0e}; half turn: off by {loaded[1]:.2f} = 2 x 0.7")
worth = lambda th, kap: np.sin(kap * th)                                               # rise of the angle of the shift, for a part th of the way to the other side
way = np.linspace(0, .5, 2001)
fits = [kap for kap in np.linspace(.5, 20, 40001) if worth(way, kap).min() > -2e-3 and abs(np.sin(kap / 2)) < 2e-4]
check("Why 2 pi: on the way to the other side the shift must stay on the good side of the floor of energy, and arrive as a real shift. Of all factors only 2 pi does both", len(fits) > 0 and max(abs(np.array(fits) - 2 * np.pi)) < 1e-3, f"allowed: {min(fits):.3f} to {max(fits):.3f}")


print("--- 3. Relativity for all matter")


def spans(weights, ranks, sizes=(3, 3)):
    """How much of all there is can be reached from the empty state by asking one question, when the world has two sorts that never mix."""
    parts = []
    for w, r, d in zip(weights, ranks, sizes):
        x = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
        x = x @ x.conj().T
        parts.append(w * x / np.trace(x))
    out = []
    for _ in range(60):
        blocks = []
        for d, om in zip(sizes, parts):
            v = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))[0][:, :rng.integers(1, d + 1)]
            p = v @ v.conj().T
            m = p @ om @ p
            blocks += [m.real.ravel(), m.imag.ravel()]
        out.append(np.concatenate(blocks))
    return int(np.linalg.matrix_rank(np.array(out), tol=1e-10))


cases = {"one sort has odds zero": spans((1, 0), (3, 3)), "both sorts possible, but each fully settled": spans((.7, .3), (1, 1)), "one sort almost impossible": spans((1 - 1e-3, 1e-3), (3, 3))}
check("Gemini is right: 'whatever the empty state is' is too much. But full rank is not needed either. It is enough that no sort of matter has odds zero", list(cases.values()) == [9, 18, 18], "; ".join(f"{k}: {v} of 18" for k, v in cases.items()))


def structure(kind):
    """The ten small moves of a world: places, moments, turns, speeds. Returns the table of 'one after the other'."""
    mats = []
    if kind == "room":                                                                 # with dark energy: all turns of five directions, one of them time
        low = np.diag([1., -1, -1, -1, -1])
        for a, b in itertools.combinations(range(5), 2):
            m = np.zeros((5, 5))
            m[a, b], m[b, a] = 1, -1
            mats.append(m @ low)
    elif kind == "flat":
        mats = turns + shifts
    else:                                                                             # Newton: a change of speed moves places, and leaves moments alone
        for i in (1, 2, 3):
            m = np.zeros((4, 4))
            m[i, 0] = 1
            mats.append(affine(m, np.zeros(4)))
        mats += turns[3:] + shifts
    B = np.array([m.ravel() for m in mats])
    return np.array([[np.linalg.lstsq(B.T, (x @ y - y @ x).ravel(), rcond=None)[0] for y in mats] for x in mats])


def twists(c):
    """In how many ways can an inner phase be woven into the moves, so that it cannot be split off?"""
    n = len(c)
    index = {p: k for k, p in enumerate(itertools.combinations(range(n), 2))}
    rows = []
    for x, y, z in itertools.combinations(range(n), 3):
        row = np.zeros(len(index))
        for a, b, d in ((x, y, z), (y, z, x), (z, x, y)):
            for e in range(n):
                if e != d and c[a, b, e]:
                    row[index[min(e, d), max(e, d)]] += c[a, b, e] * (1 if e < d else -1)
        rows.append(row)
    closed = len(index) - np.linalg.matrix_rank(np.array(rows), tol=1e-9)
    trivial = np.linalg.matrix_rank(np.array([c[a, b] for a, b in index]), tol=1e-9)
    return int(closed - trivial)


tw = {k: twists(structure(k)) for k in ("room", "flat", "Newton")}
check("Inner changes can be split off from the moves in a room with a light cone, but not in Newton's world: there one twist is left, and it is mass. So this line of the proof rests on H", tw == {"room": 0, "flat": 0, "Newton": 1}, str(tw))


print("--- 4. How nearly can a finite room have changes of speed?")


def ladder(L):
    n = np.arange(1, L)
    a = np.zeros((L, L))
    a[n - 1, n] = a[n, n - 1] = np.sqrt(n * (n + 1.)) / 2                             # makes a wave finer or coarser by one step
    return np.linalg.eigh(a)


def misfit(steps, L=160, push=.3):
    """A smooth lump, `steps` least lengths wide, is set in motion in a room with a last shell L. How far is that from what an endless ladder gives?"""
    out = []
    for K in (L, 4 * L):
        e, v = ladder(K)
        n = np.arange(1, K + 1)
        psi = np.where(n <= L, n * np.exp(-n * steps / L), 0.)
        psi /= np.linalg.norm(psi)
        out.append(v @ (np.exp(-1j * push * e) * (v.T @ psi)))
    return np.linalg.norm(np.r_[out[0], np.zeros(3 * L)] - out[1])


wide = np.array([6, 12, 18, 24])
off = np.array([misfit(s) for s in wide])
drop = -np.diff(np.log(off)) / np.diff(wide)
check("Without forces: the misfit of a smooth lump falls like e^(-width), far below 1/width, which is what the cone asks for", all(off * wide < .2) and drop.min() > .5, "; ".join(f"{s} least lengths: {o:.0e}, asked for {1 / s:.0e}" for s, o in zip(wide, off)))
n40 = np.arange(1, 41)
N_ = np.diag(n40.astype(float)) - (lambda e, v: v @ np.diag(e) @ v.T)(*ladder(40))        # a shift along light, and the boost that should stretch it
K_ = np.zeros((40, 40), complex)
K_[n40[:-1] - 1, n40[:-1]] = -.5j * np.sqrt(n40[:-1] * (n40[:-1] + 1.))
K_ = K_ + K_.conj().T
gapm = 1j * (K_ @ N_ - N_ @ K_)
gapm = gapm - np.sign(np.trace(gapm[:20, :20] @ N_[:20, :20]).real) * N_
check("But never exactly: a boost would have to stretch a shift, and in a finite room the sum of squares cannot change. All of the misfit sits in the last shell", np.linalg.norm(gapm[:39, :39]) < 1e-9 and np.linalg.norm(gapm) > 10, f"below the last shell {np.linalg.norm(gapm[:39, :39]):.0e}, in it {np.linalg.norm(gapm):.0f}")

def share(push, L=60):
    """Counted over all alternatives of a room in three dimensions (n^2 of them in shell n): for how large a share does the change of speed go visibly wrong?"""
    (e, v), (E, V) = ladder(L), ladder(5 * L)
    small = v @ (np.exp(-1j * push * e)[:, None] * v.T)
    large = V @ (np.exp(-1j * push * E)[:, None] * V[:L].T)
    wrong_ = np.sqrt(np.sum(abs(large[:L] - small) ** 2, 0) + np.sum(abs(large[L:]) ** 2, 0))
    n = np.arange(1, L + 1.)
    return (n ** 2 * (wrong_ > .1)).sum() / (n ** 2).sum()


speeds = (.03, .1, .3)
parts_ = [share(x) for x in speeds]
rule_ = [1 - np.exp(-3 * x) for x in speeds]
check("Counted in bits, over everything there is, this is no small thing: a change of speed goes wrong for a share 1 - e^(-3 x push) of all alternatives, those with the finest waves. It is less than one, and that is all that 'edge' needs",
      max(abs(np.array(parts_) - rule_)) < .12 and max(parts_) < .75, "; ".join(f"push {x}: {p:.2f} (rule {r:.2f})" for x, p, r in zip(speeds, parts_, rule_)))
bits = []
for _ in range(40):                                                                    # a settled whole: a room of 4 places and an outside of 1 to 4, with some of the room settled
    out_, set_ = int(rng.integers(0, 5)), int(rng.integers(0, 5))
    x = rng.normal(size=(2 ** (4 - set_), 2 ** out_)) + 1j * rng.normal(size=(2 ** (4 - set_), 2 ** out_))
    w_ = np.linalg.svd(x / np.linalg.norm(x), compute_uv=False) ** 2
    w_ = w_[w_ > 1e-14]
    open_ = -(w_ * np.log2(w_)).sum()
    bits.append((out_, 4 - open_))
check("So one standard is enough for the edge and for moving viewpoints. If a share of the room's bits fails to be open, the outside still has the rest: (bits outside) >= (bits of the room) x (1 - share)",
      all(o >= 4 * (1 - st / 4) - 1e-9 for o, st in bits), f"{len(bits)} settled wholes; closest: {min(o - (4 - st) for o, st in bits):.2f} bits to spare")


print("--- 5. The numbers for one metre, from one list")
ell, room, hubble, hbarc, me, alpha = 1.616e-35, 1.6e26, 1.37e26, 3.162e-26, 3.862e-13, 1 / 137.036   # Planck length, radius set by dark energy, c / expansion today, J m, electron length, strength of light
a = 1.
said = {
    "price of an edge (5, 6, 7, flow, 7b), 4 x 2a/room": (4 * 2 * a / room, 5e-26),
    "blur of where a region ends, 8 l/a": (8 * ell / a, 1e-34),
    "the room is curved, a^2/2 room^2": (a ** 2 / 2 / room ** 2, 2e-53),
    "gravity beyond first order, (l/a)^2": ((ell / a) ** 2, 3e-70),
    "ripples with the mass 1.4/room, 15 (a m)^2 (turn 5)": (15 * 2 * (a / room) ** 2, 3e-51),
    "misfit that the cone allows, l/a (turn 3)": (ell / a, 2e-35),
    "misfit with forces, once top speeds are equal (turn 3)": ((1 + np.log(a / ell) / 12) * (ell / a) ** 2 / 4 / np.pi ** 2, 5e-71),
    "unsharp radius, l/(2 root pi) in Planck lengths": (1 / 2 / np.sqrt(np.pi), .28),
    "the same with the factor 0.44 of turn 11": (.44 / 2 / np.sqrt(np.pi), .12),
    "a gram at one metre beside the openness of the edge (turn 15)": (2 * np.pi * 1e-3 * 9e16 / hbarc / (np.pi * room ** 2 / ell ** 2), 1e-82),
    "openness of light and neutrinos below w = -1 (turn 9)": (hbarc / 2 / np.pi * 3 * 2.9e9 / hubble / 5.3e-10, 6e-34),
    "Sprint 1 to 3: ripples fly apart, 1.5 (a/room)^(2/3)": (1.5 * (a / room) ** (2 / 3), 5e-18),
}
wrong = [k for k, (now_, then) in said.items() if not .5 < now_ / then < 2]
check("One of twelve numbers was calculated with another room than the rest: 3e-51 of turn 5 should be 1e-51. It has carried nothing since turn 7", len(wrong) == 1 and "1.4/room" in wrong[0], "; ".join(f"{k}: {v[0]:.1e}, said {v[1]:.0e}" for k, v in said.items() if k in wrong) or "none")
cross = (3.5e-28 / said["price of an edge (5, 6, 7, flow, 7b), 4 x 2a/room"][0]) ** (1 / 3)
check("The two largest errors change place at about 19 cm, as said. Below that, electrons in empty space are the larger one", .17 < cross < .21, f"{100 * cross:.0f} cm")


print("--- 6. The chain")
page = (first("collab/from_opus/frozen_s4", "docs/toe_sprint4_2026_12/frozen_s4") / "older/chain_turn9.md").read_text(encoding="utf-8")
cells = [[c.strip() for c in line.strip("|").split("|")] for line in page.splitlines() if line.startswith("|")]
table = {r[0].replace(" *", ""): r for r in cells if len(r) == 7 and r[0] != "Id" and not r[0].startswith("-")}
now = {k: (r[2].split(), r[3].split(), r[4].split()) for k, r in table.items()}


def follow(rows_):
    needs, above, depth, todo = {}, {}, {}, dict(rows_)
    while todo:
        ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
        if not ready:
            return None
        for k in ready:
            laws_, rests, under = todo.pop(k)
            needs[k] = set(laws_) | set(under) | set().union(*(needs[r] for r in rests))
            above[k] = set(rests) | set().union(*(above[r] for r in rests))
            depth[k] = 1 + max((depth[r] for r in rests), default=0)
    return needs, above, depth


needs, above, depth = follow(now)
inputs = set().union(*needs.values())
clauses = {x for x in inputs if not x.startswith("(")}
under_ = [sum(c in v for v in needs.values()) for c in ("(E)", "(L)")]
check("The table as it stands: 40 rows, no circle, longest path 16, 12 clauses and 2 conditions. (E) stands behind 30 rows and (L) behind 29", (len(now), max(depth.values()), len(clauses), sorted(inputs - clauses), under_) == (40, 16, 12, ["(E)", "(L)"], [30, 29]))

# What each known theorem takes for granted, and the row or condition that must deliver it. Read out of the proofs in this turn.
leans = {
    "rel": {"no sort of matter has odds zero in the empty state (theorem V)": ["C", "(E)"], "inner changes split off (Bargmann; Whitehead)": ["H", "C"]},
    "edge": {"answers of all places fix the whole": ["C"]},
    "H": {"small moves make a smooth group (Gleason, Montgomery, Zippin)": ["moves"]},
    "P": {"no order, so no disturbance (Lueders)": ["C", "H"]},
    "cone": {"double commutant": ["C"], "what has no totals couples to curvature only": ["rel"], "least power 3 for what splits light": ["rel", "C"], "what falls off slowest has no mass": ["C", "rel"], "odds never negative": ["C"], "waves faster than light cancel": ["rel", "H", "P"]},
    "6": {"a smaller side never tells more": ["C"], "the flux is the one of the cone": ["cone"]},
    "7": {"Borchers: energy has a floor": ["6"], "a shift takes the side into itself": ["H"], "the empty state is left alone by shifts": ["H", "(E)"], "nothing on either side has odds zero": ["C", "(E)"]},
    "flow": {"the factor 2 pi": ["7"], "half turns are moves": ["rel", "X"], "charge can be read outside": ["S"]},
    "reach": {"Reeh and Schlieder: a floor for all who move": ["6", "rel"], "every question fits into a cone": ["H"]},
    "9": {"Guido and Longo: the flow moves regions as a boost": ["flow", "rel"], "a cone reaches everything": ["reach"], "finitely many kinds": ["J", "P"], "Hollands and Longo: finite cost": ["flow"], "energy has a floor": ["6"]},
    "13": {"Guido and Longo: the flow moves regions as a boost": ["flow", "rel"], "a cone reaches everything": ["reach"], "finitely many kinds": ["J", "P"], "one sign is open for a full turn": ["X"]},
    "15": {"Ceyhan and Faulkner: flows of the sides on a light front": ["flow", "6"]},
    "7b": {"Lovelock: energy is kept": ["7"], "a relabelled ripple is no ripple": ["cone"], "odds never negative": ["C"]},
    "16": {"noise is a sum over masses": ["C", "rel"], "what jitters acts on all alike": ["cone"]},
    "hole": {"the edge is warm": ["flow"], "a thing costs the edge 2 pi m R": ["7"]},
    "M": {"a thing costs the edge 2 pi E r": ["7"]},
    "T": {"energy can be read far away": ["S", "G"], "it is a sum over pieces": ["D"]},
}
missing = [(row, what, r) for row, d in leans.items() for what, rs in d.items() for r in rs if r not in above[row] | needs[row]]
circles = [(row, what, r) for row, d in leans.items() for what, rs in d.items() for r in rs if r in above and row in above[r]]
total = sum(len(rs) for d in leans.values() for rs in d.values())
check("Every known theorem gets what it takes for granted from a row above it, and none from below", not missing and not circles, f"{total} needs of {sum(len(d) for d in leans.values())} steps; missing {missing}, circles {circles}")
early = sorted(k for k in now if "7" in above[k] and "flow" not in above[k] and k != "flow")
other = dict(now)
for k in ("M", "7b"):
    other[k] = (now[k][0], now[k][1] + ["flow"], now[k][2])
check("2 pi comes in at row 7 (Borchers), where the chain has it. Gemini's road, 2 pi first in 'flow', is open as well, but then M and 7b need an arrow from flow. No circle, the same 14 inputs",
      early == ["7b", "M", "dark"] and follow(other) is not None and set().union(*follow(other)[0].values()) == inputs, "rest on 7 and not on flow: " + " ".join(early) + f"; longest path then {max(follow(other)[2].values())}")

falls = {c: sum(c in v for v in needs.values()) for c in clauses}
wider = dict(now)
wider["C"] = (now["C"][0] + ["1a"], now["C"][1], now["C"][2])
check("Every other row stands on the first one, 'odds'. So what 'open' means carries the whole chain", all("odds" in above[k] for k in now if k != "odds") and not above["odds"], f"{sum('odds' in v for v in above.values())} of {len(now) - 1}")
check("C uses 1a (same odds for all questions, same state). Written into its row it changes no count, since it already came in through U",
      "1a" not in now["C"][0] and {c: sum(c in v for v in follow(wider)[0].values()) for c in clauses} == falls and set().union(*follow(wider)[0].values()) == inputs, f"1a stands behind {falls['1a']} rows before and after")

swing, share_, block = [], 1 / 3, 8                                                    # the other answer is possible every time, but the shares swing between 1/3 and 2/3 over longer and longer stretches
while len(swing) < 40000:
    swing += list(rng.random(block) < share_)
    share_, block = 1 - share_, 2 * block
swing = np.array(swing[:40000])
steady = rng.random(40000) < .5


def best(run, price, window):
    """log of the capital of one who bets a tenth on the side that came most often in the last tries, at a fixed price. Uses the past only."""
    seen = np.concatenate([[0], np.cumsum(run)])
    n = np.arange(window, len(run))
    side = (seen[n] - seen[n - window]) / window > price
    won = np.where(side == run[n], np.where(side, 1 / price, 1 / (1 - price)) - 1, -1.)
    return np.log1p(.1 * won).sum()


prices = np.linspace(.2, .8, 13)
gain = {name: [max(best(run, q, w) for w in (25, 101)) for q in prices] for name, run in (("swinging", swing), ("steady", steady))}
check("'Open' in the bare sense ('the other answer was possible') gives no odds: in a world whose shares swing for ever, a simple method beats every fixed price. In a steady world one price stands",
      min(gain["swinging"]) > 100 and sorted(gain["steady"])[0] < 0, f"least log gain {min(gain['swinging']):.0f} against {min(gain['steady']):.0f}")

names, bad = 0, []
for key, r in table.items():
    for module, listed in re.findall(r"`(\w+): ([^`]+)`", r[5]):
        file = ROOT / f"proofs/agda/Opus/{module}.agda"
        source = file.read_text(encoding="utf-8") if file.is_file() else ""
        for name in (x.strip() for x in listed.split(",")):
            names += 1
            if not re.search(rf"^\s*{re.escape(name)}\s*:", source, re.M):
                bad.append((key, module, name))
check("Every lemma that the table names is there", names > 40 and not bad, f"{names} names" + (f"; not found: {bad}" if bad else ""))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
