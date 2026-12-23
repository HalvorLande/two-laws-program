"""Sprint 2, turn 11. Why does the net answer to matter?

Principle under test:  given what has been settled, nothing else is preferred.
For the full description of one side of a cut in empty space this means: all
alternatives that the room allows are alike.

A side is a room of D alternatives. A cut groups them by what can be seen behind
it. For each thing seen, a number of alternatives is left: the room of the links.
The price of a cut is (average log of that number) + (visible entropy).

Run:  python -B -X utf8 -W error s2_t011_nothing_preferred.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 11
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def shannon(p):
    p = np.asarray(p, float)
    p = p[p > 1e-15]
    return float(-(p * np.log(p)).sum())


def entropy(rho):
    return shannon(np.linalg.eigvalsh(rho))


def seen(rho, view):
    """Odds of what is visible, and the room left for the links."""
    kinds = np.unique(view)
    odds = np.array([np.trace(rho[np.ix_(view == k, view == k)]).real for k in kinds])
    room = np.array([(view == k).sum() for k in kinds])
    return odds, room


def price(rho, view, area=None):
    odds, room = seen(rho, view)
    return shannon(odds) + float(odds @ (np.log(room) if area is None else area))


def unitary(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))


def small_change(d):
    """A measurement on the full side with average zero and size one."""
    b = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    b = b + b.conj().T + np.diag(6 * np.sqrt(d) * rng.normal(size=d))
    b -= np.trace(b).real / d * np.eye(d)
    return b / abs(np.linalg.eigvalsh(b)).max()


def random_state(d, rank):
    a = rng.normal(size=(d, rank)) + 1j * rng.normal(size=(d, rank))
    r = a @ a.conj().T
    return r / np.trace(r).real


# Two cuts around the same side. Behind the near cut one sees only a. Behind the
# far cut one sees (a, b), where b is the matter between the cuts.
ways = rng.integers(2, 15, size=(3, 3))
ways[0, 0], ways[2, 2] = 3, 14                      # never all equal
D = int(ways.sum())
labels = [(a, b) for a in range(3) for b in range(3) for _ in range(ways[a, b])]
view_far = np.array([3 * a + b for a, b in labels])
view_near = np.array([a for a, b in labels])
one = np.eye(D)
FULL = np.log(D)

print("--- 1. Unprejudiced means uniform")
shift, phase = np.roll(np.eye(5), 1, 0), np.diag(np.exp(2j * np.pi * np.arange(5) / 5))
eqs = np.vstack([np.kron(u, u.conj()) - np.eye(25) for u in (shift, phase)])
free = 25 - np.linalg.matrix_rank(eqs)
check("Only one state of a room is left alone by every reversible change of the room",
      free == 1, f"states left alone: {free}")

print("--- 2. The net answers, by exactly the right amount")
odds, room = seen(one / D, view_far)
K = -np.log(odds)

b = small_change(D)
while abs(float(seen(b / D, view_far)[0] @ K)) < 2e-3:
    b = small_change(D)
slope, bend = {}, {}
for name, view in (("far", view_far), ("near", view_near)):
    up, down = (price((one + s * 1e-3 * b) / D, view) for s in (1, -1))
    slope[name], bend[name] = (up - down) / 2e-3, (up + down - 2 * FULL) / 1e-6
odds_b, _ = seen(b / D, view_far)
visible = float(odds_b @ K)
area = float(odds_b @ np.log(room))
check("A small change moves the visible entropy, and the links take away the same amount",
      abs(visible) > 1e-3 and abs(visible + area) < 1e-12, f"visible {visible:+.4f}, links {area:+.4f}")
check("So at both cuts the price does not move at first order",
      max(abs(slope["far"]), abs(slope["near"])) < 1e-6 and bend["far"] < -1e-4,
      f"slopes {slope['far']:.0e} and {slope['near']:.0e}, second order {bend['far']:.3f} and {bend['near']:.3f}")

print("--- 3. The proof: two inequalities")
worst_low, worst_rule = np.inf, np.inf
for _ in range(60):
    c, eps = small_change(D), rng.uniform(0.02, 0.95)
    rho = (one + eps * c) / D
    s = entropy(rho)
    worst_low = min(worst_low, s - (FULL - eps**2 * np.trace(c @ c).real / D))
    worst_rule = min(worst_rule, price(rho, view_far) - s, price(rho, view_near) - s)
check("Full entropy falls by at most the square of the change, for change and opposite alike", worst_low > 0,
      f"smallest margin {worst_low:.1e}")
check("Full entropy is at most the price of either cut, in 60 changed states", worst_rule > 0, f"smallest margin {worst_rule:.1e}")
margin = min(min(price(r, view_far), price(r, view_near)) - entropy(r)
             for r in (random_state(D, int(rng.integers(1, D + 1))) for _ in range(150)))
check("The same in 150 random states, far from empty", margin > 0, f"smallest margin {margin:.2f}")

# Many regions side by side: the change in N independent places
spectrum = np.linalg.eigvalsh(b)
eps = 0.3
loss_one = FULL - entropy((one + eps * b) / D)
three = np.einsum("i,j,k->ijk", *[(1 + eps * spectrum) / D] * 3).ravel()
check("Effects of far-apart changes add up by themselves (three regions)",
      abs((3 * FULL - shannon(three)) - 3 * loss_one) < 1e-9, f"loss {3 * FULL - shannon(three):.6f} = 3 x {loss_one:.6f}")

print("--- 4. What the principle excludes")
fixed = 5
view_f = np.repeat(np.arange(6), fixed)
prefer = np.exp(-rng.uniform(0.3, 1.0) * np.arange(6))
prefer /= prefer.sum()
rho_f = np.diag(np.repeat(prefer / fixed, fixed))
change = np.diag(rng.normal(size=30))
change -= np.trace(rho_f @ change) * np.eye(30)
change /= abs(np.diag(change)).max()
fall = (price(rho_f @ (np.eye(30) + 1e-4 * change), view_f) - price(rho_f @ (np.eye(30) - 1e-4 * change), view_f)) / 2e-4
check("Fixed net with thermal matter: the full state must prefer something, and the price moves",
      30 * np.diag(rho_f).max() > 1.5 and abs(fall) > 1e-3,
      f"most preferred alternative {30 * np.diag(rho_f).max():.1f} times the average, slope {fall:+.3f}")

# Same answering net, but the empty state prefers something without a reason
tilt = np.exp(rng.normal(size=9))[view_far]
rho_t = np.diag(tilt / tilt.sum())
c = np.diag(rng.normal(size=D))
c -= np.trace(rho_t @ c) * one
c /= abs(np.diag(c)).max()
d_far, d_near = [(price(rho_t @ (one + 1e-4 * c), v) - price(rho_t @ (one - 1e-4 * c), v)) / 2e-4 for v in (view_far, view_near)]
check("If empty space prefers anything beyond the count, the two cuts answer differently", abs(d_far - d_near) > 1e-4,
      f"far {d_far:+.4f}, near {d_near:+.4f}")

print("--- 5. 'No cut beats another' is only true at first order")


def distance(rho, view):
    """How well what is behind the cut can be told from empty space."""
    p, w = seen(rho, view)
    q = w / D
    keep = p > 1e-15
    return float((p[keep] * np.log(p[keep] / q[keep])).sum())


states = [random_state(D, int(rng.integers(1, D + 1))) for _ in range(200)]
gaps = np.array([price(r, view_near) - price(r, view_far) for r in states])
rel = np.array([distance(r, view_far) - distance(r, view_near) for r in states])
check("The near cut never costs less than the far one: a second law along the cuts",
      gaps.min() > -1e-12, f"gaps from {gaps.min():.1e} to {gaps.max():.2f}")
lump = np.diag((view_far == 0) / ways[0, 0])
check("With real matter it costs strictly more, so cuts do beat each other",
      price(lump, view_near) - price(lump, view_far) > 0.1, f"gap {price(lump, view_near) - price(lump, view_far):.2f} for a lump between the cuts")
check("The difference is what one can tell behind the far cut and not behind the near one",
      np.abs(gaps - rel).max() < 1e-10)
check("Empty space is unbeaten: no state has a dearer cut", max(price(r, v) for r in states for v in (view_far, view_near)) < FULL)

print("--- 6. The viewpoint must be on the books")
# Matter with two levels, a clock q = 0 .. n-1, room for links 2^(L - level - q).
# Raising the matter lets the clock pay, so the room for links stays the same.
n = 10
L = n
cells = [(m, q, k) for m in (0, 1) for q in range(n) for k in range(2 ** (L - m - q))]
index = {c: i for i, c in enumerate(cells)}
raise_ = np.zeros((len(cells), len(cells)))
for (m, q, k), i in index.items():
    if m == 0 and q > 0:
        raise_[index[(1, q - 1, k)], i] = 1
lower_raise, raise_lower = raise_.T @ raise_, raise_ @ raise_.T
level = np.array([c[0] for c in cells])
clock = np.array([c[1] for c in cells])
flat = np.full(len(cells), 1 / len(cells))
want = (2 / 3, 1 / 3)
got = [float(np.diag(x) @ flat) for x in (lower_raise, raise_lower)]
check("With nothing at all settled, raising and lowering the matter come out alike, so boosts would do nothing",
      abs(got[0] - got[1]) < 1e-12 and abs(got[0] - want[0]) > 0.3, f"both {got[0]:.3f}, thermal matter needs 0.667 and 0.333")
odds_m = [float(flat[level == m].sum()) for m in (0, 1)]
check("The odds of the matter itself are thermal all the same", abs(odds_m[0] / odds_m[1] - 2) < 0.01, f"{odds_m[0]:.3f} and {odds_m[1]:.3f}")
errors = []
for lo, hi in ((0, 2), (0, 5), (0, 10)):
    room_q = np.array([(clock == q).sum() for q in range(n)])
    read = np.where((clock >= lo) & (clock < hi), 1.0, 0.0) / room_q[clock] / (hi - lo)
    errors.append(abs(float(np.diag(lower_raise) @ read) - want[0]))
check("Once the clock of the viewpoint is settled over a wide range, the thermal values come back",
      errors[0] > errors[1] > errors[2] and errors[2] < 0.08, "error " + ", ".join(f"{e:.3f}" for e in errors) + " for 2, 5 and 10 ticks")
window = np.where((clock >= 3) & (clock < 9), 1.0, 0.0) / np.array([(clock == q).sum() for q in range(n)])[clock] / 6
got = [float(np.diag(x) @ window) for x in (lower_raise, raise_lower)]
check("Away from the ends of the clock they are exact", abs(got[0] - want[0]) < 1e-12 and abs(got[1] - want[1]) < 1e-12)

print("--- 7. Does known gravity have a state that nothing beats?")


def horizons(mass, dark):
    """Areas/4 (with G = 1) of all horizons around a mass, dark = Lambda / 3."""
    r = np.roots([-dark, 0, 1, -2 * mass]) if dark else np.array([2 * mass])
    r = np.sort(r[(abs(np.imag(r)) < 1e-7) & (np.real(r) > 1e-9)].real)
    return np.pi * r**2


empty = np.pi
masses = np.linspace(1e-4, 0.999 / np.sqrt(27), 60)
sums = np.array([horizons(m, 1.0).sum() for m in masses])
check("With positive dark energy empty space has the most entropy, whatever mass one puts in",
      (sums < empty).all() and (np.diff(sums) < 0).all() and abs(sums[-1] / empty - 2 / 3) < 0.02, f"largest mass leaves {sums[-1] / empty:.3f} of it")
tiny = 1e-6
check("The horizon loses exactly the thermal cost of the mass: 2 pi x mass x radius",
      abs((horizons(tiny, 1.0)[-1] - empty) / (-2 * np.pi * tiny) - 1) < 1e-4)
grow = [np.array([horizons(m, d).sum() for m in (1, 10, 100, 1000)]) for d in (0.0, -1.0)]
check("Without it, or with negative dark energy, entropy grows without limit: no such state",
      all((np.diff(g) > 0).all() and g[-1] > 50 * g[0] for g in grow), ", ".join(f"{g[0]:.0f} to {g[-1]:.0f}" for g in grow))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
