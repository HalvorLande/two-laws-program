"""Sprint 5, turn 3. What has waited for ever does not begin, and where order comes from.

Part 1  Gemini's third kind of past: a small room that was always the same and then started to grow.
Part 2  The bookkeeping of order. New ways are either set by what is at hand, or they are strangers.
Part 3  A stranger may be in perfect order for itself. For me it is open, and takes no record.
Part 4  One beginning seen from many places: alike, and sharing. Strangers share nothing.
Part 5  Our sky: how much came from strangers, and how far growth must have sped up.

Run:  python -B -X utf8 -W error s5_t003_order_from_within.py [seed]
"""
import sys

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


def vector(n):
    v = rng.normal(size=n) + 1j * rng.normal(size=n)
    return v / np.linalg.norm(v)


def openness(rho):
    e = np.linalg.eigvalsh(rho)
    e = e[e > 1e-13]
    return float(-(e * np.log(e)).sum())


def part(psi, keep):
    """State of the places in 'keep' for a pure state of many bits."""
    n = psi.ndim
    m = np.transpose(psi, list(keep) + [i for i in range(n) if i not in keep]).reshape(2 ** len(keep), -1)
    return m @ m.conj().T


def shared(psi, a, b):
    return openness(part(psi, a)) + openness(part(psi, b)) - openness(part(psi, a + b))


# ---------------------------------------------------------------- 1
print("--- 1. A small room that has waited for ever")


def waited(K, now, t):
    """Largest chance that a room which is in the state 'now' has got through its last t steps without starting to grow."""
    back = np.linalg.matrix_power(np.linalg.inv(K), t) @ now
    return 1 / np.linalg.norm(back) ** 2


D, quiet = 10, 3                                                              # 3 of the 10 ways never set growth off
W = unitary(D)
U = W @ np.block([[unitary(quiet), np.zeros((quiet, D - quiet))], [np.zeros((D - quiet, quiet)), unitary(D - quiet)]]) @ W.conj().T
v = W[:, quiet:] @ vector(D - quiet)                                          # what sets growth off, with a small chance per step
chance = .05
K = (np.eye(D) - (1 - np.sqrt(1 - chance)) * np.outer(v, v.conj())) @ U       # a step in which it does not start
size = np.sort(abs(np.linalg.eigvals(K)))
calm = W[:, :quiet] @ vector(quiet)
live = np.sqrt(1 - 1e-3) * calm + np.sqrt(1e-3) * W[:, quiet:] @ vector(D - quiet)      # 99.9 % calm
times = (0, 500, 2000, 8000)
rows = [waited(K, live, t) for t in times]
never = [abs(v.conj() @ np.linalg.matrix_power(U, k) @ calm) ** 2 for k in range(-2000, 200, 7)]     # long ago and from now on
check("A room that can set off growth at any time from now on cannot have waited for ever: the chance goes to nothing. A room that has waited for ever never starts",
      size[D - quiet - 1] < 1 - 1e-6 and all(a > b for a, b in zip(rows, rows[1:])) and rows[-1] < 1e-6 and max(never) < 1e-20,
      ", ".join(f"{t} steps: {r:.1e}" for t, r in zip(times, rows)) + f"; calm room: its chance to start, at any time, is {max(never):.0e}")
n = 400                                                                       # the same in a room with a law without chance
law = rng.permutation(n)
trigger = rng.integers(n)
ok = True
for now in range(n):
    x, before = law[now], []
    while x != now:
        before.append(x)
        x = law[x]
    if now == trigger:
        x, seen = now, False                                                  # go back in steps until the trigger shows up again
        inverse = np.argsort(law)
        x = inverse[x]
        for _ in range(n):
            seen |= x == trigger
            x = inverse[x]
        ok &= seen
check("The same without chance: if the state of now sets growth off, it was there before and had set it off then", ok, f"law on {n} states")

# ---------------------------------------------------------------- 2
print("--- 2. The bookkeeping of order")


def life(events, stirs=True):
    """A room starts with nothing. w: a new bit set by what is at hand. s: a stranger, a bit tied to something that never reached me.
    A number between 0 and 1: a bit with that much of a stranger. Gives order = ln D - openness after every event."""
    psi, room, order, brought = np.ones((), complex), [], [], []
    for e in events:
        p = {"w": 0., "s": .5}.get(e, None)
        p = e / 2 if p is None else p
        old = openness(part(psi, room)) if room else 0.
        new = psi.ndim
        psi = np.multiply.outer(psi, np.diag(np.sqrt([1 - p, p])).astype(complex))
        room.append(new)
        if stirs and len(room) > 1:
            for _ in range(3):
                i, j = rng.choice(room, 2, replace=False)
                psi = np.moveaxis(np.tensordot(unitary(4).reshape(2, 2, 2, 2), psi, axes=((2, 3), (i, j))), (0, 1), (i, j))
        s = openness(part(psi, room))
        order.append(len(room) * np.log(2) - s)
        brought.append(s - old)
    return np.array(order) / np.log(2), np.array(brought) / np.log(2)


story = list(rng.permutation(["w"] * 4 + ["s"] * 2))
order, brought = life(story)
want = np.cumsum([e == "w" for e in story])
check("Order = what a room can hold minus what is open in it. It grows by one bit for each bit set by what is at hand, by none for a stranger, and stirring does not change it",
      np.allclose(order, want, atol=1e-9), "".join(story) + " → " + ", ".join(f"{abs(o):.0f}" for o in order))
strangers = life(["s"] * 6)[0]
check("A room that only strangers come into has no order at any time (world W5)", abs(strangers).max() < 1e-9)
mixed = [float(x) for x in rng.random(6)]
order, brought = life(mixed)
check("In between: order gained = new ways minus the openness they bring", np.allclose(np.diff(np.r_[0, order]), 1 - brought, atol=1e-9) and (brought > 0).all() and (brought < 1).all(),
      ", ".join(f"{b:.2f}" for b in brought) + " bits brought by 6 bits")

# ---------------------------------------------------------------- 3
print("--- 3. A stranger in perfect order")
six = [np.array(v_, complex) / np.linalg.norm(v_) for v_ in ((1, 0), (0, 1), (1, 1), (1, -1), (1, 1j), (1, -1j))]


def record(paper):
    """What a paper tells about a fact with even odds that is copied onto it."""
    flip = [np.eye(2), np.eye(2)[::-1]]                                       # the fact 1 turns the paper over
    rho = sum(np.kron(np.diag([1. - f, f]), flip[f] @ paper @ flip[f]) for f in (0, 1)) / 2
    t = rho.reshape(2, 2, 2, 2)
    return openness(np.einsum("abcb->ac", t)) + openness(np.einsum("abad->bd", t)) - openness(rho)


known = record(np.outer(six[0], six[0].conj()))
unknown = record(sum(np.outer(s, s.conj()) for s in six) / 6)
turn = unitary(2)
moved = sum(np.outer(turn @ s, (turn @ s).conj()) for s in six) / 6
check("A paper that is settled, but by nothing at hand, takes no record. Settled is not enough: I must have the ground at hand (2c)",
      abs(known - np.log(2)) < 1e-9 and abs(unknown) < 1e-9 and np.allclose(moved, np.eye(2) / 2), f"known paper {known / np.log(2):.2f} bit, stranger's paper {abs(unknown):.2f} bit")

# ---------------------------------------------------------------- 4
print("--- 4. One beginning seen from many places")
sym = np.array([[1, 0, 0, 0], [0, 2 ** -.5, 2 ** -.5, 0], [0, 0, 0, 1]], complex).T         # both halves alike (2a)
split = (sym @ unitary(3)[:, :2]).reshape(2, 2, 2)                             # one place becomes two, nothing is lost


def tree(depth, start):
    psi = start.reshape(2)
    for _ in range(depth):
        for i in range(psi.ndim - 1, -1, -1):
            psi = np.moveaxis(np.tensordot(split, psi, axes=(2, i)), (0, 1), (i, i + 1))
    return psi


def gap(a, b):
    return .5 * abs(np.linalg.eigvalsh(a - b)).sum()


first = vector(2)
leaf = tree(3, first)
places = [part(leaf, [i]) for i in range(8)]
far = [shared(tree(d, first), [0], [2 ** (d - 1)]) / np.log(2) for d in (1, 2, 3, 4)]      # the two halves of the first split, followed on
pair = np.eye(2) / np.sqrt(2)
none = shared(np.multiply.outer(pair, pair).astype(complex), [0], [2])           # two strangers
spread = max(gap(places[0], p) for p in places)
many = [part(tree(0, vector(2)), [0]) for _ in range(8)]
apart = max(gap(many[0], p) for p in many)
check("Eight places from one beginning have the same odds for every question. Eight strangers, each in order for itself, do not",
      spread < 1e-9 and apart > .2, f"largest difference {spread:.0e} against {apart:.2f}")
check("Two places that were one share something, and ever less as time goes on, but not nothing. Strangers share nothing",
      far[0] > far[1] > far[2] > far[3] > 1e-9 and abs(none) < 1e-9, "1, 2, 3, 4 steps after they parted: " + ", ".join(f"{f:.1e}" for f in far) + " bits")
side, waves = 48, []
k = 2 * np.pi * np.fft.fftfreq(side)
k2 = k[:, None, None] ** 2 + k[None, :, None] ** 2 + k[None, None, :] ** 2
k2[0, 0, 0] = np.inf
for _ in range(12):
    f = abs(np.fft.fftn(rng.normal(size=(side,) * 3)) / k2) ** 2 / side ** 6  # every place bends by itself: size of place = 1 / bend = white noise
    shells = [(np.sqrt(k2) > a) & (np.sqrt(k2) < 1.3 * a) for a in (.3, .6, 1.2)]
    waves.append([np.sqrt(f[q].mean() * np.exp(1.5 * np.log(k2[q]).mean())) for q in shells])      # unevenness per wavelength
w_ = np.mean(waves, 0)
slope = np.polyfit(np.log([.3, .6, 1.2]), np.log(w_), 1)[0]
check("Does it help that there are so many strangers? Not for the bend of space: if every place bends by itself, the unevenness grows as the root of the distance",
      abs(slope + .5) < .1, f"power of the distance {-slope:.2f}, by count 1/2")

# ---------------------------------------------------------------- 5
print("--- 5. Our sky")
Om, Or = .315, 9.2e-5
OL = 1 - Om - Or
hub = lambda a: np.sqrt(Om / a ** 3 + Or / a ** 4 + OL)
def light(a0, a1, n=20001):
    x = np.linspace(np.log(a0), np.log(a1), n)
    y = 1 / (np.exp(x) * hub(np.exp(x)))
    return float(((y[1:] + y[:-1]) / 2 * np.diff(x)).sum())                    # distance that light covers, in units of c / H0


rec = 1 / 1090.
near, sky = light(1e-12, rec), light(rec, 1.)
patches = 4 * (sky / near) ** 2                                                # the sky in circles of one patch
check("Without a time of faster and faster growth, the sky consists of tens of thousands of patches that had never touched when the light was set free",
      5e3 < patches < 5e4 and abs(np.degrees(near / sky) - 1.2) < .2, f"{patches:.0f} patches, {np.degrees(near / sky):.1f} degrees in radius. Yet on 2 to 5 degrees they have been seen to share")
c, H0, hbar, kB, G, T0 = 2.99792458e8, 67.4e3 / 3.0857e22, 1.054571817e-34, 1.380649e-23, 6.6743e-11, 2.7255
mP = np.sqrt(hbar * c / G) * c ** 2 / kB
rows = []
for name, T in (("10^16 GeV", 1.16e29), ("10^9 GeV", 1.16e22), ("weak force", 1.8e15)):
    a = (3.91 / 106.75) ** (1 / 3) * T0 / T
    rate = np.sqrt(8 * np.pi ** 3 / 90 * 106.75) * (T / mP) ** 2 * np.sqrt(c ** 5 / (hbar * G))
    rows.append((name, np.log(a * rate / H0 * (sky - near))))                  # two opposite ends of the sky have a past in common
check("For any two places in our sky to have a past in common, sped-up growth must have made all lengths at least e^N times longer",
      all(20 < n_ < 75 for _, n_ in rows) and rows[0][1] > rows[1][1] > rows[2][1], ", ".join(f"N = {n_:.0f} if it ended at {nm}" for nm, n_ in rows))
rate = []
for w in (1 / 3, 0, -1 / 3 - 1e-3, -1 / 3 + 1e-3, -1):
    a = np.array([1., 1.01])
    reach = 1 / (a * a ** (-1.5 * (1 + w)))                                    # size of the room at hand, measured by the places in it
    rate.append(reach[1] - reach[0])
check("The room at hand takes in ever new places if growth slows down, and hands them out if it speeds up. An empty room with dark energy speeds up by itself (7b)",
      rate[0] > 0 and rate[1] > 0 and rate[2] < 0 < rate[3] and rate[4] < 0, "the border is w = -1/3")
can, heat, holes = 2.3e122, 3.1e88, 1e104
check("Of the ways in our room, at most one in 10^18 can have come in open. The rest was set by what was at hand", heat / can < 1e-33 and holes / can < 1e-17, f"heat {heat / can:.0e}, with holes {holes / can:.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
