"""Sprint 5, turn 7. A finite room that lasts for ever, forwards or backwards, has no true traces.

Part 1  Gemini's world 1B: a pure state that has moved for ever and never repeats. What a viewpoint in it can trust.
Part 2  What is left when all moments count alike never changes, so it could only be its own ground.
Part 3  Our own world with an endless end: how long the end may last.
Part 4  An end that comes by chance, and the window it leaves for dark energy.

Run:  python -B -X utf8 -W error s5_t007_no_endless_room.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- 1
print("--- 1. A past without end that never repeats")
D = 512
energy = np.sort(rng.random(D)) * 40                                          # no two gaps alike
amp = rng.normal(size=D) + 1j * rng.normal(size=D)
amp /= np.linalg.norm(amp)
at = lambda t: amp * np.exp(-1j * energy * np.asarray(t)[..., None])          # the state, moment by moment
now, before = at(0.), at(-1.)
frame = rng.normal(size=(D, D // 2)) + 1j * rng.normal(size=(D, D // 2))      # a trace that costs one bit and fits the state of now
frame[:, 0] = now
frame = np.linalg.qr(frame)[0]


def trusted(moments):
    """The trace is there. How likely is it that the state one step before was the one it tells of, if any of these moments may be the one?"""
    psi = at(moments)
    seen = (abs(psi @ frame.conj()) ** 2).sum(1)
    was = abs(at(np.asarray(moments) - 1.) @ before.conj()) ** 2              # the past it tells of, and then the trace, which is certain
    return was.sum() / seen.sum()


late = 1e4 + np.arange(4000) * 7.3
overlap = (abs(at(late) @ now.conj()) ** 2).max()
known, any_moment = trusted(np.array([0.])), trusted(-late)
check("Whoever knows which moment it is can trust the trace. Whoever only has the trace cannot: all moments count alike, and the odds are those of an empty room",
      abs(known - 1) < 1e-9 and any_moment < 8 / D and overlap < .1, f"moment known: {known:.2f}, moment open: {any_moment:.4f}, empty room {2 / D:.4f}; nearest return {overlap:.3f}")

# ---------------------------------------------------------------- 2
print("--- 2. What is left when all moments count alike")
d = 24
E_ = (np.arange(d) + .3 * rng.random(d)) * .37                                 # no two alike
c = rng.normal(size=d) + 1j * rng.normal(size=d)
c /= np.linalg.norm(c)
ts = np.arange(200000) * 1.7
mean = np.zeros((d, d), complex)
for block in np.array_split(ts, 20):
    p = c * np.exp(-1j * E_ * block[:, None])
    mean += p.T @ p.conj() / len(ts)
moved = np.exp(-1j * E_ * 3.3)[:, None] * mean * np.exp(1j * E_ * 3.3)[None, :]
check("The mean over all moments does not change from one moment to the next. If something is settled in it, its only ground is the very same thing",
      abs(mean - np.diag(abs(c) ** 2)).max() < 1e-2 and abs(moved - mean).max() < 1e-2, f"largest change {abs(moved - mean).max():.0e}")
order = lambda w: np.log(len(w)) + np.log(np.max(w))
ring = np.zeros(2 ** 10)
ring[:3] = 1 / 3                                                              # three states for ever
check("In a typical state next to nothing is left settled. In the world of three states almost everything is",
      order(abs(amp) ** 2) < 3 and order(ring) > 5, f"{order(abs(amp) ** 2) / np.log(2):.1f} of 9 bits against {order(ring) / np.log(2):.1f} of 10 bits, by the most likely way")

# ---------------------------------------------------------------- 3
print("--- 3. Our own world, if its end has no end")
CELLS, COPIES = 14, 6
size = 2 ** CELLS
blank = np.array([0, 1])                                                      # the beginning: one open fact, all papers blank
bits = (np.arange(size)[:, None] >> np.arange(CELLS)) & 1
written = np.arange(size)
for k in range(1, CELLS):
    written = written ^ (bits[:, 0] << k)                                     # the fact is copied onto all papers
tells = bits[:, 1:1 + COPIES].all(1)                                          # the trace: six papers say 1. It costs six bits
halves, ends = [], []
for _ in range(31):
    stir = rng.permutation(size)                                              # and then the room stirs for ever
    x = written[blank]
    hits = np.zeros(4000)
    hits[0] = tells[x].sum() / 2
    for t in range(1, len(hits)):
        x = stir[x]
        hits[t] = tells[x].sum() / 2
    odds = hits[0] / np.cumsum(hits)                                          # only the first moment is what the trace tells of
    halves.append(np.argmax(odds < .5) if odds[-1] < .5 else len(hits))
    ends.append(odds[-1])
half = np.median(halves)
check("Right after the beginning the trace is true. If the end lasts and every moment counts, false traces win after about e^(cost of the trace) moments",
      hits[0] == .5 and 2 ** COPIES / 3 < half < 2 ** COPIES * 4 and np.median(ends) < .05,
      f"cost {COPIES} bits: 2^{COPIES} = {2 ** COPIES}, false ones win after {half:.0f} steps, after 4000 steps the odds are {np.median(ends):.3f} (middle of 31 laws)")
fits = []
for cost in (3, 4, 5, 6, 7):
    good = rng.random((400, 2 ** cost * 12)) < 2. ** -cost
    fits.append((np.argmax(good, 1) + 1).mean() / 2 ** cost)
check("A trace of cost κ turns up by chance once in e^κ moments", all(.75 < f < 1.3 for f in fits), ", ".join(f"{f:.2f}" for f in fits))

# ---------------------------------------------------------------- 4
print("--- 4. An end by chance")
p = 1e-3
life = rng.geometric(p, 100000)
young = life[life > 500] - 500
check("A room can end though all its moments are alike: at every moment with the same chance. Then it does not grow old", abs(young.mean() * p - 1) < .03, f"mean time left: {life.mean():.0f} at first, {young.mean():.0f} after 500 steps")
ell_time, c_ = 5.391e-44, 2.998e8
R = 1.7e26
least = np.log10(R / c_ / ell_time)
most = 4.4e69 / np.log(10)
check("The window for the end of our room: longer than light needs to cross it (row dark), shorter than false thinkers need to win", least < 65 < most, f"between 10^{least:.0f} and 10^({most:.1e}) Planck times. Nothing to measure there")
S = 3.3e122
check("The clause itself asks for less: one true trace, however large. Then the end must only be shorter than the time in which all returns", 4.4e69 < S / 2, f"10^({S / np.log(10):.1e}) Planck times")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
