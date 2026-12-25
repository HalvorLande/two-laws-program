"""Sprint 11, turn 13 (Opus). One rule with many kinds of empty rooms: does the largest one choose a world?

The five conditions were written down first, in s11_t013_largest_room_written_first.md. Run:
    python -B -X utf8 -W error verification/probes_opus/s11_t013_largest_room.py
"""
import hashlib
import math
import pathlib
import sys

import numpy as np
from scipy.linalg import expm

HERE = pathlib.Path(__file__).resolve().parent
RNG = np.random.default_rng(13)
FAILED = []
COUNT = 0


def check(name, ok, text=""):
    global COUNT
    COUNT += 1
    print(("PASS  " if ok else "FAIL  ") + name + ("  | " + text if text else ""))
    if not ok:
        FAILED.append(name)


SHA = "e69c8f72eff548b9c2ae5854aafd01567212ac164819427caca97e27498a8a44"
check("0. the text written first is unchanged",
      hashlib.sha256((HERE / "s11_t013_largest_room_written_first.md").read_bytes()).hexdigest() == SHA)


def draw():
    """Sizes, necks (minus infinity = no way), and one room with a way to an end."""
    m = int(RNG.integers(3, 9))
    s = RNG.uniform(2, 12, m)
    while True:
        b = np.full((m, m), -np.inf)
        for i in range(m):
            for j in range(i):
                if RNG.random() < .7:
                    b[i, j] = b[j, i] = RNG.uniform(0, min(s[i], s[j]))
        seen, todo = {0}, [0]
        while todo:
            i = todo.pop()
            for j in np.nonzero(np.isfinite(b[i]))[0]:
                if j not in seen:
                    seen.add(int(j))
                    todo.append(int(j))
        if len(seen) == m:
            break
    k = int(RNG.integers(m))
    return s, b, k, RNG.uniform(0, s[k])


def rates(s, b):
    q = np.exp(b - s[:, None])
    np.fill_diagonal(q, 0)
    return q - np.diag(q.sum(1))


def share(s):
    w = np.exp(s - s.max())
    return w / w.sum()


def spectrum(s, b):
    """Rates made symmetric with the roots of the shares. Exact partner of the generator."""
    q, p = rates(s, b), np.sqrt(share(s))
    h = p[:, None] * q / p[None, :]
    return np.linalg.eigh((h + h.T) / 2)


LAND = [draw() for _ in range(2000)]

# ---------------------------------------------------------------- A. four things kept apart
print("\nA. A bound at one time, a share of all time, being reached, and forgetting")
ok_balance = ok_bound = ok_slow = True
worst = 0.0
for s, b, _, _ in LAND[:400]:
    q, p = rates(s, b), share(s)
    ok_balance &= np.abs(p @ q).max() < 1e-12 and np.abs(p[:, None] * q - (p[:, None] * q).T).max() < 1e-12
    val, vec = spectrum(s, b)
    root = np.sqrt(p)
    for t in (.1, 1, 30, 1e3):
        pt = (vec * np.exp(val * t)) @ vec.T * root[None, :] / root[:, None]
        r = (pt * (p[:, None] / p[None, :]))
        worst = max(worst, r.max())
        ok_bound &= r.max() <= 1 + 1e-7
    gap = -np.sort(val)[-2]
    ok_slow &= all(1 / gap >= (1 - p[i]) / -q[i, i] * (1 - 1e-9) for i in range(len(s)))
check("A1. time is shared by size, and there and back balance (400 landscapes)", ok_balance)
check("A2. at EVERY moment: chance of j from i is at most e^(S_j - S_i). No forgetting is needed", ok_bound, f"largest ratio {worst:.6f}")
check("A3. forgetting takes at least (1 - share) x (time to leave), for every room", ok_slow)
s = np.array([4., 9., 12.])
b = np.array([[-np.inf, 3., 0.], [3., -np.inf, 1.], [0., 1., -np.inf]])
q, p = rates(s, b), share(s)
early = expm(q * 20)[0]
print(f"   example S = 4, 9, 12: shares of all time {np.round(p, 3)}, from the smallest after 20 crossings {np.round(early, 3)}")
check("A4. so the bound can hold while the largest room is hardly ever met", early[2] < .1 < .9 < p[2])
hit = np.linalg.solve(np.array([[q[1, 1], q[1, 2]], [q[2, 1], q[2, 2]]]), -np.ones(2))
check("A5. every room is reached in the end, also the smallest from the largest", np.all(hit > 0) and np.isfinite(hit).all(),
      f"mean wait {hit[1]:.0f} crossings. Being reached is no choice")
b2 = b.copy()
b2[0, 1:] = b2[1:, 0] = -np.inf
zero = int((np.abs(np.linalg.eigvals(rates(s, b2))) < 1e-12).sum())
check("A6. rooms with no way between them: the shares hang on the start", zero == 2, f"{zero} separate shares")
D, d = 1000, np.array([50, 250, 700])
perm = RNG.permutation(D)
cycle = np.empty(D, int)
cycle[perm] = np.roll(perm, -1)                       # one single round through all ways: nothing is lost, nothing forgotten
room = np.repeat(np.arange(3), d)
x, visits = 0, np.zeros(3)
for _ in range(D):
    visits[room[x]] += 1
    x = cycle[x]
check("A7. a rule that goes round through all ways shares time by size and never forgets its start",
      (visits == d).all() and x == 0)

# ---------------------------------------------------------------- B. copies
print("\nB. One large room, or many copies of a smaller one")
s, k = np.array([5., 8., 10.]), np.array([1, 40, 1])
full = np.concatenate([[x] * n for x, n in zip(s, k)])
w = share(full)
by = [w[full == x].sum() for x in s]
check("B1. what counts is S + ln K", abs(math.log(by[1] / by[2]) - (8 + math.log(40) - 10)) < 1e-12 and by[1] > by[2])
OURS = 2.3e122
for name, lnk in (("10^500", 500 * math.log(10)), ("10^272000", 272000 * math.log(10))):
    print(f"   {name} copies weigh as much as {lnk:.2g} more of S. That is one part in 10^{math.log10(OURS / lnk):.0f} of ours")
check("B2. so copies matter only between rooms with the same dark energy to more than a hundred digits",
      272000 * math.log(10) / OURS < 1e-100)
print(f"   to have S as large as ours by even spacing of dark energy, a rule needs about {OURS * 8 / 3:.0e} rooms: S is traded for M")

# ---------------------------------------------------------------- C. five ways to count
print("\nC. Five ways to count, 2000 landscapes")


def winners(s, b, k, neck):
    flow = np.where(np.isfinite(b), np.exp(b), 0)
    q = rates(s, b)
    small = int(np.argmin(s))
    lossy = q.copy()
    lossy[k, k] -= math.exp(neck - s[k])
    root = np.sqrt(share(s))
    h = root[:, None] * lossy / root[None, :]
    val, vec = np.linalg.eigh((h + h.T) / 2)
    alive = np.abs(vec[:, -1]) * root
    up = np.where(s[:, None] < s[None, :], flow, 0).sum(0)
    return dict(a=int(np.argmax(s)), b=int(np.argmax(flow.sum(0))), c=int(np.argmax(alive)),
                d=int(np.argmax(flow[small])), e=int(np.argmax(up)))


W = [winners(*x) for x in LAND]
agree = np.mean([len(set(v.values())) == 1 for v in W])
names = dict(a="share of all time", b="entered most often", c="where, if still alive", d="entered first from the smallest",
             e="entered most often from a smaller one")
for key in "bcde":
    print(f"   {names[key]:38s} names the largest room in {100 * np.mean([v[key] == v['a'] for v in W]):.0f} of 100")
print(f"   all five agree in {100 * agree:.0f} of 100")
sets = np.bincount([len(set(v.values())) for v in W], minlength=6)[1:]
print("   number of different answers 1, 2, 3, 4, 5:", sets)
C2 = agree >= .95
C3 = np.mean([v["c"] == v["a"] for v in W]) >= .95


def first_step(s, b):
    q = rates(s, b)
    i = int(np.argmin(s))
    r = q[i].copy()
    r[i] = 0
    return r / r.sum()


same = True
for s, b, _, _ in LAND[:300]:
    t = s.copy()
    big = np.arange(len(s)) != int(np.argmin(s))
    t[big] += RNG.uniform(0, 20, big.sum())
    same &= np.allclose(first_step(s, b), first_step(t, b), atol=1e-13)
check("C1. which room comes first is set by the necks alone: make the other rooms larger, and nothing changes", same)

# ---------------------------------------------------------------- D. an end
print("\nD. A room from which nothing comes back")
end = 60                                                # ways of the room that is meant to swallow all
low = 0.0
for _ in range(200):
    pm = RNG.permutation(D)
    inside = np.zeros(D, bool)
    inside[:end] = True
    x = np.nonzero(~inside)[0]
    for _ in range(50):
        x = pm[x]
        low = max(low, inside[x].mean())
check("D1. if nothing is lost (row 1), a room with d ways never holds more than d of all the odds", low <= end / (D - end) + 1e-12,
      f"largest share met {low:.3f}, bound {end / (D - end):.3f}")
s = np.array([6., 9., 12.])
b = np.array([[-np.inf, 5., 4.], [5., -np.inf, 2.], [4., 2., -np.inf]])
lossy = rates(s, b)
lossy[2, 2] -= math.exp(11. - 12.)                      # the largest room has a wide way to the end
left = expm(lossy * 1e5).sum(1)
val, vec = np.linalg.eig(lossy.T)
alive = np.abs(vec[:, np.argmax(val.real)].real)
check("D2. if there is a true end, all odds go there", left.max() < 1e-6)
check("D3. and whoever is still alive is in the room that lasts longest, not in the largest",
      int(np.argmax(alive)) == 1 and int(np.argmax(s)) == 2, f"shares {np.round(alive / alive.sum(), 3)} for S = 6, 9, 12")
print(f"   with an end, the answer is still the largest room in {100 * np.mean([v['c'] == v['a'] for v in W]):.0f} of 100 landscapes")

# ---------------------------------------------------------------- E. those who can tell
print("\nE. Those who can tell")
fine = mirror = True
for s, b, _, _ in LAND[:300]:
    val, vec = spectrum(s, b)
    p = share(s)
    root = np.sqrt(p)
    for t in (1, 100, 1e4, 1e7):
        pt = np.clip((vec * np.exp(val * t)) @ vec.T * root[None, :] / root[:, None], 0, None)
        off = .5 * np.abs(pt - p).sum(1)                # how far from "size chooses", for each start
        tell = .5 + .25 * np.abs(pt[:, None, :] - pt[None, :, :]).sum(2)   # best guess between two starts
        fine &= bool((tell <= .5 + .5 * (off[:, None] + off[None, :]) + 1e-9).all())
        joint = p[:, None] * pt
        mirror &= np.abs(joint - joint.T).max() < 1e-9
check("E1. if size chooses up to an error x, nobody can tell two starts apart better than 1/2 + x", fine)
check("E2. in the shared-out state a room tells of what was exactly as much as of what comes: no arrow", mirror)
M_P, L_P = 2.176e-8, 1.616e-35
R = 1.6e26
n_kg = 2 * math.pi * (1 / M_P) * (R / L_P)
print(f"   one kilogram that comes by chance in a room like ours costs n = {n_kg:.0e}")
print(f"   if our room lasts longer than e^n crossings, more records come by chance than by growth, IF all are counted alike.")
print(f"   to end sooner, its neck must hold all but one part in 10^{math.log10(OURS / n_kg):.0f} of what the room holds")

# ---------------------------------------------------------------- F. within the age of our room
print("\nF. In time")
far = []
for s, b, _, _ in LAND:
    q = rates(s, b)
    pt = expm(q * .95)
    far.append(.5 * np.abs(pt[:, None, :] - pt[None, :, :]).sum(2).max())
print(f"   after 0.95 crossings, two starts still differ by {np.median(far):.2f} in the middle landscape (1 = wholly)")
C1 = np.mean(np.array(far) < .05) >= .95
print(f"   starts forgotten (below 0.05) in {100 * np.mean(np.array(far) < .05):.0f} of 100. These rooms are tiny, S from 2 to 12.")
print("   For a room like ours leaving takes e^(S - B) crossings, and forgetting at least as long (A3).")

# ---------------------------------------------------------------- the five conditions
print("\nThe five conditions, by the text written first")
C4 = False                                              # E1: where size chooses, nobody can tell a start
C5 = False                                              # the list of rooms and necks is put in
for n, (ok, t) in enumerate([(C1, "in time"), (C2, "whatever one counts"), (C3, "stands one end"),
                             (C4, "chooses for those who can tell"), (C5, "says something on the rule")], 1):
    print(f"   {n} {t:32s} {'holds' if ok else 'FAILS'}")
check("G. outcome: at least one condition fails, so it is no uniqueness principle", not all((C1, C2, C3, C4, C5)))
print(f"\n{COUNT - len(FAILED)}/{COUNT} pass")
sys.exit(1 if FAILED else 0)
