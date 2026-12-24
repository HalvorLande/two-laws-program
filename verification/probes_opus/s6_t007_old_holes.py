"""Sprint 6, turn 7. What is behind the edge of an old hole, the repaired beginning, and the unsharp edge place by place.

Part 1  A wave cannot be paired both with what is behind the edge and with the radiation far away.
Part 2  If the two were the same thing, the order of two acts that do not touch would matter.
Part 3  What the local rule can promise: how soon a pair at the edge comes from closer than the least distance. And how old the holes in the sky are.
Part 4  The beginning: a start may be open, but then together with what came forth with it. And the rule's own clock.
Part 5  The unsharp edge, place by place: on a light sheet two different places share nothing of the kind that area answers to.
Part 6  The working chain.

Run:  python -B -X utf8 -W error s6_t007_old_holes.py [seed] [--fill]
"""
import re
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import kv

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def rand_unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


ent = lambda r: float(-(lambda w: (w[w > 1e-13] * np.log2(w[w > 1e-13])).sum())(np.linalg.eigvalsh(r)))
pair = np.eye(2).ravel() / 2 ** .5                                                # two things that belong together
P2 = np.outer(pair, pair)

print("--- 1. Paired twice")
# order of the three: inside, wave, far
in_ = np.kron(P2, np.eye(2))
swap = np.eye(8)[[a * 4 + b * 2 + c for c in (0, 1) for b in (0, 1) for a in (0, 1)]].T
out_ = swap @ in_ @ swap.T
check("A wave paired inside and one paired far away: the two shares add up to at most 1.5", abs(np.linalg.eigvalsh(in_ + out_)[-1] - 1.5) < 1e-12)
curve = []
for far in np.linspace(.25, 1, 16):                                               # the best inside, for each share far away
    best = min(np.linalg.eigvalsh(in_ + m * (out_ - far * np.eye(8)))[-1] for m in np.concatenate([np.linspace(0, 6, 1201), np.geomspace(6, 1e5, 1200)]))
    curve.append((far, best))
law_ok = max(abs(b - ((np.sqrt(f) + np.sqrt(3 * (1 - f))) / 2) ** 2) for f, b in curve)   # two directions 60 degrees apart
check("If the wave is wholly paired far away, what is behind the edge agrees with it no more than by chance, 1/4", abs(curve[-1][1] - .25) < 1e-3 and law_ok < 2e-3, "far away and inside: " + ", ".join(f"{f:.2f} {b:.2f}" for f, b in curve[::3]))

print("--- 2. Two acts that do not touch")
HOLE, WAVE, FAR = 2, 2, 64                                                        # an old hole: few ways are left, and much has come out
psi = rng.normal(size=(HOLE * WAVE, FAR)) + 1j * rng.normal(size=(HOLE * WAVE, FAR))
u, s, vh = np.linalg.svd(psi, full_matrices=False)
psi = u @ vh / 2                                                                  # its ways are all alike, as the hole theorem says
r_far = psi.T @ psi.conj()
r_wave_far = np.einsum("hbe,hcf->becf", psi.reshape(2, 2, FAR), psi.reshape(2, 2, FAR).conj()).reshape(2 * FAR, 2 * FAR)
check("What has come out is as open as the hole that is left. The next wave makes it less open: it is paired with it", abs(ent(r_far) - 2) < 1e-9 and abs(ent(r_wave_far) - 1) < 1e-9, f"{ent(r_far):.2f} bits, and with the wave {ent(r_wave_far):.2f}")
lift = 2 * psi.reshape(2, 2, FAR)                                                # where the partner of (hole way, wave way) sits in the radiation
others = np.eye(FAR) - np.einsum("hbf,hbg->fg", lift, lift.conj())


def on_partner(m):
    """The act m on the partner of the wave, done far away. It leaves alone all that is not the partner."""
    return np.einsum("ab,haf,hbg->fg", m, lift, lift.conj()) + others


belong = [lift[h].ravel() / 2 ** .5 for h in (0, 1)]          # the wave and its partner belong together
test = sum(np.outer(x, x.conj()) for x in belong)
state = psi.reshape(2, 2, FAR)


def passes(v):
    w = np.einsum("ab,hb->ha", test, v.reshape(2, 2 * FAR))
    return float(np.real(np.einsum("ha,ha->", v.reshape(2, 2 * FAR).conj(), w)))


SX, SZ = np.array([[0, 1], [1, 0]]), np.diag([1, -1])
act = rand_unitary(2)
act = act / np.sqrt(np.linalg.det(act) + 0j)
moved = np.einsum("ef,hbf->hbe", on_partner(act), state)
expect = abs(np.trace(act)) ** 2 / 4
check("Were the partner behind the edge the same thing as the one far away: whoever falls in first finds it for sure", abs(passes(state) - 1) < 1e-9)
check("... and if someone far away acts first, no more. So the order of two acts that do not touch would matter", abs(passes(moved) - expect) < 1e-9 and passes(moved) < .999, f"1 against {passes(moved):.2f}")
flip = np.mean([passes(np.einsum("ef,hbf->hbe", on_partner(a), state)) for a in (np.eye(2), SX, SZ, 1j * SX @ SZ)])
check("With a coin for one of four acts, the one inside finds it in 1 of 4 cases. That is a message from far away", abs(flip - .25) < 1e-9)
inside = np.einsum("a,hbe->ahbe", np.array([.6, .8]), state)                       # now something of its own behind the edge
test_in = np.einsum("abcd,chde->ahbe", P2.reshape(2, 2, 2, 2), inside)
after = np.einsum("ef,ahbf->ahbe", on_partner(act), inside)
test_after = np.einsum("abcd,chde->ahbe", P2.reshape(2, 2, 2, 2), after)
p1, p2 = (float(np.real(np.vdot(x, y))) for x, y in ((inside, test_in), (after, test_after)))
here = lambda v: np.einsum("ahbe,cgde->ahbcgd", v, v.conj())                       # all that can be asked near the hole
check("If they are two things, the order does not matter for any question near the hole. And then they agree no more than by chance", abs(here(inside) - here(after)).max() < 1e-12 and abs(p1 - p2) < 1e-12 and abs(p1 - .25) < 1e-9, f"{p1:.2f} and {p2:.2f}")

print("--- 3. What the local rule can promise, and how old the holes are")
ell, c, G, hbar, year = 1.616e-35, 2.998e8, 6.674e-11, 1.0546e-34, 3.156e7
sun = 1.989e30
R = 2 * G * sun / c ** 2
trace = 2 * R / c * np.log(R / ell)
life = 5120 * np.pi * G ** 2 * sun ** 3 / (hbar * c ** 4) / year
half = 1 - 2 ** -1.5
check("A pair at the edge of a hole like the sun's comes from closer than a Planck length after some milliseconds", 1e-3 < trace < 3e-3, f"{1e3 * trace:.1f} ms")
check("But a hole is old only when half its area is gone. For the sun's that takes 10^67 years. All holes in the sky are young", 1e66 < life * half < 1e68 and 1.4e10 / (life * half) < 1e-56, f"{life * half:.1e} years")

print("--- 4. The beginning, repaired")
first_act = np.zeros((8, 8), complex)
first_act[0, 0], first_act[1, 1] = .9 ** .5, .1 ** .5                              # one way to be -> a room and its mirror image
turn, mirror = rand_unitary(8), rand_unitary(8)
room = lambda m: m @ m.conj().T
later = turn @ first_act @ mirror.T
check("A start can be open: the first act brings forth a room and its mirror image. Openness, order and all together", abs(ent(room(first_act)) - .469) < 1e-3 and abs(ent(room(later)) - ent(room(first_act))) < 1e-9 and abs(np.linalg.norm(first_act) - 1) < 1e-12, f"open {ent(room(later)):.3f} bits, order {3 - ent(room(later)):.2f} bits. The two together: 0")
start = room(first_act @ rand_unitary(8)) * .7 + .3 * np.diag(rng.dirichlet(np.ones(8)))
w, v = np.linalg.eigh(start)
told = v @ np.diag(np.sqrt(w.clip(0)))                                            # from one way to (room, what came with it)
check("Any start at all can be told so: one way to be, and one act without loss that leads to the room and what it shares with", np.allclose(room(told), start) and abs(np.linalg.norm(told) - 1) < 1e-12)
# growth by chance: ways 0, 1, 2 of a room, and only way 2 can start to grow
H, GAM = np.diag([0., 1., 2.]), np.diag([0., 0., 1.])
now = np.ones(3) / 3 ** .5
back_to = lambda t: (lambda x: x / np.linalg.norm(x))(np.exp((1j * np.diag(H) + np.diag(GAM) / 2) * t) * now)   # whoever has not seen it grow, t ago


def angle(a, b):
    """How well two states can be told apart. Also exact when they are nearly the same."""
    z = np.vdot(a, b)
    return 2 * float(np.arcsin(min(1., np.linalg.norm(b - a * z / abs(z)) / 2)))


ts = np.linspace(0, 120, 60001)
way = np.array([angle(back_to(s), back_to(t)) for s, t in zip(ts, ts[1:])])
check("Seen by one who has waited, the change behind can be finite though the waiting was endless (Gemini, turn 6)", way.sum() < 10 and way[30000:].sum() < 1e-9, f"{way.sum():.2f} in all, {way[30000:].sum():.0e} in the second half")
lasts = lambda t: 1 / np.linalg.norm(np.exp(np.diag(GAM) / 2 * t) * now) ** 2
check("But by the clock of the rule it was endless, and the odds to have waited so long are nothing", lasts(120) < 1e-50, f"{lasts(120):.0e}")
step = .3
K = np.diag(np.exp(-(1j * np.diag(H) + np.diag(GAM) / 2) * step))
leave = np.diag(np.sqrt(1 - abs(np.diag(K)) ** 2))
whole = np.vstack([K, leave])                                                     # not grown yet, or just begun: nothing is lost
still = np.array([0, 0, 1.])
check("Way 2 does not stand still either: whether growth has begun can be told, and that changes by the same amount in equal stretches", np.allclose(whole.conj().T @ whole, np.eye(3)) and abs(np.vdot(still, (whole @ still)[:3])) < .9 and angle(still, (K @ still) / np.linalg.norm(K @ still)) < 1e-7)

print("--- 5. The unsharp edge, place by place")


def together(du, dv, dy, m=1.):
    """How waves at two places vary together: the empty state, a free field with mass m. Places differ by du, dv (along the light) and dy."""
    r = np.sqrt(dy ** 2 - du * dv)
    return m * kv(1, m * r) / (4 * np.pi ** 2 * r)


def along(du, dy, h=1e-2):
    """The same for what changes along the light sheet, which is what area answers to."""
    f = lambda a, b: together(du, .3 + a - b, dy)
    return (f(h, h) - f(h, -h) - f(-h, h) + f(-h, -h)) / (4 * h * h)


fall = [abs(along(du, 1.)) for du in (1e-2, 3e-3, 1e-3)]
check("On one light sheet, what changes along the light at two different places does not vary together", all(abs(a / b - q) < .2 * q for a, b, q in zip(fall, fall[1:], (100 / 9, 9))) and fall[-1] < 1e-4 * together(0, .3, 1.), f"it falls like du^2: {', '.join(f'{x:.0e}' for x in fall)}")


def spinning(E, a):
    """Area of the edge of a room with dark energy and a spinning body in the middle, over that of the empty room. Exact. Spin J = a E."""
    X = 1 + a * a
    r = brentq(lambda r: (r * r + a * a) * (1 - r * r) - 2 * E * X * X * r, .6, 1 + 1e-9, xtol=1e-15)
    return (r * r + a * a) / X


off = []
for a in (0, .3, .7, 1., 1.5):
    e1, e2 = ((spinning(e, a) - 1 + 2 * e) / e ** 2 for e in (1e-3, 2e-3))
    off.append(abs(2 * e1 - e2 + 2 * (1 - a * a)))
check("Gemini's spinning body: area = 1 - 2E - 2(E^2 - J^2). The second term holds the body's own mass, which is the same for all who move", max(off) < 1e-3, f"off by at most {max(off):.0e} for five spins")

print("--- 6. The chain")
ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_007_chain.md", *OWN.glob("frozen_s6/older/chain_turn7.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn7.md")) if p.is_file()), None)
base = next(p for p in (OWN / "frozen_s5/1_chain.md", ROOT / "docs/toe_sprint5_2026_12/frozen_s5/1_chain.md") if p.is_file())


def read(text):
    rows = {}
    for line in text.splitlines():
        cell = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
            rows[cell[0].replace(" *", "")] = cell
    return rows


def follow(rows):
    needs, above, depth = {}, {}, {}
    todo = {k: (r[2].split(), r[3].split(), r[4].split()) for k, r in rows.items()}
    while todo:
        ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
        if not ready:
            break
        for k in ready:
            laws, rests, under = todo.pop(k)
            needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
            above[k] = set(rests) | set().union(*(above[r] for r in rests))
            depth[k] = 1 + max((depth[r] for r in rests), default=0)
    return needs, above, depth, sorted(todo)


text = page.read_text(encoding="utf-8")
old, new = read(base.read_text(encoding="utf-8")), read(text)
rows = {**old, **new}
needs, above, depth, stuck = follow(rows)
carry = {k: sum(k in x for x in needs.values()) for k in sorted(set().union(*needs.values()))}
free = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", text)[1])}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", text)
check("No circle, and the numbers of the page are right", not stuck and [int(x) for x in count.groups()] == [len(rows), max(depth.values()), len(free)] and said == carry, f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition")
check("13 clauses and 2 conditions, as before. No old row needs more than it did, and nothing rests on the new row about holes", len(carry) == 15 and all(needs[k] <= follow(old)[0][k] for k in old) and not [k for k in rows if "inside" in above[k]])
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
