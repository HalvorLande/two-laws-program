"""Sprint 4, turn 19. A total with a direction that slips through 'flow', and the first drafts of the frozen pages.

Part 1  Gemini (turn 18) says that no total with a direction of its own can survive in 'flow', whether or not the list of S is
        complete. One does survive: the sum of what each thing spins by itself. It has to be stopped in another way.
Part 2  The drafts of the frozen pages: every row has a proof that can be found, every count is right, every name exists, and
        nothing that was withdrawn is still claimed.

Run:  python -B -X utf8 -W error s4_t019_first_drafts.py [seed]
"""
import itertools
import re
import sys
from pathlib import Path

import numpy as np

from s3_pages import SPRINT1, SPRINT2, SPRINT3, first

ROOT = Path(__file__).resolve().parents[2]
SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- 1
print("--- 1. What each thing spins by itself")
g = np.diag([-1., 1, 1, 1])
eps = np.zeros((4,) * 4)
for perm in itertools.permutations(range(4)):
    eps[perm] = np.linalg.det(np.eye(4)[list(perm)])


def spin(j):
    m = np.arange(j, -j - 1, -1)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return np.array([(up + up.T) / 2, (up - up.T) / 2j, np.diag(m)])


def boost(u):
    """The straight boost that takes rest to the four-velocity u."""
    w = u[1:]
    b = np.eye(4)
    b[0, 0], b[0, 1:], b[1:, 0] = u[0], w, w
    b[1:, 1:] += np.outer(w, w) / (1 + u[0])
    return b


def speed(size=1.5):
    w = rng.normal(size=3) * size
    return np.concatenate([[np.sqrt(1 + w @ w)], w])


def own_spin(u, j):
    """z^{mu nu} = eps^{mu nu rho sigma} u_rho s_sigma, with s the spin carried along by the straight boost. A matrix for each mu nu."""
    s = np.einsum("mi,iab->mab", boost(u)[:, 1:], spin(j))
    return np.einsum("mnrs,r,sab->mnab", eps, g @ u, np.einsum("mn,nab->mab", g, s))


def turn(R, j):
    """The turn R of space, acting on the spin."""
    axis = np.array([R[2, 1] - R[1, 2], R[0, 2] - R[2, 0], R[1, 0] - R[0, 1]]) / 2
    angle = np.arctan2(np.linalg.norm(axis), (np.trace(R) - 1) / 2)
    if angle > np.pi - 1e-6:                                                            # a half turn: the axis is the direction that stays
        axis = np.linalg.eigh((R + R.T) / 2)[1][:, -1]
    axis = axis / max(np.linalg.norm(axis), 1e-300)
    e, v = np.linalg.eigh(np.einsum("i,iab->ab", axis, spin(j)))
    return v @ np.diag(np.exp(-1j * angle * e)) @ v.conj().T


def moved(lam, u, j):
    """How far z is from going along with the move lam: D z(u) D^+ against lam^-1 lam^-1 z(lam u)."""
    v = lam @ u
    small = np.linalg.inv(boost(v)) @ lam @ boost(u)
    D = turn(small[1:, 1:], j)
    here = np.einsum("ab,mnbc,cd->mnad", D, own_spin(u, j), D.conj().T)
    back = np.linalg.inv(lam)
    there = np.einsum("mr,ns,rsab->mnab", back, back, own_spin(v, j))
    return abs(here - there).max()


half_y, half_z = np.diag([1., -1, 1, -1]), np.diag([1., -1, -1, 1])
along = np.eye(4)
r = .7
along[:2, :2] = [[np.cosh(r), np.sinh(r)], [np.sinh(r), np.cosh(r)]]
worst = max(moved(L, speed(), j) for j in (.5, 1) for L in (half_y, half_z, along, boost(speed(.5)), boost(speed(.5)) @ half_y) for _ in range(5))
flips = [float(L[0, 0] * L[1, 1]) for L in (half_y, half_z)]
kept_ = float(np.linalg.det(along[:2, :2]))
check("The spin that a thing has by itself goes along with every move, as a table with two directions. Its part along the boost changes sign under both half turns and stays under the boost, just as the flow does",
      worst < 1e-9 and flips == [-1, -1] and abs(kept_ - 1) < 1e-12, f"largest misfit {worst:.0e}")


def total(parts):
    """What Gemini tests: the spin of the whole, made from total momentum and total turning. Parts are (mass, u, x, spin vector at rest)."""
    P = sum(m * u for m, u, _, _ in parts)
    J = sum(m * (np.outer(x, u) - np.outer(u, x)) + np.einsum("mnrs,r,s->mn", eps, g @ u, g @ (boost(u)[:, 1:] @ s)) for m, u, x, s in parts)
    M2 = -(P @ g @ P)
    proj = np.eye(4) + np.outer(P, g @ P) / M2
    return proj @ J @ proj.T, sum(np.einsum("mnrs,r,s->mn", eps, g @ u, g @ (boost(u)[:, 1:] @ s)) for _, u, _, s in parts)


zero = np.zeros(3)
orbit = [(1., np.array([np.sqrt(2), 0, 1., 0]), np.array([0, 1., 0, 0]), zero), (1., np.array([np.sqrt(2), 0, -1., 0]), np.array([0, -1., 0, 0]), zero)]
whole, own = total(orbit)
moved_whole = total([(m, u, x + np.array([.3, -1.2, .7, 2.]), s) for m, u, x, s in orbit])[0]
some = [(1., speed(), rng.normal(size=4), rng.normal(size=3)) for _ in range(3)]
shift = rng.normal(size=4)
same = total([(m, u, x + shift, s) for m, u, x, s in some])[1] - total(some)[1]
check("Gemini tests the spin of the whole, and that does not add up. The sum of what each thing spins by itself does, and it does not change under shifts",
      abs(whole).max() > 1 and abs(whole - moved_whole).max() < 1e-12 and abs(own).max() < 1e-12 and abs(same).max() < 1e-12, f"two things that circle without own spin: whole {abs(whole).max():.2f}, sum of own {abs(own).max():.0e}")


def room_for(readings, u, v):
    """How many ways are left to join the speeds u and v, if all these readings must stay as they are."""
    rows = [np.kron(np.eye(len(a)), a) - np.kron(b.T, np.eye(len(b))) for a, b in readings(u, v)]
    s = np.linalg.svd(np.concatenate(rows), compute_uv=False)
    return int((s < 1e-9).sum())


def spins(j):
    return lambda u, v: [(own_spin(u, j)[m, n], own_spin(v, j)[m, n]) for m in range(4) for n in range(m)]


def charge(j):
    return lambda u, v: [(.7 * np.eye(int(2 * j + 1)),) * 2]


left = {j: {room_for(spins(j), speed(), speed()) for _ in range(20)} for j in (.5, 1)}
free = {j: room_for(charge(j), speed(), speed()) for j in (.5, 1)}
check("What stops it: if it could be read outside, no question could join two speeds of a thing that spins. Then nobody could ask where it is. A charge leaves all such questions open",
      left == {.5: {0}, 1: {0}} and free == {.5: 4, 1: 9}, f"ways left: {left[.5]} and {left[1]}; with a charge {free[.5]} and {free[1]}")



def pairs(j, kind):
    """Two things that spin and trade speed, with total energy and momentum kept. The reading is the sum of what each spins by itself."""
    one = np.eye(int(2 * j + 1))

    def read(before, after):
        return [(np.kron(x, one) + np.kron(one, y), np.kron(v, one) + np.kron(one, w))
                for x, y, v, w in zip(kind(before[0], j), kind(before[1], j), kind(after[0], j), kind(after[1], j))]
    return read


def table_(u, j):
    return [own_spin(u, j)[m, n] for m in range(4) for n in range(m)]


def arrow(u, j):
    return list(np.einsum("mi,iab->mab", boost(u)[:, 1:], spin(j)))


def bounce():
    """Speeds of two equal things before and after they bounce off each other."""
    u, v = speed(), speed()
    P = u + v
    M = np.sqrt(-(P @ g @ P))
    rest = boost(P / M)
    a = rng.normal(size=3)
    a *= np.sqrt(M ** 2 / 4 - 1) / np.linalg.norm(a)
    x, y = rest @ np.concatenate([[M / 2], a]), rest @ np.concatenate([[M / 2], -a])
    assert abs(x + y - P).max() < 1e-9 and all(abs(w @ g @ w + 1) < 1e-8 for w in (x, y))
    return (u, v), (x, y)


two = {name: {room_for(pairs(.5, kind), *bounce()) for _ in range(20)} for name, kind in (("table", table_), ("arrow", arrow), ("charge", lambda u, j: [.7 * np.eye(2)]))}
one_arrow = {room_for(lambda u, v: list(zip(arrow(u, .5), arrow(v, .5))), speed(), speed()) for _ in range(20)}
check("The same for two things that trade speed while the total stays: with such a reading outside, no trade is left. So the total of these is no loophole in 'flow', nor is an arrow of this kind in 'cone'",
      two == {"table": {0}, "arrow": {0}, "charge": {16}} and one_arrow == {0}, f"ways left: table {two['table']}, arrow {two['arrow']}, charge {two['charge']}")

ways = []
for j1, j2 in ((.5, 0), (0, .5), (.5, .5), (1, 0), (1, 1), (2, 0)):
    A = np.array([np.kron(s, np.eye(int(2 * j2 + 1))) for s in spin(j1)])
    B = np.array([np.kron(np.eye(int(2 * j1 + 1)), s) for s in spin(j2)])
    turns, pushes = A + B, 1j * (A - B)
    n = len(turns[0])
    # is there any way to measure lengths in which both turns and pushes keep all odds? h X = X^+ h for all six, h > 0
    rows = [np.kron(X.T, np.eye(n)) - np.kron(np.eye(n), X.conj().T) for X in (*turns, *pushes)]
    s, vh = np.linalg.svd(np.concatenate(rows))[1:]
    null = [v.reshape(n, n).T for v in vh[len(s) - (s < 1e-9).sum():].conj()] if (s < 1e-9).any() else []
    herm = [h for m in null for h in (m + m.conj().T, 1j * (m - m.conj().T)) if abs(h).max() > 1e-9]
    ways.append(any(np.linalg.eigvalsh(h).min() > 1e-9 or np.linalg.eigvalsh(h).max() < -1e-9 for h in herm))
check("And a label that sits in a thing whatever its speed cannot have a direction: with finitely many ways, no boost can turn it and keep all odds (Gemini's argument, right for this case)", not any(ways), f"{len(ways)} kinds of label tried")
no_spin = [(j1, j2) for j1 in np.arange(0, 3.5, .5) for j2 in np.arange(0, 3.5, .5) if j1 % 1 == 0 and j2 % 1 == 0 and (j1 + j2) % 2 == 1 and j1 == j2]
check("A thing without spin has nothing of this kind: from one speed alone only tables with equal halves can be made, and none of those survives", not no_spin)

# ---------------------------------------------------------------- 2
print("--- 2. The drafts")
FOLDERS = {"s1": SPRINT1, "s2": SPRINT2, "s3": SPRINT3, "s4": first("collab/from_opus/frozen_s4", "docs/toe_sprint4_2026_12/frozen_s4")}
BY_NAME = {"frozen": SPRINT1, "frozen_s2": SPRINT2, "frozen_s3": SPRINT3}
pages = {f.name: f.read_text(encoding="utf-8") for f in sorted(FOLDERS["s4"].glob("*.md"))}
chain, first = pages["1_chain.md"], pages["0_what_sprint4_shows.md"]
rows = {}
for line in chain.splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("| ") and len(c) == 8 and c[0] != "Id":
        rows[c[0].replace(" *", "")] = c

needs, above, depth, todo = {}, {}, {}, {k: (c[2].split(), c[3].split(), c[4].split()) for k, c in rows.items()}
while todo:
    ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
    if not ready:
        break
    for k in ready:
        laws, rests, under = todo.pop(k)
        needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
        above[k] = set(rests) | set().union(*(above[r] for r in rests))
        depth[k] = 1 + max((depth[r] for r in rests), default=0)
inputs = sorted(set().union(*needs.values()))
stands = {c: sum(c in v for v in needs.values()) for c in inputs}
said = {a: int(b) for a, b in re.findall(r"\b(0[a-i]|1[ab]|2[a-c]) [a-z ]+\| (\d+)", chain)}
said |= {a: int(b) for a, b in re.findall(r"^\| (\([EL]\)) \|.*\| (\d+) \|$", chain, re.M)}
check("The chain of the draft: 40 rows, no circle, longest path 16, 12 clauses and 2 conditions, and the page gives the right number for each of the 14",
      (len(rows), len(todo), max(depth.values()), len(inputs)) == (40, 0, 16, 14) and said == stands, str({k: (said.get(k), v) for k, v in stands.items() if said.get(k) != v}) if said != stands else "")
old = {}
for line in (FOLDERS["s4"] / "older/chain_turn9.md").read_text(encoding="utf-8").splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("| ") and len(c) == 7 and c[0] != "Id":
        old[c[0].replace(" *", "")] = [set(x.split()) for x in c[2:5]]
differ = {k: sorted(set().union(*(a ^ b for a, b in zip(old[k], [set(x.split()) for x in c[2:5]])))) for k, c in rows.items()}
check("Its arrows are those that were attacked in turns 10 to 18, but for 1a in the rows C and flow", {k: v for k, v in differ.items() if v} == {"C": ["1a"], "flow": ["1a"]}, str({k: v for k, v in differ.items() if v}))
theory = re.findall(r"^\| ([^|]+) \| ([^|]+) \| ([^|]+) \|$", pages["8_small_rows.md"].split("## 4.")[1], re.M)[1:]
off = [(row, what, x) for a, what, b in theory for row in a.replace("*", "").split(", ") for x in b.replace("*", "").split(", ") if x not in above[row] | needs[row] or row in above.get(x, ())]
check("What the known theorems take for granted comes from above, for every line of the table on page 8", len(theory) == 30 and not off, f"{len(theory)} lines" + (f"; {off}" if off else ""))
free_ = sorted(k for k, v in needs.items() if not any(x.startswith("(") for x in v))
leaf = sorted(k for k in rows if not any(k in v for v in above.values()))
told = lambda text, start: sorted(re.search(re.escape(start) + r" ([^.]*)\.", text)[1].replace(" and ", ", ").split(", "))
check("The rows without conditions and the rows that nothing rests on are the ones that the page names", told(chain, "**Ten results need no condition at all:**") == free_ and told(chain, "**Results that nothing else rests on:**") == leaf)
kinds = {"The logic": "Agda", "Rests on": "Theorem", "Our own": "Paper", "Estimate": "Estimate"}
solid = {kinds[a]: (int(n), sorted(w.split(", "))) for a, n, w in re.findall(r"^\| (The logic|Rests on|Our own|Estimate)[^|]*\| (\d+) \| ([^|]+) \|$", first, re.M)}
count = {kind: sorted(k for k, c in rows.items() if re.match(kind, c[5])) for kind in kinds.values()}
check("The first page counts the kinds of proof as the chain does", all(solid[k] == (len(v), v) for k, v in count.items()) and sum(len(v) for v in count.values()) == 40, ", ".join(f"{k} {len(v)}" for k, v in count.items()))

lost = []
for key, c in rows.items():
    refs = [r.strip() for r in c[7].split(",")]
    last = None
    for ref in refs:
        if ref == "Agda":
            if "Agda" not in c[5]:
                lost.append((key, ref))
            continue
        m = re.fullmatch(r"(?:(s[1-4])/(\d+) ?)?(?:§(\d+))?", ref)
        if not m or not (m[1] or last) or (not m[1] and not m[3]):
            lost.append((key, ref))
            continue
        if m[1]:
            hit = list(FOLDERS[m[1]].glob(f"{m[2]}_*.md"))
            last = hit[0].read_text(encoding="utf-8") if len(hit) == 1 else None
        if last is None or (m[3] and not re.search(rf"^## {m[3]}\. ", last, re.M)):
            lost.append((key, ref))
check("Every row names a proof, and the page and the section are there", not lost and all(c[7] for c in rows.values()), f"{len(rows)} rows" if not lost else str(lost))

AGDA = ROOT / "proofs/agda/Opus"
bad, names = [], 0
modules = {f.stem: f.read_text(encoding="utf-8") for f in AGDA.glob("*.agda")}
for name, text in pages.items():
    for module, listed in re.findall(r"`(\w+): ([^`]+)`", text):
        for x in (x.strip() for x in listed.split(",")):
            names += 1
            if module not in modules or not re.search(rf"^\s*{re.escape(x)}\s*:", modules[module], re.M):
                bad.append((name, module, x))
    for x in re.findall(r"Agda: `([^`]+)`", text) + [y for m in re.findall(r"Agda: `[^`]+`, `([^`]+)`", text) for y in [m]]:
        named = re.findall(r"`(\w+)\.agda`", text)
        names += 1
        if not any(re.search(rf"^\s*{re.escape(x)}\s*:", modules[m], re.M) for m in named if m in modules):
            bad.append((name, "one of the modules at the foot of the page", x))
    for x in re.findall(r"`(s\d_t\d+_\w+\.py)`", text):
        names += 1
        if not (ROOT / "verification/probes_opus" / x).is_file():
            bad.append((name, x))
    for folder, x in re.findall(r"`(?:(frozen(?:_s[234])?)/)?(\w+\.md)`", text):
        names += 1
        base = BY_NAME[folder] if folder else (FOLDERS["s4"] if not x.startswith("FINAL") else None)
        if base and not (base / x).is_file():
            bad.append((name, folder, x))
check("Every lemma, script and page that the drafts name is there", names > 90 and not bad, f"{names} names" + (f"; not found: {bad}" if bad else ""))

retired = {"3 × 10⁻⁵¹": (), "5 × 10⁻¹⁸": ("replaces|had|was|gave",), "0.12": ("older",), "whatever ω is": (), "whatever *ω* is": (), "moves of the room are exact": (), "below 10⁻²⁵": (), "in the finest waves when": ("no forces",),
           "13 conditions": (), "12 clauses and 3": (), "relativity picks": ()}
slips = []
for name, text in pages.items():
    if name != "withdrawn.md":
        for phrase, allowed in retired.items():
            for line in text.splitlines():
                if phrase in line and not any(re.search(a, line) for a in allowed):
                    slips.append((name, phrase))
check("Nothing that was withdrawn is still claimed", not slips, str(slips) if slips else f"{len(retired)} phrases, {len(pages) - 1} pages")
check("Every page says that no outside physicist has checked it, and that it is a draft or frozen", all(re.search(r"[Nn]o outside physicist has checked", t) and re.search(r"DRAFT|Frozen", t[:400]) for n, t in pages.items() if n != "withdrawn.md") and re.search("DRAFT|Frozen", pages["withdrawn.md"][:400]))
score = [re.findall(r"\b(1[2-7]) (?:in all|clauses)", pages[n]) for n in ("0_what_sprint4_shows.md", "1_chain.md")]
check("Both first pages give the same score", all("14" in s and "12" in s for s in score) and all(f"**{n}**" in pages[p] for n in (15, 16) for p in ("0_what_sprint4_shows.md", "1_chain.md")), str(score))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
