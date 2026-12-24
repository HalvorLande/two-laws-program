"""Sprint 6, turn 17. Three sentences of the laws follow from the others.

Part 1  Told.  What is open can be found out by somebody. So 0h is not needed.
Part 2  Fit.   Whoever compares agrees, by quantum theory alone. More than that is false. So 1b is not needed.
Part 3  Carry. Whoever knows of another place has got it from something that moved. So 0f is not needed.
Part 4  Gemini's four points from turn 16.
Part 5  The working chain of turn 17, with 10 clauses.
Part 6  A rule that is constant at one size of the room only (turn 31).

Turn 18: part 3 fell. News must travel, but it need not be a thing that moves. So 0f stays, and the chain has 11 clauses.

Run:  python -B -X utf8 -W error s6_t017_fewer_clauses.py [seed]
"""
import itertools
import re
import sys
from functools import reduce
from pathlib import Path

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []
I, X, Y, Z = np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def kron(*m):
    return reduce(np.kron, m)


def act(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))


def ray(d):
    v = rng.normal(size=d) + 1j * rng.normal(size=d)
    return v / np.linalg.norm(v)


def openness(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-14]
    return float(-(p * np.log2(p)).sum())


def part(rho, keep, n):
    rho = rho.reshape([2] * 2 * n)
    for q in sorted(set(range(n)) - set(keep), reverse=True):
        rho = np.trace(rho, axis1=q, axis2=q + rho.ndim // 2)
    return rho.reshape(2 ** len(keep), -1)


def shared(rho, a, b, n):
    return openness(part(rho, a, n)) + openness(part(rho, b, n)) - openness(part(rho, a + b, n))


print("--- 1. Told")
n = 5
even, blank = np.eye(2 ** n) / 2 ** n, kron(np.diag([1., 0]), np.eye(2 ** (n - 1)) / 2 ** (n - 1))
copy = kron(I, np.diag([1., 0]), np.eye(8)) + kron(X, np.diag([0, 1.]), np.eye(8))     # thing 0 becomes one way or the other according to thing 1
never = max(shared(u @ even @ u.conj().T, [0], [1], n) for u in (act(2 ** n) for _ in range(20)))
once = shared(copy @ blank @ copy.T, [0], [1], n)
check("In a room where nothing at all is settled, no two things ever share anything, whatever is done. Nobody can find anything out there", never < 1e-9)
check("With one blank thing somebody can find out one answer. So a rule under which there is never any order leaves nothing open", abs(once - 1) < 1e-9, f"{once:.3f} bits")
rules = list(itertools.product(range(3), repeat=3))                                   # all rules for a fact with 3 ways
tells = [len(set(r)) > 1 for r in rules]
check("Of all rules that take what was before to what is after, just the constant ones tell nobody anything", tells.count(False) == 3 and all(len(set(r)) == 1 for r, t in zip(rules, tells) if not t))

print("--- 2. Fit")


def compare_all(n=7, moves=14):
    """A fact, blank papers, and any order of copying, losing and other acts. Largest odds that two who still have it differ."""
    psi = kron(*[ray(2) if q == 0 else np.array([1, 0]) for q in range(n)]).reshape([2] * n)
    has, blanks, worst = {0}, set(range(1, n)), 0.
    for _ in range(moves):
        what = rng.choice(["copy", "lose", "other"], p=[.6, .15, .25])
        if what == "copy" and blanks:
            a, b = int(rng.choice(sorted(has))), int(rng.choice(sorted(blanks)))
            psi = np.moveaxis(psi, (a, b), (0, 1)).copy()
            psi[1] = psi[1, ::-1].copy()
            psi = np.moveaxis(psi, (0, 1), (a, b))
            has.add(b), blanks.discard(b)
        else:
            gone = sorted(set(range(n)) - has - blanks)
            if what == "lose" and len(has) > 2:
                gone.append(int(rng.choice(sorted(has))))
                has.discard(gone[-1])
            if gone:
                k = len(gone)
                psi = np.moveaxis(psi, gone, range(k))
                psi = np.moveaxis((act(2 ** k) @ psi.reshape(2 ** k, -1)).reshape([2] * n), range(k), gone)
        for a, b in itertools.combinations(sorted(has), 2):
            p = np.moveaxis(abs(psi) ** 2, (a, b), (0, 1)).reshape(2, 2, -1).sum(-1)
            worst = max(worst, p[0, 1] + p[1, 0])
    return worst


check("Whoever compares agrees: after any order of copying, losing and other acts, two who both still have the answer never differ", max(compare_all() for _ in range(25)) < 1e-12)

# Frauchiger and Renner 2018: r = tails brings s = (0 + 1)/root 2, r = heads brings s = 0. Two outside ask whole laboratories.
up, down, plus = np.array([1., 0]), np.array([0, 1.]), np.array([1, 1]) / np.sqrt(2)
psi = (np.kron(up, up) + np.sqrt(2) * np.kron(down, plus)) / np.sqrt(3)               # first: heads, tails. second: 0, 1
ok = (up - down) / np.sqrt(2)
odds = lambda a, b: float((np.kron(a, b) @ psi) ** 2)
sure = [odds(ok, up), odds(up, down), odds(down, ok)]                                # each of these never happens
both = odds(ok, ok)
check("But all accounts together do not fit. Three sentences are each sure, and together they rule out something that happens once in 12 times", max(sure) < 1e-15 and abs(both - 1 / 12) < 1e-12, f"{both:.4f}")
rest = np.outer(ok, ok) @ psi.reshape(2, 2)                                          # after the question to the first laboratory
left = [abs(np.linalg.norm(rest[r]) ** 2 / np.linalg.norm(rest) ** 2 - .5) for r in (0, 1)]
check("Nobody can notice: when the one outside has asked, the first record is gone. It is heads or tails with even odds", max(left) < 1e-12)

joint = abs(ray(8)).reshape(2, 2, 2) ** 2
liar = joint[:, ::-1, :]
tells_apart = lambda j: sorted(abs(j[:, k, :] / j[:, k, :].sum() - joint.sum(1)).sum() for k in (0, 1))
check("A viewpoint that always says the opposite tells apart just what an honest one tells apart. It is another name", np.allclose(tells_apart(liar), tells_apart(joint)))
pair = np.outer(*[np.array([0, 1, -1, 0]) / np.sqrt(2)] * 2)
turned = pair.reshape(2, 2, 2, 2)
one, two = turned.transpose(0, 3, 2, 1).reshape(4, 4), turned.transpose(2, 3, 0, 1).reshape(4, 4)
check("A viewpoint that really does not fit, one that sees the others in a mirror, would give odds below zero. Quantum theory has none", abs(np.linalg.eigvalsh(one).min() + .5) < 1e-12 and np.linalg.eigvalsh(two).min() > -1e-12)
gaps = []
for _ in range(20):
    A, B = (np.outer(v, v.conj()) for v in (ray(3), ray(3)))
    C = np.outer(v := np.linalg.svd(A)[2][-1].conj(), v.conj())                       # at right angles to A
    gaps.append((np.linalg.norm(A @ B @ A - B @ A @ B), np.linalg.norm(A @ C @ A - C @ A @ C)))
check("If two far questions disturbed each other, the odds of 'yes, yes' would show which came first. So one order would be preferred", np.median([g[0] for g in gaps]) > 1e-2 and max(g[1] for g in gaps) < 1e-12)

print("--- 3. Carry")
sites = 8
at = lambda m, q: kron(*[m if k == q else I for k in range(sites)])


def heard(H, t):
    """How much an act on the first thing can change at each of the others, at time t."""
    e, u = np.linalg.eigh(H)
    U = (u * np.exp(-1j * e * t)) @ u.conj().T
    late = [U.conj().T @ at(p, 0) @ U for p in (X, Z)]
    return [max(np.linalg.norm(a @ at(p, q) - at(p, q) @ a) / 2 ** (sites / 2) for a in late for p in (X, Z)) for q in range(1, sites)]


weights = rng.uniform(.5, 1.5, (3, sites))
rigid = sum(weights[0, q] * reduce(np.matmul, [at(m, k) for k, m in ((q - 1, Z), (q, X), (q + 1, Z)) if 0 <= k < sites]) for q in range(sites))
hops = sum(weights[1, q] * (at(X, q) @ at(X, q + 1) + at(Y, q) @ at(Y, q + 1)).real for q in range(sites - 1))
terms = [reduce(np.matmul, [at(m, k) for k, m in ((q - 1, Z), (q, X), (q + 1, Z)) if 0 <= k < sites]) for q in range(sites)]
check("A rule in which nothing goes anywhere: its parts do not disturb each other", max(np.linalg.norm(a @ b - b @ a) for a, b in itertools.combinations(terms, 2)) < 1e-12)
still = np.max([heard(rigid, t) for t in (1., 7., 50.)], axis=0)
goes = np.max([heard(rigid + hops, t) for t in (1., 7., 50.)], axis=0)
check("There nobody ever hears from beyond the nearest places, however long one waits. So nobody can tell that there are others", still[0] > .1 and max(still[2:]) < 1e-9)
check("Let something hop, and everybody hears from everywhere", min(goes) > .05, f"least {min(goes):.2f}")

print("--- 4. Gemini's points from turn 16")
grid = np.diag([-1., 1, 1, 1])


def generator(a, b):
    m = np.zeros((4, 4))
    m[a, b], m[b, a] = 1, -grid[a, a] * grid[b, b]
    return m


boosts, turns = [generator(0, k) for k in (1, 2, 3)], [generator(a, b) for a, b in ((1, 2), (2, 3), (3, 1))]
rank = lambda ms: np.linalg.matrix_rank(np.array([m.ravel() for m in ms]), tol=1e-9)
made = boosts + [a @ b - b @ a for a, b in itertools.combinations(boosts, 2)]
check("Two changes of speed make a turn. So nothing can break the turns and keep all changes of speed. There is no pure magnet", rank(made) == 6 == rank(made + turns) and all(np.allclose(m.T @ grid + grid @ m, 0) for m in made))
arrow = ray(4).real
arrow[0] = 0
lost = [rank([(m @ arrow)[None] for m in ms]) for ms in (boosts + turns, boosts, turns)]
check("An arrow in space keeps three of the six moves, and breaks a change of speed as well", lost == [3, 1, 2])
c = rng.uniform(.1, 1, 3)


def weight(k):
    """What a fast change of part k weighs in the usual theory of an arrow, with two derivatives."""
    d = np.zeros((4, 4))                                                              # d[a, b]: how fast part b changes along a
    d[0, k] = 1
    raised = grid @ d @ grid
    return -.5 * (c[0] * (d * raised).sum() + c[1] * np.trace(grid @ d) ** 2 + c[2] * (d * raised.T).sum())


check("Its ripples can change along time, and that part weighs less than nothing. For an ether that points along time it is held fixed", abs(weight(0) + c.sum() / 2) < 1e-12 and all(abs(weight(k) - c[0] / 2) < 1e-12 for k in (1, 2, 3)))
kinds = np.repeat(np.arange(4), [30, 200, 5, 1500])
rule = np.arange(kinds.size)
for k in range(4):
    rule[kinds == k] = rng.permutation(np.flatnonzero(kinds == k))
way, came = rng.choice(np.flatnonzero(kinds == 1)), 0
for _ in range(3000):
    way = rule[way]
    came += kinds[way] == 3
check("A rule that loses nothing can keep a room out of its commonest way to be for ever. So row late falls", came == 0 and sorted(rule) == list(range(kinds.size)))

print("--- 5. The chain")
ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_017_chain.md", *OWN.glob("frozen_s6/older/chain_turn17.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn17.md")) if p.is_file()), None)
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
old, now = read(base.read_text(encoding="utf-8")), read(text)
rows = {**old, **now}
needs, above, depth, stuck = follow(rows)
before = follow(old)[0]
carried = {k: sum(k in x for x in needs.values()) for k in sorted(set().union(*needs.values()))}
free = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", text)[1])}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", text)
check("No circle, and the numbers of the page are right", not stuck and [int(x) for x in count.groups()] == [len(rows), max(depth.values()), len(free)] and said == carried, f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition")
check("In the working chain of turn 17 ten clauses and two conditions carry all of it (0f came back in turn 18)", sorted(carried) == ["(E)", "(L)", "0a", "0b", "0c", "0e", "0g", "0i", "1a", "2a", "2b", "2c"])
check("No row has lost its freedom from (E) or (L)", all({x for x in needs[k] if x[0] == "("} == {x for x in before[k] if x[0] == "("} for k in old))
more = {k: sorted(needs[k] - before[k]) for k in old if needs[k] - before[k]}
print("       Old rows that need a clause more than before:", more)
check("What rests on the new rows is not under them", not above["told"] and not above["carry"] and {"odds", "1"} <= {k for k in rows if "told" in above[k]} and {"moves", "H"} <= {k for k in rows if "carry" in above[k]})
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print("--- A rule that is constant at one size of the room only (turn 31)")
small, large, beyond = 2, 3, 2                                                        # a room with two ways, one with three, and what is beyond the room
turn = np.linalg.qr(rng.normal(size=(large, large)) + 1j * rng.normal(size=(large, large)))[0]
one = np.zeros((small + large, small + large), complex)
one[0, 0], one[small:, small:] = 1, turn                                              # the small room always ends in its first way, the large one loses nothing
two = np.zeros_like(one)
two[0, 1] = 1
settled = lambda r: np.trace(r @ r).real                                              # 1 if there is one way to be


def after(state):
    """`state[i, j]`: the room is in way i, and what is beyond it in way j. Only the room takes the step."""
    whole = np.zeros((state.size, state.size), complex)
    for k in (one, two):
        v = (k @ state).ravel()
        whole += np.outer(v, v.conj())
    return settled(whole / np.trace(whole).real), abs(np.trace(whole).real - np.vdot(state, state).real)


def pure(rows, shared):
    s = np.zeros((small + large, beyond), complex)
    s[rows] = np.eye(len(range(small + large)[rows]), beyond) / np.sqrt(2) if shared else np.outer(np.linalg.qr(rng.normal(size=(len(range(small + large)[rows]), 1)))[0], [1, 0])
    return s


inside, across = [after(pure(r, False)) for r in (slice(0, small), slice(small, None))], [after(pure(r, True)) for r in (slice(0, small), slice(small, None))]
check("Such a rule keeps every room settled that is settled. But if the small room shares something with what is beyond it, the whole is not settled afterwards", all(abs(p - 1) < 1e-9 and t < 1e-9 for p, t in inside) and abs(across[0][0] - .5) < 1e-9 and across[0][1] < 1e-9, f"{across[0][0]:.2f} instead of 1")
check("The large room, that loses nothing, keeps the whole settled", abs(across[1][0] - 1) < 1e-9)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
