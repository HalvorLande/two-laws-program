"""Sprint 3, turn 23, corrected in turns 25 and 27. The whole chain, asked by a hostile reader.

Part 1  The table after turn 27: what changed, no circles, the numbers.
Part 2  A circle that the old table hid, and the condition (B) that stood behind it.
Part 3  The edge: one settled whole can look open to everybody who is small. So bits must be counted.
Part 4  The light cone when moving viewpoints are only nearly alike: how small must the error be?
Part 5  Space in two pieces, and a whole that is not settled.
Part 6  Small places look nearly empty, but not nearly enough for gravity. What (B) adds, and that space is then smooth.
Part 7  The world next door in step 20.
Part 8  Tables with a planted error must be rejected.

Run:  python -B -X utf8 -W error s3_t023_hard_questions.py [seed] [path of the chain]
"""
import copy
import itertools
import re
import sys
from pathlib import Path

import numpy as np

from s3_pages import OLD_CHAIN, ROOT, SPRINT1, SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 53
rng = np.random.default_rng(SEED)
CHAIN = Path(sys.argv[2]) if len(sys.argv) > 2 else SPRINT3 / "1_chain.md"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def tables(text):
    """All table rows of a text, without headers and rulers."""
    out, head = [], True
    for line in text.splitlines():
        if not line.startswith("|"):
            head = True
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if head or set("".join(cells)) <= set("-:"):
            head = False
            continue
        out.append(cells)
    return out


def read(path):
    text = path.read_text(encoding="utf-8")
    part = {int(m[1]): m[2] for m in re.finditer(r"^## (\d)\. .*?\n(.*?)(?=^## |\Z)", text, re.S | re.M)}
    laws = re.findall(r"\*\((\d[a-z])\)\*", "\n".join(x for x in part[1].splitlines() if x.startswith(">")))
    conditions = {r[0]: r[1:] for r in tables(part[2])}
    rows = [r for r in tables(part[3]) if len(r) == 7]
    chain = {r[0]: dict(laws=r[2].split(), on=r[3].split(), under=r[4].split(), status=r[5], weak=r[6]) for r in rows}
    return part, laws, conditions, chain, len(rows)


def roots(ch, k):
    out = set(ch[k]["laws"]) | set(ch[k]["under"])
    for r in ch[k]["on"]:
        out |= roots(ch, r)
    return out


def above(ch, k):
    out = set(ch[k]["on"])
    for r in ch[k]["on"]:
        out |= above(ch, r)
    return out


print("--- 1. The table")
part, laws, conditions, chain, count = read(CHAIN)
_, old_laws, _, old, _ = read(OLD_CHAIN)

# What each row should be: the table of turn 21 (its own script compares that one with the proofs), and the changes of this turn.
should = {k: [set(v["laws"]), set(v["on"]), set(v["under"])] for k, v in old.items()}
for k in ("U", "S", "G", "19", "20"):
    should[k][0].add("0b")
should["H"][0].add("2c")
should["dark"][0].add("0c")
for k in ("5", "6", "8", "10"):                                     # Z in turn 23, found too weak and replaced by (B) in turn 27
    should[k][2].add("(B)")


def faults(ch, wanted):
    """Everything that is wrong with a table of arrows."""
    out, seen = [], set()
    for k, v in ch.items():
        out += [f"{k}: rests on {r}, which does not stand above it" for r in v["on"] if r not in seen]
        out += [f"{k}: unknown {c}" for c in v["laws"] + v["under"] if c not in laws and c not in conditions]
        if not (v["status"] and len(v["weak"]) > 10 and (v["laws"] or v["on"])):
            out.append(f"{k}: incomplete")
        if k not in wanted or [set(v["laws"]), set(v["on"]), set(v["under"])] != wanted[k]:
            out.append(f"{k}: is {v['laws']} {v['on']} {v['under']}, not what its proof says")
        seen.add(k)
    used = {c for v in ch.values() for c in v["laws"] + v["under"]}
    out += [f"{c}: declared but idle" for c in [*laws, *conditions] if c not in used]
    out += [f"{k}: missing" for k in wanted if k not in ch]
    return out


wrong = faults(chain, should)
check("Each of the 39 rows is what turns 21, 23 and 27 say, without circles, and nothing is idle", not wrong and len(chain) == count == 39, "; ".join(wrong))
check("12 clauses and 3 conditions: 15", len(laws) == len(set(laws)) == 12 and set(laws) - set(old_laws) == {"0b"} and list(conditions) == ["(E)", "(L)", "(B)"], " ".join(laws))
base = {k: roots(chain, k) for k in chain}
falls = {c: sum(c in b for b in base.values()) for c in [*laws, *conditions]}
said = {}
for r in tables(part[5]):
    said |= {name.split()[0]: int(n) for name, n in zip(r[::2], r[1::2]) if name}
check("The numbers in sections 2 and 5 are right", said == {c: falls[c] for c in laws} and all(int(v[2]) == falls[c] for c, v in conditions.items()),
      ", ".join(f"{c} {n}" for c, n in falls.items()))
free = [k for k in chain if not base[k] - set(laws)]
claim = re.search(r"\*\*(\w+) results need no condition at all:\*\* (.*?)\.", part[5])
check("Still the same ten results need no condition", re.split(r", | and ", claim[2]) == free and claim[1] == "Ten" and len(free) == 10
      and free == [k for k in old if not roots(old, k) - set(old_laws)], " ".join(free))
common = set.intersection(*(base[g] for g in ("G", "5", "7", "7b", "8", "11"))) & set(laws)
check("Gravity and relativity need every clause", ("need every clause.**" in part[5]) == (common == set(laws)))
missing, lemmas = [], 0
for k, v in chain.items():
    for module, names in re.findall(r"`(\w+): ([^`]*)`", v["status"]):
        f = ROOT / f"proofs/agda/Opus/{module}.agda"
        body = f.read_text(encoding="utf-8") if f.exists() else ""
        for name in names.split(", "):
            lemmas += 1
            if not re.search(rf"^\s*{re.escape(name)} :", body, re.M) or "--safe --without-K" not in body or re.search(r"^\s*postulate", body, re.M):
                missing.append(f"{module}: {name}")
check("Every lemma named in the table is there, in a strict file without postulates", not missing and lemmas > 50, str(missing) if missing else f"{lemmas} lemmas")

print("--- 2. The circle that the old table hid")
texts = {n: (SPRINT1 / f).read_text(encoding="utf-8") for n, f in {"5": "2_step5_proof.md", "6": "3_steps6_7_8_proof.md", "10": "4_steps10_11_proof.md", "9": "5_steps9_13_proof.md"}.items()}
line = {"5": re.search(r"\*\*Premises:\*\* (.*)", texts["5"])[1], "6": re.search(r"\| Steps 6 and 8 \|(.*?)\|", texts["6"])[1], "7": re.search(r"\| Step 7 \|(.*?)\|", texts["6"])[1],
        "10": re.search(r"\*\*Step 10 rests on\*\*(.*?)\*\*", texts["10"])[1], "11": re.search(r"\*\*Step 11 rests on\*\*(.*)", texts["10"])[1],
        "9": re.search(r"\*\*Both rest on\*\*(.*)", texts["9"])[1]}
line["8"], line["13"] = line["6"], line["9"]
starts = {k: set(re.findall(r"\b(?:C[123]|V[123]|Q|N)\b", v)) for k, v in line.items()}


def circles(sources, ch):
    """A proof starts from a premise. What the premise is said to come from must not rest on that proof."""
    return sorted({(p, s, k) for k, ps in starts.items() for p in ps for s in sources.get(p, []) if s in ch and (s == k or k in above(ch, s))})


new_source = {r[0]: r[1].split() for r in tables(part[4])}
old_source = {r[0]: r[1].split() for r in tables(read(OLD_CHAIN)[0][4])}
was = circles(old_source, old)
check("The old table took V1 from 7b and V2 from M, but both rest on steps that start from V1 and V2. That is a circle",
      {(p, s) for p, s, _ in was} >= {("V1", "7b"), ("V2", "M")}, "; ".join(f"{p} from {s} in step {k}" for p, s, k in was if s != "hole"))
check("The new table has none: what V1 says about bent light is a condition of its own, (B)", not circles(new_source, chain) and "(B)" in new_source["V1"])
bent = {"5": ("5", "focusing equation"), "6": ("6", "light follows the curved cone"), "8": ("6", "light follows the curved cone"), "10": ("10", "the light cone is the tilted one")}
check("The four proofs that use light in bent space say so. They name (B), and no other row does", all(s in texts[f] for f, s in bent.values()) and [k for k in chain if "(B)" in chain[k]["under"]] == list(bent))
check("Every step whose proof starts from V1 needs (B)", all("(B)" in base[k] for k, v in starts.items() if "V1" in v), " ".join(k for k, v in starts.items() if "V1" in v))
with_Z = {**chain, **{q: {**chain[q], "on": chain[q]["on"] + ["Z"], "under": [c for c in chain[q]["under"] if c != "(B)"]} for q in bent}}
check("Compared with Z in its place, (B) costs one condition and nothing else", all(roots(with_Z, k) == base[k] - {"(B)"} for k in chain))

print("--- 3. The edge, and those who are small")


def settled_whole(n):
    v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
    return v / np.linalg.norm(v)


def answers(psi, n):
    """The average answer to every comparison of one yes-or-no question at each place (4^n of them)."""
    D = 2 ** n
    i = np.arange(D)
    M = np.array([psi.conj() * psi[i ^ x] for x in range(D)])
    for q in range(n):
        M = M.reshape(D, 2 ** q, 2, -1)
        M = np.stack([M[:, :, 0] + M[:, :, 1], M[:, :, 0] - M[:, :, 1]], 2)
    a = abs(M.reshape(D, D))
    a[0, 0] = 0
    return a


def looks(psi, n, k):
    """How well someone who gathers k places can tell the settled whole from the open room (0: not at all, 1: surely)."""
    lam = np.linalg.svd(psi.reshape(2 ** k, -1), compute_uv=False) ** 2
    return .5 * (abs(lam - 2. ** -k).sum() + (2 ** k - len(lam)) * 2. ** -k)


def bits(psi, keep, n):
    rest = [i for i in range(n) if i not in keep]
    lam = np.linalg.svd(psi.reshape((2,) * n).transpose(list(keep) + rest).reshape(2 ** len(keep), -1), compute_uv=False) ** 2
    lam = lam[lam > 1e-15]
    return float(-(lam * np.log2(lam)).sum())


sizes, best, total = (4, 6, 8, 10), [], []
for n in sizes:
    a = [answers(settled_whole(n), n) for _ in range({4: 60, 6: 40, 8: 12, 10: 4}[n])]
    best.append(np.mean([x.max() for x in a]))
    total.append(np.mean([(x ** 2).sum() for x in a]))
middle = float(np.sqrt(total[-1] / (4 ** 10 - 1)))
check("The sum over all comparisons is D - 1, as in turn 21. But it is spread over D^2 of them, so each is about 1/sqrt(D)",
      np.allclose(total, [2 ** n - 1 for n in sizes]) and abs(middle * 1025 ** .5 - 1) < 1e-9, f"10 places: sum {total[-1]:.0f}, typical answer {middle:.3f}")
law = [(4 * n * np.log(2) / 2 ** n) ** .5 for n in sizes]
check("Even the best single comparison fades nearly like 1/sqrt(D). So 'not a delicate argument' (turn 21) was wrong",
      all(.7 * w < b < 1.1 * w for b, w in zip(best, law)), ", ".join(f"{n}: {b:.2f}" for n, b in zip(sizes, best)))
n = 14
psi = settled_whole(n)
view = [looks(psi, n, k) for k in range(1, n + 1)]
check("Someone who gathers less than half of everything notices next to nothing. With more than half it is plain",
      max(view[:3]) < .05 and view[6] < .5 < .7 < view[7] and view[10] > .98 and all(x < y for x, y in zip(view, view[1:])), "gathered 1 to 14 of 14: " + " ".join(f"{v:.2f}" for v in view))


class Steps:
    """A patient viewpoint: turns one place, or lets one pair act on each other. Never more at a time."""
    def __init__(self, psi, n):
        self.s, self.n, self.pairs = psi.reshape((2,) * n).copy(), n, 0

    def turn(self, kind, angle, t):
        c, s = np.cos(angle / 2), np.sin(angle / 2)
        g = np.array([[c, -s], [s, c]]) if kind == "y" else np.diag([np.exp(-.5j * angle), np.exp(.5j * angle)])
        self.s = np.moveaxis(np.tensordot(g, self.s, (1, t)), 0, t)

    def pair(self, c, t):
        s = np.moveaxis(self.s, (c, t), (0, 1)).copy()
        s[1] = s[1][::-1]
        self.s = np.moveaxis(s, (0, 1), (c, t))
        self.pairs += 1

    def choose(self, kind, angles, controls, t):
        if not controls:
            return self.turn(kind, angles[0], t)
        a, b = np.split(angles, 2)
        self.choose(kind, (a + b) / 2, controls[1:], t)
        self.pair(controls[0], t)
        self.choose(kind, (a - b) / 2, controls[1:], t)
        self.pair(controls[0], t)

    def undo(self):
        for t in reversed(range(self.n)):
            index = (slice(None),) * (t + 1) + (0,) * (self.n - t - 1)
            m = self.s[index].reshape(-1, 2)
            self.choose("z", np.angle(m[:, 0]) - np.angle(m[:, 1]), list(range(t)), t)
            m = self.s[index].reshape(-1, 2)
            self.choose("y", -2 * np.arctan2(abs(m[:, 1]), abs(m[:, 0])), list(range(t)), t)
        return abs(self.s.ravel()[0]) ** 2


yes = {}
for n in (3, 5, 7):
    v = Steps(settled_whole(n), n)
    yes[n] = (v.undo(), v.pairs)
check("But one can tell, in one go: act on pairs, then ask each place 'up or down?', and remember one bit. Settled: surely all up. Open: 1 in D",
      all(abs(p - 1) < 1e-12 for p, _ in yes.values()), "; ".join(f"{n} places: sure, after {k} pairs, against 1 in {2 ** n}" for n, (_, k) in yes.items()))
check("The price is patience: about 4D pairs. For a room like ours nobody ever will", all(3 * 2 ** n < k + 4 * n + 8 and k < 4 * 2 ** n for n, (_, k) in yes.items()))
n = 10
psi = settled_whole(n)
A, B = [0, 1], list(range(3, n))
share = bits(psi, A, n) + bits(psi, B, n) - bits(psi, A + B, n)
grows = [bits(psi, list(range(k)), n) for k in (1, 2, 3, 4)]
check("The area law needs the same way of counting. In this whole two parts that do not touch share 4 bits, though no simple comparison shows it, and what is shared grows with volume",
      3.8 < share < 4 and np.allclose(grows, [k - 2. ** (2 * k - n) / (2 * np.log(2)) for k in (1, 2, 3, 4)], atol=.1), f"shared {share:.2f} bits; parts of 1 to 4 places: " + " ".join(f"{g:.2f}" for g in grows))
gap, reach_it = [], []
for out in range(7):                                                # a room of 4 places in a settled whole, with 0 to 6 places outside
    few = [4 - bits(settled_whole(4 + out), [0, 1, 2, 3], 4 + out) for _ in range(40)]
    m = np.zeros((16, 2 ** out))
    m[np.arange(16), np.arange(16) % 2 ** out] = 1                  # as open as it can be
    gap.append(min(few) - max(0, 4 - out))
    reach_it.append(4 - bits(m.ravel() / 4, [0, 1, 2, 3], 4 + out) if out <= 4 else 0)
check("Counted in bits the edge is robust: (settled bits in the room) + (bits outside) is at least (bits of the room), for 280 random wholes. The bound can be met",
      min(gap) > -1e-9 and np.allclose(reach_it, [4, 3, 2, 1, 0, 0, 0], atol=1e-9), "least settled bits with 0 to 6 places outside: " + " ".join(f"{abs(x):.0f}" for x in reach_it))

print("--- 4. The light cone, when moving viewpoints are only nearly alike")


def seen(V, K, u):
    """The fastest influence has speed V both ways. Someone moving with speed u, for whom speeds combine with the constant K, finds these two speeds."""
    move = lambda w: (w - u) / (1 - u * w * K)
    return move(V), -move(-V)


def unlike(V, K, u):
    a, b = seen(V, K, u)
    return abs(a - b) / abs(a + b)


u, V = .01, 1.
grid = np.linspace(-3, 3, 1201)
by_hand = [u / V * abs(1 - V * V * K) / (1 - u * u * K) for K in grid]
check("Forward and backward the fastest thing differs by the share (u/V) |1 - V^2 K|. It is zero only if K = 1/V^2: the light cone",
      np.allclose([unlike(V, K, u) for K in grid], by_hand) and abs(grid[np.argmin(by_hand)] - 1) < 1e-9)
check("Newton with a limit (K = 0) is off by u/V, and worlds where time turns into space (K < 0) by more", min(unlike(V, K, u) for K in grid[grid <= 1e-12]) > u / V * (1 - 1e-9)
      and abs(unlike(V, 0, u) - u / V) < 1e-15, f"u/V = {u / V}, K = 0: {unlike(V, 0, u):.4f}, K = -1: {unlike(V, -1, u):.4f}")
T, R = 1., 1.                                                       # life of the viewpoint, size of the room
Vs = np.geomspace(1e-2, 1, 60)                                      # the edge: V T is at most R
left = {}
for err in (.2, .02, .0101, .0099, .001):
    ok = [(v, K * v * v) for v in Vs for K in np.linspace(-3, 3, 601) / v ** 2 if v > 2 * u and unlike(v, K, u) <= err]
    left[err] = (min(k for _, k in ok), max(abs(1 - k) * u / v for v, k in ok))
turn_ = u * T / R
check("With the edge: if the error is smaller than u T / R, no world with K = 0 or K < 0 is left. If it is larger, one is",
      all((lo > 1e-9) == (err < turn_) for err, (lo, _) in left.items()), f"u T / R = {turn_}; " + ", ".join(f"{e}: {'only cones' if lo > 1e-9 else 'Newton too'}" for e, (lo, _) in left.items()))
check("Below that size, what is left are cones whose constant is right up to error x V / u, and some come close to this", all(.9 * err < x <= err for err, (_, x) in left.items() if err < turn_))
top = [d for d in np.geomspace(1e-7, 1e-2, 4000) if unlike(1 + d, 1, u) <= 1e-6]
check("Two influences: if one has speed c, a faster one can be faster by at most the share error x c / 2u (Gemini, turn 24). A slower one is found at once",
      abs(max(top) / (1e-6 / (2 * u)) - 1) < .01 and unlike(.5, 1, u) > .01, f"error 1e-6: at most {max(top):.1e}")
c, planck = 299792458., 1.616e-35
errors = {"blur of the cone, 1 metre": 8 * planck, "worst error of steps 5 to 11, 1 metre": 5e-26}
slowest = {k: e * c for k, e in errors.items()}
clock = errors["worst error of steps 5 to 11, 1 metre"] ** .5 * c
check("In our room R / T is c. So the slowest motion that decides is error x c. With clocks alone, where the effect is (u/c)^2, it is still slower than a snail",
      max(slowest.values()) < 2e-17 and clock < 1e-3, "; ".join(f"{k}: {v:.0e} m/s" for k, v in slowest.items()) + f"; clocks: {clock:.0e} m/s")

print("--- 5. Two pieces, and a whole that is not settled")
d = 4
two = (np.eye(d) / d ** .5).ravel()
both = bits(two, [0, 1], 4) + bits(two, [2, 3], 4) - 0
check("Newton's world in two pieces that touch nowhere: each can be open only if they share 2 log D bits. So H needs 'what does not touch shares nothing'", abs(both - 2 * np.log2(d)) < 1e-9, f"{both:.0f} bits")
half = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]) / 2
whole_turn = [np.kron(s, np.eye(2)) + np.kron(np.eye(2), s) for s in half]
single = np.array([0, 1, -1, 0]) / 2 ** .5
pure, open_whole = np.outer(single, single), np.eye(4) / 4
same = lambda r: max(abs(J @ r - r @ J).max() for J in whole_turn)
read_off = lambda r: -4 * np.trace(r @ np.kron(half[2], half[2])).real
check("Both a settled and an open whole look the same however turned. Only in the settled one the rest can read a body's spin. So S needs 'settled', too",
      same(pure) < 1e-15 and same(open_whole) < 1e-15 and abs(read_off(pure) - 1) < 1e-12 and abs(read_off(open_whole)) < 1e-15, f"agreement {read_off(pure):.0f} and {abs(read_off(open_whole)):.0f}")

print("--- 6. Small places, at first order (corrected in turns 25 and 27)")


def ring(L):
    """The empty state of a ring of L places that are linked at all distances (the critical Ising ring, exactly)."""
    b = np.arange(2 ** L)
    Z = 1. - 2 * ((b[:, None] >> np.arange(L)) & 1)
    H = np.zeros((len(b), len(b)))
    H[b, b] = -(Z * np.roll(Z, -1, 1)).sum(1)
    for i in range(L):
        H[b, b ^ (1 << i)] -= 1
    v = np.linalg.eigh(H)[1]
    return Z, v[:, 0], v


def largest(Z, g):
    """The change of the empty state, of size e, that shifts the places most. Returns the sum of (shift / e)^2, measured and predicted."""
    lam, vec = np.linalg.eigh((Z * (g ** 2)[:, None]).T @ Z)
    c = (Z @ vec[:, -1]) * g
    c /= np.linalg.norm(c)
    e = 1e-5
    changed = np.cos(e) * g + np.sin(e) * c
    return float((((Z * (changed ** 2 - g ** 2)[:, None]).sum(0) / 2 / e) ** 2).sum()), float(lam[-1])


free12 = 1. - 2 * ((np.arange(2 ** 12)[:, None] >> np.arange(12)) & 1)
alone = largest(free12, np.full(2 ** 12, 2. ** -6))
linked = {L: largest(*ring(L)[:2]) for L in (4, 6, 8, 10)}
check("Withdrawn: 'the squares of the shifts add up to at most e^2'. That holds only if the places share nothing. If they are linked, the most is e^2 times the largest eigenvalue of their links (Gemini, turn 24)",
      abs(alone[0] - 1) < 1e-4 and all(abs(m - l) < 1e-3 and l > 2.5 for m, l in linked.values()), f"not linked {alone[0]:.2f}; linked ring " + ", ".join(f"{L}: {m:.2f}" for L, (m, _) in linked.items()))
per_place = [l / L for L, (_, l) in linked.items()]
wave = {}
for N in (8, 16, 32, 64):                                           # three dimensions, waves without mass, room of N places across
    k = np.stack(np.meshgrid(*[2 * np.pi * np.fft.fftfreq(N)] * 3))
    lam = 1 / np.sqrt((4 * np.sin(k / 2) ** 2).sum(0) + 1 / N ** 2)
    wave[N] = float((lam.max() / lam.mean() / N ** 3) ** .5)
check("What theorem Z needs is still true: per place the shift falls, if what places share falls with distance. In three dimensions without mass it is e r / R, as before",
      all(x > y for x, y in zip(per_place, per_place[1:])) and all(1.4 < w * N < 1.5 for N, w in wave.items()), "ring, square per place: " + " ".join(f"{x:.2f}" for x in per_place) + "; three dimensions, shift x R / r: " + " ".join(f"{w * N:.3f}" for N, w in wave.items()))
copies = np.zeros(2 ** 10)
copies[[0, -1]] = 2 ** -.5
check("If all places share one fact, however far apart, nothing falls. That world breaks 'what does not touch shares nothing'", abs(largest(ring(10)[0], copies)[1] / 10 - 1) < 1e-9)



def bending(R):
    """One wave as long as the room R, in the empty state changed by e: the energy density it adds, and how much that bends the light cone, both divided by e."""
    n, w, e = 6, 2 * np.pi / R, 1e-6
    a = np.diag(np.sqrt(np.arange(1, n)), 1)
    q, p = (a + a.T) / np.sqrt(2 * w), 1j * (a.T - a) * np.sqrt(w / 2)
    c = np.cos(w * np.linspace(0, R, 201)) ** 2
    u2, du2 = 2 / R ** 3 * c, 2 / R ** 3 * w ** 2 * (1 - c)
    energy = lambda s: ((s @ p @ p @ s).real * u2 + (s @ q @ q @ s).real * du2) / 2
    empty, changed = np.eye(n)[0], np.cos(e) * np.eye(n)[0] + np.sin(e) * np.eye(n)[2]
    added = abs(energy(changed) - energy(empty)).max() / e
    return added, 8 * np.pi * 1.616e-35 ** 2 * added / w ** 2


sizes_ = np.array([1e-3, 1., 1e3])
added, bent_by = np.array([bending(R) for R in sizes_]).T
slope = [np.polyfit(np.log(sizes_), np.log(x), 1)[0] for x in (added, bent_by)]
allowed = 1.48 * 1.616e-35 / sizes_                                 # what Z allows at the smallest place, one Planck length
check("But Z is far too weak for gravity. A change of size e with waves of size R bends the light cone by e (Planck length / R)^2. Z allows e (Planck length / R), even at the smallest place",
      np.allclose(slope, [-4, -2]) and np.all(allowed / bent_by > 1e30), f"for 1 metre: Z allows {allowed[1] / bent_by[1]:.0e} times too much")
d = rng.normal(size=(500, 3))
d /= np.linalg.norm(d, axis=1)[:, None]
d = np.concatenate([d, -d])
way = np.c_[np.ones(1000), d]
curved = np.array([way[:, i] * way[:, j] for i in range(4) for j in range(i, 4)]).T


def foreign(f):
    return float(np.linalg.norm(f - curved @ np.linalg.lstsq(curved, f, rcond=None)[0]) / np.linalg.norm(f))


x, y, z = d.T
check("How much faster light is in each direction is a pattern on a sphere. A curved space has only 9 of them. Others are possible, so (B) says something",
      np.linalg.matrix_rank(curved) == 9 and max(foreign(f) for f in (x * y, x * x - y * y, 1 + z)) < 1e-12 and min(foreign(f) for f in (x * y * z, x ** 4 + y ** 4 + z ** 4 - .6)) > .9)

L = 10
Z, g, v = ring(L)
b = np.arange(2 ** L)
move = ((b << 1) & (2 ** L - 1)) | (b >> (L - 1))
ask = Z * np.roll(Z, -1, 1) + .3 * np.roll(Z, -2, 1) * Z            # the same question at every place


def long_waves(q):
    """A random change whose waves go round the ring at most q times."""
    c = v[:, :80] @ (rng.normal(size=80) + 1j * rng.normal(size=80))
    out, x = 0, c
    for a in range(L):
        out = out + sum(np.exp(2j * np.pi * m * a / L) for m in range(-q, q + 1)) / L * x
        x = x[move]
    out = out - g * (g @ out)
    return out / np.linalg.norm(out)


def answer(q):
    return 2 * ((g * long_waves(q)) @ ask).real


def odd_answers(s):
    """At each place: a ratio of two averages, and the largest odds of a pair. Neither is an average of a question."""
    out = []
    for a in range(L):
        pair = s.reshape(4, -1)
        rho = pair @ pair.conj().T
        out.append([(rho[0, 0] / (rho[0, 0] + rho[1, 1] + rho[2, 2])).real, np.linalg.eigvalsh(rho)[-1]])
        s = s[move]
    return np.array(out)


def short_part(e, c):
    """How much of the answers' change has more than 2 waves round the ring, when the change c itself has at most 2. At first and at second order."""
    f = abs(np.fft.fft(odd_answers(np.cos(e) * g + np.sin(e) * c) - odd_answers(np.cos(e) * g - np.sin(e) * c), axis=0))
    h = abs(np.fft.fft(odd_answers(np.cos(e) * g + np.sin(e) * c) + odd_answers(np.cos(e) * g - np.sin(e) * c) - 2 * odd_answers(g + 0j), axis=0))
    return (f[3:8].max(0) / f.max(0)).max(), (h[3:8].max(0) / h.max(0)).min()


most = {}
for q in (1, 2, 5):
    f = abs(np.fft.fft([answer(q) for _ in range(20)], axis=1)) / L
    turns_ = np.minimum(np.arange(L), L - np.arange(L))
    most[q] = (f[:, turns_ <= q].max(), f[:, turns_ > q].max() if q < 5 else 0)
check("The answers are as smooth as the change that made them: moving everything leaves the empty state alone, so a change with long waves gives answers with long waves only",
      all(hi > .01 and lo < 1e-12 for hi, lo in most.values()) and abs(g[move] - g).max() < 1e-12, "; ".join(f"up to {q} waves: {hi:.2f}, shorter ones: {lo:.0e}" for q, (hi, lo) in most.items() if q < 5))


c = long_waves(2)
small = np.array([short_part(e, c) for e in (.1, .01, .001)])
check("This holds for every number that answers to small changes in proportion, also if it is no average of a question. At second order it does not hold",
      np.all(small[1:, 0] < small[:-1, 0] / 50) and small[-1, 0] < 1e-5 and np.all(small[:, 1] > 1e-3), "shorter waves for changes of 0.1, 0.01, 0.001: " + " ".join(f"{s:.0e}" for s in small[:, 0]))


def left_over(p, n=4):
    """Numbers in a change of lengths and times of degree p, and how many of them are only a change of description."""
    powers = lambda d: [m for m in itertools.product(range(d + 1), repeat=n) if sum(m) == d]
    A, B = powers(p + 1), {m: i for i, m in enumerate(powers(p))}
    couples = [(i, j) for i in range(n) for j in range(i, n)]
    M = np.zeros((len(couples) * len(B), n * len(A)))
    for (ia, m), (ip, (i, j)) in itertools.product(enumerate(A), enumerate(couples)):
        for x, y in ((i, j), (j, i)):
            if m[x]:
                low = tuple(q - (z == x) for z, q in enumerate(m))
                M[ip * len(B) + B[low], y * len(A) + ia] += m[x]
    return len(M), int(np.linalg.matrix_rank(M))


levels = [left_over(p) for p in (0, 1, 2)]
check("So with (B) nothing is left near each place but terms with (size / wave length)^2: what is even, and what grows evenly, is only a change of description. The 20 numbers left are the curvature",
      levels == [(10, 10), (40, 40), (100, 80)], ", ".join(f"{a} - {b}" for a, b in levels))


# Light in any world whose wave equation is linear and has two derivatives: d_m (X[m,n,r,s] F[r,s]) = 0. No length can stand in X.
flat4 = np.diag([1., -1, -1, -1])
planes = list(itertools.combinations(range(4), 2))


def medium(S):
    X = np.zeros((4,) * 4)
    for (i, (p, q)), (j, (r, s)) in itertools.product(enumerate(planes), repeat=2):
        X[p, q, r, s] = X[q, p, s, r] = S[i, j]
        X[q, p, r, s] = X[p, q, s, r] = -S[i, j]
    return X


def swings(X, n):
    """How the speed of light in direction n changes, to first order in X, for its two ways to swing: a table of 2 x 2."""
    a = np.cross(n, np.eye(3)[abs(n).argmin()])
    a /= np.linalg.norm(a)
    k, e = np.r_[1, -n], [np.r_[0, -a], np.r_[0, -np.cross(n, a)]]
    return np.array([[np.einsum("mnrs,m,n,r,s", X, k, p, k, q) for q in e] for p in e])


def speeds(X, n, k):
    """The two speeds of light in direction n for waves of number k, from the whole equation."""
    kv = -k * n
    two = X[0, 1:, 0, 1:]
    one = np.einsum("jrs,r->js", X[0, 1:, 1:, 1:], kv) + np.einsum("rjs,r->js", X[1:, 1:, 0, 1:], kv)
    none = np.einsum("mjrs,m,r->js", X[1:, 1:, 1:, 1:], kv, kv)
    w = np.linalg.eigvals(np.block([[np.zeros((3, 3)), np.eye(3)], [-np.linalg.solve(two, none), -np.linalg.solve(two, one)]])).real
    return np.sort(w[w > k / 2]) / k


ways = rng.normal(size=(60, 3))
ways /= np.linalg.norm(ways, axis=1)[:, None]
units = [medium(np.array([[float({i, j} == {a, b}) for b in range(6)] for a in range(6)])) for i in range(6) for j in range(i, 6)]
table = np.array([[swings(X, n) for n in ways] for X in units])
rank = lambda *cols: int(np.linalg.matrix_rank(np.concatenate(cols, 1), 1e-9))
seen_by_light = rank(table[..., 0, 0], table[..., 1, 1], table[..., 0, 1])
splits = rank(table[..., 0, 0] - table[..., 1, 1], table[..., 0, 1])
S = rng.normal(size=(6, 6))
odd_world = medium(S + S.T)
both = np.array([np.linalg.eigvalsh(swings(odd_world, n)) for n in ways])
nine = np.c_[np.ones(60), ways, ways[:, :2] ** 2, ways[:, [0]] * ways[:, 1:], ways[:, [1]] * ways[:, [2]]]
outside = lambda y: np.linalg.norm(y - nine @ np.linalg.lstsq(nine, y, rcond=None)[0]) / np.linalg.norm(y)
empty = np.zeros((6, 6))
for i, (p, q) in enumerate(planes):
    empty[i, i] = flat4[p, p] * flat4[q, q] / 2
colours = np.array([[speeds(medium(empty) + 1e-4 * odd_world, n, k) for k in (1., 50.)] for n in ways[:20]])
check("(L) does not give (B): a wave equation without any length can split light into two rays with their own speeds, the same for all colours. Light sees 19 numbers of such a world: 9 for a curved space and 10 that split it",
      (seen_by_light, splits) == (19, 10) and outside(both.mean(1)) < 1e-9 < .01 < outside(both[:, 1])
      and abs(colours[:, 0] - colours[:, 1]).max() < 1e-9 and abs(np.ptp(colours[:, 0], axis=1) / 1e-4 - np.ptp(both[:20], axis=1)).max() < .02,
      f"seen {seen_by_light}, split {splits}; outside the 9 patterns: middle {outside(both.mean(1)):.0e}, one ray {outside(both[:, 1]):.2f}; two colours differ by {abs(colours[:, 0] - colours[:, 1]).max():.0e}")

print("--- 7. The world next door")
hbar_c, alpha = 1.973269804e-7, 1 / 137.035999                      # eV metre
far, atom = 1e13, 5.29e-11
mass = hbar_c / far
value = mass / (2 * np.sqrt(4 * np.pi * alpha))
drift = lambda reach: 2 ** 2 / (6 * np.pi) * np.log(reach / atom)
change = lambda reach: 1 - 1 / alpha / (1 / alpha + drift(reach))
check("If light gets its mass as in a superconductor, new things with charge 2e come with it, almost without mass",
      4 * np.pi * value < 1e-18, f"light {mass:.0e} eV, the new things below {4 * np.pi * value:.0e} eV")
check("They would weaken the charge between an atom and the range, and more so the longer the range. So this neighbour never comes close to our world: the 'second way' of step 20 fails",
      .07 < change(far) < .09 < change(1e26), f"by {100 * change(far):.0f} % for a range of 1e13 m, {100 * change(1e26):.0f} % for 1e26 m")
check("What steps 9 and 13 use does not contain 17 or anything about holes. So the first way stands: compare nearby, without holes",
      not (above(chain, "9") | above(chain, "13")) & {"17", "hole", "7b", "dark", "kept", "18a", "18b"}, " ".join(sorted(above(chain, "13"))))

print("--- 8. Planted errors")


def planted(k, field, value):
    ch = copy.deepcopy(chain)
    ch[k][field] = value(ch[k][field])
    return ch


bad = {"(B) out of step 5": planted("5", "under", lambda x: ["(L)"]), "P out of step 5": planted("5", "on", lambda x: x[:-1]), "7b in step 5": planted("5", "on", lambda x: x + ["7b"]), "M in step 5": planted("5", "on", lambda x: x + ["M"]),
       "2c out of H": planted("H", "laws", lambda x: x[:-1]), "0b out of S": planted("S", "laws", lambda x: ["0a", "1a"]), "0c out of dark": planted("dark", "laws", lambda x: ["2a"]),
       "0d back in H": planted("H", "laws", lambda x: ["0d"] + x), "(E) out of edge": planted("edge", "under", lambda x: []), "J after all others": dict(sorted(chain.items(), key=lambda kv: kv[0] == "J"))}
slipped = [k for k, ch in bad.items() if not set(faults(ch, should)) - set(wrong)]
check("All ten are found", not slipped, str(slipped) if slipped else ", ".join(bad))
check("And a premise taken from what is built on it is found", all(circles({**new_source, p: new_source[p] + [s]}, chain) for p, s in (("V1", "7b"), ("V2", "M"), ("V3", "11"), ("Q", "8"))))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
