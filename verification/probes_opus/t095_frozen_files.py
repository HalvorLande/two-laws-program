"""Seq 95: checks of the frozen files in collab/from_opus/frozen, and two late additions.

A  The frozen files: nothing circular, no premise idle, all numbers and references right, files unchanged
B  Step 5: matter that rides along with the light front in a finite room
C  Steps 10 and 11: further quantities on the right-hand side of the rules
Usage: python t095_frozen_files.py [folder]      (add --write to renew the list of checksums)
"""
import hashlib
import itertools
import math
import pathlib
import re
import sys

import numpy as np
from scipy.optimize import brentq

here = pathlib.Path(__file__).resolve().parents[2]
args = [a for a in sys.argv[1:] if a != "--write"]
folder = pathlib.Path(args[0]) if args else here / "collab" / "from_opus" / "frozen"
checks = []


def check(name, ok, note=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({note})" if note else ""))


# ---------------------------------------------------------------- A
print("A. The frozen files")
names = ["1_chain_on_two_pages.md", "2_step5_proof.md", "3_steps6_7_8_proof.md", "4_steps10_11_proof.md", "5_steps9_13_proof.md", "6_step20_proof.md", "7_together.md", "8_small_errors.md"]
text = {n: (folder / n).read_text(encoding="utf-8") for n in names}
chain = text[names[0]]
premises = ["Q", "Law 0", "N", "C1", "C2", "V1", "V2", "V3"]
rows = {}
for line in chain.splitlines():
    if m := re.match(r"\| (\d+) \|", line):
        cell = [c.strip().replace("*", "") for c in line.strip("|").split("|")]
        rows[int(m[1])] = [x.strip() for x in cell[2].split(",")]
agreed = {1: "Q N", 2: "Law0 N", 3: "Q Law0 N", 4: "V1 V3", 5: "Q C1 C2 V1 V2 V3 w v r t f", 6: "Q 5 V1 v r m", 7: "Q 5 6 V1 v", 8: "Q 5 V1 v r m",
          9: "11 C1 V1 V3 v p k", 10: "Q 5 6 7 8 V1 v k r", 11: "10 V1 V3", 12: "7 g", 13: "11 12 C1 V1 V3 v p k", 14: "Law0 N 7 e h s", 15: "6 7",
          16: "C1 5 7 11", 17: "C1 C2 7 u", 18: "N C2 V3", 19: "Law0 C2 c", 20: "9 13 a"}                      # as agreed with Gemini up to turn 94
plain = lambda x: x.strip("()").replace(" ", "")
check("every step rests on exactly what was agreed", {n: sorted(map(plain, r)) for n, r in rows.items()} == {n: sorted(r.split()) for n, r in agreed.items()})
conditions = set(re.findall(r"^- \((\w)\)", chain, re.M))
used = {x for r in rows.values() for x in r}
known = set(premises) | {f"({c})" for c in conditions} | {str(n) for n in rows}
check("20 steps, and each rests only on premises, listed conditions and other steps", sorted(rows) == list(range(1, 21)) and used <= known, f"{sum(map(len, rows.values()))} arrows")
check("every listed condition is used, and no other", {f"({c})" for c in conditions} == {x for x in used if x.startswith("(")}, f"{len(conditions)} conditions")


def roots(n, path=()):
    assert n not in path, f"circle at step {n}"
    out = set()
    for x in rows[n]:
        out |= roots(int(x), path + (n,)) if x.isdigit() else {x}
    return out


try:
    base = {n: roots(n) for n in rows}
    circle = False
except AssertionError:
    base, circle = {n: set() for n in rows}, True
count = {p: sum(p in b for b in base.values()) for p in premises}
check("nothing is circular, and no premise is idle", not circle and min(count.values()) > 0, ", ".join(f"{p}: {c}" for p, c in count.items()))
told = {}
part = chain[chain.index("## 3."):chain.index("## 4.")]
for line in part.splitlines():
    if line.startswith("|") and (m := re.match(r"\| \**(Quantum theory|C1|C2|V1|V2|V3|Law 0|N)\b[^|]*\| \**(\d+)", line)):
        told["Q" if m[1] == "Quantum theory" else m[1]] = int(m[2])
check("the table 'What carries how much' says the same", told == count)
lists = {"Law 0": {2, 3, 14, 19}, "N": {1, 2, 3, 14, 18}, "C2": set(range(5, 21))}
check("the steps named there are the right ones", all({n for n, b in base.items() if p in b} == s for p, s in lists.items()) and "numbers 2, 3, 14 and 19" in part and "numbers 1, 2, 3, 14 and 18" in part and "numbers 5 to 20" in part)
both = lambda a, b: [n for n, s in base.items() if a in s and b in s]
check("no step uses both a closed world and unlimited room", both("(c)", "(r)") == [] and both("(c)", "(g)") == [])
head = {n: t[:t.index("## ")] for n, t in text.items()}
check("every file says who attacked it and what is still open", all("Frozen in turn 95" in h and "**Attacked by:**" in h and "**Still open:**" in h for h in head.values()))
refs = {n: set(re.findall(r"`(\d_\w+\.md)`", t)) for n, t in text.items()}
code = {r for t in text.values() for r in re.findall(r"`((?:verification|proofs)/[\w/]+\.(?:py|agda))`", t)}
check("every file, script and proof that is named exists, and no old version is named", set().union(*refs.values()) <= set(names) and re.findall(r"^\| `(\d_\w+\.md)` \|", chain, re.M) == names[1:] and all((here / c).is_file() for c in code) and not any("2026-12-23_" in t for t in text.values()), f"{len(code)} scripts and proofs")
sums = {n: hashlib.sha256((folder / n).read_bytes()).hexdigest() for n in names}
record = folder / "SHA256SUMS.txt"
if "--write" in sys.argv:
    record.write_text("".join(f"{s}  {n}\n" for n, s in sums.items()), encoding="utf-8", newline="\n")
stored = dict(reversed(l.split("  ")) for l in record.read_text(encoding="utf-8").splitlines()) if record.is_file() else {}
check("the files are the ones that were frozen", stored == sums)

# ---------------------------------------------------------------- B
print("\nB. Matter that rides along")
nodes, weights = np.polynomial.hermite.hermgauss(60)
UNIVERSE, PLANCK = 4.4e26, 1.616e-35
root = UNIVERSE / (2 * PLANCK)


def stays(R, tilt, energy):
    """Overlap of a packet of light (width 1, direction x) with itself after a shift R along a light ray tilted by 'tilt'."""
    p = nodes / math.sqrt(2)                                                      # spread of momentum 1/(2 * width)
    px, py, pz = energy + p[:, None, None], p[None, :, None], p[None, None, :]
    phase = np.sqrt(px**2 + py**2 + pz**2) - px * math.cos(tilt) - py * math.sin(tilt)
    w = weights[:, None, None] * weights[None, :, None] * weights[None, None, :] / math.pi**1.5
    return abs((w * np.exp(1j * R * (phase - phase[30, 30, 30]))).sum())


along = {E: brentq(lambda R: stays(R, 0.0, E) - 0.3, 0.1 * E, 60 * E) for E in (50.0, 200.0)}
check("light that rides exactly along stays for a time that grows with its energy", 3.8 < along[200.0] / along[50.0] < 4.2, ", ".join(f"energy {E:.0f}/width: {R:.0f} widths until 30 % are left" for E, R in along.items()))
aside = {(E, t): brentq(lambda R: stays(R, t, E) - 0.01, 1.0, 9 / t) for E in (200.0, 800.0) for t in (0.1, 0.2)}
factor = [R * math.sin(t) for (E, t), R in aside.items()]
check("a small tilt gets rid of it after about 6 widths/tilt, whatever its energy", all(abs(f - math.sqrt(8 * math.log(100))) < 0.15 for f in factor), ", ".join(f"{f:.2f}" for f in factor))


def error(width, nats):
    """Best tilt: the tilt itself is an error, and the walk is 6 widths/tilt long."""
    tilt = np.exp(np.linspace(-80, 0, 40001))
    return (tilt + 2 * math.sqrt(nats) * 6.07 * width / (tilt * UNIVERSE)).min()


def widest(nats):
    return math.exp(brentq(lambda s: error(math.exp(s), nats) - 0.01, -60, 60))


sharp = brentq(lambda q: error(1.0, 10**q) - 0.01, 0, 60)
check("in a room like the visible universe: one per cent for 1 metre allows an error of C2 of about 10^42. The worst case allows only the size of an atom", 41.5 < sharp < 42.5 and 1e-10 < widest(root) < 5e-10, f"10^{sharp:.1f} units; worst case {widest(root):.1e} metres; one unit: error {error(1.0, 1.0):.0e}")

# ---------------------------------------------------------------- C
print("\nC. Further quantities on the right-hand side")
g = np.diag([-1.0, 1, 1, 1])
turns = []
for a, b in itertools.combinations(range(4), 2):
    m = np.zeros((4, 4))
    m[a, b], m[b, a] = 1, -1
    turns.append(m @ g)
assert all(np.allclose(g @ t + t.T @ g, 0) for t in turns)
one = np.eye(4)
double = [np.kron(t, one) + np.kron(one, t) for t in turns]
flip = np.array([[float(i // 4 == j % 4 and i % 4 == j // 4) for j in range(16)] for i in range(16)])


def invariants(quantity):
    """Number of independent ways to write [shift, shift] = quantity that look the same after every boost and rotation.
    By Whitehead's lemma for boosts and rotations, these are all truly new rules with a quantity that shifts leave alone."""
    act, project = quantity
    n = len(act[0])
    first = (np.eye(16) - flip) / 2                                               # two shifts, antisymmetric
    P = np.kron(first, project)
    rows_ = [np.kron(d, np.eye(n)) + np.kron(np.eye(16), t) for d, t in zip(double, act)] + [np.eye(16 * n) - P]
    return 16 * n - np.linalg.matrix_rank(np.vstack(rows_), tol=1e-9)


kinds = {"a number": ([np.zeros((1, 1))] * 6, np.eye(1)), "a vector": (turns, one), "a symmetric tensor": (double, (np.eye(16) + flip) / 2), "an antisymmetric tensor": (double, (np.eye(16) - flip) / 2)}
found = {k: invariants(q) for k, q in kinds.items()}
check("only an antisymmetric tensor fits, in two ways: an even electric or magnetic field and its mirror", found == {"a number": 0, "a vector": 0, "a symmetric tensor": 0, "an antisymmetric tensor": 2}, ", ".join(f"{k}: {v}" for k, v in found.items()))
field = np.random.default_rng(95).normal(size=(4, 4))
field -= field.T
moved = np.array([(t @ field + field @ t.T).ravel() for t in turns])
check("no such field looks the same in every frame, so the vacuum has none", np.linalg.matrix_rank(np.vstack([d @ (np.eye(16) - flip) for d in double] + [np.eye(16) + flip]), tol=1e-9) == 16 and np.linalg.norm(moved) > 0.1)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
