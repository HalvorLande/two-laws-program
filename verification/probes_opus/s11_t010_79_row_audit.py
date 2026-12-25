"""Sprint 11, turn 10 (Opus). All 79 rows of the chain against other worlds.

Marks, worlds and how to read the result were written down first, in s11_t010_row_audit_written_first.md.
    python -B -X utf8 -W error verification/probes_opus/s11_t010_79_row_audit.py [all]
With "all" it prints the reason for every row.
"""
import csv
import hashlib
import itertools
import math
import pathlib
import re
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RNG = np.random.default_rng(10)
FAILED = []
COUNT = 0


def check(name, ok, text=""):
    global COUNT
    COUNT += 1
    print(("PASS  " if ok else "FAIL  ") + name + ("  | " + text if text else ""))
    if not ok:
        FAILED.append(name)


SHA = "d100e45b09bdb6510d1af91a9948f6d985d8e67ac9021b42e0cf2a9004da428b"
check("0. the text written first is unchanged",
      hashlib.sha256((HERE / "s11_t010_row_audit_written_first.md").read_bytes()).hexdigest() == SHA)

# ---------------------------------------------------------------- the rows as they stand on the page
page = (ROOT / "docs/toe_sprint8_2026_12/frozen_s8/1_chain.md").read_text(encoding="utf-8")
ROWS = {}
for line in page.splitlines():
    cell = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
        ROWS[cell[0].replace(" *", "")] = cell
with (ROOT / "papers/physics/row_map.csv").open(encoding="utf-8") as f:
    MAP = [r["row"] for r in csv.DictReader(f, delimiter=";")]
check("1. the page has 79 rows, and they are the rows of row_map.csv", len(ROWS) == 79 and set(MAP) == set(ROWS))

# ---------------------------------------------------------------- the worlds
FUND3 = np.array([[.5, 1 / (2 * math.sqrt(3))], [-.5, 1 / (2 * math.sqrt(3))], [0, -1 / math.sqrt(3)]])


def spin_weights(d):
    return np.array([[(d - 1) / 2 - k] for k in range(d)])


def loads(*parts):
    """Weights of left-handed kinds under SU(3) x SU(2) x U(1). part = (colour 1, 3 or -3, d of SU(2), Y, copies)."""
    out = []
    for c, d, y, n in parts:
        col = np.zeros((1, 2)) if c == 1 else FUND3 * np.sign(c)
        for a, b in itertools.product(col, spin_weights(d)):
            out += [np.concatenate([a, b, [y]])] * n
    return np.array(out)


def family(n, without=()):
    parts = {"Q": (3, 2, 1 / 6, n), "u": (-3, 1, -2 / 3, n), "d": (-3, 1, 1 / 3, n), "L": (1, 2, -1 / 2, n),
             "e": (1, 1, 1, n)}
    return loads(*[p for k, p in parts.items() if k not in without])


SPIN10 = np.array([s for s in itertools.product((.5, -.5), repeat=5) if sum(x < 0 for x in s) % 2 == 0])
E = math.sqrt(4 * math.pi / 137.036)


def world(name, w, su2, **k):
    """su2: directions of the SU(2) turns to be tested, as rows that give the third component."""
    d = dict(name=name, w=w, su2=np.array(su2, float).reshape(-1, w.shape[1]) if len(w) else np.zeros((0, 1)),
             electric=E, light_kinds=118, speeds=(1.0,), kept=(), w_dark=-1.0, dark=1.0, S=1e122, families=None,
             electron=1.0, loose=0, extra={})
    d.update(k)
    return d


SM2 = [[0, 0, 1, 0], [1, 0, 0, 0]]                     # the weak SU(2), and one SU(2) inside colour
ours = lambda n=3, name="ours", without=(), **k: world(name, family(n, without), SM2, families=n, **k)
R0 = world("R0 gravity + neutral", np.zeros((0, 1)), [], electric=None, light_kinds=3)
R1 = world("R1 eight", loads((1, 1, -5, 1), (1, 2, 0, 1), (1, 2, 4, 1), (1, 3, -1, 1)), [[0, 0, 1, 0]],
           electric="unknown", light_kinds=8 + 8 + 3)
R2 = world("R2 eighteen", loads((3, 1, 0, 3), (-3, 3, 0, 1)), SM2, electric=None, light_kinds=36 + 22 + 3)
R3 = world("R3 Spin(10)", SPIN10, [[.5, .5, 0, 0, 0], [0, 0, .5, -.5, 0]], electric="unknown", light_kinds=32 + 90 + 3)
A = ours()
changed = [ours(1, "1 family"), ours(2, "2 families"), ours(4, "4 families"), ours(6, "6 families"),
           ours(name="light x 1/2", electric=E / math.sqrt(2)), ours(name="light x 2", electric=E * math.sqrt(2)),
           ours(name="electron x 1/2", electron=.5), ours(name="electron x 2", electron=2.),
           ours(name="S = 1e14", S=1e14), ours(name="S = 1e200", S=1e200)]
broken = [ours(1, "B1 no right-handed e", without=("e",)), ours(1, "B2 no lepton pair", without=("L",)),
          ours(name="B3 dark < 0", dark=-1.), ours(name="B4 two top speeds", speeds=(1., 1 - 1e-15)),
          ours(name="B5 charge 1e-13", extra={"charge": 1e-13}),
          ours(name="B6 B-L kept, no field", kept=(("B-L", 1e79, False),)), ours(name="B7 1e5 kinds", light_kinds=1e5)]
good = [A, R0, R1, R2, R3] + changed
WORLDS = good + broken

# ---------------------------------------------------------------- the tests
M_HOLE, BOLD = 3.0, 1.0                                 # holes of six Planck lengths, bold count: the reading with most teeth
ROOM = BOLD * math.pi * M_HOLE ** 2
KAPPA = 0.0055
seen = {}


def t_speeds(x):
    return "K" if max(x["speeds"]) - min(x["speeds"]) < 1e-30 else "F"


def t_balance(x):
    if not len(x["w"]):
        return "V"
    v = RNG.normal(size=(50, x["w"].shape[1]))
    q = x["w"] @ v.T
    return "K" if np.abs((q ** 3).sum(0)).max() < 1e-9 * (np.abs(q) ** 3).sum(0).max() else "F"


def t_even(x):
    if not len(x["su2"]):
        return "V"
    n = [2 * float(((x["w"] @ d) ** 2).sum()) for d in x["su2"]]
    seen.setdefault("pairs", {})[x["name"]] = [round(v, 6) for v in n]
    return "K" if all(abs(v - round(v)) < 1e-9 and round(v) % 2 == 0 for v in n) else "F"


def t_dark(x):
    return "K" if x["dark"] > 0 else "F"


def t_still(x):
    return "K" if x["w_dark"] == -1 else "F"


def t_hole(x):
    return "K" if x["light_kinds"] <= (2 * M_HOLE) ** 2 / (2 * KAPPA) else "F"


def t_17(x):
    if not x["kept"]:
        return "V"
    return "F" if any(math.log(n) > ROOM and not field for _, n, field in x["kept"]) else "K"


def t_force(x):
    if x["electric"] == "unknown":
        return "O"
    if x["electric"] is None and not x["kept"]:
        return "V"
    return t_17(x) if x["kept"] else "K"              # the electric charge has its field


LEAST = math.sqrt(2 * math.pi) * math.exp(-ROOM)


def t_faint(x):
    if x["electric"] == "unknown":
        return "O"
    if x["electric"] is None:
        return "V"
    return "K" if x["electric"] * x["extra"].get("charge", 1.0) >= LEAST else "F"


def t_loose(x):
    return "K" if not x["loose"] else "F"


def t_electrons(x):
    return "O" if x["electric"] == "unknown" else "V" if x["electric"] is None else "P"


def t_form(x):
    return "V" if not len(x["w"]) else "K"             # which turns nothing notices is read off; nothing can go wrong


always = lambda m: lambda x: m
P, N, O = always("P"), always("N"), always("O")

# row: (test, axes that it notices, why)
F_, G_, D_, S_ = "forces", "families", "dials", "S"
T = {
    "balance": (t_balance, {F_}, "sum of cubes along 50 random directions of the loads"),
    "even": (t_even, {F_}, "counted for the weak SU(2) and one SU(2) inside each larger force"),
    "cone": (t_speeds, {D_}, "one top speed. Its error hangs on the electron's length"),
    "rel": (t_speeds, set(), "one top speed for all kinds"),
    "H": (t_speeds, set(), "one light cone for all kinds"),
    "8": (t_speeds, set(), "E^2 = m^2 + p^2 with one top speed, any mass"),
    "engine": (t_speeds, set(), "IF about holes. Kinds that fall in have one top speed"),
    "dark": (t_dark, {S_}, "the sign only. Any S from the first digit up"),
    "still": (t_still, set(), "w = -1, any density"),
    "hole": (t_hole, {F_, G_}, "no small thing has many hidden ways, so not too many light kinds"),
    "17": (t_17, {F_}, "IF a number is said to be kept exactly"),
    "force": (t_force, {F_}, "IF such a number is kept. The electric charge has its field"),
    "faint": (t_faint, {D_}, "a least strength, no largest one"),
    "J2": (t_loose, set(), "no field with a settled value may set the price"),
    "20": (t_electrons, {D_}, "speaks of electrons and protons, first order in the strength of light"),
    "form": (t_form, {F_}, "reads the form off the kinds, and shuts out none"),
    "jitter": (O, {F_, G_}, "asks the short waves for a factor one. Kinds must add up. Not decided for any world"),
    "quarter": (N, {F_}, "IF the world has places and a quarter turn"),
    "magnets": (N, {F_}, "IF the force sits on links with whole levels"),
    "sides": (always("V"), {F_}, "IF nothing neutral has spin 1/2. All worlds here have a neutral kind"),
    "hot": (N, set(), "IF there was a small room that ended everywhere at once"),
    "tilt": (N, set(), "IF the first growth was in such a room"),
    "spots": (N, {D_}, "IF size was the only clock. Its number 10^9 is measured, not given"),
    "ratio": (N, set(), "as spots"),
    "drift": (N, {S_}, "IF size changes by chance in small pieces, it grows. No end is named"),
    "awake": (N, set(), "IF each kind keeps its kind outside the hole. Names no kind"),
    "sharp": (P, {S_}, "at most 2N answers, for any N"),
    "fill": (P, {S_}, "the kinds cancel, what is left is warmth of the room over warmth of the heat"),
    "down": (P, {S_}, "compares rooms inside one world, by what they can hold"),
    "next": (P, {S_}, "growth that is open comes. No end is named"),
    "pace": (P, {F_}, "between 0 and 3 for whatever fills the room"),
    "J": (P, {F_, G_}, "all light kinds are in the price. The price itself is not derived"),
    "M": (P, {D_}, "the least length is the value of the price"),
    "7": (P, {D_}, "G = 1/(4 hbar eta), eta not derived"),
    "7b": (P, {D_}, "names no kind. Its error hangs on the electron's length"),
    "16": (P, {D_}, "uses the measured strength of gravity"),
    "9": (P, {F_}, "holds for each kind there is. A kind may be its own antimatter"),
    "13": (P, {F_}, "holds for each kind there is"),
    "S": (P, {F_}, "names charge, asks for none"),
    "X": (P, set(), "gives three directions of space. Needs one thing that faces some way: R0's kind"),
    "U": (P, set(), "two alike things and the rule. Gravity is enough (0i)"),
    "fill ": None,
    "both": (P, {D_}, "names a mass and light only as what the edge could learn from"),
    "pair": (P, {D_}, "Newton's law for any two masses"),
    "15": (P, set(), "the theorem is known for fields of any kind"),
    "T": (P, set(), "ripples of space do it in every world"),
    "inside": (P, set(), "names holes and no kind"),
    "18a": (P, set(), "names holes and no kind"),
    "18b": (P, set(), "names holes and no kind"),
    "5": (P, set(), "a flat cut in empty space"),
    "6": (P, set(), "a floor of energy"),
    "flow": (P, set(), "a flat side in empty space"),
    "reach": (P, set(), "the empty state, whatever fields there are"),
    "Z": (P, set(), "every place in the small"),
    "D": (P, set(), "speaks of empty space and leaves matter aside"),
    "G": (P, set(), "energy of any kind"),
    "P": (P, set(), "two sides of a cut"),
    "size": (P, set(), "edges"),
    "kept": (P, {S_}, "as long as the room lasts"),
    "shrink": (P, {S_}, "compares a larger and a smaller room"),
    "arrow": (P, set(), "light here is any signal"),
    "whole": (P, set(), "the word beginning"),
    "ends": (P, set(), "any finite room"),
    "1": (P, {S_}, "finitely many states, any number of them"),
    "relative": (P, set(), "any total"),
    "price": (P, set(), "price means order"),
    "first": (P, set(), "events"),
    "order": (P, set(), "strangers"),
    "pasts": (P, set(), "the start of a past"),
}
T.pop("fill ")
TOUCHY = re.compile(r"charge|electron|proton|neutrino|baryon|lepton|\bforce|famil|\bkinds?\b|spin|\blight\b|matter|\bmass|"
                    r"dark energy|size|strength|electric|\broom\b|gravity|Planck", re.I)
silent = [k for k in ROWS if k not in T]
flagged = [k for k in silent if TOUCHY.search(re.sub(r"\*", "", ROWS[k][1]))]
print("   rows that name nothing on a sheet, and need no reason:", " ".join(silent))
check("2. every row whose wording touches the sheet has a reason written beside it", not flagged, " ".join(flagged))
for k in silent:
    T[k] = (P, set(), "wording names no kind, force, dial or size")

# ---------------------------------------------------------------- the matrix
MARK = {x["name"]: {k: T[k][0](x) for k in ROWS} for x in WORLDS}
if "all" in sys.argv:
    for k in ROWS:
        print(f"   {k:9s} {' '.join(MARK[x['name']][k] for x in good)}  {', '.join(sorted(T[k][1])) or '-':22s} {T[k][2]}")
print("\nMarks for each world (K worked out and holds, F fails, P by proof, V empty, N not said, O open)")
for x in WORLDS:
    m = MARK[x["name"]]
    print(f"   {x['name']:24s}" + "  ".join(f"{c} {sum(v == c for v in m.values()):2d}" for c in "KFPVNO")
          + ("   fails: " + ", ".join(k for k, v in m.items() if v == "F") if "F" in m.values() else ""))
check("3. the audit is not blind: each broken world is caught by at least one row",
      all("F" in MARK[x["name"]].values() for x in broken))
want = {"B1": "balance", "B2": "even", "B3": "dark", "B4": "rel", "B5": "faint", "B6": "17", "B7": "hole"}
check("4. and by the row that is meant for it",
      all(MARK[x["name"]][want[x["name"][:2]]] == "F" for x in broken))
check("5. no row fails in ours, in a rival, or in ours changed", all("F" not in MARK[x["name"]].values() for x in good))
print("   pairs counted by 'even':", {k: v for k, v in seen["pairs"].items() if k[:2] in ("ou", "R1", "R2", "R3", "B2")})
tested = {k for k in ROWS if any(MARK[x["name"]][k] in "KF" for x in WORLDS)}
print(f"   rows that can be worked out on some sheet: {len(tested)}: {' '.join(k for k in ROWS if k in tested)}")
R0K = [k for k in ROWS if MARK[R0["name"]][k] == "K"]
print(f"   R0 passes {len(R0K)} rows by a test, {sum(v == 'P' for v in MARK[R0['name']].values())} by proof, and "
      f"{sum(v == 'V' for v in MARK[R0['name']].values())} are empty there")

# ---------------------------------------------------------------- narrow or choose
print("\nWhat the rows do on the four axes")
notices = {a: [k for k in ROWS if a in T[k][1]] for a in (F_, G_, D_, S_)}
for a, v in notices.items():
    print(f"   {a:9s} noticed by {len(v):2d}: {' '.join(v)}")
print(f"   noticed by none: {sum(not T[k][1] for k in ROWS)} rows")

LOG = math.log(1.220890e19 / 91.1876) / (2 * math.pi)
fam_ok = [n for n in range(1, 13) if 98.4 - LOG * (20 / 9 * n + 1 / 6) > 1]
hole_ok = [n for n in range(1, 400) if 28 + 30 * n <= (2 * M_HOLE) ** 2 / (2 * KAPPA)]
anom = all(t_balance(ours(n)) == t_even(ours(n)) == "K" for n in range(1, 13))
check("6. families: every number passes balance and even", anom)
print(f"   'hole' alone allows up to {max(hole_ok)}. If the window of (L) goes down to the Planck length: {fam_ok}")
check("7. families: no reading leaves one number", len(fam_ok) > 1, f"{fam_ok}")
alpha_least = LEAST ** 2 / (4 * math.pi)
check("8. strength of light: bounded from below only", alpha_least < 1e-20,
      f"above {alpha_least:.1e} by the reading with most teeth, 1/137 lies {math.log10(1 / 137.036 / alpha_least):.0f} powers of ten above")
print("   S: 'dark' asks for a finite one. The rows on edges hold up to an error of about sqrt(8 / R):")
for s in (1e2, 1e4, 1e14, 1e122, 1e200):
    r = math.sqrt(s / math.pi)
    print(f"      S = {s:.0e}: {min(1, math.sqrt(8 / r)):.0e}")
check("9. S: rows shut out small rooms by degrees, and no large one", math.sqrt(8 / math.sqrt(1e14 / math.pi)) < .01)
grid = [ours(n, "g", electric=E * a, electron=m, S=s) for n in (1, 2, 3, 6) for a in (.5, 1, 2) for m in (.5, 1, 2)
        for s in (1e14, 1e122, 1e200)]
check("10. the axes do not hang together: all 108 combinations pass",
      len(grid) == 108 and all(T[k][0](x) != "F" for x in grid for k in ROWS))

# ---------------------------------------------------------------- jitter
print("\nThe row that I suspected: jitter")


def bits(p):
    p = np.clip(p, 1e-15, 1 - 1e-15)
    return float(-(p * np.log(p) + (1 - p) * np.log(1 - p)).sum())


def weyl(size):
    """Openness and spread^2 across half a round room, one left-handed kind, plain cut. After Gemini, s4 turn 18."""
    s = v2 = 0.0
    for lam in range(1, size + 2):
        nu = np.arange(lam + .5, size + 1.6)
        m = len(nu)
        i = np.arange(m)
        x = np.zeros((2 * m, 2 * m))
        a = .5 * np.sqrt(1 - lam ** 2 / (nu[:-1] + .5) ** 2)
        for o in (0, m):
            x[o + i[:-1], o + i[1:]] = x[o + i[1:], o + i[:-1]] = a
        x[i, m + i] = x[m + i, i] = lam / (2 * (nu ** 2 - .25))
        e = np.concatenate([nu, -nu])
        val, u = np.linalg.eigh(x)
        u = u[:, val > 0]
        q = np.clip(np.linalg.eigvalsh(u[e < 0].T @ u[e < 0]), 1e-15, 1 - 1e-15)
        k = np.log((1 - q) / q)
        s += 2 * lam * bits(q)
        v2 += 2 * lam * float((q * (1 - q) * k ** 2).sum())
    return s, v2


def scalar(size):
    s = v2 = 0.0
    for l in range(size + 1):
        n = np.arange(l, size + 1.)
        i = np.arange(len(n) - 1)
        x = np.zeros((len(n), len(n)))
        x[i, i + 1] = x[i + 1, i] = .5 * np.sqrt((n[:-1] + l + 2) * (n[:-1] - l + 1) / ((n[:-1] + 1) * (n[:-1] + 2)))
        val, u = np.linalg.eigh(x)
        u = u[:, val > 1e-12]
        if not u.shape[1]:
            continue
        c = np.linalg.cholesky(u.T @ (u / (2 * (n + 1))[:, None]))
        q = np.maximum(np.sqrt(np.maximum(np.linalg.eigvalsh(c.T @ (u.T @ (u * ((n + 1) / 2)[:, None])) @ c), .25)), .5 + 1e-14)
        o = q - .5
        k = np.log((q + .5) / (q - .5))
        s += (2 * l + 1) * float(((o + 1) * np.log(o + 1) - o * np.log(o)).sum())
        v2 += (2 * l + 1) * float((o * (o + 1) * k ** 2).sum())
    return s, v2


(ws, wv), (ss, sv) = weyl(48), scalar(48)
per_weyl = (ws - wv) / (sv - ss)
factor = lambda f, b: (f * wv + b * sv) / (f * ws + b * ss)
print(f"   plain cut: factor {wv / ws:.2f} for spin 1/2, {sv / ss:.2f} for spin 0. One needs {per_weyl:.2f} of spin 0 for each left-handed kind")
known = {"ours, 48 and 4": (48, 4), "ours, each field of a force as two of spin 0": (48, 28), "R0": (1, 2),
         "R3, as before": (16, 90)}
for k, (f, b) in known.items():
    print(f"      {k}: factor {factor(f, b):.2f}")
check("11. with that cut the known light kinds do not give one, and neither do the rivals",
      all(abs(factor(*v) - 1) > .02 for v in known.values()))
check("12. so jitter asks for something on the short waves that no sheet names, ours included",
      MARK["ours"]["jitter"] == "O")
mixes = [(f, b) for f in range(1, 201) for b in range(1, 801) if abs(factor(f, b) - 1) < 2e-3]
check("13. even with one cut and a sharp demand many mixtures pass", len(mixes) > 10, f"{len(mixes)} with up to 200 of spin 1/2")

print("   A second cut, NOT written first (de Boer and others, arXiv:1807.07357, abstract): the factor is c/a.")
CA = {"spin 0": (1 / 360, 3 / 360), "left-handed": (11 / 720, 18 / 720), "force field": (62 / 360, 36 / 360)}


def c_over_a(s0, w, v):
    n = (s0, w, v)
    return sum(k * x[1] for k, x in zip(n, CA.values())) / sum(k * x[0] for k, x in zip(n, CA.values()))


for k, v in {"ours, 45": (4, 45, 12), "ours, 48": (4, 48, 12), "R1": (0, 9, 4), "R2": (0, 19, 11), "R3": (0, 17, 45)}.items():
    print(f"      {k}: {c_over_a(*v):.3f}")
ties = {n: [s for s in range(0, 400) if abs(c_over_a(s, 16 * n, 12) - 1) < 1e-12] for n in range(1, 8)}
print("      factor one with our three forces: families -> number of kinds with spin 0:", ties)
check("14. with that cut the row ties the number of spin 0 to the families, but five counts of families can be met",
      [n for n, s in ties.items() if s] == [1, 2, 3, 4, 5] and all(s != [4] for s in ties.values()))
check("15. no world here has factor one with this cut either",
      all(abs(c_over_a(*v) - 1) > .02 for v in [(4, 45, 12), (4, 48, 12), (0, 9, 4), (0, 19, 11), (0, 17, 45)]))

# ---------------------------------------------------------------- how many worlds
print("\nHow many worlds can be told apart, for one S?")
S0 = 2.3e122
upper = 2 * S0 / math.log(10)
print(f"   at most e^(2S) = 10^({upper:.1e}), by row 'sharp': 2N answers, N = S / ln 2")
sharp_alpha = 1.5e-10 / 137.036
lower = (1 / 100 - 1 / 200) / (6 * sharp_alpha)
print(f"   at least {lower:.0e}, by the strength of light alone, between 1/200 and 1/100, as sharp as it is measured now")
check("16. the lower end is far above one", lower > 1e6)

# ---------------------------------------------------------------- the largest room
print("\nThe largest room, seen from within")
print("   'down': at a late moment a room with n less to hold is found with chance e^-n at most, IF all ways of the")
print("   whole are alike by then. Our room still has order (light, memory, stars). So the IF is not met here and now.")
print("   And the list of rooms is part of the rule. The row chooses from that list. It does not write it.")

print("\nRead by the text written first:")
print("  Outcome 2: no row leaves one value on any of the four axes, and no rival has an F.")
print("  This speaks of the rows. It does not show that such worlds exist.")
print(f"\n{COUNT - len(FAILED)}/{COUNT} pass")
sys.exit(1 if FAILED else 0)
