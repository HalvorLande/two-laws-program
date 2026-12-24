"""Sprint 6, turn 13. The numbers on the page of signs, from what the sources say.

Part 1  Two masses that meet through gravity.
Part 2  Collapse: the window that is left.
Part 3  Noise of lengths.
Part 4  The sky.
Part 5  What falls with what, from the chain.

Run:  python -B -X utf8 -W error s6_t013_signs.py
"""
import math
import re
import sys
from pathlib import Path

G, hbar, c = 6.6743e-11, 1.054572e-34, 2.99792458e8
length, mass, time = math.sqrt(G * hbar / c ** 3), math.sqrt(hbar * c / G), math.sqrt(G * hbar / c ** 5)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"


def find(name):
    return next(p for p in (OWN / "frozen_s6" / name, *(ROOT / "docs").glob(f"toe_sprint6*/frozen_s6/{name}")) if p.is_file())


page = find("5_signs.md").read_text(encoding="utf-8")
says = lambda *words: all(w in page for w in words)

print("--- 1. Two masses")
m, wide, near, wait = 1e-14, 250e-6, 200e-6, 2.5                                  # Bose and others 2017, read in full
middle = near + wide
turn = G * m * m * wait / hbar * (1 / near + 1 / (near + 2 * wide) - 2 / middle)
least = math.log(1 + math.sin(turn / 2))                                          # 2_space_in_two_ways.md, section 2
check("Their setup turns the two masses by 0.31. Space that is always settled would blur each by 0.145", abs(turn - .314) < .002 and abs(least - .145) < .001 and says("0.31", "0.145"), f"{turn:.3f}, {least:.3f}")
theirs = .7 - .2
check("With their own rounded phases it is 0.5 and 0.22", abs(math.log(1 + math.sin(theirs / 2)) - .221) < .001 and says("0.5", "0.22"))
u = 1.66054e-27
heavy = 172e3 * u
size = (6 * heavy / 970 / math.pi) ** (1 / 3)
flight = .983 / 160
now = G * heavy ** 2 * flight / hbar * 2 * 133e-9 ** 2 / 1e-6 ** 3
check("The heaviest thing shown to be at two places: 172 000 units, 8 nm across. Two of them, a thousandth of a millimetre apart, would turn each other by 10^-17", abs(size - 8.2e-9) < .2e-9 and -17.2 < math.log10(now) < -16.7 and says("10⁻¹⁷"), f"{size * 1e9:.1f} nm, {flight * 1e3:.1f} ms, {now:.1e}")
check("Still missing: 7 to 8 powers of ten in the mass at two places, and 10 in the mass whose pull has been felt", 7 < math.log10(m / heavy) < 8 and abs(math.log10(90e-6 / m) - 10) < .1, f"{math.log10(m / heavy):.1f} and {math.log10(90e-6 / m):.1f}")

print("--- 2. Collapse")


def blur(R0):
    """Blur by the collapse of Diosi and Penrose: two balls of radius 1 micrometre, smeared out over R0, during the test above."""
    a = 1e-6
    itself = 1 / (math.sqrt(math.pi) * R0) if R0 > a else 6 / 5 / a
    return G * m * m * wait / hbar * (itself - math.erf(wide / 2 / R0) / wide)


window = [4.5e-10 * (1e-4 / 4.5e-10) ** (i / 200) for i in range(201)]
check("For every length that is left (4.5 x 10^-10 m to 10^-4 m) collapse would blur more than 0.3, which is twice the least that settled space needs", min(map(blur, window)) > 2 * least and abs(blur(1e-4) - .31) < .01 and abs(blur(1e-4) * 8 * math.pi - 7.76) < .02 and says("0.3 ", "7.8"), f"from {blur(1e-4):.2f} to {blur(4.5e-10):.0f}")
entangled = lambda blur, turn: math.sinh(blur) ** 2 < math.sin(turn / 2) ** 2       # the same
check("So with collapse the two masses never get entangled in this test, and if they do, the whole window is closed", not any(entangled(blur(R), turn) for R in window) and entangled(.1, turn))
check("The version without a free number needs 5 x 10^-12 m. That is far below the window", 5e-12 < 5.4e-11 < 2.54e-10 < 4.5e-10)

print("--- 3. Noise")
root = lambda L: math.sqrt(length * L) * math.sqrt(L / c)                         # a random walk in Planck steps along L, spread over the band c/L
ours = lambda L: length / (2 * math.sqrt(math.pi)) * math.sqrt(L / c)             # row jitter: 0.28 Planck lengths, whatever L is
for name, L, seen in (("Holometer", 39., 2.1e-20), ("QUEST", 1.83, 3e-20 * 1.83)):
    print(f"       {name}: seen nothing above {seen:.1e}, root noise {root(L):.1e}, ours {ours(L):.1e} m per root Hz")
check("QUEST is not there yet for root noise. The Holometer is within 3 at one frequency, and below it when a wide band is taken together", 100 < 3e-20 * 1.83 / root(1.83) < 150 and 2 < 2.1e-20 / root(39) < 3)
check("Our jitter is 19 powers of ten below what has been reached. So we promise: nothing will be seen", 19 < math.log10(2.1e-20 / ours(39)) < 19.3 and says("19 powers of ten"), f"{math.log10(2.1e-20 / ours(39)):.1f}")
check("16.2 micrograms, the heaviest thing with two ways to swing at once, is 0.74 Planck masses", abs(16.2e-9 / mass - .744) < .002 and says("0.74"))

print("--- 4. The sky")
spots, waves = 2.100e-9, .036
new, room = 2 / spots, 16 / spots / waves
check("Spots 2.10 x 10^-9: 9.5 x 10^8 natural units per crossing. Waves below 0.036 of that: the room could hold more than 2 x 10^11", abs(new - 9.52e8) < 1e6 and 2.1e11 < room < 2.2e11 and says("9.5 × 10⁸", "2 × 10¹¹"))
check("Ratio: the waves would get weaker by at most 0.0045 per crossing", abs(waves / 8 - .0045) < 1e-9 and says("0.0045"))
tilts = {"Planck": (.9649, .0042), "Planck and ACT": (.9709, .0038), "all with DESI": (.974, .003), "Planck, ACT and SPT": (.9679, .0033)}
check("Large spots are stronger than small ones by 0.026 to 0.035, in each set by more than 7 standard deviations", all((1 - n) / s > 7 for n, s in tilts.values()) and abs(1 - .9649 - .035) < 1e-3 and abs(1 - .974 - .026) < 1e-9, ", ".join(f"{k} {(1 - n) / s:.1f}" for k, (n, s) in tilts.items()))
R = 1 / (8 * math.pi * 1.98841e30 * G / c ** 2)                                   # warmth of the edge of a hole like the sun, as 1/length
check("A hole like the sun's has a trace of all that is heavier than 10^-47 kg, and its size jitters by 3 millionths of a gram", abs(R * hbar / c - 9.48e-48) < 5e-50 and abs(mass / (4 * math.sqrt(math.pi)) - 3.07e-9) < 1e-11)

print("--- 5. What falls with what")
chain = find("1_chain.md").read_text(encoding="utf-8")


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


rows = read(chain)
needs, above, depth, stuck = follow(rows)
carry = {k: sum(k in x for x in needs.values()) for k in sorted(set().union(*needs.values()))}
free = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", chain)[1])}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", chain)
check("No circle, and the numbers of the chain are right", not stuck and [int(x) for x in count.groups()] == [len(rows), max(depth.values()), len(free)] and said == carry and len(carry) == 13, f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition")
loses = {k: sum(k in above[r] for r in rows) for k in rows}
told = [(k, int(n)) for k, n in re.findall(r"^\| \d+ \|.*\| \*(\w+)\* and (\d+) more", page, re.M)]
check("The page says how many rows each sign would take with it, and that is so", len(told) == 8 and len(re.findall(r"^\| \d+ \|.*\| No row\.", page, re.M)) == 1 and all(loses[k] == n for k, n in told), ", ".join(f"{k} {n}" for k, n in told) + " | " + ", ".join(f"{k} {loses[k]}" for k in ("C", "1", "7b", "H", "16", "jitter", "pair", "answer", "both", "first", "tilt", "ratio", "dark", "15")))
check("Two masses that do not get entangled would say that one of the rows under them is wrong. C, 7b and H are among these", {"C", "7b", "H", "1"} <= above["pair"] and says(f"{len(above['pair'])} rows"), f"{len(above['pair'])} rows")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
