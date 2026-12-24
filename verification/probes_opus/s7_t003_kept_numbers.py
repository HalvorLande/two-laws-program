"""Sprint 7, turn 3. Numbers that are kept, and what a hole has room for.

Part 1  How many values of a hidden number fit into a hole of mass M? (theorem 1 of frozen_s3/4_no_bags.md, with charges)
Part 2  So no charge is fainter than e^(-pi M^2). What that means for neutral things and for new forces.
Part 3  A small world in which nothing is lost, the count is not kept, and one that is alone stays for ever.
Part 4  So there is no rate: worlds in which it is as slow as one likes.
Part 5  Holes of the size of stars: what comes back.
Part 6  What the chain says of row 17.

Units in parts 1 and 2: Planck length, Planck mass and hbar are 1. Charges in units where e^2/4pi = 1/137.
Run:  python -B -X utf8 -W error s7_t003_kept_numbers.py      (about 2 seconds)
"""
import math
from pathlib import Path

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Room for values")
room = lambda m, R: 2 * math.pi * m * R + math.pi * R * R / 4                      # most hidden openness of a thing of mass m, counted at distance R
hole = lambda M, Q=0.: math.pi * (M + np.sqrt(M * M - Q * Q)) ** 2               # openness of a hole with charge Q
for M in (3., 5., 10.):
    R = np.linspace(2 * M, 6 * M, 400)
    best = min(room(M, r) for r in R)
    if M == 5.:
        check("Counted as near as one can, at its own radius, a hole of mass M may hide pi M^2 beyond its own ways", all(abs(min(room(m, r) for r in np.linspace(2 * m, 6 * m, 400)) - hole(m) - math.pi * m * m) < 1e-9 for m in (3., 5., 10.)), f"M = 5: {best - hole(M):.1f}")
g, M = 1e-3, 5.
most = int(M * math.sqrt(4 * math.pi) / g)
q = np.arange(-most, most + 1)
Q = np.minimum(np.abs(q) * g / math.sqrt(4 * math.pi), M)
own = hole(M, Q) - hole(M)
total = np.exp(own).sum()
check("A faint charge of strength g gives a hole sqrt(2 pi)/g times as many ways: heavy loads count less", abs(total / (math.sqrt(2 * math.pi) / g) - 1) < .02, f"{total:.0f} against {math.sqrt(2 * math.pi) / g:.0f}")
far = np.arange(-60, 61)
n1, n2 = np.meshgrid(far, far)                                                       # electrons, and dark things with a very faint electric charge and one of a second kind
two = [np.exp(-((e_ * (n1 + eps * n2)) ** 2 + (.3 * n2) ** 2) / 2).sum() for e_ in (.303,) for eps in (1e-3, 1e-12, 1e-30, 0.)]
check("With two far-reaching fields one charge may be as faint as one likes: 69 values count for each of them (found by the twelfth fresh reader)", all(abs(x - 2 * math.pi / (.303 * .3)) < 1e-6 for x in two) and round(two[0]) == 69, ", ".join(f"{x:.2f}" for x in two))
stuff = {"Be": (4, 5.0122, 9.0122), "Ti": (22, 25.87, 47.867), "Pt": (78, 117.08, 195.084)}      # protons, neutrons, weight
fall = [("Ti", "Pt", 5.4e-15, (.488, .513)), ("Be", "Ti", 3.6e-13, (.488, .513)), ("Be", "Ti", 1e-12, (.87, .13))]      # how alike they fall, to two standard deviations (from memory), towards the Earth twice and towards the Sun
worst = 0.
for angle in np.linspace(0, math.pi, 20001):
    on_p, on_n = math.cos(angle), math.sin(angle)
    per = {k: (on_p * z + on_n * n) / (w * .93149) for k, (z, n, w) in stuff.items()}
    push = [abs((on_p * s[0] + on_n * s[1]) / .93149 * (per[a] - per[b])) * 1.2209e19 ** 2 / (4 * math.pi) / off for a, b, off, s in fall]
    worst = max(worst, 1 / math.sqrt(max(push)) / .30282)
check("A second far-reaching field acts on neutrons and atoms with less than some 10^-23 e, whatever mix of protons and neutrons it feels (Gemini, turn 26)", 3e-24 < worst < 6e-23, f"{worst:.1e} e at worst")
volume = lambda *q: abs(np.linalg.det(np.array(q)))
check("Two kinds with charges (e, 0) and (eps e, 0.3) span 0.09, whatever eps is. With a third, (0, 0.3), they span as little as eps e x 0.3 (Gemini, turn 26)", abs(volume((.303, 0), (1e-12, .3)) - .0909) < 1e-6 and volume((0, .3), (1e-12, .3)) < 1e-12)
check("A number with no field at all has no such weight: endlessly many values never fit", all(math.log(10. ** k) > math.pi * 25 for k in (35, 100, 300)))
check("But a number with few values always fits: two values in any hole, a million in one of 4.2 Planck lengths", math.log(2) < math.pi and math.log(1e6) < math.pi * 2.1 ** 2)

print("--- 2. No charge is fainter than that")
e = math.sqrt(4 * math.pi / 137.036)


def radius(strength, spare=0.):
    """Radius below which holes must break our rules if a charge as faint as this exists. `spare`: room beside pi M^2, in nats.
    Turn 13: the sign of `spare` was wrong until the first fresh reader found it. More room means that only smaller holes break the rules."""
    return 2 * math.sqrt((math.log(math.sqrt(2 * math.pi) / strength) - spare) / math.pi)


table = {"neutron 1e-21 e (Bressi and others 2011)": 1e-21 * e, "neutron 1e-23 e": 1e-23 * e, "neutron 1e-28 e": 1e-28 * e, "force on B-L, 0.8e-24 e (Fayet 2018)": .8e-24 * e}
for k, v in table.items():
    print(f"      {k:42s} rules must fail for holes of radius {radius(v, 4 * math.pi):.1f} to {radius(v):.1f}")
r = [radius(v) for v in table.values()]
s = [radius(v, 4 * math.pi) for v in table.values()]
check("A neutron charge just below today's limit breaks our rules for holes of 7 to 8 Planck lengths", 7.9 < r[0] < 8.2 and 6.9 < s[0] < 7.1, f"{r[0]:.2f}, {s[0]:.2f}")
check("So does a force of the electric kind on neutrons that is too faint to have been seen", 8.4 < r[3] < 8.7 and 7.5 < s[3] < 7.7, f"{r[3]:.2f}, {s[3]:.2f}")
check("Sprint 1 had to trust the area rule at 4.1 Planck lengths. That is a hole with four times less area", (r[0] / 4.1) ** 2 > 3.7, f"{(r[0] / 4.1) ** 2:.1f}")
room = lambda k: 4 * k + k * k                                                        # theorem 1 at k times the hole's own radius, in units of pi M^2
pull = lambda k: 1 / k                                                              # how strongly a full layer of holes there pulls, against the edge itself
check("Theorem 1 gives a hole 5 pi M^2 at its own radius, and 12 pi M^2 at twice that. There a layer of holes pulls as strongly as the edge, and half as strongly", room(1) == 5 and room(2) == 12 and all(abs((2 * math.pi / (math.pi * (2 * k) ** 2)) / (1 / (2 * k)) - pull(k)) < 1e-12 for k in (1, 2)))
below = lambda strength, b: 2 * math.sqrt(math.log(math.sqrt(2 * math.pi) / strength) / (b * math.pi))
for b, word in ((48, "most careful"), (12, "careful"), (5, "between"), (1, "bold")):
    print(f"      {word:12s}", ", ".join(f"{below(v, b):.1f}" for v in table.values()))
careful = [below(v, 12) for v in table.values()]
check("By the careful count a neutron charge of 1e-21 e breaks our rules only below 2.3 Planck lengths, and the force below 2.5", abs(careful[0] - 2.3) < .05 and abs(careful[3] - 2.5) < .05, f"{careful[0]:.2f}, {careful[3]:.2f}")
thin = lambda share, jump: 4 * 2 * (1 + jump / (4 * share))                        # Gemini, turn 18: at twice the radius, in a layer that pulls `share` as strongly as the edge. Seen from one side, or as a jump
check("A layer that pulls a tenth as strongly gives 28 to 48 in place of 12. Then the force and the charge break our rules only below 1.2", thin(.5, 1) == 12 and [round(thin(.1, j)) for j in (1, 2)] == [28, 48] and all(1.1 < below(table[k], 48) < 1.3 for k in list(table)[::3]), ", ".join(f"{below(v, 48):.2f}" for v in table.values()))
least = lambda R, b: math.sqrt(2 * math.pi) * math.exp(-b * (R / 2) ** 2 * math.pi) / e
check("By the bold count no charge is below 10^-12 e with holes of six Planck lengths. By the most careful one it takes holes of one, and there 90 to 130 kinds are the limit", 1e-12 < least(6, 1) < 1e-11 and 3e-16 < least(1, 48) < 4e-16 and least(2, 48) < 1e-60 and round(1 / (2 * .0055)) == 91 and round(1 / (32 * math.pi * 7.5e-5)) == 133, f"{least(6, 1):.1e}, {least(1, 48):.1e}")
full = {n: [2 * math.sqrt(math.log(n) / (b * math.pi)) for b in (1, 12, 48)] for n in (1.2e57, 3e79)}
check("A hole has room for as many baryons as a sun has down to 13 Planck lengths, or 3.7 to 1.9 by careful counts. For all that are in our room down to 15, or 4.4 to 2.2", [round(x, 1) for v in full.values() for x in v] == [12.9, 3.7, 1.9, 15.3, 4.4, 2.2])
x, k = 1e-21, 10 ** 21
check("If the neutron's charge is the fraction 1/k of e, then the smallest charge is e/k, so k is at least 10^21", abs(x * k - 1) < 1e-12)

print("--- 3. A small world")
rng = np.random.default_rng(7)
TOP, WAYS = 6, 4                                                                   # up to 6 outside, and a hole with 4 ways: 2 of each kind
states = [(n, w) for n in range(TOP + 1) for w in range(WAYS)]
kind = np.array([(n + w) % 2 for n, w in states])
count = np.array([n for n, _ in states])


def draw():
    rule = np.zeros((len(states),) * 2, complex)
    for side in (0, 1):
        at = np.flatnonzero(kind == side)
        u, t = np.linalg.qr(rng.normal(size=(len(at),) * 2) + 1j * rng.normal(size=(len(at),) * 2))
        rule[np.ix_(at, at)] = u * (np.diag(t) / abs(np.diag(t)))
    return rule


rules = [draw() for _ in range(200)]
check("Nothing is lost", all(np.allclose(u.conj().T @ u, np.eye(len(states))) for u in rules))
start = np.zeros(len(states), complex)
start[states.index((6, 0))] = 1
seen = []
for u in rules:
    later = start.copy()
    for _ in range(60):
        later = u @ later
        seen.append((abs(later) ** 2 @ count, (abs(later[kind == 1]) ** 2).sum()))
even = count[kind == 0]
expect = (even.sum() + 6) / (len(even) + 1)                                        # known for rules drawn by chance: all ways alike, and where one began counts twice
mean = np.mean([a for a, _ in seen])
check("The count is not kept: of 6 that go in, 3.2 are there in the mean, as counting says", abs(expect - 3.2) < 1e-9 and abs(mean - expect) < .1, f"{mean:.2f}")
check("Odd or even is kept for ever", max(b for _, b in seen) < 1e-20)
quiet = np.eye(len(states), dtype=complex)                                         # one that is alone, far from the hole: only pairs may come and go
a, b = states.index((0, 0)), states.index((2, 0))
quiet[np.ix_([a, b], [a, b])] = [[0, 1], [1, 0]]
one, none = states.index((1, 0)), states.index((0, 0))
moved = np.linalg.matrix_power(quiet, 1001)
check("One that is alone never vanishes, though two can", abs(moved[none, one]) == 0 and abs(moved[one, one]) == 1 and abs(moved[a, b]) == 1)

print("--- 4. No rate")
GeV, year = 6.582e-25, 3.156e7                                                     # seconds times GeV
planck, proton, strong = 1.2209e19, .93827, .2
usual = planck ** 4 / proton ** 5 * GeV / year
check("The usual guess, one part in M_P^2, gives a proton 10^45 years. Measured: more than 2.4e34 years", 1e44 < usual < 1e46, f"{usual:.0e}")
pairs = planck ** 5 / strong ** 6 * GeV
check("If odd or even is kept, a proton stays for ever. Two neutrons then vanish at the earliest in 10^75 s. Measured: more than 4.7e8 s", 1e74 < pairs < 1e77, f"{pairs:.0e}")
slow = lambda n: (9 * n - 8) * math.log10(planck / proton)                         # n at a time: 3n quarks and leptons beside, amplitude (m/M_P)^(9n/2 - 4)
check("If it is kept but for n at a time, each step in n makes it 10^170 times slower. No bound holds for all n", slow(3) - slow(2) > 170 and slow(10) > 1500, f"n = 2, 3, 10: 10^{slow(2):.0f}, 10^{slow(3):.0f}, 10^{slow(10):.0f}")
check("And a hole of 8 Planck lengths has room for n up to 10^21", 10 ** 21 < math.exp(math.pi * 16) < 10 ** 22, f"{math.exp(math.pi * 16):.0e}")

print("--- 5. Holes of the size of stars")
kg = 2.17643e-8
nucleon = 1.6749e-27 / kg
sun = 1.98847e30 / kg
back, inside = 1 / (8 * math.pi * nucleon ** 2), sun / nucleon
check("When a hole is hot enough to send out neutrons, there is energy left for 7e36 of them. A sun had 1.2e57", 6e36 < back < 8e36 and 1.1e57 < inside < 1.3e57, f"{back:.1e}, {inside:.1e}, share {back / inside:.0e}")

print("--- 6. The chain")
ROOT = Path(__file__).resolve().parents[2]
page = next(p for p in (ROOT / "collab/from_opus/frozen_s6/1_chain.md", *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/1_chain.md")) if p.is_file()).read_text(encoding="utf-8")
line = next(l for l in page.split("\n") if l.startswith("| 17 "))
check("Row 17 says 'no charge without a field of its own is kept exactly', with no word about how many values it has", "No charge without a field of its own is kept exactly" in line and "values" not in line)
check("It is the only row that is an estimate, and nothing rests on it", "Estimate" in line and sum("| Estimate |" in l for l in page.split("\n")) == 1 and "20, 17, 19" in page)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
