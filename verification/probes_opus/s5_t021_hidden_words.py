"""Sprint 5, turn 21. Hidden words: what must someone be able to do for the chain to hold, and which clause gives it?

Part 1  "Today depends on yesterday" comes from 0h.
Part 2  Tries: a room without loss must hold all answers, also the forgotten ones (Agda S5_Beginning: never-smaller). So odds are never sharper than about 1/root(room).
Part 3  The words: every page of proof is searched for things that someone does, and each such word has a clause that gives it.

Run:  python -B -X utf8 -W error s5_t021_hidden_words.py [seed]
"""
import re
import sys

import numpy as np
from scipy.stats import binom

from s3_pages import ROOT, SPRINT1, SPRINT2, SPRINT3, first

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Yesterday and today")
D = 6


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def told(steps):
    """The most that any trace now can say about which of the D clear states there was at the start: best guess, all being alike before."""
    states = [np.outer(row, row.conj()) for row in np.eye(D, dtype=complex)]
    for step in steps:
        states = [step(s) for s in states]
    return max(sum(np.trace(s @ np.outer(v, v.conj())).real for s, v in zip(states, B.T)) / D for B in guesses(states))


def guesses(states):
    """Some good ways to ask: the frame in which the states now are clear, and a few others."""
    w, V = np.linalg.eigh(sum((i + 1) * s for i, s in enumerate(states)))
    return [V] + [turn(D) for _ in range(20)]


keep = lambda U: lambda s: U @ s @ U.conj().T
v0 = turn(D)[:, 0]
constant = lambda s: np.trace(s) * np.outer(v0, v0.conj())
lossless = [keep(turn(D)) for _ in range(5)]
check("Steps that lose nothing: the start can be told for sure", told(lossless) > 1 - 1e-9, f"{told(lossless):.3f}")
broken = [told(lossless[:i] + [constant] + lossless[i:]) for i in range(5)]
check("A step that does not depend on yesterday, just one among them: nothing now tells of what was before it. All traces are at chance", max(abs(b - 1 / D) for b in broken) < 1e-9, f"{broken[0]:.3f}, chance {1 / D:.3f}")

print("--- 2. How often one can try")
used = []
for p in (.5, .3, .1):
    N = 4000
    k = np.arange(N + 1)
    size = binom.logpmf(k, N, p)
    # ways that together have odds 1/2 or more: the most likely sequences first
    per = k * np.log2(p) + (N - k) * np.log2(1 - p)
    order = np.argsort(-per)
    total = np.cumsum(np.exp(size[order]))
    last = order[np.searchsorted(total, .5)]
    used.append(-per[last] / N)
entropy = [-(p * np.log2(p) + (1 - p) * np.log2(1 - p)) for p in (.5, .3, .1)]
check("For answers with other odds each try takes as many bits as the answer is open", np.allclose(used, entropy, atol=.01), ", ".join(f"{u:.3f}" for u in used))


def sharp(N, sure=.75):
    """The smallest d for which N tries tell 1/2 + d from 1/2 - d with odds `sure`."""
    lo, hi = 0., .5
    for _ in range(50):
        d = (lo + hi) / 2
        good = binom.sf(N // 2, N, .5 + d) + .5 * binom.pmf(N // 2, N, .5 + d)
        lo, hi = (lo, d) if good > sure else (d, hi)
    return hi


tries = [2 ** j for j in range(6, 19, 2)]
ds = [sharp(N) for N in tries]
slope = np.polyfit(np.log2(tries), np.log2(ds), 1)[0]
factor = ds[-1] * tries[-1] ** .5
check("To tell odds of 1/2 + d from 1/2 - d takes about 1/d^2 tries", abs(slope + .5) < .01, f"slope {slope:.3f}, d = {factor:.2f} / root(tries)")
R = 1.0                                                                        # radius of the room in Planck lengths: tries = pi R^2 / ln 2
number = factor / (np.pi / np.log(2)) ** .5
check("So in a room of radius R odds are never sharper than about 1/6 of (Planck length) / R", .1 < number < .25, f"{number:.2f} / R; for our last room, R = 8 x 10^60: {number / 8.2e60:.0e}")
b = np.log2(tries)
check("The account is not what binds: to count N tries takes log N bits, and with these the account would be good to about 1/N", all(1 / N < d for N, d in zip(tries[2:], ds[2:])))

print("--- 3. The words")
FOLDERS = {"s1": SPRINT1, "s2": SPRINT2, "s3": SPRINT3, "s4": first("collab/from_opus/frozen_s4", "docs/toe_sprint4_2026_12/frozen_s4")}
page = (first("collab/from_opus/frozen_s5", "docs/toe_sprint5_2026_12/frozen_s5") / "older/words_turn21.md").read_text(encoding="utf-8")
WORDS = {"bet": r"\b(bets?|betting|beaten|get rich|gets rich|win without)\b", "try": r"\b(tries|many times|how often)\b", "coin": r"\b(coins?|throw)\b", "clock": r"\bclocks?\b", "compare": r"\bcompar(e|es|ed|ing)\b",
         "record": r"\b(record|records|recorded|remembers?|notes?)\b", "message": r"\b(message|messages|sends?|sent)\b", "yesterday": r"\b(yesterday|the state before|depends on)\b", "patient": r"\b(patient|skilled)\b", "prepare": r"\bprepar(e|es|ed|ation)\b"}
hits = {w: [] for w in WORDS}
pages = 0
for key, folder in FOLDERS.items():
    for f in sorted(folder.glob("[0-9]*_*.md")):
        pages += 1
        text = f.read_text(encoding="utf-8").split("## References")[0]
        for w, pattern in WORDS.items():
            k = len(re.findall(pattern, text, re.I))
            if k:
                hits[w].append((f"{key}/{f.name.split('_')[0]}", k))
for w, h in hits.items():
    print(f"       {w:10s} {sum(k for _, k in h):3d} times on {len(h):2d} pages: " + ", ".join(p for p, _ in h))
listed = re.findall(r"^\| \*(\w+)\* \|", page, re.M)
check("Every word that was found has a line on the page that says which clause gives it", pages > 35 and set(listed) == {w for w, h in hits.items() if h}, f"{pages} pages, {len(listed)} words" + ("" if set(listed) == {w for w, h in hits.items() if h} else f"; missing {sorted({w for w, h in hits.items() if h} ^ set(listed))}"))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
