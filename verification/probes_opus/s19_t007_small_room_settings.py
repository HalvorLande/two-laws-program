"""Sprint 19, Turn 7 (Opus). Audit of the 2x2 room of Turn 6.

Runs Gemini's own function at other settings.
"""
import itertools
import math
from pathlib import Path
import numpy as np

done = []


def check(label, ok, note=""):
    print("PASS" if ok else "FAIL", label, note, flush=True)
    done.append(bool(ok))


text = (Path(__file__).parents[1] / "probes_b" / "s19_t006_audit_and_bridges.py").read_text(encoding="utf8")
head = "from __future__ import annotations\n"
part = lambda a, b: text[text.index(a):text.index(b)]


def room(top, mass=.3, hop=.8, g2=.6, q=None):
    src = part("def build_2x2_held_comparison", "e_static, e_dyn = build_2x2")
    src = src.replace("diag += 0.3 *", f"diag += {mass} *")
    if q is not None:
        src = src.replace("np.array([1, 1, 0, 0], dtype=int)", f"np.array({q}, dtype=int) + odd")
    ns = dict(np=np, itertools=itertools, math=math)
    exec(head + src, ns)
    s, d = ns["build_2x2_held_comparison"](top=top, g2=g2, face=.8, hop_t=hop)
    return np.array(s), np.array(d)


print("The 2x2 room, other masses, hops and couplings")
runs = [room(3, mass=a, hop=b, g2=c) for a, b, c in ((0., .1, .6), (-1., .1, .6), (-1., .8, .6), (-1., .1, 2.))]
for s, d in runs:
    print('  pinned', s.round(3), ' moving', d.round(3))
check("moving matter costs more than the pinned pair at four further settings", all(np.all(d > s) for s, d in runs))

print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
