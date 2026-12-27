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


print("The 2x2 room")
s3, d3 = room(3)
s4, d4 = room(4)
print("  levels to 3:", s3.round(3), d3.round(3), "\n  levels to 4:", s4.round(3), d4.round(3))
check("n = 3 with levels to 3 is off by more than 5 % on both sides", s3[2] / s4[2] > 1.05 and d3[2] / d4[2] > 1.05)
full = room(3, q=[1, 1, -1, -1])[0]
print("  pinned on the whole column:", full.round(3))
check("the pair of Turn 6 is not the worst pinned case", np.all(full < s3 - .05))
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
