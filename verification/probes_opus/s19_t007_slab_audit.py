"""Sprint 19, Turn 7 (Opus). Audit of the slab of Turn 6.

Runs Gemini's own functions at other settings. Then the counts for the real charges.
"""
import contextlib
import io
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


print("The slab, regimes B and C")
src = part("# Minimal 2+1D domain-wall slab", "# Regime A: Target-ONLY")
srcB = part("# Regime B: Slab-uniform", "gauss_B_ok =")
srcC = part("# Regime C: Full 2+1D", "gauss_C_wall_ok =")


def slab(code, **swap):
    ns = dict(np=np, itertools=itertools, math=math)
    for old, new in swap.items():
        assert old.replace("__", " = ") in code
        code = code.replace(old.replace("__", " = "), new)
    with contextlib.redirect_stdout(io.StringIO()):
        exec(head + src + code, ns)
    return ns


B = slab(srcB, M_slab__2="M_slab = 4")
corr = {g: B["solve_regime_B"](g)[1] for g in (.05, .5, 2.5, 10.)}
print("  B, levels to 4: correlation of the walls", {g: round(c, 4) for g, c in corr.items()})
check("B: the walls are anti-correlated at strong coupling, also with more levels", corr[2.5] < -.1)
C = slab(srcC, M_c__1="M_c = 2")
rows = {g: C["solve_regime_C"](.5, g) for g in (.5, 12., 48.)}
for g, r in rows.items():
    print(f"  C, levels to 2, bulk g2 {g}: <E5^2> {r[0]:.4f}  <Et^2> {r[1]:.4f}  <Q_wall^2> {r[2]:.4f}")
check("C: the wall charge is squeezed only as far as the bulk flux is", all(r[2] <= 2 * r[0] + 1e-12 for r in rows.values()))
check("C: the squeeze is a power of the bulk coupling, not a wall that comes loose",
      8 < rows[12.][0] / rows[48.][0] < 24, f"(4 times the coupling: {rows[12.][0] / rows[48.][0]:.1f} times less)")

# Each wall of regime B alone, without field: H(k) = sin k X + (0.2 - cos k) Z on a long line.
k = 2 * np.pi * np.arange(4000) / 4000
X, Z = np.array([[0, 1.], [1, 0]]), np.diag([1., -1])
w = np.linalg.eigvalsh(np.sin(k)[:, None, None] * X + (.2 - np.cos(k))[:, None, None] * Z)
gap = w[:, 1].min() - w[:, 0].max()
check("B: a wall alone has a wide gap, so it is neither one-sided nor nearly free of a gap", gap > 1.5, f"(gap {gap:.3f})")

print("The real charges, one family, all written left-handed")
#        colours, weak states, 6Y, colour charges flipped
family = [(3, 2, 1, 1), (3, 1, -4, -1), (3, 1, 2, -1), (1, 2, -3, 1), (1, 1, 6, 1)]
A = np.array([(y, t, s * a, s * b) for c, w, y, s in family
              for a, b in (((1, 1), (-1, 1), (0, -2)) if c == 3 else ((0, 0),))
              for t in ((1, -1) if w == 2 else (0,))])
cube = lambda M: [int(np.prod(M[:, i], axis=1).sum())
                  for i in itertools.combinations_with_replacement(range(4), 3)]
check("15 particles, all 4 sums and all 20 cubes of (6Y, 2T3, two colour charges) vanish",
      len(A) == 15 and not A.sum(0).any() and len(cube(A)) == 20 and not any(cube(A)))
check("take away any one of the five members and a cube fails, so the test has teeth",
      all(any(cube(np.delete(A, np.flatnonzero(A[:, 0] == y), 0))) for _, _, y, _ in family))
flip = A.copy()
flip[A[:, 0] == 6] *= -1
hand = np.where(A[:, 0] == 6, -1, 1)
check("writing one member as its right-handed antiparticle changes the head count by hand, not the cubes",
      hand.sum() == 13 and not any(int((hand * np.prod(flip[:, i], axis=1)).sum())
                                   for i in itertools.combinations_with_replacement(range(4), 3)))
check("weak doublets in one family: four, an even number", sum(c for c, w, *_ in family if w == 2) == 4)
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
