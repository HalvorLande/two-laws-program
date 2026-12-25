"""Sprint 12, turn 1 (Opus). Where the 0.19 for a left-handed kind, and the 0.21 for the known kinds, came from (s11_t010, after s4 turn 18).

Half of a round room, waves cut at one energy. For each angular number the levels q come in pairs q, 1 - q.
If their count is odd, one of them must be 1/2. It has S = ln 2 and no spread at all.

Run:  python -B -X utf8 -W error s12_t001_where_021_came_from.py
"""
import re
import sys
from pathlib import Path

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


old = Path(__file__).with_name("s11_t010_79_row_audit.py").read_text(encoding="utf8")
code = old[old.index("def bits(p)"):old.index("(ws, wv), (ss, sv)")]
space = {"np": np}
exec(code, space)                                                                  # the old functions, untouched


def levels(size):
    """The same matrix as in weyl(size), but the levels are kept, for each angular number."""
    out = []
    for lam in range(1, size + 2):
        nu = np.arange(lam + .5, size + 1.6)
        m = len(nu)
        i = np.arange(m)
        x = np.zeros((2 * m, 2 * m))
        a = .5 * np.sqrt(1 - lam ** 2 / (nu[:-1] + .5) ** 2)
        for o in (0, m):
            x[o + i[:-1], o + i[1:]] = x[o + i[1:], o + i[:-1]] = a
        x[i, m + i] = x[m + i, i] = lam / (2 * (nu ** 2 - .25))
        en = np.concatenate([nu, -nu])
        val, u = np.linalg.eigh(x)
        u = u[:, val > 0]
        out.append((lam, m, np.sort(np.clip(np.linalg.eigvalsh(u[en < 0].T @ u[en < 0]), 1e-15, 1 - 1e-15))))
    return out


def total(pick, size, drop=False):
    S = C = 0.
    for lam, m, q in levels(size):
        if not pick(m):
            continue
        if drop and m % 2:
            q = np.delete(q, m // 2)
        k = np.log((1 - q) / q)
        S += 2 * lam * -(q * np.log(q) + (1 - q) * np.log(1 - q)).sum()
        C += 2 * lam * (q * (1 - q) * k ** 2).sum()
    return S, C


N = 48
S, C = total(lambda m: True, N)
s_old, c_old = space["weyl"](N)
check("I read the old computation rightly", abs(S / s_old - 1) < 1e-9 and abs(C / c_old - 1) < 1e-9, f"C/S = {C / S:.3f}")
lv = levels(N)
check("q and 1 - q come in pairs", max(abs(q + q[::-1] - 1).max() for _, _, q in lv) < 1e-9)
check("Whenever the count is odd, one level is 1/2. When it is even, none is near it", all(abs(q[m // 2] - .5) < 1e-9 for _, m, q in lv if m % 2) and min(abs(q - .5).min() for _, m, q in lv if not m % 2) > .4)
forced = sum(2 * lam * np.log(2) for lam, m, _ in lv if m % 2)
check("Those forced levels carry more than nine tenths of S, and nothing of C", .85 < forced / S < .97, f"{forced / S:.3f} of S")
even, odd = total(lambda m: m % 2 == 0, N), total(lambda m: m % 2 == 1, N)
rest = total(lambda m: True, N, drop=True)
print(f"      C/S: even counts only {even[1] / even[0]:.2f}, odd counts only {odd[1] / odd[0]:.2f}, all without the forced level {rest[1] / rest[0]:.2f}")
check("With even counts only, the same cut gives 3.6 to 3.8 and not 0.19", 3.5 < even[1] / even[0] < 3.9)
ss, sv = space["scalar"](N)
mix = lambda w: (48 * w[1] + 4 * sv) / (48 * w[0] + 4 * ss)
print(f"      48 left-handed and 4 of spin 0: {mix((S, C)):.2f} as printed in Sprint 11, {mix(rest):.2f} without the forced levels. Spin 0 alone {sv / ss:.2f}")
check("So 0.21 counts odd numbers. It says nothing on short waves near an edge", abs(mix((S, C)) - .21) < .006 and mix(rest) > 3)

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
