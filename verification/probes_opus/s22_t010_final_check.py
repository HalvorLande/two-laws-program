"""Sprint 22, turn 10 (Opus). Last check of S4_LEDGER_FINAL.md.

1. The ledger itself: every script it names exists, every number W is in the log, no code is missing.
2. Row D8 names one threshold for two different things in d = 4: a thing held by a fixed centre (Hardy, 1/2), and things held by their own
   pull. The second has a critical number of its own. Here it is.
3. Row K8, by direct motion of the packet, without the proof.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t010_final_check.py
"""
import re
from math import pi
from pathlib import Path

import numpy as np

root = Path(__file__).resolve().parents[2]
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


print("--- 1. The ledger ---")
text = (root/"collab/sprint22/S4_LEDGER_FINAL.md").read_text(encoding="utf-8")
log = (root/"collab/SPRINT22_WITHDRAWN.md").read_text(encoding="utf-8")
have = {p.stem for p in (root/"verification").glob("probes_*/s22_*.py")}
named = set(re.findall(r"s22_t\d+_\w+", text))
check("every script named in the ledger exists", named <= have, f"{len(named)} names")
logged = {int(x) for x in re.findall(r"^\| W(\d+) \|", log, re.M)}
used = {int(x) for x in re.findall(r"\bW(\d+)\b", text)}
check("every W in the ledger is in the log, and the log has no gaps", used <= logged and logged == set(range(1, max(logged)+1)), f"W1 to W{max(logged)}")
codes = {c: sorted({int(x) for x in re.findall(r"\| \*\*"+c+r"(\d+)\*\*", text)}) for c in "PDKIO"}
check("no code is missing", all(v == list(range(1, len(v)+1)) for v in codes.values()), str({c: len(v) for c, v in codes.items()}))
cited = {c+n for c, n in re.findall(r"`([PDKO])(\d+)", text)}
check("every code that is referred to is defined", all(int(c[1:]) in codes[c[0]] for c in cited), f"{len(cited)} codes referred to")

print("--- 2. Four dimensions, held by its own pull ---")


def critical(shells, size=24.):     # -psi''/2 - A (k * psi^2) psi = -psi/2 in d = 4, with k = 1/r^2, A = 1. The norm is the critical A N (m = 1)
    d, h = 4, size/shells
    r, edge = (np.arange(shells)+.5)*h, np.arange(shells+1)*h
    S = 2*pi**2
    V = S*(edge[1:]**d-edge[:-1]**d)/d
    a = S*edge**(d-1)/h
    L = np.diag(a[:-1]+a[1:])-np.diag(a[1:-1], 1)-np.diag(a[1:-1], -1)
    L[-1, -1] = a[-2]+2*a[-1]
    k = 1/np.maximum(r[:, None], r[None])**2                      # pull of a shell: 1/r^2 outside, constant inside
    M = np.linalg.inv(.5*L+.5*np.diag(V))
    psi = np.exp(-r**2/4)
    for _ in range(400):
        phi = k@(V*psi**2)
        s = (psi@(.5*L@psi)+.5*(V*psi**2).sum())/(V*phi*psi**2).sum()
        new = s**1.5*(M@(V*phi*psi))
        done = np.abs(new-psi).max() < 1e-12*np.abs(psi).max()
        psi = new
        if done:
            break
    T, W = .5*psi@L@psi, .5*(V*psi**2)@(k@(V*psi**2))
    return V@psi**2, T/W, psi, V, L, k, r


(n1, _, *_), (n2, ratio, psi, V, L, k, r) = critical(300), critical(600)
best = n2+(n2-n1)/3
check("in d = 4 the state at rest has energy zero: motion and pull balance", abs(ratio-1) < 5e-3, f"T/|W| = {ratio:.4f}")
rng = np.random.default_rng(2210)
low = np.inf
for _ in range(400):                # no other shape does it with fewer things: E < 0 needs A N > (T/N) / (|W|/N^2)
    c = rng.random(3)
    f = sum(x*np.exp(-(r/w)**p) for x, w, p in zip(c, np.exp(rng.uniform(-.5, 1.8, 3)), rng.uniform(.8, 3, 3)))
    N = V@f**2
    low = min(low, (.5*f@L@f/N)/(.5*(V*f**2)@(k@(V*f**2))/N**2))
check("so gravity alone gives spreading below a critical number and falling above it, and that number is above the bound m A N = 1 from Hardy",
      1 < best < low*1.01, f"critical m A N = {best:.3f} (nets of 300 and 600: {n1:.3f}, {n2:.3f}); least of 400 other shapes {low:.3f}. "
      "Hardy's 1/2 belongs to a fixed centre with -alpha/r^2")

print("--- 3. A pointer that turns freely ---")
worst = np.inf
for d in (3, 4, 5):
    for Lmax in (8, 32, 64):
        l = np.arange(Lmax+1)
        c = np.sqrt((l[1:]*(l[1:]+d-3))/((2*l[1:]+d-2)*(2*l[1:]+d-4.)))   # <l-1| cos |l> for round states about the way
        w, v = np.linalg.eigh(np.diag(c, 1)+np.diag(c, -1))
        top = v[:, -1]
        for alpha in (.1, .5, 1., pi/2):
            t = 2*alpha/(2*Lmax+d-3)                              # I = 1
            for x in (.5, 1.):
                now = np.exp(-1j*t*x*l*(l+d-2)/2)*top
                mean = 2*(c*(now[:-1].conj()*now[1:]).real).sum()
                worst = min(worst, mean/w[-1]-np.cos(alpha*x))
check("the mean direction keeps at least cos(alpha) of its first value up to t = 2 I alpha / (2L + d - 3)", worst > -1e-12,
      f"72 cases in d = 3, 4, 5; least margin {worst:.1e}")
print(f"\nALL {len(checks)} CHECKS PASS")
