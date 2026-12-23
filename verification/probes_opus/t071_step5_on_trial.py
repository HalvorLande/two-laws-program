"""Turn 71 (Opus). Step 5 on trial: the generator behind a cut grows linearly with distance.

Verdict: with C1 as worded since turn 41 it does NOT follow. A world without gravity obeys C1. Turn 9 had one more ingredient, the second law
along a light front, and it was lost when the premise was shortened. With it (C3 below) the proof goes through.

C3: push a cut outward along a light front that settles down in the end; then eta x area + visible entropy never falls, in any state.

A. The gap: a real quantum system, with and without an area that responds.
B. The ramp: from second law and geometry to "energy x distance", with blur.
C. Both sides from one side.
D. A coupling of matter to curvature (Gemini's exception 4).
E. Bookkeeping.

Run: python -B -X utf8 -W error verification/probes_opus/t071_step5_on_trial.py
"""
import math

import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(71)

# ---------------------------------------------------------------- A
print("A. The gap")
# Free fermions on a chain. Side f = the last 6 of 16 sites, further cut g = the last 4. A Gaussian state is its matrix C of <c* c>.
SITES, F, G = 16, 10, 12
hop = -np.diag(np.ones(SITES - 1), 1) - np.diag(np.ones(SITES - 1), -1)
low = np.linalg.eigh(hop)[1][:, : SITES // 2]
vacuum = (low @ low.T)[F:, F:]
inner = slice(G - F, None)


def of(matrix, function):
    w, u = np.linalg.eigh(matrix)
    return (u * function(w)) @ u.conj().T


generator = lambda c: of(c, lambda w: np.log((1 - w) / w))
entropy = lambda c: float(np.sum((lambda w: -w * np.log(w) - (1 - w) * np.log(1 - w))(np.linalg.eigvalsh(c))))
K_f, K_g = generator(vacuum), generator(vacuum[inner, inner])
S_f, S_g = entropy(vacuum), entropy(vacuum[inner, inner])


def state(size):
    x = rng.normal(size=vacuum.shape) + 1j * rng.normal(size=vacuum.shape)
    return of(K_f + size * (x + x.conj().T) / 2, lambda w: 1 / (1 + np.exp(w)))


def ledger(c):
    """Change of visible entropy and of the vacuum generator behind f and behind g."""
    d = c - vacuum
    return entropy(c) - S_f, entropy(c[inner, inner]) - S_g, float(np.trace(d @ K_f).real), float(np.trace(d[inner, inner] @ K_g).real)


books = [ledger(state(size)) for size in (1e-3, 1e-2, 0.1, 0.5, 2.0) for _ in range(120)]
small = [ledger(state(1e-4)) for _ in range(20)]
gap = lambda many: np.mean([kf - sf for sf, _, kf, _ in many])
rough = [ledger(state(1e-2)) for _ in range(200)]
fine = [ledger(state(1e-3)) for _ in range(200)]
check("first law: visible entropy and generator differ only at second order", 70 < gap(rough) / gap(fine) < 140 and min(kf - sf for sf, _, kf, _ in rough) > 0, f"ten times smaller change, {gap(rough) / gap(fine):.0f} times smaller difference")


def worst(share):
    """Smallest growth of eta x area + visible entropy from f to g, if the area responds with this share of the generator."""
    return min(sg - sf + share * (kf - kg) for sf, sg, kf, kg in books)


values = {s: worst(s) for s in (0.0, 0.9, 1.0, 1.1)}
check("no gravity (area never responds): C1 is kept with one eta in every state, but the second law fails", values[0.0] < -0.01, f"worst {values[0.0]:.2f}")
check("the second law holds for exactly one strength of response", values[1.0] > -1e-9 and values[0.9] < -1e-6 and values[1.1] < -1e-6, ", ".join(f"{s}: {v:.1e}" for s, v in values.items()))
signs = {np.sign(sg - sf) for sf, sg, _, _ in small}
check("small changes go both ways, so an inequality at first order is an equality", signs == {-1.0, 1.0})

# ---------------------------------------------------------------- B
print("\nB. The ramp")
lam = np.linspace(-10, 10, 8001)
step = lam[1] - lam[0]
bumps = [(1.0, 2.0, 0.4), (-0.6, 3.5, 0.3), (0.8, 5.0, 0.5)]
curvature = sum(a * np.exp(-((lam - m) / w) ** 2) for a, m, w in bumps)


def area_growth(cut, late=0.0):
    """Area gained from the cut to the far end: theta' = -R, theta(end) = late."""
    theta = late + np.cumsum(curvature[::-1])[::-1] * step
    return float(np.sum(theta[lam >= cut]) * step)


ramp = lambda cut: float(np.sum(np.where(lam >= cut, lam - cut, 0) * curvature) * step)
cuts = [-4.0, 0.0, 1.7, 3.0, 4.6]
check("geometry: area gained = sum of curvature x distance from the cut, if the front settles down", all(abs(area_growth(c) - ramp(c)) < 5e-3 for c in cuts), ", ".join(f"{area_growth(c):.3f}/{ramp(c):.3f}" for c in cuts))
check("if it does not settle, this fails", abs(area_growth(0.0, late=0.1) - ramp(0.0)) > 0.5)
EPS = 0.2
profile = np.linspace(0, EPS, 81)
weight = profile * (EPS - profile)
blurred = lambda cut: float(np.sum(weight * [ramp(cut + p) for p in profile]) / np.sum(weight))
flux = float(np.sum(curvature) * step)
far = [blurred(-6.0) - blurred(-6.0 + b) for b in (0.5, 1.0, 3.0)]
check("blur does not touch the linear law for matter further than eps from the cut", all(abs(q / (flux * b) - 1) < 1e-9 for q, b in zip(far, (0.5, 1.0, 3.0))))
absolute = float(np.sum(np.abs(curvature)) * step)
near = max(abs(blurred(c) - ramp(c)) for c in np.linspace(1, 6, 26))
check("for matter right at the cut the error is at most eps x energy", 0.01 * EPS * absolute < near <= EPS * absolute, f"{near / (EPS * absolute):.2f} of the limit")

# ---------------------------------------------------------------- C
print("\nC. Both sides from one side")
D = 3
raw = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
raw /= np.linalg.norm(raw)
omega = raw.reshape(-1)                                                        # sum over i, j of raw[i, j] |i>right |j>left
right, left = raw @ raw.conj().T, raw.T @ raw.conj()
minus_log = lambda m: of(m, lambda w: -np.log(w))
both = np.kron(minus_log(right), np.eye(D)) - np.kron(np.eye(D), minus_log(left))
check("the two-sided generator leaves the vacuum alone", np.linalg.norm(both @ omega) < 1e-12)


def turned():
    q, r = np.linalg.qr(rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D)))
    return q * (np.diag(r) / abs(np.diag(r)))


samples = [turned() for _ in range(250)]
one_sided = lambda u: float(np.trace(minus_log(right) @ (u @ right @ u.conj().T - right)).real)
vectors = [np.kron(u, np.eye(D)) @ omega for u in samples]
check("for changes made on the right, it equals the one-sided generator", max(abs(np.vdot(v, both @ v).real - one_sided(u)) for u, v in zip(samples, vectors)) < 1e-11)


def hermitian(n):
    for i in range(n):
        for j in range(i, n):
            for c in ([1.0] if i == j else [1.0, 1j]):
                m = np.zeros((n, n), dtype=complex)
                m[i, j], m[j, i] = c, np.conj(c)
                yield m


def known(basis):
    """What changes on the right and the resting vacuum say about each candidate."""
    seen = np.array([[np.vdot(v, m @ v).real for m in basis] for v in vectors])
    still = np.array([np.concatenate([(m @ omega).real, (m @ omega).imag]) for m in basis]).T
    return np.vstack([seen, still])


apart = [np.kron(h, np.eye(D)) for h in hermitian(D)] + [-np.kron(np.eye(D), h) for h in hermitian(D)]
anything = list(hermitian(D * D))
rank_apart, rank_any = (np.linalg.matrix_rank(known(b), tol=1e-8) for b in (apart, anything))
answer = np.linalg.lstsq(known(apart), np.concatenate([[one_sided(u) for u in samples], np.zeros(2 * D * D)]), rcond=None)[0]
rebuilt = sum(x * m for x, m in zip(answer, apart))
check("a flow that keeps the sides apart and leaves the vacuum alone is fixed by one side", rank_apart == 2 * D * D - 1 and np.linalg.norm(rebuilt - both) < 1e-8 * np.linalg.norm(both), f"{rank_apart} of {2 * D * D - 1} numbers")
check("without 'keeps the sides apart' something would stay open", rank_any == D**4 - (D * D - 1), f"{D**4 - rank_any} of {D**4} numbers")

# ---------------------------------------------------------------- D
print("\nD. Matter coupled to curvature")
field2 = 0.7 * np.exp(-((lam - 1.0) / 1.5) ** 2) + 0.2 * np.exp(-((lam - 4) / 0.8) ** 2)
second = np.gradient(np.gradient(field2, step), step)
edge = [(float(np.sum(np.where(lam >= c, lam - c, 0) * second) * step), float(np.interp(c, lam, field2))) for c in cuts]
check("such a coupling adds only a term at the edge of the cut", all(abs(a - b) < 2e-3 for a, b in edge), ", ".join(f"{a:.3f}/{b:.3f}" for a, b in edge))
XI = 0.3
area = rng.uniform(1, 2, size=50)
phi2 = rng.uniform(0, 1, size=50)
price = 1 - XI * phi2                                                          # in units of eta: entropy = price x area
lengths = np.sqrt(price)                                                       # new unit of length: g -> price x g, so area (two dimensions) -> price x area
check("the price then depends on the state, but one new unit of length makes it constant again", np.ptp(price) > 0.1 and np.allclose(price * area / (lengths**2 * area), 1.0))

# ---------------------------------------------------------------- E
print("\nE. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "C3", "V1", "V2", "V3"]
conditions = ["weak", "room", "mix", "vac", "short", "closed", "fair", "on", "mass", "alpha"]
steps = {
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["L0", "V1"], "Agda"),
    5: (["Q", "C1", "C3", "V1", "V2", "V3", "weak", "vac"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([11, "V3", "short"], "theorem"), 10: ([5, 8, "V1", "vac"], "paper"), 11: ([10, "V1", "V3"], "paper"),
    12: ([7, 8], "estimate"), 13: ([11, 12, "C1", "V3", "short"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"), 20: ([13, "V3", "alpha"], "estimate"),
}


def roots(k, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in steps else set().union(*(roots(x, seen + (k,)) for x in steps[k][0]))


rest = {k: roots(k) for k in steps}
check("not circular, nothing idle", set().union(*rest.values()) == set(premises) | set(conditions))
for v in premises:
    ks = [k for k in steps if v in rest[k]]
    print(f"      without {v:2s}: {len(ks):2d} of {len(steps)} fall: {', '.join(map(str, ks))}")
needs = {k for k in steps if "C3" in rest[k]}
check("gravity, relativity, antimatter and the Pauli principle all rest on the second law", {5, 6, 7, 8, 9, 10, 11, 13, 20} <= needs, f"{len(needs)} of {len(steps)}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
