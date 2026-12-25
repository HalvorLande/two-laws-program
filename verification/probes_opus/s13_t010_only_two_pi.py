"""Sprint 13, turn 10 (Opus). G2a: one finite statement that leaves 2 pi alone, and one state on which every premise is measured.

Statement. Finite room, side M, empty state W with full support on both sides, Dl, J. P hermitian. One question C of M, psi = Dl^(1/4) C W
of length 1, p = <psi, P psi> > 0, n = |Dl^(1/2) psi| |Dl^(-1/2) psi|. Suppose for a real kappa
  (half turn)   |<psi, Dl^(1/2) P Dl^(-1/2) psi> - e^(-i kappa/2) p| + leak + 2 |A| |B| |P W| + eta <= e < p      (P >= -eta)
  (one shift)   for one a > 0 with e^(a p) > n + d and all 0 <= t <= 1/2:
                |<psi, Dl^t e^(-iaP) Dl^(-t) psi> - <psi, exp(-ia e^(-i kappa t) P) psi>| <= d
Then |kappa - 2 pi| <= 2 arcsin(e/p).

Run:  python -B -X utf8 -W error s13_t010_only_two_pi.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
pi = np.pi


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. The logic")
kap = np.linspace(-40, 40, 80001) * pi / 4 + 1e-9
which = []
for e in (.01, .3, .9, .999):
    half = np.abs(np.exp(-.5j * kap) + 1) <= 2 * e                       # weaker than the statement: only p~ >= 0 is used below
    ok = np.array([min(abs(np.exp(-.5j * k) + s) for s in np.linspace(0, 3, 301)) <= e for k in kap[::40]])
    far = (kap[::40] >= 3 * pi) | (kap[::40] <= -pi)
    left = kap[::40][ok & ~far]
    which.append(np.max(np.abs(left - 2 * pi)) <= 2 * np.arcsin(e) + .02)
check("The half turn leaves 2 pi + 4 pi n, up to 2 arcsin(e/p) < pi. That includes -2 pi. The shift removes kappa >= 3 pi and <= -pi. The windows fit", all(which))
bad = []
for _ in range(300):
    d = int(rng.integers(2, 9))
    r = rng.dirichlet(np.ones(d)) + 1e-3
    K = -np.log(r)
    g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Pm = g + g.conj().T                                                  # any sign
    v = rng.normal(size=d) + 1j * rng.normal(size=d)
    v /= np.linalg.norm(v)
    w, U = np.linalg.eigh(Pm)
    c2 = abs(U.conj().T @ v) ** 2
    p, a = c2 @ w, rng.uniform(0, 1)
    n = lambda t: np.linalg.norm(np.exp(-t * K) * v) * np.linalg.norm(np.exp(t * K) * v)
    Ua = (U * np.exp(-1j * a * w)) @ U.conj().T
    k = rng.choice([-1, 1]) * rng.uniform(1, 12) * pi
    if -pi < k < 3 * pi:
        continue
    t = 3 * pi / (2 * k) if k > 0 else pi / (2 * -k)
    F = np.vdot(np.exp(-t * K) * v, Ua @ (np.exp(t * K) * v))
    law = c2 @ np.exp(-1j * a * np.exp(-1j * k * t) * w)
    bad.append(max(abs(law - c2 @ np.exp(a * w)) / abs(law), np.exp(a * p) - abs(law) - 1e-9, n(t) - n(.5) - 1e-9, np.exp(a * p) - n(.5) - abs(F - law) - 1e-9))
check("For kappa >= 3 pi (at t = 3 pi/2 kappa) and kappa <= -pi (at t = pi/2|kappa|) the law asks for <e^(aP)> >= e^(ap). The room allows n at most. Any P, any state", max(bad) < 1e-9, f"{len(bad)} random rooms")

print("--- 2. One ring, one state, all premises measured")


def ring(N):
    """N places, half-filled, no wave of energy zero. Side = N/2 places"""
    n, k = np.arange(N), 2 * pi * (np.arange(N) + .5) / N
    i = np.subtract.outer(n, n)
    occ = np.cos(k) > 0
    E = (np.where(i >= 0, 1, -1) * (np.exp(1j * np.outer(n, k)) @ occ.astype(float) / N)[i % N]).real
    lam, U = np.linalg.eigh(E[:N // 2, :N // 2])
    lam = np.clip(lam, 1e-16, 1 - 1e-16)
    return k, occ, lam, U, np.log((1 - lam) / lam)


def waves(N, v):
    return np.fft.fft(np.concatenate([v, np.zeros(N - len(v))]) * np.exp(-1j * pi * np.arange(N) / N)) / np.sqrt(N)


def measure(R, y0, chir=1, sy=.5, damp=4.):
    k, occ, lam, U, kk = R
    N = len(k)
    x = np.arange(N // 2) + .5
    y = np.log(np.tan(pi * x / N))
    u = np.exp(-(y - y0) ** 2 / (2 * sy ** 2) + .5j * chir * pi * x) / np.sqrt(np.sin(2 * pi * x / N))
    g = U.T @ u * np.exp(-kk ** 2 / (2 * damp ** 2))
    g /= np.sqrt(np.sum((1 - lam) * abs(g) ** 2))
    st = lambda s: np.where(occ, 0, waves(N, U @ (np.exp(-s * kk) * g)))  # Dl^s psi, by waves
    eps = np.where(occ, 0, -np.cos(k) * (1 + chir * np.sin(k)) / 2)      # P >= 0, P W = 0
    q = abs(st(0)) ** 2
    p = q @ eps
    n = np.linalg.norm(st(.5)) * np.linalg.norm(st(-.5))
    hole = np.where(occ, waves(N, U @ (np.exp(kk / 2) * g)), 0)          # J psi = c(e^(k/2) g) W
    pt = np.abs(hole) ** 2 @ (np.cos(k) * (1 + chir * np.sin(k)) / 2)
    X = np.vdot(st(.5), eps * st(-.5))
    ts = np.arange(1, 21) / 40
    a = chir * (np.log(n) + 1) / p
    F = np.array([np.vdot(st(t), np.exp(-1j * a * eps) * st(-t)) for t in ts])

    def shift(kap, sg=1):
        extra = 3 * pi / (2 * kap) if kap >= 3 * pi else pi / (2 * -kap) if kap <= -pi else None
        tt = np.append(ts, extra) if extra else ts
        FF = F if sg == 1 else np.array([np.vdot(st(t), np.exp(1j * a * eps) * st(-t)) for t in ts])
        if extra:
            FF = np.append(FF, np.vdot(st(extra), np.exp(-1j * sg * a * eps) * st(-extra)))
        return max(abs(f - q @ np.exp(-1j * sg * a * np.exp(-1j * kap * t) * eps)) for f, t in zip(FF, tt))
    return dict(p=p, pt=pt, n=n, a=a, X=X, leak=abs(X + pt) / p, half=lambda kap: abs(X / p - np.exp(-.5j * kap)), shift=shift, room=np.exp(abs(a) * p) - n)


rings = {N: ring(N) for N in (256, 1024, 4096)}
row = []
for N in rings:
    m = measure(rings[N], -.5 * np.log(N / 75.))
    row.append((m["half"](2 * pi) + m["leak"], m["shift"](2 * pi)))
    print(f"     N = {N}: e/p = {row[-1][0]:.4f}, shift law off by {row[-1][1]:.3f}, allowed {m['room']:.1f}. (p~/p = {m['pt'] / m['p']:.6f})")
check("Both errors at 2 pi fall as the ring grows, for a state at a fixed share of the way in e-folds", all(row[i + 1][j] < row[i][j] for i in (0, 1) for j in (0, 1)) and row[-1][0] < .03)
m = measure(rings[4096], -2.)
e, d = m["half"](2 * pi) + m["leak"], m["shift"](2 * pi)
print(f"     N = 4096: n = {m['n']:.2f}, a p = {m['a'] * m['p']:.2f}, a = {m['a']:.0f} places")
print("     kappa/pi     half turn off by (allowed 1)    one shift off by (allowed %.1f)" % m["room"])
tab = {}
for j in (-10, -6, -4, -2, 0, 1, 2, 3, 4, 6, 10):
    tab[j] = (m["half"](j * pi) + m["leak"], m["shift"](j * pi))
    print(f"     {j:6d}       {tab[j][0]:10.4f}                      {tab[j][1]:12.4g}")
okh = {j for j in tab if tab[j][0] < 1}
oks = {j for j in tab if tab[j][1] < m["room"]}
check("Half turn alone keeps -10, -6, -2, 2, 6, 10. The shift alone keeps 0, 1, 2 (and what lies between -1 and 3). Together: 2", okh == {-10, -6, -2, 2, 6, 10} and okh & oks == {2}, f"shift keeps {sorted(oks)}")
check("So for this state kappa = 2 pi up to 2 arcsin(e/p). 4 pi fails the half turn, 6 pi fails the shift", tab[4][0] > 1.9 and tab[6][1] > m["room"] and e < .02 and d < .02 * m["room"], f"2 arcsin = {2 * np.arcsin(e):.4f}, shift {d:.3f}")

print("--- 3. The sign of 2 pi")
o = measure(rings[4096], -2., chir=-1)                                   # the other ray of light. a < 0 moves into the side
res = [o["half"](-2 * pi), o["half"](2 * pi), o["shift"](-2 * pi), o["shift"](2 * pi), o["shift"](-2 * pi, -1), o["shift"](2 * pi, -1)]
check("The other ray of light passes the half turn for both signs, and the shift for -2 pi only, if one moves into the side", max(res[:2]) < .02 and res[2] < .5 and res[3] > o["room"], f"into the side: -2 pi off by {res[2]:.2f}, 2 pi by {res[3]:.1e}")
check("Moving out of the side, neither sign passes on both counts", res[4] > o["room"], f"-2 pi off by {res[4]:.1e}")
print("     So the direction in which a shift stays inside fixes the sign. The half turn does not know it.")

print("--- 4. What the premises cost")
c = [measure(rings[4096], -2., damp=q) for q in (3., 4., 5., 6.)]
check("Sharper states leak less and cost more", all(c[i + 1]["leak"] < c[i]["leak"] and c[i + 1]["n"] > c[i]["n"] for i in range(3)), "; ".join(f"n = {q['n']:.0f}: e/p {q['half'](2 * pi) + q['leak']:.0e}" for q in c))
n0 = measure(rings[4096], -7.5)
check("Next to the cut the premise fails: the state feels single places", n0["half"](2 * pi) + n0["leak"] > .5, f"e/p = {n0['half'](2 * pi) + n0['leak']:.1f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
