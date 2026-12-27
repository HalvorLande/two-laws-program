"""Sprint 18, turn 10 (Opus). A local curved shift with its floor exactly at the empty state (question left open in turns 8 and 9).

Ring of N places (N divisible by 4), free hopping, half filled. h = 2 pi/N, L = 1/sin^2(pi l/N).
Turn 7:  weights of energy and current both  u(x) = L (1 - cos(h(l-x)))/2.
Here:    energy  L (cos(h/2) - cos(h(l-x)))/2,   current  L (cos h - cos(h(l-x)))/2.      Same range (two places), change of order 1/N^2.
Why.  In momentum k = pi/2 + x the empty block is a chain with links f(x+h/2) L/4 and diagonal L f/2, f = sin x (1 - cos x)/2 = sin x/2 - sin(2x)/4.
      The mean of f over x -+ h/2 is cos(h/2) sin x/2 - cos(h) sin(2x)/4. With it on the diagonal the block is a sum of squares:
      <v, A v> = (L/4) sum over links of f(link) |v_i - v_(i+1)|^2 >= 0.   The filled block is its mirror image, <= 0. So W is a lowest state, exactly.

Part 1  That claim, directly in places, many N and cuts.   Part 2  Rates for one packet.
Part 3  Not one number but a whole family of packets, as vectors, for finite steps of the flow.
Part 4  Turn 9's rotation test with every dropped part counted.

Run:  python -B -X utf8 -W error s18_t010_positive_shift.py
"""
import math
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import eigh_tridiagonal

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def places(N, l, mended):
    """one-body matrix in places. Place j sits at j + 1/2, one hop at the bond, two hops at the place between"""
    h, L = 2 * pi / N, 1 / np.sin(pi * l / N) ** 2
    p = np.zeros((N, N), complex)
    for j in range(N):
        for t, amp, c in ((1, -.25, np.cos(h / 2)), (2, -.125j, np.cos(h))):
            w = L / 2 * ((c if mended else 1.) - np.cos(h * (l - j - .5 - t / 2)))
            p[j, (j + t) % N] += amp * w * (1 if j + t < N else -1)
    return p + p.conj().T


print("--- 1. The floor")
rows = []
for N, l in ((8, 4), (12, 6), (12, 5), (20, 7), (32, 8), (64, 32), (100, 13), (256, 128)):
    k = 2 * pi * (np.arange(N) + .5) / N
    F = np.exp(1j * np.outer(np.arange(N) + .5, k)) / np.sqrt(N)
    full = np.cos(k) > 0
    r = []
    for m in (False, True):
        B = F.conj().T @ places(N, l, m) @ F
        off = np.linalg.norm(B[full][:, ~full])
        e = np.linalg.eigvalsh(B)
        r += [off, (np.trace(B[full][:, full]).real - e[e < 0].sum()) * np.sin(pi * l / N) ** 2]
    x = np.linspace(0, N, 4001)
    rows.append((N, *r, np.linalg.norm(places(N, l, True) - places(N, l, False), 2) * np.sin(pi * l / N) ** 2 * N * N))
rows = np.array(rows)
check("W is an exact eigenstate of both shifts", rows[:, [1, 3]].max() < 1e-12)
check("Turn 7's shift has levels below W (Astra's W17). The mended one has none, at any N and any cut", rows[:, 2].min() > 1e-7 and abs(rows[:, 4]).max() < 1e-13, "W above the floor, times sin^2: turn 7 " + ", ".join(f"{v:.0e}" for v in rows[:, 2]) + f"; mended {abs(rows[:, 4]).max():.0e}")
check("The change is local and of order 1/N^2", rows[:, 5].max() < 1.5 * rows[-1, 5] and rows[:, 5].min() > .5 * rows[-1, 5], "size x N^2 sin^2: " + ", ".join(f"{v:.1f}" for v in rows[:, 5]))


class Room:
    """one added particle. Empty levels k = pi/2 + (i + 1/2) h. K is diagonal in the modes of the cut, projected on the empty levels"""

    def __init__(self, N, l, mended=True):
        self.N, self.l = N, l
        h, n = 2 * pi / N, N // 2
        i = np.arange(1, l)
        m = min(l // 2, int(8 * np.log(N)) + 20)
        _, u = eigh_tridiagonal(np.zeros(l), np.sin(pi * i / N) * np.sin(pi * (l - i) / N), select="i", select_range=(l // 2 - m, l // 2 + m - 1))
        X = np.arange(N) + .5
        W = np.fft.fft(np.concatenate([u, np.zeros((N - l, u.shape[1]))]) * np.exp(-1j * pi * np.arange(N) / N)[:, None], axis=0) / np.sqrt(N)
        k = 2 * pi * X / N
        W = W * np.exp(-.5j * k)[:, None]                                 # <k| with places at j + 1/2
        em = np.arange(N // 4, N // 4 + n)
        hi, lo = np.sum(abs(W[em]) ** 2, 0), np.sum(abs(np.delete(W, em, 0)) ** 2, 0)
        kk = np.log(hi / lo)
        ok = abs(kk) < 55
        self.u, self.k, self.E = u[:, ok], kk[ok], (W[em] / np.sqrt(hi))[:, ok]   # E: orthonormal vectors, K E = k E
        x = (np.arange(n) + .5) * h
        f = lambda x: np.sin(x) * (1 - np.cos(x)) / 2
        d = (f(x + h / 2) + f(x - h / 2)) / 2 if mended else f(x)
        self.L = 1 / np.sin(pi * l / N) ** 2
        th = h * l                                                        # the links carry the phase e^(-i h l), taken into the levels
        self.ph = np.exp(-1j * th * np.arange(n))
        self.w, self.U = eigh_tridiagonal(self.L * d / 2, -self.L * f(x[:-1] + h / 2) / 4)

    def packet(self, x0, wd=.5):
        """slow packet at x0, width wd in the flow of K, as coefficients on the modes E"""
        x = np.arange(self.l) + .5
        y = np.log(np.sin(pi * x / self.N) / np.sin(pi * (self.l - x) / self.N) / np.sin(pi * x0 / self.N) * np.sin(pi * (self.l - x0) / self.N))
        a = self.u.T @ (np.exp(-y ** 2 / (2 * wd ** 2) + -1j * pi / 2 * x) / np.sqrt(x)) * np.exp(-self.k ** 2 / 50)
        a = a / np.sqrt(1 + np.exp(-self.k))
        return a / np.linalg.norm(a)

    def S(self, s, v, P=0):
        """P^P e^(-sP) on vectors over the empty levels"""
        c = self.U.T @ (self.ph.conj() * v.T).T if v.ndim == 1 else self.U.T @ (self.ph.conj()[:, None] * v)
        e = self.w ** P * np.exp(-s * self.w)
        return self.ph * (self.U @ (e * c)) if v.ndim == 1 else self.ph[:, None] * (self.U @ (e[:, None] * c))

    def kappa(self, a, s):
        v, Kv = self.E @ a, self.E @ (self.k * a)
        return 2 * np.vdot(Kv, self.S(s, v)).imag / (s * np.vdot(v, self.S(s, v, 1)).real) / (2 * pi)


N, l = 64, 16
k = 2 * pi * (np.arange(N) + .5) / N
F = np.exp(1j * np.outer(np.arange(N) + .5, k)) / np.sqrt(N)
B = (F.conj().T @ places(N, l, True) @ F)[N // 4:3 * N // 4, N // 4:3 * N // 4]
R = Room(N, l)
check("The block of empty levels used below is the matrix in places, and its lowest level is zero", np.linalg.norm((R.ph[:, None] * R.U * R.w) @ R.U.T * R.ph.conj() - B) < 1e-12 and abs(R.w.min()) < 1e-14)

print("--- 2. One packet, side = half. 1 - kap/2 pi, shift s = x/4")
sizes = (128, 256, 512, 1024, 2048, 4096)
rooms = {N: Room(N, N // 2) for N in sizes}
t7 = {8: 3.80612e-5, 5: 3.615418e-5}                                      # Astra's exact values for turn 7's shift from its own floor, N = 4096
for part in (8, 5):
    e = [1 - rooms[N].kappa(rooms[N].packet(N / part), N / part / 4) for N in sizes]
    pw = np.log2(np.array(e[:-1]) / e[1:])
    print(f"     x = N/{part}: " + ", ".join(f"{v:.2e}" for v in e) + "; powers " + ", ".join(f"{v:.2f}" for v in pw))
    check(f"x = N/{part}: the power is 2, counted from the true floor", np.all(abs(pw[1:] - 2) < .06) and e[-1] < t7[part], f"at N = 4096 {e[-1]:.1e}, turn 7's shift {t7[part]:.1e}")

print("--- 3. A family: all packets from N/16 to 7N/16 at once. Largest miss over ALL their sums, as vectors")
print("     miss = |e^(itK) S_s e^(-itK) - S_(ys)|, y = e^(2 pi t), against |S_(ys) - S_s|. And -i[K, S] - 2 pi s P S against 2 pi s P S")
out = []
for N in sizes[:-1]:
    R = rooms[N]
    A = np.array([R.packet(N * c, .4) for c in np.linspace(1 / 16, 7 / 16, 9)]).T
    u, sv, _ = np.linalg.svd(A, full_matrices=False)
    Q = u[:, sv > 1e-3 * sv[0]]                                           # orthonormal, in the modes of the cut
    s = N / 40
    V = R.E @ Q
    K = lambda v: R.E @ (R.k[:, None] * (R.E.conj().T @ v))
    n2 = lambda m: np.linalg.norm(m, 2)
    row = [Q.shape[1]]
    sps = 2 * pi * s * R.S(s, V, 1)
    row.append(n2(-1j * (K(R.S(s, V)) - R.S(s, R.E @ (R.k[:, None] * Q))) - sps) / n2(sps))
    for y in (.5, 2., 4.):
        t = np.log(y) / (2 * pi)
        lhs = R.E @ (np.exp(1j * t * R.k)[:, None] * (R.E.conj().T @ R.S(s, R.E @ (np.exp(-1j * t * R.k)[:, None] * Q))))
        rhs = R.S(y * s, V)
        row.append(n2(lhs - rhs) / n2(rhs - R.S(s, V)))
    out.append(row)
    print(f"     N = {N}, {row[0]} dimensions: slope {row[1]:.1e}; steps y = 1/2: {row[2]:.1e}, 2: {row[3]:.1e}, 4: {row[4]:.1e}")
out = np.array(out)
pw = np.log2(out[-2, 1:] / out[-1, 1:])
check("For the whole family, as vectors and for finite steps, the miss falls at every doubling, in the last one at least as 1/N^2", np.all(np.diff(out[:, 1:], axis=0) < 0) and pw.min() > 2 and len(set(out[:, 0])) == 1, "last powers " + ", ".join(f"{v:.2f}" for v in pw))
cost = [np.linalg.norm(np.exp(-rooms[N].k / 4) * rooms[N].packet(N / 5) * np.sqrt(1 + np.exp(-rooms[N].k))) * 1. for N in sizes]
check("The price of the packet at N/5 does not grow with the room", max(cost) / min(cost) < 1.02, "norm of the local maker: " + ", ".join(f"{v:.2f}" for v in cost))

print("--- 4. Turn 9's rotation test, with what the cut-off modes drop counted at every use of J")
src = (Path(__file__).resolve().parents[1] / "probes_b" / "s18_t009_dyadic_and_f4_audit.py").read_text(encoding="utf8")
src = src[src.index("sx2 = np.array"):src.index("check(\n    \"Certified single-volume")]
key = "    cert_rows.append("
assert src.count(key) == 1
src = src.replace(key, """    def drop(v):
        vy = np.fft.fft(v * tw_y[None, :, None], axis=1, norm="ortho")
        return math.sqrt(sum(np.linalg.norm(vy[:hL, j, :].ravel() - adj(M_list[j]) @ (M_list[j] @ vy[:hL, j, :].ravel())) ** 2 for j in range(L)))
    d0, dU, dR = drop(f_real) / norm_phi, drop(Udag_M_f_inA) / norm_phi, drop(apply_R(M_f)) / norm_phi
    extra.append((L, cert_sum, d0, dU, dR, cert_sum + 3 * d0 + 2 * dU + dR))
""" + key)
extra = []
exec(src, {"np": np, "math": math, "pi": pi, "adj": lambda A: A.conj().T, "extra": extra, "print": lambda *a: None})
for L, c, d0, dU, dR, tot in extra:
    print(f"     L = {L}: turn 9's sum {c:.3f}, dropped per use of J {d0:.3f}, {dU:.3f}, {dR:.3f}, sum with all of it {tot:.3f}")
check("The sum stays below 2 at L = 12 and 16 also when everything dropped is counted", extra[1][5] < 2 and extra[2][5] < 2, f"{extra[1][5]:.2f} and {extra[2][5]:.2f}, not {extra[1][1]:.2f} and {extra[2][1]:.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
