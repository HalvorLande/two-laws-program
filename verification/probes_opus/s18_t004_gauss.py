"""Sprint 18, turn 4 (Opus). F3a with Gauss's law: field lines tie every charge to something else.

Part 1  A small gauge room, solved exactly. 1+1, five links with field E = -1, 0, 1. The charge at a place is E(right) - E(left).
        Cut through the middle link. What can be asked on a side: all of its links, and the field ON the cut, but nothing that changes it.
        H = g/2 sum E^2 + m sum charge^2 - w sum (U + U+).  Three kinds of rooms: loose ends, or no field outside (E = 0 at both ends).
Part 2  Light in 3+1 without matter fields: how much the field lines of a charge at distance d show on the cut, against the noise of empty space.
Part 3  What it costs to keep all field lines on one side.

Run:  python -B -X utf8 -W error s18_t004_gauss.py
"""
import sys
from itertools import product

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Exact gauge room: links -2..2, cut = link 0, sites between links")
n, g, m, w = 2, .2, 3., 2.                                                # two links on each side
L = 2 * n + 1
conf = np.array(list(product((-1, 0, 1), repeat=L)))
where = {tuple(c): i for i, c in enumerate(conf)}
D = len(conf)
ch = conf[:, 1:] - conf[:, :-1]                                           # charge at site j, between link j and j+1
UP = []
for l in range(L):
    i = np.where(conf[:, l] < 1)[0]
    c = conf[i].copy()
    c[:, l] += 1
    UP.append((np.array([where[tuple(x)] for x in c]), i))
H = np.diag(g / 2 * np.sum(conf ** 2, 1) + m * np.sum(ch ** 2, 1))
for a, b in UP:
    H[a, b] -= w
    H[b, a] -= w
E, V = np.linalg.eigh(H)
W = V[:, 0] * np.sign(V[:, 0].sum())
E -= E[0]
cut, dA = conf[:, n], 3 ** n
lef = np.array([int("".join(str(v + 1) for v in c[:n][::-1]), 3) for c in conf])   # other side, read from the cut outwards
rig = np.array([int("".join(str(v + 1) for v in c[n + 1:]), 3) for c in conf])


def blocks(v):
    out = np.zeros((3, dA, dA), complex)
    out[cut + 1, rig, lef] = v
    return out


Xb = blocks(W)
SV = [np.linalg.svd(x) for x in Xb]


def J(v):
    b, out = blocks(v), np.zeros(D, complex)
    r = np.array([(u @ vh) @ b[e].conj().T @ (u @ vh) for e, (u, _, vh) in enumerate(SV)])   # J X = X in every block of the cut field
    out[:] = r[cut + 1, rig, lef]
    return out


smin = min(s[1].min() for s in SV)
tol = 100 * np.finfo(float).eps / smin                                    # J is read off from the weights, so it is known only to rounding/(smallest weight)
rel = lambda a, b: np.linalg.norm(a - b) / np.linalg.norm(b)
mirror = np.array([where[tuple(c[::-1])] for c in conf])
rnd = np.random.default_rng(0).normal(size=D) + 1j * np.random.default_rng(1).normal(size=D)
check("Empty state has full support in every block of the cut field, and J is exactly the mirror (field lines keep their direction)", smin > 1e-9 and rel(J(rnd), rnd.conj()[mirror]) < tol, f"smallest Schmidt weight {smin:.0e}, off by {rel(J(rnd), rnd.conj()[mirror]):.0e}, rounding allows {tol:.0e}")
QA, QB, Q0 = conf[:, -1] - cut, cut - conf[:, 0], cut
dv = [np.linalg.norm(J(a * rnd) - b * J(rnd)) / np.linalg.norm(rnd) for a, b in ((QA, -QB), (ch[:, n], -ch[:, n - 1]), (Q0, Q0))]
check("J turns the charge of the side into minus the charge of the other side, site by site. The field on the cut stays", max(dv) < tol, f"off by {max(dv):.0e}")


def flip(links, v):
    """a line of field on these links: charge at one end, its opposite at the other"""
    for l in links:
        a, b = UP[l]
        o = np.zeros_like(v)
        o[a] = v[b]
        v = o
    return v


E0 = np.linalg.eigvalsh(H)[0]
en = lambda v: (np.vdot(v, H @ v) / np.vdot(v, v)).real - E0
dq = lambda v: (abs(v) ** 2 / np.vdot(v, v).real) @ ch
A1 = flip([n + 1], W.astype(complex))                                     # a pair inside the side
c1, cJ = dq(A1), dq(J(A1))
print("     pair made inside the side:  charges " + np.array2string(c1, precision=2, floatmode="fixed", suppress_small=True))
print("     its image:                  charges " + np.array2string(cJ, precision=2, floatmode="fixed", suppress_small=True))
check("What the side can make: a charge AND its partner on the same side. The image has both reversed, at the mirror places, with the same energy", np.allclose(cJ, -c1[::-1], atol=1e-9) and abs(en(A1) - en(J(A1))) < 1e-9, f"energy {en(A1):.4f}, {en(J(A1)):.4f}")
f0 = np.array([np.sum(W[cut == e] ** 2) for e in (-1, 0, 1)])
rg = np.random.default_rng(2)
Us = [np.linalg.qr(rg.normal(size=(dA, dA)) + 1j * rg.normal(size=(dA, dA)))[0] for _ in range(3)]
b = np.array([Us[e] @ Xb[e] for e in range(3)])
v = b[cut + 1, rig, lef]
check("No lossless act on a side changes the odds of the field on the cut", np.allclose([np.sum(abs(v[cut == e]) ** 2) for e in (-1, 0, 1)], f0))
X1 = flip([n], W.astype(complex))                                         # one line through the cut: + on one side, - on the other
cX = dq(X1)
print("     one line through the cut:   charges " + np.array2string(cX, precision=2, floatmode="fixed", suppress_small=True))
check("A line through the cut is its own image: the charge here and its opposite there are one state. J makes no new particle from it", abs(np.vdot(J(X1), X1)) / np.vdot(X1, X1).real > 1 - 1e-9 and cX[n] * cX[n - 1] < 0)


# no field outside: E = 0 at both ends. Then the charge of a side IS the field on the cut, up to a sign
ok = (conf[:, 0] == 0) & (conf[:, -1] == 0)
check("If no field leaves the room, the charge of the side is minus the field on the cut. That commutes with all of the side, so every act there has charge zero", np.all(QA[ok] == -cut[ok]) and np.all((QA + QB)[ok] == 0))
print("     So a closed room has no single charge. 'Its antiparticle' is then a state of a pair, and the partner has to be named.")


def line(top, g=1., m=1., w=.5, L=5):
    """bare lines of length 1, 2, 3 that stay clear of the ends, field from -top to top: energy above the empty state"""
    q, d = 2 * top + 1, (2 * top + 1) ** L
    c = np.stack(np.unravel_index(np.arange(d), (q,) * L)) - top
    st = q ** np.arange(L - 1, -1, -1)
    up = [(np.where(c[l] < top)[0] + st[l], np.where(c[l] < top)[0]) for l in range(L)]
    K = sum(sp.csr_matrix((np.full(len(i), -w), (o, i)), shape=(d, d)) for o, i in up)
    h = K + K.T + sp.diags(g / 2 * (c ** 2).sum(0) + m * ((c[1:] - c[:-1]) ** 2).sum(0))
    e, u = eigsh(h, k=1, which="SA", v0=np.ones(d), tol=1e-12)
    u, out = u[:, 0], []
    v = u
    for l in (1, 2, 3):
        t = np.zeros(d)
        t[up[l][0]] = v[up[l][1]]
        v = t
        out.append(v @ (h @ v) / (v @ v) - e[0])
    return np.array(out)


want = 2 + .5 * np.arange(1, 4)                                           # 2 m + g/2 per link, by hand: the raising operators commute with the hopping
off = [np.max(abs(line(t) - want)) for t in (1, 2, 3)]
check("In 1+1 a bare line costs 2 m + g/2 per link, exactly, once the field may be as strong as it likes", off[2] < 1e-3 and off[2] < off[1] < off[0], "off by " + ", ".join(f"{x:.0e}" for x in off) + " with fields up to 1, 2, 3")
print("     That is the bare line. Where charges can be made, a long line breaks: the lowest energy does not grow for ever.")

print("--- 2. 3+1, free light: does the cut notice the charge?")
print("     Field through the cut at wave number k (along the cut): noise k^2 asinh(1/ka)/2 pi, charge at distance d: (q/2) e^(-kd).")
q2 = 4 * pi / 137.036


def signal(d, room, a, q2=q2):
    """sum over the cut of (shift of the field)^2/(noise)"""
    x = np.linspace(np.log(2 * pi / room), np.log(40 / d), 20001)
    k = np.exp(x)
    return q2 / 4 * np.trapezoid(np.exp(-2 * k * d) / np.arcsinh(1 / (k * a)), x)


a = 1.6e-35
rows = [(R, signal(1., R, a)) for R in (1e3, 1e10, 1.5e26, 1e60, 1e120, 1e250)]
print("     electron at 1 m, spacing 1.6e-35 m. Room size and signal: " + ", ".join(f"{R:.1e}: {s:.4f}" for R, s in rows))
form = lambda R: q2 / 4 * np.log(np.log(2 * R / (2 * pi) / a) / np.log(2 * 2 * 1.781 / a))
check("The signal grows as (q^2/4) ln[ln(room/l)/ln(d/l)]: without limit, but as the logarithm of a logarithm", abs(rows[2][1] / form(1.5e26) - 1) < .05 and rows[-1][1] > rows[2][1] * 3, f"our room {rows[2][1]:.4f}, formula {form(1.5e26):.4f}")
fid = 1 - np.exp(-rows[2][1] / 8)
check("In a room of our size one look at the whole cut hardly tells an electron at 1 m from nothing", fid < .003, f"1 - overlap of the two sets of odds = {fid:.1e}")
print("     Only in an endless room is the electron in a class of its own. That is where Guido and Longo's theorem does not apply.")

print("--- 3. 3+1: all field lines kept on one side")


def lattice(N, d):
    """charge q = 1 at distance d from the cut and a uniform background, ring of N^3. Energy with the lines free, and with none through the cut"""
    k = 2 * pi * np.arange(N) / N
    c = 2 - 2 * np.cos(k)
    K = c[:, None, None] + c[None, :, None] + c[None, None, :]
    K[0, 0, 0] = np.inf
    G = np.fft.ifftn(1 / K).real
    return .5 * G[2 * d - 1, 0, 0]                                        # the image charge of the same sign, half a place behind the cut


N = 96
ds = (3, 4, 6, 8)
base = np.array([lattice(N, d) for d in ds])
fit = np.polyfit(1 / (2 * np.array(ds) - 1), base, 1)
check("The extra energy is that of an image charge of the SAME sign: q^2/(16 pi d)", abs(fit[0] * 8 * pi - 1) < .02, f"slope x 8 pi = {fit[0] * 8 * pi:.3f}")
al = 1.43996e-9                                                           # eV m
print(f"     For an electron that is alpha hbar c/(4 d) = {al / 4:.1e} eV at d = 1 m, {al / 4 / 1e-10:.1f} eV at the size of an atom. The same for its image.")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
