"""Sprint 11, turn 4. A ground for F1 in flat space, without CP2.

Part 1  Places: if some turn of the force is -1 on just the odd things, every question that carries no load is even, and questions at different places commute.
Part 2  Magnets: break the force down to one like electricity. The spin of the magnet is half a whole number exactly when F1 fails.
Part 3  The same for all 15 sets of the list.
Part 4  The rival with 8 members: its rooms without a spin structure, counted anew.
Part 5  Astra's corrections to turn 1, checked.

Run:  python -B -X utf8 -W error s11_t004_three_fermions.py      (about 10 seconds)
"""
import contextlib
import io
import itertools
import math
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Places")
# A row of places x = 0..n-1, each with one odd mode (two real ones), and links x = 0..n, also at the two ends. The force is Z2, the part of any force that counts here.
# An operator is a product of real modes (bits m) and link matrices X (bits a), Z (bits b). G_x = (-1)^(modes at x) Z_x Z_{x+1}.
n = 4
odd_seen, count, ends = 0, 0, 0
for m in itertools.product(range(4), repeat=n):                                    # at each place: 1, c1, c2, c1c2
    par = [bin(v).count("1") % 2 for v in m]
    for a in itertools.product((0, 1), repeat=n + 1):
        if all((par[x] + a[x] + a[x + 1]) % 2 == 0 for x in range(n)):             # commutes with every G_x. The Z part never matters
            count += 1
            if a[0] == a[n] == 0:                                                  # it does not reach out of the region
                odd_seen += sum(par) % 2
            else:
                ends += sum(par) % 2
check("Every question without load that stays inside a region holds an even number of odd modes", odd_seen == 0 and count > 0, f"{count} kinds; {ends} odd ones, and each of these has a line of the force running out of the region")
print("       Proof for any such force: multiply the turns z at all places of the region. Links inside cancel, and what is left is (-1)^F of the region.")
print("       So a world on places with a force of this kind is a world of bosons, whatever is put on the places. One neutral odd mode undoes it.")

print("--- 2. Magnets in flat space")


def rotation(V):
    """Generators of so(3) on the real sum of whole spins V, and their lift to the 2^(D/2) states of D real zero modes."""
    D = sum(2 * J + 1 for J in V)
    gens, at = [np.zeros((D, D)) for _ in range(3)], 0
    for J in V:
        d = 2 * J + 1
        mm = np.arange(J, -J - 1, -1)
        plus = np.zeros((d, d), complex)
        for i in range(1, d):
            plus[i - 1, i] = math.sqrt(J * (J + 1) - mm[i] * (mm[i] + 1))
        jx, jy, jz = (plus + plus.conj().T) / 2, (plus - plus.conj().T) / 2j, np.diag(mm).astype(complex)
        U = np.zeros((d, d), complex)                                              # to a real basis
        for k in range(1, J + 1):
            U[2 * k - 2, J - k], U[2 * k - 2, J + k] = (-1) ** k / math.sqrt(2), 1 / math.sqrt(2)
            U[2 * k - 1, J - k], U[2 * k - 1, J + k] = -1j * (-1) ** k / math.sqrt(2), 1j / math.sqrt(2)
        U[d - 1, J] = 1
        for g, j in zip(gens, (jx, jy, jz)):
            real = -1j * (U @ j @ U.conj().T)
            assert np.abs(real.imag).max() < 1e-12
            g[at:at + d, at:at + d] = real.real
        at += d
    s = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
    gamma = []
    for i in range(D // 2):
        for t in s[:2]:
            g = np.eye(1)
            for k in range(D // 2):
                g = np.kron(g, s[2] if k < i else t if k == i else np.eye(2))
            gamma.append(g)
    nil = np.zeros((2 ** (D // 2),) * 2, complex)
    return [sum((1j * g[a, b] * gamma[a] @ gamma[b] / 4 for a in range(D) for b in range(D) if g[a, b]), nil) for g in gens]


def spins(V):
    J = rotation(V)
    assert np.abs(J[0] @ J[1] - J[1] @ J[0] - 1j * J[2]).max() < 1e-10
    e = np.linalg.eigvalsh(sum(j @ j for j in J))
    out = {}
    for x in e:
        t = (math.sqrt(1 + 4 * x) - 1) / 2
        out[round(2 * t)] = out.get(round(2 * t), 0) + 1
    return {F(k, 2): v // (k + 1) for k, v in out.items()}


zero = lambda d: [(q - 1) // 2 for q in range(1, d, 2)]                            # whole spins of the real zero modes of one kind with d (even) partners
callias = all(sum(2 * J + 1 for J in zero(d)) == F(d, 2) ** 2 for d in range(2, 40, 2))
check("The number of real zero modes is (t + 1/2)^2 for weak spin t, as Callias and Jackiw and Rebbi have it", callias)
a4, a26, two = spins(zero(4)), spins(zero(2) + zero(6)), spins(zero(2) * 2)
check("Weak spin 3/2 alone: every state of the magnet has spin 1/2", set(a4) == {F(1, 2)}, str({str(k): v for k, v in a4.items()}))
check("Weak spins 1/2 and 5/2: every state has a whole spin. The same for two pairs", all(k.denominator == 1 for k in (*a26, *two)), str({str(k): v for k, v in a26.items()}))
half = lambda V: sum(J * (J + 1) // 2 for J in V) % 2
check("In general the spin is half a whole number when the sum of J(J+1)/2 is odd", all(half(V) == int(any(k.denominator == 2 for k in spins(V))) for V in ([0, 1], [0, 0], [0, 0, 1, 2], [1, 1, 0, 0], [0, 1, 0, 1], [0, 0, 1, 2, 1, 0])))
nu = lambda d: int((4 * F(d * (d * d - 1), 12) - d) / 16) % 2
check("This is the count nu of F1, for one kind with 2 to 200 partners", all(half(zero(d)) == nu(d) for d in range(2, 202, 2)))
print("       So where F1 fails, the thing with charge, the magnet, and the two together are all fermions, and everything without load is a boson.")
print("       Such a world cannot stand alone on places with bosons (Wang, Potter and Senthil 2013; Kravec, McGreevy and Swingle 2014; Fidkowski, Haah and Hastings 2021). Imported.")

print("--- 3. The list of 15")
here = Path(__file__).with_name("s11_t001_census_filters.py")
text = here.read_text(encoding="utf8").rsplit("raise SystemExit", 1)[0]              # the script of turn 1 without its last line, with the cap at 15
census, old, sys.argv = {"__name__": "census"}, sys.argv, [str(here), "15"]
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(text, str(here), "exec"), census)
sys.argv = old


def weights(g, w, h):
    """All values 2m of a load under the turn h, by Freudenthal's formula."""
    r, gram, cartan, positive, inverse = census["algebra"](*g)
    form = [[sum(inverse[i][k] * gram[k][k] / 2 * (k == j) for k in range(r)) for j in range(r)] for i in range(r)]
    ip = lambda u, v: sum(u[i] * form[i][j] * v[j] for i in range(r) for j in range(r) if u[i] and v[j])
    pos = [tuple(int(sum(a[i] * cartan[i][j] for i in range(r))) for j in range(r)) for a in positive]
    rho, top = (1,) * r, tuple(w)
    mult, layer = {top: 1}, {top}
    while layer:
        layer = {tuple(x - int(c) for x, c in zip(u, cartan[i])) for u in layer for i in range(r)}
        new = {}
        for u in layer:
            t, v = 0, None
            for a in pos:
                v = tuple(x + y for x, y in zip(u, a))
                while v in mult:
                    t += 2 * mult[v] * ip(v, a)
                    v = tuple(x + y for x, y in zip(v, a))
            up, lo = tuple(x + y for x, y in zip(top, rho)), tuple(x + y for x, y in zip(u, rho))
            c = ip(up, up) - ip(lo, lo)
            if t and c:
                new[u] = int(t / c)
        mult.update(new)
        layer = set(new)
    val = lambda u: sum(u[i] * inverse[i][j] * h[j] for i in range(r) for j in range(r))
    return [int(val(u)) for u, k in mult.items() for _ in range(k)]


rows, agree, dims = 0, True, True
for x in census["small"]:
    t = census["twisted"](x["group"], x["c"])
    if t is None:
        continue
    for value, pick in t.items():
        qs = []
        for r in x["c"]:
            each = [weights(g, r[1][i], pick[i][0]) if any(r[1][i]) else [0] for i, g in enumerate(x["group"])]
            total = [sum(p) for p in itertools.product(*each)]
            dims &= len(total) == r[0]
            qs += total
        assert all(q % 2 for q in qs)
        V = [(q - 1) // 2 for q in qs if q > 0]
        agree &= half(V) == value
        rows += 1
check("For the 13 sets with such a turn, the spin of a magnet and the count nu agree in every case tried", agree and dims and rows >= 13, f"{rows} cases")
bad = [x["D"] for x in census["small"] if (census["twisted"](x["group"], x["c"]) or {}).get(1)]
check("Ten of them have a magnet of the forbidden sort", len(bad) == 10, str(bad))

print("--- 4. The rival with 8 members")
x1, x2 = sp.symbols("x1 x2")
P = lambda e: sp.Poly(sp.expand(e), x1, x2, modulus=2)
c1, c2 = x1 + x2, x1 * x2


def sq2(e):
    """Steenrod's Sq2 on classes made of x1, x2 of degree 2: Sq(x) = x + x^2."""
    out = 0
    for (i, j), k in P(e).terms():
        out += k * (i * x1 ** (i + 1) * x2 ** j + j * x1 ** i * x2 ** (j + 1))
    return out


d2 = lambda e: P(sq2(e) + c1 * e)                                                  # w2 of the room is c1 of the bundle
check("Rooms with w2 = c1 of a U(2) bundle: c1^2 is lost, c2 stays, c1^2 + c2 is lost", not d2(c1 ** 2).is_zero and d2(c2).is_zero and not d2(c1 ** 2 + c2).is_zero)
check("Nothing goes out from there: c1 is sent to zero", d2(c1).is_zero)
check("With an ordinary spin structure c2 is lost as well, as Davighi and Lohitsiri say for U(2)", not P(sq2(c2)).is_zero)
print("       H_p(BU(2)) is zero for odd p, so this is all there is in dimension 5: one Z2. It is seen on S4 x S1 with one instanton, which is Witten's room.")
rival = [(1, -5), (2, 0), (2, 4), (3, -1)]
check("The rival has an even count there, so it passes", sum(2 * F(d * (d * d - 1), 12) for d, _ in rival) % 2 == 0)

print("--- 5. Corrections to turn 1")
L, M, t = sp.symbols("L M t", positive=True)
comm = L / M * sp.sinh(t / L)                                                      # [x(0), x(t)] = i comm
check("Astra's spreading: the larger of the two spreads is at least L sinh(t/L)/(2M). So 3c is pi sinh(1) n^3", sp.limit(comm, L, sp.oo) == t / M, f"{math.pi * math.sinh(1):.2f} n^3")
R = math.sqrt(1e4 / math.pi)
stay = R * math.asinh(2 * 2 * 10 ** 2 / R)
check("My clock in the room with S = 10^4 keeps its place for a while, and not for 64 ticks", 5 * 10 < stay < 640, f"{stay / 10:.0f} ticks")
xs = np.linspace(.1, 10, 99001)
least = math.pi * (np.sinh(xs) / xs ** 3).min()
check("N ticks with the place known to a tick all along take S > 1.16 N^3, in a room of any size", 1.16 < least < 1.17, f"{least:.3f}, best when the clock runs for {xs[(np.sinh(xs) / xs ** 3).argmin()]:.2f} L. For 64 ticks: {least * 64 ** 3:.1e}")
S0 = 3.26e122
longest = math.asinh(2 / (3 * math.sqrt(3)) * S0 / math.pi)
print(f"       No free thing lighter than the heaviest hole keeps its place to within L for longer than L asinh(2S/(3 sqrt3 pi)): {longest:.0f} crossings in our room.")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
