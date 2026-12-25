"""Sprint 11, turn 7 (Opus). Two smaller questions.

P. Does anything in Laws 0 to 2 ask for a gauged number with three values?
L. Sheets of links with a strict sum rule: when is what is left a plain product of small parts?

    python -B -X utf8 -W error verification/probes_opus/s11_t007_threes_and_links.py
"""
import itertools
import math
import sys

import numpy as np

FAILED = []
COUNT = 0


def check(name, ok, text=""):
    global COUNT
    COUNT += 1
    print(("PASS  " if ok else "FAIL  ") + name + ("  | " + text if text else ""))
    if not ok:
        FAILED.append(name)


# ---------------------------------------------------------------- P. numbers with few values
print("P. One family: name, colours, weak size, 6Y, and the number (q, l, h).")


def family(q, l, h):
    return [(3, 2, 1, q), (3, 1, -4, -q - h), (3, 1, 2, -q + h), (1, 2, -3, l), (1, 1, 6, -l + h), (1, 1, 0, -l - h)]


def leftovers(q, l, h, n, copies):
    """What a number with n values leaves over. All must vanish mod n. Whole-number charges are used,
    which is stronger than needed for the last three."""
    f = family(q, l, h)
    colour = sum(w * z for c, w, y, z in f if c == 3)
    weak = sum(c * z for c, w, y, z in f if w == 2)
    yyz = sum(c * w * y * y * z for c, w, y, z in f)
    yzz = sum(c * w * y * z * z for c, w, y, z in f)
    grav = sum(c * w * z for c, w, y, z in f)
    cube = sum(c * w * z ** 3 for c, w, y, z in f)
    return [copies * v % n for v in (colour, weak, yyz, yzz, grav, cube)]


def after_higgs(q, l, h):
    """What a baryon and a lepton carry once the Higgs is at rest: mix in 6Y so that the Higgs carries nothing."""
    return 3 * q - h, l + h


def proton_safe(q, l, h, n):
    """No single baryon turns into leptons, however many. Spin asks for an odd number of them."""
    b, lep = after_higgs(q, l, h)
    return all((b + m * lep) % n for m in range(1, 2 * n + 1, 2))


rows = {}
for copies in range(1, 9):
    ok = [n for n in range(2, 13) if any(
        not any(leftovers(q, l, h, n, copies)) and proton_safe(q, l, h, n)
        for q, l, h in itertools.product(range(n), repeat=3))]
    rows[copies] = ok
    print(f"   {copies} families: numbers of values that shield a single proton: {ok}")
check("P1. with one family nothing shields the proton", rows[1] == [])
check("P2. with every other count from 2 to 8 something does", all(rows[c] for c in range(2, 9)))
check("P3. N families are always shielded by the baryon number counted mod N, (q, l, h) = (0, 1, -1)",
      all(not any(leftovers(0, 1, -1, c, c)) and proton_safe(0, 1, -1, c) and after_higgs(0, 1, -1) == (1, 0)
          for c in range(2, 40)))
three = {(l, h): proton_safe(0, l, h, 3) for l, h in itertools.product(range(3), repeat=2) if l}
print("   three values, (l, h), is a single proton shielded?", three)
check("P3b. of the order-three numbers only baryon triality shields it; lepton triality lets it go into three leptons",
      [k for k, v in three.items() if v] == [(1, 2), (2, 1)] and not proton_safe(0, 1, 0, 3))
check("P4. a number with three values asks for 3, 6, 9 ...",
      [c for c in range(1, 13) if any(not any(leftovers(q, l, h, 3, c)) and l
                                      for q, l, h in itertools.product(range(3), repeat=3))] == [3, 6, 9, 12])
lasts = [c for c in range(1, 9) if rows[c]]
pole = [c for c in lasts if c <= 6]
check("P5. 'the proton lasts, with a ground' and the limit of six from Sprint 8 leave five counts, not one",
      pole == [2, 3, 4, 5, 6], str(pole))

# a number with few values fits into every hole that our rows speak of
bits = math.pi                       # room of a hole of one Planck mass, bold count: e^(pi M^2)
check("P6. three values fit into a hole of one Planck mass, also by the bold count", math.log(3) < bits,
      f"ln 3 = {math.log(3):.2f}, room {bits:.2f}")

# ---------------------------------------------------------------- L. links
print("\nL. Links with two values, one odd mode per place, strict sum rule at each place.")


def rank2(m):
    m = m.copy() % 2
    r = 0
    for c in range(m.shape[1]):
        p = next((i for i in range(r, m.shape[0]) if m[i, c]), None)
        if p is None:
            continue
        m[[r, p]] = m[[p, r]]
        hit = np.nonzero(m[:, c])[0]
        for i in hit[hit != r]:
            m[i] ^= m[r]
        r += 1
        if r == m.shape[0]:
            break
    return r


def box(size, dim):
    places = list(itertools.product(range(size), repeat=dim))
    links = []
    for p in places:
        for d in range(dim):
            t = list(p)
            t[d] = (t[d] + 1) % size
            links.append((places.index(p), places.index(tuple(t)), d))
    return places, links


def local_picture(places, links):
    """Hop on link l -> X_l times signs Z_m on links that share one end, read in one fixed order.
    Returns whether the Pauli strings have the commutation pattern of the hops, and the reach."""
    e = len(links)
    share = np.zeros((e, e), np.uint8)
    for a in range(e):
        for b in range(e):
            if a != b:
                share[a, b] = len({links[a][0], links[a][1]} & {links[b][0], links[b][1]}) % 2
    half = np.triu(share)                              # half + half^T = share
    x = np.hstack([np.eye(e, dtype=np.uint8), half])   # hops
    z = np.hstack([np.zeros((e, e), np.uint8), np.eye(e, dtype=np.uint8)])   # link signs
    gens = np.vstack([x, z])
    xs, zs = gens[:, :e].astype(int), gens[:, e:].astype(int)
    comm = (xs @ zs.T + zs @ xs.T) % 2
    want = np.block([[share, np.eye(e, dtype=int)], [np.eye(e, dtype=int), np.zeros((e, e), int)]]) % 2
    return bool((comm == want).all()), rank2(gens), e, int(half.sum(1).max())


for size, dim in ((3, 2), (4, 2), (3, 3)):
    places, links = box(size, dim)
    same, rank, e, reach = local_picture(places, links)
    check(f"L1. torus {size}^{dim}: same pattern, full algebra of {e} free two-way links, short reach",
          same and rank == 2 * e and reach <= 4 * dim - 2, f"rank {rank} = 2*{e}, at most {reach} neighbours")

# a direct check with matrices: a ring of four places and four links
P0, PX, PZ = np.eye(2), np.array([[0, 1], [1, 0.0]]), np.diag([1.0, -1.0])
PY = np.array([[0, -1j], [1j, 0]])


def kron(ops):
    out = np.eye(1)
    for o in ops:
        out = np.kron(out, o)
    return out


V, E = 4, 4


def one(ops):
    full = [P0] * (V + E)
    for k, o in ops.items():
        full[k] = o
    return kron(full)


def majorana(v, second=False):
    return one({**{k: PZ for k in range(v)}, v: PY if second else PX})


parity = [one({v: PZ}) for v in range(V)]
link_x = [one({V + k: PX}) for k in range(E)]
link_z = [one({V + k: PZ}) for k in range(E)]
gauss = [parity[v] @ link_x[v] @ link_x[(v - 1) % E] for v in range(V)]      # link k joins k and k+1
proj = np.eye(2 ** (V + E), dtype=complex)
for g in gauss:
    proj = proj @ (np.eye(len(g)) + g) / 2
dim = int(round(np.trace(proj).real))
check("L2. ring of four: what the sum rule leaves has 2^4 ways, one two-way part per link", dim == 2 ** E, str(dim))
hops = [1j * majorana(k) @ link_z[k] @ majorana((k + 1) % V) for k in range(E)]
fine = all(np.allclose(h @ g, g @ h) for h in hops for g in gauss)
vals, vecs = np.linalg.eigh((proj + proj.conj().T) / 2)
basis = vecs[:, vals > 0.5]
small = [basis.conj().T @ m @ basis for m in hops + link_x]
span = [np.eye(dim, dtype=complex)]
for m in small:
    span = span + [s @ m for s in span]
rank = np.linalg.matrix_rank(np.array([s.ravel() for s in span]), tol=1e-8)
check("L3. ring of four: hops and link signs keep the sum rule and make up everything on it",
      fine and rank == dim ** 2, f"{rank} = {dim}^2 independent moves")

print(f"\n{COUNT - len(FAILED)}/{COUNT} pass")
sys.exit(1 if FAILED else 0)
