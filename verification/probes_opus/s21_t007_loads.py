"""Sprint 21, turn 7 (Opus). G3: loads instead of counts. Alice (W22) stops the signed count and not the load.

A load is a kind (an irreducible representation) of the kept symmetry G. For a closed G in U(n):
the kinds that show up in N copies of one faithful thing stay finitely many iff G is finite,
and they never stop growing iff G has a continuous turn (dimension >= 1).
Also: what is kept by the whole gate set of s21_t005_neutral_records? Only odd and even.

Run: python -B -X utf8 -W error verification/probes_opus/s21_t007_loads.py [seed]
"""
import sys
from functools import reduce
from itertools import product

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


def size_reached(elements, N):
    """Sum of d^2 over all kinds in 0..N copies = rank of the Gram matrix of sum_n chi(g^-1 h)^n."""
    X = np.einsum("aji,bjk->abik", elements.conj(), elements)
    chi = np.einsum("abii->ab", X)
    d = elements.shape[1]
    G = sum((chi/d)**n for n in range(N+1))
    return int(np.linalg.matrix_rank(G, tol=1e-7*np.linalg.norm(G, 2)))


def su2(q):
    a, b, c, d = np.moveaxis(np.asarray(q, float), -1, 0)
    return np.moveaxis(np.array([[a+1j*b, c+1j*d], [-c+1j*d, a-1j*b]]), (0, 1), (-2, -1))


def generate(gens):
    out = [np.eye(2, dtype=complex)]
    keys = {tuple(np.round(out[0], 6).ravel()+0)}
    for m in out:
        for g in gens:
            x = m@g
            k = tuple(np.round(x, 6).ravel()+0)
            if k not in keys:
                keys.add(k)
                out.append(x)
    return np.array(out)


print("--- 1. Finite or without end ---")
phi = (1+5**.5)/2
finite = {
    "8 turns (Q8)": generate([su2([0, 1, 0, 0]), su2([0, 0, 1, 0])]),
    "24 turns (2T)": generate([su2([0, 1, 0, 0]), su2([.5, .5, .5, .5])]),
    "120 turns (2I)": generate([su2([.5, .5, .5, .5]), su2([phi/2, 1/(2*phi), .5, 0])]),
}
for name, G in finite.items():
    r = [size_reached(G, N) for N in (1, 2, 4, 8, 12)]
    check(f"finite, {name}: kinds stop", r[-1] == r[-2] == len(G), f"sum of d^2 for 1, 2, 4, 8, 12 copies: {r}")

q = rng.normal(size=(420, 4))
S = su2(q/np.linalg.norm(q, axis=1, keepdims=True))
r = [size_reached(S, N) for N in range(1, 7)]
check("SU(2): one new kind with each copy", r == [sum((k+1)**2 for k in range(N+1)) for N in range(1, 7)], str(r))

th = rng.uniform(0, 2*np.pi, 160)
rot = np.moveaxis(np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]), 2, 0).astype(complex)
flip = np.diag([1., -1]).astype(complex)
O2 = np.concatenate([rot[:80], rot[80:]@flip])
r = [size_reached(O2, N) for N in range(1, 13)]
check("Alice, O(2): one new kind with each copy", r == [5]+[2+4*N for N in range(2, 13)], str(r))

print("--- 2. Alice: no signed count, but a load ---")
L = 12
lab = np.arange(-L, L+1)
Q, C = np.diag(lab.astype(float)), np.fliplr(np.eye(2*L+1))
check("a round trip turns the count over and leaves the load |q| alone",
      np.array_equal(C@Q@C.T, -Q) and np.array_equal(C@Q@Q@C.T, Q@Q) and len(set(abs(lab))) == L+1,
      f"{L+1} loads that can be told apart for up to {L} copies")
ok = True
for n, m in product(range(1, 7), repeat=2):            # characters on turns; reflections give 0 for 2_n
    x = rng.uniform(0, 2*np.pi, 20)
    lhs = 4*np.cos(n*x)*np.cos(m*x)
    ok &= np.allclose(lhs, 2*np.cos((n+m)*x)+2*np.cos((n-m)*x))
check("loads do not add: n and m give n+m or |n-m|", ok, "so |q| is no count, as W19 and W22 say")

print("--- 3. What do the gates of the neutral records keep? ---")
I2, X, Y, Z = np.eye(2), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)
kron = lambda *o: reduce(np.kron, o)
N1 = (I2-Z)/2
H = -.85*kron(X, X)-.15*kron(Y, Y)-.1*kron(Z, Z)+.075*(kron(N1, I2)+kron(I2, N1))
write = kron(I2-N1, I2, I2)+kron(N1, X, X)


def kept(gates, n):
    """Dimension of all operators that commute with every gate at every position."""
    D = 2**n
    M = np.zeros((D*D, D*D), complex)
    for g in gates:
        k = int(np.log2(len(g)))
        for i in range(n-k+1):
            G = kron(np.eye(2**i), g, np.eye(2**(n-k-i)))
            ad = np.kron(G, np.eye(D))-np.kron(np.eye(D), G.T)
            M += ad.conj().T@ad
    v, W = np.linalg.eigh(M)
    k = int((v < 1e-9*v[-1]).sum())
    P = kron(*[Z]*n).ravel()/D**.5
    one = np.eye(D).ravel()/D**.5
    B = W[:, :k]
    inside = min(np.linalg.norm(B.conj().T@P), np.linalg.norm(B.conj().T@one))
    return k, inside


res = [kept([H, write], n) for n in (3, 4)]
check("the gate set keeps nothing but odd and even", all(k == 2 and abs(p-1) < 1e-9 for k, p in res),
      f"kept operators for 3 and 4 places: {[k for k, _ in res]}, spanned by 1 and parity")
# More places: by the case n=3 the gates on three neighbors generate every even operator there (double commutant),
# so Z_i and X_i X_(i+1) for all i. These generate every even Pauli string, and only 1 and parity commute with all.
strings = np.zeros((1, 10), int)                        # 5 places, bits (x|z)
gens = [np.eye(10, dtype=int)[5+i] for i in range(5)]+[np.eye(10, dtype=int)[i]+np.eye(10, dtype=int)[i+1] for i in range(4)]
for g in gens:
    strings = np.concatenate([strings, (strings+g) % 2])
strings = np.unique(strings, axis=0)
check("5 places: Z_i and X_i X_(i+1) give all even strings", len(strings) == 2**9 and (strings[:, :5].sum(1) % 2 == 0).all(),
      f"{len(strings)} of {2**9}")
print(f"\n{len(checks)}/{len(checks)} checks passed")
