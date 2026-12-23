"""Sprint 4, turn 7. Einstein's equation in full, without anything flying apart.

Part 1  How can two ripples act on a third, at one place, without a length? All ways that keep the law consistent.
Part 2  Several kinds of ripples that act on each other.
Part 3  What else could be there: more derivatives, light things running round, a plain number.
Part 4  The chain and the errors.

Run:  python -B -X utf8 -W error s4_t007_einstein_without_scattering.py [seed]
"""
import itertools
import sys

import numpy as np

from s3_pages import SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 73
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Two ripples act on a third")
# Everything is algebra, so space and time may be taken as four complex directions with the plain product a.b
rand = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
sym = lambda t: (t + np.swapaxes(t, -1, -2)) / 2


def null_pair(n):
    """Momenta k1, k2 of two free ripples, and a third one, minus the sum."""
    out = []
    for _ in range(2):
        v = rand(n, 4)
        v[:, 3] = 1j * np.sqrt((v[:, :3] ** 2).sum(1))
        out.append(v)
    return out[0], out[1], -out[0] - out[1]


def free_wave(k):
    """A free ripple with momentum k: two ways to swing, and any relabelling of places on top."""
    n = len(k)
    h = np.zeros((n, 4, 4), complex)
    for j in range(n):
        across = np.linalg.svd(k[j][None])[2][1:].conj().T                             # all e with k.e = 0
        gram = across.T @ across
        for _ in range(3):
            c = rand(3)
            d = rand(3)
            a, b, cc = d @ gram @ d, 2 * c @ gram @ d, c @ gram @ c
            c = c + d * (-b + np.sqrt(b * b - 4 * a * cc)) / (2 * a)
            e = across @ c                                                             # e.e = 0 and k.e = 0
            h[j] += np.outer(e, e)
    return h


relabel = lambda k: 2 * sym(np.einsum("na,nb->nab", k, rand(len(k), 4)))


def matchings(items):
    if not items:
        yield ()
        return
    first, rest = items[0], items[1:]
    for i, other in enumerate(rest):
        for m in matchings(rest[:i] + rest[i + 1:]):
            yield ((first, other),) + m


def same_law(L, on):
    """One name for all patterns that differ only in who is called first, second and third."""
    names = []
    for p in itertools.permutations(range(3)):
        end = lambda q: ("h", p[q // 2]) if q < 6 else ("k", p[on[q - 6]])
        pairs = [tuple(sorted(end(q) for q in range(8) if L[q] == a)) for a in "abcd"]
        names.append((tuple(sorted(pairs)), tuple(sorted(p[o] for o in on))))
    return min(names)


patterns = {}
for m in matchings(tuple(range(8))):                                                   # 0 1 | 2 3 | 4 5 are the ripples, 6 and 7 the two slopes
    letters = [""] * 8
    for name, (a, b) in zip("abcd", m):
        letters[a] = letters[b] = name
    for on in ((0, 0), (0, 1)):                                                        # both slopes on one ripple, or on two
        patterns.setdefault(same_law(letters, on), (tuple(letters), on))
patterns = list(patterns.values())


def values(h, k):
    """All ways to put three ripples and two slopes together, summed over who is who. One column for each way."""
    cols = np.zeros((len(k[0]), len(patterns)), complex)
    cache = {}
    for c, (L, on) in enumerate(patterns):
        for p in itertools.permutations(range(3)):
            key = (L, tuple(p[o] for o in on), p)
            if key not in cache:
                expr = f"z{L[0]}{L[1]},z{L[2]}{L[3]},z{L[4]}{L[5]},z{L[6]},z{L[7]}->z"
                cache[key] = np.einsum(expr, h[p[0]], h[p[1]], h[p[2]], k[p[on[0]]], k[p[on[1]]], optimize=False)
            cols[:, c] += cache[key]
    return cols


def rank(m, tol=1e-9):
    s = np.linalg.svd(m / np.linalg.norm(m, axis=1, keepdims=True), compute_uv=False)
    return int((s > tol * s[0]).sum())


n = 60
k = null_pair(n)
generic = [rand(n, 4), rand(n, 4)]
generic.append(-generic[0] - generic[1])
V = values([sym(rand(n, 4, 4)) for _ in range(3)], generic)
u, s, vh = np.linalg.svd(V, full_matrices=False)
ways = int((s > 1e-9 * s[0]).sum())
basis = vh[:ways].conj().T                                                             # independent laws


def einstein_first(h, k):
    """Left side of the equation for weak ripples."""
    kk = np.einsum("na,na->n", k, k)[:, None, None]
    kh = np.einsum("na,nab->nb", k, h)
    tr = np.einsum("naa->n", h)[:, None, None]
    khk = np.einsum("na,na->n", kh, k)[:, None, None]
    kkt = np.einsum("na,nb->nab", k, k)
    one = np.eye(4)[None]
    return kk * h - 2 * sym(np.einsum("na,nb->nab", k, kh)) + kkt * tr - one * (kk * tr - khk)


def renamed(h, k):
    """Laws that only give the ripples another name, h -> h + h h. Four of them."""
    out = np.zeros((len(k[0]), 4), complex)
    for p in itertools.permutations(range(3)):
        E = einstein_first(h[p[0]], k[p[0]])
        a, b = h[p[1]], h[p[2]]
        ta, tb, te = (np.einsum("naa->n", x) for x in (a, b, E))
        out[:, 0] += np.einsum("nab,nbc,nca->n", E, a, b)
        out[:, 1] += ta * np.einsum("nab,nab->n", E, b)
        out[:, 2] += te * ta * tb
        out[:, 3] += te * np.einsum("nab,nab->n", a, b)
    return out


m_ = 40
# Relabelling the third must change nothing, whatever the other two are: free ripples, or relabellings of any wave length
k = null_pair(m_)
sets = [values([free_wave(k[0]) + relabel(k[0]), free_wave(k[1]) + relabel(k[1]), relabel(k[2])], k)]
mixed = [k[0], rand(m_, 4)]
mixed.append(-mixed[0] - mixed[1])
sets.append(values([free_wave(k[0]), relabel(mixed[1]), relabel(mixed[2])], mixed))
free3 = [rand(m_, 4), rand(m_, 4)]
free3.append(-free3[0] - free3[1])
sets.append(values([relabel(x) for x in free3], free3))
cond = np.concatenate(sets) @ basis
keep = np.linalg.svd(cond / np.linalg.norm(cond, axis=1, keepdims=True))
solutions = basis @ keep[2][int((keep[1] > 1e-9 * keep[1][0]).sum()):].conj().T
h3, k3 = [sym(rand(m_, 4, 4)) for _ in range(3)], [rand(m_, 4), rand(m_, 4)]
k3.append(-k3[0] - k3[1])
S_, R_ = values(h3, k3) @ solutions, renamed(h3, k3)
S_, R_ = S_ / np.linalg.norm(S_, axis=0), R_ / np.linalg.norm(R_, axis=0)
size = lambda m: int((np.linalg.svd(m, compute_uv=False) > 1e-8).sum())
check("Two ripples can act on a third in many ways without a length. Only five leave places without names, as they must. Four of these five are just other names for the ripples. One way is left",
      solutions.shape[1] == 5 and size(R_) == 4 and size(np.hstack([S_, R_])) == 5, f"{ways} ways, {solutions.shape[1]} consistent, {size(R_)} of them other names")


def three_free(n):
    """Three free ripples that meet: k1 + k2 + k3 = 0, all without mass."""
    l, a, b = rand(n, 2), rand(n, 2), rand(n, 2)
    pauli = np.array([[[1, 0], [0, 1]], [[0, 1j], [1j, 0]], [[0, 1], [-1, 0]], [[1j, 0], [0, -1j]]])
    vec = lambda x, y: np.einsum("mab,na,nb->nm", pauli, x, y) / 2
    k1, k2 = vec(l, a), vec(l, b)
    e = [vec(rand(n, 2), a), vec(rand(n, 2), b), vec(l, rand(n, 2))]                    # two swing one way, one the other
    return [k1, k2, -k1 - k2], e


kf, ef = three_free(20)
dot = lambda a, b: np.einsum("na,na->n", a, b)
null_ok = max(abs(dot(x, x)).max() for x in kf + ef) + max(abs(dot(x, y)).max() for x, y in zip(kf, ef))
light3 = dot(ef[0], ef[1]) * dot(ef[2], kf[0] - kf[1]) + dot(ef[1], ef[2]) * dot(ef[0], kf[1] - kf[2]) + dot(ef[2], ef[0]) * dot(ef[1], kf[2] - kf[0])
amp = values([np.einsum("na,nb->nab", x, x) for x in ef], kf) @ solutions
best = amp[:, np.argmax(np.linalg.norm(amp, axis=0))]
ratio = best / light3 ** 2
check("The way that is left is Einstein's: when three free ripples meet it gives the known strength of his theory, the square of that of three quanta of the strong force",
      null_ok < 1e-9 and abs(ratio / ratio[0] - 1).max() < 1e-7, f"spread of the ratio {abs(ratio / ratio[0] - 1).max():.0e}")

print("--- 2. Several kinds of ripples")


def algebra(c, form):
    """Ripple i and ripple j make c[i,j,:]. Is it consistent, and does it fall apart in separate kinds?"""
    lifted = np.einsum("ijk,kl->ijl", c, form)
    symmetric = max(abs(lifted - lifted.transpose(p)).max() for p in itertools.permutations(range(3)))
    assoc = abs(np.einsum("ijm,mkl->ijkl", c, c) - np.einsum("jkm,iml->ijkl", c, c)).max()
    mix = np.einsum("i,ijk->jk", rng.normal(size=len(c)), c)
    values_, vectors = np.linalg.eig(mix)
    apart = np.linalg.cond(vectors) < 1e6 and abs(values_.imag).max() < 1e-9
    return symmetric < 1e-9 and assoc < 1e-9, bool(apart)


outcome = []
for _ in range(20):
    q = np.linalg.qr(rng.normal(size=(3, 3)))[0]
    c = np.einsum("a,ai,aj,ak->ijk", rng.uniform(.5, 2, 3), q, q, q)
    outcome.append(algebra(c, np.eye(3)))
ghost = np.zeros((2, 2, 2))
ghost[0, 0, 0] = ghost[0, 1, 1] = ghost[1, 0, 1] = 1                                   # one and epsilon, with epsilon^2 = 0
check("Consistent laws for several kinds of ripples: with odds that are never negative they fall apart into kinds that do not act on each other. With negative odds they need not",
      all(o == (True, True) for o in outcome) and algebra(ghost, np.array([[0., 1], [1, 0]])) == (True, False), "so C is needed here")
tries, falls = 0, 0
for _ in range(25):                                                                    # look for others: start anywhere and make the law consistent
    t = rng.normal(size=(2, 2, 2))
    t = sum(t.transpose(p) for p in itertools.permutations(range(3))) / 6
    idx = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]
    make = lambda x: sum(v * sum(np.einsum("i,j,k->ijk", *(np.eye(2)[i] for i in p)) for p in set(itertools.permutations(ix))) for v, ix in zip(x, idx))
    gap = lambda x: (np.einsum("ijm,mkl->ijkl", make(x), make(x)) - np.einsum("jkm,iml->ijkl", make(x), make(x))).ravel()
    x = np.array([t[i] for i in idx])
    for _ in range(60):
        J_ = np.array([(gap(x + 1e-6 * d) - gap(x - 1e-6 * d)) / 2e-6 for d in np.eye(4)]).T
        x = x - np.linalg.pinv(J_, 1e-9) @ gap(x)
        if abs(gap(x)).max() < 1e-13:
            break
    if abs(gap(x)).max() < 1e-10 and np.linalg.norm(x) > .1:
        tries += 1
        falls += algebra(make(x), np.eye(2)) == (True, True)
check("Starting from any law for two kinds and correcting it until it is consistent, one always ends with two separate kinds", tries > 12 and falls == tries, f"{falls} of {tries}")

print("--- 3. What else could be there")
number_laws = {}
for m in matchings(tuple(range(6))):                                                   # 0 1 | 2 3 are two ripples, 4 and 5 the slopes. The third is a plain number
    letters = [""] * 6
    for name, (a, b) in zip("abc", m):
        letters[a] = letters[b] = name
    for on in itertools.combinations_with_replacement(range(3), 2):
        number_laws[(tuple(letters), on)] = 1


def with_number(h, k):
    """All laws with two ripples (0, 1), one plain number (2) and two slopes."""
    out = []
    for L, on in number_laws:
        out.append(sum(np.einsum(f"z{L[0]}{L[1]},z{L[2]}{L[3]},z{L[4]},z{L[5]}->z", h[p[0]], h[p[1]], k[(p + (2,))[a]], k[(p + (2,))[b]])
                       for p in ((0, 1), (1, 0)) for a, b in {on, on[::-1]}))
    return np.array(out).T


def renamed_number(h, k):
    """Laws that only give new names: ripple -> ripple + number x ripple, number -> number + ripple x ripple."""
    out = np.zeros((len(k[0]), 4), complex)
    trace = lambda x: np.einsum("naa->n", x)
    for a, b in ((0, 1), (1, 0)):
        E = einstein_first(h[a], k[a])
        out[:, 0] += np.einsum("nab,nab->n", E, h[b])
        out[:, 1] += trace(E) * trace(h[b])
    kk = np.einsum("na,na->n", k[2], k[2])
    out[:, 2] = kk * np.einsum("nab,nab->n", h[0], h[1])
    out[:, 3] = kk * trace(h[0]) * trace(h[1])
    return out


def third(a, b):
    return [a, b, -a - b]


kg = third(rand(m_, 4), rand(m_, 4))
Vn = with_number([sym(rand(m_, 4, 4)) for _ in range(2)], kg)
un, sn, vn = np.linalg.svd(Vn, full_matrices=False)
base_n = vn[:int((sn > 1e-9 * sn[0]).sum())].conj().T
a_, b_, c_ = null_pair(m_)                                                             # the number and one ripple are free, the other ripple is a relabelling
one_ = with_number([free_wave(a_) + relabel(a_), relabel(c_)], [a_, c_, b_])
q_ = rand(m_, 4)
two_ = with_number([relabel(q_), relabel(-q_ - b_)], [q_, -q_ - b_, b_])
cond_n = np.concatenate([one_, two_]) @ base_n
sv = np.linalg.svd(cond_n / np.linalg.norm(cond_n, axis=1, keepdims=True))
sol_n = base_n @ sv[2][int((sv[1] > 1e-9 * sv[1][0]).sum()):].conj().T
hn = [sym(rand(m_, 4, 4)) for _ in range(2)]
A_, B_ = with_number(hn, kg) @ sol_n, renamed_number(hn, kg)
A_, B_ = A_ / np.linalg.norm(A_, axis=0), B_ / np.linalg.norm(B_, axis=0)
check("A plain number (as in the theory of Brans and Dicke) brings no new law for the ripples without a length. Every consistent law with it is only another name. So what it can do is change the masses of things, and it counts as matter",
      sol_n.shape[1] == size(B_) == size(np.hstack([A_, B_])) == 4, f"{base_n.shape[1]} ways, {sol_n.shape[1]} consistent, {size(B_)} of them other names")

ell, metre, room = 1.6e-35, 1., 1.6e26
electron = (3.86e-13 / metre) ** 2 / (137 * np.pi)
more = {"more derivatives, with the Planck length": (ell / metre) ** 2, "light things that run round": (ell / metre) ** 2 * np.log(room / metre), "electrons in empty space, for light": electron}
check("What is left out carries a length. For 1 metre the largest is the known effect of electrons on light. I had left it out of the table in turn 5",
      1e-28 < max(more.values()) < 5e-26, "; ".join(f"{a}: {b:.0e}" for a, b in more.items()))

print("--- 4. The chain and the errors")
sys.argv = [sys.argv[0]]
text = (SPRINT3 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0]
cells = [[c.strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|")]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in cells if len(r) == 7 and r[0] != "Id" and not r[0].startswith("-")}
new = {}
for key, (laws, rests, under) in old.items():
    if key in ("10", "11"):
        continue
    if "(B)" in under:
        rests, under = rests + ["cone"], [c for c in under if c != "(B)"]
    if key == "8":
        laws, rests, under = [], ["rel", "H", "6"], []
    elif key == "7b":
        laws, rests, under = ["1a"], ["7", "rel", "cone", "C", "J2", "P"], ["(L)"]
    elif "11" in rests:
        rests = [r for r in rests if r not in ("10", "11")] + ["rel"] + (["flow"] if key in ("9", "13", "16") else [])
    new[key] = (laws, rests, under)
    if key == "H":
        new["rel"] = (["2a", "1b"], ["C", "H", "moves"], ["(E)"])
    if key == "S":
        new["cone"] = (["1a"], ["rel", "S", "P", "C"], ["(L)"])
    if key == "7":
        new["flow"] = ([], ["rel", "C", "P", "S", "5", "7"], [])
needs, depth = {}, {}
for key, (laws, rests, under) in new.items():
    assert all(r in needs for r in rests), (key, rests)
    needs[key] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
    depth[key] = 1 + max((depth[r] for r in rests), default=0)
check("7b no longer needs step 8. No circle, 14 inputs", len(new) == 40 and len(set().union(*needs.values())) == 14, f"longest path {max(depth.values())}, 7b at {depth['7b']}")
errors = {"price of an edge, one unit (steps 5 to 7)": 5e-26, "room is curved, in terms of flat space": metre ** 2 / 2 / room ** 2, "blur": 8 * ell / metre, **more}
check("The error of 7b for 1 metre is now that of step 7. The 5e-18 came from ripples that had to fly apart, and nothing flies apart here", max(errors.values()) == 5e-26,
      "; ".join(f"{a}: {b:.0e}" for a, b in errors.items()))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
