"""Sprint 23, turn 1 (Opus). P1(a): order of the whole and order place by place, for a rule that knows no places.

O_glob = ln D - S(whole).   O_loc = sum over places of (ln q - S_i) = O_glob - I,   I = what the places share.
All entropies in natural units.

Part 1  The split O_loc = O_glob - I, on random states, open and settled.
Part 2  A Haar-random step from q^N to q^(N+1) ways, from a settled start. Exact mean of what still shows place by place.
Part 3  Exact share of such rules that leave one yes-or-no with a given sharpness r:  r^2 ~ Beta(3/2, n-1), n = D/2.
Part 4  Any q: the share goes like exp(-D x K), K = relative entropy of "all alike" to the wanted state. All places together: a union bound.
        The printed exponents for 11 to 31 places are leading exponents: powers of D in front are left out.
Part 5  Growth step by step with such a rule: order of the whole climbs, and what shows dies.

Run:  python -B -X utf8 -W error s23_t001_places_global.py [seed]
"""
import sys

import numpy as np
from scipy.special import betainc, betaln, digamma

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-15]
    return float(-(p * np.log(p)).sum())


def haar_state(D):
    v = rng.normal(size=D) + 1j * rng.normal(size=D)
    return v / np.linalg.norm(v)


def place(psi, i, q, N):
    """State of place i. psi may carry one more index at the end, for what lies outside."""
    m = np.moveaxis(psi.reshape([q] * N + [-1]), i, 0).reshape(q, -1)
    return m @ m.conj().T


def page(m, n):
    """Exact mean entropy of m levels in a random settled state of m n ways, m <= n (Page 1993; proved by Foong and Kanno 1994)."""
    return digamma(m * n + 1) - digamma(n + 1) - (m - 1) / (2 * n)


# ---------------------------------------------------------------- 1
print("--- 1. The split")
worst, least = 0., 9.
for q, N, out in ((2, 5, 1), (2, 5, 4), (2, 5, 32), (3, 3, 1), (3, 3, 9)):
    psi = haar_state(q ** N * out)
    whole = psi.reshape(q ** N, out)
    S = entropy(whole @ whole.conj().T)
    each = [entropy(place(psi, i, q, N)) for i in range(N)]
    rho = whole @ whole.conj().T
    product = place(psi, 0, q, N)
    for i in range(1, N):
        product = np.kron(product, place(psi, i, q, N))
    w, v = np.linalg.eigh(product)
    shared = -S - np.real(np.trace(rho @ (v * np.log(w)) @ v.conj().T))              # relative entropy of the state to the product of its places
    glob, loc = N * np.log(q) - S, N * np.log(q) - sum(each)
    worst, least = max(worst, abs(loc - (glob - shared))), min(least, loc, shared)
check("O_loc = O_glob - I, with I >= 0 and O_loc >= 0. So what shows never exceeds the order of the whole", worst < 1e-10 and least > -1e-12, f"off by at most {worst:.0e}")

# ---------------------------------------------------------------- 2
print("--- 2. A step that knows no places")
rows, ok_mean, ok_small = [], True, True
for q, N, runs in ((2, 3, 4000), (2, 6, 800), (2, 9, 150), (3, 3, 1500), (3, 5, 200)):
    D = q ** (N + 1)
    got = [sum(np.log(q) - entropy(place(psi, i, q, N + 1)) for i in range(N + 1)) for psi in (haar_state(D) for _ in range(runs))]
    exact = (N + 1) * (np.log(q) - page(q, q ** N))
    first = (N + 1) * (q * q - 1) / (2 * D)
    err = np.std(got) / runs ** .5
    ok_mean &= abs(np.mean(got) - exact) < 4.5 * err
    ok_small &= abs(exact / first - 1) < 1.2 * q ** 2 / D ** 1.
    rows.append(f"q={q}, {N + 1} places: {np.mean(got):.2e} of {(N + 1) * np.log(q):.2f} (exact {exact:.2e})")
check("The mean of O_loc is (N+1)(ln q - Page), as calculated", ok_mean, "; ".join(rows))
check("To leading order that is (N+1)(q^2-1)/(2D). The order of the whole is (N+1) ln q, all that it can be", ok_small)
share = lambda q, N: (np.log(q) - page(q, float(q) ** N)) / np.log(q)
slope = np.log(share(2, 20) / share(2, 10)) / 10
check("So O_loc/O_glob falls by the factor q with each new place", abs(slope + np.log(2)) < 1e-3, f"{slope:.4f} per place, ln 2 = {np.log(2):.4f}. At 20 places {share(2, 19):.1e}")

# ---------------------------------------------------------------- 3
print("--- 3. How rare are the rules that leave one place sharp? Exact, q = 2")


def tail(r, n):
    """Share of random settled states of 2n ways in which a given yes-or-no has a Bloch vector longer than r. Density of r: r^2 (1-r^2)^(n-2)."""
    return betainc(n - 1, 1.5, 1 - r * r)


n, runs = 16, 40000
psi = rng.normal(size=(runs, 2, n)) + 1j * rng.normal(size=(runs, 2, n))
psi /= np.linalg.norm(psi, axis=(1, 2), keepdims=True)
rho = np.einsum("aik,ajk->aij", psi, psi.conj())
length = np.sqrt(np.maximum(0, 2 * np.einsum("aij,aji->a", rho, rho).real - 1))
pulls = [(np.mean(length > r) - tail(r, n)) / np.sqrt(tail(r, n) * (1 - tail(r, n)) / runs) for r in (.1, .2, .3, .4, .5)]
check("The share with a Bloch vector longer than r is the incomplete Beta function I_(1-r^2)(n-1, 3/2)", max(map(abs, pulls)) < 4, "off by " + ", ".join(f"{p:+.1f}" for p in pulls) + " standard errors")
r = .5
kept = np.log(2) + sum(p * np.log(p) for p in ((1 + r) / 2, (1 - r) / 2))
line = [(N, tail(r, 2. ** N)) for N in (3, 5, 7, 9)]
check("It is (1-r^2)^(D/2) up to powers of D: with each new place the exponent doubles", all(abs(np.log(p) / (2 ** N * np.log(1 - r * r)) - 1) < 6 * N / 2 ** N for N, p in line),
      f"for r = 1/2, which keeps {kept:.2f} of 0.69: " + ", ".join(f"{N + 1} places {p:.0e}" for N, p in line))

# ---------------------------------------------------------------- 4
print("--- 4. Any q, all places")
# density of the q weights l_i: prod l_i^(n-q) x prod (l_i - l_j)^2. So the exponent is n sum ln(q l_i) = -D x K(1/q || l), D = q n
q = 3
target = np.array([.5, .3, .2])
K = float(np.mean(np.log(1 / q / target)))
got = []
for n_ in (50, 100, 200, 400):                                                           # ratio of the density at the target and at the even point nearby, both exact up to a common factor
    even = np.array([1 / 3 + .01, 1 / 3, 1 / 3 - .01])
    dens = lambda l: (n_ - q) * np.log(l).sum() + 2 * sum(np.log(abs(l[i] - l[j])) for i in range(q) for j in range(i))
    got.append(-(dens(target) - dens(even)) / (q * n_))
check("For q = 3 the logarithm of the share, over D, goes to K = relative entropy of 'all alike' to the wanted state", abs(got[-1] - K) < .02 and abs(got[-1] - K) < abs(got[0] - K), ", ".join(f"{g:.3f}" for g in got) + f" -> {K:.3f}")


def least_K(delta):
    """q = 2: smallest K among states of one place that show at least delta of order. There r is fixed by delta."""
    lo, hi = 0., 1 - 1e-12
    for _ in range(80):
        mid = (lo + hi) / 2
        f = np.log(2) + (1 + mid) / 2 * np.log((1 + mid) / 2) + (1 - mid) / 2 * np.log((1 - mid) / 2)
        lo, hi = (mid, hi) if f < delta else (lo, mid)
    return lo


bound = lambda N, eps: (N + 1) * tail(least_K(eps * np.log(2)), 2. ** N)                    # O_loc >= eps (N+1) ln 2 needs one place at least with eps ln 2
runs, N, eps = 3000, 6, .06
hits = np.mean([sum(np.log(2) - entropy(place(p, i, 2, N + 1)) for i in range(N + 1)) >= eps * (N + 1) * np.log(2) for p in (haar_state(2 ** (N + 1)) for _ in range(runs))])
check("If the places keep the share eps of all order, one place at least keeps eps. So the share of such rules is at most (N+1) x that of part 3", hits <= bound(N, eps) < .1, f"{N + 1} places, eps = {eps}: {hits:.4f} seen, bound {bound(N, eps):.2f}")
tenth = [(N, np.log10(N + 1) + ((2. ** N - 1) * np.log(1 - least_K(.1 * np.log(2)) ** 2)) / np.log(10)) for N in (10, 20, 30)]
check("Rules that keep a tenth of the order place by place, among all rules: the number of zeros doubles with each place", all(900 < b[1] / a[1] < 1100 for a, b in zip(tenth, tenth[1:])) and tenth[1][1] < -1e4,
      ", ".join(f"{N + 1} places: 10^({x:.1e})" for N, x in tenth))

# ---------------------------------------------------------------- 5
print("--- 5. Growth step by step")
psi, table = haar_state(2), []
for N in range(1, 10):                                                                  # one place more per step, each step a new random isometry. Its columns are never needed: a settled state goes to a random settled state
    grown = np.kron(psi, np.array([1, 0]))                                               # the new place comes in settled ...
    v = haar_state(2 ** (N + 1))                                                        # ... and the step is a reflection that takes `grown` to a random state. Any other completion gives the same state
    u = grown - v * np.exp(1j * np.angle(np.vdot(v, grown)))
    u /= np.linalg.norm(u)
    psi = grown - 2 * u * np.vdot(u, grown)
    table.append((N + 1, (N + 1) * np.log(2), sum(np.log(2) - entropy(place(psi, i, 2, N + 1)) for i in range(N + 1))))
check("Order of the whole climbs by ln 2 per step, and what shows goes to nothing", table[-1][1] > 6.9 and table[-1][2] < .05 and abs(np.linalg.norm(psi) - 1) < 1e-12, ", ".join(f"{a}: {b:.1f}/{c:.3f}" for a, b, c in table[::2]))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
