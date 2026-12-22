"""Three selection results re-priced on the kept-record scale of record_scale.md.

Usage: python verify_record_scale.py [ring] [lattice] [growth] [r2]   (default: all)
"""
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import permutations
from math import ceil, log2

import numpy as np

from verify_order_replay import central_call, cyclic, derived
from verify_routing import radius_floor, volume


def hop_bits(n):
    """One station's record for one call: its forward and backward next hop."""
    return ceil(2*log2(n-1))


# ---------------------------------------------------------------- ring
class Rosters:
    """Independent search of the pending.md grammar. State = (links, sealed)."""

    def __init__(self, n, a, b, v, joint=True, order="inclusion", per_list=False):
        self.n, self.a, self.b, self.v = n, a, b, v
        self.joint, self.order, self.per_list = joint, order, per_list
        self.pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        self.m = len(self.pairs)
        size = 1 << self.m
        self.deg = np.zeros((size, n), dtype=np.int64)
        for k, (i, j) in enumerate(self.pairs):
            on = (np.arange(size) >> k) & 1
            self.deg[:, i] += on
            self.deg[:, j] += on
        self.reads = np.array([self.closure(g) for g in range(size)], dtype=np.int64)
        self.count = np.array([int(r).bit_count() for r in self.reads])
        bits = self.m+n
        idx = np.arange(1 << bits)
        self.links, self.seals, self.bits = idx & (size-1), idx >> self.m, bits
        self.nlinks = np.array([int(x).bit_count() for x in self.links])
        self.nseals = np.array([int(x).bit_count() for x in self.seals])

    def closure(self, g):
        comp = list(range(self.n))
        for k, (i, j) in enumerate(self.pairs):
            if g >> k & 1:
                old, new = comp[i], comp[j]
                comp = [new if c == old else c for c in comp]
        return sum(1 << k for k, (i, j) in enumerate(self.pairs) if comp[i] == comp[j])

    def reserve(self, d):
        return 1 + ((d > 2) if self.joint else d % 2)

    def winners(self, g, sealed):
        frozen_links = sum(1 << k for k, (i, j) in enumerate(self.pairs)
                           if sealed >> i & 1 or sealed >> j & 1)
        legal = ((self.links & (g | frozen_links)) == 0) & ((self.seals & sealed) == 0)
        after = self.links | g
        cost = self.a*self.nlinks.astype(np.int64)
        gain = 2*(self.count[after]-self.count[g])
        for s in range(self.n):
            on = (self.seals >> s & 1).astype(bool)
            d = self.deg[after, s]
            legal &= ~on | (d >= 2)
            cost = cost + np.where(on, self.b*self.reserve(d), 0)
            worth = np.where(d <= 2, 1, 1 << np.maximum(d-1, 0)) if self.per_list else 1
            gain = gain + np.where(on, worth, 0)
        enough = legal & (gain > 0) & (self.v*gain >= cost)
        # covered[B]: some proper part of B already suffices.
        covered = np.zeros(1 << self.bits, dtype=bool)
        idx = np.arange(1 << self.bits)
        reach = enough.copy()
        for k in range(self.bits):
            has = (idx >> k & 1).astype(bool)
            reach[has] |= reach[idx[has] ^ (1 << k)]
        for k in range(self.bits):
            has = (idx >> k & 1).astype(bool)
            covered[has] |= reach[idx[has] ^ (1 << k)]
        prime = np.flatnonzero(enough & ~covered)
        if not len(prime):
            return []
        if self.order == "ratio":
            best = max(Fraction(int(gain[p]), int(cost[p])) if cost[p] else Fraction(10**9)
                       for p in prime)
            return [int(p) for p in prime
                    if (Fraction(int(gain[p]), int(cost[p])) if cost[p] else Fraction(10**9)) == best]
        # An audit is identified by station and exact roster.
        profile = []
        for p in prime:
            new, seal = int(after[p]), int(self.seals[p])
            audits = frozenset((s, frozenset(k for k, e in enumerate(self.pairs)
                                             if s in e and new >> k & 1))
                               for s in range(self.n) if seal >> s & 1)
            profile.append((int(self.reads[new] & ~self.reads[g]), audits, int(cost[p]), int(p)))
        profile = sorted(profile, key=lambda t: t[2])
        keep = []
        for r, u, c, p in profile:
            beaten = any(c2 <= c and r2 | r == r2 and u2 >= u and (c2 < c or r2 != r or u2 != u)
                         for r2, u2, c2, _ in profile if c2 <= c)
            if not beaten:
                keep.append(p)
        return keep

    def explore(self):
        todo, seen = [(0, 0)], set()
        done, unfinished, split = set(), 0, 0
        full, whole = (1 << self.n)-1, (1 << self.m)-1
        while todo:
            state = todo.pop()
            if state in seen:
                continue
            seen.add(state)
            g, sealed = state
            nxt = self.winners(g, sealed)
            todo += [(g | int(self.links[p]), sealed | int(self.seals[p])) for p in nxt]
            if not nxt:
                if sealed != full:
                    unfinished += 1
                elif self.reads[g] != whole:
                    split += 1
                else:
                    done.add(g)
        shapes = {}
        for g in done:
            key = tuple(sorted(self.deg[g].tolist()))
            shapes[key] = shapes.get(key, 0)+1
        cyclic_seen = any(bin(g).count("1") > self.n-self.components(g) for g, _ in seen)
        return dict(states=len(seen), complete=len(done), shapes=shapes,
                    unfinished=unfinished, split=split, any_cycle=cyclic_seen)

    def components(self, g):
        comp = list(range(self.n))
        for k, (i, j) in enumerate(self.pairs):
            if g >> k & 1:
                old, new = comp[i], comp[j]
                comp = [new if c == old else c for c in comp]
        return len(set(comp))


def run_rosters(job):
    return Rosters(*job).explore()


def ring():
    published = {(5, 1, 2, 3, False): (4053, 37, 205), (5, 1, 2, 3, True): (3313, 12, 180),
                 (5, 2, 2, 2, True): (1011, 0, 125), (5, 2, 2, 3, True): (1883, 12, 160)}
    # Five stations: each end records its partner, a = 2*log2(4) = 4, b = 1, v = 1/theta.
    charged = [(5, 4, 1, v, True, order) for order in ("inclusion", "ratio") for v in (1, 2, 3)]
    free = [(5, 0, 1, 1, True, order, per_list)
            for order in ("inclusion", "ratio") for per_list in (False, True)]
    strict = [(5, 4, 1, 1, True, order, True) for order in ("inclusion", "ratio")]
    jobs = list(published)+charged+free+strict
    with ProcessPoolExecutor(max_workers=4) as pool:
        out = dict(zip(jobs, pool.map(run_rosters, jobs)))
    print("RING. Control: an independent search reproduces the published five-station counts.")
    for job, want in published.items():
        r = out[job]
        assert (r["states"], r["complete"], r["unfinished"]) == want, (r, want)
        print(f"  (a,b,v)={job[1:4]} joint={job[4]}: {want}")
    print("Band b+a/2 <= v < 2b with b=1 needs a < 2, whatever v is.")
    for n in (4, 5, 6, 10, 100):
        print(f"  n={n}: a link recorded at both ends costs {2*log2(n-1):.2f} bits, "
              f"at one end {log2(n-1):.2f}")
    assert all(2*log2(n-1) > 2 for n in range(4, 2000))
    # One question per roster: at theta = 1, v = b, so v < b + a/2 for ANY a > 0 and no
    # prime step closes a cycle (routing.md, section 1, first case). The search agrees.
    for job in charged:
        print(f"  link 4 bits, {job[5]:9s} theta=1/{job[3]}:", out[job])
        assert out[job]["any_cycle"] == (job[3] >= 3)
    for job in free:
        name = "each proposed list is a question" if job[6] else "one question per roster"
        print(f"  links free, {job[5]:9s} {name}:", out[job])
        assert (set(out[job]["shapes"]) == {(2,)*5}) == (not job[6])
    # Counting every proposed list, cycles do close, but the ring never completes.
    for job in strict:
        print(f"  link 4 bits, {job[5]:9s} each proposed list is a question:", out[job])
        assert out[job]["any_cycle"] and set(out[job]["shapes"]) == {(4,)*5}


# ------------------------------------------------------------- lattice
def profile_4p(p, perm, a):
    """Worst delay and total delay over all (source, target), source column 0."""
    mask = (1 << p)-1

    def shift(m, d):
        return ((m << d) & mask) | (m >> (p-d))
    worst = total = 0
    for x in range(4):
        rows = [0]*4
        rows[x] = 1
        depth, left = 0, 4*p-1
        while left:
            nxt = rows.copy()
            for i, m in enumerate(rows):
                nxt[(i+1) % 4] |= shift(m, 1)
                nxt[(i-1) % 4] |= shift(m, p-1)
                nxt[perm[i]] |= shift(m, a)
                nxt[i] |= shift(rows[perm[i]], p-a)
            rows = nxt
            depth += 1
            total += left                    # everyone still missing waits one more hop
            left = 4*p-sum(m.bit_count() for m in rows)
        worst = max(worst, depth)
    return worst, Fraction(total, 4)         # mean over the four source rows


def tree_floor(n, degree=4):
    """Least worst delay and least total delay from one source at this degree."""
    seen, layer, r, total = 1, degree, 0, 0
    while seen < n:
        r += 1
        new = min(layer, n-seen)
        total += r*new
        seen += new
        layer *= degree-1
    return r, total


def lattice():
    p, n = 307, 1228
    c = hop_bits(n)
    best = {}
    for perm in permutations(range(4)):
        k = len(derived(perm, cyclic(4)))
        for a in range(p):
            w, t = profile_4p(p, perm, a)
            old = best.get(k, (10**9, 10**9))
            best[k] = min(old[0], w), min(old[1], t)
    assert {k: v[0] for k, v in best.items()} == {1: 25, 2: 18, 12: 13}
    floor_w, floor_t = tree_floor(n)
    start_w, start_t = n//2, sum(min(i, n-i) for i in range(n))
    # Every other call has at least p order effects (order_replay.md, section 4).
    rows = [("commuting", 0, *best[1]), ("one-bit", 1, *best[2]),
            ("12 effects", 4, *best[12]), (">=307 effects (bound)", 9, floor_w, floor_t)]
    print(f"LATTICE, n={n}. A call costs each station {c} bits. Every rival call is covered.")
    for title, col, start in (("worst-delay promises", 2, start_w),
                              ("per-recipient delay promises", 3, start_t)):
        print(f" Gain counted as {title}:")
        gains = [(name, bits, start-row[col-2]) for name, bits, *row in rows]
        for holders, label in ((n, "every station can replay"), (1, "one holder can replay")):
            score = {name: Fraction(g)/(c+Fraction(holders*bits, n)) for name, bits, g in gains}
            pair = Fraction(start)/(2*c)
            top = max(score, key=score.get)
            assert score[top] > pair
            flat = top == "commuting"
            # The last entry is an upper bound. When flat loses, attained calls must beat it.
            assert flat or min(score["one-bit"], score["12 effects"]) > score["commuting"]
            print(f"  {label}: commuting {'wins' if flat else 'loses'}; " +
                  ", ".join(f"{k} {float(s):.3f}" for k, s in score.items()))
        need = max(Fraction(c)*(g-gains[0][2])/(gains[0][2]*bits) for _, bits, g in gains[1:])
        print(f"  commuting wins once more than {float(need):.4f} of stations hold the "
              f"replay promise ({int(need*n)+1} of {n})")
    print(f" Inclusion order: commuting guarantees deadlines from 25 at {c} bits, one-bit from 18 at "
          f"{c+1}. Neither beats the other, so both stay eligible.")
    # Second step at n=1228: can ANY further call repay its own record?
    assert best[1][0]-tree_floor(n, 6)[0] < c
    print(f" Next call: at most {best[1][0]-tree_floor(n, 6)[0]} promises per station for "
          f"{c} bits. Growth stops at two directions.")
    # Population sweep on the infinite one-bit family, all rivals bounded by quotient volume.
    print(" Fraction of stations that must hold the replay promise, as the population grows:")
    print("      n  D(commuting)  D(one-bit)  needed at least  enough at most")
    for r in (6, 10, 18, 30, 44, 60):
        half = 2*(r*r-r+1)
        size = 2*half
        cost, d0 = hop_bits(size), size//2
        dc = best_shift(size, (1,))[0]
        low = Fraction(cost*(dc-r), d0-dc)
        high = max(Fraction(cost*(dc-radius_floor(ceil(size/2**b), 2)), (d0-dc)*b)
                   for b in range(1, 40))
        assert high < 1 and Fraction(d0-dc, cost) > Fraction(d0, 2*cost)
        print(f"  {size:6d} {dc:9d} {r:11d} {float(low):16.4f} {float(high):15.4f}")


# -------------------------------------------------------------- growth
def diameter(n, shifts):
    mask = (1 << n)-1
    seen, depth = 1, 0
    while seen != mask:
        nxt = seen
        for s in shifts:
            nxt |= ((seen << s) | (seen >> (n-s)) | (seen >> s) | (seen << (n-s))) & mask
        if nxt == seen:
            return 10**9
        seen, depth = nxt, depth+1
    return depth


def best_shift(n, shifts, menu=None):
    best, winners = 10**9, []
    for s in menu or range(2, n//2+1):
        if s in shifts:
            continue
        d = diameter(n, shifts+(s,))
        if d < best:
            best, winners = d, [s]
        elif d == best:
            winners.append(s)
    return best, winners


def growth():
    print("GROWTH at theta = 1, prime populations, every station can replay.")
    for n in (503, 1009, 2003, 3001, 4001):
        assert all(n % q for q in range(2, int(n**.5)+1))
        c, k, d, hist = hop_bits(n), 1, n//2, [(1,)]
        trail = [d]
        while True:
            found = [(best_shift(n, h), h) for h in hist]
            nd = min(f[0][0] for f in found)
            # A noncommuting call at prime n has a transitive derived group: >= log2(n) bits.
            other = Fraction(d-tree_floor(n, 2*k+2)[0], c+ceil(log2(n)))
            pair = Fraction(d-tree_floor(n, 2*k+4)[0], 2*c)
            mine = Fraction(d-nd, c)
            if max(mine, other, pair) < 1:
                break
            note = "" if mine > max(other, pair) else "  [rival bound not beaten]"
            assert mine >= 1 or note
            if note:
                trail.append(f"undecided{note}")
                break
            stops = sum(Fraction(d-f[0][0], c) < 1 for f in found)
            if stops:
                trail.append(f"{stops} of {len(found)} tied histories stop here")
            hist = sorted({tuple(sorted(h+(s,))) for (dd, ws), h in found
                           if Fraction(d-dd, c) >= 1 for s in ws if dd == nd})
            k, d = k+1, nd
            trail.append(d)
        print(f"  n={n}: {c} bits per call, worst delays {trail} -> {k} direction(s)")
    print("  Volume bound: k directions need about n^(1/k), a call costs 2 log2 n bits.")
    for k in (2, 3, 4, 5):
        n = 100
        while radius_floor(n, k)-radius_floor(n, k+1) < hop_bits(n):
            n = int(n*1.05)+1
        print(f"  an ideal {k}-direction network can first afford direction {k+1} near n = {n:.1e}")


# ------------------------------------------------------------------ R^2
def r2():
    print("R + alpha R^2, vacuum flat FLRW, |R|,|V|,|H| <= 1, error 2^-16 (A50, A51).")
    p = 16
    answers = 2*p                            # R and V, each 2^p cells of width 2*eps
    for name, bits in (("exact H", 17), ("H known to 2^-16", 26), ("H known to 2^-10", 29)):
        assert answers >= bits
        print(f"  {name}: keeps {bits} bits, newly guarantees {answers} answer bits, "
              f"G/K = {answers/bits:.2f} -> sufficient at theta = 1")
    print("  GR: keeps 0, guarantees 0 on these questions. Inclusion leaves both eligible.")
    # A49 witnesses: same (a,H), different next slice.
    alpha = Fraction(1, 6)
    accel = []
    for R, V in ((24, 21), (36, 69)):
        H = Fraction(1)
        assert 3*(1+2*alpha*R)*H*H-alpha*R*R/2+6*alpha*H*V == 0
        accel.append(Fraction(R, 6)-2*H*H)
    assert accel[0] != accel[1]
    print(f"  Fixed question 'what is the next metric slice?': R^2 gives dH/dt = "
          f"{accel[0]} or {accel[1]} at one (a,H), so it needs extra record. GR in vacuum needs none.")
    # Control: ordinary GR with dust and radiation under the same question.
    # H^2 = rho (units 8 pi G/3 = 1), dH/dt = -(3/2)(rho + pressure), pressure = x/3.
    rates = {}
    for x in (Fraction(0), Fraction(1, 2), Fraction(1)):
        rho = Fraction(1)
        rates[x] = -Fraction(3, 2)*(rho+x*rho/3)
    assert len(set(rates.values())) == 3
    print("  Control, GR with dust and radiation at the same (a,H): radiation share 0, 1/2, 1 "
          f"gives dH/dt = {', '.join(str(v) for v in rates.values())}. The same rule rejects it.")


if __name__ == "__main__":
    parts = dict(ring=ring, lattice=lattice, growth=growth, r2=r2)
    for name in sys.argv[1:] or parts:
        parts[name]()
