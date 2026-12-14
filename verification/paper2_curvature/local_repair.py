"""Does maintaining a nonthermal register require more local transfers?

Python 3.10+, standard library. Site levels are 0,1,2,3. A scheduled pair
experiences the same reversible noise in every trial. Before the next tick
the controller either restores the actual ordered word, or it need only
restore the law. Charge one action per unit physically transferred back,
including both directions. Net energy change of the pair is always zero.

These are counts of actions, physical level writes and protected states.
No claim is made about heat, controller reset, energy to protect a trit, or
the cost of exact random sampling. The reference probabilities do not
choose the noise. An authorized transfer is possible only on the active
pair. Waiting for a future fluctuation is not an admissible repair.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


GIBBS = (32, 16, 8, 4)
BIASED = (33, 14, 9, 4)
LEVELS = range(4)
COINS = (0, 0, -1, 1)


def transfer(a, b, step):
    """One fair four-way ticket. A blocked proposal leaves both levels alone."""
    if a+step in LEVELS and b-step in LEVELS:
        return a+step, b-step
    return a, b


def kernel(x):
    a, b, *rest = x
    tickets = Counter(transfer(a, b, step)+tuple(rest) for step in COINS)
    return {y: F(count, 4) for y, count in tickets.items()}


def law(rows, energy=None):
    """Product law, optionally conditioned on a specified total energy."""
    weights = {x: prod(row[i] for row, i in zip(rows, x))
               for x in product(LEVELS, repeat=len(rows))
               if energy is None or sum(x) == energy}
    z = sum(weights.values())
    return {x: F(w, z) for x, w in weights.items()}


def local_read(received, trit):
    # The holder can be challenged after noise, without consulting a peer.
    answer, = (i for i in LEVELS if abs(i-received) <= 1 and i % 3 == trit)
    return answer


def check_local_protocol():
    # A noisy level of 1 is compatible with original values 0,1 and 2.
    # All three occur even on the same two-cell energy-2 shell.
    options = {x[0] for x in law([BIASED]*2, 2) if (1, 1) in kernel(x)}
    assert options == {0, 1, 2}
    # One protected trit per independently readable site therefore attains
    # the fixed-state minimum. It stays unchanged across the repair cycles.
    histories = 0
    for x in product(LEVELS, repeat=4):
        trits = [i % 3 for i in x]
        for i, j, k, l in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
            for left, right in product(COINS, repeat=2):
                y = list(x)
                y[i], y[j] = transfer(x[i], x[j], left)
                y[k], y[l] = transfer(x[k], x[l], right)
                answer = [local_read(v, t) for v, t in zip(y, trits)]
                assert tuple(answer) == x
                for a, b in ((i, j), (k, l)):
                    da, db = answer[a]-y[a], answer[b]-y[b]
                    assert da == -db and abs(da) <= 1
                    y[a], y[b] = transfer(y[a], y[b], da)
                # Returning to exactly the initial state proves the same
                # protocol works at the next tick, even with new partners.
                assert tuple(y) == x
                histories += 1
    print(f"{histories} concurrent noise histories, all local reads and repairs exact.")


def prices(p):
    """Minimum expected transfers for the two tasks on one active pair."""
    channel = {x: kernel(x) for x in p}
    after = Counter()
    exact = F(0)
    for x, row in channel.items():
        assert sum(row.values()) == 1
        for y, prob in row.items():
            assert sum(x) == sum(y) and channel[y][x] == prob
            after[y] += p[x]*prob
            # Every changed pair needs at least one inverse transfer.
            # The trit protocol attains this lower bound path by path.
            exact += p[x]*prob*abs(x[0]-y[0])

    # On each chain of configurations send back only the net flow of noise.
    # The controller can sample from its observed y without learning x.
    repair = defaultdict(Counter)
    for x, row in channel.items():
        for y, prob in row.items():
            if p[x] > p[y]:
                repair[y][x] = (p[x]-p[y])*prob
    restored = Counter()
    cost = F(0)
    local = {}
    for y in p:
        repair[y][y] = after[y]-sum(repair[y].values())
        assert repair[y][y] >= 0
        rule = {x[:2]: mass/after[y] for x, mass in repair[y].items()}
        # The conditional correction never needs to inspect distant cells.
        assert local.setdefault(y[:2], rule) == rule and sum(rule.values()) == 1
        for x, mass in repair[y].items():
            assert x in channel[y]
            restored[x] += mass
            cost += mass*abs(x[0]-y[0])
    assert restored == p

    # Every protocol must carry the mass imbalance across each cut.
    # A unit action crosses exactly one cut in one fixed-energy chain.
    lower = F(0)
    for total, rest in {(sum(x[:2]), x[2:]) for x in p}:
        for i in range(3):
            lower += abs(sum(p[x]-after[x] for x in p
                             if x[2:] == rest and sum(x[:2]) == total and x[0] <= i))
    assert cost == lower <= exact
    return exact, cost


def compare():
    for row in (GIBBS, BIASED):
        assert all(a > b > 0 for a, b in zip(row, row[1:]))
        assert F(sum(i*w for i, w in enumerate(row)), sum(row)) == F(11, 15)
    assert all(GIBBS[i]**2 == GIBBS[i-1]*GIBBS[i+1] for i in (1, 2))
    assert BIASED[1]**2 != BIASED[0]*BIASED[2]
    print("Expected unit repairs per tick, one scheduled pair")
    print("cells   energy   states    Gibbs(word,law)       biased(word,law)")
    for n, total in ((2, None), (2, 2), (2, 3), (3, 3), (4, 4), (6, 6)):
        g = law([GIBBS]*n, total)
        q = law([BIASED]*n, total)
        assert g.keys() == q.keys()
        for j in range(n):
            assert sum(x[j]*(g[x]-q[x]) for x in g) == 0
        eg, dg = prices(g)
        eq, dq = prices(q)
        assert 0 < eq < eg and dg == 0 < dq
        if total is None:
            assert (eg, eq, dq) == (F(49, 225), F(21, 100), F(11, 600))
        if (n, total) == (2, 2):
            assert (eg, eq, dq) == (F(1, 3), F(493, 1580), F(101, 1580))
        print(f"{n:5}   {str(total):>6}   {len(g):6}    "
              f"{str(eg)+','+str(dg):<19}   {eq},{dq}")

    # Vary only one named cell. Its neighbors remain independently Gibbs.
    # The mixed pair has identical means and strictly cheaper word repairs.
    mixed = prices(law([BIASED, GIBBS]))
    assert mixed == prices(law([GIBBS, BIASED]))
    assert mixed[0] == (F(49, 225)+F(21, 100))/2 and mixed[1] > 0
    print(f"Only one biased site, mixed pair (word,law) = {mixed[0]},{mixed[1]}.")

    # These signs are structural. Each feasible noise proposal needs an
    # inverse, so C(p,p)=(1-p0)(1-p3)/2. The fixed-energy perturbation
    # (1,-2,1,0) lowers C throughout the interior. For the distribution
    # task the price vanishes precisely for equal products along every
    # shell edge, equivalently a common adjacent probability ratio.
    direction = (1, -2, 1, 0)
    assert sum(direction) == sum(i*d for i, d in enumerate(direction)) == 0
    for row in product(range(1, 5), repeat=4):
        p = tuple(F(w, sum(row)) for w in row)
        exact, cost = prices(law([p, p]))
        assert exact == (1-p[0])*(1-p[3])/2
        assert (cost == 0) == (len({p[i]/p[i-1] for i in (1, 2, 3)}) == 1)
        eps = min(p)/4
        q = tuple(x+eps*d for x, d in zip(p, direction))
        assert prices(law([q, q]))[0] == exact-eps*(1-p[3])/2
        assert prices(law([q, p]))[0] == exact-eps*(1-p[3])/4
    print("256 positive weight rows: both fixed-energy price slopes checked.")


def shell_fees(row):
    # Chain of m physical words with a fixed total. Valid also for larger
    # evenly spaced alphabets on their longest shell.
    m = len(row)
    assert m >= 2 and sum(row) == 1 and min(row) >= 0
    exact = sum(a+b for a, b in zip(row, row[1:]))/4
    pop = sum(abs(a-b) for a, b in zip(row, row[1:]))/4
    saving = F(m-1, 2*m)-exact
    assert 4*saving == sum(F(m-2-2*j, m)*(a-b)
                           for j, (a,b) in enumerate(zip(row, row[1:])))
    assert saving <= F(m-2, m)*pop
    return exact, pop


def crossover():
    # lambda is the prepaid fraction of rounds with exact retention.
    # Rounds with a released identity promise still owe the same law.
    for m in range(3, 9):
        uniform = (F(1, m),)*m
        low = F(1, 2*m)
        high = (1-(m-2)*low)/2
        outer = (high,)+(low,)*(m-2)+(high,)
        x = shell_fees(uniform)[0]
        a, b = shell_fees(outer)
        threshold = F(m, 2*(m-1))
        assert threshold*a+(1-threshold)*b == threshold*x
        for weights in product(range(1, 4), repeat=m):
            row = tuple(F(t, sum(weights)) for t in weights)
            shell_fees(row)

    # All positive eight-ticket laws with the same single-site mean 3/2.
    # This includes the three examples in RecordGeometry.LocalEquilibrium.
    options = {}
    for w in product(range(1, 6), repeat=4):
        if sum(w) != 8 or sum(i*x for i,x in enumerate(w)) != 12:
            continue
        row = tuple(F(t, 8) for t in w)
        p = {(i, 3-i): row[i] for i in LEVELS}
        assert prices(p) == shell_fees(row)
        options[w] = prices(p)
    flat, outer = (2, 2, 2, 2), (3, 1, 1, 3)
    assert options[flat] == (F(3, 8), 0)
    assert options[outer] == (F(5, 16), F(1, 8))
    for lam in (F(0), F(1, 2), F(2, 3), F(3, 4), F(1)):
        fee = {w: lam*a+(1-lam)*b for w, (a,b) in options.items()}
        winners = {w for w, c in fee.items() if c == min(fee.values())}
        expected = {flat} if 3*lam < 2 else {outer} if 3*lam > 2 else {flat, outer}
        assert winners == expected
        print("Exact duty fraction", lam, "winners", sorted(winners), "cost", min(fee.values()))

    # Unequal reversible edge rates on the same four-word shell.
    for a, b in ((F(1, 8), F(1, 4)), (F(1, 4), F(1, 4)), (F(1, 4), F(1, 8))):
        rates = (a, b, a)
        threshold = 2*a/(2*a+b)
        flatcost = a+b/2
        for w in product(range(1, 7), repeat=4):
            p = tuple(F(t, sum(w)) for t in w)
            actual = sum(c*(x+y) for c,x,y in zip(rates, p, p[1:]))
            drift = sum(c*abs(x-y) for c,x,y in zip(rates, p, p[1:]))
            assert threshold*(actual-flatcost)+(1-threshold)*drift >= 0
            if w == outer:
                assert threshold*(actual-flatcost)+(1-threshold)*drift == 0
        print("Outer and middle transition rates", a, b, "threshold", threshold)

    # Same threshold when only one site varies at its fixed mean while
    # its partner stays Gibbs. Equality direction b/a=(2r+1)/(r+2).
    for r in (F(1, 5), F(1, 2), F(1), F(3)):
        p = tuple(r**i/sum(r**j for j in LEVELS) for i in LEVELS)
        a = min(p)/8
        b = a*(2*r+1)/(r+2)
        q = tuple(z+h for z, h in zip(p, (a, b-2*a, a-2*b, b)))
        assert min(q) > 0 and sum(q) == 1
        assert sum(i*(x-y) for i, (x, y) in enumerate(zip(p, q))) == 0
        cold = prices(law([p, p]))[0]
        actual, stats = prices(law([q, p]))
        assert stats == 2*(cold-actual) > 0
    print("Single varied cell: sharp 2/3 crossover for four partner temperatures.")


if __name__ == "__main__":
    check_local_protocol()
    compare()
    crossover()
