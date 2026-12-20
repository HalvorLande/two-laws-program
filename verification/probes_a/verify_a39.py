"""A39 exact checks for local exposure, bilateral losses and bounded accounts."""
from fractions import Fraction as Q
from itertools import product


def liquidity():
    # A batch is atomic. Positive numbers are receipts, negative are dues.
    def reserve(batches):
        balance = low = 0
        for delta in batches:
            balance += delta
            low = min(low, balance)
        return -low

    for n in range(1, 25):
        assert reserve([n-n]) == reserve([n, -n]) == 0
        assert reserve([-n, n]) == reserve([-n]) == n
        for r in range(n+1):
            assert reserve([r-n]) == n-r
            for cash in range(n+1):
                assert (cash >= reserve([r-n])) == (cash+r >= n)
        # Issuer -> broker -> buyer compressed to issuer -> buyer.
        def positions(edges):
            ledger = [0, 0, 0]
            for a, b, amount in edges:
                ledger[a] -= amount
                ledger[b] += amount
            return ledger
        chain = [(0, 1, n), (1, 2, n)]
        net = positions(chain)
        assert net == positions([(0, 2, n)]) == [-n, 0, n]
        assert sum(net) == 0 and sum(max(0, -a) for a in net) == n
        # A third offsetting obligation closes the cycle.
        assert positions(chain + [(2, 0, n)]) == [0, 0, 0]
    print("Atomic broker 0, late/default n, residual n-r. Terminal debtor remains.")


def thresholds():
    # Fixed overhead, linear execution fee and haircut on unsecured units.
    for C, K, tau, loss in product((1, 3, 12, 40), (Q(0), Q(1, 2), Q(1)),
                                  (Q(0), Q(1, 20)), (Q(0), Q(1, 50), Q(1, 4), Q(1))):
        def cost(n):
            return K + tau*n + loss*max(0, n-C)
        eps = tau + min(K/C, loss)
        for n in range(1, 101):
            assert n*eps <= cost(n)
        for limit in (1, C, C+5, 100):
            candidates = (min(C, limit), limit)
            assert min(cost(n)/n for n in range(1, limit+1)) == min(cost(n)/n for n in candidates)
        d = eps + Q(1, 100)
        n = C if K/C <= loss else C + 1 + int(K/(d-tau-loss))
        assert n*d > cost(n)
    # A positive payoff in most cases is not a strict guarantee.
    delta = Q(1, 12)
    assert 13*delta - 1 == Q(1, 12)
    assert 13*delta - 1 - 1 == -Q(11, 12)
    assert 3*(Q(1, 20)+Q(1, 12)) == Q(2, 5)
    print("96 parameter sets, 384 finite limits. At C=12 the 13th unit reverses the guarantee.")


def capped():
    # Compare actual withdraw-at-one account with the uncapped virtual ledger.
    def check(bits, sign):
        live = virtual = peak = factor = Q(1)
        withdrawn = Q(0)
        for bit in bits:
            m = 1 + sign*Q(2*bit-1, 4)
            virtual *= m
            peak = max(peak, virtual)
            gross = live*m
            payout = max(Q(0), gross-1)
            live = gross-payout
            withdrawn += payout
            factor *= 1+payout
            assert 0 <= live <= 1 and 0 <= payout <= Q(1, 4)
            assert live*peak == virtual and factor == peak and 1+withdrawn <= peak
        return withdrawn

    for word in product(range(2), repeat=9):
        for sign in (-1, 1):
            check(word, sign)
    assert check([0]*1024, -1) == 256
    print("1024 path/sign pairs. 1024 misses release 256 over time from a unit account.")


def priority():
    # Finite illustration of the countable construction. Before admission
    # each bettor already runs, so earlier wins and losses must be accounted for.
    caps = [1, 1, 2, 1, 3, 1, 2]
    cuts, bounds = [], []
    earlier = 0
    for B in caps:
        own = B + (B+1)*earlier
        earlier += own
        bounds.append(own)
        cuts.append(earlier**2)
    # Full test through the fourth admission. Last accounts remain low priority.
    T = 20000
    wallet = caps.copy()
    bets = [0]*len(caps)
    withdrawals = [0]*len(caps)
    F = L = 0
    written, cursor = [], None
    for t in range(1, T+1):
        audit = 0 if cursor is None else written[cursor]
        cursor = t-1 if cursor is None else (cursor-1 if cursor else None)
        choices = (0, 0 if t >= 10 else None, 0 if audit else None,
                   0 if t >= cuts[3] else None, 1, t % 2, audit)
        stakes = [None if not w else side for w,side in zip(wallet, choices)]
        leader = next((i for i, s in enumerate(stakes) if cuts[i] <= t and s is not None), None)
        bit = 0 if leader is None else 1-stakes[leader]
        for i, s in enumerate(stakes):
            if s is None:
                continue
            wallet[i] += 1 if s == bit else -1
            withdrawals[i] += max(0, wallet[i]-caps[i])
            wallet[i] = min(caps[i], wallet[i])
            if t >= cuts[i]:
                bets[i] += 1
                assert bets[i] <= bounds[i]
                assert withdrawals[i] <= cuts[i]-1+bounds[i]
        written.append(bit)
        F += bit
        L += bit*audit
        assert L <= F and F*F <= t
    assert cuts[3] <= T and bets[3] > 0 and L > 0
    print("Priority trace:", T, "rounds,", F, "fresh ones,", L, "flashes. All prefix bounds hold.")


def rounded():
    # Tick t uses nested unit h_t=2^(-t-1), remaining error reserve 2*h_t.
    # The balance floor is physical. Shadow arithmetic is an extra resource.
    def run(word):
        live, cash, paid, shadow_paid = Q(1), Q(2), Q(0), Q(0)
        for t,bit in enumerate(word):
            h = Q(1, 2**(t+1))
            assert live + 2*h <= cash <= 2 and cash % h == 0
            stake = live/4
            used = (stake//h)*h
            sign = 1-2*bit
            ideal = live + sign*stake
            due = max(Q(0), ideal-1)
            live = ideal-due
            gross = cash + sign*used
            draw = max((due//h)*h, gross-2)
            cash = gross-draw
            assert draw >= 0 and draw % h == 0 and live+h <= cash <= 2
            paid += draw
            shadow_paid += due
            assert shadow_paid-paid <= 1-h
        return paid
    for word in product(range(2), repeat=8):
        run(word)
    assert run([0]*256) >= 63
    print("Rounded stakes and withdrawals: all 256 short paths and 256 misses within one unit.")


if __name__ == "__main__":
    liquidity()
    thresholds()
    capped()
    priority()
    rounded()
