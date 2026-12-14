"""An endpoint sensor in a growing positive-temperature store.

Exact stationary solves on small shells and rational bounds using only
one-site counts on large shells. Decimal logs are displayed only after
checking the exponential form of each inequality. No continuum dynamics.
"""

from fractions import Fraction as F
from math import exp, log, log1p

from exchange_capacity import gibbs, shell
from history_mixing import local_gates, sectors
from refresh_feedback import DISTURB, ERROR, LEVELS, bit, sign


def clock(n, s):
    # The first path edge gets nine of the tickets. Time paid in
    # incident attempts at the named endpoint, not all global tickets.
    q = F(9, 1+9*(n-1))
    return q, s*q, n-1  # additional no-read interval floor(1/q)


def variance(p):
    return 1-sum(p[i]*sign(i) for i in LEVELS)**2


def odds_bound(p):
    """exp(max absolute second difference of log p)."""
    ratios = [p[i]*p[i+2]/p[i+1]**2 for i in (0, 1)]
    return max(ratios + [1/x for x in ratios])


def estimate(n, s, extra_delay=True):
    q, r, h = clock(n, s)
    p = [F(shell(n-1, n-i), shell(n, n)) for i in LEVELS]
    assert min(p) > 0 and sum(p) == sum(i*p[i] for i in LEVELS) == 1
    v = variance(p)
    theta = 1-2*q/(9*v)
    assert 0 < theta < 1
    a = (1-2*ERROR)*r*theta/(1-(1-r)*theta)
    if extra_delay:
        # Bernoulli bound avoids very large powers. The analytic limit
        # in the note uses theta**h directly and is slightly stronger.
        a *= 1-h*(1-theta)
    assert 0 < a < 1
    return a, 1/((1-(a/2)**2)*odds_bound(p))


def solve(rows):
    """Gauss-Jordan elimination for I-(1-r)T, positive definite."""
    for j in range(len(rows)):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [x/pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [a-row[j]*b for a, b in zip(row, rows[j], strict=True)]
    return [row[-1] for row in rows]


def exact(n, s):
    words = sectors(n)[n]
    size = len(words)
    gates = local_gates(words)
    q, r, h = clock(n, s)
    z = [sign(w[0]) for w in words]
    assert F(9, len(gates)) == q

    def propagate(v):
        return [sum((v[g[i]] for g in gates), F(0))/len(gates)
                for i in range(size)]

    rows = []
    for i in range(size):
        assert sum(g[i] == i for g in gates)*2 >= len(gates)
        assert sum(z[g[i]] != z[i] for g in gates) <= 1
        row = [F(i == j) for j in range(size)]
        for g in gates:
            row[g[i]] -= (1-r)/len(gates)
        rows.append(row+[r*(1-2*ERROR)*propagate(z)[i]])
    # At the pre-read boundary u[i] is the conditional mean pointer.
    u = solve(rows)
    assert u == propagate([(1-r)*u[i]+r*(1-2*ERROR)*z[i] for i in range(size)])
    assert max(map(abs, u)) <= 1-2*ERROR
    for _ in range(h):
        u = propagate(u)
    p = [F(sum(w[0] == j for w in words), size) for j in LEVELS]
    f = [sum(1+u[i] for i, w in enumerate(words) if w[0] == j)/(2*size*p[j])
         for j in LEVELS]
    pos = [p[i]*f[i] for i in LEVELS]
    neg = [p[i]*(1-f[i]) for i in LEVELS]
    joint = max(odds_bound(pos), odds_bound(neg))
    assert min(pos+neg) > 0
    a = (sum(z[i]*u[i] for i in range(size))/size
         - F(sum(z), size)*sum(u)/size)/variance(p)
    lower, slope = estimate(n, s)
    assert a >= lower and joint >= 1/((1-(a/2)**2)*odds_bound(p)) >= slope
    for j in range(3):
        assert (f[j+1]-f[j])**2 <= 1-1/(joint*odds_bound(p))
    print(f"  n={n}, local rate {s}, extra delay {h}, normalized correlation "
          f"{float(a):.7f}, largest entropy slope {log(float(joint)):.7f}")


def pulse(x):
    """Each disjoint crossing swaps one energy unit if kinematics allow."""
    i, j = x[:2]
    k = i ^ 1
    partner = i+j-k
    return (k, partner, *x[2:]) if partner in LEVELS else x


def physical(n, s, tagged):
    """Check the tilted stationary law against each full ticket and
    physical outcome. Distribution stored just before a meter trigger.
    """
    words = sectors(n)[n]
    gates = local_gates(words)
    q, r, h = clock(n, s)
    w = F(1, len(gates))
    assert w == q/9
    c = (1-2*ERROR)*(1 if tagged else 1-2*DISTURB)
    a = c*r/(2*w+r*(1-2*w))
    z = [sign(x[0]) for x in words]
    norm = len(words)+a*sum(z)
    post = [(1+a*y)/norm for y in z]

    def tick(p):
        return [sum(p[g[i]] for g in gates)/len(gates) for i in range(len(p))]

    pre = tick(post)
    ids = {x: i for i, x in enumerate(words)}
    out = [F(0)]*len(words)
    transfers = F(0)
    for i, x in enumerate(words):
        assert pulse(pulse(x)) == x and sum(pulse(x)) == n
        assert sum(z[g[i]] != z[i] for g in gates) == int(pulse(x) != x)
        b = (1-2*w)*a if pulse(x) != x else a
        assert pre[i] == (1+b*z[i])/norm
        out[i] += (1-r)*pre[i]
        for wrong, pe in bit(ERROR):
            for hit, pd in bit(DISTURB):
                prob = pre[i]*r*pe*pd
                command = (z[i] < 0) ^ wrong
                y = x
                for enable in (hit, tagged and hit, command):
                    if enable:
                        new = pulse(y)
                        transfers += prob*(new != y)
                        y = new
                out[ids[y]] += prob
    assert out == post and sum(pre) == sum(post) == 1
    # Only the masses of the paired states change during the blind tick.
    # Verify the entropy difference numerically after checking each mass.
    m = sum(post[i] for i, x in enumerate(words) if pulse(x) != x)
    assert m == sum(pre[i] for i, x in enumerate(words) if pulse(x) != x)
    # Every one of the nine first-edge transitions supplies a lower
    # bound on the same entropy cost, irrespective of hidden correlations.
    def certificate(i, j):
        return sum(u for x, u in zip(words, post) if x[:2] == (i, j))
    bound = F(0)
    for i in range(3):
        for j in range(1, 4):
            x, y = certificate(i, j), certificate(i+1, j-1)
            if x+y:
                bound = max(bound, (x-y)**2/(9*(x+y)))
    observed = sum(float(x)*log(float(x)) for x in post)
    observed -= sum(float(x)*log(float(x)) for x in pre)
    predicted = float(m)*(binary((1-2*w)*a)-binary(a))
    assert predicted > 0 and abs(observed-predicted) < 1e-12
    assert 0 < float(q*bound) <= predicted+1e-12
    assert 0 < transfers <= r*(1+(1+tagged)*DISTURB)
    # Run the same blackout as in the pointer experiment.
    p = pre
    for _ in range(h):
        p = tick(p)
    eps = 2*(h+1)*w
    assert all(abs(norm*u-1-a*y) <= eps*a for u, y in zip(p, z))
    pop = [sum(u for u, x in zip(p, words) if x[0] == i) for i in LEVELS]
    base = [F(shell(n-1, n-i), len(words)) for i in LEVELS]
    odds = lambda v: v[0]*v[3]/(v[1]*v[2])
    floor = (1-eps)*a
    assert odds(pop)/odds(base) >= ((1+floor)/(1-floor))**2
    return a


def binary(a):
    """Natural entropy of a binary sign with mean a."""
    return -sum(float(p)*log(float(p)) for p in ((1+a)/2, (1-a)/2))


def mixture():
    # If u = cosh(xi), the outer/inner ratio of the two equal raw
    # exponential tilts about level 3/2 is cosh(3xi/2)/cosh(xi/2) =
    # 2u-1. Verify the full normalized site law with both Gibbs factors.
    from math import acosh
    p = gibbs()
    beta = log(p[0]/p[1])
    for a in (F(81, 272), F(27, 68), F(1, 100)):
        u = 1/(1-a)
        assert 2*u-1 == (1+a)/(1-a)
        xi = acosh(u)
        raw = [[exp(-beta*i+t*xi*(i-1.5)) for i in LEVELS] for t in (-1, 1)]
        total = sum(map(sum, raw))
        tilt = [p[i]*(1+a*sign(i)) for i in LEVELS]
        for i in LEVELS:
            assert abs(sum(row[i] for row in raw)/total-tilt[i]/sum(tilt)) < 1e-12
        # If the same temperature supplies both neighbors, every local
        # pair exchange is balanced, in contrast to the driven endpoint.
        pair = [[sum(row[i]*row[j]/sum(row) for row in raw)/total
                 for j in LEVELS] for i in LEVELS]
        assert all(abs(pair[i][j]-pair[i+1][j-1]) < 1e-12
                   for i in range(3) for j in range(1, 4))
        assert abs(tilt[0]*p[1]-tilt[1]*p[0]) > 1e-6
    print("One-site two-temperature ambiguity and pair diagnostic checked.")


def feedback_limit():
    from math import atanh
    tax = binary(F(3, 16))-binary(F(3, 8))
    print(f"Pair entropy increase {tax:.9f} nats, "
          f"one clean bit funds at most {int(log(2)/tax)} full cycles.")
    p = gibbs()
    movable = (p[0]+p[2])*(1-p[0]) + (p[1]+p[3])*(1-p[3])
    for tagged in (False, True):
        for n in (3, 4, 5):
            for s in (F(1, 64), F(1, 4), F(1)):
                physical(n, s, tagged)
        s = F(1, 4)
        c = (1-2*ERROR)*(1 if tagged else 1-2*DISTURB)
        a = c*s/(F(2, 9)+s)
        assert a == (F(27, 68) if tagged else F(81, 272))
        m = movable/(1+a*sum(p[i]*sign(i) for i in LEVELS))
        flux = 2*m*a*atanh(a)/9
        print(f"Entropy increase per local unit {flux:.9f} nats.")
        print(f"Feedback tagged={tagged}, local rate {s}, limiting tilt {a}, "
              f"slope magnitude {atanh(a):.8f}, "
              f"after blackout >= {atanh(F(7, 9)*a):.8f}")


if __name__ == "__main__":
    mixture()
    feedback_limit()
    for n in (3, 4):
        for s in (F(1, 64), F(1, 4), F(1)):
            exact(n, s)
    print("Lower bounds after one further local time unit (rounded down):")
    s = F(1, 4)
    for n in (8, 32, 128, 512):
        a, slope = estimate(n, s)
        if n >= 128:
            assert slope > 1
        print(f"  n={n}, local rate {s}, normalized correlation >= {float(a):.7f}"
              f", entropy slope magnitude >= {max(0,log(float(slope))):.7f}")
    k = 2/(9*variance(gibbs()))
    lim = float(1-2*ERROR)*exp(-k)*float(s)/(float(s)+k)
    print(f"liminf bounds with exact delay factor: {lim:.8f} "
          f"and {-log1p(-(lim/2)**2):.8f}")
