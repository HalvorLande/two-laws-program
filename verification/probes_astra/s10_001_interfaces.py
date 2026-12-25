"""S10 T1. Finite kernels, abstract clocks and stationary flows. No empirical fits."""
from fractions import Fraction as F
from itertools import product
from math import exp, expm1, log, log1p, isclose


def refine(labels, actions):
    """Coarsest exact stable refinement, with current label as public output."""
    blocks = labels
    while True:
        signatures = {}
        new = []
        for i, b in enumerate(blocks):
            masses = tuple(sum(mat[i][j] for j, c in enumerate(blocks) if c == k)
                           for mat in actions for k in sorted(set(blocks)))
            new.append(signatures.setdefault((b, masses), len(signatures)))
        if new == blocks:
            return new
        blocks = new


def interface_checks():
    h = F(1, 2)
    read = [[h, h, 0, 0], [h, h, 0, 0], [0, 0, h, h], [0, 0, h, h]]
    probe = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    label = [0, 0, 1, 1]
    assert refine(label, [read]) == label
    assert refine(label, [read, probe]) == [0, 1, 2, 2]
    # Hidden persistent state A emits only 0. B emits a 1 with probability eps.
    eps, n = F(1, 5), 6
    tv = sum(abs(int(not any(w)) - eps**sum(w)*(1-eps)**(n-sum(w)))
             for w in product([0, 1], repeat=n)) / 2
    assert tv == 1 - (1-eps)**n
    print("blocks 2 -> 3; six-step tight TV", tv)


def log_joint(x, m, k, rate_ratio):
    return m * (log(-expm1(-x)) - k*x/rate_ratio)


def peak(m, k, ratio, cap):
    x = min(cap, log1p(ratio/k))
    return x, log_joint(x, m, k, ratio)


def clock_checks():
    m, k, delta, cap = 12, 8, 0.01, 20.0
    lo, hi = 1.0, 1e8
    target = log1p(-delta)
    assert peak(m, k, lo, cap)[1] < target < peak(m, k, hi, cap)[1]
    for _ in range(80):
        mid = (hi+lo)/2
        if peak(m, k, mid, cap)[1] < target:
            lo = mid
        else:
            hi = mid
    x, lp = peak(m, k, hi, cap)
    assert abs(lp-target) < 1e-13
    for ratio in (1, 100, hi, 1e8):
        for bound in (0.2, 5, 20):
            _, best = peak(m, k, ratio, bound)
            assert max(log_joint(bound*i/500, m, k, ratio)
                       for i in range(1, 501)) <= best+1e-12
    # Independent coverage check via the embedded coupon chain + Poisson mixing.
    p = [1.0]+[0.0]*m
    weight = exp(-m*x)
    covered = 0.0
    for n in range(500):
        covered += p[m]*weight
        p = [p[j]*j/m + (p[j-1]*(m-j+1)/m if j else 0)
             for j in range(m+1)]
        weight *= m*x/(n+1)
    assert isclose(covered*exp(-k*m*x/hi), 1-delta, abs_tol=1e-12, rel_tol=0)
    print(f"R*={hi:.8f} x*={x:.8f} log R*={log(hi):.8f} joint={exp(lp):.9f}")
    # Equal dimensionless barriers, different prefactors, fixed horizon 1.
    b = log(2.0)
    nu_r, nu_p = cap*m, cap*m/(2*hi)
    assert log_joint(nu_r*exp(-b)/m, m, k, nu_r/nu_p) > target
    print("equal-barrier success", exp(log_joint(cap/exp(b), m, k, 2*hi)))


def cut_cost(out, back):
    return (out-back)*log(out/back)


def flow_checks():
    # Two parallel channels. Stationary healthy mass 0.9, symmetric leak rate 1.
    p, a = 0.9, 2.0
    u, v = p, 1-p
    j = u-v
    forward, reverse = (a+j)/2, (a-j)/2
    assert isclose(u+reverse, v+forward)
    affinity = log((forward/(1-p))/(reverse/p))
    floor = cut_cost(u, v) + j*log((a+j)/(a-j))
    assert isclose(j*affinity, floor)
    # Splitting the passive channel unequally increases hidden dissipation.
    assert cut_cost(0.5, 0.02)+cut_cost(0.4, 0.08) > cut_cost(u, v)
    assert isclose(cut_cost(u, v), j*log(p/(1-p)))
    print(f"passive={cut_cost(u,v):.8f} finite-traffic floor={floor:.8f}")


if __name__ == "__main__":
    interface_checks()
    clock_checks()
    flow_checks()
