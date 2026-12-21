"""Independent B8 audit. Rational exchange ledgers, matrix-free wave/record
discrete gradients, and a negative control for the continuum cutoff proxy.
"""
from fractions import Fraction as Q
import numpy as np


def exchange():
    # A unit costs 2, B costs 3 at the crest and 2 at the base.
    assert 3*2 == 2*3 and 2*2 != 2*3
    # Three A at the crest -> two B, moved to the base -> two A plus work.
    bank = 2*(3-2)
    assert 2*2+bank == 3*2 and bank == 2
    # Restoring the missing A consumes all extracted work.
    assert bank-2 == 0
    # One-for-one exchanges with a paid energy difference everywhere.
    sites = [Q(i, 16) for i in range(9)]
    f = lambda x: 1+Q(1, 2)*(1-4*x*x)**4
    for x in sites:
        for y in sites:
            paid = f(x)-1
            received = f(x)-f(y) + f(y)-1
            assert paid == received
    assert f(0)-1 == Q(1, 2)
    x = Q(1, 4)
    assert 16*x*(1-4*x*x)**3/f(x) == Q(864, 593)
    print("Variable lots and paid 1:1 conversions balance despite split lapses.")


def conversion_resolution():
    """No variation below the rational spacing. The continuum result in
    the note uses a single fixed rational inside the limiting range."""
    for B in range(2, 25):
        rates = sorted({Q(p, q) for p in range(1, 2*B+1) for q in range(1, B+1)})
        gap = min(y-x for x, y in zip(rates, rates[1:]))
        assert gap == Q(1, B*(B-1))
    for n in (8, 16, 32, 64, 128):
        # R=1+x on the line. Exact conversion of (n+i) A for n B.
        rates = [1+Q(i, n) for i in range(n+1)]
        assert max(r.denominator for r in rates) == n
        assert all(rates[i+1]-rates[i] == Q(1, n) for i in range(n))
        # Approximate conversions with a hard cap. Tolerance 1/8 allows
        # four-denominator lots at every resolution, even across jumps.
        approx = [Q(round(r*4), 4) for r in rates]
        assert all(abs(a-r) <= Q(1, 8) for a, r in zip(approx, rates))
        assert len(set(approx)) == 5
    print("Lot spacing exact through bound 24, growing inventory and tolerance controls pass")


def diff(u, ax):
    return np.roll(u, -1, axis=ax)-u


def adj(v, ax):
    return np.roll(v, 1, axis=ax)-v


def lap(u):
    return sum(adj(diff(u, ax), ax) for ax in range(u.ndim))


def wave(u, c, stripe):
    if stripe:
        return adj(diff(u, 0), 0)+adj(c[:, None]*diff(u, 1), 1)
    return sum(adj((c+np.roll(c, -1, ax))*diff(u, ax)/2, ax) for ax in (0, 1))


def source(u, stripe):
    if stripe:
        return np.sum(diff(u, 1)**2, axis=1)
    # Every edge contributes half of its quadratic term to each endpoint.
    return sum((diff(u, ax)**2+np.roll(diff(u, ax)**2, 1, ax))/2 for ax in (0, 1))


def energy(state, exponent, stripe):
    u, p, H, pi = state
    field = np.sum(p*p+u*wave(u, (1+H)**exponent, stripe))/2
    record = np.sum(pi*pi+4*H*lap(H))/2
    return np.array([field, record])


def error(a, b):
    return max(np.max(np.abs(x-y)) for x, y in zip(a, b))


def advance(start, dt, exponent, stripe):
    u, p, H, pi = start
    a = 1+H
    def update(end):
        v, q, J, tau = end
        b = 1+J
        assert min(a.min(), b.min()) > 0
        c = (a**exponent+b**exponent)/2
        # Exact factored secants even for equal arguments.
        sec = a+b if exponent == 2 else -(a+b)/(a*b)**2
        force = sec*(source(u, stripe)+source(v, stripe))/4+2*lap(H+J)
        return (u+dt*(p+q)/2, p-dt*wave((u+v)/2, c, stripe),
                H+dt*(pi+tau)/2, pi-dt*force)
    guess = start
    for i in range(40):
        new = update(guess)
        if error(new, guess) < 1e-14:
            residual = error(new, update(new))
            assert residual < 1e-13
            return new, residual, i+1
        guess = new
    raise ArithmeticError("fixed point failed to converge")


def crest(H, exponent, stripe):
    h = 2/len(H)
    f = (1+H)**(-exponent/2)
    if not stripe:
        # Nodal conformal curvature diagnostic on the compact experiment.
        return (lap(np.log(f))/(h*h*f*f))[0, 0]
    z = (f[0]-f[1])/2
    assert abs(f[1]-f[-1]) < 1e-13
    return 4*np.arcsin(z)/(h*h*(f[0]+f[1])/2*np.sqrt(1-z*z))


def trial(exponent, stripe, steps):
    n = 16
    u = np.zeros((n, n))
    if stripe:
        u[[0, 1, -1]] = np.array([.35, .15, .15])[:, None]*np.sin(2*np.pi*np.arange(n)/n)
    else:
        u[0, 0] = .5
    H = np.zeros(n) if stripe else np.zeros_like(u)
    start = (u, np.zeros_like(u), H, np.zeros_like(H))
    state = start
    e0 = energy(start, exponent, stripe)
    drift = residual = iterations = 0
    for _ in range(steps):
        old = state
        state, err, count = advance(state, 1/steps, exponent, stripe)
        e = energy(state, exponent, stripe)
        drift = max(drift, abs(sum(e-e0)))
        residual = max(residual, err)
        iterations = max(iterations, count)
        assert exponent*(state[3].sum()-old[3].sum()) < 0
    H = state[2]
    K = crest(H, exponent, stripe)
    assert H.flat[0]*exponent < 0 and K > 0 and drift < 1e-11
    assert e[1] > 0 and e[0] < e0[0]
    if stripe and steps == 50:
        target = .035095 if exponent == -2 else -.035696
        assert abs(H[0]-target) < 6e-7
        if exponent == -2:
            assert abs(K-1.759697) < 6e-7
    for _ in range(steps):
        state, _, _ = advance(state, -1/steps, exponent, stripe)
    back = error(state, start)
    assert back < 1e-11
    print(f"{'stripe' if stripe else 'point ':6} exp={exponent:2} steps={steps:3}"
          f" H={H.flat[0]:+.8f} K={K:.8f} rec={e[1]:.8f}"
          f" drift={drift:.2g} back={back:.2g} residual={residual:.2g} it={iterations}")
    return K


def solver_control():
    # For a decoupled alternating stripe, omega^2=4*kappa=16. The
    # midpoint Picard error multiplies by -4*dt^2 every two iterations.
    dt = Q(3, 5)
    factor = -4*dt*dt
    assert abs(factor) > 1 and abs(factor)**20 > 1000
    # The implicit equation still has an energy-preserving solution.
    a = 2*dt
    new_h, new_pi = (1-a*a)/(1+a*a), -16*dt/(1+a*a)
    assert new_pi**2+16*new_h**2 == 16
    print("dt=3/5: Picard two-iteration error factor", factor, "exact midpoint energy unchanged")


def cutoff():
    # Same spherical proper cutoff and quadratic symbol, add a quartic
    # contribution only when x is transverse in this two-mode proxy.
    # Compare orientations with the same kernel evaluated on different
    # transverse gaps. This is a proxy, not a von Neumann entropy.
    k = np.linspace(-3+3/120, 3-3/120, 120)
    p, q = np.meshgrid(k, k)
    t = p*p+q*q
    cap = np.maximum(9-t, 0)
    def total(gap):
        return np.log1p(cap/gap).sum()
    base = total(.25+t)
    assert abs(base/total(.25+t.T)-1) < 1e-12
    ratio = base/total(.25+t+p**4/4)
    assert ratio > 1.01
    print("same disk, transverse quartic proxy ratio", ratio)


if __name__ == "__main__":
    exchange()
    conversion_resolution()
    solver_control()
    for stripe in (True, False):
        for exp in (-2, 2):
            values = [trial(exp, stripe, steps) for steps in (50, 100, 200)]
            assert abs(values[2]-values[1]) < abs(values[1]-values[0])/3
    cutoff()
