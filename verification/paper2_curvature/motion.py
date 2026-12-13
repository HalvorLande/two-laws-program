"""Test every inertial Minkowski placement by a necessary spatial inequality.

Run python verification/paper2_curvature/motion.py with Python 3.10+.
Uses the rigorous unit-sphere side enclosure from ranges.py. All pass/fail
decisions are rational. Units have c=1 and the demonstrated sphere has R=1.
"""
from fractions import Fraction as F
from itertools import combinations, product

from ranges import side_bounds

H = F(1, 4096)                  # 14 bits cover [-2,2)
ETA = F(1, 128)                 # one-way receiver delay cap
SIDE, DIAG = 2833*H, F(1)       # fixed probe program, no measured geometry as input
PAIRS = list(combinations(range(4), 2))


def program(i, j):
    q = DIAG if j-i == 2 else SIDE
    return -q-ETA-2*H, -q+ETA+2*H


def cell(x):
    assert -2 <= x < 2
    k = x//H
    return k*H, (k+1)*H


def accepts(i, j, words):
    """All three complete cells must pass. Missing or overflow means abstain."""
    early, late, reply = words
    q = DIAG if j-i == 2 else SIDE
    return (early[1] <= 0 and late[0] >= ETA and
            q-H <= reply[0] and reply[1] <= q+ETA+H)


def check_spherical_target():
    side = side_bounds(F(1, 2))
    for i, j in PAIRS:
        a, b = program(i, j)
        lo, hi = (DIAG, DIAG) if j-i == 2 else side
        # Monotone bin endpoints. Extremes enclose all possible reads including
        # independent delay choices on the three pulses, not just a noise draw.
        for u, v, w in product((lo, hi+ETA), repeat=3):
            assert accepts(i, j, (cell(a+u), cell(b+v), cell(w)))
        assert not accepts(i, j, (cell(0), cell(ETA), cell(lo)))
    print("Spherical target passes all 18 receipt gates for every allowed delay.")


def margin(eta, h):
    # A flat fit to all 18 gates would have BOTH -tau_minus and tau_plus
    # in [q-e,q+e]. Root radar times have absolute value at most e.
    e = eta+2*h
    assert e < SIDE
    return 2*(DIAG-e)**2 - 4*((SIDE+e)**2+(2*e)**2)


def flat_motion_control():
    # Four events at t=0, x=i/4. Lab i travels along the x-axis at speed v.
    # gamma, v use rational parametrizations of the unit hyperbola.
    boosts = [(F(1), F(0)), (F(5, 4), F(3, 5)),
              (F(5, 4), F(-3, 5)), (F(13, 12), F(5, 13))]
    for i, j in PAIRS:
        gamma, v = boosts[i]
        assert gamma**2*(1-v*v) == 1
        dx = F(j-i, 4)
        t, r = -gamma*v*dx, gamma*dx
        low, high = t-r, t+r
        for tau in (low, high):
            assert (gamma*tau)**2 == (dx-v*gamma*tau)**2
        assert -low*high == dx*dx
        if i == 0:
            assert (low+high)/2 == 0

    # Four stationary observers at a Euclidean square of side 1/2.
    # Alternate the mark times 0, 1/8, 0, 1/8. A test on raw spacetime
    # intervals alone falsely declares a defect. Root radar times repair it.
    raw = corrected = F(0)
    t = [F(0), F(1, 8)]*2
    for i, j in PAIRS:
        diag = j-i == 2
        spatial2 = F(1, 2) if diag else F(1, 4)
        interval2 = spatial2-(t[j]-t[i])**2
        raw += interval2 if diag else -interval2
        corrected += spatial2 if diag else -spatial2
    assert raw == F(1, 16) and corrected == 0
    print("Flat controls: arbitrary boosts preserve the product. Staggered marks",
          f"give false excess {raw} before time correction and {corrected} after.")


if __name__ == "__main__":
    check_spherical_target()
    flat_motion_control()
    gap = margin(ETA, H)
    assert gap > 0 and margin(2*ETA, H) < 0
    print(f"Exclusion margin = {gap} ({float(gap):.9f}).")
    print("18 x 14 raw receipt bits = 252. Doubling the delay cap loses the certificate.")
