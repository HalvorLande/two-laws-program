"""Exact finite examples for jet_tower.md. Only Python's standard library is needed.

A tuple stores ordinary coefficients in ascending order. A pair (a,b)
represents a(t) + eps*b(t) with eps**2 = 0. All calculations use rationals.
"""

from fractions import Fraction as Q
from math import factorial


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def integrate(p, initial):
    return (Q(initial),) + tuple(c / j for j, c in enumerate(p, start=1))


def delay(p):
    """At positive order, forget the last coefficient and return zero slope."""
    low = p[:-1]
    return low, (Q(0),) * len(low)


def translate(p):
    """p(t + eps) modulo t**n and eps**2 for p of degree <= n."""
    return p[:-1], tuple(j * c for j, c in enumerate(p[1:], start=1))


def restrict(pair):
    a, b = pair
    return a[:-1], b[:-1]


def integrate_slope_plus_one(pair):
    """A compatible tower map N J -> J, with value 0 at order zero."""
    _, slope = pair
    return integrate((slope[0] + 1,) + slope[1:], 0)


def check(max_order=12):
    require(max_order >= 2, "order two needed for the comparison")
    # At order two, a genuine curve jet has matching first derivatives.
    # t and eps are independent coordinates in T(T R).
    mixed = translate((Q(2), Q(3), Q(5)))
    require(mixed == ((2, 3), (3, 10)), "quadratic translation")
    independent = ((Q(2), Q(3)), (Q(4), Q(10)))
    require(independent[0][1] != independent[1][0], "nonholonomic example")
    print("Order two: 3 Taylor coefficients vs 4 iterated tangent coefficients.")
    print("2 + 3t + 5t^2 maps to (2,3,3,10). (2,3,4,10) is outside the image.")

    # Guarded Picard update x = 1 + integral x, with x(0)=1.
    x = (Q(1),)
    for n in range(1, max_order + 1):
        next_x = integrate(x, 1)
        require(next_x[:-1] == x, "Picard restriction square")
        x = next_x
        require(x[-1] == Q(1, factorial(n)), "wrong Taylor coefficient")
        require(integrate(delay(x)[0], 1) == x, "fixed-point equation")
        require(translate(x)[1] == x[:-1], "formal ODE")

        # Compare all basis directions. The two maps have identical base
        # components, but only the translation sees degree n in its slope.
        for j in range(n + 1):
            p = tuple(Q(k == j) for k in range(n + 1))
            guard, motion = delay(p), translate(p)
            require(guard[0] == motion[0], "base agreement")
            if n > 1:
                require(restrict(guard) == delay(p[:-1]), "delay naturality")
                require(restrict(motion) == translate(p[:-1]), "translation naturality")
            if j == n:
                require(guard == delay((Q(0),) * (n + 1)), "delay leaked top degree")
                require(motion[1][-1] == n, "translation lost top degree")
            f_motion = integrate_slope_plus_one(motion)
            if n > 1:
                require(f_motion[:-1] == integrate_slope_plus_one(restrict(motion)),
                        "feedback map fails restriction square")
            require(f_motion[1] == p[1] + 1, "missing feedback obstruction")
            require(integrate_slope_plus_one(guard) == (0, 1) + (0,) * (n - 1),
                    "guarded control should give t")
    print(f"Guarded ODE through order {max_order}: last coefficient {x[-1]}.")
    print("Slope feedback: the guard gives t. Translation would require p1 = p1 + 1.")
    print("PASS (finite rational checks, not a proof about all toposes).")


if __name__ == "__main__":
    check()
