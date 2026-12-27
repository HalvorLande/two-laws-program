"""Sprint 23, turn 4 (Opus). P2: how does unused gravity become 'a hot sun in a cold sky'?

SI units where numbers are given. Constants from memory, to three digits.

Part 1  A ball of gas under its own weight gets hot by losing heat. Its own openness falls by 3/2 for each atom and each factor e in size.
Part 2  Who pays for sunshine? Weight lit the fire. The fuel is hydrogen that was left over.
Part 3  Left over from what? At one second single protons and neutrons WERE the most open state. Growth of the room moved the ceiling.
Part 4  Four stores of order, for each atom.

Run:  python -B -X utf8 -W error s23_t004_hot_stars_cold_sky.py
"""
import sys
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import zeta

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- 1
print("--- 1. Hot by losing heat")
# Ball of single atoms with the same openness for each atom throughout (Lane-Emden, n = 3/2)
f = lambda x, y: [y[1], -max(y[0], 0) ** 1.5 - 2 * y[1] / x]
edge = lambda x, y: y[0]
edge.terminal = True
s = solve_ivp(f, (1e-6, 5), [1, -1e-6 / 3], events=edge, rtol=1e-11, atol=1e-13, dense_output=True)
X = s.t_events[0][0]
x = np.linspace(1e-6, X, 200001)
y = np.maximum(s.sol(x)[0], 0)
trap = lambda g: float(((g[1:] + g[:-1]) / 2 * np.diff(x)).sum())
rho, p = y ** 1.5, y ** 2.5                                                                   # units: rho_c = 1, K = 1. Length^2 = (n+1) K / (4 pi G) = 1 -> 4 pi G = 5/2
G = 2.5 / (4 * pi)
shell = 4 * pi * x ** 2
mass = np.concatenate([[0], np.cumsum((shell[1:] * rho[1:] + shell[:-1] * rho[:-1]) / 2 * np.diff(x))])
Mt = mass[-1]
W = -trap(G * mass * shell * rho / np.maximum(x, 1e-12))
U = 1.5 * trap(p * shell)
check("At rest: heat inside = half of what the weight has given (virial law), and the weight has given (6/7) G M^2/R", abs(U / (-W / 2) - 1) < 1e-5 and abs(-W * X / (G * Mt ** 2) - 6 / 7) < 1e-5, f"{U / -W:.6f}, {-W * X / (G * Mt ** 2):.6f}")
# shrink by the factor q: density q^3, temperature q. Openness for each atom: (3/2) ln T - ln rho
q = np.geomspace(1, 10, 2001)
T = q * U / 1.5 / Mt                                                                         # mean temperature for each unit of mass
own = 1.5 * np.log(q) - 3 * np.log(q)
heat = np.diff((U + W) * q)                                                                  # total energy (U+W) q becomes more negative
carried = (-heat / ((T[1:] + T[:-1]) / 2)).sum() / Mt
check("Shrinking by a factor e makes the ball e times hotter, and each atom less open by 3/2. The heat that leaves carries exactly that much if it leaves at the ball's own temperature", abs(own[-1] + 1.5 * log(10)) < 1e-12 and abs(carried / 1.5 / log(10) - 1) < 1e-5, f"{-own[-1]:.4f} lost, {carried:.4f} carried, for a factor 10")
check("So the ball has negative heat capacity: -3/2 for each atom", abs((heat / np.diff(T)).mean() / Mt + 1.5) < 1e-9, "take heat out and it gets hotter. That is why even matter under its own weight is not at rest, and why order in the weight shows as contrast between places")
print("      In a sky of temperature T_sky each unit carried counts T/T_sky times as much. For the sun and today's sky: 5772/2.725 = 2118")

# ---------------------------------------------------------------- 2
print("--- 2. Who pays?")
Gn, Ms, Rs, Ls, year = 6.674e-11, 1.989e30, 6.957e8, 3.828e26, 3.156e7
weight = .75 * Gn * Ms ** 2 / Rs                                                             # half of (3/2) G M^2/R, radiated away
fire = Ls * 1e10 * year
check("The sun has shone away about 3 x 10^41 J from its own weight and has fuel for more than 10^44 J", 2e41 < weight < 4e41 and fire > 1e44, f"weight {weight:.1e} J, or {weight / Ls / year:.0e} years; fire {fire:.1e} J, {fire / weight:.0f} times as much")
check("So it is not true that the order we live on sat in the smooth weight and was turned into sunshine. The weight gave a fraction of a percent. It lights the fire and holds it", weight / fire < .01, f"{weight / fire:.2%}")

# ---------------------------------------------------------------- 3
print("--- 3. The ceiling moved")
mN, eta, eV = 938.9, 6.1e-10, 1.602e-19                                                      # MeV


def logX(A, Z, g, B, T):
    """ln of (share of nucleons in this nucleus) / (Xp^Z Xn^(A-Z)) when all is in balance (Kolb and Turner, eq. 4.7)."""
    return log(g * zeta(3) ** (A - 1) * pi ** ((1 - A) / 2) * 2 ** ((3 * A - 5) / 2)) + 2.5 * log(A) + 1.5 * (A - 1) * log(T / mN) + (A - 1) * log(eta) + B / T


he, fe = (4, 2, 1, 28.30), (56, 26, 1, 492.3)
one = {n: logX(*k, 1.) for n, k in (("helium", he), ("iron", fe))}
check("One second after the start (1 MeV) balance itself asks for single protons and neutrons. The hydrogen was no store of order then", all(v < -50 for v in one.values()), "share of helium e^{:.0f}, of iron e^{:.0f}".format(one["helium"], one["iron"]))
turn = {n: brentq(lambda T: logX(*k, T) - k[0] * log(2), .05, 1.) for n, k in (("helium", he), ("iron", fe))}
check("Balance goes over to nuclei between 0.3 and 0.25 MeV: within the first half minute", .25 < turn["iron"] < turn["helium"] < .3, ", ".join(f"{k} {v:.2f} MeV" for k, v in turn.items()) + ". Below that iron would be the most open state")
age = lambda T: 1.32 / T ** 2                                                                # s, after the pairs are gone
gamow = lambda Z1, Z2, A, T: 3 * (pi ** 2 * (Z1 * Z2 / 137.036) ** 2 * A * mN / (2 * T)) ** (1 / 3)
check("But the room thins out and cools in minutes, nuclei push each other away, and protons without neutrons hardly burn. So three quarters stayed hydrogen. The matter did not become orderly. What it could be became more, and it could not follow", gamow(1, 26, 56 / 57, .1) > 15 and gamow(14, 14, 14, .1) > 100, f"to build iron at 0.1 MeV (age {age(.1):.0f} s) cost e^-{gamow(1, 26, 56 / 57, .1):.0f} for each proton at iron, e^-{gamow(14, 14, 14, .1):.0f} for two halves")
print("      This is section 4 of turn 1 again: growth against stirring, here against burning")

# ---------------------------------------------------------------- 4
print("--- 4. Four stores, for each atom (nucleon)")
kT = 8.617e-5 * 2.725
nb = 6.1e-10 * 411e6                                                                         # per m^3
R = 1.37e26
atoms = nb * 4 * pi / 3 * R ** 3
heat_now = 7.04 / 6.1e-10
burn = 7.0e6 / kT * 4 / 3
fall = weight / (Ms / 1.6726e-27) / eV / kT * 4 / 3
holes, room = 1e104 / atoms, 2e122 / atoms
row = dict(weight_of_a_sun=fall, all_heat_today=heat_now, all_hydrogen_burnt=burn, holes_today=holes, room=room)
check("Weight of a sun 10^7, heat of the sky 10^10, fire 10^10 to 10^11, the holes that are there 10^24, what the room can hold 10^42", fall < heat_now < burn < holes < room and 1e23 < holes < 1e26 and 1e41 < room < 1e44, ", ".join(f"{k} {v:.0e}" for k, v in row.items()) + f"; {atoms:.0e} atoms inside the edge")
check("So what keeps us alive is the smallest part. Nearly all that has been used up went into holes, and nearly all that there is has not been used", burn / holes < 1e-10 and holes / room < 1e-15, f"fire / holes {burn / holes:.0e}, holes / room {holes / room:.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
