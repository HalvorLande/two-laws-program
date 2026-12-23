"""Turn 25 (Opus). Two questions.

1. Is dark energy a fluctuation in the number of settled events?
   No: axiom C allows about 10^121 of them on our past light cone, where the
   idea needs 10^242. With the allowed number the fluctuation is 10^-61 of the
   observed value.

2. Which free constant do the 3 + 2 axioms reach?
   The neutron charge. In the Standard Model with massive neutrinos it is a
   free real number x, because Q + x(B-L) is as consistent as Q. If B-L were
   conserved exactly, a black hole would have to keep unlimited hidden values
   of it, against C (proofs/agda/Opus/HiddenCharge.agda). If B-L is not
   conserved exactly, however rarely it fails, x is zero.

Corrected in turn 27: part D assumes that a small hole can be fed neutrons at rest. It
cannot, their wavelength is far too long (Gemini, turn 26). The numbers in part D are right
as arithmetic, but no real hole meets the premise of not-conserved. The conclusion now
rests on unbiased emission instead, see t027_how_strongly.py, parts A and B.

Units in parts C-E: G = c = hbar = 1, so masses are in Planck masses.

Run: python -B -X utf8 -W error verification/probes_opus/t025_hidden_charge.py
"""
import itertools
import math
from fractions import Fraction

import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# SI values (CODATA / PDG) and Planck 2018 cosmology.
L_P = 1.616255e-35
M_P = 2.176434e-8            # kg
E_P = 1.220890e28            # eV
M_N = 1.67492750e-27         # kg
ALPHA = 1 / 137.035999
H0 = 67.4e3 / 3.0856776e22   # 1/s
C_LIGHT = 2.99792458e8
OM_R, OM_M = 9.2e-5, 0.315
OM_L = 1 - OM_M - OM_R
R_H = C_LIGHT / H0


# ---------------------------------------------------------------- A
print("A. Settled events against area")


def hubble(a):
    return math.sqrt(OM_R / a**4 + OM_M / a**3 + OM_L)


def comoving(a):
    """Comoving distance to scale factor a, in units of c/H0."""
    return quad(lambda b: 1 / (b * b * hubble(b)), a, 1, epsabs=1e-12, epsrel=1e-11, limit=300)[0]


four_volume = quad(lambda a: 4 * math.pi / 3 * a**2 * comoving(a)**3 / hubble(a), 1e-9, 1,
                   epsabs=1e-9, epsrel=1e-8, limit=300)[0]
check("past four-volume today, by a separate integration, agrees with Gemini's 0.122990",
      abs(four_volume - 0.122990) < 2e-5, f"{four_volume:.6f}")
N4 = four_volume * (R_H / L_P)**4

# Every record that reaches us crosses the past light cone. Its cross-section
# is largest at one redshift; from there light converges both ways.
widest = minimize_scalar(lambda a: -a * comoving(a), bounds=(0.1, 0.9), method="bounded",
                         options={"xatol": 1e-10})
radius = -widest.fun * R_H
area = 4 * math.pi * (radius / L_P)**2
at_apparent = hubble(widest.x) * -widest.fun
check("the light cone is widest where it crosses the apparent horizon (H r = c)",
      abs(at_apparent - 1) < 1e-6, f"z = {1/widest.x - 1:.2f}, r = {radius/3.0856776e22:.0f} Mpc")
settled = 2 * (area / 4) / math.log(2)
print(f"      room for settled choices on it: {settled:.2e}; events needed: {N4:.2e}")
check("the needed events exceed the room by about 10^121",
      1e120 < N4 / settled < 1e122, f"factor {N4/settled:.1e}")
size = (four_volume * R_H**4 / settled)**0.25
check("spread evenly, one settled choice would have a cell of tens of micrometres to itself",
      1e-5 < size < 1e-4, f"{size*1e6:.0f} micrometres and the same in light time")


def lambda_spread(count, alpha=1.0):
    """Spread of Omega_Lambda if the four-volume V is known through `count` events.

    dV = V / sqrt(count) and dLambda = alpha l_P^2 / dV (hbar = c = 1); with one event
    per Planck four-volume this is Sorkin's alpha / sqrt(V)."""
    return alpha * L_P**2 * math.sqrt(count) / (four_volume * R_H**4) / (3 / R_H**2)


check("with one event per Planck four-volume the spread is of the size of the observed value",
      0.5 < lambda_spread(N4) / OM_L < 2, f"Omega spread {lambda_spread(N4):.2f} against {OM_L:.3f}")
spread = lambda_spread(settled) / OM_L
check("with the number C allows, the spread is below 10^-59 of the observed value",
      spread < 1e-59, f"{spread:.1e}")
short = OM_L / lambda_spread(settled)
check("no reasonable coefficient helps: alpha would have to be about 10^60",
      1e59 < short < 1e61, f"{short:.1e}")

# Gemini's lunar-laser argument assumes that existing bodies change mass. New
# atoms appearing in empty space would do the same job unseen.
rho_crit = 3 * H0**2 / (8 * math.pi * 6.6743e-11)
atoms = rho_crit * H0 * 3.15576e7 / 1.6735e-27
check("the same energy exchange, as new atoms, is about one per cubic metre in 3 billion years",
      2e9 < 1 / atoms < 5e9, f"one in {1/atoms:.1e} years")


# ---------------------------------------------------------------- B
print("\nB. The neutron charge is a free number in the Standard Model with massive neutrinos")
q, u, d, l, e, n, x = sp.symbols("q u d l e n x", real=True)


def anomalies(q, u, d, l, e, n):
    """Left-handed doublets q, l and right-handed singlets u, d, e, n."""
    return [2 * q - u - d,
            3 * q + l,
            6 * q - 3 * u - 3 * d + 2 * l - e - n,
            6 * q**3 - 3 * u**3 - 3 * d**3 + 2 * l**3 - e**3 - n**3]


def solve(equations, unknowns):
    """Solve the linear conditions exactly, then return what is left of the cubic one."""
    *linear, cubic = equations
    solution = sp.solve(linear, unknowns, dict=True)
    assert len(solution) == 1
    return solution[0], sp.factor(sp.expand(cubic.subs(solution[0])))


HALF = sp.Rational(1, 2)
masses = {u: q + HALF, d: q - HALF, e: l - HALF}
with_nu = [sp.expand(a.subs(masses).subs(n, l + HALF)) for a in anomalies(q, u, d, l, e, n)]
line = solve(with_nu, [q, l])
check("masses and anomalies with a right-handed neutrino leave one free number",
      line == ({q: -l / 3}, 0), str(line[0]))
charges = {k: v.subs(q, sp.Rational(1, 6) + x / 3) for k, v in
           dict(u=q + HALF, d=q - HALF, nu=-3 * q + HALF, e=-3 * q - HALF).items()}
neutron = sp.simplify(charges["u"] + 2 * charges["d"])
proton = sp.simplify(2 * charges["u"] + charges["d"])
check("neutron +x, neutrino -x, hydrogen 0",
      [neutron, sp.simplify(charges["nu"]), sp.simplify(proton + charges["e"])] == [x, -x, 0])
check("beta decay n -> p e antineutrino conserves the shifted charge for every x",
      sp.simplify(neutron - proton - charges["e"] + charges["nu"]) == 0)
check("an atom with N neutrons has charge N x, so neutral atoms test the same number",
      all(sp.simplify(Z * (proton + charges["e"]) + N * neutron - N * x) == 0
          for Z, N in [(1, 0), (2, 2), (26, 30), (37, 50)]))
majorana = solve([l + HALF] + with_nu, [q, l])
check("a Majorana mass for the neutrino removes the freedom: x = 0",
      majorana == ({q: sp.Rational(1, 6), l: -HALF}, 0))
without = solve([sp.expand(a.subs(masses).subs(n, 0)) for a in anomalies(q, u, d, l, e, n)], [q, l])
check("without a right-handed neutrino there is no freedom either (one family)",
      without == ({q: sp.Rational(1, 6), l: -HALF}, 0))

# Three families: Y + b B + l1 L_e + l2 L_mu + l3 L_tau.
b, l1, l2, l3 = sp.symbols("b l1 l2 l3", real=True)
Y = dict(q=sp.Rational(1, 6), u=sp.Rational(2, 3), d=-sp.Rational(1, 3), l=-HALF, e=-1, n=0)


def three_families(right_handed_neutrinos):
    total = [0] * 4
    for lep in (l1, l2, l3):
        fam = anomalies(Y["q"] + b / 3, Y["u"] + b / 3, Y["d"] + b / 3, Y["l"] + lep, Y["e"] + lep,
                        lep if right_handed_neutrinos else 0)
        total = [t + f for t, f in zip(total, fam)]
    return [sp.factor(sp.expand(t)) for t in total]


linear, cubic = solve(three_families(False), [b, l3])
check("massless neutrinos: only differences of two family numbers are free",
      linear == {b: 0, l3: -l1 - l2} and sp.expand(cubic + 3 * l1 * l2 * (l1 + l2)) == 0,
      f"cubic condition {cubic} = 0, so one family drops out")
mixing = [l1 - l2, l2 - l3]     # oscillations mix the families
check("oscillations remove all of these",
      solve(mixing + three_families(False), [b, l1, l2, l3]) == ({b: 0, l1: 0, l2: 0, l3: 0}, 0))
check("with right-handed neutrinos and mixing exactly B-L is left",
      solve(mixing + three_families(True), [b, l1, l2, l3]) == ({b: -l3, l1: l3, l2: l3}, 0))


# ---------------------------------------------------------------- C
print("\nC. Exactly conserved labels against the room C allows")


def pairs(shift, z_max, reach):
    """States (Q, k) with k units of B-L, |k| <= reach, and visible charge at most z_max."""
    count = 0
    for k in range(-reach, reach + 1):
        low = math.ceil(-z_max - shift * k - 1e-12)
        high = math.floor(z_max - shift * k + 1e-12)
        count += max(0, high - low + 1)
    return count


growth = [pairs(x_, 5, 3000) / pairs(x_, 5, 300) for x_ in (0, Fraction(1, 3), math.sqrt(2) / 5, 1e-21)]
check("if both are conserved, ten times more room for B-L means ten times more labels, for every x tried",
      all(9.8 < r < 10.2 for r in growth), "x = 0, 1/3, sqrt(2)/5, 1e-21")


def classes(p, k, z_max, reach):
    """Distinct labels once a process changes (Q, B-L) by (-p, k)."""
    seen = set()
    for m in range(-reach, reach + 1):
        for charge in range(-reach, reach + 1):
            if abs(Fraction(charge) + Fraction(p, k) * m) <= z_max:
                steps = m // k
                seen.add((charge + steps * p, m - steps * k))
    return len(seen)


coprime = [(p, k) for p, k in itertools.product(range(1, 5), range(1, 8)) if math.gcd(p, k) == 1]
ok = bool(coprime) and all(classes(p, k, 3, 60) == 2 * 3 * k + 1 for p, k in coprime)
check("a process changing B-L by k and Q by -p leaves 2 Z k + 1 labels, and x = p/k",
      ok, f"{len(coprime)} cases")
ok = all(classes(0, k, 3, 40) == 7 * k for k in range(1, 8))
check("a process changing B-L by k and Q by nothing leaves k copies of ordinary charge, and x = 0", ok)


def horizon_entropy_for(count):
    """Entropy S with exp(S) = count(S)."""
    return brentq(lambda s: s - math.log(count(s)), 5, 1000)


def z_max(s):
    """Largest charge number of a hole with entropy S = pi r^2: Z^2 alpha = r^2."""
    return math.sqrt(s / (math.pi * ALPHA))


for charge, source in ((1e-21, "today's neutron limit"), (1e-23, "European Spallation Source plans"),
                       (1e-28, "atom interferometer proposal")):
    s = horizon_entropy_for(lambda s: 2 * z_max(s) / charge)
    print(f"      x = {charge:.0e} ({source}): C must fail for holes with S below {s:.1f}, "
          f"radius {math.sqrt(s/math.pi):.1f} Planck lengths")
s_now = horizon_entropy_for(lambda s: 2 * z_max(s) / 1e-21)
s_far = horizon_entropy_for(lambda s: 2 * z_max(s) / 1e-28)
check("a tiny nonzero x would need C to fail for holes of four to five Planck lengths",
      4 < math.sqrt(s_now / math.pi) < 4.5 and 4.5 < math.sqrt(s_far / math.pi) < 5)
check("a million times better experiment moves this by little: the way out is Planck-sized or none",
      math.sqrt(s_far / s_now) < 1.2, f"radius ratio {math.sqrt(s_far/s_now):.2f}")
# The other way out: B-L has a long-range field of its own, with coupling g.
g = 1.1e-25
s_field = horizon_entropy_for(lambda s: math.pi * z_max(s) * 2 * math.sqrt(s) / g)
check("so does a B-L force weak enough to have escaped the MICROSCOPE satellite",
      4 < math.sqrt(s_field / math.pi) < 5, f"S below {s_field:.1f}")


# ---------------------------------------------------------------- D
print("\nD. A hole can be given more B-L than its radiation can carry away")
m_n = M_N / M_P


def temperature(m):
    return 1 / (8 * math.pi * m)


# Mean energy of a thermal quantum, before the hole's own potential barrier,
# which holds back the slow ones and so raises the mean.
mean_boson = quad(lambda y: y**3 / math.expm1(y), 0, 60)[0] / quad(lambda y: y**2 / math.expm1(y), 0, 60)[0]
check("a thermal quantum carries at least 2.70 T on average", abs(mean_boson - 2.7012) < 1e-3)


def quanta(m):
    """Most quanta a hole of mass m emits before it is gone."""
    return quad(lambda y: 1 / (mean_boson * temperature(y)), 0, m)[0]


check("so a hole emits fewer quanta than its entropy", all(
    abs(quanta(m) / (4 * math.pi * m * m) - 1 / mean_boson) < 1e-9 for m in (10, 1e3, 1e6)),
    f"{1/mean_boson:.2f} S")
# Keep a hole at mass m by feeding it neutrons: each one adds a unit of B-L and
# has to be paid for with m_n / (2.7 T) quanta.
per_neutron = lambda m: m_n / (mean_boson * temperature(m))
limit = brentq(lambda m: per_neutron(m) - 0.5, 1, 1e30)
print(f"      below {limit*M_P:.1e} kg fewer than half a quantum leaves per neutron fed")
check("fed holes lighter than 10^10 kg meet the premise of not-conserved in the proof",
      limit * M_P > 1e10 and per_neutron(1e10 / M_P) < 0.5, f"{per_neutron(1e10/M_P):.2f} per neutron")
fed = 1e30
total = fed * per_neutron(1e6) + quanta(1e6)
check("example: 10^30 neutrons into a hole of 20 g, then let it go: at most 1 part in 10^10 can leave",
      total / fed < 1e-10, f"{total/fed:.0e}")
check("what is left exceeds the number of states of a hole of three Planck lengths",
      math.log(fed) > math.pi * 3**2, f"ln = {math.log(fed):.0f} against S = {math.pi*9:.0f}")


# ---------------------------------------------------------------- E
print("\nE. What the failure of B-L would do to neutrinos (for the next turn)")
v = 174.1e9                          # eV
reduced = E_P / math.sqrt(8 * math.pi)
left = v**2 / reduced                # Majorana mass from the operator (LH)^2 / M_P
m2 = math.sqrt(7.5e-5)               # least mass of the second neutrino, eV
splitting = 2 * m2 * left
bound = 2e-11                        # solar neutrinos, second state, 2 sigma
check("gravity at full strength gives 10^-5 eV, too little for the observed 0.05 eV",
      1.0e-5 < left < 1.5e-5, f"{left:.2e} eV")
check("but it would split Dirac neutrinos 10^4 times more than solar neutrinos allow",
      5e3 < splitting / bound < 5e4, f"{splitting:.1e} against {bound:.0e} eV^2")
right = bound / (2 * m2)             # allowed Majorana mass of the right-handed partner
s_dirac = math.log(reduced / right)
check("Dirac neutrinos need the right-handed mass M_P exp(-S) suppressed by S > 80",
      80 < s_dirac < 90, f"{right:.1e} eV, S > {s_dirac:.1f}")
heavy = 174.1e9**2 / 0.05
s_seesaw = math.log(reduced / heavy)
check("a suppression of only S = 8 gives the observed mass if the coupling is one",
      7 < s_seesaw < 9, f"M = {heavy*1e-9:.0e} GeV, S = {s_seesaw:.1f}")
s_axion = math.log(reduced**4 / (1e-10 * (75.6e6)**4))
check("an axion needs its own hidden symmetry kept to S > 200",
      195 < s_axion < 210, f"S > {s_axion:.0f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
