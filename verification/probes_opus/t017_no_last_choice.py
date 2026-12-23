"""Turn 17 (Opus): what Law 0 says about dark energy, and why it sets no rate.

A. Counting: Law 0 keeps every choice open and settled, so k choices need 2^k states. What does a horizon of
   final size allow, and is "unending sealing" enough without "never undone"?
B. Contact: Law 0 keeps every two viewers in touch. Which expansion histories allow that?
C. Rates: how large would 1 + w have to be for a given pace, and can any pace be derived?
Machine-checked counterpart: proofs/agda/Opus/OpenEnded.agda.

Run: python -B -X utf8 -W error verification/probes_opus/t017_no_last_choice.py
"""
import math

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


HBAR, C, G, EV = 1.054571817e-34, 2.99792458e8, 6.67430e-11, 1.602176634e-19
H0, OM = 67.4e3 / 3.0857e22, 0.315
OL = 1 - OM
S_PER_AREA = C**3 / (4 * G * HBAR)


def reach(a, H):
    """Comoving distance a signal sent at scale factor a can still cover, in c/H0; H(u) in units of H0, u = ln a."""
    u0 = math.log(a)
    return sum(quad(lambda u: math.exp(-u) / H(u), u0 + i, u0 + i + 1)[0] for i in range(700 - int(u0)))


# ---------------------------------------------------------------- A
print("A. Choices against a horizon of final size")
flat = lambda u: math.sqrt(OM * math.exp(-3 * u) + OL)
S_final = 4 * math.pi * (C / H0) ** 2 / OL * S_PER_AREA
S_now = 4 * math.pi * (C / H0 * reach(1.0, flat)) ** 2 * S_PER_AREA
left = (S_final - S_now) / math.log(2)
print(f"      final horizon {S_final:.3g} nats, today {S_now:.3g}, room for {left:.2g} more choices of one bit each")
check("control: remaining room is 3.1e121 nats, as in turns 9 and 16", abs((S_final - S_now) / 3.13e121 - 1) < 0.01)

check("control: one nat is worth 1.4427 yes/no choices", abs(left / ((S_final - S_now) * 1.442695) - 1) < 1e-5)


def patch(cells, steps, permanent, seed=17):
    """A patch and its horizon as an urn of `cells` bits. Each step moves one bit across; unless crossings are
    permanent, bits also come back. Returns (steps carried out, largest net number outside)."""
    rng, inside, top = np.random.default_rng(seed), cells, 0
    for n in range(steps):
        if permanent and inside == 0:
            return n, top
        out = permanent or rng.random() < inside / cells
        inside += -1 if out else 1
        top = max(top, cells - inside)
    return steps, top


done, net = patch(200, 100_000, False)
stop, _ = patch(200, 100_000, True)
check("if crossings can be undone, a finite patch goes on for ever", done == 100_000 and net <= 200, f"{done} steps, never more than {net} of 200 outside")
check("if they are never undone, it stops", stop == 200, f"after {stop} steps")
halves = sum(2.0**-n for n in range(1, 60))
check("without a smallest amount per step, unending sealing fits into any budget", halves < 1.0 + 1e-12, "1/2 + 1/4 + ... stays below 1")

# ---------------------------------------------------------------- B
print("B. Which futures keep every two viewers in touch?")


def grows(w):
    """How much the reach still increases when the end point moves from u = 40 to u = 80, relative to its value at 40."""
    H = lambda u: math.exp(-1.5 * (1 + w) * u)
    part = lambda lo, hi: sum(quad(lambda u: math.exp(-u) / H(u), i, i + 1)[0] for i in range(lo, hi))
    return part(40, 80) / part(0, 40)


table = {w: grows(w) for w in (-1.0, -0.8, -0.5, -0.4, -0.3, 0.0)}
print("      constant w:            " + "".join(f"{w:>10.2f}" for w in table))
print("      late gain in reach:    " + "".join(f"{v:>10.1e}" for v in table.values()))
check("contact is lost for good exactly when the expansion accelerates for ever (w < -1/3)",
      all((v < 0.05) == (w < -1 / 3) for w, v in table.items()))
gly = C / H0 / (1e9 * 365.25 * 86400 * C)
print(f"      with a constant Lambda, a signal sent today reaches galaxies now within {reach(1.0, flat) * gly:.1f} billion light-years")


# ---------------------------------------------------------------- C
print("C. Is there a minimum rate?")


def field(lam, end=60.0, start=-7.0):
    """Scalar field with V ~ exp(-lam phi) plus matter, dark-energy share 0.685 today. Returns solution in u = ln a."""
    def rhs(u, s):
        x, y, lnH = s
        q = 1.5 * (2 * x * x + 1 - x * x - y * y)
        return [-3 * x + math.sqrt(1.5) * lam * y * y + q * x, -math.sqrt(1.5) * lam * x * y + q * y, -q]

    def run(y0, stop, dense=False):
        return solve_ivp(rhs, (start, stop), [0.0, y0, 0.0], rtol=1e-10, atol=1e-13, method="LSODA", dense_output=dense)

    def miss(ly):
        x, y, _ = run(math.exp(ly), 0.0).y[:, -1]
        return x * x + y * y - OL

    guess = math.log(math.sqrt(OL / OM) * math.exp(1.5 * start))
    return run(math.exp(brentq(miss, guess - 0.5, guess + 1.5, xtol=1e-12)), end, dense=True).sol


eos = lambda s: 2 * s[0] ** 2 / (s[0] ** 2 + s[1] ** 2)                    # 1 + w of the field
print("      lambda   1+w today   1+w far future   horizon area at ln a = 20, 40, 60 (today = 1)")
models = {}
for lam in (1e-3, 1e-2, 0.1, 0.5, 1.0, math.sqrt(2), 1.6):
    sol = field(lam)
    models[lam] = (eos(sol(0.0)), eos(sol(60.0)), [math.exp(2 * (sol(0.0)[2] - sol(u)[2])) for u in (20.0, 40.0, 60.0)])
    a, b, c = models[lam]
    print(f"      {lam:6.3f}   {a:9.2e}   {b:14.3e}   " + ", ".join(f"{v:.6g}" for v in c))
check("control: the far future follows the known rule 1 + w = lambda^2 / 3", all(abs(b / (lam**2 / 3) - 1) < 1e-3 for lam, (_, b, _) in models.items() if lam >= 0.5))
check("every one of them has a horizon that never stops growing", all(c[0] < c[1] < c[2] for _, _, c in models.values()))
small = [models[lam][0] / lam**2 for lam in (1e-3, 1e-2, 0.1)]
check("but 1 + w today can be as small as you like: it shrinks as lambda^2", max(small) / min(small) - 1 < 0.01, f"1+w = {small[0]:.3f} lambda^2")
check("a field like this that stops accelerating is far from -1 today", models[math.sqrt(2)][0] > 0.2, f"1+w = {models[math.sqrt(2)][0]:.2f} at lambda = sqrt 2")


def late(turn):
    """Exactly Lambda until u = turn, then a component with w = -0.9."""
    return lambda u: math.sqrt(OM * math.exp(-3 * u) + OL * (math.exp(-0.3 * (u - turn)) if u > turn else 1.0))


H1 = late(1.0)
past = max(abs(H1(u) / flat(u) - 1) for u in np.linspace(-7, 0, 200))
area = [(math.exp(u) * reach(math.exp(u), H1)) ** 2 for u in (5.0, 25.0, 45.0)]
check("dark energy that is exactly constant until later fits everything seen so far, and its horizon outgrows every bound",
      past == 0 and area[1] / area[0] > 100 and area[2] / area[1] > 100, f"growth {area[1] / area[0]:.0f}, {area[2] / area[1]:.0f} per 20 e-folds")

print("      pace assumed (extra horizon entropy per e-fold)       1 + w needed")
S_H = 4 * math.pi * (C / H0) ** 2 * S_PER_AREA
paces = {"one choice": math.log(2), "all entropy made so far (3e104 nats)": 3e104, "1/ln S of the horizon": S_H / math.log(S_H), "a doubling": S_H * math.log(2)}
need = {k: v / S_H / 3 for k, v in paces.items()}
for k, v in need.items():
    print(f"        {k:<44} {v:12.2e}")
sol = field(1.0)
gain = 2 * (sol(50.0)[2] - sol(51.0)[2])
check("control: in the solved model with lambda = 1 the horizon area grows by 3 (1 + w) per e-fold", abs(gain / (3 * eos(sol(50.5))) - 1) < 1e-6, f"{gain:.6f}")
check("control: the matter share of that model is right today and before", abs(1 - sum(sol(0.0)[:2] ** 2) - OM) < 1e-8
      and abs(math.exp(2 * (sol(-3.0)[2] - sol(0.0)[2])) / (OM * math.exp(9)) - 1) < 0.01)
check("natural-looking paces differ by more than 120 powers of ten", math.log10(max(need.values()) / min(need.values())) > 120)
check("the entropy actually made is far too little to need a visible 1 + w", need["all entropy made so far (3e104 nats)"] < 1e-18)

mass = HBAR * H0 / EV
rho = 3 * (H0 * C) ** 2 / (8 * math.pi * G) * OL
scale = (rho * (HBAR * C) ** 3) ** 0.25 / EV
print(f"      a field light enough to act today: mass near {mass:.1e} eV, energy scale {scale * 1e3:.2f} meV")
check("control: dark-energy scale is about 2 meV", 2.0 < scale * 1e3 < 2.5)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
