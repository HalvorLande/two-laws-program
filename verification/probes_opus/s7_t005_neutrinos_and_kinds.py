"""Sprint 7, turn 5. Supernovae, neutrinos, and how many kinds of light things there can be.

Part 1  Union3's supernovae, checked against their own paper, and Gemini's fit of turn 4 done again.
Part 2  Neutrinos: how heavy may they be, if dark energy never gets denser (row 15)?
Part 3  How many light kinds do our rules allow, and at what size do the known ones make trouble?
Part 4  What that does to the row on faint charges.

Data: DESI DR2 and the prior from the oldest light, as in s7_t001 (read from that file). Union3: the 22 bins of
Rubin and others (arXiv:2311.12098), as packed by Gemini in s7_toe_t004.
Run:  python -B -X utf8 -W error s7_t005_neutrinos_and_kinds.py      (about 15 seconds)
"""
import base64
import math
import zlib
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, least_squares

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


UNION = (
    "eNotlGk41H0Xx7PcFMkuJI012deQHv9fzAxC1JAlIWRLsoaSQZNkKWWNltFtjaRGE6I51rRQqWRryM7DQw1Ftqe6fN6c63zP95zrvDjXyb35h1Is92+swXR1/tC0kb/ENv3lHfZX1vmA+Xj/oWuj3o"
    "O1v/lD/4ZvcEP/ujFnGOv4Wx/Z6BvD2P76JjZ8k9hJnJltSv00plU8z0X+Ooutib1nVsd/w7bKpLAIT1lYpWF1lvuBHxjey7FlhwQ74vbgKX9oa4JmHc275KVNUVLGvcTxG6YoF2M5fZkyReOFfGnX"
    "VPDo3wCMV80Xjxxy5iT+exOPukoIRh/a8Kg/7lam1SQe5XBHF4YIEtD+7zfxImoENCqwJb3OioAeM4bXKCcJaPHYddKmKALKaMHF86YRECE8L3iqhID2eb1yHukkoHflAt1BbERk15r6NFyciMoMSN"
    "7LFkQ0x9Hk3nmKiJjbFafvrRMRl5Basp/DbXRIpINqXBgKR+ROlsc/oID20KYbwy7RQJbx0Ty8EgzOlgGVJVfcAW/VgO6zk0ByIO/8AI4Ikm+EJ6Ja1aEW3/759d2fjA/bzG6saeghmmDd9/K7umh+"
    "tbK9o1kLHTI6K8HOWMFKOLLqfesV0ZNruxJxDUaoorXpBS1GCZ326JTod53G3tk4LQrThVDDua19dak4WPDMjtNxk0aDQGE64mexpdfzm+iJxWhVgzwvwwyCoUsTufik63Dn1CVBT/w5yF7qzOMWPg"
    "v+1TEa1fv8AJdLblzmt4OU5tKW8/2W4NeSVb4ibgu+O8Yqmuot4M5x61cXuPmRiD3fP2fWBjGpRQflSCVR1DyqVcpeuxvF8swrWSTooaqhl2GUYBxyGUyQCw6UAHE/Ng2/h4+w8IkvAhOrnEC2qqS6"
    "0TlRqNkJt5Bdc1hy1DVeQlslyuXJu/h5LA7QIxZPMFc62P7vpqZeOhm6pkZZiTPRILYe1FCuewronipyEWl+ELn3JK9wmxfUTa7h8s67A/NGFC40SQK13VbX7jPYg7Loc68qBPSRgT9FOypQE6l7PM"
    "ZXs3TQu+3UHbsrdZHonK67moM8xIbO07PkORFPJBt/MScbyipMGEshycNHQ/vLSjosbN3k/i6zgicoYoCtOE8nGsw9cyxE72XCr8LNQ0+JscCeclXt/FA4yNi++NxrHABD5zhb9Mge4NB3T4U1cBSw"
    "TwO66XaOcPax6Jhdw0G4s5Vsouy8F0RwHWlyicaQ2jpG1a8SQJK39Vcze7VQvPN6wK1CHMzWDQY1zcjCq2Duhc3FgtBBvvWpwEAITf30tyzHOrF78WkO+fx01LhsPHWLGg/yE0sWz27egAYBa5X6sl"
    "BY6N+5tZYUBj/YjhNHnbzBMM5R49tHDxB+PGXc4+ANiUmMExypLiDS0U39EUOCNYmk6E0q1qB6OYbZnW4D06OJIdk/tyF339Euv2lBCNuh3bYQtQd4Y33uhv/kBEs9Lqy8aCew63aiBFEWg8KMs6H0"
    "0JB9Ik+N2BsL8CP+ohb2X4GrPBeXX6eGgra05aGdnkFwRzaSlinnCZ/eFhebFnrB/UXDY4X7HEDma/cH7Z2HgeKbgptrtwJvVTaGudwRUL94wUVrWBLKclNiR3pkwD/0rN4Z/B7YES4SWbO6gLmKL5"
    "8Sn1aDTodqk8GkJQaL1CIQv1SJBp4mVAx4BIErirjsXx4LtaysF4GU07/3efB1ZiQIvkufKR1Z8YeJM9k3PBedoKoxPH/hgC10ml/2Hu48AqNUm3lymSVUcRS++SKvgKhHls0owfxI+rv7sexHv+/G"
    "/vX+x7d2o74F491tkxjE2SoNj/OzgZl6gIerVyGKoTMsltwCUPqx1E4thQj4FHEuU/KwJ1QV301SJnlAn9gLTF6OCN7Pnj9sMiLC5jIPWzsFBNsCwsnb3yCg8618MhaShaOtqpFBGRqwIvXT/lGeJD"
    "z+t/tCWJUU6g3yPW59UhkCImktppbzDJr0gXbaUD6iJxEJ+a724NxNXA1nhoHG4RdVdeecoQ5JNTxcIEEtt+YaRccIdon9kO5M1wemeipOsZAA4MJBe6JqDQbr/TM1Vwgg8DajwwHUoOv09lfv01Yw"
    "K9WLO9/cNoRek4LItDI24HugkET/REXK6z+sDl6wRF2k5PG9iqHAOZC0KrhEgvnEA4mSKghMsr8dwTN1oKRRYltxih1U2Se8L/JyAu30kmclNDz0CpkktxvJQCD705ICNRYm7KK2ft7SAF7rbPHVbN"
    "kEvh941XmxPOTCyfcs/t4B9Epta9RRoUAo723n2xf6H5jjqyui7LUGL8N3zjQiCWK7AmkJQTbgNnXlMFemwe8/cky3p5QPEkL6XPKDv2JFD8/2zjbrQW8z3Vgw/RtjLjSHt3R3DopOFrbLaHNFOtrb"
    "tLkWfICSadqqMOsIEwrkLoUFF+hcXE3tv00Cr6arR4jEPdDYodo+c0cEcrfnrPnki0DF64N5d/OUQHaXYzhn1zRjRGwsR/3zdbQ51Ngr/b0TiKrvZGUJeUO6qYd++wcnsL2bHt01aAtJbs+4qGZKED"
    "9ZYyPjKgs08ScZwTyrWOCXhjLxZHXwvxTEIeW/yJCNoV7NyU5BLib6lLhLB4Fas2uZLOAJiXXKFy6NW4A3s/dlTYEa0FmEZpNxPuB8rjms0cOOfFw8CuqVZSGEJNWkWPCdkbtO6ZYdTUNfeGmzBh7B"
    "EPXg7czWopMgdrshZfahITI/fyZrm6UMxJzgzHhpO4stfzMynuriAN3rPzPqqsYZB28xm3IzrqEyR4toEeSJBu8fsjza6g7r5qN6Xv5SaOKgeObn0yJIX/z5P8yPJtDYvtdFOJcLFBsjtCKmoxF6Fl"
    "lfu8UI/JYvDBHhAFCazGWiDCcZuT7NnCO/NCFELQpejEwzKvPGa4mxUYi2kpdT/V0PtFfrVq6MSEPmmkTGk3w8ODs5uzXK8YA8wdpMMdAL7XCqINc72UDRnpLaGS0imnAXTL4ZIoBSwjKLRPkikYwb"
    "+zr/8xCghI8bU7YbQaVuR5YSMwZ9WYua5a4xRny8vr77CbvR/wGUfZZ/"
)
text = (Path(__file__).resolve().parent / "s7_t001_dark_energy_that_changes.py").read_text(encoding="utf-8")
exec(text[text.index("Z = np.array([.295"):text.index("def known(z, wbc):")])       # the data, light and neutrinos
exec(text[text.index("ln = np.concatenate("):text.index("def predict(")])           # grids and the sound horizon

print("--- 1. Supernovae")
raw = np.frombuffer(zlib.decompress(base64.b64decode(UNION)), "<f8")
ZS, MU, inv = raw[:22], raw[22:44], np.zeros((22, 22))
inv[np.triu_indices(22)] = raw[44:]
inv = inv + inv.T - np.diag(np.diag(inv))
one = np.ones(22)
inv -= np.outer(inv @ one, inv @ one) / (one @ inv @ one)                          # how bright they are in all is not known
val, vec = np.linalg.eigh(inv)
WS = np.sqrt(val[val > 1e-10])[:, None] * vec[:, val > 1e-10].T


def alone(om):
    way = 1 / np.sqrt(om * (1 + zz) ** 3 + 1 - om)
    far = np.concatenate([[0], np.cumsum((way[1:] * (1 + zz[1:]) + way[:-1] * (1 + zz[:-1])) / 2 * np.diff(ln))])
    return ((WS @ (5 * np.log10((1 + ZS) * np.interp(np.log1p(ZS), ln, far)) - MU)) ** 2).sum()


grid = np.linspace(.25, .5, 501)
chi = np.array([alone(x) for x in grid])
inside = grid[chi < chi.min() + 1]
mid = grid[chi.argmin()]
check("The packed supernovae give their own paper's number: Omega_m = 0.356 +0.028 -0.026", abs(mid - .356) < .002 and abs(inside[-1] - mid - .028) < .002 and abs(mid - inside[0] - .026) < .002, f"{mid:.3f} +{inside[-1] - mid:.3f} -{mid - inside[0]:.3f}")

D21, D31 = 7.5e-5, 2.5e-3                                                          # eV^2
three = {"normal": lambda x: np.array([x, math.sqrt(x * x + D21), math.sqrt(x * x + D31)]),
         "inverted": lambda x: np.array([x, math.sqrt(x * x + D31), math.sqrt(x * x + D31 + D21)])}
least = {k: float(f(0.).sum()) for k, f in three.items()}
weigh = lambda masses: sum(heavy(m / TNU / np.exp(lnA)) / (7 * math.pi ** 4 / 120) for m in masses)
USUAL = 2 + HEAVY                                                                  # one neutrino with 0.06 eV, as in turn 1


def known(z, wbc, nu):
    z = np.asarray(z, float)
    return LIGHT * (1 + z) ** 4 + ONE * (1 + z) ** 4 * np.interp(np.log1p(z), lnA, nu) + wbc * (1 + z) ** 3


def predict(wb, wbc, dark, fix, nu, bend=0.):
    H = lambda z: np.sqrt(known(z, wbc, nu) + dark(z) + bend * (1 + z) ** 2)
    way = SPEED / (100 * H(zz))
    far = np.concatenate([[0], np.cumsum((way[1:] * (1 + zz[1:]) + way[:-1] * (1 + zz[:-1])) / 2 * np.diff(ln))])
    zs = float(freeze(wb, wbc + NU0))
    end = np.linspace(ln[-1], math.log1p(zs), 3)
    last = far[-1] + np.trapezoid(SPEED / (100 * H(np.expm1(end))) * np.exp(end), end)
    if bend:
        q = 100 * np.sqrt(complex(bend)) / SPEED
        far, last = (np.sinh(q * far) / q).real, float((np.sinh(q * last) / q).real)
    r = np.linspace(0, math.sqrt(1 / (1 + zs)), 1201)[1:]
    a = r * r
    f = SPEED / np.sqrt(3 * (1 + 31500 * wb * (2.7255 / 2.7) ** -4 * a)) / (100 * np.sqrt(known(1 / a - 1, wbc, nu)) * a * a) * 2 * r
    sound = fix * np.trapezoid(np.concatenate([[f[0]], f]), np.concatenate([[0], r]))
    rd = drag(wb, wbc)
    m, h = np.interp(np.log1p(Z), ln, far) / rd, np.interp(np.log1p(Z), ln, way) / rd
    return np.array([{"M": m[i], "H": h[i], "V": (Z[i] * m[i] ** 2 * h[i]) ** (1 / 3)}[k] for i, k in enumerate(KIND)]), sound / last, 5 * np.log10((1 + ZS) * np.interp(np.log1p(ZS), ln, far))


FIX = .0104110 / predict(.02237, .1424, lambda z: 0 * z + .6736 ** 2 - float(known(0, .1424, USUAL)), 1., USUAL)[1]


def miss(wb, wbc, dark, nu, sn, bend=0.):
    o, t, mu = predict(wb, wbc, dark, FIX, nu, bend)
    r = [white @ (o - DATA), whiteold @ (np.array([t, wb, wbc]) - OLD)]
    return np.concatenate(r + [WS @ (mu - MU)] if sn else r)


BENT = {}
KNOT = np.array([0, .1, .2, .3, .4, .5, .6, .7, .8, .9, 1, 1.15, 1.3, 1.5, 1.75, 2, 2.3, 2.7, 3.5, 5, 10, 30])
FINE = np.concatenate([np.arange(0, .3, .0125), KNOT[3:]])
usual = lambda p: lambda z: p[2] * (1 + z) ** (3 * (1 + p[3] + p[4])) * np.exp(-3 * p[4] * z / (1 + z))


def fit(model, nu, sn, knot=KNOT):
    n, at = len(knot), np.log1p(knot)
    if model == "still":
        return 2 * least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: 0 * z + p[2], nu, sn), [2.223, .142, .31], x_scale=[.01, .001, .01]).cost
    if model == "still, room bent":
        return 2 * least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: 0 * z + p[2], nu, sn, p[3] / 100), [2.223, .142, .31, .1], x_scale=[.01, .001, .01, .1]).cost
    if model == "usual fit, room bent":
        return 2 * min(least_squares(lambda p: miss(p[0] / 100, p[1], usual(p), nu, sn, p[5] / 100), s + [.1], x_scale=[.01, .001, .01, .1, .3, .1]).cost for s in ([2.223, .142, .27, -.6, -1.2], [2.223, .142, .29, -.7, -1.]))
    if model == "usual fit":
        return 2 * min(least_squares(lambda p: miss(p[0] / 100, p[1], usual(p), nu, sn), s, x_scale=[.01, .001, .01, .1, .3]).cost for s in ([2.223, .142, .27, -.6, -1.2], [2.223, .142, .29, -.7, -1.]))
    if model == "15, room bent":
        low = [2.24, .14, .326] + [1e-4] * (n - 1) + [.1], [2.23, .142, .26] + [.015] * 6 + [1e-3] * (n - 7) + [.1]
        runs = [least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: np.interp(np.log1p(z), at, p[2] + np.concatenate([[0], np.cumsum(p[3:-1])])), nu, sn, p[-1] / 100), s, bounds=([2, .12, 0] + [0] * (n - 1) + [-5], [2.5, .16, 1] + [2] * (n - 1) + [5]),
                              x_scale=np.maximum(np.abs(np.array(s)), .02) * .1 + 1e-3, max_nfev=300) for s in low]
        return 2 * min(x.cost for x in runs)
    starts = [2.24, .14, .326] + [1e-4] * (n - 1), [2.23, .142, .26] + [.015] * 6 + [1e-3] * (n - 7)
    return 2 * min(least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: np.interp(np.log1p(z), at, p[2] + np.concatenate([[0], np.cumsum(p[3:])])), nu, sn), s, bounds=([2, .12, 0] + [0] * (n - 1), [2.5, .16, 1] + [2] * (n - 1)),
                                 x_scale=np.maximum(np.abs(np.array(s)), .02) * .1 + 1e-3, max_nfev=300).cost for s in starts)


base = fit("still", USUAL, 1)
gain = {m: base - fit(m, USUAL, 1) for m in ("usual fit", "15")}
check("With Union3 the usual fit gains 13.6, and the best that never gets denser 8.5, as Gemini found with steps of 0.1", abs(gain["usual fit"] - 13.58) < .05 and abs(gain["15"] - 8.5) < .05, f"{gain['usual fit']:.2f}, {gain['15']:.2f}")
fine = base - fit("15", USUAL, 1, FINE)
check("But steps of 0.1 are too coarse. With steps of 0.0125 it gains 10, so 3.6 is missing and not 5.1", 9.8 < fine < 10.3 and gain["usual fit"] - fine < 3.8, f"{fine:.2f}, missing {gain['usual fit'] - fine:.2f}")
none = fit("still", USUAL, 0)
bent15 = [none - fit("15, room bent", USUAL, 0), base - fit("15, room bent", USUAL, 1, FINE)]
bent1 = [none - fit("still, room bent", USUAL, 0), base - fit("still, room bent", USUAL, 1)]
check("If the room may be bent, row 15 gains 4.5 without supernovae and 14.0 with Union3, and a constant 3.8 and 4.3 (found by the third fresh reader)", abs(bent15[0] - 4.5) < .1 and abs(bent15[1] - 14.) < .1 and abs(bent1[0] - 3.8) < .1 and abs(bent1[1] - 4.3) < .1, f"{bent15[0]:.2f}, {bent15[1]:.2f}; {bent1[0]:.2f}, {bent1[1]:.2f}")
bentu = [none - fit("usual fit, room bent", USUAL, 0), base - fit("usual fit, room bent", USUAL, 1)]
check("The usual fit with a bent room gains 8.0 and 14.2 (fifth fresh reader)", abs(bentu[0] - 8.) < .1 and abs(bentu[1] - 14.2) < .1, f"{bentu[0]:.2f}, {bentu[1]:.2f}")
START = {"still": ([.31], [0], [1]), "usual fit": ([.27, -.6, -1.2], [0, -3, -8], [1, 2, 4])}


def loose(model, sn, knot=KNOT, tight=None, light=False):
    """The sound ruler may be off by a share: free, or known to `tight`. Or, with `light`, up to 1.9 % of dark matter turns into light at redshift 10."""
    n, at = len(knot), np.log1p(knot)
    first, low, high = START.get(model) or ([.326] + [1e-4] * (n - 1), [0] * n, [1] + [2] * (n - 1))

    def off(p):
        q, share = p[2:-1], p[-1] / 100
        dark = {"still": lambda z: 0 * z + q[0], "usual fit": lambda z: usual(p)(z)}.get(model) or (lambda z: np.interp(np.log1p(z), at, q[0] + np.concatenate([[0], np.cumsum(q[1:])])))
        if light:                                                                    # less matter, and light that has thinned out since
            old, cold = dark, p[1] - p[0] / 100
            dark = lambda z: old(np.asarray(z, float)) - share * cold * (1 + np.asarray(z, float)) ** 3 * (1 - (1 + np.asarray(z, float)) / 11) / (1 + np.exp((np.log1p(z) - math.log(11)) / .05))
        o, t, mu = predict(p[0] / 100, p[1], dark, FIX, USUAL)
        rule = 1. if light else 1 + share
        r = [white @ (o / rule - DATA), whiteold @ (np.array([t * rule, p[0] / 100, p[1]]) - OLD)] + ([WS @ (mu - MU)] if sn else []) + ([[share / tight]] if tight else [])
        return np.concatenate(r)

    s = np.array([2.23, .142] + first + [.1])
    r = least_squares(off, s, bounds=([2, .12] + low + [0 if light else -15], [2.5, .16] + high + [1.9 if light else 15]), x_scale=np.maximum(abs(s), .02) * .1 + 1e-3, max_nfev=400)
    return 2 * r.cost, r.x[-1]


ruler = {(m, sn): (none, base)[sn] - loose(m, sn, FINE if sn and m == "15" else KNOT, .005)[0] for m in ("15", "usual fit") for sn in (0, 1)}
alone = [((none, base)[sn] - loose("still", sn)[0], loose("still", sn)[1]) for sn in (0, 1)]
check("If the sound ruler may be shorter, known to 0.5 %, row 15 gains 4.9 and 14.5, and the usual fit 7.9 and 13.9. A constant with a free ruler gains 4.4 and 3.8 (found by the seventh fresh reader)",
      all(abs(ruler[k] - v) < .15 for k, v in {("15", 0): 4.9, ("15", 1): 14.5, ("usual fit", 0): 7.9, ("usual fit", 1): 13.9}.items()) and abs(alone[0][0] - 4.4) < .1 and abs(alone[1][0] - 3.8) < .1 and all(-.7 < x < -.4 for _, x in alone), ", ".join(f"{v:.2f}" for v in ruler.values()) + "; " + ", ".join(f"{a:.2f} at {b:.2f} %" for a, b in alone))
fades = none - loose("still", 0, light=True)[0]
check("If 1.9 % of dark matter turns into light at redshift 10, a constant gains 2.6 (seventh fresh reader)", abs(fades - 2.6) < .15, f"{fades:.2f}")


def helped(model, sn, extra=None, rule=1., old=OLD, nu=USUAL):
    """Gain over a constant, if something else goes on: extra(baryons, matter) is added to dark energy, the ruler has another length, or the oldest light says something else."""
    knot = FINE if sn else KNOT
    n, at = len(knot), np.log1p(knot)
    first, low, high = START.get(model) or ([.326] + [1e-4] * (n - 1), [0] * n, [1] + [2] * (n - 1))
    more = extra or (lambda b, m: lambda z: 0 * z)

    def off(p):
        q, add = p[2:], more(p[0] / 100, p[1])
        dark = {"still": lambda z: 0 * z + q[0], "usual fit": lambda z: usual(np.append(p, 0))(z)}.get(model) or (lambda z: np.interp(np.log1p(z), at, q[0] + np.concatenate([[0], np.cumsum(q[1:])])))
        o, t, mu = predict(p[0] / 100, p[1], lambda z: dark(z) + add(z), FIX, nu)
        return np.concatenate([white @ (o / rule - DATA), whiteold @ (np.array([t * rule, p[0] / 100, p[1]]) - old)] + ([WS @ (mu - MU)] if sn else []))

    best = None
    for s in [[2.23, .142] + first] + ([[2.23, .142, .26] + [.015] * 6 + [1e-3] * (n - 7)] if model == "15" else []):
        s = np.array(s)
        r = least_squares(off, s, bounds=([2, .12] + low, [2.5, .16] + high), x_scale=np.maximum(abs(s), .02) * .1 + 1e-3, max_nfev=400)
        best = r if best is None or r.cost < best.cost else best
    return 2 * best.cost


gone = {m: [(none, base)[sn] - helped(m, sn, nu=3 + 0 * HEAVY) for sn in (0, 1)] for m in ("still", "15", "usual fit")}
check("If neutrinos do not last, a constant gains 2.3 and 2.1, row 15 3.1 and 12.7, and the usual fit 7.8 and 14.0 (found by the twelfth fresh reader)", all(abs(a - b) < .15 for m, want in (("still", (2.3, 2.1)), ("15", (3.15, 12.7)), ("usual fit", (7.8, 14.))) for a, b in zip(gone[m], want)), "; ".join(f"{a:.2f}, {b:.2f}" for a, b in gone.values()))
grid = np.linspace(0, 20, 2001)                                                      # stars were made at this rate (Madau and Dickinson 2014, from memory)
made = (1 + grid) ** 2.7 / (1 + ((1 + grid) / 2.9) ** 5.6) / ((1 + grid) * np.sqrt(.31 * (1 + grid) ** 3 + .69))
sofar = np.concatenate([np.cumsum(((made[1:] + made[:-1]) / 2)[::-1])[::-1], [0]])
sofar /= sofar[0]


def fed(share):
    """A share of ordinary matter turns into dark energy, as fast as stars are made. Dark matter is kept."""
    store = np.concatenate([np.cumsum(((1 + (grid[1:] + grid[:-1]) / 2) ** 3 * -np.diff(sofar))[::-1])[::-1], [0]])
    return lambda b, m: lambda z: share * b * (np.interp(z, grid, store) - np.interp(z, grid, sofar) * (1 + z) ** 3)


feeds = {(q, sn): (none, base)[sn] - helped("15", sn, fed(q)) for q in (0., .2) for sn in (0, 1)}
check("If a fifth of ordinary matter feeds dark energy, row 15 gains 4.3 and 14.2, with dark matter kept, a flat room and the usual ruler (found by the ninth fresh reader)", abs(feeds[0., 0] - .45) < .1 and abs(feeds[0., 1] - 10.) < .15 and abs(feeds[.2, 0] - 4.3) < .15 and abs(feeds[.2, 1] - 14.2) < .2, ", ".join(f"{v:.2f}" for v in feeds.values()))
less = np.array([[.006621, .12444, -1.1929], [.12444, 21.344, -94.001], [-1.1929, -94.001, 1488.4]])[:, 2] / 1488.4 * -.0016 + OLD
short = [helped("15", sn, old=less) - helped("usual fit", sn, old=less) for sn in (0, 1)]
check("If the oldest light had 1.1 % less matter, 3.1 would be missing without supernovae, and nothing with Union3 (ninth fresh reader)", abs(short[0] - 3.1) < .2 and abs(short[1]) < .25, ", ".join(f"{v:.2f}" for v in short))


def thins(z0, share=.019):
    """Dark matter turns into light at redshift z0."""
    step = lambda z: 1 / (1 + np.exp((np.log1p(z) - math.log1p(z0)) / .05))
    return lambda b, m: lambda z: -share * (m - b) * (1 + z) ** 3 * (1 - (1 + z) / (1 + z0)) * step(z)


when = [(none, base)[sn] - helped("still", sn, thins(z0)) for z0 in (10., 30., 100.) for sn in (0, 1)]
check("The earlier dark matter turns into light, the more a constant gains: 2.6, 4.0 and 4.4 at redshifts 10, 30 and 100, and up to 3.4 with Union3 (ninth fresh reader)", abs(when[0] - 2.6) < .15 and abs(when[2] - 4.) < .2 and abs(when[4] - 4.35) < .2 and abs(when[5] - 3.4) < .3, ", ".join(f"{v:.2f}" for v in when))


lean = [(none, base)[sn] - helped("still", sn, old=less) for sn in (0, 1)]
check("And a constant then gains 3.4 and 3.0 (eleventh fresh reader)", abs(lean[0] - 3.4) < .15 and abs(lean[1] - 3.) < .15, ", ".join(f"{v:.2f}" for v in lean))
from scipy.optimize import brentq
kept_data, kept_old = DATA, OLD                                                      # a world with a constant and a ruler 1 % shorter, without noise, read in the usual way
level = brentq(lambda q: predict(.0224, .1421, lambda z: 0 * z + q, FIX, USUAL)[1] * .99 - OLD[0], .05, .6)
seen, angle, _ = predict(.0224, .1421, lambda z: 0 * z + level, FIX, USUAL)
DATA, OLD = seen / .99, np.array([angle * .99, .0224, .1421])
looks = [fit(m, USUAL, 0) for m in ("still", "15", "usual fit")]
DATA, OLD = kept_data, kept_old
check("A constant with a ruler 1 % shorter, read in the usual way: a constant and row 15 are both off by 13.5, and the usual fit by 4.9 (found by the eleventh fresh reader)", abs(looks[0] - 13.5) < .4 and abs(looks[1] - 13.5) < .4 and looks[2] < 6, ", ".join(f"{v:.2f}" for v in looks))
longer = np.array([OLD[0] * 1.0037, OLD[1], OLD[2]])                                  # the same angle, seen over a way that is 0.37 % longer than in an even room
uneven = [(none, base)[sn] - helped(m, sn, old=longer) for m in ("still", "15") for sn in (0, 1)]
check("If the oldest light has come 0.37 % further than in an even room, a constant gains 3.9 and 4.2, and row 15 4.8 and 14.3 (Gemini, turn 22)", all(abs(a - b) < .25 for a, b in zip(uneven, (3.9, 4.2, 4.8, 14.3))), ", ".join(f"{v:.2f}" for v in uneven))


def early(share, b=.0224, m=.142):
    """Dark energy that is there early and thins out like 1/size^6. Row 15 allows it, and it makes the ruler shorter."""
    zs = float(freeze(b, m + NU0))
    r = np.linspace(0, math.sqrt(1 / (1 + zs)), 2001)[1:]
    a = r * r
    rest = known(1 / a - 1, m, USUAL)
    top = 2 * share / (1 - share) * float(known(3500., m, USUAL))
    size = lambda h2: np.trapezoid(1 / np.sqrt(3 * (1 + 31500 * b * (2.7255 / 2.7) ** -4 * a)) / (np.sqrt(h2) * a * a) * r, r)
    return size(rest + top / (1 + (3501 * a) ** 6)) / size(rest)


tiny = early(.02)
soon = [(none, base)[sn] - helped("15", sn, rule=tiny) for sn in (0, 1)]
check("Two per cent of dark energy around redshift 3500 make the ruler 0.4 % shorter. Then row 15 gains 5.1 and 14.7 (the ninth fresh reader found 5.1 and 13.6)", abs(tiny - .996) < 6e-4 and abs(soon[0] - 5.1) < .3 and abs(soon[1] - 14.7) < .3, f"{100 * (tiny - 1):.2f} %, " + ", ".join(f"{v:.2f}" for v in soon))
ahead = {name: [helped("still", sn, **how) - helped("usual fit", sn, **how) for sn in (0, 1)] for name, how in (("nothing", {}), ("neutrinos", {"nu": 3 + 0 * HEAVY}), ("ruler", {"rule": .995}), ("matter", {"old": less}), ("way", {"old": np.array([OLD[0] * 1.0037, OLD[1], OLD[2]])}))}
gone_away = [[1 - v[sn] / ahead["nothing"][sn] for k, v in ahead.items() if k != "nothing"] for sn in (0, 1)]
check("Of what speaks against a constant up to 70 % goes away without supernovae if one point is off, and at most 35 % with Union3 (found by the fourteenth fresh reader)", .6 < max(gone_away[0]) < .71 and .3 < max(gone_away[1]) < .36, "; ".join(f"{k} {v[0]:.1f}, {v[1]:.1f}" for k, v in ahead.items()))
sudden = lambda z: least_squares(lambda p: miss(p[0] / 100, p[1], lambda q: p[2] + p[3] / (1 + np.exp(-(q - z) / .003)), USUAL, 1), [2.23, .142, .27, .04], bounds=([2, .12, 0, 0], [2.5, .16, 1, 1]), x_scale=[.01, .001, .01, .01])
steps = {z: sudden(z) for z in (.05, .08, .1, .11, .12, .15, .2, .3)}
z1 = min(steps, key=lambda z: steps[z].cost)
drop = steps[z1].x[3] / (steps[z1].x[2] + steps[z1].x[3])
check("One sudden step does nearly all of it: a loss of a tenth at redshift 0.1", base - 2 * steps[z1].cost > 9.7 and .1 <= z1 <= .12 and .08 < drop < .13, f"gains {base - 2 * steps[z1].cost:.2f}, at {z1}, {drop:.3f}")
near = ZS < z1 + .001
shift = np.where(near, 1., 0.)
best = least_squares(lambda p: np.concatenate([miss(p[0] / 100, p[1], lambda z: 0 * z + p[2], USUAL, 0), WS @ (predict(p[0] / 100, p[1], lambda z: 0 * z + p[2], FIX, USUAL)[2] + p[3] * shift - MU)]), [2.223, .142, .31, 0.], x_scale=[.01, .001, .01, .01])
check("A constant gains half of what the usual fit does if the two nearest bins of supernovae are off by 0.04 magnitudes", 6.5 < base - 2 * best.cost < 7.1 and abs(best.x[3]) < .1, f"gains {base - 2 * best.cost:.2f}, {best.x[3]:+.3f} magnitudes, {near.sum()} bins")

print("--- 2. Neutrinos")
check("The lightest they can be in all: 0.059 eV if two are light, 0.100 eV if two are heavy", abs(least["normal"] - .0587) < 3e-4 and abs(least["inverted"] - .1007) < 6e-4, f"{least['normal']:.4f}, {least['inverted']:.4f}")
sums = np.array([0, .03, .06, .09, .12, .16, .2, .25, .3])
even = [weigh(np.full(3, s / 3)) for s in sums]
top, step = {}, {}
for sn in (0, 1):
    for m in ("still", "15", "usual fit", "still, room bent"):
        c = np.array([fit(m, nu, sn) for nu in even])
        rise = np.interp(np.linspace(0, .3, 3001), sums, c - c.min())
        above = np.linspace(0, .3, 3001)[rise > 3.84]
        low = np.linspace(0, .3, 3001)[rise.argmin()]
        above = above[above > low]
        top[m, sn] = above[0] if len(above) else math.inf
        step[m, sn] = fit(m, weigh(three["inverted"](0.)), sn) - fit(m, weigh(three["normal"](0.)), sn)
        print(f"      {m:18s} {'with Union3' if sn else 'no supernovae'}: at most {top[m, sn]:.3f} eV, two heavy against two light: {step[m, sn]:+.2f}")
check("Dark energy that never gets denser does not leave more room for heavy neutrinos than a constant. It leaves less", all(top["15", s] < top["still", s] < .11 for s in (0, 1)))
check("Two heavy ones are worse by 2 to 2.5 in chi^2 with row 15. With the usual fit it makes no odds", all(2 < step["15", s] < 2.7 for s in (0, 1)) and all(step["usual fit", s] < .7 for s in (0, 1)))
bent = least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: 0 * z + p[2], USUAL, 0, p[3] / 100), [2.223, .142, .31, .1], x_scale=[.01, .001, .01, .1])
total = float(known(0, bent.x[1], USUAL)) + bent.x[2] + bent.x[3] / 100
okay, spread = bent.x[3] / 100 / total, math.sqrt(np.linalg.inv(bent.jac.T @ bent.jac)[3, 3]) / 100 / total
check("Our fit for a bent room gives DESI's own number, Omega_k = 0.0023 +- 0.0011", abs(okay - .0023) < .0005 and abs(spread - .0011) < .0003, f"{okay:.4f} +- {spread:.4f}")
check("If the room may be bent, there is no such limit", all(top["still, room bent", s] > .25 for s in (0, 1)))
first = brentq(lambda x: three["normal"](x).sum() - .0642, 0, .1)
check("DESI's own limit for a constant, 0.064 eV, is less than two heavy ones can weigh. Under it the lightest has less than 5 thousandths of an eV", least["inverted"] > .0642 and first < .005, f"{first * 1000:.1f}e-3 eV")

print("--- 3. Kinds")
KAPPA = .00554                                                                     # one field without spin (frozen_s2/5_two_sides.md)
wide = lambda N: math.sqrt(2 * KAPPA * N)                                          # least width of a cut, price 1/4 per area
check("With all 118 known kinds a cut is one Planck length wide, as in Sprint 2", abs(wide(118) - 1.14) < .01, f"{wide(118):.2f}")
UNIT = 5.34e25 / (2.17643e-5) ** 3 * 5.391e-44                                     # MacGibbon and Webber: dM/dt = -5.34e25 f / M^2 grams a second
share = {0: .267, .5: .147, 1: .060, 2: .007}                                      # f for each way of being, by spin
f_known = 4 * share[0] + 90 * share[.5] + 24 * share[1] + 2 * share[2]
alpha = UNIT * f_known
lost = lambda R, a: 8 * math.pi * a / (R / 2) ** 2                                 # what a hole loses in the time its edge needs for one natural tick, 8 pi M
check("A hole of ten Planck lengths loses half a percent of itself per tick to all known kinds. So it is a thing that lasts", .003 < lost(10, alpha) < .006, f"{lost(10, alpha):.4f}, life {5 ** 3 / 3 / alpha:.0f} Planck times")
small = 2 * math.sqrt(8 * math.pi * alpha)
check("Known kinds make trouble below about one Planck length, by both counts. Not at sqrt(118) = 10.9", small < 1.2 and wide(118) < 1.2, f"{small:.2f}, {wide(118):.2f}")
most = lambda R: (R * R / (2 * KAPPA), R * R / (32 * math.pi * UNIT * share[0]))
a, b = most(10.)
check("If our rules hold for holes of ten Planck lengths, there are at most some ten thousand light kinds, by both counts", 8e3 < a < 1e4 and 1e4 < b < 1.6e4, f"{a:.0f}, {b:.0f}")
reach = 1.973e-19 / 10 / 1.616e-35                                                 # 10 TeV in Planck lengths
check("What has been tested, 10 TeV, allows 10^32 kinds. That is Dvali's rule, and says nothing useful about dark matter", 1e32 < most(reach)[0] < 1e33, f"{most(reach)[0]:.0e}")

print("--- 4. Faint charges again")
e = math.sqrt(4 * math.pi / 137.036)
radius = lambda strength, spare=0.: 2 * math.sqrt(max(math.log(math.sqrt(2 * math.pi) / strength) - spare, 0) / math.pi)      # sign mended in turn 13
r0 = radius(1e-21 * e)
per = (2 * 4 - 26 * 12 + 7 * 22.5) / 180                                          # Sen 2012, matter part: scalars, vectors, Dirac fermions of the known kinds
logs = lambda copies: abs(copies * per) * math.log(4 * math.pi * r0 ** 2)
moved = {n: radius(1e-21 * e, logs(n)) - r0 for n in (1, 2, 10)}
check("The known kinds change the ways of such a hole by some 5 nats, and the radius by less than half a Planck length, downwards", per < 0 and 5 < logs(1) < 6 and -.5 < moved[1] < 0, f"{logs(1):.1f} nats, {moved[1]:.2f}")
check("With one hidden copy of them all it is less than one. With ten nothing is left of the limit", -1 < moved[2] < 0 and abs(moved[10] + r0) < 1e-9, f"{moved[2]:.2f}, {moved[10]:.2f}")
check("So a neutron charge of 1e-21 e would need thousands of hidden kinds, or a built-in length of 8 Planck lengths", most(r0)[0] > 5e3, f"{most(r0)[0]:.0f}")
back = {g: radius(g) for g in (1.9e-34, 1.9e-49)}
check("The least charge falls fast with the radius, but the radius that a found charge points to moves slowly", abs(back[1.9e-34] - 10) < .05 and abs(back[1.9e-49] - 12) < .05)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
