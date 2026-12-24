"""Sprint 7, turn 19. How strongly do the data speak against row 15?

The usual fit and "dark energy never gets denser" do not lie inside each other. So one cannot read the gap between them as
two numbers too many (found by the seventh fresh reader). Here we make up data from a history that row 15 allows, fit both,
and count how often the gap is as large as the real one. The history is the best one, or the best constant (ninth fresh reader).

A long run (S7-19) gave 11 of 2459 without supernovae, and the seventh reader found 10 of 2400. With Union3 it gave 9 of 1098.
With a constant as the truth it gave 21 of 2461 and 65 of 1221. The ninth reader found 27 of 3051 and 41 of 969.
This script makes a shorter run and checks that it fits.

Run:  python -B -X utf8 -W error s7_t019_made_up_data.py      (about 90 seconds, on all cores)
"""
import os
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import contextlib
import io
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(job):
    seed, sn, seconds, constant = job
    text = (HERE / "s7_t005_neutrinos_and_kinds.py").read_text(encoding="utf-8")
    world = {"__file__": str(HERE / "s7_t005_neutrinos_and_kinds.py"), "__name__": "part"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text[:text.index('base = fit("still", USUAL, 1)')], world)               # the data and the fits of turn 5
    np, fit, miss, least_squares = world["np"], world["fit"], world["miss"], world["least_squares"]
    rng, usual = np.random.default_rng(seed), world["USUAL"]
    knot = world["FINE"] if sn else world["KNOT"]
    n, at = len(knot), np.log1p(knot)
    history = lambda p: lambda z: np.interp(np.log1p(z), at, p[2] + np.concatenate([[0], np.cumsum(p[3:])]))
    starts = [2.24, .14, .326] + [1e-4] * (n - 1), [2.23, .142, .26] + [.015] * 6 + [1e-3] * (n - 7)
    best = min((least_squares(lambda p: miss(p[0] / 100, p[1], history(p), usual, sn), s, bounds=([2, .12, 0] + [0] * (n - 1), [2.5, .16, 1] + [2] * (n - 1)),
                              x_scale=np.maximum(np.abs(np.array(s)), .02) * .1 + 1e-3, max_nfev=300) for s in starts), key=lambda r: r.cost)
    real = 2 * best.cost - fit("usual fit", usual, sn)
    if constant:
        best = least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: 0 * z + p[2], usual, sn), [2.223, .142, .31], x_scale=[.01, .001, .01])
        history = lambda p: lambda z: 0 * z + p[2]
    o, t, mu = world["predict"](best.x[0] / 100, best.x[1], history(best.x), world["FIX"], usual)
    noise = lambda w: np.linalg.pinv(w) @ rng.normal(size=w.shape[0])
    many = as_large = 0
    start = time.time()
    while time.time() - start < seconds:
        world["DATA"], world["OLD"], world["MU"] = o + noise(world["white"]), np.array([t, best.x[0] / 100, best.x[1]]) + noise(world["whiteold"]), mu + noise(world["WS"])
        as_large += fit("15", usual, sn, knot) - fit("usual fit", usual, sn) >= real
        many += 1
    return (sn, constant), real, many, int(as_large)


if __name__ == "__main__":
    from scipy.stats import binom, norm
    results = []

    def check(name, ok, detail=""):
        results.append(bool(ok))
        print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)

    long_run = {(0, False): (11, 2459), (1, False): (9, 1098), (0, True): (21, 2461), (1, True): (65, 1221)}
    said = {(0, False): 2.8, (1, False): 2.6, (0, True): 2.6, (1, True): 1.95}
    cores = max(4, min(12, os.cpu_count() or 4))
    with ProcessPoolExecutor(cores) as pool:
        got = list(pool.map(run, [(1900 + i, i % 2, 75, i % 4 > 1) for i in range(cores)]))
    for sn, word in (((0, False), "Without supernovae, best history"), ((1, False), "With Union3, best history"), ((0, True), "Without supernovae, constant"), ((1, True), "With Union3, constant")):
        real = next(r for s, r, _, _ in got if s == sn)
        many, large = (sum(x[k] for x in got if x[0] == sn) for k in (2, 3))
        share = long_run[sn][0] / long_run[sn][1]
        check(f"{word}: the real gap is {real:.1f}. The long run found it in {100 * share:.1f} % of made-up data, or {norm.isf(share / 2):.1f} standard deviations", abs(norm.isf(share / 2) - said[sn]) < .06)
        check(f"{word}: this run fits that", many > 40 and binom.sf(large - 1, many, share) > .002 and binom.cdf(large, many, share) > .002, f"{large} of {many}")
    print(f"\n{sum(results)}/{len(results)} checks passed")
    sys.exit(0 if all(results) else 1)
