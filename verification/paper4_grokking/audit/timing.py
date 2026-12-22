"""Does a 10% rank drop come before unseen accuracy starts to rise?"""
import numpy as np

from .common import crossing, fitted, load, panels, third


def report(name, traces, outcomes, key):
    delayed, never, gaps, first, unmeasured = [], [], {.05: [], .1: [], .5: [], .9: []}, [], 0
    for run, rows in traces.items():
        fit, event = fitted(rows), crossing(outcomes[run])
        if fit is None:
            continue
        # The horizon study stopped recording rank at 5,000, so later drops are unseen.
        rank = {r["step"]: r[key] for r in rows if r.get(key)}
        if fit not in rank:
            unmeasured += 1
            continue
        steps = [s for s in rank if s >= fit]
        drop = third(steps, [rank[s] <= .9*rank[fit] for s in steps])
        if event is None:
            never.append(drop is not None)
        elif event-fit >= 1000:
            delayed.append(drop is not None)
            if drop is not None:
                accuracy = {r["step"]: r["accuracy"] for r in outcomes[run]}
                first.append(accuracy[drop-200])
                for level, values in gaps.items():
                    values.append(crossing(outcomes[run], level)-drop)
    print(f"{name}: drop in {sum(delayed)}/{len(delayed)} delayed runs, "
          f"{sum(never)}/{len(never)} fitted runs that never generalized, "
          f"{unmeasured} without a rank at fit")
    print(f"  median unseen accuracy when the drop first appeared {np.median(first):.2f}")
    for level, values in gaps.items():
        v = np.array(values)
        print(f"  against {level:.0%} accuracy: before {(v > 0).sum()}, tied {(v == 0).sum()}, "
              f"after {(v < 0).sum()}, median lead {np.median(v):.0f}")


if __name__ == "__main__":
    pilot = {**load("results/dev.json"), **load("results/test.json")}
    report("pilot, hidden rank", load("results/features.json.gz"), pilot, "rank")
    p = panels()
    for name in ("functional", "replication"):
        report(f"{name}, hidden rank", *p[name][:2], "rank")
        report(f"{name}, output rank", *p[name][:2], "functional")
    traces, outcomes = p["horizons"][:2]
    report("horizons, output rank", traces, {**load("horizons/results/dev.json"), **outcomes}, "rank")
