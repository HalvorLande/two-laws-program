"""Sprint 5, turn 35. Two sentences that Gemini's attack in turn 34 made sharper.

Part 1  "What a step brings about" = the order that is there after it, even if all ways were alike before.
        From within it is ln k, whatever the rule. In a room of fixed size, without loss, it is none. With a stranger it is none.
        And whatever was there before, the step adds just as much to it.
Part 2  Heat in a growing room, with strangers, other halves and ways from within, stirred after every step:
        openness of each, added up = what has come in open, less what other halves took away, + what is shared.

Run:  python -B -X utf8 -W error s5_t035_what_a_rule_brings_about.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def S(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-13]
    return float(-(w * np.log2(w)).sum())


def order(rho):
    return np.log2(len(rho)) - S(rho)


def rule(D, k=1):
    q, r = np.linalg.qr(rng.normal(size=(D * k, D)) + 1j * rng.normal(size=(D * k, D)))
    return q * (np.diag(r) / abs(np.diag(r)))


def some(D):
    a = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho = a @ a.conj().T
    return rho / np.trace(rho).real


print("--- 1. What a step brings about")
within, same, stranger, adds = [], [], [], []
for _ in range(80):
    D, k = int(rng.integers(2, 7)), int(rng.integers(2, 5))
    v, u, w = rule(D, k), rule(D), rule(D * k)
    alike, before = np.eye(D) / D, some(D)
    within.append(abs(order(v @ alike @ v.conj().T) - np.log2(k)))
    same.append(abs(order(u @ alike @ u.conj().T)))
    stranger.append(abs(order(w @ np.kron(alike, np.eye(k) / k) @ w.conj().T)))
    adds.append(max(abs(order(v @ before @ v.conj().T) - order(before) - np.log2(k)), abs(order(u @ before @ u.conj().T) - order(before)),
                    abs(order(w @ np.kron(before, np.eye(k) / k) @ w.conj().T) - order(before))))
check("A step from within brings about ln k, whatever the rule", max(within) < 1e-9, "80 rules")
check("A step without loss in a room of fixed size brings about none. Nor does one with a stranger", max(same) < 1e-9 and max(stranger) < 1e-9, "80 rules of each kind")
check("Whatever order was there before, each of the three adds just as much to it as it brings about", max(adds) < 1e-9)

print("--- 2. Heat in a room that grows in all three ways")
off, gross, taken = 0., 0., 0
for _ in range(40):
    # each place is a yes or no. The outer halves that have not come in yet stand last, and are never stirred
    kinds = list(rng.permutation(["within", "stranger", "half", "within", "half"]))
    psi, inside, outside, net, came = np.ones(1, complex), 0, 0, 0., 0.
    waiting = []
    order_in = []                                                                  # axes of psi that are inside
    axes = 0
    pair = np.array([1, 0, 0, 1], complex) / np.sqrt(2)
    plan = []
    for kind in kinds:
        plan.append(kind)
        if kind == "half":
            plan.append("partner")
    # let some partners come later
    for i in range(len(plan) - 1):
        if plan[i] == "partner" and rng.random() < .5 and plan[i + 1] != "partner":
            plan[i], plan[i + 1] = plan[i + 1], plan[i]
    for kind in plan:
        if kind == "within":
            psi = np.multiply.outer(psi, np.array([1, 0], complex)) if axes else np.array([1, 0], complex)
            order_in.append(axes)
            axes += 1
        elif kind in ("stranger", "half"):                                         # both are open, for the rest of the pair is outside
            psi = np.multiply.outer(psi, pair.reshape(2, 2)) if axes else pair.reshape(2, 2)
            order_in.append(axes)
            if kind == "half":
                waiting.append(axes + 1)
            axes += 2
            net, came = net + 1, came + 1
        else:
            order_in.append(waiting.pop(0))
            net -= 1
            taken += 1
        n, m = len(order_in), axes - len(order_in)
        rest = [a for a in range(axes) if a not in order_in]
        mat = np.transpose(psi, order_in + rest).reshape(2 ** n, 2 ** m)
        together = S(mat @ mat.conj().T)
        if n > 1:                                                                  # stir any two, also a half whose partner is still outside
            i, j = rng.choice(n, 2, replace=False)
            t = np.moveaxis(mat.reshape((2,) * n + (-1,)), (i, j), (0, 1))
            t = (rule(4) @ t.reshape(4, -1)).reshape(t.shape)
            mat = np.moveaxis(t, (0, 1), (i, j)).reshape(2 ** n, -1)
            psi = np.transpose(mat.reshape((2,) * axes), np.argsort(order_in + rest))
        each = 0.
        for i in range(n):
            t = np.moveaxis(mat.reshape((2,) * n + (-1,)), i, 0).reshape(2, -1)
            each += S(t @ t.conj().T)
        shared = each - S(mat @ mat.conj().T)
        off = max(off, abs(together - net), abs(each - net - shared))
        gross = max(gross, abs(each - came - shared))
check("Openness of each, added up = come in open, less taken away by other halves, + what is shared", off < 1e-8 and taken > 50, f"40 rooms, {taken} other halves")
check("Without the words about other halves it would be false", gross > .9, f"off by up to {gross:.1f} bits")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
