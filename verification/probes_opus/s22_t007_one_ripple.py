"""Sprint 22, turn 7 (Opus). Things that answer to the same ripple trade momentum through it. So they have one strength.

Q = sum f_i P_i is the flux that the ripple reads far away; P is the total. Let a massless ripple of spin 2 be sent out by A with strength f_A
and felt by B with strength e_B. The question of row cone, step 6: must things that change each other also trade momentum? For this pair: yes.

1. The amplitude for one ripple between two spin-0 things, any masses, in d = 2 to 6: its source is conserved, and it is not zero near the
   forward direction, at any speeds. The one exception is d = 2 at rest, where nothing pulls.
2. In such a trade the totals P and Q are both kept only if f_A = f_B; and momentum balance ties what is felt to what is sent.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t007_one_ripple.py
"""
import numpy as np

rng = np.random.default_rng(2271)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


def meet(d, mA, mB, k, angle):      # elastic, seen from the centre: momenta (E, p), before and after
    a, b = np.linalg.qr(rng.normal(size=(d, 2)))[0].T
    after = np.cos(angle)*a+np.sin(angle)*b
    EA, EB = np.hypot(k, mA), np.hypot(k, mB)
    return [np.r_[e, s*k*v] for e, s, v in ((EA, 1, a), (EB, -1, a), (EA, 1, after), (EB, -1, after))]


def table(p, q, eta, m):            # what a spin-0 thing sends out when it goes from p to q
    return np.outer(p, q)+np.outer(q, p)-np.linalg.inv(eta)*(p@eta@q-m*m)


print("--- 1. One ripple between two things ---")
leak, least = 0., {}
for d in range(2, 7):
    eta = np.diag([1.]+[-1.]*d)
    low = np.inf
    for _ in range(3000):
        mA, mB = (0. if rng.random() < .2 else 10**rng.uniform(-3, 1) for _ in "AB")
        k = 10**rng.uniform(-3, 2)
        pA, pB, qA, qB = meet(d, mA, mB, k, 1e-3)
        TA, TB = table(pA, qA, eta, mA), table(pB, qB, eta, mB)
        q = eta@(qA-pA)
        leak = max(leak, np.abs(q@TA).max()/np.abs(TA).max()/np.abs(q).max(), np.abs(q@TB).max()/np.abs(TB).max()/np.abs(q).max())
        low3 = lambda T: eta@T@eta
        pull = (TA*low3(TB)).sum()-(TA*eta).sum()*(TB*eta).sum()/(d-1)
        low = min(low, pull/(4*(pA@eta@pB)**2))
    least[d] = low
check("what a thing sends out is conserved, in all 15000 meetings", leak < 1e-6, f"worst leak {leak:.0e}")
check("the ripple hands over momentum at every speed and for all masses, light included, in d = 3 to 6",
      all(least[d] > .99*(d-2)/(d-1) for d in range(3, 7)), "least amplitude x q^2 / 4 (pA.pB)^2: "+str({d: round(float(v), 3) for d, v in least.items()})
      + ", on paper (d-2)/(d-1)")
check("in d = 2 it goes to zero for things at rest", 0 <= least[2]+1e-4 < .02, "no pull there")

print("--- 2. Both totals kept ---")
worst = 0.
for _ in range(2000):
    d = rng.integers(3, 6)
    mA, mB, fA, fB = rng.uniform(.1, 3, 4)
    pA, pB, qA, qB = meet(d, mA, mB, rng.uniform(.1, 3), rng.uniform(.01, 3))
    change = fA*(qA-pA)+fB*(qB-pB)
    worst = max(worst, np.abs(change-(fA-fB)*(qA-pA)).max())
check("the change of Q in a trade is (f_A - f_B) x (momentum handed over)", worst < 1e-12, "so Q is kept only if f_A = f_B")

print("     On paper: with several ripples, things that share one have the same strength for each. Groups that share none stay free.")
print(f"\nALL {len(checks)} CHECKS PASS")
