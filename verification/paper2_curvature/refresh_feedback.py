"""Does intermittent observation maintain a physical contrast? Exact finite test.

Python 3.10+, standard library. A readable state i means the pair (i,3-i).
Each tick begins at the physical sampling boundary. A fresh independent
clock may trigger one noisy class observation with a disturbing transfer.
Only an authorized controller can apply a feedback pulse. A compulsory,
unobserved exchange follows all these operations BEFORE the next sample.

Records are blank at the sampling boundary. One binary latch carries the
report, a second the optional disturbance flag. Each can be represented by
(b,1-b), with an unused lane held at (0,1), so the joint energy is five.
Fees below count instrument uses, occupied bits, writes, clears and unit
transfers. They are not heat. Fresh random inputs and a fixed schedule
are specified channels, not a free archive of noise realizations.

Only at a trigger can the controller choose identity or FLIP. It sees
the report and, in tagged mode, the backaction flag. Neither the sensor
error nor the environment ticket is disclosed. There is no other level
access. The probe samples the population and cannot signal the controller.
The optimal rate is specific to these authorities and to the clock.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


LEVELS = range(4)
FLIP = (1, 0, 3, 2)          # A single involutive command, independent of i.
IDLE = (0, 1, 2, 3)
ENV = (IDLE, (1, 0, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2))
ERROR = F(1, 8)
DISTURB = F(1, 8)
RHO = F(1, 2)
TARGET = F(3, 16)


def sign(i):
    return 1 if i in (0, 3) else -1


def law(z):
    return tuple((1+sign(i)*z)/4 for i in LEVELS)


def bit(p):
    return ((0, 1-p), (1, p))


def stationary_contrast(r, feedback, tagged):
    injection = (1-2*ERROR)*(1 if tagged else 1-2*DISTURB)
    return RHO*r*injection/(1-RHO+RHO*r) if feedback else F(0)


def check_actuators():
    for op in (FLIP, *ENV):
        assert sorted(op) == list(LEVELS)
        for i, j in enumerate(op):
            assert op[j] == i and abs(i-j) <= 1
            assert i + (3-i) == j + (3-j) == 3
    for i in LEVELS:
        assert F(sum(sign(op[i]) for op in ENV), 4) == RHO*sign(i)
        assert sign(FLIP[i]) == -sign(i)


def outcomes(i, r, feedback, tagged):
    """Tagged mode requires a separate recovery checkpoint before feedback."""
    for trigger, p in bit(r):
        if not trigger:
            yield i, p, {}
            continue
        for (wrong, q), (hit, h) in product(bit(ERROR), bit(DISTURB)):
            report = int(sign(i) < 0) ^ wrong
            flag = hit if tagged else 0
            disturbed = FLIP[i] if hit else i
            recovered = FLIP[disturbed] if flag else disturbed
            assert not tagged or recovered == i
            pulse = report if feedback else 0
            result = FLIP[recovered] if pulse else recovered
            # Charge every issued record slot and every clear, including
            # zero reports. Count actual changes of latch values separately.
            yield result, p*q*h, dict(
                observe=1, written=1+tagged, cleared=1+tagged,
                latch_flips=2*(report+flag), backaction=hit,
                recovery=flag, feedback=pulse,
                # If no intermediate checkpoint is owed, both pulses can
                # instead be one XOR-controlled pulse (sometimes none).
                fused=flag ^ pulse)


def experiment(r, feedback, tagged):
    z = stationary_contrast(r, feedback, tagged)
    p = law(z)
    assert min(p) > 0 and sum(p) == 1
    assert sum(i*p[i] for i in LEVELS) == F(3, 2)
    flow = [Counter() for _ in LEVELS]
    bill = defaultdict(F)
    for i in LEVELS:
        for j, prob, charges in outcomes(i, r, feedback, tagged):
            for name, amount in charges.items():
                bill[name] += p[i]*prob*amount
            for op in ENV:
                flow[i][op[j]] += prob/4
                bill["environment"] += p[i]*prob*(op[j] != j)/4
        assert sum(flow[i].values()) == 1
    out = tuple(sum(p[i]*flow[i][j] for i in LEVELS) for j in LEVELS)
    assert out == p
    assert sum(out[i]*sign(i) for i in LEVELS) == z
    # exp(-2 dH/dz) at fixed mean energy, evaluated without logarithms.
    odds = p[0]/p[1]
    assert odds == (1+z)/(1-z)
    assert (odds > 1) == (r > 0 and feedback)
    assert bill["observe"] == r
    assert bill["written"] == bill["cleared"] == r*(1+tagged)
    assert bill["backaction"] == r*DISTURB
    assert bill["recovery"] == r*tagged*DISTURB
    assert bill["feedback"] == r*feedback*(1-(1-2*ERROR)*z)/2
    assert bill["fused"] <= bill["recovery"] + bill["feedback"]
    assert bill["environment"] == (3-z/RHO)/8
    # Balance bounds, independent of the optimality argument. At stationarity
    # the pre-ENV contrast is z/RHO. Each unit transfer can change contrast
    # by at most two. Count backaction as well as any corrective pulses.
    required = abs(z)*(1/RHO-1)/2
    assert min(r, bill["backaction"]+bill["fused"]) >= required
    # The independent uncorrected disturbance multiplies z by 1-2r*DISTURB.
    assert bill["fused"] >= required+r*DISTURB*abs(z)
    return z, bill


def check_bound():
    # Condition on any older record, including past actions. The last
    # independent unobserved ENV gate implies |prior| <= RHO. A current
    # trigger discloses no state. Even allowing arbitrary previous memory,
    # deterministic feedback has only four choices of sign after observing
    # the report. Randomized choices are convex mixtures.
    for tagged in (False, True):
        eta = 1 if tagged else 1-2*DISTURB
        best = eta*(1-2*ERROR)
        assert 1-2*ERROR >= RHO
        for action in product((-1, 1), repeat=2):
            for prior in (-RHO, RHO):  # affine in the prior
                value = F(0)
                for s, (wrong, prob) in product((-1, 1), bit(ERROR)):
                    report = int(s < 0) ^ wrong
                    value += (1+s*prior)/2*prob*s*action[report]*eta
                assert abs(value) <= best
                assert (value == best) == (action == (1, -1))
        threshold = TARGET*(1-RHO)/(RHO*(best-TARGET))
        assert threshold == (F(1, 3) if tagged else F(1, 2))
        z, bill = experiment(threshold, True, tagged)
        assert z == TARGET
        # Scaling with the observation rate at the origin is finite.
        for j in range(1, 21):
            rate = F(1, 2**j)
            assert 0 < stationary_contrast(rate, True, tagged) <= best*rate
        print(f"Target {TARGET}, tagged={tagged}, reserved bits {1+tagged}, "
              f"minimum iid refresh rate {threshold}")
        print("  " + ", ".join(f"{k}={v}" for k, v in bill.items()))


def washout():
    # Withdraw the apparatus completely. A real bias cannot be confused
    # with a final read taken just after feedback.
    z = TARGET
    p = law(z)
    for t in range(1, 17):
        p = tuple(sum(p[op[i]] for op in ENV)/4 for i in LEVELS)
        assert p == law(z*RHO**t)


def periodic():
    """Fixed schedules, sampling uniformly over the cycle, no phase feedback.

    A gap of length g following a refresh contributes at most
    best * (1 - 2**(-g)) to the sum of sampled contrasts. The decreasing
    successive increments favor gaps as equal as possible. This is an
    average criterion, not a contract for the worst sampling time.
    """
    for tagged, gaps in ((False, (2, 2, 2, 3, 3)), (True, (3, 4, 4))):
        best = (1-2*ERROR)*(1 if tagged else 1-2*DISTURB)
        period = sum(gaps)
        rate = F(len(gaps), period)
        # At most this average for the given clock. Repeating the feedback
        # rule attains each gap bound, with no appeal to an observed state.
        avg = best*sum(1-RHO**g for g in gaps)/period
        assert avg == TARGET > stationary_contrast(rate, True, tagged)
        longest = 2 if tagged else 1
        assert best*RHO**longest >= TARGET > best*RHO**(longest+1)
        # For any rate, the piecewise linear envelope in rate has positive
        # slope 1-(j+2)/2**(j+1) on [1/(j+1),1/j], j>=1.
        for horizon in range(1, 129):
            for triggers in range(1, horizon+1):
                j, longer = divmod(horizon, triggers)
                total = (triggers-longer)*(1-RHO**j)+longer*(1-RHO**(j+1))
                assert (best*total/horizon >= TARGET) == (F(triggers, horizon) >= rate)
        print(f"Periodic target, tagged={tagged}, mean rate {rate}, "
              f"{period} scheduler phases, gaps {gaps}.")


def price_difference():
    """Tagged minus ordinary cost coefficients with a recovery checkpoint."""
    def prices(r, tagged):
        z, bill = experiment(r, True, tagged)
        assert z == TARGET and bill["environment"] == F(21, 64)
        if tagged:
            assert bill["fused"] == F(229, 1536)
        return (bill["observe"], bill["written"]+bill["cleared"], 1+tagged,
                bill["backaction"]+bill["recovery"]+bill["feedback"])

    a = prices(F(1, 2), False)
    b = prices(F(1, 3), True)
    assert tuple(y-x for x, y in zip(a, b)) == (-F(1, 6), F(1, 3), 1, -F(13, 256))


if __name__ == "__main__":
    check_actuators()
    price_difference()
    check_bound()
    washout()
    periodic()
    for j in range(65):
        for feedback, tagged in product((False, True), repeat=2):
            experiment(F(j, 64), feedback, tagged)
    print("260 stationary kernels checked. Observation alone leaves zero contrast.")
    print("Without further control the contrast halves per compulsory exchange.")
