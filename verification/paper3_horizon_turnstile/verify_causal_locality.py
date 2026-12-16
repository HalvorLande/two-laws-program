"""Can a phase bit ever return? A finite-memory, identical-past control.

In units c = a = 1 the lab reaches recombination (T,X) = (0,0) at rest.
It follows (sinh tau, cosh tau - 1) up to that event. A subsequent drive
choice, absent from the inherited record, continues the motion or coasts.
A right-moving report has constant U = T-X. The accelerator has U < 1
for every finite proper time, while coasting gives U = tau. A relay at
X = -2 receives the last left-going signal at T = 2, processes and stores
one bit, then transmits at T = 3. Its earliest return has U = 5.

Grant only a noiseless source qubit and any delivered classical bit. No
other field access or branch-dependent coupling occurs after recombination.
Before receipt the unread relay is trace preserving, so both recoveries
agree. After receipt the coaster gains strictly. Even the yes/no predicate
"will recovery ever improve?" therefore differs on the same initial data.
With independent fair drive choice, any present predictor succeeds with
probability 1/2. Paper 0, Definition 5 permits comparing currently encoded
options and their immediate consequences. Using which later history actually
occurs would require extra input. This tests that distinction for the stated
access model only.
"""
from cmath import exp as cexp, phase
from math import asin, cos, cosh, exp, inf, isclose, log1p, nextafter, pi, sin, sinh, sqrt


def lab(tau, accelerating):
    """Event and four-velocity. The same path precedes both futures."""
    if accelerating or tau < 0:
        return (sinh(tau), cosh(tau)-1), (cosh(tau), sinh(tau))
    return (tau, 0), (1, 0)


def arrival(u, accelerating):
    """First reception after recombination for a positive null coordinate."""
    assert u > 0
    if accelerating:
        return -log1p(-u) if u < 1 else inf
    return u


def mu(k):
    return exp(-k*k/2)


def conditional(k, v, s):
    """Matched channel of collector.md, k = sqrt(N), Q = Y_delta/k.

    Both branches have standard normal Q and relative phase exp(i k Q).
    Grant a qubit meter initially |0>, a rotation Ry(asin(v sin Q)) and
    X readout. The rotation generator integrated over the gate has norm
    at most asin(v)/2. This is an ideal bounded observable of one real
    smearing, with no claim of a realizable gravitational detector.
    The bit s has probability (1+s v sin Q)/2 given Q, hence 1/2 on
    either branch. Fourier averaging gives the conditional coherence.
    """
    return mu(k) + 0.5j*s*v*(mu(k-1) - mu(k+1))


def check_meter(k, v):
    # Independently integrate the two readout amplitudes and complex phases.
    step = 0.01
    for s in (-1, 1):
        prob = cross = 0.0
        for i in range(-900, 901):
            q = i*step
            angle = asin(v*sin(q))/2
            weight = step*mu(q)/sqrt(2*pi) * (cos(angle)+s*sin(angle))**2/2
            prob += weight
            cross += weight*cexp(1j*k*q)
        assert isclose(prob, 0.5, abs_tol=1e-13, rel_tol=0)
        assert abs(cross/prob - conditional(k, v, s)) < 1e-13


def recovery(tau, receipt, k, v):
    # In record_recovery.md the cross block is scalar before reception,
    # diagonal afterwards. Conditional phase corrections attain its trace norm.
    terms = [conditional(k, v, s)/2 for s in (-1, 1)]
    if tau < receipt:
        terms = [sum(terms)]
    aligned = sum(z*cexp(-1j*phase(z)) for z in terms)
    assert abs(aligned - sum(map(abs, terms))) < 1e-14
    return (1 + aligned.real)/2


def check_certificates(before, after):
    """At the common record, lack of delivery is still possible.

    The values are optimal overlaps for the fixed one-bit model at tau=5.
    Enumerate every sound positive/negative report on reachable fibers.
    """
    scores = (before, after, before)  # accelerator, delivered, dropped

    def certify(indices, target):
        assert indices
        blocked = [scores[i] < target for i in indices]
        return all(blocked), not any(blocked)

    coarse = (0, 1, 2)
    assert certify(coarse, 0.80) == (False, True)
    assert certify(coarse, 0.83) == (False, False)
    assert certify(coarse, 0.85) == (True, False)
    assert certify((0, 2), 0.83) == (True, False)
    assert certify((1,), 0.83) == (False, True)
    for target in (0.8, before, 0.83, after, 0.85, 1.0):
        for mask in range(1, 8):
            cell = [i for i in coarse if mask & (1 << i)]
            yes, no = certify(cell, target)
            for pos in (False, True):
                for neg in (False, True):
                    if all((not pos or scores[i] < target) and
                           (not neg or scores[i] >= target) for i in cell):
                        assert (not pos or yes) and (not neg or no)
            assert all(not flag or finer for flag, finer in
                       zip(certify(coarse, target), (yes, no)))


def main():
    k, v = 1.0, 0.8  # Illustrative channel, no mass calibration.
    check_meter(k, v)
    distance, delay = 2.0, 1.0
    sent = distance + delay
    u = sent + distance
    coast, accel = arrival(u, False), arrival(u, True)
    assert lab(-1, False) == lab(-1, True)
    assert lab(0, False) == lab(0, True) == ((0, 0), (1, 0))
    assert coast == 5 and accel == inf
    for accelerating in (False, True):
        (t, x), _ = lab(coast, accelerating)
        interval = (t-sent)**2 - (x+distance)**2
        assert (interval < 0 if accelerating else interval == 0)
    assert arrival(1, True) == inf  # Equality is only approached asymptotically.
    (t, x), _ = lab(arrival(0.75, True), True)  # Inside horizon.
    assert isclose(t-x, 0.75)
    before = (1 + mu(k))/2
    for tau in (0, distance, distance+delay, nextafter(coast, 0)):
        assert recovery(tau, coast, k, v) == recovery(tau, accel, k, v) == before
    after = recovery(coast, coast, k, v)
    check_certificates(before, after)
    for tau in (coast, coast+1, 1e6):
        assert before == recovery(tau, accel, k, v) < recovery(tau, coast, k, v) == after < 1
        assert recovery(tau, inf, k, v) == before  # Missed packet or dropped report.
        assert recovery(tau, coast, k, 0) == before  # Independent random bit.
    print(f"Coasting receipt tau={coast:g}. Continued acceleration: no receipt.")
    print(f"F_rec until receipt = {before:.12f}. With the bit = {after:.12f}.")
    print("PASS: identical past, causal delay, one-bit phase gain and no-report controls.")


if __name__ == "__main__":
    main()
