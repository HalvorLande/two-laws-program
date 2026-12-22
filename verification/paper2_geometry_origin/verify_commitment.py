"""Checks for commitment.md. Requires numpy. Runs in a few seconds.

1. promise  A path answer kept with error e caps visibility at 2 sqrt(e(1-e)).
2. paper3   Paper 3's recovery table and relay rows under the definition.
3. holders  Every holder of a copy must take part in an erasure.
4. rate     Sealing at rate G stops ZZ entanglement iff sin(wt) <= sinh(Gt).
"""
import math
import numpy as np

rng = np.random.default_rng(20261221)
TOL = 1e-9


def trace_norm(m):
    return float(np.linalg.svd(m, compute_uv=False).sum())


def random_state(*shape):
    z = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return z / np.linalg.norm(z)


def check_promise():
    """|b> -> |D_b> on A (within reach) x H (holder). D_b is a dA x dH matrix."""
    tightest = 1.0
    for _ in range(4000):
        da, dh = rng.integers(1, 6, size=2)
        d0, d1 = random_state(da, dh), random_state(da, dh)
        lam = trace_norm(d0 @ d1.conj().T)          # best visibility using A
        t0, t1 = d0.T @ d0.conj(), d1.T @ d1.conj()  # holder's two states
        e = (1 - trace_norm(t0 - t1) / 2) / 2        # holder's best error
        cap = 2 * math.sqrt(max(e * (1 - e), 0))
        assert lam <= cap + 1e-7, (lam, cap)
        tightest = min(tightest, cap - lam)
    # Equality: pure holder states, nothing else recorded.
    for c in np.linspace(0, 1, 101):
        d0 = np.array([[1.0, 0.0]])
        d1 = np.array([[c, math.sqrt(1 - c * c)]])
        lam = trace_norm(d0 @ d1.T)
        e = (1 - math.sqrt(1 - c * c)) / 2
        assert abs(lam - 2 * math.sqrt(e * (1 - e))) < 1e-7
    print("promise: 4,000 random recordings obey V <= 2 sqrt(e(1-e)); pure records attain it")
    for e in (0.0, 0.01, 0.1, 0.5):
        print(f"  answer kept with error {e:4.2f}: visibility at most {2*math.sqrt(e*(1-e)):.3f}")


def check_paper3():
    x, phi = 0.606888, 1.293369
    v, c, s = math.exp(-x * x / 2), math.cos(phi), math.sin(phi)
    assert abs((1 - v * s) / 2 - 0.1) < 1e-5
    for kappa, printed in ((1, 1.0), (0.5, 0.776703), (0, 0.636941)):
        # tr_E |D_0><D_1| in the probe's Y basis, vacuum noise averaged.
        m = 0.5 * np.array([[c, kappa * (v + s)], [kappa * (v - s), c]])
        f = (1 + trace_norm(m)) / 2
        assert abs(f - printed) < 2e-6, (kappa, f)
        print(f"paper3: copy overlap {kappa}: visibility within reach {2*f-1:.6f}, F = {f:.6f}")
    # Keeping the 90% answer inside the laboratory also caps the visibility.
    print(f"  same probe, laboratory keeps its own 90% answer: at most {2*math.sqrt(.09):.3f}")
    rows = {"accelerate": .803265, "delivered": .849107, "dropped": .803265}
    vis = {k: 2 * f - 1 for k, f in rows.items()}
    nu = 0.66  # F = 0.83
    verdict = {k: u <= nu for k, u in vis.items()}
    assert verdict == {"accelerate": True, "delivered": False, "dropped": True}
    print("  relay rows at V <= 0.66:", verdict, "-> no verdict at recombination")


def check_holders():
    """GHZ path record with n unit copies; r of them join the erasure."""
    for n in range(1, 7):
        for r in range(n + 1):
            d0, d1 = np.zeros((2**r, 2**(n-r))), np.zeros((2**r, 2**(n-r)))
            d0[0, 0], d1[-1, -1] = 1, 1
            lam = trace_norm(d0 @ d1.T)
            assert abs(lam - (1.0 if r == n else 0.0)) < TOL
    print("holders: with 1-6 exact copies, visibility is 1 if all holders join, otherwise 0")


def min_pt(two_theta, d):
    z = np.array([1, -1])
    psi = np.array([np.exp(-0.5j * two_theta * a * b) for a in z for b in z]) / 2
    rho = np.outer(psi, psi.conj()).reshape(2, 2, 2, 2)
    for i, j, k, l in np.ndindex(2, 2, 2, 2):
        rho[i, j, k, l] *= (d if i != k else 1) * (d if j != l else 1)
    return np.linalg.eigvalsh(rho.transpose(0, 3, 2, 1).reshape(4, 4)).min()


def check_rate():
    for wt in np.linspace(0.01, 1.5, 40):
        for ratio in (0, .2, .5, .9, .99, 1.01, 1.5, 3):
            gt = ratio * wt
            d = math.exp(-gt)
            low = min(((1 - d*d) - 2*d*math.sin(wt)) / 4, 1)
            entangled = min_pt(wt, d) < -1e-12
            assert entangled == (math.sin(wt) > math.sinh(gt) + 1e-12)
            if entangled:
                assert abs(min_pt(wt, d) - low) < TOL
    print("rate: entangled iff sin(wt) > sinh(Gt), on 320 cases; never if G >= w")
    G, hbar = 6.67430e-11, 1.054571817e-34
    m, sep, L = 1e-14, 250e-6, 450e-6
    w = G * m * m / (2 * hbar) * (1/(L-sep) + 1/(L+sep) - 2/L)
    print(f"  m = 1e-14 kg, paths 250 um, centres 450 um: w = {w:.4f}/s, 1/w = {1/w:.1f} s")


if __name__ == "__main__":
    check_promise()
    check_paper3()
    check_holders()
    check_rate()
    print("all checks passed")
