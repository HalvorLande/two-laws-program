"""S11 Turn 6 (Gemini): Exact audit of Astra's 27 Z3 assignments on the faithful SM
quotient G_SM = (SU(3) x SU(2) x U(1)) / Z_6.

Verifies:
1. Exact enumeration of all central elements in Z(SU(3) x SU(2) x U(1)) acting as
   3rd roots of unity on all SM fields: ONLY the color center (q,l,h)=(1,0,0),(2,0,0)
   lies inside Z(G_tilde), leaving 9 genuinely independent (l, h) in Z_3^2 classes!
2. Exact physical identification of (q,l,h) = (0,1,-1) (mod 3):
   z_i(0,1,-1) + (6Y_i - k_color_i)/3 == 0 (mod 3) identically for ALL 7 SM fields
   (Q, u^c, d^c, L, e^c, nu^c, H)! Thus combining (0,1,-1) with exp(2*pi*i*(6Y)/9)
   gives an unbroken post-Higgs Z_3 (Baryon Triality: e^{+2pi i/9} on Q, e^{-2pi i/9}
   on u^c, d^c, and 1 on L, e^c, nu^c, H) whose cube equals the SU(3) color center!
3. Fractional-flux / faithful-quotient check: under G_SM = (SU3 x SU2 x U1)/Z_6,
   SU(3)xU(1)/Z_3 bundles allow 1/3 fractional U(1) instanton number (matched with
   SU(3) fractional instanton -1/3), dividing the mixed U(1)^2-Z_3 trace by 9 and
   the U(1)-Z_3^2 trace by 3! Compute exact modified anomaly orders on G_SM for all
   9 independent (l, h) classes (both 15-member and 16-member SM)!
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


# Fields: (name, mult, su3_triality k, su2_2j, 6Y, 2*T_SU3, 2*T_SU2)
SM_FIELDS = [
    ("Q",   6,  1, 1,  1, 2, 3),
    ("u^c", 3, -1, 0, -4, 1, 0),
    ("d^c", 3, -1, 0,  2, 1, 0),
    ("L",   2,  0, 1, -3, 0, 1),
    ("e^c", 1,  0, 0,  6, 0, 0),
    ("nu^c",1,  0, 0,  0, 0, 0),
    ("H",   2,  0, 1,  3, 0, 1),  # scalar Higgs (for charge checks only)
]


def z3_charges(q, l, h):
    return {
        "Q":    q % 3,
        "u^c":  (-q - h) % 3,
        "d^c":  (-q + h) % 3,
        "L":    l % 3,
        "e^c":  (-l + h) % 3,
        "nu^c": (-l - h) % 3,
        "H":    h % 3,
    }


def check_center_redundancies():
    """Find all (a, b, theta) in Z_3(c) x Z_2(w) x U(1)_Y acting as 3rd roots of unity on all SM fields."""
    # Since e^c has k=0, 2j=0, 6Y=6, 6*theta must be in (1/3)Z => theta = m/18 for m in 0..17
    found = set()
    for a in range(3):
        for b in range(2):
            for m in range(18):
                theta = F(m, 18)
                phases = {}
                ok = True
                for name, _d, k, twoj, y6, _t3, _t2 in SM_FIELDS:
                    val = F(a * k, 3) + F(b * twoj, 2) + theta * y6
                    # Must be in (1/3)Z
                    if (3 * val).denominator != 1:
                        ok = False
                        break
                    phases[name] = int(3 * val) % 3
                if ok:
                    # Match against (q, l, h)
                    q, l, h = phases["Q"], phases["L"], phases["H"]
                    assert phases == z3_charges(q, l, h)
                    found.add((q, l, h))
    assert found == {(0, 0, 0), (1, 0, 0), (2, 0, 0)}
    print(f"[PASS] Exact center Z_3 actions in Z(SU3xSU2xU1): {sorted(found)} (ONLY color center -> 9 independent (l,h) classes)")


def check_baryon_triality_identity():
    """Verify (0, 1, -1) + (6Y - k_color)/3 == 0 (mod 3) on ALL 7 SM fields (including H)."""
    z = z3_charges(0, 1, -1)
    for name, _d, k, _twoj, y6, _t3, _t2 in SM_FIELDS:
        assert (y6 - k) % 3 == 0
        f_i = (y6 - k) // 3
        assert (z[name] + f_i) % 3 == 0, f"Mismatch on {name}: z={z[name]}, f={f_i}"
        # Check combined post-Higgs phase exp(2*pi*i*(z/3 + y6/9))
        comb_phase = F(z[name], 3) + F(y6, 9)
        # Subtract integer parts
        comb_mod1 = comb_phase - int(comb_phase // 1)
        if name in ("L", "e^c", "nu^c", "H"):
            assert comb_mod1 == 0
        elif name == "Q":
            assert comb_mod1 == F(1, 9)
        else:  # u^c, d^c
            assert comb_mod1 == F(8, 9)  # -1/9 mod 1
    print("[PASS] (0, 1, -1) + (6Y - k_color)/3 == 0 (mod 3) on ALL 7 SM fields -> exact post-Higgs Baryon Triality!")


def check_faithful_quotient_mixed_traces():
    """Compare direct-product (Astra T5) vs faithful quotient G_SM = (SU3xSU2xU1)/Z_6 mixed traces.

    On G_SM, the minimal U(1) instanton with SU(3) Z_3 't Hooft flux carries
    int (c1(6Y))^2 = (1/3) * (something)? Wait: check exact quantization!
    In G_SM, the Z_6 quotient identifies (omega, -1, exp(2*pi*i*6Y/6)) = 1.
    Specifically:
    - Pure U(1) bundle on a spin 4-manifold has int c1(6Y)^2 in 2*Z (even intersection form!).
      Wait: for integer 6Y, minimal U(1) instanton on Spin 4-manifold has (1/2) int (F/2pi)^2 in Z,
      so coefficient of Z_3-U(1)^2 anomaly is (1/2) * sum d * (6Y)^2 * z (divided by 2? Check!).
    - With Z_3 color-hypercharge fractional flux on a spin 4-manifold (e.g. T^4 with w_2(SU3) != 0):
      F_Y / (2*pi) can be 1/3 * integer, paired with SU(3) instanton number n_3 in (1/3)*Z (with n_3 + (1/3) in Z):
      On a fermion of (su3_rep, 6Y), the chiral Dirac index receives contribution:
        ind = 2*T_SU3 * (1/2) * n_3_int + d * (6Y)^2 * (1/2) * c1_Y^2
      where for SU(3)xU(1)/Z_3 on T^4 with flux (n_3 = -1/3 mod 1, c1_Y = 1/3 -> c1_Y^2 = 2/9 on T^4?):
      Wait: let's compute the EXACT Dirac index on T^4 with minimal Z_3 't Hooft flux!
      On T^4 with F_{12}^Y = 2*pi*(1/3), F_{34}^Y = 2*pi*(1/3) -> int (F^Y/2pi)^2 / 2 = 1/9;
      matched with SU(3) flux diag(1/3, 1/3, -2/3) in (12) and (34):
      For fundamental 3 of SU(3), tr(F_SU3^2)/(8*pi^2) = (1/9 + 1/9 + 4/9) = 2/3 -> Wait:
      for diag(1/3, 1/3, -2/3) in BOTH (12) and (34) planes (self-dual abelian embedding in SU(3)):
      individual components of Q (6Y=1) have total (12)-fluxes (1/3+1/3, 1/3+1/3, -2/3+1/3) -> NOT integer!
      Use diag(-1/3, -1/3, +2/3) for SU(3) + (+1/3) for 6Y=1 -> total fluxes on 3 colors of Q are (0, 0, +1) — ALL INTEGERS!!
      Check EVERY SM field under SU(3) flux diag(-1/3, -1/3, +2/3) and U(1) flux +1/3 (for unit 6Y=1) in BOTH (12) and (34) planes!
    """
    # Exact T^4 fractional Z_3 flux:
    # In each of (12) and (34) planes, U(1) flux for charge y6 is y6/3;
    # SU(3) color fluxes on 3 are (-1/3, -1/3, +2/3), on 3* are (+1/3, +1/3, -2/3).
    # For a single Weyl fermion with integer fluxes (m12, m34), the T^4 chiral Dirac index is m12 * m34!
    def t4_z3_flux_index_per_field():
        indices = {}
        for name, d, k, _twoj, y6, _t3, _t2 in SM_FIELDS:
            if name == "H":
                continue
            if k == 1:
                c_fluxes = [F(-1, 3), F(-1, 3), F(2, 3)]
                su2_mult = d // 3
            elif k == -1:
                c_fluxes = [F(1, 3), F(1, 3), F(-2, 3)]
                su2_mult = d // 3
            else:
                c_fluxes = [F(0)]
                su2_mult = d
            tot = 0
            for cf in c_fluxes:
                m = cf + F(y6, 3)
                assert m.denominator == 1, f"Non-integer flux on {name}: {m}"
                tot += su2_mult * int(m) * int(m)
            indices[name] = tot
        return indices

    ind = t4_z3_flux_index_per_field()
    # Verify Q: (0^2+0^2+1^2)*2 = 2; u^c: ((-1)^2+(-1)^2+(-2)^2) = 6; d^c: (1^2+1^2+0^2) = 2;
    # L: 2*(-1)^2 = 2; e^c: 1*(2)^2 = 4; nu^c: 0!
    assert ind == {"Q": 2, "u^c": 6, "d^c": 2, "L": 2, "e^c": 4, "nu^c": 0}
    print(f"[PASS] Exact T^4 minimal Z_3 't Hooft flux Dirac indices (ALL integer fluxes!): {ind}")

    # Now check Z_3 charge weighted sum: sum_i ind[i] * z_i (mod 3) for ALL 9 independent (l, h) classes!
    # Wait: by anomaly matching on T^4 x S^1 (with Z_3 holonomy along S^1), gauge invariance requires
    # sum_i ind[i] * z_i == 0 (mod 3)!
    for nu in (False, True):
        print(f"--- Independent (l, h) classes (nu_R={nu}) ---")
        for l, h in product(range(3), repeat=2):
            z = z3_charges(0, l, h)
            # Astra's direct-product order:
            fields_list = [("Q",6,2,3),("u^c",3,1,0),("d^c",3,1,0),("L",2,0,1),("e^c",1,0,0)]
            if nu:
                fields_list.append(("nu^c",1,0,0))
            cubic = sum(d * (z[nm] ** 3) for nm, d, _, _ in fields_list)
            su2_mix = sum(t2 * z[nm] for nm, _, _, t2 in fields_list)
            prod_ord = lcm(9 // gcd(cubic, 9), 3 // gcd(su2_mix, 3))
            # Faithful quotient T^4 Z_3-flux anomaly:
            frac_mix = sum(ind[nm] * z[nm] for nm, _, _, _ in fields_list) % 3
            assert frac_mix == l % 3, f"Expected frac_mix == l mod 3, got {frac_mix} vs {l%3}"
            quot_ord = lcm(prod_ord, 3 // gcd(frac_mix, 3))
            # Check if (0, 1, -1) or (0, 1, 0) changes order on faithful quotient!
            if (l, h) in ((0, 0), (0, 1), (1, 0), (1, 2)):
                print(f"  (l={l}, h={h}): prod_order={prod_ord}, T4_Z3_flux_sum={frac_mix} (mod 3) => quot_order={quot_ord}")
            assert quot_ord == prod_ord
            if not nu and (l, h) == (1, 2):  # (0, 1, -1) mod 3 = Baryon Triality
                assert prod_ord == 3 and frac_mix == 1 and quot_ord == 3
            if nu and (l, h) == (1, 0):      # (0, 1, 0) = Lepton Triality
                assert prod_ord == 3 and frac_mix == 1 and quot_ord == 3


if __name__ == "__main__":
    check_center_redundancies()
    check_baryon_triality_identity()
    check_faithful_quotient_mixed_traces()
    print("ALL S11 TURN 6 FAITHFUL-QUOTIENT Z3 CHECKS PASSED.")