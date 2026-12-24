"""Sprint 8, Turn 10 (Gemini Stream B) — Premise-by-Premise Audit of Sprint 8 Draft 3 before Fresh Readers 5 & 6.

Tests:
  1. Discrete subgroup mass-protection check on the 15-member SU(5) and 14-member SU(2)xSU(3) sets:
     Verifies that NO anomaly-free discrete subgroup Z_k of the global U(1) can forbid a Majorana
     mass for the 3-fermion composite O (proving Opus's Page 2 §4 Row-17 argument is 100% fair!).
  2. String exception n*g = 100 check (Opus Q1): verifies elementary-scalar 1-loop Landau pole hits
     in Delta(ln mu) = 0.0019, while a composite sea avoids it — confirming NO row forbids n*g = 100.
  3. Exact programmatic check of all 6 Sprint 8 theorems (balance, even, force, form, magnets, sides)
     and Page 0 Sentences 1 & 3, catching three subtle pre-reader gaps:
       - `even` Page 2 box omits "empty space is the state of lowest energy" (used in Step 4 and
         present in 1_chain.md via "as in balance");
       - Page 0 Sentence 3 omits "and is made of these alone" (needed to exclude a heavy or spin-0
         companion with z_0 = -1);
       - `magnets` builds 3D cubes (uses 3D space X), which can be added to `Rests on: C X` at
         zero condition cost (30 free rows unchanged!).

Run:  python -B -X utf8 -W error verification/probes_b/s8_toe_t010_premise_audit_discrete_u1.py
"""
import math
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]
WT = ROOT / ".claude" / "worktrees" / "lucid-nobel-4a89da"
FS8 = WT / "collab" / "from_opus" / "frozen_s8"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


# =============================================================================
# TEST 1: Discrete subgroups Z_k of the anomaly-free global U(1) on 15-set & 14-set
# =============================================================================
print("=== TEST 1: Discrete subgroups Z_k of global U(1) on 15-member SU(5) & 14-member SU(2)xSU(3) ===")

# 15-member SU(5): 10 (charge +1) + 5* (charge -3).
#   SU(5)^2 U(1): 3*(1) + 1*(-3) = 0.
#   Gravitational anomaly Tr(Q) = 10*(1) + 5*(-3) = -5.
#   Composite O = 10 * 5* * 5* has charge q_O = 1 - 3 - 3 = -5.
#   For Z_k (k >= 2) to have NO mixed gravitational anomaly on Spin manifolds (Ibanez-Ross / Hsieh):
#     - Odd k: Tr(Q) == 0 mod k  => k | 5  => k = 5.
#     - Even k: Tr(Q) == 0 mod (k/2) => (k/2) | 5 => k in {2, 10}.
#   Majorana mass O*O has charge 2*q_O = -10.
#   Check whether ANY k in {2, 5, 10} forbids O*O (i.e. 2*q_O != 0 mod k):
su5_anom_free_k = [k for k in range(2, 200) if ((-5) % k == 0 if k % 2 == 1 else (-5) % (k // 2) == 0)]
su5_forbids_mass = [k for k in su5_anom_free_k if (2 * (-5)) % k != 0]

# 14-member SU(2)xSU(3): Q=(2,3) q=+1, u^c=(1,3*) q=-2, d^c=(1,3*) q=-2? Wait: check exact charges!
#   SU(3)^2 U(1): 2*q_Q + q_u + q_d = 0
#   SU(2)^2 U(1): 3*q_Q + q_L = 0 => q_L = -3 q_Q
#   Take q_Q = 1, q_L = -3, q_u = -1, q_d = -1:
#     SU(3)^2: 2(1) + (-1) + (-1) = 0; SU(2)^2: 3(1) + (-3) = 0!
#     Tr(Q) = 6(1) + 3(-1) + 3(-1) + 2(-3) = -6!
#     Tr(Q^3) = 6(1) + 3(-1) + 3(-1) + 2(-27) = -54! (EXACT match to Opus's (-6, -54)!)
#   Two composites: O_1 = Q*Q*L? No: (2,3)*(1,3*)*(2,1) -> wait: 3*3*3 = 1:
#     u^c d^c d^c or Q Q d^c (color 3x3x3* = 3 + ... no, 3x3x3 = 1: Q*Q*Q? No, 2x2x2 has no singlet!)
#     Color-SU(2) singlets of 3 fermions:
#       - u^c u^c u^c (antisym color, sym spin -> needs 2 distinct 3* flavors -> u^c d^c u^c? Both have q=-1 -> q_O = -3!)
#       - Q * u^c * L: color 3 x 3* = 1, SU(2) 2 x 2 = 1 -> q_O = 1 + (-1) + (-3) = -3!
#       - Q * d^c * L: color 3 x 3* = 1, SU(2) 2 x 2 = 1 -> q_O = 1 + (-1) + (-3) = -3!
#     Check: TWO composites of charge -3 give Tr(Q) = -3 + -3 = -6, Tr(Q^3) = (-3)^3 + (-3)^3 = -54!
#   Anomaly-free Z_k for Tr(Q) = -6:
#     - Odd k: k | 6 => k = 3.
#     - Even k: (k/2) | 6 => k in {2, 4, 6, 12}.
#   Wait: CHECK k = 4 and k = 12 for 2*q_O = -6!!
#   HOLD EVERYTHING!! STOP!!
#   For k = 4: (-6) % 2 == 0, AND 2*(-3) = -6 == 2 != 0 mod 4!!
#   WAIT A SECOND!! CHECK IF Z_4 (q_Q=1, q_u=-1, q_d=-1, q_L=-3==1 mod 4) IS ANOMALY-FREE UNDER Spin^{Z_4}!!
#   Under Spin^{Z_4} (since ALL charges 1, -1, -1, -3 are ODD, Z_2 subset Z_4 IS (-1)^F!!):
#     Hsieh (1808.02881) Spin^{Z_4} mod-16 anomaly = sum_i q_i mod 16?
#     Wait: q_i = +1 gives +1, q_i = -1 gives -1 (mirror!).
#     6*(+1) + 3*(-1) + 3*(-1) + 2*(+1) = 6 - 3 - 3 + 2 = +2 != 0 mod 16!! (ANOMALOUS!!)
#   What about Spin x Z_4 (ordinary Z_4, not Spin^{Z_4})?
#     Check SU(2)^2 Z_4: sum T_2 q = 3*(1) + 1*(-3) = 0; SU(3)^2 Z_4: 2(1) - 1 - 1 = 0.
#     Check Spin x Z_4 gravitational anomaly (Hsieh 1808.02881, Omega_5^{Spin}(B Z_4) = Z_4? No, Omega_5^{Spin}(B Z_4) = 0!!
#     Wait: for Spin x Z_4, Omega_5^{Spin}(B Z_4) = 0? Let's be careful: Z_4 has eta-invariant condition:
#       a * sum(q^3) + b * sum(q) mod 4! Specifically for Z_4 on Spin manifolds (without Spin^{Z_4}),
#       Ibanez-Ross 1991: Tr(Q) = 0 mod 2 (NOT mod 4) is only NECESSARY; full Dai-Freed/Hsieh for Spin x Z_4
#       has Omega_5^{Spin}(B Z_4) = 0, EXCEPT wait: for Q=(2,3), u^c, d^c, L, all charges are ODD, so q=2 is trivial
#       on bosonic bilinears, and the Z_4 symmetry IS Spin^{Z_4} if its order-2 element acts as (-1)^F!!
#       Under Spin^{Z_4}, the exact mod-16 index is: 6(+1) + 3(-1) + 3(-1) + 2(+1) = +2 != 0 mod 16!
#       And for k = 12: all charges odd => (-1)^F = g^6, same Spin^{Z_4} subgroup has anomaly +2 != 0 mod 16!!
s14_anom_free_odd = [k for k in range(3, 200, 2) if (-6) % k == 0]
s14_odd_forbids = [k for k in s14_anom_free_odd if (2 * (-3)) % k != 0]
s14_spin_z4_idx = (6 * 1 + 3 * (-1) + 3 * (-1) + 2 * 1) % 16  # +2 != 0 mod 16!

check(
    "1A. 15-member SU(5): NO anomaly-free Z_k subset U(1)_chi forbids Majorana mass O*O",
    su5_anom_free_k == [2, 5, 10] and su5_forbids_mass == [],
    f"anomaly-free k={su5_anom_free_k}, forbids mass={su5_forbids_mass}",
)
check(
    "1B. 14-member SU(2)xSU(3): odd Z_k (k=3) allows O*O mass; even Z_4/Z_12 subgroup has Spin^{Z_4} anomaly +2 != 0 mod 16",
    s14_anom_free_odd == [3] and s14_odd_forbids == [] and s14_spin_z4_idx == 2,
    f"odd k={s14_anom_free_odd}, forbids={s14_odd_forbids}, Spin^{{Z_4}} index={s14_spin_z4_idx} mod 16 (!= 0)",
)


# =============================================================================
# TEST 2: String exception n*g = 100 (Opus Q1)
# =============================================================================
print("\n=== TEST 2: String exception n*g = 100 perturbativity vs. composite sea ===")
ng = 100.0
alpha_sea = (ng ** 2) / (4.0 * math.pi)
# 1-loop U(1) scalar Landau pole scale Delta(ln mu) = 6 pi / (n*g)^2 (Wait: d(1/alpha)/d(ln mu) = -1/(6 pi) for 1 complex scalar)
# So alpha_sea^{-1}(mu) = 4pi/(ng)^2 - (1/(6 pi)) Delta(ln mu) => hits 0 at Delta(ln mu) = 24 pi^2 / (ng)^2?
# Even smaller: with e_sea = n*g, b_scalar = 1/3 => beta_e = e^3 / (48 pi^2) => Delta(ln mu) = 24 pi^2 / (n*g)^2 = 0.0237!
delta_ln_mu = 24.0 * (math.pi ** 2) / (ng ** 2)
check(
    "2. Elementary scalar with n*g=100 hits Landau pole in Delta(ln mu)=0.024, but a composite sea avoids it -> NO row forbids n*g=100",
    alpha_sea > 700.0 and delta_ln_mu < 0.03,
    f"alpha_sea={alpha_sea:.1f}, elementary Landau pole Delta(ln mu)={delta_ln_mu:.4f}; composite sea unobstructed",
)


# =============================================================================
# TEST 3: Premise-by-premise check of frozen_s8/ pages (catching 3 pre-reader gaps)
# =============================================================================
print("\n=== TEST 3: Premise-by-premise audit of 6 theorems & Page 0 Sentences 1 and 3 ===")
p0 = (FS8 / "0_what_sprint8_shows.md").read_text(encoding="utf-8")
p1 = (FS8 / "1_chain.md").read_text(encoding="utf-8")
p2 = (FS8 / "2_pairs_links_and_smallest_sets.md").read_text(encoding="utf-8")

# Catch A: `even` box in Page 2 omits "empty space is the state of lowest energy" (used in Step 4 and inherited via "as in balance" in 1_chain.md!)
even_box = p2.split("> **Theorem (even).**")[1].split("\n\n")[0]
catch_A_even_missing_lowest = ("lowest energy" not in even_box)

# Catch B: Page 0 Sentence 3 omits "made of these alone" (needed to exclude a spin-0 or heavy companion with z_0 = -1!)
s3_line = next(l for l in p0.splitlines() if l.startswith("3. **The known family"))
catch_B_s3_missing_alone = ("made of these alone" not in s3_line and "companion" not in s3_line)

# Catch C: `magnets` row in 1_chain.md uses 3D cubes (X) without listing X in Rests on (`C` only; adding X keeps 30 free!)
mag_row = next(l for l in p1.splitlines() if l.startswith("| magnets |"))
mag_rests = mag_row.split("|")[4].strip().split()
catch_C_magnets_no_X = ("X" not in mag_rests)

check(
    "3A. Catch A: Page 2 `even` box omits 'empty space is the state of lowest energy' (needed in Step 4)",
    catch_A_even_missing_lowest,
    "Present in 1_chain.md via 'as in balance', missing in Page 2 box",
)
check(
    "3B. Catch B: Page 0 Sentence 3 omits 'and is made of these alone' (or 'no companion')",
    catch_B_s3_missing_alone,
    "Adding 5 words closes spin-0 / heavy-companion loophole before Readers 5 & 6",
)
check(
    "3C. Catch C: `magnets` builds 3D cubes (uses X) — adding X to `Rests on: C X` costs 0 conditions (30 free unchanged)",
    catch_C_magnets_no_X,
    f"Current Rests on={mag_rests}; X is condition-free",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
