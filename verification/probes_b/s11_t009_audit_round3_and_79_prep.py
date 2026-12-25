"""S11 Turn 9 (Gemini): Independent SymPy audit of Astra's S(U3 x U2) Chern-character
identities, 4 cyclic Z_3 subgroups, and structural skeleton of the 79-row chain for
Opus's Turn 10 row-by-row audit.
"""
import csv
from pathlib import Path
import sympy as sp


def check_chern_identities_sympy():
    a1, a2, b1, b2 = sp.symbols("a1 a2 b1 b2")
    x = b1 + b2
    a3 = -x - a1 - a2  # det(A) * det(B) = 1 => c1(A) + c1(B) = 0
    A = [a1, a2, a3]
    B = [b1, b2]

    def ch1(roots):
        return sp.expand(sum(roots))

    def ch2(roots):
        return sp.expand(sum(r ** 2 for r in roots) / 2)

    # Faithful S(U3 x U2) bundles for the 5 SM chiral multiplets (+ optional singlet 1):
    # Q: A tensor B; u^c: Lambda^2(A); d^c: A*; L: B*; e^c: det(B)
    roots_Q  = [a + b for a in A for b in B]
    roots_uc = [A[0] + A[1], A[0] + A[2], A[1] + A[2]]
    roots_dc = [-a for a in A]
    roots_L  = [-b for b in B]
    roots_ec = [b1 + b2]

    q, l, h = sp.symbols("q l h")
    fields = [
        (roots_Q,  q),
        (roots_uc, -q - h),
        (roots_dc, -q + h),
        (roots_L,  l),
        (roots_ec, -l + h),
    ]

    sum_z_ch2 = sp.expand(sum(z * ch2(r) for r, z in fields))
    sum_z2_ch1 = sp.expand(sum((z ** 2) * ch1(r) for r, z in fields))

    c2_B = sp.expand(b1 * b2)
    assert sp.expand(sum_z_ch2 - (-(3 * q + l) * c2_B)) == 0
    assert sp.expand(sum_z2_ch1 - (-2 * h * (3 * q + l) * x)) == 0
    print("[PASS] SymPy exact S(U3xU2) Chern identities: "
          "sum z ch2 = -(3q+l) c2(B), sum z^2 ch1 = -2h(3q+l) x")


def check_four_cyclic_z3_subgroups():
    # Modulo color center (q -> q+1), the 9 classes are (l, h) in Z_3^2.
    # Excluding (0,0), the 8 nontrivial elements pair up by inversion (l,h) <-> (-l,-h) mod 3:
    nontriv = [(l, h) for l in range(3) for h in range(3) if (l, h) != (0, 0)]
    subgroups = set()
    for l, h in nontriv:
        subgroups.add(frozenset({(l, h), ((-l) % 3, (-h) % 3)}))
    assert len(subgroups) == 4
    print(f"[PASS] Exactly {len(subgroups)} nontrivial cyclic Z_3 subgroups modulo color center: "
          f"{sorted(sorted(s)[0] for s in subgroups)}")


def check_79_row_skeleton():
    rm = Path("papers/physics/row_map.csv")
    with rm.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter=";"))
    assert len(rows) == 79
    by_paper = {}
    for r in rows:
        p = r["paper"]
        by_paper[p] = by_paper.get(p, 0) + 1
    assert by_paper == {"I": 42, "II": 28, "III": 8, "IV": 1}
    print(f"[PASS] 79-row map verified (read-only): {by_paper}")


if __name__ == "__main__":
    check_chern_identities_sympy()
    check_four_cyclic_z3_subgroups()
    check_79_row_skeleton()
    print("ALL S11 TURN 9 INDEPENDENT CHECKS PASSED.")