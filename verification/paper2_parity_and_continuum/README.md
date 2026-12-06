# Paper 2 Verification Suite: Parity Selection, 4D Continuum, and Adversarial Lemma Audits

This directory contains the reproducible computational laboratories and exact JSON receipts backing **Paper 2** (*The Great Occlusion: Parity-Exact Selection of the 4D Continuum, Gauge Freeze-Out, and Classical Spacetime*). See [`DERIVATION.md`](DERIVATION.md) for the complete mathematical derivation and claim-by-claim status ledger.

## Core Laboratories (7 Scripts + 5 Receipts)

| Script | Receipt | What It Verifies |
|---|---|---|
| `signature_lattice.py` | — | Real Clifford algebras $Cl(p,q)$, spinor dimensions, and $(p,q)$ signature lattice |
| `algebra_tomography.py` | — | Non-associative / division-algebra tomographic capacity bounds (cites `../paper2_public_ledger_capacity/DERIVATION.md`) |
| `parity_tournament.py` | `tournament_results.json` | Parity-exact tournament across candidate $(p,q)$ signatures isolating Lorentzian $(3,1)$ |
| `exhaustiveness_audit.py` | `exhaustiveness_results.json` | Finite-budget exhaustiveness over causal posets and signature candidates |
| `gauge_selection_audit.py` | `gauge_selection_results.json` | Anomaly-free gauge-group freeze-out audit ($SU(3)\times SU(2)\times U(1)$ selection under chiral/anomaly constraints) |
| `m10_to_manifold_audit.py` | `m10_to_manifold_results.json` | $M_{10}$ holonomy-to-manifold handoff checks |
| `critical_point_audit.py` | `critical_point_results.json` | Pure Einstein–Hilbert FRG fixed-point audit (including the $D=6$ fixed point $g_* \approx 13.7949, \lambda_* \approx 0.2592$) and gauge-coupling power-counting regime |

## Independent Tri-Team Adversarial Audits (Lemmas A–C)

To prevent confirmation bias on the three deepest open mathematical bottlenecks of Paper 2—**Lemma A** (asymptotic safety / FRG continuation), **Lemma B** (simplicial / CDT continuum limit), and **Lemma C** (unfoliated causal-set Kleitman–Rothschild barrier)—three independent adversarial audit runs were commissioned and are preserved verbatim here:

- [`lemmas_astra/`](lemmas_astra/) — Audit Team 1 (**Astra**): `lemma_a_frg.py`, `lemma_b_simplicial.py`, `lemma_c_unfoliated.py`, JSON receipts, and `LEMMAS_REPORT.md`.
- [`lemmas_gemini/`](lemmas_gemini/) — Audit Team 2 (**Gemini-Twin**): independent clean-room `lemma_a_frg.py`, `lemma_b_simplicial.py`, `lemma_c_unfoliated.py`, JSON receipts, and `LEMMAS_REPORT.md`.
- [`lemmas_fable/`](lemmas_fable/) — Audit Team 3 (**Fable**): independent multi-method suite (`run_lemma_{a,b,c}.py` covering $f(R)$, quadratic matter, spectral dimension, CDT $(1+1)$/$(2+1)$, transfer matrix, exact/Lorentzian/MCMC posets), consolidated JSON receipts, and `LEMMAS_REPORT_INDEPENDENT.md`.

All findings from these audits—including the recovered $D=6$ Einstein–Hilbert fixed point, the two-layer $2^{N^2/4}$ poset loophole, the $\Theta(N \ln N)$ sparse-bipartite barrier, and mini-superspace caveats—were folded back into `critical_point_audit.py`, `DERIVATION.md`, and the published text of Paper 2.
