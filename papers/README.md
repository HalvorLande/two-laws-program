# Papers (00 through 5)

Each of the seven papers below includes a compiled PDF and full LaTeX source. The separate [coherence-depth manuscript](1_coherence_depth_LMCS.pdf) gives the formal background for sealing.

## Complete Paper Map

| # | File | Title | Pages | Role in the Program |
|---|---|---|---|---|
| **00** | [`paper_00_overview_guide.pdf`](paper_00_overview_guide.pdf) | *Two Laws, One Turnstile: An Undergraduate Guide to Constructive Idealism, Fundamental Physics, and Emergent Mind* | 15 | Introduction to typing, Curry–Howard–Voevodsky, $d_{\mathrm{obl}}=2$ sealing and the status of each paper's claims |
| **0** | [`foundations_reality.pdf`](foundations_reality.pdf) | *Coherent Possibility and Selective Actualization: A Two-Level Framework for Foundational Explanation* | 34 | Metaphysically neutral bedrock: Constitutive Law (with $d_{\mathrm{obl}}=2$ local-satisfiability witness) and Selective Law |
| **1** | [`paper_1_constructive_idealism_and_the_m10_horizon.pdf`](paper_1_constructive_idealism_and_the_m10_horizon.pdf) | *Constructive Idealism and the $M_{10}$ Horizon: From Primitive Judgment to the Arena of Perspective* | 16 | **v1.2.0** · [Source](paper_1_constructive_idealism_and_the_m10_horizon.tex) · [Formal results](../proofs/agda/Wall1/README.md) on public access, covariant symmetry breaking, comparison paths and the fixed jet |
| **2** | [`paper_2_the_great_occlusion.pdf`](paper_2_the_great_occlusion.pdf) | *The Great Occlusion: Cosmogenesis, 4D Continuum Condensation, and the Freeze-Out of Physical Law Under the Two Laws* | 22 | Conditional tests of $(3,1)$ Lorentzian selection, 4D continuum survival and gauge-group freeze-out, with the assumptions behind Lemmas A–C |
| **3** | [`paper_3_the_two_sides_of_the_turnstile.pdf`](paper_3_the_two_sides_of_the_turnstile.pdf) | *The Two Sides of the Turnstile: Quantum Mechanics, General Relativity, and the One-Bit Horizon Boundary* | 12 | **v1.2.0** · [Source](paper_3_the_two_sides_of_the_turnstile.tex) · [Derivations and checks](../verification/paper3_horizon_turnstile/README.md) distinguish record readability, recovery and causal access. The calculations yield no universal mass threshold. |
| **4** | [`paper_4_the_ladder_and_the_loss.pdf`](paper_4_the_ladder_and_the_loss.pdf) | *The Ladder and the Loss: Emergence, Perplexity, and Efficient Novelty Under Finite Capacity* | 9 | **Prospective empirical test** · [Liam's research proposal v1.1](../research_proposal_liam_grokking.pdf) asks whether compression improves forecasts of delayed generalization on held-out runs. |
| **5** | [`paper_5_compression_is_not_a_witness.pdf`](paper_5_compression_is_not_a_witness.pdf) | *Compression Is Not a Witness: Perplexity-Driven Models, Lived Perspectives, and the Threshold of Artificial Mind* | 9 | Limits of inferring subjectivity from compression and their implications for AI ethics |

## Recommended Reading Tracks

- **Start here (everyone):** Paper 00 $\to$ Paper 1.
- **Physics & Cosmology track:** Paper 00 $\to$ Paper 1 $\to$ Paper 2 $\to$ Paper 3.
- **Machine Learning, Emergence & AI Ethics track:** Paper 00 $\to$ Paper 1 $\to$ Paper 4 $\to$ Paper 5.
- **Foundations & Formal Rigor track:** Paper 0 $\to$ Paper 1 $\to$ [`../proofs/agda/`](../proofs/agda/).

## Rebuilding the PDFs

From inside `papers/`:

```bash
# Paper 0 (uses BibTeX)
pdflatex foundations_reality.tex
bibtex foundations_reality
pdflatex foundations_reality.tex
pdflatex foundations_reality.tex

# Papers 00 and 1-5 (run twice for cross-references and TOC/figures)
pdflatex paper_00_overview_guide.tex && pdflatex paper_00_overview_guide.tex
pdflatex paper_1_constructive_idealism_and_the_m10_horizon.tex && pdflatex paper_1_constructive_idealism_and_the_m10_horizon.tex
pdflatex paper_2_the_great_occlusion.tex && pdflatex paper_2_the_great_occlusion.tex
pdflatex paper_3_the_two_sides_of_the_turnstile.tex && pdflatex paper_3_the_two_sides_of_the_turnstile.tex
pdflatex paper_4_the_ladder_and_the_loss.tex && pdflatex paper_4_the_ladder_and_the_loss.tex
pdflatex paper_5_compression_is_not_a_witness.tex && pdflatex paper_5_compression_is_not_a_witness.tex
```
