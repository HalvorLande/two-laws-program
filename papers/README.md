# Papers (00 through 5)

All seven papers in this directory include both compiled PDFs and full LaTeX sources (`pdflatex`; Paper 0 also uses `bibtex` with `foundations_reality_refs.bib`).

## Complete Paper Map

| # | File | Title | Pages | Role in the Program |
|---|---|---|---|---|
| **00** | [`paper_00_overview_guide.pdf`](paper_00_overview_guide.pdf) | *Two Laws, One Turnstile: An Undergraduate Guide to Constructive Idealism, Fundamental Physics, and Emergent Mind* | 16 | Undergraduate-accessible entry point: typing intuition pump, Curry–Howard–Voevodsky, $d_{\mathrm{obl}}=2$ sealing, MUH comparison, full map, honest scorecard |
| **0** | [`foundations_reality.pdf`](foundations_reality.pdf) | *Coherent Possibility and Selective Actualization: A Two-Level Framework for Foundational Explanation* | 34 | Metaphysically neutral bedrock: Constitutive Law (with $d_{\mathrm{obl}}=2$ local-satisfiability witness) and Selective Law |
| **1** | [`paper_1_constructive_idealism_and_the_m10_horizon.pdf`](paper_1_constructive_idealism_and_the_m10_horizon.pdf) | *Constructive Idealism and the $M_{10}$ Horizon: From the Act of Judgment to the Kinematic Arena of Perspective* | 12 | Philosophical & formal hub: three-tier ontology, one parent law $\to$ three limiting regimes, Law 1 $d_{\mathrm{obl}}=2$ companion witness (`doi:10.5281/zenodo.20235005`), and the machine-checked $M_{10}$ boundary |
| **2** | [`paper_2_the_great_occlusion.pdf`](paper_2_the_great_occlusion.pdf) | *The Great Occlusion: Parity-Exact Selection of the 4D Continuum, Gauge Freeze-Out, and Classical Spacetime* | 22 | Speculative Physics Wing (Part I): $(3,1)$ Lorentzian selection, 4D continuum survival, gauge-group freeze-out, and explicit Lemma A–C boundaries |
| **3** | [`paper_3_the_two_sides_of_the_turnstile.pdf`](paper_3_the_two_sides_of_the_turnstile.pdf) | *The Two Sides of the Turnstile: Quantum Indeterminacy, General Relativity, and the One-Bit Horizon Boundary* | 12 | Speculative Physics Wing (Part II): QM/GR as the two faces of $\Gamma \vdash a : A$ and the universal one-bit horizon turnstile |
| **4** | [`paper_4_the_ladder_and_the_loss.pdf`](paper_4_the_ladder_and_the_loss.pdf) | *The Ladder and the Loss: Finite-Capacity Emergence, Grokking, and the Thermodynamics of Perplexity* | 9 | Intelligence Wing (Part I): finite-capacity regime ($\gamma/\kappa$), grokking as phase transition, and perplexity thermodynamics |
| **5** | [`paper_5_compression_is_not_a_witness.pdf`](paper_5_compression_is_not_a_witness.pdf) | *Compression Is Not a Witness: Synthetic Minds, the Epistemic Firewall, and Precautionary Ethics for Artificial Intelligence* | 9 | Intelligence Wing (Part II): epistemic firewall between compression and witness-bearing subjectivity, and precautionary AI ethics |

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
