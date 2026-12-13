# The seven papers · v1.3.0

[Read the section headings in order](reading_path.md) or choose a paper below. Each title has a PDF and a LaTeX source. The separate [coherence-depth manuscript](1_coherence_depth_LMCS.pdf) gives the formal background for sealing and retains its own edition.

| Paper | Title | Pages | What the paper investigates |
|---|---|---:|---|
| **[Paper 00](paper_00_overview_guide.pdf)** · [Source](paper_00_overview_guide.tex) | *Two Laws, One Turnstile: An Undergraduate Guide to Constructive Idealism, Fundamental Physics, and Emergent Mind* | 14 | A guided tour of the program: from typed code and the Curry–Howard trinity to physics, grokking, and agency. |
| **[Paper 0](foundations_reality.pdf)** · [Source](foundations_reality.tex) | *Coherent Possibility and Selective Actualization: A Two-Level Framework for Foundational Explanation* | 24 | Why an account of possible continuations still needs a rule for eligibility. Ties may remain. |
| **[Paper 1](paper_1_constructive_idealism_and_the_m10_horizon.pdf)** · [Source](paper_1_constructive_idealism_and_the_m10_horizon.tex) | *Constructive Idealism and the $M_{10}$ Horizon: From Primitive Judgment to the Arena of Perspective* | 17 | [Formal results](../proofs/agda/Wall1/README.md) on public access, symmetry breaking, comparison paths and the proposed fixed-jet test. |
| **[Paper 2](paper_2_the_great_occlusion.pdf)** · [Source](paper_2_the_great_occlusion.tex) | *The Great Occlusion: Cosmogenesis, 4D Continuum Condensation, and the Freeze-Out of Physical Law Under the Two Laws* | 19 | [Three tests](../verification/paper2_parity_and_continuum/DERIVATION.md) leave one survivor among 35 candidates. The origin of the physical assumptions and the continuum limit remain open. |
| **[Paper 3](paper_3_the_two_sides_of_the_turnstile.pdf)** · [Source](paper_3_the_two_sides_of_the_turnstile.tex) | *The Two Sides of the Turnstile: Quantum Alternatives, Gravitational Records, and Horizon Irreversibility* | 11 | [Decoder audit](../output/pdf/paper_3_decoder_audit.pdf) · [Tidal readout](../output/pdf/paper_3_tidal_recovery.pdf) · [Recovery and horizons](../output/pdf/paper_3_horizon_access.pdf) · [Derivations and checks](../verification/paper3_horizon_turnstile/README.md) |
| **[Paper 4](paper_4_the_ladder_and_the_loss.pdf)** · [Source](paper_4_the_ladder_and_the_loss.tex) | *The Ladder and the Loss: Emergence, Perplexity, and Efficient Novelty Under Finite Capacity* | 10 | Can a fall in effective rank help forecast delayed generalization? [Prospective study](../research_proposal_liam_grokking.pdf). |
| **[Paper 5](paper_5_compression_is_not_a_witness.pdf)** · [Source](paper_5_compression_is_not_a_witness.tex) | *Compression Is Not a Witness: Perplexity-Driven Models, Lived Perspectives, and the Threshold of Artificial Mind* | 10 | What a booking assistant can promise and why its commitments leave subjective experience unsettled. |

## Where to begin

- For an introduction, start with Paper 00. Paper 0 develops the two laws. Paper 1 adds a philosophical interpretation and formal tests.
- For physics, start with Paper 3 on the signals a laboratory can receive. Paper 2 explores why access might be restricted in the first place.
- For learning, start with Paper 4 on memorization and generalization. Paper 5 asks when to treat a system as an agent with continuing obligations.
- For formal results, follow Paper 1's technical postscript into the [Agda proofs](../proofs/agda/).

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
