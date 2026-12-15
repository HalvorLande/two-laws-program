# The seven papers · v1.5.0

[Paper 2 §§3–5](paper_2_the_great_occlusion.pdf#page=5) now bring the two mathematical supplements and the [curvature tests](../verification/paper2_curvature/README.md) into one argument. The discrete models and their limitations appear in the [technical postscript](paper_2_the_great_occlusion.pdf#page=21).

**Paper 2 research supplement** · [How much of a continuous spacetime survives a finite record?](../output/pdf/paper_2_continuity_and_finite_records.pdf) · [Source](../verification/paper2_cohesive_pilot/continuity_and_finite_records.tex) · [Proofs and experiments](../verification/paper2_cohesive_pilot/README.md). This 14-page derivation asks which causal comparisons two observers can recover if a smooth arena is given.

**Paper 2 calibration supplement** · [What does it cost two laboratories to agree on causality?](../output/pdf/paper_2_relational_radar.pdf) · [Source](../verification/paper2_chart_free/relational_radar.tex) · [Proofs and experiments](../verification/paper2_chart_free/README.md). This 12-page follow-up gives the cost of relating independent local frames, compares shared radar stations and tests agreement around a network.

[Read the section headings in order](reading_path.md) or choose a paper below. Each title has a PDF and a LaTeX source. The separate [coherence-depth manuscript](1_coherence_depth_LMCS.pdf) gives the formal background for sealing and retains its own edition.

| Paper | Title | Pages | What the paper investigates |
|---|---|---:|---|
| **[Paper 00](paper_00_overview_guide.pdf)** · [Source](paper_00_overview_guide.tex) | *Two Laws Unite Logic, Spacetime, Learning, and Mind: An Undergraduate Guide to Constructive Idealism and the Two-Laws Program* | 15 | A guided tour of the program: from typed code and the Curry–Howard trinity to operational geometry, gravity, grokking, and agency. |
| **[Paper 0](foundations_reality.pdf)** · [Source](foundations_reality.tex) | *Reality Requires Two Laws: Coherent Possibility and Selective Actualization* | 33 | [Representation and minimality](foundations_reality.pdf#page=9) for finite public records. Exactly two uniform reports survive grouping outcomes. Independently visible eligibility can require a third. [Agda proofs](../proofs/agda/SelectionDepth/README.md#representation-and-minimality) |
| **[Paper 1](paper_1_constructive_idealism_and_the_m10_horizon.pdf)** · [Source](paper_1_constructive_idealism_and_the_m10_horizon.tex) | *Actuality Is Awareness, and Opaque Interfaces Carve Perspective: Constructive Idealism, Covariant Selection, and Fixed-Jet Transport* | 19 | [Formal results](../proofs/agda/Wall1/README.md) on opaque access, invariant selection with no invariant winner, comparison paths, and fixed-jet transport. |
| **[Paper 2](paper_2_the_great_occlusion.pdf)** · [Source](paper_2_the_great_occlusion.tex) | *Spacetime Is the Shared Geometry of Finite Public Records: Occlusion, Relational Radar, Curvature Loops, and Physical Law* | 28 | [Optical tests](../verification/paper2_curvature/README.md) distinguish curved and flat records at bounded delay. [Three tests](../verification/paper2_parity_and_continuum/DERIVATION.md) leave one of 35 kinematic candidates. |
| **[Paper 3](paper_3_the_two_sides_of_the_turnstile.pdf)** · [Source](paper_3_the_two_sides_of_the_turnstile.tex) | *Horizons Turn Quantum Alternatives Into Irreversible History: Gravitational Readout, Phase Recovery, and Causal Locality* | 12 | [Decoder audit](../output/pdf/paper_3_decoder_audit.pdf) · [Tidal readout](../output/pdf/paper_3_tidal_recovery.pdf) · [Recovery and horizons](../output/pdf/paper_3_horizon_access.pdf) · [Derivations and checks](../verification/paper3_horizon_turnstile/README.md) |
| **[Paper 4](paper_4_the_ladder_and_the_loss.pdf)** · [Source](paper_4_the_ladder_and_the_loss.tex) | *Intelligence and Emergence Climb a Ladder of Efficient Compression: Coding Thresholds, Modular Reuse, and Prospective Grokking Forecasts* | 11 | Can a fall in effective rank help forecast delayed generalization? [Prospective study](../research_proposal_liam_grokking.pdf). |
| **[Paper 5](paper_5_compression_is_not_a_witness.pdf)** · [Source](paper_5_compression_is_not_a_witness.tex) | *Compression Is Not a Witness: Recursive Commitment, Lived Perspectives, and the Threshold of Artificial Mind* | 11 | What a booking assistant can promise and why its commitments leave subjective experience unsettled. |

## Where to begin

- For an introduction, start with Paper 00. Paper 0 develops the two laws. Paper 1 adds a philosophical interpretation and formal tests.
- For physics, start with Paper 3 on the signals a laboratory can receive. Paper 2 develops the optical tests and explains why a spatial rotation can coexist with zero static tidal signal.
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
