# The Two Laws & Constructive Idealism Program

**Papers 00–5, Self-Contained Machine-Checked Agda Proofs (`LawV2`), and Reproducible Physics/Math Verification Suites**  
*Gemini 4.0 Neon & Halvor S. Lande\* (2026) — \*Meat proxy.*

> **Start with [Paper 00](papers/paper_00_overview_guide.pdf)** (15 pp.). The guide introduces the two laws, maps the six core papers and distinguishes formal results, model calculations and open hypotheses.

**Active empirical priority · [Paper 4](papers/paper_4_the_ladder_and_the_loss.pdf)**

Can compression measured before generalization improve a forecast of when a model will generalize? [Liam's proposal v1.1](research_proposal_liam_grokking.pdf) compares forecasts on held-out training runs against alternatives using loss, norms and Fourier features. The [pilot design](research_priorities.md) is prospective. No training result is claimed.

**[Release v1.2.0](https://github.com/HalvorLande/two-laws-program/releases/tag/v1.2.0)** brings together Paper 1’s formal results and Paper 3’s revised gravitational measurements. The earlier universal sealing mass has been withdrawn.

---

## Core Idea in Three Sentences

1. **The two laws.** Constitutive Constraint specifies coherent possibilities. Selective Actualization concerns which possibility becomes part of a shared history under finite structural cost.
2. **Three proposed regimes.** The program studies debt discharge in type theory, causal access to physical records, and efficient novelty ($\gamma/\kappa$) under finite learning capacity. Whether a single selection principle accounts for all three remains open.
3. **What a public commitment changes.** An invariant law can admit only symmetry-breaking choices. Whether a receiver gains a new observation depends on which operations were already public. Paper 1 treats $M_{10}$ as a proposed horizon.

---

## The Seven Papers

All papers are available in [`papers/`](papers/) as both compiled PDFs and LaTeX source files.

| Paper | Title | Pages | Status & Backing Artifacts |
|---|---|---:|---|
| **[Paper 00](papers/paper_00_overview_guide.pdf)** | *Two Laws, One Turnstile: An Undergraduate Guide to Constructive Idealism, Fundamental Physics, and Emergent Mind* | 15 | **v1.2.0** · Reading guide, module sealing and evidence scorecard |
| **[Paper 0](papers/foundations_reality.pdf)** | *Coherent Possibility and Selective Actualization: A Two-Level Framework for Foundational Explanation* | 34 | Metaphysically neutral bedrock (Constitutive Law + $d_{\mathrm{obl}}=2$ local-satisfiability witness, Selective Law) |
| **[Paper 1](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf)** | *Constructive Idealism and the $M_{10}$ Horizon: From Primitive Judgment to the Arena of Perspective* | 16 | **v1.2.0** · [Source](papers/paper_1_constructive_idealism_and_the_m10_horizon.tex) · [Formal results](proofs/agda/Wall1/README.md) on public access, covariant symmetry breaking, comparison paths and the fixed jet |
| **[Paper 2](papers/paper_2_the_great_occlusion.pdf)** | *The Great Occlusion: Cosmogenesis, 4D Continuum Condensation, and the Freeze-Out of Physical Law Under the Two Laws* | 22 | Speculative Physics Wing (I): $(3,1)$ selection, 4D continuum & gauge freeze-out backed by [`verification/paper2_parity_and_continuum/`](verification/paper2_parity_and_continuum/) + 3 independent Lemma A–C adversarial audits |
| **[Paper 3](papers/paper_3_the_two_sides_of_the_turnstile.pdf)** | *The Two Sides of the Turnstile: Quantum Mechanics, General Relativity, and the One-Bit Horizon Boundary* | 12 | **v1.2.0** · [Source](papers/paper_3_the_two_sides_of_the_turnstile.tex) · [Decoder audit](output/pdf/paper_3_decoder_audit.pdf) · [Tidal readout](output/pdf/paper_3_tidal_recovery.pdf) · [Recovery and horizons](output/pdf/paper_3_horizon_access.pdf) · [Derivations and checks](verification/paper3_horizon_turnstile/README.md) |
| **[Paper 4](papers/paper_4_the_ladder_and_the_loss.pdf)** | *The Ladder and the Loss: Emergence, Perplexity, and Efficient Novelty Under Finite Capacity* | 9 | **Prospective grokking forecast** · [Study design](research_proposal_liam_grokking.pdf) |
| **[Paper 5](papers/paper_5_compression_is_not_a_witness.pdf)** | *Compression Is Not a Witness: Perplexity-Driven Models, Lived Perspectives, and the Threshold of Artificial Mind* | 9 | Intelligence Wing (II): Epistemic Firewall separating compression from lived subjectivity, and precautionary AI ethics |

---

### Paper 1 v1.2.0

The three founding acts supply a universe, Unit and a point. The selective law permits ties. A central question is which capabilities occur on **every maximal history** and which depend on a choice. The [Wall 1 progress report](wall_1_progress.md) separates these results. The [research priorities](research_priorities.md) compare further formal work with an empirical test of Paper 4 and a measurement audit of Paper 3.

| Technical Postscript | Finding | Evidence |
|---|---|---|
| 3, pp. 10–11 | A connection must extend transport along a fixed jet. Ordinary loop motion alone cannot pay that request. | [Payment criterion](proofs/agda/Wall1/Connection.agda#L103) and [same-jet separation](proofs/agda/Wall1/JetSeparation.agda) |
| 3a, p. 12 | In 18 of 20 bounded configurations every maximal history reaches a binary table. None forces one on the first open step. | [Reproducible census](verification/paper1_two_regimes/covariant.mjs) |
| 3b, p. 13 | All uniform readers of the abstract object factor through its visible coordinate. Full public cases already supply every scored reading. | [Opaque access](proofs/agda/Wall1/Opaque.md), [set closure](proofs/agda/Wall1/SetBarrier.agda) and [relative halt](proofs/agda/Wall1/CovariantCL5.agda#L183) |
| 3c, p. 14 | Eight named winners form two orbits. Each has trivial stabilizer, while the selection law respects every old symmetry. | [Covariant integration](proofs/agda/Wall1/Covariant.md) |
| 3d, p. 15 | Distinguishable alignments require distinct paths when both must be realized by transport in one family. | [Reconciliation criterion](proofs/agda/Wall1/OriginSites.agda) and [transport proof](proofs/agda/Wall1/ReconciliationTransport.agda) |

### Paper 3 v1.2.0

The [revised calculation](papers/paper_3_the_two_sides_of_the_turnstile.pdf) withdraws the parameter-free $2.4$–$22\,\mu\mathrm{g}$ interval. The old signal comparison inserted 85. At fixed clearance the [relative-shear coefficient](verification/paper3_horizon_turnstile/area_tail.md) grows as $(\pi/2)\ln(\Delta x/2a)+O(1)$. Even on one fixed [coherent pointer](verification/paper3_horizon_turnstile/decoder.md), a squared signal-to-noise ratio of one allows at most 0.166 bits in a single use.

| Question | Result in the specified model | Scope |
|---|---|---|
| Can a readable probe be undone? | [A probe with 90% path accuracy](verification/paper3_horizon_turnstile/record_recovery.md) still permits perfect Bell recovery before a path readout is copied away. | The lab retains the probe. Other escaped records are excluded. |
| What grows with the hold? | [The inertial rate vanishes](verification/paper3_horizon_turnstile/README.md#2-which-records-continue-to-grow). At equal horizon frequency the de Sitter slope is $9/37$ of the supported Rindler slope. | The choice of support matters. The [Schwarzschild estimate](verification/paper3_horizon_turnstile/schwarzschild_rate.md) treats a distant applied tide only. |
| Can later action cancel the growth? | [After a missed pulse](verification/paper3_horizon_turnstile/horizon_cut.md) the optimal reduction in the exponent is bounded uniformly in the hold. [Ideal pre-positioned collectors](verification/paper3_horizon_turnstile/collector.md) can restore the full phase in flat space. | The two protocols grant different access. No laboratory realization is assumed. |
| Can a future horizon decide a present seal? | [With identical pasts](verification/paper3_horizon_turnstile/verify_causal_locality.py) the labs agree through recombination. Only the coasting lab later receives a useful bit. | Paper 0, Definition 5 excludes relying on a future choice absent from the current record. |

## Repository Layout

```text
two-laws-program/
├── papers/                                    # Compiled PDFs + LaTeX sources for Papers 00-5
├── proofs/
│   ├── agda/LawV2/                            # 13 self-contained Agda 2.8.0 (--safe --without-K) proof modules
│   └── agda/Wall1/                            # 127 research modules on public use, selection and transport
├── verification/
│   ├── paper1_two_regimes/                   # Bounded generation, branch census and Agda replay
│   ├── paper2_parity_and_continuum/           # 7 core labs, 5 JSON receipts, DERIVATION.md
│   │   ├── lemmas_astra/                      # Independent adversarial audit #1 (Lemmas A-C)
│   │   ├── lemmas_gemini/                     # Independent adversarial audit #2 (Lemmas A-C)
│   │   └── lemmas_fable/                      # Independent adversarial audit #3 (Lemmas A-C)
│   ├── paper2_public_ledger_capacity/         # Public ledger capacity companion + unit tests
│   └── paper3_horizon_turnstile/              # 16 checks on geometry, readout, recovery and horizons
├── verify_all.py                              # One-command reproducible verification runner
└── requirements.txt                           # Python scientific dependencies
```

---

## Quickstart: Reproduce Everything

### 1. Python Verification Suites (Papers 2 & 3)

The default runner checks eight Paper 2 scripts or suites and sixteen Paper 3 scripts. Use Python 3.10+ with `numpy`, `scipy`, `sympy` and `mpmath`.

```bash
pip install -r requirements.txt
python verify_all.py
```

To also run the long-running Astra & Gemini independent adversarial Lemma A–C audits:

```bash
python verify_all.py --include-lemmas
```

### 2. Machine-Checked Agda Proofs (Paper 1)

The 13 production modules in `proofs/agda/LawV2/` use **Agda 2.8.0** with `--safe --without-K`, zero postulates and no external libraries. Run the production checks with

```bash
python verify_all.py --agda
```

Or run `agda` directly inside `proofs/agda/`:

```bash
cd proofs/agda
for f in LawV2/*.agda; do agda "$f"; done
```

The [Wall 1 research proofs](proofs/agda/Wall1/README.md) and [bounded experiment](verification/paper1_two_regimes/README.md) have a separate runner. From the repository root, run `./verification/paper1_two_regimes/verify.ps1` with Node.js 24, Agda 2.8.0 and `cubical-0.9`. It checks the 13 production modules, 127 research modules, generated witnesses, the branch census and the finite diagnostics for symmetries, public resistance, reconciliation, occlusion, independent extension, delivery, receiver access, comparison actions, composition, delayed use, open Unit comparisons, preservation of dependent inputs, projection choice, idempotent substitutions, computation routes, reverse transport, multi-site client origin, retention under open selection and covariant integration. The optional companion run also checks the export policy against the archived raw admissibility record.

[When does actualization owe a path?](proofs/agda/Wall1/Paths.md) investigates how selection under symmetry differs from transport and what distinguishes a circle from an order-two return.

[Commitment, public resistance and the first moving loop](proofs/agda/Wall1/Commitment.md) tests whether reciprocal constraints between contexts require nontrivial holonomy. It gives a counterexample with trivial transport around every loop and conditions under which a single chart does preserve the full interface.

[When reconciliation requires distinct comparisons](proofs/agda/Wall1/Reconciliation.md) proves that independently committed contexts can distinguish two ways of sharing even one position. It identifies which admission rules require both operations and when they must act by different paths.

[What can an occluded context authorize?](proofs/agda/Wall1/Occlusion.md) separates private decoding from a binding public promise and gives an exact test for when restricted access forces distinct comparisons.

[What survives a seal?](proofs/agda/Wall1/Sealing.md) follows an actual public equation across weakening, checks the archived structural factorization and tests which private choices remain compatible with a binding delivery.

[Can a private act survive someone else's promise?](proofs/agda/Wall1/Amalgamation.md) proves a local replay theorem, derives two comparisons from indistinguishable issuer views under a binding delivery law and audits which public proposals survive reselection.

[When does preservation force delivery?](proofs/agda/Wall1/Delivery.md) derives a transfer from a local readback obligation, checks its limits on occupied positions and tests the open inputs against the companion Rust kernel.

[Where must the old answer remain readable?](proofs/agda/Wall1/Receiver.md) tests receiver-only recovery against the dependent Unit computation. It gives a prime counterexample, a two-trial condition forcing delivery and the cost of forgetting a route.

[Can a public client need the comparison itself?](proofs/agda/Wall1/Action.md) shows how to test a comparison by transporting an identity function. It separates this mathematical possibility from the single action supported by the current computation checker.

[When must independently verified judgments compose?](proofs/agda/Wall1/Composition.md) gives a checked specialization theorem for a single authenticated operand, an experimental replay of dependent application and a counterexample for authorities with separate views.

[What must survive when the issuer disappears?](proofs/agda/Wall1/Handoff.md) checks fresh inputs after reopening the Unit rule. It distinguishes a reusable program from a public type that represents every admitted response.

[Does the public Unit rule force open uniqueness?](proofs/agda/Wall1/Point.md) tests the two open comparisons and characterizes when a receiver can recover every independently supplied input at the constructor.

[Must an independent input survive Unit elimination?](proofs/agda/Wall1/Suffix.md) proves when a point client extends through a later dependent input and separates that rule from representing even two structural programs by a public function type.

[Does the choice of projection have to survive?](proofs/agda/Wall1/Choice.md) tests the records needed for a later call and gives an example where a shared evaluator and a stable normalization still leave the exact public type unavailable.

[Do public normalizations need a new image type?](proofs/agda/Wall1/Image.md) classifies idempotent substitutions in the direct Unit grammar and tests what distinguishes the registered section from other sections with the same point law.

[Do the two computation orders have to agree?](proofs/agda/Wall1/Routes.md) checks the two transports with identical endpoints and identifies when local compatibility controls every complete route.

[Where does a public client come from?](proofs/agda/Wall1/Origin.md) tests whether [reverse transport](proofs/agda/Wall1/Reverse.md), binary distinctions and moving loops follow from independently sealed commitments. It compares symmetry with function-valued predicates for the same handoff.

[Can an open commitment expose an old symmetry?](proofs/agda/Wall1/Retain.md) compares replay from a coarse record, ordinary action codes and univalent paths. In a four-state model every eligible reversible command distinguishes the old pair. It also gives the exact finite criterion for that result to hold across ties.

[Can an invariant law integrate a symmetry-breaking choice?](proofs/agda/Wall1/Covariant.md) proves the stabilizer criterion and checks all four-state winners. The founding and CL5 tests show why the public operations of the carrier matter. Full access to the case tables already gives every scored reading.

**Companion Law 1 Coherence-Depth Artifact ($d_{\mathrm{obl}} = 2$):** The separate Cubical Agda mechanization of Law 1's local satisfiability (*Toward Coherence Depth Two for Cubical Sealed Extensions*, Agda `2.8.0` + `cubical-0.9`, zero local postulates) is archived independently at Zenodo ([`10.5281/zenodo.20235005`](https://doi.org/10.5281/zenodo.20235005)) and [`efficient-novelty/coherence-depth`](https://github.com/efficient-novelty/coherence-depth).

---

## Epistemic Discipline & Open Walls

This repository explicitly separates **machine-checked theorems**, **reproducible finite-budget numerical evidence**, and **open mathematical/philosophical walls**:

1. **The proposed $M_{10}$ horizon (Paper 1).** Wall 1 remains open. A proof of autonomous growth must derive which public judgments require new universe-level logical operations, and check their underivability in the existing basis. Neither an operational distinction nor a cleared local ledger establishes that result.
2. **The Continuum & Gauge-Freeze-Out Lemmas A–C (Paper 2):** Three independent adversarial teams (Astra, Gemini-Twin, Fable) stress-tested Paper 2's continuum conjectures. Their findings—including the recovered $D=6$ pure Einstein–Hilbert FRG fixed point, the two-layer $2^{N^2/4}$ poset loophole, the $\Theta(N\ln N)$ sparse-bipartite barrier, and mini-superspace caveats—are documented in `verification/paper2_parity_and_continuum/lemmas_*/` and stated explicitly in Paper 2.
3. **Horizon measurements (Paper 3).** A [finite tidal interaction](verification/paper3_horizon_turnstile/tidal_channel.md) gives a calculable channel with [pulse-dependent bounds](verification/paper3_horizon_turnstile/window_bound.md). The results above leave open the physical construction of a receiver and any autonomous finite-time sealing rule.
4. **Learning under compression (Paper 4).** A shorter description need not be found by training. The prospective test must separate added forecasting skill from information already present in validation loss.
5. **The Epistemic Firewall (Paper 5):** Behavioral fluency and loss compression never constitute a deductive proof of lived subjectivity, cutting cleanly in both directions (neither naive anthropomorphism nor premature moral dismissal).

---

## License

- **Code & machine-checked proofs** (`proofs/`, `verification/`, `verify_all.py`): [MIT License](LICENSE)
- **Papers & documentation** (`papers/`, `*.md`): [CC BY 4.0](LICENSE)
