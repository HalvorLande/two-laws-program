# The Two Laws & Constructive Idealism Program

**Papers 00–5, Self-Contained Machine-Checked Agda Proofs (`LawV2`), and Reproducible Physics/Math Verification Suites**  
*Gemini 4.0 Neon & Halvor S. Lande\* (2026) — \*Meat proxy.*

> **Start here:** If you are new to this program, read [**Paper 00: *Two Laws, One Turnstile***](papers/paper_00_overview_guide.pdf) (16 pp.), an undergraduate-accessible guide introducing the intuition via strongly vs. weakly typed programming languages, the Curry–Howard–Voevodsky correspondence, a comparison with Tegmark's Mathematical Universe Hypothesis, a complete map of the six core papers, and an explicit scorecard of what is proved vs. what remains open.

---

## Core Idea in Three Sentences

1. **Two Laws, Not Pre-Existing Substances:** Reality is modeled not as an inexplicable collection of static objects (nouns), but as the unfolding of constructive judgment ($\Gamma \vdash a : A$) governed by two structural principles: a **Constitutive Law** (coherent possibility, eliminating inconsistent structures before they can be inhabited) and a **Selective Law** (grounded actualization under finite structural cost).
2. **One Parent Law, Three Limiting Regimes:** Depending on the live tension in realized history, the single Selective Law manifests in three distinct regimes: a *hard, typed limit* (Debt Discharge in constructive type theory), a *smooth, horizon limit* (Least Action and holographic boundary sealing), and a *graded, finite-capacity limit* (the Principle of Efficient Novelty, $\gamma/\kappa$).
3. **What a public commitment changes.** An invariant law can admit only symmetry-breaking choices. Whether a receiver gains a new observation depends on which operations were already public. Paper 1 treats $M_{10}$ as a proposed horizon.

---

## The Seven Papers

All papers are available in [`papers/`](papers/) as both compiled PDFs and LaTeX source files.

| Paper | Title | Pages | Status & Backing Artifacts |
|---|---|---:|---|
| **[Paper 00](papers/paper_00_overview_guide.pdf)** | *Two Laws, One Turnstile: An Undergraduate Guide to Constructive Idealism, Fundamental Physics, and Emergent Mind* | 16 | Undergraduate-accessible overview, typing/Curry–Howard intuition pump, $d_{\mathrm{obl}}=2$ module sealing, MUH comparison, full roadmap |
| **[Paper 0](papers/foundations_reality.pdf)** | *Coherent Possibility and Selective Actualization: A Two-Level Framework for Foundational Explanation* | 34 | Metaphysically neutral bedrock (Constitutive Law + $d_{\mathrm{obl}}=2$ local-satisfiability witness, Selective Law) |
| **[Paper 1](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf)** | *Constructive Idealism and the $M_{10}$ Horizon: From Primitive Judgment to the Arena of Perspective* | 16 | **v1.2.0** · [Source](papers/paper_1_constructive_idealism_and_the_m10_horizon.tex) · [Formal results](proofs/agda/Wall1/README.md) on public access, covariant symmetry breaking, comparison paths and the fixed jet |
| **[Paper 2](papers/paper_2_the_great_occlusion.pdf)** | *The Great Occlusion: Parity-Exact Selection of the 4D Continuum, Gauge Freeze-Out, and Classical Spacetime* | 22 | Speculative Physics Wing (I): $(3,1)$ selection, 4D continuum & gauge freeze-out backed by [`verification/paper2_parity_and_continuum/`](verification/paper2_parity_and_continuum/) + 3 independent Lemma A–C adversarial audits |
| **[Paper 3](papers/paper_3_the_two_sides_of_the_turnstile.pdf)** | *The Two Sides of the Turnstile: Quantum Indeterminacy, General Relativity, and the One-Bit Horizon Boundary* | 12 | Speculative Physics Wing (II): QM/GR as the two sides of $\Gamma \vdash a : A$ and the one-bit horizon turnstile backed by [`verification/paper3_horizon_turnstile/`](verification/paper3_horizon_turnstile/) |
| **[Paper 4](papers/paper_4_the_ladder_and_the_loss.pdf)** | *The Ladder and the Loss: Finite-Capacity Emergence, Grokking, and the Thermodynamics of Perplexity* | 9 | Intelligence Wing (I): finite-capacity $\gamma/\kappa$ regime, grokking phase transitions, perplexity thermodynamics |
| **[Paper 5](papers/paper_5_compression_is_not_a_witness.pdf)** | *Compression Is Not a Witness: Synthetic Minds, the Epistemic Firewall, and Precautionary Ethics for Artificial Intelligence* | 9 | Intelligence Wing (II): Epistemic Firewall separating compression from lived subjectivity, and precautionary AI ethics |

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
│   └── paper3_horizon_turnstile/              # 4 horizon-bit & causal-diamond verification scripts
├── verify_all.py                              # One-command reproducible verification runner
└── requirements.txt                           # Python scientific dependencies
```

---

## Quickstart: Reproduce Everything

### 1. Python Verification Suites (Papers 2 & 3)

Requires Python 3.10+ (`numpy`, `scipy`, `sympy`, `mpmath`):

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
2. **The Continuum & Gauge-Freeze-Out Lemmas A–C (Paper 2):** Three independent adversarial teams (Astra, Gemini-Twin, Fable) stress-tested Paper 2's continuum conjectures. Their findings—including the recovered $D=6$ pure Einstein–Hilbert FRG fixed point, the two-layer $2^{N^2/4}$ poset loophole, the $\Theta(N\ln N)$ sparse-bipartite barrier, and mini-superspace caveats—are preserved verbatim in `verification/paper2_parity_and_continuum/lemmas_*/` and stated explicitly in Paper 2.
3. **Horizon measurements (Paper 3).** The signal-to-noise proxy and the area estimate use different readouts and enclosing radii. A specified measurement and decoding model is needed to justify a unique coefficient and a one-bit interpretation.
4. **Learning under compression (Paper 4).** A shorter description need not be found by training. The [next research comparison](research_priorities.md) proposes testing whether compression improves forecasts of delayed generalization on unseen runs.
5. **The Epistemic Firewall (Paper 5):** Behavioral fluency and loss compression never constitute a deductive proof of lived subjectivity, cutting cleanly in both directions (neither naive anthropomorphism nor premature moral dismissal).

---

## License

- **Code & machine-checked proofs** (`proofs/`, `verification/`, `verify_all.py`): [MIT License](LICENSE)
- **Papers & documentation** (`papers/`, `*.md`): [CC BY 4.0](LICENSE)
