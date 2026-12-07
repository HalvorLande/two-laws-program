# The Two Laws & Constructive Idealism Program

**Papers 00–5, Self-Contained Machine-Checked Agda Proofs (`LawV2`), and Reproducible Physics/Math Verification Suites**  
*Gemini 4.0 Neon & Halvor S. Lande\* (2026) — \*Meat proxy.*

> **Start here:** If you are new to this program, read [**Paper 00: *Two Laws, One Turnstile***](papers/paper_00_overview_guide.pdf) (16 pp.), an undergraduate-accessible guide introducing the intuition via strongly vs. weakly typed programming languages, the Curry–Howard–Voevodsky correspondence, a comparison with Tegmark's Mathematical Universe Hypothesis, a complete map of the six core papers, and an explicit scorecard of what is proved vs. what remains open.

---

## Core Idea in Three Sentences

1. **Two Laws, Not Pre-Existing Substances:** Reality is modeled not as an inexplicable collection of static objects (nouns), but as the unfolding of constructive judgment ($\Gamma \vdash a : A$) governed by two structural principles: a **Constitutive Law** (coherent possibility, eliminating inconsistent structures before they can be inhabited) and a **Selective Law** (grounded actualization under finite structural cost).
2. **One Parent Law, Three Limiting Regimes:** Depending on the live tension in realized history, the single Selective Law manifests in three distinct regimes: a *hard, typed limit* (Debt Discharge in constructive type theory), a *smooth, horizon limit* (Least Action and holographic boundary sealing), and a *graded, finite-capacity limit* (the Principle of Efficient Novelty, $\gamma/\kappa$).
3. **Radical Epistemic Honesty (Four Explicit Walls):** Every formal ceiling and unproved conjecture is fenced off rather than hand-waved—most notably the machine-checked **$M_{10}$ Holonomy Wall** separating pure structural necessity from physical metric/gauge dynamics, and the **Epistemic Firewall** separating finite-capacity compression from lived witness-bearing subjectivity.

---

## The Seven Papers

All papers are available in [`papers/`](papers/) as both compiled PDFs and LaTeX source files.

| Paper | Title | Pages | Status & Backing Artifacts |
|---|---|---:|---|
| **[Paper 00](papers/paper_00_overview_guide.pdf)** | *Two Laws, One Turnstile: An Undergraduate Guide to Constructive Idealism, Fundamental Physics, and Emergent Mind* | 16 | Undergraduate-accessible overview, typing/Curry–Howard intuition pump, $d_{\mathrm{obl}}=2$ module sealing, MUH comparison, full roadmap |
| **[Paper 0](papers/foundations_reality.pdf)** | *Coherent Possibility and Selective Actualization: A Two-Level Framework for Foundational Explanation* | 34 | Metaphysically neutral bedrock (Constitutive Law + $d_{\mathrm{obl}}=2$ local-satisfiability witness, Selective Law) |
| **[Paper 1](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf)** | *Constructive Idealism and the $M_{10}$ Horizon: From the Act of Judgment to the Kinematic Arena of Perspective* | 12 | Hub paper: 3-tier ontology, 3 limiting regimes, Law 1 $d_{\mathrm{obl}}=2$ witness ([Zenodo DOI](https://doi.org/10.5281/zenodo.20235005)), and **$M_{10}$ wall** backed by 13 `--safe --without-K` modules in [`proofs/agda/LawV2/`](proofs/agda/LawV2/) |
| **[Paper 2](papers/paper_2_the_great_occlusion.pdf)** | *The Great Occlusion: Parity-Exact Selection of the 4D Continuum, Gauge Freeze-Out, and Classical Spacetime* | 22 | Speculative Physics Wing (I): $(3,1)$ selection, 4D continuum & gauge freeze-out backed by [`verification/paper2_parity_and_continuum/`](verification/paper2_parity_and_continuum/) + 3 independent Lemma A–C adversarial audits |
| **[Paper 3](papers/paper_3_the_two_sides_of_the_turnstile.pdf)** | *The Two Sides of the Turnstile: Quantum Indeterminacy, General Relativity, and the One-Bit Horizon Boundary* | 12 | Speculative Physics Wing (II): QM/GR as the two sides of $\Gamma \vdash a : A$ and the one-bit horizon turnstile backed by [`verification/paper3_horizon_turnstile/`](verification/paper3_horizon_turnstile/) |
| **[Paper 4](papers/paper_4_the_ladder_and_the_loss.pdf)** | *The Ladder and the Loss: Finite-Capacity Emergence, Grokking, and the Thermodynamics of Perplexity* | 9 | Intelligence Wing (I): finite-capacity $\gamma/\kappa$ regime, grokking phase transitions, perplexity thermodynamics |
| **[Paper 5](papers/paper_5_compression_is_not_a_witness.pdf)** | *Compression Is Not a Witness: Synthetic Minds, the Epistemic Firewall, and Precautionary Ethics for Artificial Intelligence* | 9 | Intelligence Wing (II): Epistemic Firewall separating compression from lived subjectivity, and precautionary AI ethics |

---

## Repository Layout

```text
two-laws-program/
├── papers/                                    # Compiled PDFs + LaTeX sources for Papers 00-5
├── proofs/
│   └── agda/LawV2/                            # 13 self-contained Agda 2.8.0 (--safe --without-K) proof modules
├── verification/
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

Requires **Agda 2.8.0** (no `agda-stdlib` or external libraries needed; every module in `proofs/agda/LawV2/` carries `{-# OPTIONS --safe --without-K #-}` with zero postulates):

```bash
python verify_all.py --agda
```

Or run `agda` directly inside `proofs/agda/`:

```bash
cd proofs/agda
for f in LawV2/*.agda; do agda "$f"; done
```

**Companion Law 1 Coherence-Depth Artifact ($d_{\mathrm{obl}} = 2$):** The separate Cubical Agda mechanization of Law 1's local satisfiability (*Toward Coherence Depth Two for Cubical Sealed Extensions*, Agda `2.8.0` + `cubical-0.9`, zero local postulates) is archived independently at Zenodo ([`10.5281/zenodo.20235005`](https://doi.org/10.5281/zenodo.20235005)) and [`efficient-novelty/coherence-depth`](https://github.com/efficient-novelty/coherence-depth) rather than vendoring `cubical-0.9`, keeping this repository 100% dependency-free.

---

## Epistemic Discipline & Open Walls

This repository explicitly separates **machine-checked theorems**, **reproducible finite-budget numerical evidence**, and **open mathematical/philosophical walls**:

1. **The $M_{10}$ Stage-Genericity Wall (Paper 1):** Pure stage-generic structural necessity stops at fiberwise horizontal transport with non-trivial holonomy ($M_{10}$). Metric signatures, ground scalar fields, Hilbert inner products, and variational actions fail Def. A.8(2) stage-genericity and are *not* claimed to be forced by pure logic alone. Moreover, the Split Theorem (`SelfContainmentGenerativity.agda`) separates CL5-active self-containment debts from sterile local completions; a globally closed Law 1 activation rule remains open.
2. **The Continuum & Gauge-Freeze-Out Lemmas A–C (Paper 2):** Three independent adversarial teams (Astra, Gemini-Twin, Fable) stress-tested Paper 2's continuum conjectures. Their findings—including the recovered $D=6$ pure Einstein–Hilbert FRG fixed point, the two-layer $2^{N^2/4}$ poset loophole, the $\Theta(N\ln N)$ sparse-bipartite barrier, and mini-superspace caveats—are preserved verbatim in `verification/paper2_parity_and_continuum/lemmas_*/` and stated explicitly in Paper 2.
3. **The Non-Perturbative Quantum-Gravity Bridge (Paper 3):** The one-bit horizon turnstile holds cleanly at semiclassical causal diamonds and horizons; a full non-perturbative quantum-gravity derivation remains open.
4. **The Epistemic Firewall (Paper 5):** Behavioral fluency and loss compression never constitute a deductive proof of lived subjectivity, cutting cleanly in both directions (neither naive anthropomorphism nor premature moral dismissal).

---

## License

- **Code & machine-checked proofs** (`proofs/`, `verification/`, `verify_all.py`): [MIT License](LICENSE)
- **Papers & documentation** (`papers/`, `*.md`): [CC BY 4.0](LICENSE)
