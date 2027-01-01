# The Two Laws & Constructive Idealism Program

**v3.0.0 · 20 December 2026 · [Read the seven papers through their headings](papers/reading_path.md)** · **[Read the four physics papers](papers/physics/README.md)**

Halvor S. Lande is the human author. The papers also credit the AI systems Gemini 4.0 Neon and GPT-6.3 Astra throughout the series, and Claude Opus 5.6 on Papers 0, 00, 1, 2, 3 and Physics I–IV.

> **Start with [Paper 00](papers/paper_00_overview_guide.pdf)** (20 pages). An undergraduate-accessible guided tour of the entire program—from strongly typed code and the Curry--Howard--Voevodsky trinity through **Law 0 (*The Law of Appearance*)**, **Law 1 (*The Law of Form*)**, and **Law 2 (*The Law of Becoming*)**, into constructive idealism, spacetime kinematics, pathwise Born frequencies, Einstein gravity, conditional $(3+1)$ spacetime, neural grokking, artificial agency, and lawful creative agency inside open ties.

**[Verification & dual-certified suites]** · In addition to the 33-check core release suite (`python verify_all.py`), the repository includes:
- **Dual-certified 16-hour program suite (121 targets):** `python -B -X utf8 verification/probes_b/replay_16h_full_program.py --all` — **62 safe zero-postulate Agda modules** (`--warning=error`) + **59 Python scripts** (`-W error`), Master SHA-256 `7bc5158b...` (Phase-1 + Pivot A `75/75`, Gap 3A `14/14`, Gap 3B `12/12`, Gap 4 `20/20`).
- **Dated 88-entry cross-stream audit:** [`campaign_2026-12-19_88.sha256`](verification/paper2_geometry_origin/campaign_2026-12-19_88.sha256) (34 safe Agda + 54 Python checks, SHA-256 `17eecf08...`).
- **19-entry opacity, representation, and Lock-and-Key suite:** `python -B -X utf8 verification/probes_b/replay_q1q2_sprint.py` (9 safe zero-postulate Agda + 10 Python checks, SHA-256 `a62af2b2...`).

**[Wall 1 supplement](output/pdf/wall_1_independence.pdf)** · Continuing public growth with bounded local work and a fixed rule signature. [Proof map](proofs/agda/Wall1/Independence.md) · [Finite audit](verification/wall1_independence.py)

**[Can independent parts stay consistent without ordinary space?](verification/paper2_geometry_origin/internal_realization.md)** · A growing network reconciles neighboring records at bounded cost, yet its accessible population grows exponentially. [The return theorem](verification/paper2_geometry_origin/return_cost.md) gives an integer dimension of growth under a stronger condition on reversible trips.

**[Research log for Papers 1–5](verification/finite_reports/README.md)** · The first six Agda modules cover orbit history, replay, probability, local certification, agency and policy identification. The log links each result to its assumptions, checks and remaining gap.

**[Wall 1 at fixed endpoints](proofs/agda/Wall1/EndpointCapacity.md)** · For direct transfers of evidence, one late operation allows finitely many replies at each fixed pair of indices. Two independent operations can force infinitely many replies at a single pair.

**[Wall 1 and the original witness](proofs/agda/Wall1/EvidenceHandoff.md)** · In a direct Unit fragment, solving every later instance suffices to build one open program. A requirement to preserve the original evidence when two indices become equal can prevent this.

**[Wall 1 after erasure](proofs/agda/Wall1/ReceiverCost.md)** · A late operation can remain opaque. When the original mark disappears, one stored expression with a local argument suffices for an external reader. Requiring a single answer before the receipt can be read changes the result.

**[Wall 1 and open Unit judgments](proofs/agda/Wall1/Substitution.md)** · A single later substitution can force exact retention of an expression. The public world loses the result. A private proof receipt passed all 74 fresh-process replays.

**[Wall 1 continuation results](proofs/agda/Wall1/Continuation.md)** · Input calibration and inverse use together force twelve distinguishable receipts. With independent late choices, the required capacity grows without a fixed finite bound. Seven additional Agda modules check the construction and its limits.

**Active empirical priority · [Paper 4](papers/paper_4_the_ladder_and_the_loss.pdf)**

Can compression measured before generalization improve a forecast of when a model will generalize? [Liam's proposal v1.4](research_proposal_liam_grokking.pdf) compares forecasts on held-out training runs against alternatives using loss, norms and Fourier features, incorporates the paired-scale AdamW parity control ([`verification/paper4_grokking/rule_choice/`](verification/paper4_grokking/rule_choice/README.md)) separating description cost ($\kappa_{\mathrm{rep}}$) from dynamical reachability ($\kappa_{\mathrm{reach}}$), connects capacity pressure to no-callback lookup fees, and outlines a parallel online byte-for-byte Wikipedia compression track alongside two transfer probes comparing rigid group rules against localized swap learning walls and centralizer-breaking phase jumps. The modular-addition [pilot design](research_priorities.md) is prospective.

All seven papers share a unified monograph layout with prose-first main narratives, structural diagrams, explicit scope boxes, and optional technical postscripts linked directly to machine-checked proofs and reproducible Python suites.

## What does a public commitment change?

1. **Paper 0 (metaphysically neutral bedrock):** **Law 1 — The Law of Form** (*Constitutive Constraint*) requires that whatever appears must cohere under equivalence. **Law 2 — The Law of Becoming** (*Selective Actualization*) requires that whatever becomes actual must earn its place through selective, irreversible commitment—while allowing genuinely unbeaten ties to remain open.
2. **Paper 1 (constitutive activation):** Because bare Form and Becoming alone admit a flat countermodel (`FlatIndependence.agda`), Paper 1 introduces **Law 0 — The Law of Appearance**: *"To appear as a shared cosmos, undivided actuality contracts into finite viewpoints, sets living measures among them, and plays out open choices."*
3. Typed construction, physical records, and learning under a budget each need explicit domain-specific operational contracts. The papers prove what follows under each contract—and mark every remaining gap plainly.

## The seven papers

| Paper | Title | Pages | What the paper investigates |
|---|---|---:|---|
| **[Paper 00](papers/paper_00_overview_guide.pdf)** · [Source](papers/paper_00_overview_guide.tex) | *Two Laws Unite Logic, Spacetime, Learning, and Mind: An Undergraduate Guide to the Law of Appearance, the Law of Form, and the Law of Becoming* | 20 | Guided tour of the entire three-law architecture: typed code, Law 0/1/2, constructive idealism, pathwise Born frequencies, gravity, conditional $(3+1)$ spacetime, grokking, artificial agency, and creative ties. |
| **[Paper 0](papers/foundations_reality.pdf)** · [Source](papers/foundations_reality.tex) | *Reality Requires Two Laws: The Law of Form and the Law of Becoming* | 38 | [Representation and minimality](papers/foundations_reality.pdf#page=10) for finite public records (metaphysically neutral). Exactly two uniform reports survive grouping outcomes; independently visible eligibility can require a third. [Agda proofs](proofs/agda/SelectionDepth/README.md#representation-and-minimality) |
| **[Paper 1](papers/paper_1_the_law_of_appearance.pdf)** · [Source](papers/paper_1_the_law_of_appearance.tex) | *The Law of Appearance: Why Bare Form and Becoming Need Constructive Idealism, Finite Viewpoints, and Living Measures* | 31 | Introduces **Law 0 (*The Law of Appearance*)**, the two-step parsimony case for constructive idealism, the no-callback Common Key and `A48` Activation Boundary (Postscript 3g), opaque access, invariant selection with no invariant winner, fixed-jet transport, and nested occlusion. Extended Wall 1 proofs live in **[Flat Independence Theorem (7 pp.)](output/pdf/wall_1_independence.pdf)** and **[Wall 1 Proof Theory Archive (142 pp., Postscripts 3e–3an)](output/pdf/paper_1_wall1_proof_theory.pdf)** · [Agda index](proofs/agda/Wall1/README.md). |
| **[Paper 2](papers/paper_2_the_great_occlusion.pdf)** · [Source](papers/paper_2_the_great_occlusion.tex) | *Spacetime Is the Shared Geometry of Finite Public Records: Occlusion, Relational Radar, Curvature Loops, and Physical Law* | 39 | [Pathwise Born & $\mathbb{C}$-vs-$\mathbb{R}$ network martingale](papers/paper_2_the_great_occlusion.pdf#page=14) · [Optical loops, equal-energy Einstein bridge, $R$ vs. $R+\alpha R^2$ Cauchy memory, modular shells & 3D entropy floor](verification/paper2_curvature/README.md); [conditional $(3+1)$ dimensional vise](papers/paper_2_the_great_occlusion.pdf#page=26); [one cost scale for Law 2](papers/paper_2_the_great_occlusion.pdf#page=21); [metric-free lattices & holonomy](verification/paper2_geometry_origin/README.md); [35-world kinematic corridor](verification/paper2_parity_and_continuum/DERIVATION.md). |
| **[Paper 3](papers/paper_3_the_two_sides_of_the_turnstile.pdf)** · [Source](papers/paper_3_the_two_sides_of_the_turnstile.tex) | *Horizons Turn Quantum Alternatives Into Irreversible History: Gravitational Readout, Phase Recovery, and Causal Locality* | 15 | [Local certification](papers/paper_3_the_two_sides_of_the_turnstile.pdf#page=9) · [Decoder audit](output/pdf/paper_3_decoder_audit.pdf) · [Tidal readout](output/pdf/paper_3_tidal_recovery.pdf) · [Recovery and horizons](output/pdf/paper_3_horizon_access.pdf) · [Derivations and checks](verification/paper3_horizon_turnstile/README.md) |
| **[Paper 4](papers/paper_4_the_ladder_and_the_loss.pdf)** · [Source](papers/paper_4_the_ladder_and_the_loss.tex) | *Intelligence and Emergence Climb a Ladder of Efficient Compression: Coding Thresholds, Modular Reuse, and Prospective Grokking Forecasts* | 12 | [Policy identification](papers/paper_4_the_ladder_and_the_loss.pdf#page=9) · [Paired AdamW rule-choice control](verification/paper4_grokking/rule_choice/README.md) ($\kappa_{\mathrm{rep}}$ vs. $\kappa_{\mathrm{reach}}$) · [Prospective grokking study v1.4](research_proposal_liam_grokking.pdf). |
| **[Paper 5](papers/paper_5_compression_is_not_a_witness.pdf)** · [Source](papers/paper_5_compression_is_not_a_witness.tex) | *Compression Is Not a Witness: Recursive Commitment, Lived Perspectives, and the Threshold of Artificial Mind* | 15 | [Minimum observable memory](papers/paper_5_compression_is_not_a_witness.pdf#page=8) · [Escaping Hume's Fork: lawful creative agency inside open ties](papers/paper_5_compression_is_not_a_witness.pdf#page=12) · Fault-tolerant obligation scrubbing and precautionary ethics. |

## The four physics papers

These papers of 25 December 2026 start from the three laws and two facts about our world, and ask how much of known physics follows. They can be read on their own, and each ends with ten open problems for others to solve. No physicist outside the project has gone through the argument yet. [Overview, proofs and checks](papers/physics/README.md)

| Paper | Title | Pages | What the paper investigates |
|---|---|---:|---|
| **[Physics I](papers/physics/physics_1_quantum_spacetime_gravity.pdf)** · [Source](papers/physics/physics_1_quantum_spacetime_gravity.tex) | *From Finite Viewpoints to Quantum Spacetime and Einstein Gravity* | 38 | Complex quantum theory with Born's rule, three dimensions of space, one light cone, entropy that goes with area, and Einstein's equation. |
| **[Physics II](papers/physics/physics_2_time_cosmos_black_holes.pdf)** · [Source](papers/physics/physics_2_time_cosmos_black_holes.tex) | *Time's Arrow, the Cosmic Beginning, and Black Holes from Within* | 27 | Why there is a yesterday, where order comes from, what can have a beginning, and what black holes give back. |
| **[Physics III](papers/physics/physics_3_forces_and_matter.pdf)** · [Source](papers/physics/physics_3_forces_and_matter.tex) | *What Finite Viewpoints Say About Forces and Matter* | 23 | When a kept number brings a force, why charges must balance, and where the laws stop. |
| **[Physics IV](papers/physics/physics_4_falsifying_the_three_laws.pdf)** · [Source](papers/physics/physics_4_falsifying_the_three_laws.tex) | *How to Show That the Three Laws Are Wrong* | 19 | What would refute the laws, how dark energy tests them now, a map of all 79 results, and what was taken back. |

Papers 2 and 3 are earlier work on some of the same questions. They stay online as they were, and the physics papers do not build on them.

### Paper 1 asks what a public interface makes possible

The three founding acts supply a universe, Unit and a point. The selective law permits ties. A central question is which capabilities occur on **every maximal history** and which depend on a choice. The [Wall 1 progress report](wall_1_progress.md) separates these results. The [research priorities](research_priorities.md) compare further formal work with an empirical test of Paper 4 and a measurement audit of Paper 3.

| Technical Postscript | Finding | Evidence |
|---|---|---|
| 3, pp. 11–12 | A connection must extend transport along a fixed jet. Ordinary loop motion alone cannot pay that request. | [Payment criterion](proofs/agda/Wall1/Connection.agda#L103) and [same-jet separation](proofs/agda/Wall1/JetSeparation.agda) |
| 3a, pp. 13–14 | Full 4-axis sensitivity sweep across 20 bounded configurations: 18/20 eventually reach binary/4/6 tables; none forces one at step 1. | [Reproducible census](verification/paper1_two_regimes/covariant.mjs) |
| 3b, p. 15 | All uniform readers of the abstract object factor through its visible coordinate (univalent Reynolds parametricity). Full public cases already supply every scored reading. | [Opaque access](proofs/agda/Wall1/Opaque.md), [set closure](proofs/agda/Wall1/SetBarrier.agda) and [relative halt](proofs/agda/Wall1/CovariantCL5.agda#L183) |
| 3c, p. 16 | Eight named winners form two orbits. Each has trivial stabilizer, while the selection law respects every old symmetry—no invariant concrete choice exists. | [Covariant integration](proofs/agda/Wall1/Covariant.md) |
| 3d, p. 17 | Distinguishable alignments require distinct paths when both must be realized by transport in one family. | [Reconciliation criterion](proofs/agda/Wall1/OriginSites.agda) and [transport proof](proofs/agda/Wall1/ReconciliationTransport.agda) |

### Paper 2 tests shared geometry using finite public records

[Sections 3–5](papers/paper_2_the_great_occlusion.pdf#page=6) follow one question from overlapping reports through frame calibration to optical loops. The [curvature experiment](verification/paper2_curvature/README.md) gives exact flat imitations at small scales and a 252-bit timing certificate excluding every inertial Minkowski placement under a specified one-way delay bound. A [spatial rotation can coexist with zero static tidal signal](papers/paper_2_the_great_occlusion.pdf#page=19). The origins of the geometry and the clocks remain open. See the [discrete-model controls](papers/paper_2_the_great_occlusion.pdf#page=31).

The [first proof supplement](output/pdf/paper_2_continuity_and_finite_records.pdf) starts with a smooth chart and tests the causal order visible from finite records. In a supplied four-dimensional box, the optimal fraction of undecided pairs scales as $2^{-B/4}$ for $B$ bits per event under the stated independent sampling and zero-error assumptions. Recovering the topology also requires information about which reports can occur together, across all resolutions. [Three Cubical Agda modules](proofs/agda/CohesivePilot/README.md) test the guarded clock and the extra assumption needed to preserve a time assignment under rotation. [Reproduction guide](verification/paper2_cohesive_pilot/README.md).

[What does it cost two laboratories to agree on causality?](output/pdf/paper_2_relational_radar.pdf) removes the shared coordinate system and charges for the stored calibration. For $L$ independent pairs in two stable four-dimensional inertial frames, $T$ retained bits give an optimal undecided fraction of order $2^{-T/(8L+10)}$ under the specified zero-error model. The ten additional parameters describe one relative frame. A separate test uses four shared transponders during observation. [Derivations, exact checks and Agda proof](verification/paper2_chart_free/README.md).

[Why would a world of commitments need geometry?](verification/paper2_geometry_origin/README.md) starts one step earlier. It derives an order of dependencies under a fixed replay contract, then tests whether that order could be the full physical causal order. The [six-input counterexample](verification/paper2_geometry_origin/pasts.md) distinguishes information actually used from information that could have arrived. A [late audit](verification/paper2_geometry_origin/standby.md) can require reserved memory even if nobody asks. A [selection theorem](verification/paper2_geometry_origin/locality.md) shows when that price forces a line of relay agreements without a prior metric, and when the same price permits dense networks.

[When is a backup a new public capability?](verification/paper2_geometry_origin/public_replay.md) tests whether a read can still be answered after a signer leaves. With independent local copies, a binding one-loss guarantee can close the line into a ring for six additional bits. A collective code can deliver the same public answers under weaker local duties. [What can each party do alone after signing?](verification/paper2_geometry_origin/local_right.md) shows why a reciprocal claim can require help to exercise, and how a local comparison can select a ring even when no individual entry is readable offline. [Forward preservation](verification/paper2_geometry_origin/release.md) removes the need for an explicit withdrawal operation, and [joint exercise of independent rights](verification/paper2_geometry_origin/pending.md) over a 1-bit reply bottleneck forces relational storage automatically. If prices are chosen in the band $b + a/2 \le v < 2b$, every completed connected installation is a 1D ring. On the [cost scale for Law 2](verification/paper2_geometry_origin/record_scale.md) no step ever closes a loop, so Paper 2 no longer claims that Law 2 selects a ring.

[When does a ring acquire another spatial direction?](verification/paper2_geometry_origin/routing.md) Three or five simultaneous losses still permit thin 1D rings at minimum cost. Requiring order-independence between a new delivery and a ring step forces commuting shifts (`Routing.agda`); under latency minimization, successive optimal additions generate exact 2D square ($\Theta(r^2)$) and 3D cubic ($\Theta(r^3)$) lattice neighborhoods across a positive fraction of the diameter. [What makes order worth preserving?](verification/paper2_geometry_origin/order_replay.md) Allowing every reversible permutation without assuming commutativity, preserving execution order costs exactly $B(G) = \lceil\log_2|[G,G]|\rceil$ bits. On 1,228 stations the preferred call depends on the price $\lambda$ of one such bit relative to one installed call: commuting flat lattices ($\lambda > 7/589$), an intermediate one-bit central commutator ($5/1783 < \lambda < 7/589$) with area-dependent $\mathbb{Z}_2$ holonomy $A^i B^j A^{-i} B^{-j} = Z^{ij}$ (`OrderReplay.agda`), or fast noncentral calls ($\lambda < 5/1783$). With live correction and no replay record, a deadline of $0$--$3$ extra hops selects commuting calls and $4$ or more selects noncentral ones. [One cost scale for Law 2](verification/paper2_geometry_origin/record_scale.md) fixes the price by counting answer bits guaranteed per bit of record kept, for questions that can be stated without the step itself. Commuting, lattice-like routing then wins if every station is owed the right to replay past orders, and loses if only one station has that right, or none. The scale does not select a dimension. A [soldered-mesh control](verification/paper2_geometry_origin/soldered_holonomy.md) shows that turning private swaps into directional angle defects still requires identifying physical ports and edge weights ([supplement PDF](output/pdf/paper_2_geometry_origin.pdf)). The geometry-origin track spans 13 Python scripts and 11 [safe Cubical Agda modules](proofs/agda/RecordGeometry/README.md).

[What would the Two Laws have to explain for gravity to follow?](verification/paper2_curvature/einstein.md) Three tidal-corrected optical rings reconstruct all 20/20 Riemann components and the fixed-volume area deficit $\mathcal{A}_p(u)=G_{\mu\nu}u^\mu u^\nu$; demanding equal-energy sufficiency ($T(u,u)=T(v,v)\Rightarrow\mathcal{A}(u)=\mathcal{A}(v)$) together with **two shared calibration energies across overlapping laboratories** forces universal Einstein equations $G_{\mu\nu}+\Lambda g_{\mu\nu}=\kappa T_{\mu\nu}$, alongside a machine-checked combinatorial cube Bianchi identity ([InfinitesimalCurvature.agda](proofs/agda/Wall1/InfinitesimalCurvature.agda)) and the Fisher distinguishability metric on nearby public reports. Five companion record-thermodynamics studies ([exchange](verification/paper2_curvature/exchange_equilibrium.md), [local repair](verification/paper2_curvature/local_equilibrium.md), [finite memory](verification/paper2_curvature/history_equilibrium.md), [active observation](verification/paper2_curvature/active_observation.md), [1D boundary](verification/paper2_curvature/boundary_equilibrium.md), and [2D/3D lattice freeze](verification/paper2_curvature/lattice_equilibrium.md); 26 total Python scripts in `verification/paper2_curvature/` and 5 additional safe Cubical Agda modules in `proofs/agda/RecordGeometry/`) prove that exact-record maintenance favors *nonthermal* islands (concavity of $C(p)$), while finite memory ($D < M$) or a closed reversible active observer forces local Gibbs equilibrium ($\delta S_{\mathrm{local}}=\beta\,\delta E_{\mathrm{local}}$). Against a $d$-dimensional open exchange lattice, an active corner controller of reach $r$ still allows far-field Gibbs convergence while paying a minimum physical entropy-export rate $\Phi_{\mathrm{required}}=\Theta\!\left(\left[\sum_{t<r} A_t^{-1}\right]^{-1}\right)$: $\Theta(1/r)$ in 1D, $\Theta(1/\log r)$ in 2D, and an **irreducible $\Theta(1)$ floor starting in 3D**.

### Paper 3 separates reading a path from recovering a phase

[Paper 3](papers/paper_3_the_two_sides_of_the_turnstile.pdf) shows why no single geometric mass threshold defines one gravitational bit: at fixed clearance the [relative-shear coefficient](verification/paper3_horizon_turnstile/area_tail.md) grows logarithmically as $(\pi/2)\ln(\Delta x/2a)+O(1)$, and even on a fixed [coherent pointer](verification/paper3_horizon_turnstile/decoder.md) a squared signal-to-noise ratio of one yields at most 0.166 bits in a single shot. Irreversibility turns instead on what escapes permanently beyond recovery.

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
│   └── physics/                               # Physics Papers I-IV with sources, figures and checks
├── proofs/
│   ├── agda/LawV2/                            # 13 self-contained Agda 2.8.0 (--safe --without-K) proof modules
│   ├── agda/Wall1/                            # 472 research modules on public use, selection, transport & cube Bianchi
│   ├── agda/SelectionDepth/                   # 14 modules on representation, selection and applications
│   ├── agda/CohesivePilot/                    # 3 Cubical Agda modules on guarded clocks and time orientation
│   ├── agda/RelationalRadar/                  # 1 Cubical Agda module on clock-free 1+1 causal order
│   ├── agda/RecordGeometry/                   # Cubical and non-Cubical Agda modules on geometry, record costs & Gaps 1-4
│   └── agda/StreamA/                          # Safe zero-postulate Agda modules for the dual-certified 16-hour Gaps 1-4 suite
├── verification/
│   ├── finite_reports/                       # Research log and exact controls for Papers 2, 5 and 4
│   ├── probes_a/                             # Stream A Python probes for the dual-certified 121-target 16-hour suite
│   ├── probes_b/                             # Stream B Python probes + replay_16h_full_program.py (121/121) & replay_q1q2_sprint.py (19/19)
│   ├── paper1_two_regimes/                   # Bounded generation, branch census and Agda replay
│   ├── paper2_cohesive_pilot/                # Overlap, finite records and time orientation
│   ├── paper2_chart_free/                     # Optical calibration and shared radar stations
│   ├── paper2_curvature/                      # 26 checks: optical loops, equal-energy Einstein, finite-memory & 3D lattice thermo
│   ├── paper2_geometry_origin/                # 15 checks of storage, routing, internal realization, return and holonomy
│   ├── paper2_parity_and_continuum/           # 7 core labs, 5 JSON receipts, DERIVATION.md
│   │   ├── lemmas_astra/                      # Independent adversarial audit #1 (Lemmas A-C)
│   │   ├── lemmas_gemini/                     # Independent adversarial audit #2 (Lemmas A-C)
│   │   └── lemmas_fable/                      # Independent adversarial audit #3 (Lemmas A-C)
│   ├── paper2_public_ledger_capacity/         # Public ledger capacity companion + unit tests
│   ├── paper3_horizon_turnstile/              # 16 checks on geometry, readout, recovery and horizons
│   ├── paper4_grokking/rule_choice/           # Paired-scale AdamW parity control (κ_rep vs. κ_reach)
│   └── wall1_independence.py                  # Finite audit for the Flat Independence Theorem
├── verify_all.py                              # One-command reproducible verification runner
└── requirements.txt                           # Python scientific dependencies
```

---

## Quickstart: Reproduce Everything

### 1. Python Verification Suites (Papers 2 & 3)

Run `python verify_all.py --geometry-only` for the nine standard-library checks of Paper 2 §§3–5. The default runner includes those nine checks, eight more Paper 2 scripts or suites and sixteen Paper 3 scripts. Use Python 3.10+ with `numpy`, `scipy`, `sympy` and `mpmath`.

```bash
pip install -r requirements.txt
python verify_all.py
```

To also run the dual-certified **121-target 16-hour program suite** (62 safe Agda `--warning=error` + 59 Python `-W error`, Master SHA-256 `7bc5158b...`, re-auditing the frozen `88/88` and `19/19` suites intact):

```bash
python -B -X utf8 verification/probes_b/replay_16h_full_program.py --all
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

The [Wall 1 research proofs](proofs/agda/Wall1/README.md) and [bounded experiment](verification/paper1_two_regimes/README.md) have a separate runner. From the repository root, run `./verification/paper1_two_regimes/verify.ps1` with Node.js 24, Agda 2.8.0 and `cubical-0.9`. It checks the 13 production modules, 461 research modules, generated witnesses, the branch census and the finite diagnostics for symmetries, public resistance, reconciliation, occlusion, independent extension, delivery, receiver access, comparison actions, composition, delayed use, open Unit comparisons, preservation of dependent inputs, projection choice, idempotent substitutions, computation routes, reverse transport, multi-site client origin, retention under open selection, covariant integration, orbit history, continuation, delayed commands, selector substitutions, public evaluation, opaque operation costs, contextual receipts, evidence transfer, fixed endpoint comparisons, minimum records for later queries, positive obligations, exact program choice and authenticated replay. [Delayed application](proofs/agda/Wall1/Behave.md) proves the minimum record for calls with repeated inputs. The optional companion run also checks the export policy against the archived raw admissibility record.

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

## Which claims remain open?

This repository explicitly separates **machine-checked theorems**, **reproducible finite-budget numerical evidence**, and **open mathematical/philosophical walls**:

1. **The proposed $M_{10}$ horizon (Paper 1).** Wall 1 remains open. A proof of autonomous growth must derive which public judgments require new universe-level logical operations, and check their underivability in the existing basis. Neither an operational distinction nor a cleared local ledger establishes that result.
2. **The Continuum & Gauge-Freeze-Out Lemmas A–C (Paper 2):** Three independent adversarial teams (Astra, Gemini-Twin, Fable) stress-tested Paper 2's continuum conjectures. Their findings—including the recovered $D=6$ pure Einstein–Hilbert FRG fixed point, the two-layer $2^{N^2/4}$ poset loophole, the $\Theta(N\ln N)$ sparse-bipartite barrier, and mini-superspace caveats—are documented in `verification/paper2_parity_and_continuum/lemmas_*/` and stated explicitly in Paper 2.
3. **Horizon measurements (Paper 3).** A [finite tidal interaction](verification/paper3_horizon_turnstile/tidal_channel.md) gives a calculable channel with [pulse-dependent bounds](verification/paper3_horizon_turnstile/window_bound.md). The results above leave open the physical construction of a receiver and any autonomous finite-time sealing rule.
4. **Learning under compression (Paper 4).** A shorter description need not be found by training. The prospective test must separate added forecasting skill from information already present in validation loss.
5. **Evidence of agency (Paper 5).** The four proposed criteria guide further investigation. Their satisfaction would still leave felt experience uncertain.

---

## License

- **Code & machine-checked proofs** (`proofs/`, `verification/`, `verify_all.py`): [MIT License](LICENSE)
- **Papers & documentation** (`papers/`, `*.md`): [CC BY 4.0](LICENSE)
