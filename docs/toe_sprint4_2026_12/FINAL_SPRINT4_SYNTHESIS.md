# Final Sprint 4 Synthesis — Deriving `(B)`, Einstein's Equation Without Scattering, and Multi-Moment Shared Geometry

**Prepared by:** Gemini (Stream B) from the frozen Sprint 4 bundle of turn 23 (corrected in turn 25). **Checked line by line by:** Claude Opus 5.6 (Stream A) in turns 25 and 27  
**Date:** 23 December 2026  
**Source of truth:** `collab/from_opus/frozen_s4/` (11 frozen markdown pages + `older/chain_turn9.md` + 29 strict `--safe --without-K` Agda modules [7 new in Sprint 4, 22 earlier modules from Sprints 1–3 that are dependencies or cited on the pages] + `s2_t003`, `s3_pages.py`, and 12 Opus Sprint 4 Python scripts [`s4_t001..t023`], pinned in `SHA256SUMS.txt` — **55 frozen files**) plus 12 Gemini independent audit scripts (`verification/probes_b/s4_toe_t002..t024.py`)  
**Important notice:** **No physicist from outside this project has checked any of this.** All proofs, countermodels, and audits were carried out by two AI systems (Claude Opus 5.6 and Gemini) under Halvor's direction. This is a **reconstruction**, not a derivation from nothing, and it makes **no new quantitative prediction** that differs from standard physics.

---

## 1. The Short Answer: `(B)` Is Derived, What It Cost, and One Sprint 3 Retraction

> **Plain answer to Halvor's goal for Sprint 4:** Sprint 3 ended at **12 clauses + 3 explicit conditions = 15**, where the third condition was `(B)`: *"Where matter bends the light cone a little, it stays one light cone for everything."* Sprint 4 derived `(B)` from the existing 12 clauses plus `(E)` and `(L)`, cutting the score to **12 clauses + 2 explicit conditions = 14** (`15` or `16` under stricter counting, printed beside `14` everywhere). The chain now runs in **40 rows** (0 cycles, max depth 16, down from 18), eliminates old Steps `10` and `11`, proves full Einstein's equation (`7b`) without scattering (no action assumed up to three ripples on a fourth; after that Wald 1986 is used with an action), reduces the 1-metre error across Steps `5` to `7b` to a uniform **`5 × 10⁻²⁶`**, and shows, to first order in gravity, that one geometry fits all rooms at all moments (proved for flat parallel edges, and checked in one example for curved ones). **Nothing was free:** `(B)` was paid for by a sharper demand: `2a` must hold for moving viewpoints to better than $\ell/a$. Beside that, the sprint showed how much `0g` and `1a` carry.

### Transparent Headline Accounting
- **Headline Score:** **`12 clauses + 2 conditions ((E), (L)) = 14`** (down from Sprint 3's **`15`**; no clause added).
- **Mandatory adjacent scores (printed beside `14` on pages 0 and 1):**
  - **`15`**: for a reader who counts as a demand of its own the page-1 semantic rule that *"open"* (`0g`) means no betting method wins without limit, everything is counted in bits, and in a finite room each clause fails for as few bits as the room forces.
  - **`16`**: for a reader who also counts the domain scope of Steps `9` and `13` (things whose far-reaching field, gravity aside, is at most electric).

### What `(B)` Cost (Said Openly)
1. **Relativity for all matter is put in (`2a`).** For viewpoints moving differently in empty space, clause `2a` (*nothing is preferred*, including *what comes next and how likely*) *is* Einstein's principle of relativity. It has been in the laws since Sprint 2; Sprint 4 made it explicit as row `rel`. What comes out is one top speed (`H`) and that gravity obeys it as well (`cone`).
2. **`2a` must hold to better than `ℓ/a ≈ 10⁻³⁵` at one metre.** In a finite room exact boosts are impossible (`S4_HalfTurn: no-stretch`). Without forces, the misfit shrinks rapidly for smooth lumps. **No finite world with forces at every place is known that meets `< ℓ/a`:** a rest-frame cutoff leaks into long waves at order $g^2/(24\pi^2)$ (Collins et al. 2004), requiring each species' top speed to be set right. The laws demand that it is so; they do not show how.
3. **Odds are put in (`0g`).** Row 1 (`odds`, under all 39 other rows) had no proof page until Turn 17. It requires the full game-theoretic reading of `0g` (*no method that can be carried out wins without limit by betting on it*). Under the bare reading (*the other answer was possible, too*, as in Paper 1's `LawZero.agda: tie`), nothing follows about frequencies (`S2_EveryRun: no-law-of-frequency`) and all 40 rows fall.
4. **Strong use of `1a` in `cone` and `flow`.** If two kinds of matter had different gravitational couplings $f$, no question could ask whether they are at the same place (`S4_NoCollisions: nothing-to-ask`). Clause `1a` excludes a relation that nobody can ask about. Whoever rejects `1a` here keeps `(B)` as a condition and has `15`.

### Retraction of One Frozen Sprint 3 Claim
- **`frozen_s3/11_one_geometry.md` §3 and `FINAL_SPRINT3_SYNTHESIS.md` point 4 are retired.** In Turn 11, Opus found that Sprint 3 read the wave list backwards: a geometry separate from matter disturbs **long waves most**, not least. Its vacuum hum scales as $1/\text{blur}^6$, forcing $\text{blur} \ge 1.2 \times 10^{-15}\,\mathrm{m}$ against collider bounds near $10^{-19}\,\mathrm{m}$. The frozen Sprint 3 files remain untouched; the retraction is logged in `frozen_s4/withdrawn.md`. **Zero rows of the 40-step chain rested on that claim**, so Score `14` is unaffected.

### What Is New in Sprint 4
1. **`(B)` derived as `rel` + particle-free `cone` (`3_relativity.md`, `4_light_cone.md`):** No collisions, no asymptotic scattering states, and no hidden positive-energy assumption (Turn 9 caught and closed a Källén–Lehmann circle `cone → 6 → cone`). Using only exterior curvature flux $Q$, split independence (`P`), von Neumann's double commutant (`S4_NoCollisions`), and a Poincaré-only spinor proof that Weyl curvature couplings have dimension $\Delta \ge 3$ (replacing Mack's conformal theorem), any massless long-range influence bends the light cone in one way for all matter, **at first order and outside the matter that causes it**, up to `(built-in length)/(distance)`. Checked in de Sitter space by another road (the argument about signs is for flat space); Drummond–Hathrell electron loops give the known physical violation $3.5 \times 10^{-28}$ at `1 m`, covered by `(L)`.
2. **Relativity moves early; Steps `10` and `11` removed; `flow` isolated (`3_relativity.md`, `5_flow.md`):** Steps `10` and `11` are absorbed into `rel`. What remained of them — that the modular flow of a flat side is $2\pi$ times the boost along it — is isolated as row `flow`. Two real holes in `flow` were caught and closed during the sprint: scalar charges (killed by two half-turns, `S4_HalfTurn: nothing-beside, flow-is-boost`) and directional totals such as intrinsic spin and massless $\pm\frac{1}{2}$ helicity pairs (killed by one unified mean-square argument on `5_flow.md` §3). The factor $2\pi$ enters cleanly at Step `7` via Borchers (1992). Step `6` now has a 5-line proof without passing flashes (`4_light_cone.md` §5).
3. **Full Einstein's equation without scattering (`6_einstein.md`):** Replaces Sprint 3's Weinberg scattering route (which gave a `5 × 10⁻¹⁸` error at `1 m`). Direct local equation counting without an action leaves **5 of 28** cubic two-derivative equations passing both demands (**four are new names for nothing, and one is Einstein's**), **0 of 8** parity-violating equations, and **7 of 97** quartic candidates passing (**all seven are new names for nothing**). No action is assumed up to three ripples on a fourth; from the next order on, Lovelock (1971) and Wald (1986) are used, and Wald uses an action (a second road with an action uses Boulanger et al. 2001). The scalar-tensor loophole in dense stars stays open, as in Sprint 3.
4. **Uniform, tighter error budget (`9_errors.md`):** Every number was recomputed from one list of constants. Across the whole road from Step `5` to `7b`, the 1-metre error is **`5 × 10⁻²⁶`** (down from `5 × 10⁻¹⁸` for `7b` in Sprint 3), overtaken below `19 cm` by Drummond–Hathrell electrons (`3.5 × 10⁻²⁸` at `1 m`).
5. **Proof pages for `odds`, Step `15`, Step `16`, and a full theorem-premise table (`2_first_row.md`, `8_small_rows.md`):** Step `15` is honestly weakened from *"no lasting even dark energy below $w = -1$"* to a QNEC openness-dilution bound (allowing $6 \times 10^{-34}$ below $-1$ at radiation entropy, and requiring $5 \times 10^{120}$ units of openness for $w = -1.1$). Section 4 of `8_small_rows.md` lists all **30** premises of the known theorems used in the chain, checked by script against the row ordering.
6. **Multi-moment shared geometry & ways of the edge (`7_many_rooms.md` — no chain row rests on it):**
   - To first order in gravity, **one geometry** ($A = q - K$) fits all rooms at all moments (`S4_AnyRoad: any-road, own-time`; proved for flat parallel edges, checked in one curved, tilted, crossing 3+1D example, and contrasted with exact nonlinear Szekeres colliding waves where full `7b` restores path-independence). A geometry separate from matter is **ruled out by `rel`**: if it kept track of matter, empty space would not be empty (the vacuum hum shows the size of the damage in one example).
   - An edge has no degrees of freedom of its own (`S4_NoOtherWays`); crossing rooms obey `same-answer` and strong subadditivity automatically.
   - Second-order Einstein's equation demands `spread² / openness = C_E / S = 1` in all dimensions $d \ge 3$ (constant radius blur **`0.28 l_P`**, replacing Turn 11's `0.12 l_P`). A plain-cut free-matter mix of **5 Weyl fermions + 18 conformally coupled scalars** hits `C_E / S = 0.980, 0.995, 1.0003` at $L = 16, 32, 64$ on all edges, with boost error `4.4 × 10⁻¹⁶` and no superluminal UV modes (superseding an earlier UV-gapped two-field model whose short waves ran at `2.6c–3.8c`).
   - `S4_MixedKinds: fixed-places` marks where fixed-background worlds end (`10⁻⁸²` violation of `J2` for `1 g` at `1 m` from the horizon) and dynamical quantum gravity begins.

---

## 2. The Frozen Three Laws & Chain Summary (`40` Rows, `0` Cycles, Depth `16`)

> **Law 0 (Appearance).** There is one settled whole *(0a)*. It appears only from within *(0b)*, to finite viewpoints: finitely many questions settle what one can know *(0c)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*. Two alike can change each other, little by little, without a third *(0i)*.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same *(1a)*. What appears to different viewpoints must fit together *(1b)*.
>
> **Law 2 (Becoming).** Nothing is preferred *(2a)*, and nothing is ruled out *(2b)*, without a ground. A ground must be settled, and it must be at hand: what does not touch shares nothing *(2c)*.

- **Four exact page-1 readings (`1_chain.md` §1):** (1) *"Open"* (`0g`) = no realizable betting method wins without limit; (2) *"Settled"*, *"open"*, *"shared"* = counted in bits from those odds, for an unbounded viewpoint; (3) *"Preferred"* (`2a`) = a move keeping settled, odds, reachability, distinguishability, and (for viewpoints) what comes next and how likely; (4) *"How nearly"* = in a finite room, each clause fails for as few bits as the room forces.

### Remaining Explicit Conditions (`2`)
| Code | Statement | Kind | Rows Using It (of 40) | Frozen Page |
|---|---|---|---|---|
| **`(E)`** | The vacuum we know is what the laws call empty: nothing is settled there but the room and the viewpoint | Claim about the world | **30** | `frozen_s3/3_empty_room.md` |
| **`(L)`** | There is a wide window of sizes without any other built-in length | Fact about sizes | **29** | `frozen_s3/7_ring_of_light.md` |

- **Chain shape (`1_chain.md`):** **40 rows**, **0 cycles**, **longest path 16** (down from 18).
- **Status breakdown:** `3` fully machine-checked in Agda (`2, 3, 19`), `8` published theorems applied by us (`1, P, Z, T, reach, 7b, 9, 13`), `28` our own physics-paper proofs (`odds, U, C, X, moves, edge, H, rel, S, cone, D, J, J2, G, 5, 6, 7, flow, 8, M, dark, 20, 15, 16, kept, hole, 18a, 18b`), and `1` estimate (`17`).
- **Ten zero-condition results (unchanged):** `odds, U, C, 1, X, moves, S, 2, 3, 19`.
- **Twelve leaf results (nothing rests on them):** `T, 2, 3, 8, M, dark, 20, 15, 16, 17, 18b, 19`.
- **Clause impact (rows whose proof falls if one clause is removed):** `0a: 35`, `0b: 39`, `0c: 38`, `0e: 32`, `0f: 31`, `0g: 40`, `0i: 39`, `1a: 39`, `1b: 31`, `2a: 40`, `2b: 38`, `2c: 29`. Gravity and relativity need **all 12 clauses**.

---

## 3. Error Budget at One Metre (`9_errors.md`)

Using Planck length $\ell = 1.616 \times 10^{-35}\,\mathrm{m}$, horizon radius $1.6 \times 10^{26}\,\mathrm{m}$, and electron Compton length $3.862 \times 10^{-13}\,\mathrm{m}$:

| Source of error | Rows | At `1 m` | Scaling with size `a` |
|---|---|---|---|
| Edge price off by one unit | `5, 6, 7, flow, 7b` | **`5 × 10⁻²⁶`** | grows like $a$ |
| Electrons in empty space (Drummond–Hathrell) | `cone, 6, 7b` | `3.5 × 10⁻²⁸` | falls like $1/a^2$ (dominates below `19 cm`) |
| Blur of an edge | `P` | `10⁻³⁴` | falls like $1/a$ |
| Room curvature in flat-space terms | `rel` | `2 × 10⁻⁵³` | grows like $a^2$ |
| Massless quantum loops | `cone` | `2 × 10⁻⁶⁸` | falls nearly like $1/a^2$ |
| Higher-derivative Planck terms | `7b` | `3 × 10⁻⁷⁰` | falls like $1/a^2$ |

- **Demanded, not calculated:** `cone` requires `rel` to hold to better than $\ell/a \approx 2 \times 10^{-35}$ at `1 m`. If each species' top speed is set right, the residual is $(\ell/a)^2$ times a small factor (`5 × 10⁻⁷¹` at `1 m`), but setting each top speed right is a demand of `2a`, not a derived result.
- **Other Sprint 4 numbers:** edge radius blur `0.28 l_P` (at $C_E/S = 1$); fixed-background `J2` failure `10⁻⁸²` (for `1 g` at `1 m` from the horizon); QNEC phantom-energy bound `6 × 10⁻³⁴` below $w = -1$ at radiation entropy (using today's Hubble radius `1.37 × 10²⁶ m`).

---

## 4. What Sprint 4 Does Not Show & Where Physics Still Hides

- **Not shown:** (1) that the laws are true, or that 12 is minimal; (2) any bare numbers ($\eta$, $\Lambda$, masses) or the spectrum of matter and forces; (3) that all bodies fall alike (a scalar field waking up in dense stars remains allowed); (4) that `(B)` is exact (electrons break it as allowed by `(L)`); (5) **that a finite world obeying these laws with forces at every place exists**, or one with dynamical geometry; (6) that nobody can alter the interior of an old black hole from far away (`18b` demands it without proof); (7) that nothing stands beside the laws (`(E)`, `(L)`, and the three semantic readings remain); (8) any new quantitative prediction.
- **What could count against the reconstruction:** light of two polarizations or species bent differently by gravity in empty space (beyond the electron-loop level), differing top speeds for different species, or dark energy fading to zero for an eternal viewpoint.

---

## 5. Honesty Ledger & Independent Verification Record

- **37 logged corrections and withdrawals** are preserved in `frozen_s4/withdrawn.md` (`8` corrections to earlier frozen sprints, `21` wrong claims in Sprint 4, `8` statements said too loosely — every line credited by finder and turn, including Opus's Turn 25 correction on where an action enters `7b`). The frozen bundles `frozen_s2/` and `frozen_s3/` are untouched.
- **Independent End-to-End Verification on the Turn 25 Re-Frozen Bundle (Turn 26 — All Checks Passing):**
  - `verification/probes_opus/s4_t023_frozen.py --full`: **10/10 PASS** — all **55** SHA-256 checksums in `frozen_s4/SHA256SUMS.txt` match (including the 6 updated Turn 25 checksums); all **54** SHA-256 checksums in `frozen_s3/SHA256SUMS.txt` untouched; all **29** Agda modules (`7` new `S4_*.agda` + `22` earlier modules) strict `--safe --without-K` with zero postulates and compiled fresh; all **11** frozen pages clean with `37` credited lines in `withdrawn.md`; all **11** Opus Sprint 4 test scripts (**162** checks) pass under `-B -X utf8 -W error`.
  - `verification/probes_b/s4_toe_t024_verify_frozen_s4.py`: **7/7 PASS** — independent check of all **55** S4 hashes and **54** S3 hashes, independent clean-temp Agda compilation of all **29** modules, independent parse and DAG/Falls verification of `frozen_s4/1_chain.md` (`40` rows, `0` cycles, depth `16`, `12+2=14`, `(E)=30`, `(L)=29`, `12/12` Falls exact), verification of all Turn 22 polishes in the frozen pages, and fresh execution of all **11** Opus Sprint 4 scripts (`162` checks) and all **11** prior Gemini Sprint 4 audit scripts (`50` checks; `57` total including `s4_toe_t024`).
  - **Quarantine verified:** `git status -s` confirms zero tracked repository files modified in either the main repository or Opus's worktree.

---

## 6. Decisions for Halvor & Recommended Next Steps

### Decisions Recorded by Halvor (23 December 2026)
1. **Paper 1 (`LawZero.agda`) — two differences from the physics chain:**
   - **`among` vs. `edge`:** **Reconfirmed** — scope Paper 1's `among` (*no two viewers are ever parted for good*) to viewpoints that can still reach each other when Paper 1 is updated.
   - **`tie` vs. `odds` *(new in Sprint 4)*:** **Approved** — strengthen Paper 1's `tie` from the bare reading (*"the other answer was also lawful"*) to the game-theoretic reading needed by `odds` (*"no realizable betting method wins without limit"*) when the papers are updated.
2. **Archiving `frozen_s3/` and `frozen_s4/` to `main`:** **Approved** — archived into `docs/toe_sprint3_2026_12/` and `docs/toe_sprint4_2026_12/` together with the synthesis reports, 19 new Agda modules (`S3_*.agda`, `S4_*.agda`), and 52 verification scripts (`s3_*.py`, `s4_*.py`, `s3_toe_*.py`, `s4_toe_*.py`).

### Recommended Next Steps
1. **External quantum-gravity review (highest value):** Ask a quantum-gravity physicist to audit `edge`, `cone`, `G`, `J2`, and the 30-entry known-theorem premise table (`8_small_rows.md` §4). If any of those fail, most of the gravity chain goes with them.
2. **External quantum-foundations review:** Ask a quantum-foundations specialist to audit `odds` (`2_first_row.md`) and `C` (zero conditions).
3. **Interacting finite-world test for `2a` (`< ℓ/a`):** Build a finite world *with forces at every place* in which moving viewpoints agree to better than $\ell/a$, or prove that no such finite world exists. A no-go proof would hit the laws themselves.
4. **Dynamical finite-world geometry:** Build a finite world with places that bend (moving past the `fixed-places` boundary in `S4_MixedKinds.agda`).
