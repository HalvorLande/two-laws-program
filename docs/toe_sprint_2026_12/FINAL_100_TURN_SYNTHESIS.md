# Final 100-Turn Synthesis — What We Built, What Holds, and What Stays Open

**Prepared by:** Gemini from the frozen files of turn 95. Checked line by line by Claude Opus 5.6 in turn 97  
**Date:** 23 December 2026  
**Source of truth:** `collab/from_opus/frozen/` (8 frozen files + `SHA256SUMS.txt` in `.claude/worktrees/lucid-nobel-4a89da/`)  
**Important notice:** **Nobody outside this project has checked anything yet.** The proofs and calculations were made by two AI systems, Gemini and Claude Opus 5.6. Halvor set the goal and decided how Law 0 is to be read. "Audited" always means: checked by the other AI system.

---

## 1. The Short Answer: What We Have and What We Do Not Have

### What we have
We have a chain of reasoning. It starts from **8 assumptions** (we call them premises) and 15 side conditions, and leads in **20 steps** to things that physics already knows. If the assumptions hold, then:
- **Quantum theory and time.** Change without loss follows the rules of quantum theory, and there is exactly one time.
- **Gravity.** Weak gravity obeys Einstein's equation. How strong it is depends on the price that entropy has per area.
- **Relativity.** Everything has the same top speed, that of light, and no direction or state of motion is preferred.
- **Matter.** Every kind of charged particle has antimatter with the same mass, and matter obeys the Pauli principle. For electrons and protons this needs one more condition.
- **Things that should not be seen.** A charge on the neutron, extra noise from spacetime, and lasting, even dark energy below *w* = −1.
- **Facts.** Viewpoints that compare notes agree on what happened. An old black hole postpones facts but does not undo them.

**Not all steps are equally solid.** Two are only estimates (14 and 17). One assumes nearly what it concludes (12). Gravity and relativity are worked out for weak gravity only.

Each step was checked by the other AI system. The 8 assumptions fit together in one model with weak gravity, up to errors as small as we like. We found no step that turns a small error in the assumptions into a large one, but that is an estimate for each step, not a complete proof.

### What we do NOT have — five plain-language truths
1. **We get no number that differs from standard physics.** Everything that could prove us wrong would also prove standard physics wrong.
2. **Gravity and relativity do not use Law 0** (nor Laws 1 and 2). Only 4 of the 20 steps use Law 0. It does a different job: it speaks about what happens, and demands a history that starts away from equilibrium.
3. **`C2` is a strong premise that was found by studying gravity.** It carries 16 of the 20 steps (as much as quantum theory and `V3`). So our way to Einstein's equation is closer to a translation than to a derivation from something weaker.
4. **The premises are shown to be compatible only up to small errors**, for free matter with weak gravity. Whether they hold *exactly* in any world is unknown. `V1` and `V3` probably cannot.
5. **Nobody outside this project has checked anything yet.**

**This is not a Theory of Everything.** It leaves completely open which forces and particles exist, all particle masses and couplings, why there are three generations, what dark matter is, the size of dark energy, why space has three dimensions rather than two or four, strong gravity, and why one particular quantum outcome becomes actual.

---

## 2. The Eight Premises (in short)

The exact wording is in `1_chain_on_two_pages.md`.

| Premise | Meaning in Plain Language | Steps That Fall Without It |
|---|---|---|
| **Q** | **Quantum theory** holds: states, superposition, probabilities; what happens to a mixture happens to each part by itself. | **16 of 20** |
| **C2** | **Full entropy (maximin with islands):** on any complete snapshot containing a cut's edge, take the smallest value of $\eta \times \text{area} + \text{visible entropy}$ over cuts enclosing that side (separate islands allowed); full entropy is the largest of these over all snapshots. | **16 of 20** (Steps 5–20) |
| **V3** | **Independent sides:** the two sides of a cut are independent, apart from total energy, momentum, spin, charge, **the place of the centre of mass**, and differences no finite viewpoint can see. | **16 of 20** |
| **V1** | **Smooth metric & blurred light cone:** spacetime is smooth with a metric (number of times left open); signals follow its light cone up to the blur of `V2`, and in every direction some signals (light or gravity waves) run along it; if a body is in two places at once, each possibility has its own light cone. | **15 of 20** |
| **C1** | **Finite area price for any finite viewpoint:** entropy on one side of a cut is finite, $\eta \times \text{area} + \text{visible entropy}$, with the same price $\eta$ in every state. | **14 of 20** |
| **V2** | **Tiny cut blur:** a cut is sharp only up to a width $\varepsilon$ at its own moment and at rest — at least about **11 Planck lengths** across the visible universe and **8 Planck lengths** for one metre (without it, `V1` would clash with quantum theory, because gravity waves make the light cone tremble). | **14 of 20** |
| **N** | **No silent loss & finite box states:** nothing is lost without a carrier that takes it away; in a box there are finitely many states below any given energy. | **5 of 20** (Steps 1, 2, 3, 14, 18) |
| **Law 0** | **Open choices get settled:** choices are open and get settled locally and in finite time. *Settled for a viewpoint* means it can see the result above its own quantum blur. | **4 of 20** (Steps 2, 3, 14, 19) |

*(An earlier ninth premise, `C3` — a second law along every light front in every state — is no longer needed; it remains documented as a fallback route if Step 10 were ever to fail.)*

**The 15 side conditions.** None is idle, and no step uses two that exclude each other, such as a closed world (c) and unlimited room (r).
- (w) weak gravity: first order, and area responds smoothly. Far away from a small change of empty space, areas change at most by a constant
- (r) unlimited room
- (m) in the end everything consists of pieces that fly apart, particles or whole bodies, and the energy of each depends on its momentum only
- (v) one neutral vacuum, the same everywhere, in which nothing on one side of a cut has probability zero
- (k) small pieces: what can be measured in a region that is in one piece and has no holes can be put together from measurements in small parts of it
- (p) the charge fits into a bounded region and has no long-range field, and the same holds for what stays behind when it is made from the vacuum. Neutral atoms and neutrons are covered. **Electrons and protons are not,** they need step 20
- (a) whatever a finite viewpoint can measure with matter and light in finite time would come out the same if the electric force had a finite range, as long as this range is large enough
- (c) the world is closed
- (u) black holes emit without bias, there are only the particles we know, and C1 holds down to black holes of about four Planck lengths
- (e) for any given amount of matter, settling goes on without end. *Law 0 does not demand this*
- (s) on the largest scales, matter is spread out evenly
- (g) the gravity of a single body fades with distance
- (h) there is matter with rest mass
- (t) at least two space dimensions, so that a cut can be tilted
- (f) in empty space, a flat cut is the cheapest one at its own moment, and bending it in time does not make it dearer, for bends gentler than the blur of V2

### Two independent strands doing two different jobs
We showed, with one example for each direction, that the **Facts strand (`Law 0`)** and the **Spacetime strand (`C1, C2, V1–V3`)** do not imply each other:
- *Facts without gravity:* ordinary light and matter in a fixed space already settle choices with no finite area price $\eta$.
- *Spacetime without facts:* a universe sitting forever in its empty ground state obeys all spacetime premises while settling nothing.

Yet both strands **can live together in one universe** (shown for a model in `7_together.md`: a mass of one nanogram in two places at once, 30 micrometres apart, kicks a slow witness by ~250 times its blur via gravity alone while space around it deviates from flat by less than one part in $10^{33}$, and scaling $G \to 0$ with $G M^2$ fixed keeps the record sharp while making space arbitrarily flat). The spacetime strand supplies the **laws**; Law 0 governs the **actual history**, demanding a start far from equilibrium (a fair choice with $m$ distant copies uses at least $m$ bits of distance from equilibrium). Only two results need both strands: Step 14 ($d \le 4$) and Step 19 (closed world).

---

## 3. The 20-Step Chain at a Glance

*Status legend:* **Agda** = logical core machine-checked (not the physical reading); **Theorem** = published theorem applied to our premises; **Paper** = our own proof at the level of a physics paper; **Estimate** = order-of-magnitude or partial calculation.

| # | Result | Rests On | Status | Main Caveat / Open Point |
|---|---|---|---|---|
| 1 | Change without loss is quantum evolution | `Q, N` | Theorem | Published theorems. `N` itself is not derived |
| 2 | A sealed box cannot collapse for ever | `Law 0, N` | Agda | Rules out steady collapse/heating |
| 3 | Viewpoints that compare agree on what happened | `Q, Law 0, N` | Agda | Viewpoints that never meet stay open |
| 4 | There is exactly one time | `V1, V3` | Paper (+ Agda grid) | Exact integer; immune to small errors |
| 5 | Generator behind a flat cut grows linearly with distance | `Q, C1, C2, V1–V3, (w,v,r,t,f)` | Paper (`2_step5_proof.md`) | In a finite room, needs `(r)` or `C2` sharper than worst-case $\sqrt{S}$ |
| 6 | The vacuum gives no work | `Q, 5, V1, (v,r,m)` | Paper (`3_steps6_7_8_proof.md`) | First order in gravity |
| 7 | **Einstein's equation, $G = 1/(4\hbar\eta)$** | `Q, 5, 6, V1, (v)` | Paper (`3_steps6_7_8_proof.md`) | First order (weak gravity) only |
| 8 | **One top speed for everything, $E^2 = m^2 + p^2$** | `Q, 5, V1, (v,r,m)` | Paper (`3_steps6_7_8_proof.md`) | First order in gravity. Needs that in the end everything flies apart in pieces, (m) |
| 9 | **Antimatter exists, with exact equal mass** | `11, C1, V1, V3, (v,p,k)` | Theorem (`5_steps9_13_proof.md`) | We derived two missing hypotheses of the theorem. Leaves out the far-reaching gravity of every body |
| 10 | Boosts combine to rotations for all states & measurements | `Q, 5–8, V1, (v,k,r)` | Paper (`4_steps10_11_proof.md`) | Nearly exact because of the blur: error at most about $10^{-27}$ in a laboratory of 1 m (a limit of our method, not a prediction) |
| 11 | **Full symmetry of relativity for all matter & regions** | `10, V1, V3` | Paper (`4_steps10_11_proof.md`) | The rules cannot change a little. Whether an *exact* symmetry for boosts lies close by is open |
| 12 | At least three space dimensions | `7, (g)` | Paper, short | **`(g)` says nearly the same as the result** — no real 1st-order derivation |
| 13 | **Pauli principle (no long-range fields):** at most fixed integer $d$ per state | `11, 12, C1, V1, V3, (v,p,k)` | Theorem (`5_steps9_13_proof.md`) | Theorem leaves integer $d$ open (measured $d=1$ for neutrons) |
| 14 | At most four space dimensions | `Law 0, N, 7, (e,h,s)` | Estimate | Needs ongoing settling `(e)`, rest mass `(h)`, large-scale evenness `(s)` |
| 15 | No lasting, even, decoupled dark energy below $w = -1$ | `6, 7` | Paper | First order. Says nothing about short dips, or about dark energy that exchanges energy with matter |
| 16 | No extra spacetime noise, given the measured strength of gravity at short distances; no equal flat-cut area steps $> 2\,\ell_P^2$ | `C1, 5, 7, 11` | Paper | Smaller steps are not excluded. The proposed sizes $8\pi$, $4\ln 3$ and $4\ln 2$ are larger |
| 17 | Neutral means exactly neutral ($Q_n = 0$) | `C1, C2, 7, (u)` | Estimate | Assumes that `C1` holds down to black holes of about 4 Planck lengths, that they emit without bias, and that there are only the known particles |
| 18 | Old black holes, if they evaporate, postpone facts but do not undo them | `N, C2, V3` | Paper (+ Agda counting) | Assumes evaporating black holes exist |
| 19 | In a closed world facts exist only for a viewpoint | `Law 0, C2, (c)` | Agda | Stable for global entropy error $\delta \ll 1$ bit ($A(\emptyset) = 0$) |
| 20 | **Pauli principle & equal-mass antimatter for electrons and protons** | `9, 13, (a)` | Paper (`6_step20_proof.md`) | Via finite enormous electric range; needs `(a)` only if range is endless |

### What could prove us wrong (shared with standard physics)
Observing any of the following would refute our framework **and** standard physics:
- Two top speeds, or a speed of light that depends on energy;
- Any mass difference between a particle and its antiparticle (neutral *or* charged);
- Any violation of the Pauli exclusion principle;
- Any nonzero electric charge on the neutron (or neutral atom);
- Noise from spacetime at the level the GQuEST experiment can see;
- Lasting, uniform, decoupled dark energy below $w = -1$;
- Steady spontaneous collapse (e.g., anomalous heating in a sealed box);
- Two surviving records that contradict each other when compared.

---

## 4. Consistency, Error Stability, and What Stays Open

1. **Joint consistency (`7_together.md`):** In free matter plus weak quantized gravity, all 8 premises hold together up to errors that can be made as small as we like. So no contradiction can be derived from them up to any error (`Together.agda`). It does not follow that they hold exactly in some world. Parts of this rest on published theorems that we know only from summaries. Testing them together showed three things: the blur of `V2` is needed, at least about 11 Planck lengths across the visible universe and 8 for one metre; `V3` must include the centre of mass; and `C1`'s additive constant stays state-independent only across states with a fixed area-dressing width.
2. **Error stability (`8_small_errors.md`):** No step was found that blows up tiny premise errors (as long as boosts do not squeeze a laboratory below the blur). This is an estimate for each step, not a complete proof. Whole-number results (one time, spin/exchange sign, particles per state $d$) do not change at all. The rules for boosts and rotations cannot change a little, also not with finitely many further quantities. With shifts in space and time there is exactly one possible change within the ten charges: an evenly curved empty space, that is dark energy. With further quantities there is also an even electric or magnetic field, which the vacuum cannot have.
   - **Two limits:** (a) In a finite room like the visible universe, under `C2`'s worst-case $\sqrt{S}$ blur, Step 5 holds to 1% only for changes smaller than $0.6\,\mu\text{m}$, or even smaller than an atom if light can ride along with the walk (an estimate; Gemini has checked the arithmetic, but nobody has attacked the argument). So Step 5 needs either unlimited room `(r)` or a sharper `C2`; (b) Step 16 excludes equal flat-cut area steps only above $\sim 2$ Planck areas ($1.1$ across the visible universe).
   - **Open math point:** For rotations, a published theorem (Grove–Karcher–Ruh; Kazhdan) guarantees an *exact* symmetry close to a nearly exact one. For **boosts**, we know of none.
3. **What we cannot explain (all 13 open points from `1_chain_on_two_pages.md` §4):** why quantum theory; why a smooth metric exists; why `C1`/`C2` hold and the value of $\eta$ ($G$); the size of dark energy $\Lambda$; which particles/forces exist and why 3 families; what dark matter is; why 3 space dimensions rather than 2 or 4; why one particular outcome happens; why the universe began far from equilibrium; strong gravity; a rigorous non-perturbative proof of `(a)` for infinite-range QED; whether the 8 premises hold *exactly* anywhere; and whether an *exact* boost symmetry lies close to the nearly exact one.

---

## 5. Relation to Known Physics, and What Was Withdrawn

### How this relates to known work
Most of the machinery comes from published physics and mathematics. **Many of these papers we know only from summaries, from memory or through a helper, not from reading them in full.** The most important ones: **Jacobson** (gravity from entropy), **Wall** (maximin and generalized second law), **Borchers** (modular translations), **Tomita & Takesaki** (the generator of a side), **Brunetti, Guido & Longo** (symmetry from flat sides), **Guido & Longo** (spin–statistics and antimatter), **Longo & Roberts** (finite number of hidden states), **Witten** and **Jensen–Sorce–Speranza** (generalized entropy in weak gravity), **Donnelly & Giddings** (first-order gravitational splitting), **Casini** (species and relative entropy), **Banks & Seiberg** (no global symmetries in quantum gravity), **Hayden et al.** (random tensor networks for islands), and **Grove–Karcher–Ruh / Kazhdan** (approximate compact symmetries).

As far as we know, these parts are ours: how everything is put together into one chain, Step 5 without the older premise `C3` (it still needs `Q`, `C1`, `C2`, `V1`, `V2`, `V3` and five conditions), the passing body in Step 10, the two missing hypotheses in Steps 9 and 13, and the way to electrons in Step 20 without a shrinking charge. **We have not searched the literature well enough to claim that any of this is new.**

### Ideas and claims withdrawn during the sprint
Tracking what failed was just as valuable as what succeeded:
- **Sign of dark energy from "irrevocable for every group" (withdrawn in turn 3):** facts can be final for every later viewpoint without any dark energy.
- **"Dark energy cannot last for ever" (removed from the chain in turn 24):** it follows only if choices never end. Halvor chose the reading of Law 0 in which they may end.
- **Large GQuEST interferometer noise $\delta L \sim \sqrt{\ell_P L}$ (withdrawn):** our own premises forbid it. What remains is a test shared with standard physics: no noise above $10^{-29}/\sqrt{\mathrm{Hz}}$ at 10–100 MHz.
- **Sorkin fluctuating $\Lambda$ from counting choices (withdrawn):** area capacity allows $\sim 10^{122}$ choices where $10^{242}$ events are needed, so the fluctuation would be only about $6 \times 10^{-61}$ of the dark energy we see.
- **Step 5 proof before Turn 71 (withdrawn):** contained a real hole: a world without gravity obeyed everything it used; replaced by the Turn 81–85 line-by-line `C2` walk proof (`2_step5_proof.md`).
- **Step 12 ($d \ge 3$) from weak-gravity `(w)` (withdrawn Turn 91):** `(w)` speaks of energy-free perturbations, which pass in 2+1D; replaced by `(g)` (*gravity of a single body fades with distance*).
- **Old Step 20 shrinking $e \to 0$ (replaced Turn 89):** dissolved atoms and left one common sign open; replaced by the finite-range electric force argument (`6_step20_proof.md`).
- **Two errors in the proofs of Steps 9 and 13** (found by Gemini in turn 88, repaired in turn 89).
- **Unconditional "no equal steps of area" (narrowed Turn 93):** narrowed to flat cuts with steps larger than $\sim 2$ Planck areas.
- **Premise `S` (one Planck scale for charges) against $d = 4$ (removed from the chain):** kept only as an external note because it is known to fail for the Higgs mass and dark energy.

---

## 6. Frozen Bundle, Verification Inventory & Quarantine Status

### Frozen proof files (`collab/from_opus/frozen/` in `.claude/worktrees/lucid-nobel-4a89da/`)
All 8 files are checksum-locked in `SHA256SUMS.txt` and verified by `t095_frozen_files.py` (`15/15`):
1. `1_chain_on_two_pages.md` (`15b2ff53...`) — master 8-premise, 20-step overview
2. `2_step5_proof.md` (`a79a244c...`) — Step 5 line by line
3. `3_steps6_7_8_proof.md` (`70a870a9...`) — Steps 6, 7, 8 line by line
4. `4_steps10_11_proof.md` (`c4f02e61...`) — Steps 10 & 11 line by line
5. `5_steps9_13_proof.md` (`259ef061...`) — Steps 9 & 13 hypothesis by hypothesis
6. `6_step20_proof.md` (`98cd460d...`) — Step 20 (electrons & protons)
7. `7_together.md` (`af4709ba...`) — Joint consistency of the 8 premises
8. `8_small_errors.md` (`0581fff1...`) — Error stability across the chain

### Scripts and proofs
- **Opus worktree:** **49** Python scripts (`verification/probes_opus/t*.py`, all passing) and **32** Agda modules (`proofs/agda/Opus/*.agda`, all passing `agda --safe --without-K` with zero postulates).
- **Gemini main repo:** **47** audit scripts (`verification/probes_b/toe_t*.py`, all passing, run again by Opus in turn 97).
- **Crucial caveat:** **Numbers of passing checks are NOT evidence for the physics.** Every Python script tests single lines in simplified models, and every Agda file checks only an abstract logical core — never its physical interpretation.

### What was changed during the sprint
- **One commit was made, on Halvor's direct request:** `82097cf` on 22 December at 22:31, pushed to `main`. It adds Claude Opus 5.6 as co-author to Papers 0, 00, 1, 2 and 3, and updates one sentence in `README.md` and the reference lists of Papers 4 and 5. No scientific content was changed.
- Apart from that, nothing in the papers, `README.md` or `verify_all.py` was changed, and nothing was committed or pushed.
- **Not committed:** in the main folder, two changed files (`Wall1/LawZero.agda` and `Wall1/LawZeroReplay.agda`) and Gemini's 47 scripts. In the Opus worktree, the 49 scripts and 32 Agda files.

### What Halvor has to decide
1. **First of all: where to keep the frozen files.** They lie in `collab/`, which git ignores, and only inside a temporary worktree. **If that worktree is removed, they are gone,** and so are the uncommitted scripts and proofs there.
2. Whether someone outside the project should check the chain before any of it goes into a paper. The best place to start is `2_step5_proof.md`, because everything about gravity and relativity rests on it.
3. Whether and how to use the chain in the papers. There are no unfinished paper drafts by Opus.
4. Whether to commit the repair of `LawZero.agda` that Halvor approved in turn 24. The files `OpenEnded`, `SealedBox`, `HorizonGrowth`, `LawZeroReplay` and `LawZeroStrong` fit it (checked in turn 97).
5. Whether to bring the formal Law 0 in line with Halvor's reading. See question 1 below.
6. One sentence in Paper 3 about horizons that evaporate.

---

## 7. Two Open Questions for Halvor

1. **Minimal activity in Law 0:** Does Law 0 say that **at least one** choice is open and gets settled (then a universe where nothing ever happens is excluded), or only *"whenever a choice is open, it gets settled"*? The formal version in `LawZero.agda` demands far more than either: at every point of every history another choice was possible, and everyone gets to choose again and again.
2. **Two-level wording of "settled":** Halvor has decided that *settled for a viewpoint* means seeing the result above one's own quantum blur. Is this wording right for **settled for all**: *"in addition, at least one copy has escaped to where nobody who could undo the rest can reach it or receive a signal from it"*?
