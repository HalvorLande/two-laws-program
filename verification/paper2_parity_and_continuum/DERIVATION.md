# Regime 2 Parity Selection, Exhaustiveness, Gauge Closure & $M_{10}$-to-Manifold Audit

This directory contains six self-contained, reproducible Python verification labs
auditing how Paper~0's Theorem~2 and Paper~1's $M_{10}$ horizon constrain
Regime~2 physics—from kinematics $(3,1) \times \mathbb{C}$ to parity-cone
exhaustiveness, the Standard Model gauge alphabet $S(U(3) \times U(2))$, and the
discrete-$M_{10}$-to-smooth-4D-manifold continuum bridge.

| Lab Script | Machine Receipt | Scope |
|---|---|---|
| `signature_lattice.py` | *(inline stdout)* | Battlefront I: Hadamard Cauchy stability, causal-cone localizability, bound-state sealing ($d=1..5$), Weyl/Hodge/Huygens |
| `algebra_tomography.py` | *(inline stdout)* | Battlefront II: Local tomography $\Delta(N_A, N_B)$, $L_p$ Born exponent & Sorkin $I_3$, Wootters–Zurek & finite-capacity ledger game |
| `parity_tournament.py` | `tournament_results.json` | Battlefront III: Full 35-world tournament & Core-4 leave-one-out ablation |
| `exhaustiveness_audit.py` | `exhaustiveness_results.json` | Fronts A–C: 2nd-order linearity (Ostrogradsky/Gisin), octonionic $H_4(\mathbb{O})$ Jordan breakdown, $\Delta_\beta$ master law, KR/tree posets |
| `gauge_selection_audit.py` | `gauge_selection_results.json` | $\operatorname{Der}(\mathbb{O})=\mathfrak{g}_2 \to \operatorname{Der}(\mathbb{O}; e_1)=\mathfrak{su}(3)$, sedenion zero divisors, perturbative + Witten anomalies, 1-loop SM RG |
| `m10_to_manifold_audit.py` | `m10_to_manifold_results.json` | $\Theta(N^4)$ KR suppression, $O(a^2)$ $M_{10}$ Wilson & Regge curvature convergence, Brightwell–Gregory metric & spectral dimension |
| `critical_point_audit.py` | `critical_point_results.json` | Prescribed-$V^{1/3}$ causal-slice profile/saddle check, pure Einstein–Hilbert FRG ($D=2..6$) + $M_{10}$ gauge power counting, Benincasa–Dowker diagnostic |

---

## Executive Result in One Block

1. **Which candidate survives the finite comparison?** Among 35 combinations,
   the three tests $C_2,C_6,C_7$ suffice to leave just
   \[
   \boxed{(3,1)\text{ Lorentzian spacetime} \;\times\; \mathbb{C}\text{-linear Hilbert space}\;(p = 2).}
   \]
   Paper 2 v1.3.0 corrects the earlier four-test minimality claim. The tests are
   physical inputs. Paper 0's eligibility conditions alone do not supply them.
   The remaining criteria overlap, as the deletion tests in §3 show.
2. **Parity-Cone Exhaustiveness:** Non-linear propagation breaks $C_1$ via Gisin
   superluminal signaling; odd-order PDEs suffer Hadamard blowup; non-degenerate
   even orders $n \ge 4$ suffer Ostrogradsky ghost runaway ($C_2$); non-Jordan
   $L_p$/polytope GPTs fail $C_6$ (Banach–Lamperti); octonionic $H_N(\mathbb{O})$
   breaks the Jordan identity at $N = 4$ (`residual = 0.714`) and fails the
   master surplus law $\Delta_\beta = \frac{\beta(2-\beta)}{4} N_A N_B(N_A-1)(N_B-1)$
   with $\Delta_8(2,2) = -48$.
3. **Internal Gauge Alphabet:** Once Core-4 seals $\mathbb{C}_i$ as the outer
   amplitude ground, the remaining Hurwitz normed division algebras
   ($\mathbb{C}_i \subset \mathbb{H} \subset \mathbb{O}$) survive as internal
   complex-linear carriers preserving $i$: $V_1 = \mathbb{C}_i \to U(1)$,
   $V_2 = \mathbb{H} \cong \mathbb{C}_i^2 \to SU(2)$, and
   $V_3 = \mathbb{C}_i^\perp \cong \mathbb{C}_i^3 \to \operatorname{Aut}(\mathbb{O}; i) = SU(3)$,
   terminating strictly before 16D sedenions (explicit zero-divisor witness) and
   passing perturbative anomaly quantization ($Q_p + Q_e = 0$) plus Witten's
   global $\pi_4(SU(2)) = \mathbb{Z}_2$ anomaly (which rules out even-color rivals
   such as $SU(2)_{\text{color}}$).
4. **Continuum & 4D Critical-Point Bridge (Strictly Audited):** Elementary $M_{10}$
   4-cycle load scales as $\Theta(N^4)$ on **3-layer** Kleitman–Rothschild posets,
   suppressing them relative to $\frac{\ln 2}{4} N^2$ entropy—*however*, 2-layer
   bipartite orders carry the same $2^{N^2/4}$ entropy with **zero** loops (and
   independent tri-team audits further proved that even after suppressing dense
   orders, sparse height-2/3 bipartite orders retain $\Theta(N \ln N)$ entropy
   that overpowers extensive $O(N)$ local Euclidean poset weights). Discrete
   $M_{10}$ holonomies converge at $O(a^2)$ to smooth $F_{\mu\nu}$ (uniquely
   dimensionless in $D = 4$) and Regge/Einstein–Hilbert curvature; pure causal
   order recovers proper time and metric (Brightwell–Gregory / Malament);
   pure Einstein–Hilbert FRG exhibits UV-attractive fixed points across $D = 3..6$
   (including $D = 4$: `g* = 0.7073, lam* = 0.1932` and $D = 6$: `g* = 13.7949, lam* = 0.2592`),
   singling out $D = 4$ only when paired with $N_{\mathrm{Weyl}} > 0$ and
   marginal gauge engineering dimension ($D - 4 = 0$); and the prescribed-$V^{1/3}$
   4D causal-slice mini-superspace action matches $\cos^3(\omega t)$ profile shape
   (`R^2 = 0.99987`, continuum saddle $d_H = 4.000$ by $V^{1/3}$ input).

---

## 1. Battlefront I: Spacetime Signature \((p, q)\) and Dimension \(d\)

Reproducible script: `signature_lattice.py`.

### Attack Vector 1A — Hadamard Cauchy Stability (\(16^3\) slice, 30 steps, \(\Delta t/\Delta x = 0.45\))

| Signature | Unstable Brillouin Modes | \(\max |\lambda|\) | Perturbation Growth | Verdict |
|---|---:|---:|---:|---|
| \((3,1)\) Lorentzian | `0.00%` | `1.000000` | `8.760e-01` | **PASS** |
| \((4,0)\) Euclidean | `100.00%` | `4.191417` | `2.126e+17` | **FAIL** |
| \((2,2)\) Ultrahyperbolic | `20.10%` | `2.391927` | `4.773e+09` | **FAIL** |

### Attack Vector 1B — Causal-Cone Localizability

- **\((3,1)\) Lorentzian:** After 5 discrete steps from a central impulse, max
  amplitude outside the discrete causal cone is `0.0000e+00`.
- **\((4,0)\) Euclidean BVP:** Flipping a single distant boundary node shifts
  every interior site immediately (center shift `2.640e-02`, min interior shift
  `4.114e-04`), requiring a global boundary oracle in violation of Paper~0's
  Localizability Requirement.

### Attack Vector 2A — Bound-State Sealing in \(d\) Spatial Dimensions

- **\(d = 1, 2\):** The harmonic Green's potentials \(V_1(r) = +|r|\) and
  \(V_2(r) = +\ln r\) do not decay to zero at infinity, preventing isolated
  finite-ionization bound interfaces.
- **\(d = 3\):** Classical circular orbit stays strictly bound under
  \(\delta v_r = \pm 0.05\) (`[0.95, 1.05]`); quantum radial \(s\)-wave ground
  state converges smoothly as UV cutoff shrinks
  (\(r_{\min} = 0.10 \to 0.02 \to 0.005\):
  \(E_0 = -0.3875 \to -0.4669 \to -0.4906 \to -0.500\)).
- **\(d = 4\):** Classical inward kick collapses to \(r \to 0\) (\(U'' = 0\));
  quantum ground state falls to the center
  (\(E_0 = -0.2045 \to -5.1132 \to -81.8135 \propto -1/r_{\min}^2\)).
- **\(d = 5\):** Classical inward collapse / outward escape (\(U'' = -3\));
  quantum ground state blows up catastrophically
  (\(E_0 = -49.85 \to -34{,}427.6 \to -3.82 \times 10^6 \propto -1/r_{\min}^3\)).

### Attack Vectors 2B & 2C — Overdetermined Corroborators

- **\(M_{10}\) Vacuum Weyl Curvature & 2-Form Hodge Closure:** In \((1,1)\) and
  \((2,1)\), \(N_{\mathrm{Weyl}} = 0\) and gravitational polarizations
  \(D(D-3)/2 = 0\). Only \(D = 4\) (\((3,1)\)) closes the Hodge star on
  curvature 2-forms (\(\star: \Omega^2 \to \Omega^2\)).
- **Huygens Sharp-Record Clarity:** Retarded emission impulses leave persistent
  smearing wakes in \((1,1)\) (`wake/front = 1.000`), \((2,1)\) (`0.300`), and
  \((4,1)\) (`0.086`), whereas \((3,1)\) transmits a crisp Huygens null shell
  (`0.0000%` wake energy, `wake/front = 0.004`).

---

## 2. Battlefront II: Open-Cone Amplitude Algebra & Finite-Capacity Ledger

Reproducible script: `algebra_tomography.py`.

### Attack Vector 3A — Constructive Primeness (\(P_H\)) & Local Horizon Tomography

Let \(K(N)\) be the real dimension of the normalized state space on \(N\)
outcomes and \(K_{\mathrm{loc}}(N_A, N_B) = (K(N_A)+1)(K(N_B)+1) - 1\) the
local-tomography dimension. The compositional surplus
\(\Delta(N_A, N_B) = K(N_A N_B) - K_{\mathrm{loc}}(N_A, N_B)\) evaluates
symbolically to:

| Algebra | \(K(2)\) | \(K(4)\) | \(\Delta(N_A, N_B)\) | Matrix Rank (\(2\times 2\)) | Pure-State Group | Verdict |
|---|---:|---:|---|---|---|
| Classical | 1 | 3 | \(0\) | \(4/4\) | Discrete \(S_N\) | **FAIL** (\(C_6\)) |
| Real QM (\(\mathbb{R}\)) | 2 | 9 | \(+\frac{1}{4}N_A N_B(N_A-1)(N_B-1)\) | **\(9/10\)** | Continuous \(SO(N)\) | **FAIL** (\(C_7\)) |
| **Complex QM (\(\mathbb{C}\))** | **3** | **15** | **\(0\) (identically)** | **\(16/16\)** | **Continuous \(SU(N)\)** | **PASS** |
| Quaternionic (\(\mathbb{H}\)) | 5 | 27 | \(-2 N_A N_B(N_A-1)(N_B-1)\) | Overconstrained (\(-8\)) | Continuous \(Sp(N)\) | **FAIL** (\(C_7\)) |

Explicit hidden global state in Real QM: \(\delta\rho = \frac{1}{4}(Y \otimes Y)\)
is strictly real and symmetric yet satisfies
\(\operatorname{Tr}\bigl[(O_A \otimes O_B)\,\delta\rho\bigr] = 0\) for all
local real symmetric observables \(O_A, O_B \in \mathrm{Sym}_2(\mathbb{R})\).

### Attack Vector 3B — Born Exponent \(p\) Audit

Across \(p \in \{1.0, 1.5, 2.0, 3.0, 4.0, 6.0\}\), **only \(p = 2\)** preserves
total probability under continuous \(U(N)\) rotations (`1.33e-15` violation vs.
`0.14–1.93` for \(p \neq 2\)) while simultaneously supporting 2-slit
interference (`|I_2| = 0.991`) with identically vanishing Sorkin 3-slit
interference (`|I_3| = 1.33e-15` vs. `0.34–120.2` for \(p \neq 2\)).

### Attack Vector 4 — No-Cloning & Finite-Capacity Public-Ledger Game

- **4A (Theorem):** Once AV3 selects \(\mathbb{C}\)-unitarity (\(p = 2\)),
  Wootters–Zurek no-cloning is automatic, capping universal \(1\to 2\) cloning
  fidelity at \(F_{\mathrm{opt}}(N) = \frac{N+3}{2(N+1)}\) (`0.833` at \(N=2\),
  `0.501` at \(N=1024\)).
- **4B (Corroborating Ledger Game at \(K_{\mathrm{cap}} = 8\) bits):** Using
  \(C_2(K) = K - \log_2(1 + 2^{K - K_{\mathrm{cap}}})\) from
  `public_ledger_capacity/DERIVATION.md`, \(64\times\) copy-flooding collapses
  the decoding rank bound from `1.000` to `0.0625`, while Grover amplitude
  amplification inside uncommitted \(A(H)\) locates 1 coherent target among
  \(M = 4096\) candidates using `50` unitary steps and **1 irreversible public
  seal** (\(P_{\mathrm{succ}} = 0.999945\)) vs. `2048.5` classical sealed
  trials.

---

## 3. Battlefront III: 35-World Tournament & Core-4 Ablation

Reproducible script: `parity_tournament.py` (receipt: `tournament_results.json`).

- **Full 8-criteria tournament:** Exactly **1 of 35 worlds** passes all 8
  criteria: **`(3,1) x Complex (C, p=2)`**. Closest runners-up are
  `(3,1) x Real (R)` (7/8, fails \(C_7\)) and `(3,1) x Quaternionic (H)`
  (7/8, fails \(C_7\)).
- **Four-test comparison.** Dropping $C_3,C_4,C_5,C_8$ still leaves the same
  unique survivor. The receipt's historical key `minimal_core_4` identifies this
  comparison. The name overstates what it proves.
- **Deleting one of the four.** Dropping $C_1$ admits no additional world
  because $C_2$ already requires one time direction. Dropping $C_2$ adds
  four other single-time geometries with complex amplitudes. Dropping $C_6$
  adds the classical model. Dropping $C_7$ adds the real and quaternionic models.
- **Deleting one of the sufficient three.** With $C_1$ absent, dropping $C_2$
  now adds all six alternative geometries with complex amplitudes. Deleting
  $C_6$ or $C_7$ from the triple has the same effect as above. Thus the triple
  is minimal under deletion in this table.
- **Deleting one of all eight.** Only removing $C_7$ adds any survivors.
  These counts use the stored per-world scores, with no change to the simulations.

---

## 4. Parity-Cone Exhaustiveness Audit

Reproducible script: `exhaustiveness_audit.py` (receipt: `exhaustiveness_results.json`).

### Front A — Why Second-Order Linear PDEs?
- **Non-linearity (`A4`, Gisin signaling):** Under a mild norm-preserving
  non-linear evolution $\dot\psi = -i\epsilon|\psi|^2\psi$, two distinct convex
  decompositions of the exact same mixed state $\rho = \tfrac{1}{2}I$
  (`initial diff = 0.00`) diverge to trace distance `0.2076 > 0`, enabling
  instantaneous superluminal signaling across spacelike-separated horizons
  (violating $C_1$ and Law~1).
- **1st-order in time (`A1`):** Parabolic/Schrödinger kernels leak outside the
  light cone (`G(r=10ct, t=0.01) = 17.48 > 0`, failing $C_1$); 1st-order scalar
  advection breaks isotropy; isotropic 1st-order spinor/form systems (Dirac,
  Maxwell) square to 2nd-order wave equations.
- **Odd orders ($n=3$, `A2`):** $\partial_t^3\phi = \partial_x^3\phi$ has
  complex roots $\operatorname{Im}(\omega) = \pm\frac{\sqrt{3}}{2}k$, blowing up
  by `3.33e+07` at $k=10, t=2$ (Hadamard ill-posed).
- **Higher even orders ($n \ge 4$, `A3`, Ostrogradsky instability):** Under the
  exact same bounded-below potential $V = \frac{\lambda}{4}(x_1+x_2)^4$, order
  $n=2$ stays bounded forever (`max |y| = 1.1914` to $T=24$), whereas order
  $n=4$ (Pais–Uhlenbeck) conserves $H_{\mathrm{tot}} = 0.2873$ while the
  positive-energy mode explodes to `E_+ = 2.41e+05` (runaway blowup at
  `t = 12.388`, violating $C_2$).

### Front B — Why Associative Division/Jordan Algebras (Excluding Octonions & Non-Jordan GPTs)?
- **Octonionic Jordan Breakdown (`B1`):** Exact Fano-plane 8D octonions
  (`norm err = 8.88e-16`, `alternativity = 2.70e-15`, `non-assoc = 16.84`) pass
  the Jordan identity on $H_2(\mathbb{O})$ (`3.41e-16`) and $H_3(\mathbb{O})$
  (`3.90e-16`), but **fail catastrophically at $H_4(\mathbb{O})$ (`residual = 0.714`)**—meaning
  even two binary octonionic horizons ($2 \times 2 = 4$) cannot compose.
- **Master Compositional Surplus Law (`B2`, SymPy exact):**
  \[
  \Delta_\beta(N_A, N_B) \;=\; \frac{\beta(2 - \beta)}{4}\, N_A N_B (N_A - 1)(N_B - 1),
  \]
  yielding $\Delta(2,2) = 0, +1, 0, -8, -48$ for $\beta = 0, 1, 2, 4, 8$
  (Classical, $\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}$).
- **Non-Jordan GPTs (`B3`, Banach–Lamperti):** Rotating unit $L_p$ spheres by
  $\theta = 0.05$ preserves $L_2$ to `2.22e-16` but violates $L_p$ ($p \neq 2$)
  by `1.14e-2`–`4.87e-2` (finite signed-permutation group only, failing $C_6$).
  Combined with Barnum–Müller–Ududec (2014) and Jordan–von Neumann–Wigner (1934),
  scalable GPTs reduce to associative matrix algebras, where $\Delta_\beta = 0$
  uniquely isolates $\mathbb{C}$.

### Front C — Non-Metric Discrete Causal Sets (`C1`, $N = 200 \to 500$)
- **Kleitman–Rothschild 3-layer poset:** Proper-time depth freezes at `3 -> 3`
  while average link degree explodes linearly (`25.25 -> 62.43`, failing $C_1$).
- **Branching Causal Tree:** True spacelike-incomparable reconverging $M_{10}$
  loops = **`0`** strictly (failing $M_{10}$).
- **Minkowski $(3,1)$ sprinkling:** Growing proper-time chain (`7 -> 9`), sparse
  overlapping $M_{10}$ loops (`591 -> 4,921`), Myrheim–Meyer dimension
  `3.91 -> 4.02` ($\approx 4.0$), recovering the full Lorentzian metric via
  Malament (1977).

---

## 5. Gauge-Group & Coupling Selection Audit

Reproducible script: `gauge_selection_audit.py` (receipt: `gauge_selection_results.json`).

- **Internal Division-Algebra Carriers Over Sealed $\mathbb{C}_i$ (`G1`):**
  Once Core-4 seals $i = e_1$ as the outer complex phase, the Hurwitz tower
  $\mathbb{C}_i \subset \mathbb{H} \subset \mathbb{O}$ acts on complex
  carriers $V_1 = \mathbb{C}_i$, $V_2 = \mathbb{H} \cong \mathbb{C}_i^2$, and
  $V_3 = \mathbb{C}_i^\perp \cong \mathbb{C}_i^3$:
  - Exact SVD nullspace confirms $\dim \operatorname{Der}(\mathbb{O}) = 14$ ($\mathfrak{g}_2$).
  - Holding sealed $e_1$ fixed collapses it to $\dim \operatorname{Der}(\mathbb{O}; e_1) = 8$,
    acting on $V_3 = \mathbb{C}^3$ with $\|[D, J]\| = 2.94\times 10^{-15}$,
    $\|C + C^\dagger\| = 1.03\times 10^{-15}$, $|\operatorname{Tr}_{\mathbb{C}}(C)| = 4.63\times 10^{-16}$,
    and 8-fold degenerate Killing eigenvalues `[-6.0, -6.0]` — **exact compact simple $\mathfrak{su}(3)$**.
  - **Sedenion termination (`G1c`):** Explicit 16D Cayley–Dickson zero-divisor
    witness $(e_1 + e_{10})(e_4 - e_{15}) = 0$ (`0.00e+00`) confirms no
    invertible 4th division-algebra carrier exists.
  - **Faithful quotient & $SU(5)$ split (`G1d`):** The $\mathbb{Z}_6$ kernel
    acts trivially on all 6 SM multiplets (`True`), yielding
    $S(U(3) \times U(2)) \subset SU(5)$ (`12` block-preserving generators vs.
    `12` unforced off-block $X, Y$ generators excluded by $P_H$ unless
    quark–lepton mixing is activated).
- **Constitutive Quantum Coherence (`G2`):**
  - SymPy exact solve of all 4 SM chiral anomaly equations on the 5 minimal
    multiplets yields **uniquely** (up to $u^c \leftrightarrow d^c$)
    $(Y_Q, Y_{u^c}, Y_{d^c}, Y_L, Y_{e^c}) = (\frac{1}{6}, -\frac{2}{3}, +\frac{1}{3}, -\frac{1}{2}, +1)$,
    forcing exact proton–electron neutrality $Q_p + Q_e = 0$. Adding $\nu_R^c$
    simultaneously opens the 1-parameter $Y + \alpha(B-L)$ family (`residuals = [0,0,0,0]`).
  - **Witten global $SU(2)$ anomaly ($\pi_4(SU(2)) = \mathbb{Z}_2$):** Requires
    even doublet count $N_c + 1 \equiv 0 \pmod 2$, ruling out $SU(2)_{\text{color}}$
    (`3` doublets) and $SU(4)_{\text{color}}$ (`5` doublets); $SU(3)$ is the
    minimal non-trivial odd color group (`4` doublets).
- **1-Loop SM RG & Constants (`G4`):**
  - $b_1 = \frac{41}{10}, b_2 = -\frac{19}{6}, b_3 = -7$; CP-phase floor
    ($\frac{1}{2}(N-1)(N-2) \ge 1$) + QCD asymptotic freedom ($b_3 < 0$) bracket
    generations to $3 \le N_{\mathrm{gen}} \le 8$.
  - Pure-SM pairwise crossings miss single-point unification by ~3.5 orders of
    magnitude (`1.03e13`, `2.43e14`, `9.71e16` GeV — consistent with unforced
    $SU(5)$), while remaining perturbative and positive at $M_{\mathrm{Pl}}$
    ($\alpha_{1,2,3}^{-1} = 33.29, 49.46, 52.41$).
  - Charged-lepton Koide ratio $Q = 0.666661$ (angle $44.9997^\circ$): noted as
    an intriguing geometric relation, **not** derived from the Two Laws.

---

## 6. Discrete-to-Continuum, $M_{10}$-to-Manifold & 4D Critical-Point Audit

Reproducible scripts: `m10_to_manifold_audit.py` (`m10_to_manifold_results.json`)
and `critical_point_audit.py` (`critical_point_results.json`).

### Sub-Bridge 1 — KR Suppression, Two-Layer Loophole & Unfoliated Obstruction (`m10_to_manifold_audit.py` `[1A–1B]` + Independent Audits)
- On **3-layer** KR posets ($N = 24 \to 48 \to 96$), combinatorial entropy grows
  as $S_{\mathrm{KR}} = \frac{\ln 2}{4} N^2$ (`99.8 -> 399.3 -> 1,597`), whereas
  elementary $M_{10}$ 4-cycle load explodes as $\Theta(N^4)$
  (`114 -> 2,253 -> 41,621`, reaching `26.1x S_KR` by $N = 96$). Any positive
  per-loop $M_{10}$ burden $\epsilon > 0$ suppresses **3-layer** KR orders as
  $N \to \infty$.
- **Critical loophole & obstruction (independently verified by three parallel audits):**
  - *Two-layer orders:* Height-2 bipartite orders have the exact same $2^{N^2/4}$
    combinatorial count and **strictly zero** causal-diamond loops, so a per-loop
    cost alone shifts the entropic sea to 2-layer orders rather than removing it.
  - *Sampler-bias correction:* The old `[1B]` `R = 0.910` "ladder" came from the
    upper-triangular edge-flip sampler's $2^{r-h}$ multiplicity bias (giving
    $R \approx 0.916$ even at zero action); under a label-neutral poset measure
    the same energy yields $R \approx 0.626$.
  - *Sparse-bipartite $\Theta(N \ln N)$ no-go:* Even after suppressing dense
    orders via link/degree penalties, sparse height-2/3 bipartite orders retain
    super-extensive $\Theta(N \ln N)$ (or $\Theta(N(\ln N)^2)$) entropy—surviving
    both soft and hard degree caps—which overpowers extensive $O(N)$ local
    Euclidean poset functionals and suppresses generic flat Minkowski orders.
    Moreover, any fixed microscopic link cap $\kappa$ excludes full Lorentz-invariant
    Poisson sprinklings in $D \ge 2$ (expected degree $5.78 > 3$ at $N=200$ in 4D).

### Sub-Bridges 2 & 3 — Curvature Convergence & Metric Recovery (`[2–4]`)
- **Non-abelian $SU(2)$ $M_{10}$ plaquette holonomy (`[2A–2B]`):** Gauge-invariant
  Wilson density $\frac{2}{a^4}\operatorname{Re}\operatorname{Tr}(I - W)$
  converges to $\operatorname{Tr}(-F_{\mu\nu}^2)$ at exact **$O(a^2)$**
  (`5.11e-2 -> 2.09e-4` over $a = 0.4 \to 0.025$), and plaquette action scaling
  $a^{4-D}$ is marginally dimensionless **exclusively in $D = 4$**.
- **Regge deficit angles on curved $S^2$ (`[3]`):** Discrete Gauss–Bonnet
  $\sum \epsilon_v = 4\pi$ holds to `3.6e-15`–`3.2e-14` across 4 subdivisions
  (`V = 12 -> 642`), with $K_{\mathrm{Regge}} \to 1.0048$ and exact **$O(a^2)$**
  area convergence (`order 1.98`).
- **Coordinate-free metric recovery (`[4A–4B]`):** Stripping all coordinates,
  longest discrete chains recover Minkowski proper time at `r = 0.9605` ($R^2 = 0.9225$)
  in $(1,1)$ ($N=300$) and `r = 0.7454` in $(3,1)$ ($N=400$); graph-Laplacian
  spectral dimension hits a smooth `d_S -> 3.087` plateau on a 3D complex vs.
  spiking and crashing to `0.000` on a KR poset.

### Sub-Bridge 4 — Pure Einstein–Hilbert FRG, Mini-Superspace Check & Reflection Positivity (`critical_point_audit.py`)
- **Pure Einstein–Hilbert FRG across $D = 2..6$ + Gauge Power Counting (`Module 2`):**
  Exact Litim-regulator pure Einstein–Hilbert beta functions (no coupled
  gravity–SM gauge backreaction solved here) find UV-attractive non-Gaussian
  fixed points for **every $D \ge 3$ tested**, including:
  - $D = 3$: `g* = 0.1989, lam* = 0.0629`, $\theta = 1.148 \pm 0.827i$
  - $D = 4$: **`g* = 0.7073, lam* = 0.1932`, $\theta = 1.475 \pm 3.043i$**
  - $D = 5$: `g* = 2.8526, lam* = 0.2374`, $\theta = 2.687 \pm 5.154i$
  - $D = 6$: `g* = 13.7949, lam* = 0.2592`, $\theta = 4.332 \pm 7.142i$
  Fixed-point existence itself does **not** select $D = 4$; rather, $D = 4$ is
  singled out when an UV-attractive Einstein–Hilbert fixed point is paired with
  propagating vacuum Weyl curvature ($N_{\mathrm{Weyl}} > 0$) and marginal
  Yang–Mills engineering dimension ($[g_{\mathrm{YM}}^2] = L^{D-4} = L^0$).
  Independent higher-order $f(R)$ audits confirm 3 relevant directions on the
  selected pure-gravity branch through $R^{12}$–$R^{26}$, but also document
  nearby roots with 4–5 relevant directions, SM regulator-path sensitivity, and
  an exact negative massive residue (`-1/Z`) in local 4-derivative spin-2
  propagators (failing Källén–Lehmann spectral positivity).
- **Prescribed-$V^{1/3}$ 4D Causal-Slice Mini-Superspace Check (`Module 1`):**
  - The continuum scaling $d_H = 4$ is built into the prescribed 3D spatial
    curvature exponent $V_t^{1/3}$ (verified on converged exact-gradient `L-BFGS-B`
    continuum saddle across $N_4 = 10^3 \to 6.4\times 10^4$: $\sigma_t / N_4^{1/4}
    = 0.662 \to 0.635$, $d_H = 4.147$; over $N_4 = 1.6\times 10^4 \to 1.024\times 10^6$
    it moves to $d_H = 4.088$, with no proof that the lowest local minimum found
    is global).
  - Finite-volume MC profiles ($N_4 = 800 \to 6400$) fit the $\cos^3(\omega t)$
    profile shape to `R^2 = 0.99962`–`0.99987` (without comparison against rival
    shapes), while the finite-$N_4$ width exponent (`0.1325`, $d_H^{\mathrm{eff}} = 7.545$)
    reflects finite-stalk/incomplete-thermalization drift at `N4 = 6400`, and the
    $N_4 = 160, 320$ susceptibility bump (`0.705 -> 0.528`) is a finite-sweep
    relaxation crossover rather than a resolved critical peak.
  - Independent reflection-positivity audits prove exact **2-step** reflected-slab
    positivity under adjoint gluing, exact **1-step** positivity in 1+1D CDT and
    symmetric Wilson/Laplace–Schur kernels, **and** exact 1-step counterexamples
    for non-symmetric $SU(2)$ dressings and 2+1D CDT at small fugacity ($x \le 10^{-13}$).
- **Benincasa–Dowker warning (`Module 3`):** Naive Euclidean $S_{\mathrm{BD}}^{(4)}/N$
  is strongly negative on 3-layer KR posets (`-29.05` vs. `+1.80` on 4D Minkowski).

---

## 7. Honest Epistemic Audit: Derived, Bridge Definitions, and Remaining Open Lemmas

### Derived / Machine-Verified
- Unique Core-4 isolation of $(3,1) \times \mathbb{C}$ ($p=2$) across 35 worlds,
  with Weyl, Hodge, Huygens, Sorkin $I_3 = 0$, and no-cloning as overdetermined bonuses.
- Parity-cone exhaustiveness against non-linear evolution (Gisin), non-2nd-order
  PDEs (Hadamard/Ostrogradsky), non-Jordan $L_p$ GPTs (Banach–Lamperti),
  octonionic composites ($H_4(\mathbb{O})$ failure & $\Delta_8 = -48$), and
  3-layer KR / tree posets.
- Exact $\operatorname{Der}(\mathbb{O}; e_1) = \mathfrak{su}(3)$ stabilizer,
  sedenion zero-divisor termination, perturbative anomaly charge quantization
  ($Q_p + Q_e = 0$), and Witten global $SU(2)$ anomaly excluding even $N_c$.
- Exact $\Theta(N^4)$ suppression of **3-layer** KR posets (with 2-layer $2^{N^2/4}$
  and sparse $\Theta(N \ln N)$ bipartite obstructions proved), $O(a^2)$ $M_{10}$
  Wilson & Regge curvature convergence, coordinate-free Brightwell–Gregory and
  spectral-dimension recovery, pure Einstein–Hilbert FRG fixed points across
  $D = 3..6$ paired with $N_{\mathrm{Weyl}} > 0$ and $D - 4 = 0$ marginality,
  and prescribed-$V^{1/3}$ causal-slice saddle/profile consistency.

### Explicit Bridge Definitions (Not Forced by Regime 1 Alone)
1. Linking Theorem~2's *Localizability* to Cauchy well-posedness / global causal foliation.
2. Linking *Sealing* to isolated UV-bounded states of the harmonic Green's potential $V_d(r)$.
3. Linking *Constructive Primeness $P_H$* to zero-surplus local horizon tomography ($\Delta = 0$) plus continuous pure-state reversibility.
4. Linking internal $M_{10}$ fibers over sealed $\mathbb{C}_i$ to the Hurwitz division-algebra carrier actions (*Carrier-Bearing Activation Lemma*).

### Narrowed Residual Open Gaps (All Three Lemmas Open)
1. **Non-Perturbative 4D Critical-Point Existence (Three Open Lemmas):**
   - *Lemma A (Truncation-Free FRG Persistence & Unitarity):* Proving without
     truncation that an interacting 4D gravity–SM fixed point persists with a
     scheme-independent finite relevant surface and a positive Lorentzian
     physical spectral function (overcoming the local 4-derivative spin-2 ghost
     pole).
   - *Lemma B (Full 4D Simplicial Continuum Limit):* Proving analytically as
     $N_4 \to \infty$ that the unconstrained sum over fluctuating 3+1D causal
     triangulations hits a second-order critical line converging to a smooth
     $C^2$ Lorentzian manifold with continuum reflection positivity (noting
     1-step positivity fails in 2+1D CDT at small fugacity $x \le 10^{-13}$,
     while 2-step adjoint slab positivity holds).
   - *Lemma C (Unfoliated Pre-Geometric Emergence):* Overcoming the proved
     two-layer $2^{N^2/4}$ loophole and sparse-bipartite $\Theta(N \ln N)$
     entropy obstruction against local Euclidean poset functionals (requiring
     either simplicial manifold topology reducing entropy to $\Theta(N)$ or
     complex Lorentzian phase interference $e^{iS}$), without using a fixed
     microscopic link cap that excludes Poisson sprinklings.
2. **Standard Model Activation, Multiplicity & the 19 Numerical Constants:**
   - Proving from $M_{10}$ alone why $\mathbb{H}$ and $\mathbb{O}$ internal
     carriers must activate; deriving exactly $1$ Higgs doublet and $3$ families
     (public irredundancy); and deriving the 19 numerical values (with 4D FRG
     gravity-induced $U(1)$ anti-screening noted only as an open upper-bound
     mechanism, not a numerical prediction).
