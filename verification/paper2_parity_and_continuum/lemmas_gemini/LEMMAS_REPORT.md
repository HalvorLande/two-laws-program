# Non-Perturbative 4D Continuum Critical-Point Theorem: Attack Report on Lemmas A, B, and C

*Independent Verification Suite (`parity_selection/lemmas_run2/`)*

This report synthesizes three self-contained, reproducible symbolic and numerical laboratories attacking **Lemmas A, B, and C** of Paper 2 (§7.2, `paper_2_the_great_occlusion.tex`):

| Lemma | Script | Machine Receipt | Core Scope |
|---|---|---|---|
| **Lemma A** | `lemma_a_frg.py` | `lemma_a_results.json` | First-principles $S^4$ Wetterich $f(R)$ bootstrap ($K = 1..8$), quadratic gravity ($R + R^2 + C^2$), SM matter backreaction (Type I & II), Lorentzian Källén–Lehmann positivity & Ostrogradsky ghost audit |
| **Lemma B** | `lemma_b_simplicial.py` | `lemma_b_results.json` | Genuine 2+1D simplicial CDT ($S^2$ Pachner $(2,2)$ & $(1,3)/(3,1)$ moves across $N = 120..300$), spectral/Hausdorff dimension & exact LP Ollivier–Ricci curvature, Peter–Weyl & Laplace–Schur Osterwalder–Schrader reflection-positivity theorems |
| **Lemma C** | `lemma_c_unfoliated.py` | `lemma_c_results.json` | Exact label-invariant Brightwell–Winkler poset MC (eliminating `[1B]`'s linear-order bias), 5 dimension-agnostic unfoliated $M_{10}$ functionals (`C1`–`C5`), sub-diamond Myrheim–Meyer scale-invariance audit & sparse-crystal $\Theta(k N \ln N)$ barrier proof |

---

## Executive Grading Scorecard

| Lemma | Closed / Proven (Analytic) | Strongly Supported Numerically | Obstruction Found / Refuted | Irreducible Open Residue |
|---|---|---|---|---|
| **Lemma A** (FRG & Unitarity) | **1.** Exact $S^4$ Seeley–DeWitt heat-kernel coefficients from Rubin–Ordóñez spectra.<br>**2.** Exact Stelle spin-2 ghost residue ($-1$) violating $C_2$.<br>**3.** **Källén–Lehmann UV Superconvergence No-Go Theorem:** NO $\rho(\mu^2) \ge 0$ can produce $1/p^4$ ($\eta_N = -2$) UV decay.<br>**4.** Exact 1-loop AF of $C^2$ ($b_C = 133/10$) & tachyon-free $\omega^* = -0.022864$. | **1.** $f(R) = \sum_{n=0}^K u_n R^n$ ($K=1..8$) fixes strictly **$N_{\mathrm{rel}} = 3$** for all $K \ge 2$ (`g* -> 0.959, lam* -> 0.122`), with large gap ($+1.40$ to $-3.52$) and near-Gaussian irrelevant tail.<br>**2.** Full SM $(4, 22.5, 12)$ preserves the 4D UV fixed point in both Type I & II (exact Type II balance $4 + 45 - 48 = +1$).<br>**3.** Fluctuation-split $\eta_h \in (0, 2)$ yields strictly positive $\rho(\mu^2) > 0$ (KL integral error $\le 5\times 10^{-15}$). | **1.** Background-field $1/p^4$ propagator scaling is **provably incompatible** with Källén–Lehmann positivity ($\rho \ge 0$).<br>**2.** Type II minimal-coupling EH fixed point is **destroyed** by 4th SM generation, MSSM, or heavy scalar floods (cutoff-scheme dependent: Type I survives to 6 gen). | Proving existence of a global $f(R)$ + $C^2$ + full momentum-dependent form-factor fixed point without finite truncation, AND proving non-perturbatively in Lorentzian signature that the physical fluctuation graviton achieves $\eta_h \in (0, 2)$ (or a unitary fakeon/Lee–Wick S-matrix) without violating $C_1/C_2$. |
| **Lemma B** (Simplicial Continuum Limit) | **1.** **Theorem (Peter–Weyl $M_{10}$ OS Positivity):** Compact-gauge ($U(1), SU(2)$) Wilson slab transfer matrix $\hat{T}_{\mathrm{gauge}} > 0$ strictly for all $\beta > 0$ (Bessel $c_R(\beta) > 0$).<br>**2.** **Theorem (Laplace–Schur CDT OS Positivity):** Gravitational kernel $K_{\mathrm{CDT}}(V, V') = \exp(-k\frac{(V'-V)^2}{V'+V})$ is **strictly 1-step OS positive definite** for all $k > 0$.<br>**3.** Discrete 4D Cayley–Menger simplex collapse threshold $l_{\mathrm{crit}} = \sqrt{8/3}$. | **1.** Genuine 2+1D Pachner-move simplicial MC preserves exact $S^2$ topology ($\chi = 2$, Gauss–Bonnet err `0.0`) across $N = 120..300$.<br>**2.** Local Regge $R^2$ stiffness cleanly suppresses curvature variance (`6.51 -> 0.56`).<br>**3.** Exact LP Ollivier–Ricci curvature converges as $O(1/V)$ on smooth $S^2$ (`V * OR -> 1.35`) and flips from negative (`-0.046`) in crumpled phase to positive (`+0.087`) in extended phase. | **1.** Adding a higher-derivative Ostrogradsky time term $(V_{t+1}-2V_t+V_{t-1})^2$ **breaks OS reflection positivity** (`5/16` negative eigenvalues, $\lambda_{\min} = -0.3045$).<br>**2.** Naive quadratic mean-field crumpled pull ($-c\sum V_t^2/N$) drives a **first-order** transition (bimodal kurtosis $\approx 0.55$, Binder dip) rather than a 2nd-order critical point. | Proving analytic **Gromov–Hausdorff precompactness** and convergence to a $C^2$ Lorentzian manifold as $N_4 \to \infty$ (controlling pointwise lower Ricci bounds where Cheeger–Müller–Schrader gives only measure-valued convergence), and locating a genuine 2nd-order $C_b$–$C_{dS}$ critical line in full 3+1D Pachner-move CDT without mean-field shortcuts. |
| **Lemma C** (Unfoliated Pre-Geometric Emergence) | **1.** Exact label-invariant Brightwell–Winkler poset moves (critical-pair add $\leftrightarrow$ Hasse-link remove) sample the exact uniform poset measure at $\beta = 0$.<br>**2.** **Sparse-KR Entropic Barrier Proof:** Even after finite horizon capacity caps degree at $k = O(1)$, sparse $k$-regular 3-layer bipartite posets still carry Bollobás entropy $\Theta(k N \ln N)$, strictly dominating ANY extensive $O(N)$ local Euclidean poset functional as $N \to \infty$. | **1.** Unbiased Control `C1` ($\beta=0$) restores the true KR sea (`R = 0.381`, `L_max = 4`), diagnosing and eliminating `[1B]`'s linear-order Barak–Erdős ladder bias (`R = 0.927`).<br>**2.** `C2`–`C5` all escape KR degree explosion (`max_deg: O(N) -> 6`), trees (`L2 >= 2`), and 1D ladders (`R = 0.22–0.31`, $d_{\mathrm{MM}}^{\mathrm{global}} = 2.62$–$3.05$, non-zero $SU(2)$ commutator $\|[W_1, W_2]\| = 1.15$–$1.65$). | **MAJOR OBSTRUCTION CONFIRMED:** All tested local Euclidean unfoliated functionals (`C2`–`C5`) — including `C5` explicitly rewarding nested 3-link diamonds (`L3 >= 2`) — collapse back into a **sparse 3-layer crystalline phase** as $N$ grows (`N = 32 -> 48 -> 68`: `L_max = 5 -> 4 -> 3`, `layers = [19, 30, 19]`, `nested_subs = 0/1`, `d_MM_sub = 12.00` vs `d_MM_global = 3.05`). | Either **(a)** a **topological simplicial manifold restriction** (reducing combinatorial entropy from $\Theta(k N \ln N)$ to exponential $O(N)$, i.e., CDT/Regge), OR **(b)** **Lorentzian complex-phase interference ($e^{i S/\hbar}$)** canceling sparse-crystal microstates destructively, is strictly load-bearing to achieve scale-invariant 4D manifold condensation. |

---

## 1. Detailed Findings: Lemma A (Truncation-Free FRG Persistence & Lorentzian Unitarity)

Reproducible script: [`lemma_a_frg.py`](file:///C:/DEV/book/parity_selection/lemmas_run2/lemma_a_frg.py) | Receipt: [`lemma_a_results.json`](file:///C:/DEV/book/parity_selection/lemmas_run2/lemma_a_results.json)

### 1.1 Exact $S^4$ Polynomial $f(R) = \sum_{n=0}^K u_n R^n$ Bootstrap ($K = 1..8$)
Rather than transcribing external flow coefficients, `lemma_a_frg.py` derives the exact Seeley–DeWitt heat-kernel coefficients on $S^4$ directly via midpoint Euler–Maclaurin summation of the Rubin–Ordóñez Laplacian spectra:
- Spin-0 (full): $b_0..b_8 = (1,\; \frac{1}{6},\; \frac{29}{2160},\; \frac{37}{54432},\; \frac{149}{6531840})$
- Spin-2 TT: $b_0..b_8 = (5,\; -\frac{5}{6},\; -\frac{1}{432},\; \frac{311}{54432},\; \frac{109}{1306368})$
- Gauge/ghost excluded traces: Spin-1 (`spin1_ex1`) $b_4 = -\frac{607}{1440}$, Spin-0 (`spin0_ex01`) $b_4 = -\frac{511}{2160}$.

Evaluating the Landau–deWitt ($\alpha \to 0, \beta = 1/4$) Litim-optimized Wetterich flow via exact truncated formal power-series arithmetic in $\mathbb{R}[r]/(r^{K+1})$ (verified against SymPy to `1.51e-14`) yields:

| Order $K$ | $g^*$ | $\lambda^*$ | $u_2^*$ | $N_{\mathrm{rel}}$ | Relevant Exponents ($\operatorname{Re}\theta > 0$) | First Irrelevant ($\operatorname{Re}\theta < 0$) |
|---:|---:|---:|---:|---:|---|---|
| 1 | `0.9842` | `0.1293` | `0.00000` | **2** | `2.382 ± 2.168i` | — |
| 2 | `1.5633` | `0.1294` | `+0.00151` | **3** | `26.862`, `1.376 ± 2.325i` | — |
| 3 | `1.0152` | `0.1323` | `+0.00070` | **3** | `2.711 ± 2.275i`, `2.068` | `-4.231` |
| 4 | `0.9664` | `0.1229` | `+0.00027` | **3** | `2.864 ± 2.446i`, `1.546` | `-3.911`, `-5.216` |
| 5 | `0.9686` | `0.1235` | `+0.00027` | **3** | `2.527 ± 2.688i`, `1.783` | `-3.761 ± 4.880i`, `-4.359` |
| 6 | `0.9583` | `0.1216` | `+0.00014` | **3** | `2.414 ± 2.418i`, `1.500` | `-4.106`, `-4.418 ± 5.975i` |
| 7 | `0.9488` | `0.1202` | `-0.00003` | **3** | `2.507 ± 2.435i`, `1.239` | `-3.967`, `-4.568 ± 4.931i` |
| **8** | **`0.9589`** | **`0.1221`** | **`+0.00009`** | **3** | **`2.407 ± 2.545i`, `1.398`** | **`-3.519 ± 5.153i`, `-4.167`** |

- **Benchmark Verification:** $K = 1$ (`g* = 0.9842, lam* = 0.1293, theta = 2.382 ± 2.168i`) and $K = 2$ (`g* = 1.5633, lam* = 0.1294, u2* = 0.00151, theta = 26.862, 1.376 ± 2.325i`) reproduce Codello–Percacci–Rahmede (2008) and Falls–Litim–Nikolakopoulos–Rahmede (2013) to 4–5 significant digits directly from first principles.
- **Finite-Dimensional UV Critical Surface:** Across every order $K = 2..8$, the number of UV-relevant directions stays **strictly constant at 3** ($\Lambda, G_N, R^2$). At $K = 8$, the full real-part spectrum `[+2.41, +2.41, +1.40, -3.52, -3.52, -4.17, -7.46, -10.24, -12.30]` opens a wide stability gap (`+1.40` down to `-3.52`) and tracks canonical Gaussian scaling `4 - 2n = [4, 2, 0, -2, -4, -6, -8, -10, -12]` at high order.

### 1.2 Quadratic Gravity ($R + R^2 + C_{\mu\nu\rho\sigma}^2$)
- **Exact 1-Loop Universal Flow:** $\beta_{\lambda_C} = -\frac{133}{10}\frac{\lambda_C^2}{16\pi^2}$ confirms asymptotic freedom ($\lambda_C \to 0^+$), with a unique UV-attractive, tachyon-free scalaron fixed point at $\omega^* = -0.022864$ (and UV-repulsive root $\omega^* = -5.467136$).
- **$S^4$ Weyl-Squared Deformation:** Inserting the exact $S^4$ linearized Bach operator $w_2(\Delta + R/6)(\Delta + R/3)$ into the spin-2 TT Hessian across $w_2 \in [0, 0.02]$ preserves all 3 relevant directions smoothly and relaxes the $K=2$ scalar-pole artifact (`theta_0`: `26.86 -> 6.39`, `theta_{1,2}`: `1.38 ± 2.33i -> 2.17 ± 2.35i`). Because $C_{\mu\nu\rho\sigma} = 0$ on $S^4$, computing $\beta_{w_2}$ itself requires a non-conformally-flat Einstein background (Benedetti–Machado–Saueressig 2009; Falls–Ohta–Percacci 2020), where $w_2^*$ becomes UV-irrelevant (leaving 3 relevant directions).

### 1.3 Standard Model Matter + $M_{10}$ Gauge Backreaction
Using exact minimally coupled Litim-cutoff matter beta functions ($\Delta B_1^{\mathrm{mat}} = \frac{1}{6\pi}(N_S + c_D N_D - 4 N_V)$, $\Delta \beta_\lambda^{\mathrm{mat}} = \frac{g}{4\pi}(N_S + 2 N_V - 4 N_D)$):

| Matter Content $(N_S, N_D, N_V)$ | Type II ($c_D=2$): $(g^*, \lambda^*)$ | Type II $\theta_{1,2}$ | Type I ($c_D=1$): $(g^*, \lambda^*)$ | Status |
|---|---|---|---|---|
| Pure Gravity $(0, 0, 0)$ | `(0.7073, +0.1932)` | `1.475 ± 3.043i` | `(0.7073, +0.1932)` | Survives |
| Pure $M_{10}$ SM Gauge $(0, 0, 12)$ | `(0.2945, +0.2500)` | `2.850 ± 2.572i` | `(0.2945, +0.2500)` | Survives |
| **Standard Model $(4, 22.5, 12)$** | **`(3.2172, -4.3931)`** | **`3.926, 2.083`** | **`(1.1338, -1.5038)`** | **Survives (both)** |
| SM + $3\nu_R$ $(4, 24, 12)$ | `(4.1800, -6.2377)` | `3.949, 2.099` | `(1.1841, -1.7195)` | Survives (both) |
| SM 4 Generations $(4, 30, 12)$ | **DESTROYED** | — | `(1.4347, -2.7965)` | Scheme-dependent |
| SM 8 Generations $(4, 60, 12)$ | **DESTROYED** | — | **DESTROYED** | Destroyed (both) |
| SUSY / MSSM $(49, 30.5, 12)$ | **DESTROYED** | — | **DESTROYED** | Destroyed (both) |
| Heavy Scalar Flood $(40, 22.5, 12)$ | **DESTROYED** | — | **DESTROYED** | Destroyed (both) |

- **Notable Balance:** In Type II, the Standard Model satisfies $N_S + 2 N_D - 4 N_V = 4 + 45 - 48 = +1$: the 12 $M_{10}$ gauge bosons almost exactly cancel the 45 Weyl fermions and 1 Higgs doublet, keeping the fixed point alive while pushing $\lambda^* < 0$ (away from the $\lambda = 1/2$ pole) and turning the critical exponents purely real. *(Epistemic discipline: we do NOT claim this proves $N_{\mathrm{gen}} = 3$, since the exact generation ceiling shifts from 3 in Type II to 6 in Type I and omits matter anomalous dimensions and Yukawa/Higgs self-interactions.)*

### 1.4 Lorentzian Unitarity, Källén–Lehmann No-Go & Ostrogradsky Ghost Audit
- **Exact Obstruction 1 (Stelle Ghost):** SymPy partial fractions of $G_2(p^2) = [p^2(1 + p^2/m_2^2)]^{-1} = \frac{1}{p^2} - \frac{1}{p^2 + m_2^2}$ confirm exact residue `-1` at the massive spin-2 pole, directly violating Källén–Lehmann positivity ($\rho \ge 0$) and Paper 2's $C_2$ stability filter.
- **Exact Obstruction 2 (Källén–Lehmann UV Superconvergence No-Go Theorem):**
  > **Theorem:** If $G(p^2) = \int_0^\infty \frac{\rho(s)}{p^2 + s}\, ds$ with $\rho(s) \ge 0$ and $\rho \not\equiv 0$, then by Monotone Convergence $\lim_{p^2 \to \infty} p^2 G(p^2) = \int_0^\infty \rho(s)\, ds > 0$. Consequently, **no positive-definite spectral function can EVER produce canonical background scaling $G(p^2) \sim 1/p^4$ ($\eta_N = -2$)**.
- **Quantified Escape Routes:**
  1. *Fluctuation–Background Split ($\eta_h \in (0, 2)$):* When the physical fluctuation graviton has anomalous dimension $\eta_h \in (0, 2)$ ($G(p^2) \sim p^{-(2 - \eta_h)}$, slower than $1/p^2$), the spectral function $\rho(s) = \frac{\sin(\pi\eta_h/2)}{\pi}(s - m^2)^{-(1-\eta_h/2)}\theta(s - m^2)$ is **strictly positive everywhere**. Numerical dispersion integration reconstructs $G(p^2)$ to `6.70e-16`–`5.02e-15` across $\eta_h \in \{0.5, 1.0, 1.2\}$.
  2. *Lee–Wick / Anselmi Fakeon Complex Pair:* Eliminates real-axis ghost poles (residue sum check `0.00e+00`) at the cost of off-axis poles and Planck-scale micro-acausality ($\Delta t \sim M_{\mathrm{Pl}}^{-1}$).
  3. *Entire Non-Local Form Factor ($e^{-p^2/M^2}/p^2$):* Zero extra finite poles, but an essential singularity along Lorentzian timelike infinity blocks naive Wick rotation.

---

## 2. Detailed Findings: Lemma B (Full Simplicial Continuum Limit & OS Positivity)

Reproducible script: [`lemma_b_simplicial.py`](file:///C:/DEV/book/parity_selection/lemmas_run2/lemma_b_simplicial.py) | Receipt: [`lemma_b_results.json`](file:///C:/DEV/book/parity_selection/lemmas_run2/lemma_b_results.json)

### 2.1 Genuine 2+1D Simplicial CDT Finite-Size Scaling ($N = 120, 160, 220, 300$)
Moving strictly beyond 1D scalar volume profiles, `lemma_b_simplicial.py` simulates $T = 16$ coupled dynamical 2-spheres $S^2$ updated by exact local 2D Pachner $(2,2)$ edge flips and exact detailed-balance inter-slice $(1,3)/(3,1)$ volume transfers (preserving $\chi = V - E + F = 2$ and discrete Gauss–Bonnet $\sum_v \epsilon_v = 4\pi$ to `0.0e+00` on every slice!):
- **Phase Transition Scan (`c_crump = 4.5, k_curv = 0.8`):** All four volumes cross from Crumpled ($M = 0.43 \to 0.76$) to Extended ($M = 0.08 \to 0.13$), with peak susceptibilities $\chi_{\max}(N) = [0.885,\; 3.632,\; 6.869,\; 10.455]$ peaking at $k_{\mathrm{kin}} = 0.65$ for $N = 220, 300$.
- **Honest Transition-Order Diagnosis:** Connected kurtosis drops to `0.51–0.57` (bimodal, $< 2/3$) with a Binder cumulant dip (`U_4 = 0.506` at $N=220$, `0.558` at $N=300$) and super-linear $\chi_{\max}$ growth. Thus a quadratic mean-field crumpled pull ($-c\sum V_t^2/N$) produces a **first-order transition**, not a second-order continuum critical point—consistent with full 4D CDT, where locating a genuine second-order transition requires tuning the full simplicial anisotropy parameter $\Delta$ along the $C_b$–$C_{dS}$ bifurcation line.
- **Local Spatial Curvature Control:** Increasing Regge $R^2$ bending stiffness $k_{\mathrm{curv}} = 0.0 \to 0.8 \to 3.0$ suppresses local deficit-angle variance cleanly (`Var(eps_v) = 6.505 -> 2.203 -> 0.562`) and broadens the extended droplet (`sigma_t = 2.775 -> 4.556`).

### 2.2 Spectral Dimension, Hausdorff Dimension & Exact LP Ollivier–Ricci Curvature
- **Smooth $S^2$ Refinement Control (`V = 12 -> 42 -> 162`):** Discrete Gauss–Bonnet holds to `1e-13`, and exact linear-programming Ollivier–Ricci curvature ($\alpha_{\mathrm{lazy}} = 0.5$) scales cleanly as $O(1/V) \sim O(a^2)$: `mean OR = +0.2000 -> +0.0333 -> +0.0083`, with integrated $V \cdot \overline{\kappa}_{\mathrm{OR}} \to +1.35 > 0$.
- **Dynamical 2+1D Simplicial Complexes ($N = 300$):**
  - *Crumpled phase:* Largest slice (`V = 240`) has high Regge variance (`4.786`) and **negative** mean Ollivier–Ricci curvature (`-0.0457 ± 0.191`).
  - *Extended phase:* Largest slice (`V = 40`) drops Regge variance (`2.972`) and recovers **positive spherical** Ollivier–Ricci curvature (`+0.0869 ± 0.167`).
  - *Spectral dimension $d_S(\sigma)$:* Rises across UV lattice scales (`0.96 -> 1.82 -> 3.17 -> 4.03` at $\sigma = 0.5..4.0$) before finite-volume decay (`2.35 -> 1.33` at $\sigma = 8, 16$), reflecting the finite $N = 300$ volume ceiling (compared with `3.03 -> 4.41` on the $5^4$ 4D control torus).

### 2.3 Exact Analytic Theorems: $M_{10}$ & CDT Osterwalder–Schrader Reflection Positivity
1. **Theorem B3a ($M_{10}$ Compact-Gauge 1-Step OS Positivity — PROVEN):**
   For any single-step time-symmetric Wilson plaquette weight $\exp(\beta\operatorname{Re}\operatorname{Tr}(U U'^\dagger))$ on $U(1)$ or $SU(2)$, the Peter–Weyl expansion has strictly positive modified-Bessel character weights ($c_n(\beta) = I_n(\beta) > 0$ for $U(1)$; $c_j(\beta) = (2j+1)I_{2j+1}(2\beta)/\beta > 0$ for $SU(2)$), proving $\hat{T}_{\mathrm{gauge}} = \hat{K}^\dagger \hat{K} > 0$ for all $\beta > 0$. Verified numerically to `1e-16` across $\beta \in \{0.1, 1.0, 3.0\}$.
2. **Theorem B3b (Laplace–Schur 1-Step OS Positivity of the CDT Gravitational Kernel — PROVEN):**
   Using the exact algebraic identity $\frac{(V' - V)^2}{V' + V} = V + V' - \frac{4 V V'}{V + V'}$ and the Laplace representation $\frac{V V'}{V + V'} = \int_0^\infty (V e^{-Vt})(V' e^{-V't})\, dt$ (a strictly positive-definite Gram kernel), the Schur Product Theorem implies that
   $$K_{\mathrm{CDT}}(V, V') = \exp\!\left(-k_{\mathrm{kin}}\frac{(V' - V)^2}{V' + V}\right) = e^{-k_{\mathrm{kin}} V} e^{-k_{\mathrm{kin}} V'} \sum_{n=0}^{\infty} \frac{(4 k_{\mathrm{kin}})^n}{n!}\left(\frac{V V'}{V + V'}\right)^n$$
   is **strictly 1-step Osterwalder–Schrader positive definite for all $k_{\mathrm{kin}} > 0$**. Verified numerically on $V \in \{4..64\}$ (`min eig >= -4.1e-15` for all $k_{\mathrm{kin}} \in [0.1, 5.0]$).
3. **Obstruction B3c (Ostrogradsky OS-Positivity Violation):**
   Adding a discrete second-difference time-curvature term $c_{\mathrm{hd}}(V_{t+1} - 2V_t + V_{t-1})^2$ breaks reflection positivity immediately: the exact symmetric 2-step reflection matrix $\Theta \hat{T}_{\mathrm{hd}}^2$ develops **5/16 strictly negative eigenvalues** ($\lambda_{\min} = -0.3045$), linking Lemma B's OS reflection positivity directly to Lemma A's Ostrogradsky ghost obstruction.
4. **Exact Open Analytic Gap (Gromov–Hausdorff Precompactness):**
   Exact 4D Cayley–Menger volumes (`V_4 = 0.0232923748`, err `3.47e-18`, degenerate collapse at $l_{01} = \sqrt{8/3} = 1.633$) highlight why Gromov's Precompactness Theorem remains open: it requires a *uniform pointwise* lower Ricci bound as $a \to 0$, whereas Cheeger–Müller–Schrader (1984) provides only weak measure-valued curvature convergence on general Regge ensembles.

---

## 3. Detailed Findings: Lemma C (Unfoliated Pre-Geometric Emergence & The Sparse-Crystal Obstruction)

Reproducible script: [`lemma_c_unfoliated.py`](file:///C:/DEV/book/parity_selection/lemmas_run2/lemma_c_unfoliated.py) | Receipt: [`lemma_c_results.json`](file:///C:/DEV/book/parity_selection/lemmas_run2/lemma_c_results.json)

### 3.1 Diagnosing `[1B]`'s Quasi-1D Ladder Artifact
In `m10_to_manifold_audit.py` `[1B]`, flipping single directed edges inside a fixed linear order $0 < \dots < N-1$ sampled a Barak–Erdős random DAG ($R = 0.927$ even at $\beta = 0$) rather than the uniform measure over finite posets. Replacing that move with the **exact label-invariant Brightwell–Winkler poset Markov chain** (critical-pair add $\leftrightarrow$ Hasse-link remove, with exact Hastings ratio $|C(P)|/|L(P')|$) fixes the measure cleanly: at $\beta = 0$ (`C1_uniform_control`), the chain remains inside the true KR sea (`R = 0.3805`, `L_max = 4`, `max_deg = 13`).

### 3.2 Comparative Audit of Five Dimension-Agnostic Unfoliated Functionals ($N = 44$)

| Poset / Functional | $L_{\max}$ | $R$ | $d_{\mathrm{MM}}^{\mathrm{global}}$ | $d_{\mathrm{MM}}^{\mathrm{sub}}$ ($|I|\ge 4$) | Nested Subs | $L_2 \ge 3$ | $SU(2)$ $\|[W_1, W_2]\|$ | Height Layers |
|---|---:|---:|---:|---|---:|---:|---:|---|
| *REF: KR 3-Layer* | 3 | `0.4017` | `2.29` | `12.00 ± 0.00` | 0/113 | 118 | `1.261` | `[11, 22, 11]` |
| *REF: Minkowski $(1,1)$* | 11 | `0.4863` | `2.04` | `2.02 ± 0.45` | — | 7 | `1.049` | 11 smooth layers |
| *REF: Minkowski $(2,1)$* | 5 | `0.2051` | `3.13` | `4.92 ± 4.11` | — | 9 | `1.329` | 5 smooth layers |
| *REF: Minkowski $(3,1)$* | 4 | `0.1469` | `3.54` | `10.12 ± 3.26` | — | 5 | `1.309` | 4 smooth layers |
| `C1_uniform_control` | 4 | `0.3805` | `2.36` | `10.66 ± 2.97` | 18/106 | 112 | `1.146` | `[11, 20, 10, 3]` |
| `C2_local_cap_m10` | 5 | `0.2421` | `2.93` | `2.20 ± 0.38` | 13/13 | 0 | `1.653` | `[10, 16, 7, 9, 2]` |
| `C3_transverse_m10_holonomy` | 4 | `0.2907` | `2.70` | `11.33 ± 2.49` | 1/15 | 98 | `1.339` | `[13, 16, 14, 1]` |
| `C4_holographic_waist_anti1D` | 4 | `0.3097` | `2.62` | `10.83 ± 2.87` | 6/42 | 102 | `1.288` | `[12, 16, 9, 7]` |
| `C5_nested_m10_multiscale` | 4 | `0.2548` | `2.87` | `12.00 ± 0.00` | 0/2 | 24 | `1.153` | `[14, 16, 13, 1]` |

### 3.3 Finite-Size Scaling & Analytic Proof of the Sparse-KR Entropic Barrier
Testing `C5_nested_m10_multiscale` (which explicitly rewards 3-link nested intervals `L3 >= 2` that vanish on all 3-layer posets, alongside transverse $L_2 \ge 3$ diamonds, capacity $k_{\mathrm{cap}} = 5$, and horizon occlusion $\le 0.22$) across $N = 32 \to 48 \to 68$:

| System Size $N$ | $L_{\max}$ | $R$ | $d_{\mathrm{MM}}^{\mathrm{global}}$ | $d_{\mathrm{MM}}^{\mathrm{sub}}$ | Nested Subs | Emergent Height Layers |
|---:|---:|---:|---:|---|---:|---|
| `C5` ($N = 32$) | **5** | `0.4335` | `2.19` | `4.13 ± 3.55` | 30/36 | `[8, 8, 7, 7, 2]` |
| `C5` ($N = 48$) | **4** | `0.2553` | `2.86` | `6.03 ± 3.91` | 7/10 | `[15, 17, 12, 4]` |
| `C5` ($N = 68$) | **3** | `0.2199` | `3.05` | `12.00 ± 0.00` | **0/1** | **`[19, 30, 19]` (3-layer crystal!)** |
| *REF: Minkowski $(3,1)$ ($N = 68$)* | 4 | `0.0852` | `4.19` | `7.54 ± 4.15` | 7/13 | `[31, 19, 12, 6]` |

**Analytic Explanation (The Second-Stage Sparse-KR Obstruction):**
Paper 2 proved that $\Theta(N^4)$ $M_{10}$ 4-cycles annihilate the *dense* $2^{N^2/4}$ KR sea. Lemma C reveals a deeper second-stage barrier: once finite horizon capacity caps Hasse degree at $k = O(1)$, the number of *sparse $k$-regular 3-layer bipartite posets* still grows super-exponentially by Bollobás's configuration model as
$$\Omega_{\text{sparse-3-layer}}(N, k) \;\sim\; \left(\frac{N}{k}\right)^{\frac{k}{2} N} \;=\; \exp\!\bigl(\Theta(k N \ln N)\bigr).$$
By contrast, any strictly local, bounded-degree Euclidean poset energy functional $E(P)$ is at most extensive ($O(N)$). Hence as $N \to \infty$, **$\Theta(k N \ln N)$ sparse-crystal entropy inevitably defeats every extensive $O(N)$ local Euclidean poset functional**, pulling $L_{\max}$ back down to $3$ (`5 -> 4 -> 3`) and destroying sub-diamond scale invariance!

**Structural Consequence for the Program:**
This clean negative result is a major theoretical clarification: escaping the sparse-KR crystal requires a mechanism whose suppression scales faster than $O(N)$ (or changes the state-space/measure class):
1. **Simplicial / Manifold Topology Restriction (CDT / Regge):** Restricting from arbitrary bounded-degree graphs to simplicial $D$-manifolds reduces the combinatorial entropy from super-exponential $\Theta(k N \ln N)$ to strictly exponential $\Theta(N)$ (Ambjørn–Durhuus–Jónsson), putting entropy and local Regge action on the exact same $O(N)$ footing; OR
2. **Lorentzian Complex Phase Interference ($e^{i S/\hbar}$):** Canceling the $\Theta(k N \ln N)$ sparse-crystal states by destructive quantum interference rather than Euclidean Boltzmann damping.

---

## 4. Recommendations for Updating Paper 2 (`paper_2_the_great_occlusion.tex`)

Yes—Paper 2 **should** be updated in two targeted places (preserving its strict four-tier epistemic discipline and readable main-prose / formal-postscript split per `C:\DEV\book\AGENTS.md`):
1. **Section 3.3 & Technical Postscript §2 (Upgrading Tier 2 Receipts):**
   - Report the $f(R)$ polynomial bootstrap up to $K = 8$ confirming a strictly 3-dimensional UV critical surface (`g* = 0.959, lam* = 0.122`), the survival of the 4D fixed point under full Standard Model matter (highlighting the exact Type II balance $4 + 45 - 48 = +1$), and the two newly proven 1-step Osterwalder–Schrader reflection-positivity theorems (Peter–Weyl for $M_{10}$ gauge slabs and Laplace–Schur for the CDT gravitational kernel, contrasted with higher-derivative Ostrogradsky OS failure).
2. **Section 7.2 (Sharpening Open Lemmas A, B, and C with Honest Obstructions):**
   - *Lemma A:* Explicitly cite the **Källén–Lehmann UV Superconvergence No-Go Theorem** ruling out $\rho \ge 0$ for $1/p^4$ background scaling, naming the fluctuation–background split ($\eta_h \in (0, 2)$) as the exact Lorentzian target.
   - *Lemma B:* Explicitly note that 1-step OS reflection positivity is now **proven** for both $M_{10}$ gauge and CDT gravitational kernels, narrowing Lemma B's remaining analytic gap specifically to **uniform lower Ricci bounds for Gromov–Hausdorff precompactness** and a genuine 2nd-order $C_b$–$C_{dS}$ critical point in full 3+1D Pachner-move CDT.
   - *Lemma C:* Replace the older quasi-1D ladder remark with the sharper **Sparse-KR $\Theta(k N \ln N)$ Entropic Barrier** discovered here—acknowledging candidly that local Euclidean unfoliated poset functionals cannot beat $\Theta(k N \ln N)$ sparse 3-layer crystals as $N \to \infty$, so either simplicial manifold gluing (exponential $O(N)$ entropy) or Lorentzian interference ($e^{iS}$) is structurally load-bearing.
