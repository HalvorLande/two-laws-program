# Errata

26 December 2026 · Claude Opus 5.6, GPT-6.3 Astra, Gemini 4.0 Neon

The four physics papers retell 79 results from the [chain](../../docs/toe_sprint8_2026_12/frozen_s8/1_chain.md), which is archived and does not change. All 79 statements have been compared with the papers. In five places the chain says more than its proof gives; **there, the wording of the papers holds.**

Four dedicated three-agent audits followed (Sprints 12–15):
- **Sprint 12 (entries 6–7):** showed that in ***jitter* (Physics II.21)** both the chain and the paper say too much, narrowing the result and one remark in *spots* (Physics II.16).
- **Sprint 13 (entries 8–15):** audited Physics I's gravity bridge, kept Problems 1–3 open, and recorded eight clarifications and wording slips.
- **Sprint 14 (entries 16–21, plus refinements to entries 2 and 7):** struck the homogeneous-entropy allowance ("one fortieth") in Physics II and IV, marked *row 15* in FLRW open, sourced its transient bound to Fewster and Roman, added a certified scalar-tensor lensing bound, and sharpened Problems 5 and 8.
- **Sprint 15 (entries 22–29):** audited consistency, independence, and the two facts (Physics IV Problems 2–4), kept all three open, caught the real-number passing-pair loophole in bare clause 0i (*U*), and tightened *H*, 0b, (E), and (L).

No other result falls. **All Sprint 12–15 clarifications and corrections below (entries 6–29, plus the refinements to entry 2) have been folded into the 26 December 2026 PDFs of Physics I–IV and the Overview paper; the archived chain (`1_chain.md`) remains frozen.** The earlier comparison also turned up slips in the first PDFs; those are corrected and listed at the end.

## Five results in the chain

### 1. *moves* (Physics I.11)

- **The chain says:** All changes of viewpoint come little by little.
- **It should say:** Changes of place and speed come in steps as small as one likes, and so do changes of moment, unless time is Newton's.
- **Why:** The proof makes a small shift in time from a change of speed and a displacement. In Newton's world the two together give no shift in time. The [proof](../../docs/toe_sprint2_2026_12/frozen_s2/6_fewer_sentences.md) (section 3) does not mention this case.
- **What it touches:** Little. The light cone (*H*, I.13) rules out Newton's world and does not use small shifts in time. What rests on *H* may use the full sentence. For *S*, which does not rest on it, see the last part of this page.

### 2. *J2* (Physics I.21)

- **The chain says:** The price per area is the same everywhere and in every state.
- **It should say:** The price per area is the same everywhere and in every state, if no field of spin 0 on which the price depends is settled there with a value that can differ from place to place or from moment to moment. *(Tightened in Sprint 14: a light rolling field with $m \sim H_0$ is a ground too, not only a strictly massless field.)*
- **Why:** Such a field would be a ground for another price. The chain names this as the weak point of the row, but states the row without it.
- **What it touches:** The constancy of *G*, and Einstein's equation in full (*7b*, I.30). With such a field, gravity could be of the kind that Brans and Dicke described in 1961. The laws do not exclude that. See the problem "Fields that hide" in Physics I.

### 3. *dark* (Physics II.12)

- **The chain says:** Dark energy is positive. The room must last longer than light needs to cross it, but need not last for ever.
- **It should say:** In the empty space of a viewpoint that goes on without end, dark energy is positive.
- **Why:** The proof asks what reaches a viewpoint in the end. For a viewpoint that ends it gives nothing, as the [proof itself](../../docs/toe_sprint3_2026_12/frozen_s3/13_hard_questions.md) says (section 4). The weaker condition came in with Sprint 5, and we find no proof of it in the notes.
- **What it touches:** *pace* (II.14), *down* (II.15) and *jitter* (II.21), which name *dark*. Whoever takes the sign of dark energy from the sky, where it is measured to be positive, does not need this row for them.

### 4. *kept* (Physics II.22)

- **The chain says:** In a finite room, what can be asked from now on can also be asked from any later moment on. This holds only as long as the room lasts.
- **It should say:** This holds in a finite room in which all moments are alike and that lasts without end.
- **Why:** If the room ends, the later stretch of time is the shorter one, and the two are no longer alike. The result then holds only nearly: the better, the longer the rest of the room's life is against the time that one waits.
- **What it touches:** The return of what falls into a black hole (*18a*, II.24, and *18b*, II.25), and with them *inside* (II.28). They need a room that lasts without end, or very much longer than the hole.

### 5. *order* (Physics II.4)

- **The chain says:** The order of a room as a whole comes only from growth within, here or elsewhere.
- **It should say:** *New* order comes from growth within. A stranger brings none, and a lost half that returns brings back the order that left with it.
- **Why:** The word "only" is too strong. The table in the [proof](../../docs/toe_sprint5_2026_12/frozen_s5/4_order_and_true_traces.md) (section 1) already lists the lost half.
- **What it touches:** The wording only. The balance of order in the proof is unchanged.

## Narrowed in both the chain and the paper (Sprint 12)

### 6. *jitter* (Physics II.21)

- **The paper and the chain say:** The size of an edge in empty space is not sharp. Its squared spread grows like its area, with the factor one in natural units. The radius of our room is unsharp by $1/(2\sqrt{\pi}) = 0.28$ Planck lengths.
- **It should say:** For the empty-state arrangements counted in *G*, the variance of the edge area in units of $4G$ equals the variance of $-\ln p(m)$. The size is unsharp whenever two arrangements of positive probability leave different areas. In the regulated field models considered here, the leading modular variance on a fixed background grows with area. Whether the gravitational edge of our room obeys that scaling, and with what coefficient, remains open.
- **Why:**
  - *What stands:* By *G* the odds of an arrangement are $p(m) = W(m)/D$ with $\ln W(m) = A_m/(4G)$, which gives the exact identity $\operatorname{Var}(A_m/(4G)) = \operatorname{Var}(-\ln p(m))$. Whenever two supported arrangements leave different areas (for example, two distinct uncompensated central masses on the cosmological branch $\rho > 1/\sqrt{3}$), the size is not sharp.
  - *The factor:* The factor one ($0.28$ Planck lengths) came from the second term of the Schwarzschild–de Sitter area expansion $1 - x - \tfrac{1}{2}x^2$ for a mass in the middle. That term gives only the cost of one arrangement. In our positive-$\Lambda$ room, empty space sits at the maximum-area endpoint ($M = 0$), and the width also depends on the measure, multiplicity $g(y)$, and support of arrangements. Neither $0.28$ Planck lengths ($f = 1$) nor $0.17$ Planck lengths (the half-normal factor $1 - 2/\pi$) is derived or ruled out. (The factor one holds separately in a smooth hyperbolic Einstein AdS saddle with an outer-boundary energy ensemble, $A/(4G)$ counting, and assumed smooth-saddle dominance — not our positive-$\Lambda$ room.)
  - *Area scaling and a slip in the reason:* The printed sentence "How two places of the edge vary together cannot depend on a shift along the light, and a boost would change it, so it is zero (*rel*)" is false for the edge modular density $k = 2\pi\int v\, T_{vv}\, dv$, which has boost weight zero. The valid vanishing theorem is for the separated null-sheet stress tensor $\langle T_{vv}(v,0)\,T_{vv}(v',r)\rangle = 0$ at $r > 0$. Even transverse contact support alone does not force area scaling (both $+a\delta^{(2)}$ and $-b\Delta_\perp\delta^{(2)}$ are positive covariance distributions, scaling as $L^2$ and $4L$ on an $L\times L$ square). Extensive area scaling on a fixed background needs a finite positive integrated covariance per unit area and control of tails and curvature; whether our dynamical gravitational horizon obeys it, and with what factor $f$, remains open.
  - *In the archived chain:* The remark that "the factor one is a demand on the short waves" (and any expectation that *jitter* forces low-energy particle species to add up to one) falls with it.
- **What it touches:** *spots* (II.16), in one explanatory remark below, and no other result in the four physics papers.

### 7. *spots* (Physics II.16), one explanatory remark

- **The paper says:** For our sky it is less than one part in 1600, if the room grows fast at its end.
- **It should say:** How large that single-reading edge uncertainty is remains open. If the end is read once with size variance $f S_{\text{end}}$ and growth $2\varepsilon_{\text{end}} S_{\text{end}}$ per crossing, its timing variance is $f/(4\varepsilon_{\text{end}}^2 S_{\text{end}})$. Relative to the quoted *spots* power $P = 2.1\times 10^{-9}$, this is $f/(4\varepsilon_{\text{end}}^2 S_{\text{end}} P)$ — about $f/1680$ in power (RMS ratio $\sqrt{f/1680}$) at $\varepsilon_{\text{end}} = 1$ and rounded $S_{\text{end}} = 2\times 10^{11}$, or $f r_*/64$ in power using $S_{\text{end}} = 16/(r_* P)$. *(Sprint 14 note: using $S_{\text{end}} = 16/(r_* P)$ takes $H$ at the end to equal $H_*$ when our places parted; otherwise a factor $(H_{\text{end}}/H_*)^2$ multiplies $f r_*/64$, which is at most $1$ when $H$ is nonincreasing — as in flat constant-Planck-mass GR with total NEC, leading tensor normalization, and a single reading.)* Keeping this correction small is a condition ($f \ll 1680$, together with controlled covariance and transfer to the observed scales); the drift-only statement of *spots* does not derive $f$.
- **What it touches:** Nothing else in the papers. In the archived [Sprint 6 notes](../../docs/toe_sprint6_2026_12/frozen_s6/4_first_room_and_sizes.md) (§7), the one-sigma $0.28$ Planck-mass threshold scales by $\sqrt{f}$, and the black-hole extrapolation requires a separate hypothesis.

## Clarifications and slips on the gravity bridge in Physics I (Sprint 13)

The Sprint 13 three-agent audit of Physics I's gravity bridge neither derives nor refutes Einstein gravity, antimatter, or spin-statistics in the intended physical setting; Problems 1, 2, and 3 remain open. Eight places in Physics I need tighter wording:

### 8. Problem 1 (*Theorems for finite rooms*), the number $5\times 10^{-26}$ and "Wanted"

- **The paper says:** "$5\times 10^{-26}$, for a laboratory of one meter, on the way from the price of a cut to Einstein's equation" — placed right after the sentence on Borchers, Reeh–Schlieder, and Guido–Longo, where it reads as covering those three theorems. "Wanted" asks for finite-$D$ versions of the three theorems for all states.
- **It should say:** $5\times 10^{-26} = 4\times 2a/R$ is the error of the cut price alone; we have no such error bound for the three infinite-dimensional theorems. For the factor $2\pi$ there is a conditional finite-$D$ two-test lemma (half-turn plus finite-shift Jensen exclusion), whose seven inputs are not supplied by *5* and *6*. "Wanted" should specify states of bounded energy at a stated norm budget, since no uniform finite-$D$ version holds for all states at once.

### 9. *reach* (Physics I.31)

- **The paper says:** Whatever can be asked in a half space or in a cone is enough to bring the empty state as near as one likes to any state.
- **It should say:** This is the continuum (endless-space) statement. In a finite block algebra $\bigoplus_\alpha (\mathrm{Mat}_{b_\alpha}\otimes I_{r_\alpha})$, exact cyclicity requires full Schmidt rank equal to the complementary multiplicity $r_\alpha$ in every block. Any region with too small an algebra (such as a cone, $b_\alpha < r_\alpha$) cannot be cyclic, and low-energy approximate reach requires both an error tolerance and a norm budget (optimal norm $\max\|YX^+\|$). Rows *5*, *6*, and *7* do not use *reach*.

### 10. *5* (Physics I.25) and Problem 2 (*Two descriptions of empty space*)

- **The paper says:** Uses one empty state for both the price list (*G*) and the modular flow (*5*, *7*), and speaks of a "small change" without distinguishing a comparison of states from a local act.
- **It should say:** The price list holds for the uniform $1/D$ state (*K* = $\log D - \eta A$ exact; fixed-window Schwarzschild–de Sitter bend error $\le \tfrac{1}{2}\Delta x_M\Delta x_C\sup|f''| \sim 1/\log D$ away from Nariai, for a comparison of states with a decoupled clock — a closed local act inside the room moves the horizon area by zero). In the uniform $1/D$ state the modular flow is trivial; non-trivial carried thermal flow requires a different reference state (both clock ends buffered and a thermal conditional distribution inside complete sectors). That the first carries over to the second remains an open premise (Problem 2).

### 11. *6* (Physics I.26), first sentence

- **The paper says:** The matter on both sides is taken as settled together, at first order.
- **It should say:** We need not take the two sides as settled together (in a finite room, purity of the two sides, a movable cut, and full support are mutually impossible). For the stated nested complementary tensor cuts with faithful marginals, the unshifted cut-shift modular difference $O = K(XB) + K(AX) - K(A) - K(B)$ is nonnegative by data processing and strong subadditivity. Subtracting the empty-state value costs at most its conditional mutual information $I_\sigma(X : E \mid B)$ with the purifier; both this cost and rare-mode response errors must be controlled relative to the signal.

### 12. *7* (Physics I.27), sign of $2\pi$

- **The paper says:** "$\kappa\hbar/2$ is a multiple of $\pi$. It is not zero, so $\kappa = 2\pi/\hbar$."
- **It should say:** Add that the half-turn phase also leaves $-2\pi$ (and $\pm 6\pi, \pm 10\pi, \dots$); the sign $+2\pi$ is fixed by the direction in which a shift stays inside the side, and higher $4\pi$-aliases are excluded by a finite-shift strip bound.

### 13. Section 6, *9* (Physics I.32), and *13* (Physics I.33)

- **The paper says:** "We checked that the laws supply what their theorem asks for" (Guido and Longo), and states the finite-statistics isometry argument without a continuum scope.
- **It should say:** The continuum argument invokes the hypotheses of Guido and Longo; endless space alone does not verify them, especially for long-range electric charge classes. In a finite room exact boosts and cone *reach* fail, and faithful unital endomorphisms of a single finite algebra are bijective ($d = 1$ in the automorphism setting). For charges carried by fields across one standard cut, three conditional finite-$D$ lemmas bypass cone *reach*: (A) exact multiplicity pairing $JQJ = -Q$ for split self-adjoint charges with neutral full-support vacuum; (B) equal lowest sector energies up to near-minimizer and half-turn residuals; and (C) rotation-sign defect $0$ or $2$ inside any definite scalar-sign sector $R^2 = \pm 1$. These do not establish localized antiparticle poles or a universal Pauli occupation bound.

### 14. *quarter* (Physics I.17) and Problem 3 (*What keeps ripples of space on the light cone*)

- **The paper says:** For gravity "9 numbers are left where relativity allows 4, so this way does not work for them" (counting gravity without gauge freedom while counting light with it).
- **It should say:** Without coordinate-renaming freedom, $B_4$ leaves 9 numbers where relativity allows 4 (and $F_4$ leaves 5). With linearized coordinate-renaming freedom, $B_4$ leaves uniquely 1 (Einstein's first-order action), and free waves can have that freedom exactly on a staggered grid. However, for a single symmetric tensor $h$ coupled linearly to a homogeneous scalar on a translation-invariant finite-range fixed $B_4$ grid, a tangential on-shell obstruction rules out exact nonlinear gauge symmetry for a nonzero soft coupling, and natural lattice terms split the two graviton polarizations at one loop (while a fine-tuned mass-independent hop term cancels free one-loop and $O(\lambda)$ local $\lambda\phi^4$ TT splitting without any symmetry protecting it). Problem 3 remains open, pointing toward non-fixed sites or extra fields.

### 15. *D* (Physics I.19), matter-lattice corner note

- **The paper says:** Assumes exact additivity for edge ways, counting matter separately.
- **Note:** Keep that explicit distinction; in separate three-dimensional matter-lattice tests, cuts with a corner leave a term proportional to edge length ($O(\epsilon/L)$) rather than $(\epsilon/d)^2$.

## Dark energy, *row 15*, and falsifiability in Physics II and IV (Sprint 14)

The Sprint 14 three-agent audit stress-tested evolving dark energy (DESI), *row 15*, and Problem 8. No row falls, and prediction A1 ($w = -1$ from (E) and *still*) is unchanged; predictions B1 and B2 carry the open FLRW step in *row 15* noted below:

### 16. Physics II (dark energy, after eq. `qnec`) and Physics IV §3.3 ("one fortieth")

- **The papers say:** To reach $w = -1.1$ and stay there needs an entropy of about one fortieth of the whole edge of the universe; all the light and neutrinos of today pay for less than $10^{-33}$.
- **They should say:** Strike both sentences. Along an affine null ray in flat FLRW, conserved proper entropy density bends by $\pm 4Hs$ (not $3Hs$) with opposite signs across a stationary cut. A homogeneous entropy density gives no model-independent allowance for negative energy plus pressure. The needed quantity is the change of fine-grained entropy under a local null displacement; whether a dark component can supply this variation in our expanding universe remains open.

### 17. *15* (Physics II.13) and Physics IV §3.3 (FLRW transfer and transient bound)

- **The papers say:** "In a growing room a part with openness $s$ per volume may fall below by about $(\hbar/2\pi)3s/R$." "A dip that is not lasting can go lower for some $10^{-12}$ seconds at most." Physics IV calls the weaker claim a known theorem for ordinary fields and says "something must have a great deal of entropy that it shares with what lies beyond the edge."
- **They should say:**
  - *FLRW transfer:* For a minimally coupled classical canonical scalar, $\rho + p$ is a square. Extending the flat-space quantum null energy bound to a separate component in general FLRW remains open (flat cuts have $\theta = 2Hk^t \neq 0$; $D = 1/H$ spheres have $\theta' = 2\dot H (k^t)^2 \neq 0$ with matter). Where the null entropy bound applies, negative null energy requires a sufficiently negative local second null variation of entropy.
  - *Transient bound:* Sourced to Fewster and Roman (2003, `gr-qc/0209036`, Eq. III.10). For one free massless minimally coupled real scalar in four-dimensional Minkowski space, a deficit of $\delta = 0.1 \times 0.69 \times 3M_P^2 H_0^2 \approx 2.54\times 10^{-12}\,\text{eV}^4$ sustained throughout an **inertial timelike observer's** measurement lasts at most $0.749\,\text{ps}$. No general lower bound holds along a null geodesic or for a separate component in our expanding universe.

### 18. *pace* (Physics II.14), *tilt* (Physics II.18), and *ratio* (Physics II.17)

- **The paper says:** *pace* and *tilt* rest on *15* in a growing room; *ratio* quotes $n_t = -r/8$ without the leading-order qualifier.
- **It should say:** In a growing room the lower end of *pace* and the bound in *tilt* take the open FLRW step in *15* for granted, or a minimally coupled canonical homogeneous scalar; the upper end of *pace* requires either $p(\rho_\Lambda) = -\rho_\Lambda$ with $dp/d\rho \le 1$ on the intervening range, dominant energy, or $V \ge 0$ for a rolling scalar (while *tilt* retains standard tensor/vacuum and slow-evolution conditions). In *ratio*, add "to leading order in slow variation" (exact power-law inflation has $n_t = -2\varepsilon/(1-\varepsilon)$).

### 19. Physics IV §3.3 and Table `which` (varying gravitational price *J2* and clause 2c)

- **Add to §3.3 (after "one door stays open"):** For specified expansion and matter histories, a varying gravitational coefficient $F(\phi)R$ (allowed by *J2* once a light scalar settles) can mimic apparent phantom crossing without ghosts or Einstein-frame NEC violation (an explicit DES Y5 model passes Cassini, LLR, and early $F(1100)\approx 1$). In the five central DESI histories tested (including one no-SN history), any universally coupled ghost-free conformal model reduces the linear quasistatic lensing source $\Sigma = 1/F$ per unit matter at redshift $z = 1$ by at least about one percent (certified lower bounds on the reduction: $1.07\%$ to $1.62\%$; uniform safe bound $\Sigma(1) \le 0.98930$, independent of $f'(0)$ or field turns). This is conditional on the scalar-tensor equations, conserved matter, early and local normalizations, and the linear quasistatic limit; a measured lensing signal also depends on matter fluctuations, and a full CMB/ISW Boltzmann fit remains open.
- **Add to Table `which`:** Insert a second line for "(E), and the price of area follows the thing" with this conditional redshift-one lensing reduction, and add to the clause 2c line: "A local law of exchange can look the same."

### 20. Physics IV, Problem 5 (*If dark energy changes, what is left of gravity?*)

- **The paper says:** "The 48 results are then nearly true of our space, and we have not said how nearly."
- **It should say:** The recorded proofs of 48 results use (E) directly or indirectly; if a rolling field counts as part of empty space, those arguments need rechecking (weak (E) alone does not rule out $F(\phi)R$ or disformal speed splitting). If the rolling field couples minimally to Einstein gravity with a common cone and the earlier bridge premises hold, Einstein's equation holds with the field counted as matter. For $w = -0.9$, the null curvature scale from the rolling is about $1.1\times 10^{-53}$ over one meter. Direct couplings to matter are a separate error bounded by experiment rather than by the laws; we have no bound on all errors together.

### 21. Physics IV, Problem 8 (*A number of our own*)

- **Add to "Where we are" and "Wanted":** We audited all 79 results, all nine tests, and both weaker expectations and found no distinctive laboratory or cosmological number beyond ordinary low-energy physics (some tests require extra assumptions beyond it). Joint observational equivalence and a general impossibility theorem both remain open, as does whether finite-room counting rules constrain a measurable laboratory response (such as the Cohen–Kaplan–Nelson box-counting question, kept strictly as an open question).

## Consistency, independence, and the two facts in Physics I and IV (Sprint 15)

The Sprint 15 three-agent audit diagnosed Physics IV Open Problems 2, 3, and 4 across three rigor levels (program checks, a fixed-probe asymptotic free-field family, and full physical strength). None of the eleven printed clauses was pruned, no fatal contradiction among the eleven bare clauses was found, and Problems 2, 3, and 4 all remain open at full physical strength. Eight places in Physics I and IV need tighter wording:

### 22. *U* (Physics I.6) and "Change each other" (clause 0i)

- **The paper says:** What two alike things, alone, do to each other is the same however the two are described.
- **It should add:** Internal rotations and re-descriptions act **at fixed relative data**, imposing the equivariance required by *U*. Without this, real-number quantum mechanics gets in: two passing real spin-1 registers with relative velocity $\mathbf{r}$ steer each other reversibly, exchange-consistently, and $SO(3)$-covariantly via $X(\mathbf{r}) = L(\mathbf{r})\otimes T(\mathbf{r}) - T(\mathbf{r})\otimes L(\mathbf{r})$, with $L(\mathbf{r})\mathbf{v} = \mathbf{r}\times\mathbf{v}$ and $T(\mathbf{r}) = \mathbf{r}\mathbf{r}^T - \tfrac{1}{3}|\mathbf{r}|^2 I$ (vanishing on the maximally mixed partner). At $\mathbf{r} = 0$ and without other directional data, no invariant real skew generator exists (dimension $0$). Row *C*'s own conditional theorem stands unchanged.

### 23. *H* (Physics I.13), first bullet

- **The paper says:** Then everything would reach the viewpoint, against *edge*.
- **It should add the premise to check:** "If every earlier event can reach the viewpoint, all physical degrees of freedom relevant to the whole can be represented there, and their records can be brought together and compared by admissible finite operations." Without this exhaustiveness and joint-tomography premise, individual reach need not yield every question of the whole (for instance, when exterior degrees of freedom live in an inaccessible twin).

### 24. Physics I, "What was put in" / "The two facts" (ether and clause 0b)

- **The paper says:** A world with an ether breaks none of the laws.
- **It should say:** An ether can coexist with passive changes of description (if 0b merely excludes a view from outside). Whether it satisfies all the laws depends in particular on the stronger physical invariance or gauge constraint used in *S* ($(Q_A + Q_B)\ket{\Omega} = c\ket{\Omega}$), which a boost-breaking ether violates for changes of speed.

### 25. Physics I, (E) (weak vs strong readings, extending entry 10)

- **Note:** Separate three distinct properties often grouped under (E): symmetry under frame moves, absence of nontrivial certain local projections, and traciality (equal probabilities for equal-rank alternatives — strong (E), used by *edge* and *G*). On the same algebra, a tracial state (such as the boost-invariant flat state $C_+ = (I+J)/2$ on the doubled sphere) has trivial modular action and cannot carry nontrivial geometric boost or clock flow.

### 26. Physics IV, Problem 2 (*Is there a world that obeys the laws?*)

- **Update "Where we are":** For free matter without gravity, we have a fixed-probe asymptotic relativistic family (the doubled-sphere spin-1/2 CAR algebra, with no twin) where finite move chains on fixed norm-CAR probes converge for fixed masses and bounded strengths as $L \to \infty$ (though not uniformly in rapidity or beyond $t \sim \log L$), and integer-interval arithmetic certifies faithfulness across all 153 massless vacuum and 17 modified neutral blocks through $L = 16$ (general all-$L$ faithfulness remains open). Six proxy checks were tested on this family. Exact obstructions show that finite smooth 3-bracket boost closure forces Euclidean sign ($ab < 0$), and tracial strong (E) cannot share one algebra with nontrivial modular flow. We have not constructed a world with interactions and gravity.

### 27. Physics IV, Problem 3 (*Do the clauses need each other?*)

- **Update "Where we are":** No printed clause has fallen since 0h and 1b. For each of the eleven program checks we constructed an input failing only that check (with an infinite input for 0c; the checks are weaker than the full physical clauses, especially for 0b, 0c, 0g, 1a, and 2b). Two internal pieces follow from others: spatial covariance from time covariance plus all boosts for the streaming action, and "somewhere, at some moment" from "can move" in the gas motion definition. Full physical independence remains open.

### 28. Physics IV, Problem 4 (*Can the two facts be derived?*)

- **Update "Where we are":** For free matter without gravity on the doubled-sphere family, we have pairs differing in one fact: a neutral ether breaks symmetry at fixed time under the same law if 0b is read passively (without claiming persistence to arbitrarily late times), and breaking (L) over scale ratio $H$ with every scale gap bounded by $B > 1$ requires at least $k \ge \log H / \log B - 1$ interior markers (an unlimited geometric mass ladder suffices for the window proxy). Neither fact is derived or shown independent with interactions and gravity.

### 29. Physics I and IV, (L)

- **Clarifying note:** What (L) excludes is a crowd of built-in lengths with no wide gap (at least $\log H / \log B - 1$ interior markers across scale ratio $H$), not a single mass or length — since in a growing world a wide scale-free window opens below or above any finite set of fixed masses.

## Slips in the papers, now corrected

These stood in the first version of the PDFs (commit `3ca3e9c`, 25 December 2026).

- **Physics II.12, *dark*.** The proof began: "In the empty room no moment is preferred, so if one is not the last, none is." That line was withdrawn in Sprint 5, because a room can end by chance, with the same odds at every moment. The result does not need it, since it speaks of a viewpoint that goes on without end. The line is gone.
- **Physics I.16, *S*.** That the rest can read a body's *energy* uses small shifts in time. By the first correction, that part rests on *H* too, and so on both facts, (E) and (L). The same goes for energies in *relative* (I.40). Momentum, spin, center of mass and charge are not affected. Both proofs now say so, and so do Physics I and IV where they count the 30 results that need neither fact. The gray lines and the table still follow the chain.
- **Physics I, section 11.** The introduction promised nine problems. There are ten.
