# Research priorities after Paper 1 v1.2.0

**13 December 2026 · Recommendation for the next four weeks**

Start with [Paper 4](papers/paper_4_the_ladder_and_the_loss.tex#L175) and a deliberately narrow test of [Liam’s proposal v1.1](research_proposal_liam_grokking.tex#L199). Can a measurement of compression made **before** generalization improve a forecast of **when** generalization will occur? A clean negative result would be informative. It would constrain a concrete reading of efficient novelty while leaving the regulative law intact.

This is a research decision and pilot design. No training or preregistration has been performed.

| Direction | Credible one-month result | What would change our assessment? |
|---|---|---|
| 1. Paper 4 | A reproducible modular-addition baseline, a precise coding comparison and an out-of-sample forecast pilot | Compression improves predictions over the strongest rival on unseen settings, or fails a prespecified improvement test. |
| 2. Paper 3 | A common geometry and a decoder audit for the two threshold estimates | Either the coefficient is stable under the justified measurement choices or two admissible choices give different thresholds. |
| 3. Wall 1 | A proof or countermodel for one verified, universe-polymorphic public use | Every equivalent verification needs an unrepresented grammatical operation, or a licensed alternative eliminates the proposed debt. |

The ranking weights the chance of resolving a consequential question in one month, the clarity of the negative result and the ease of independent reproduction. Paper 3 offers the sharpest potential physical prediction, with the greatest dependence on an unchosen measurement model. Wall 1 remains the most direct foundational test, with a substantial proof obligation even for one client.

## 1. Paper 4

### Separate a coding crossover from delayed learning

Fix a common prefix code and two fixed predictors $f,s$. Write $K_i$ for the cost in bits of identifying predictor $i$ and $D_i$ for its expected log loss in bits per observation under a fixed distribution. For an ideal two-part comparison on $n$ observations, $L_i(n)=K_i+nD_i$. Subtraction gives

$$
L_s(n)<L_f(n)\quad\Longleftrightarrow\quad n(D_f-D_s)>K_s-K_f.
$$

When both differences are positive, the threshold is $n_*=(K_s-K_f)/(D_f-D_s)$. The dimensionless ratio of cumulative savings to extra fixed burden crosses one. If the structured predictor is already cheaper and has lower loss, it wins for every positive $n$. The static model then predicts no delayed crossover at all.

This is a restricted MDL calculation. It identifies which assumptions a stronger theorem would need. Repeating epochs on a fixed training set does not create $n$ independent fresh observations. A claim about grokking time needs an additional account of the search for the structured solution. Effective rank, weight norm and bit length must be kept distinct.

### Pilot and decision rule

1. **Week 1.** Reproduce addition modulo 97 with a one-layer transformer and a two-layer MLP following the [baseline proposal](research_proposal_liam_grokking.tex#L308). Save data partitions, configurations, checkpoints and seed assignments. Test relabeling and metric computations on synthetic lookup and structured controls.
2. **Week 2.** Freeze the pilot's forecasting protocol before the evaluation runs. Separate training pairs, a diagnostic probe for computing features, and an outcome split used only for scoring generalization. The revised [leverage proxy](research_proposal_liam_grokking.tex#L195) uses diagnostic loss. Keep outcome examples separate and include current diagnostic loss in the rival model.
3. **Week 3.** Use the [capacity grid](research_proposal_liam_grokking.tex#L321) to select a feasible subset with several regularization strengths and training fractions. Reserve whole settings and fresh seeds. Run at least five seeds per chosen setting if resources permit. Do not split adjacent checkpoints of one run across fitting and evaluation. Include failures to fit and runs that never generalize.
4. **Week 4.** At fixed checkpoints, forecast the first sustained 90% outcome accuracy crossing within a fixed future window. Prespecify the training-fit condition, minimum delay, persistence, window, censoring and improvement threshold. Treat the 50% crossing as secondary. Use the same forecast model with and without a prespecified compression feature, such as trailing change in effective rank. Compare against time, settings, training and probe losses, weight norm, gradients, margin and the task-specific Fourier baseline. Also test leverage and burden separately before attributing an effect to their ratio.

Score a probability forecast with the mean squared difference between probability and event indicator on fully observed windows. Keep right-censored runs in the time-to-event analysis. Report uncertainty across independent runs and settings, with no checkpoint-level pseudoreplication. A run with no event by the training limit has an unknown later event time. It gives valid negative labels for fully observed earlier windows.

The decision is whether the added feature improves the held-out score by a practically meaningful amount set **before** evaluation. If the improvement vanishes after including probe loss, norm or Fourier features, report the failure of that precursor. If uncertain, report the interval and avoid a directional claim. Even a positive pilot establishes neither causality nor transfer. Those require the [intervention and cross-domain tests](research_proposal_liam_grokking.tex#L325) and the proposal's [immutable registration](research_proposal_liam_grokking.tex#L342) before headline sweeps.

## 2. Paper 3

The [horizon calculation](papers/paper_3_the_two_sides_of_the_turnstile.tex#L155) uses $R_{\min}=\max(a,\Delta x)$ for the strain proxy and $R=\Delta x/2+2a$ for a tight-diamond area estimate. The [SNR script](verification/paper3_horizon_turnstile/verify_snr_cutoff.py#L83) inserts 85 into its comparison. It does not infer that number from a decoder. These are different assumptions about what is measured.

Fix the geometry, the two branch states $\rho_0,\rho_1$, their priors, the accessible modes and the noise channel first. For each allowed measurement $\{E_y\}$ compute the actual channel $p(y\mid b)=\operatorname{tr}(E_y\rho_b)$. Choose the decision loss or target error explicitly. For equally likely binary labels, one full bit of mutual information requires zero conditional entropy. A squared signal-to-noise ratio of one alone supplies no such implication. Test sensitivity to the admissible measurement class before quoting a unique mass. Two justified choices with different optimal thresholds would expose the missing physical premise.

## 3. Wall 1, if resumed

The [access result](proofs/agda/Wall1/Opaque.md) answers the finite question. Resume at the level of a verified public judgment polymorphic in a small type or display, with no chosen implementation or unlicensed lowering of the universe. Require a derivation of essential use at a context projection, a proof that the relevant polarity survives equivalent presentations, and certified absence of an existing interface. Feed that evidence to the [contextual compiler](proofs/agda/LawV2/ContextualInternalizationAndCensus.agda#L138) and check the [CL5 bridge](proofs/agda/LawV2/SelfContainmentGenerativity.agda#L481). A uniform implementation from existing public fields would defeat this proposed activation. Keep that outcome available from the beginning.
