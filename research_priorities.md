# Research priorities after v1.2.0

**13 December 2026 · Recommendation for the next four weeks**

Start with [Paper 4](papers/paper_4_the_ladder_and_the_loss.tex#L175) and a deliberately narrow test of [Liam’s proposal v1.1](research_proposal_liam_grokking.tex#L199). Can a measurement of compression made **before** generalization improve a forecast of **when** generalization will occur? A clean negative result would be informative. It would constrain a concrete reading of efficient novelty while leaving the regulative law intact.

This is a research decision and pilot design. No training or preregistration has been performed.

| Direction | Credible one-month result | What would change our assessment? |
|---|---|---|
| 1. Paper 4 | A reproducible modular-addition baseline, a precise coding comparison and an out-of-sample forecast pilot | Compression improves predictions over the strongest rival on unseen settings, or fails a prespecified improvement test. |
| 2. Paper 3 | [Horizon comparison and one-bit causal test complete](verification/paper3_horizon_turnstile/README.md). Keep the engineering question separate. | A concrete receiver, with a loss budget and causal return path, attains a quantified fraction of the ideal recovery. |
| 3. Wall 1 | A proof or countermodel for one verified, universe-polymorphic public use | Every equivalent verification needs an unrepresented grammatical operation, or a licensed alternative eliminates the proposed debt. |

The ranking weights the chance of resolving a consequential question in one month, the clarity of the negative result and the ease of independent reproduction. Paper 3 now gives model-dependent rates and bounds. A physical detector proposal would be needed to assess experimental feasibility. Wall 1 remains the most direct foundational test, with a substantial proof obligation even for one client.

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

The [fixed-state audit](verification/paper3_horizon_turnstile/decoder.md) meets the comparison criterion. For one calibrated coherent pointer at $R=\Delta x$, the optimal single-quadrature receiver needs 26.79% more mass than the optimal unrestricted measurement at 10% error. With only reflection-invariant effects, the label is inaccessible at every mass. The [area calculation](verification/paper3_horizon_turnstile/area_tail.md) independently rules out 85 as a universal limit. The [two-page summary](output/pdf/paper_3_decoder_audit.pdf) explains the correction to Paper 3.

The [tidal readout](verification/paper3_horizon_turnstile/tidal_channel.md) now derives the signal and vacuum covariance for a prescribed detector with a recoiling source. The [pulse bounds](verification/paper3_horizon_turnstile/window_bound.md) show the dependence on finite sampling time. With the same 90% readout accuracy the source can be restored perfectly during the hold, or recovery can be limited by a [lost copy](verification/paper3_horizon_turnstile/record_recovery.md). [Radiation from opening and return](verification/paper3_horizon_turnstile/escaped_radiation.md) gives a separate switching-dependent loss. See the [two-page recording brief](output/pdf/paper_3_tidal_recovery.pdf).

The [collector](verification/paper3_horizon_turnstile/collector.md) and [finite-cut calculation](verification/paper3_horizon_turnstile/horizon_cut.md) answer two different access questions. Previously intercepted radiation can restore the source phase. Once the original pulse is missed, even unlimited later control removes only a bounded amount of the exponent for these histories. [Uniform acceleration](verification/paper3_horizon_turnstile/rindler_spectrum.md) and [de Sitter](verification/paper3_horizon_turnstile/curved_horizon.md) have positive late rates. The [Schwarzschild result](verification/paper3_horizon_turnstile/schwarzschild_rate.md) covers a specified external tide at low frequency. See the [two-page comparison](output/pdf/paper_3_horizon_access.pdf).

The [one-bit causal check](verification/paper3_horizon_turnstile/verify_causal_locality.py) matches histories through recombination. Only the lab that receives a useful report later improves from 0.803265 to 0.849107 in recovered Bell overlap. The ideal relay does not establish a material detector or a local collapse criterion. This closes the planned comparison for [Paper 3 v1.2.0](papers/paper_3_the_two_sides_of_the_turnstile.pdf). Prioritize the prospective Paper 4 pilot before extending this model.

## 3. Wall 1, if resumed

The [access result](proofs/agda/Wall1/Opaque.md) answers the finite question. Resume at the level of a verified public judgment polymorphic in a small type or display, with no chosen implementation or unlicensed lowering of the universe. Require a derivation of essential use at a context projection, a proof that the relevant polarity survives equivalent presentations, and certified absence of an existing interface. Feed that evidence to the [contextual compiler](proofs/agda/LawV2/ContextualInternalizationAndCensus.agda#L138) and check the [CL5 bridge](proofs/agda/LawV2/SelfContainmentGenerativity.agda#L481). A uniform implementation from existing public fields would defeat this proposed activation. Keep that outcome available from the beginning.
