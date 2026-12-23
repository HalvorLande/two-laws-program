# Prior work: compute-budgeted allocation over context-mixing predictors

## Answer

**Every ingredient is known.** A sceptical reviewer would call this *a cost-aware rested rising bandit (online model selection under a per-round compute budget) applied to PAQ-style context mixing*.

| Ingredient | Known as |
|---|---|
| Run few predictors | limited advice / budgeted experts |
| Train few predictors | budgeted self-learning experts; HEROS |
| Extrapolate over what remains | HAMLET; best-model identification; rising bandits |
| Gain per unit cost | cost-greedy submodular scheduling; learning-progress bandits; value of computation |
| Freeze or sleep | freezing/sleeping experts; freeze-thaw |
| Skip models for speed | PAQ7, Nacrith, cmix-neif |

**Not found in this search:** one online rule, inside a lossless compressor, choosing run/train/freeze per predictor by *leave-one-out mixture gain*, *extrapolated over the remaining file*, *per counted operation*, under a *hard per-byte cap*. Short search, not a novelty claim.

**Likely objections**
- Compressors already skip models. Beat a match-length rule, a confidence gate, and a static greedy-chosen set at equal operations.
- Extrapolation must beat the same allocator using current gain only.
- Count the allocator's own operations (HEROS: about 18% of cost in one setting).
- Leave-one-out gains interact; I found no proof of submodularity, so assume no greedy guarantee.
- Rising-bandit guarantees need concave curves; drifting files may violate this.

## Opened

Read through a fetch-and-summarise tool; check wording before citing. F = full text, P = partial, A = abstract, R = README/source.

| Source | What it does | Relation |
|---|---|---|
| [PAQ7 source](http://www.mattmahoney.net/dc/paq7.cpp) R | Long match or image: most other models neither run nor update | Fixed-rule skipping |
| [cmix-neif-2.0](https://github.com/sgyorgy/cmix-neif-2.0) R/P | Confident bits skip mixer cascade, SSE and bit-LSTM; saved time buys capacity | **Closest compressor**; no projected-gain allocator seen |
| [cmix-neif-brainfreeze](https://github.com/RileyLeff/cmix-neif-brainfreeze) R | Hand-prunes models, bits lost versus hours freed | Same trade, offline |
| [Nacrith](https://arxiv.org/html/2602.19626v1) F | N-gram entropy below threshold skips LLM | Threshold, no budget |
| [TRACE](https://arxiv.org/abs/2203.16114) A | Controller reduces parameter updates | Train-skipping |
| [ZPAQ algorithm](https://github.com/kaitz/zpaqf/blob/master/doc/The-ZPAQ-Compression-Algorithm.md) F | Level, compressibility, type pick block models | Pre-coding selection |
| [Mixing patent](https://patents.google.com/patent/US20180269897A1/en) P | Forward-selects 8 of 552 models; may rerun in background | Marginal gain, not per cost |
| [PAQ8 analysis](https://ar5iv.labs.arxiv.org/html/1108.3298) F, [gated linear networks](https://ar5iv.labs.arxiv.org/html/1712.01897) P, [cmix](https://www.byronknoll.com/cmix.html) F | Only selected mixer weights update | Gates weights, not predictors |
| [Bicriteria LZ77](https://arxiv.org/abs/1307.3872) A | Minimum size under decompression-time bound | Budgeted compression, offline |
| [Limited advice](https://proceedings.mlr.press/v32/seldin14.html) A | Query M of N experts, or pay per observation | Run decision |
| [Budgeted experts](https://www.satyenkale.com/pubs/budgeted-prediction-with-expert-advice/) A | Unequal costs, per-round cap | **Closest budget model** |
| [Self-learning experts](https://arxiv.org/html/2510.22654v3) P | Train at most M per round; needs known regret envelopes | **Closest theory**; deploys one expert |
| [HEROS](https://arxiv.org/html/2509.18962) F | Trains k models, prefers cheap near-best | **Closest system**; evaluates all, no forecast |
| [Kernel selection](https://mlanthology.org/mlj/2022/li2022mlj-worstcase/), [model selection](https://proceedings.mlr.press/v19/agarwal11a.html), [knapsack bandits](https://arxiv.org/abs/1305.2545) A | Guarantees under time, compute or total budgets | Theory |
| [HAMLET](https://ar5iv.labs.arxiv.org/html/2001.11261) F | Ranks learners by curve projected to remaining time | **Closest extrapolation**; no ensemble |
| [Best-model rested bandit](https://arxiv.org/html/2012.03522) P | Fits power-law loss curves | Same idea |
| [Rising bandits](https://arxiv.org/html/2212.03798) P | Optimistic projection; concavity needed | Theory |
| [Freeze-thaw](https://arxiv.org/abs/1406.3896), [Hyperband](https://arxiv.org/abs/1603.06560) A | Pause/resume; early stopping | Offline tuning |
| [Curriculum bandit](https://ar5iv.labs.arxiv.org/html/1704.03003) F | Learning progress divided by processing time | Same ratio, picks data |
| [Compression progress](https://arxiv.org/abs/0812.4360) A, [2026 follow-up](https://arxiv.org/html/2605.14831) P | Progress as reward; past predicts future if recent | Motivation |
| [Online submodular](https://mlanthology.org/neurips/2008/streeter2008neurips-online/) A | Online time allocation across activities | Greedy theory |
| [Selecting computations](https://arxiv.org/html/1711.06892v3) F | Decision gain minus compute cost | Value of computation |
| [Freezing and sleeping](https://arxiv.org/abs/1008.4654), [fixed share for HMMs](https://arxiv.org/abs/1008.4532) A | Track experts that themselves learn | Freeze semantics |
| [Sleeping Bayes](https://neurips.cc/virtual/2012/poster/3562), [context tree switching](https://arxiv.org/abs/1111.3182) A | Specialists; switching | Loss tracking, not compute |

## Not opened (search extracts only)

- Herbster and Warmuth, *Tracking the best expert*; Freund et al., *Predictors that specialize*.
- Russell and Wefald, *Principles of metareasoning*.
- SpeedBoost: gain per unit cost.
- Rate-distortion-complexity control in video encoders.
- OMS-MAB: bandit updates one learner under drift.
- encode.su thread 3337: disabling PAQ8 submodels during good matches.
