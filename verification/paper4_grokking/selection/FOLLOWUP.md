# Follow-up decisions after the first scores

14 December 2026. The primary rule-choice hypothesis failed. Outgoing-weighted rank and global parameter norm differed in just 2 of the 16 cells, each involving a tie. Their close scores do not settle which is the better predictor.

## Disagreement test

Keep the same architecture, training budget and forecast procedure. Screen every combination of orders (1,2), (1,3), (1,4), (2,3), (2,4), (3,3), (3,4) and B scales 1.25, 1.5, 1.75, 2.5, 3, 5, 6. These 49 settings are new. Use the original four paired reference seeds to compute the two predictions. Enumerate starting at index 100 so no ambiguous seed repeats. Freeze the whole screen before fitting any new ambiguous learner. Evaluate every valid cell where weighted rank and norm differ, including ties. Report strict opposite calls separately. Score the original per-cell absolute errors and report norm error minus weighted error. No evidence about unselected cells is claimed. This comparison was chosen after reading the first scores.

## Matching repair

None of the 60 first attempts met the 2% bound on diagnostic energy. Simple random samples removed too little energy. Retain all original results. Conduct a separate exploratory analysis at step 5000 in the same A and D models. Keep targets, way of replacing neurons, endpoints, count of controls and 2% bound fixed. Change the control sampler only.

Start each of 16 candidate masks from an independent uniform size-64 draw. Use single swaps to approach the target energy. Randomize among up to 32 best improving swaps per iteration. Stop at 0.5% error or when no improvement or after 256 swaps. Reject duplicates and the exact target mask. Allow up to 256 attempts. Require 16 distinct matches within 2%. Report the fraction of shared units between targets and controls. High overlap limits discrimination. Use diagnostic inputs alone to choose every mask and the original frozen models for scoring. No claim of independent confirmation.
