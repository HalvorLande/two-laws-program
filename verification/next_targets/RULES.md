# Shared rules for the 23 December targets

1. Write only inside your own folder under `verification/next_targets/`. Change nothing else in the repository. No commits,
   branch switches, stashes or pushes. Another session owns `verification/paper4_grokking/reach/`: do not write there or stop its jobs.
2. Halvor's two newest commits are on `origin/main`, not on this branch. Read them with `git show origin/main:<path>`.
3. Install and download nothing. Python 3.11 with torch, numpy, scipy, sklearn, numba, matplotlib; clang, rustc; Lean 4 without Mathlib. No Agda or LaTeX.
4. At most 3 CPU threads for your target in total, subagents included. The machine is shared.
5. Write `PLAN.md` (question, metric, pass and fail thresholds, seeds) **before** any confirmatory run. Never edit it afterwards; add dated
   amendments. Use fresh seeds or fresh data for confirmation. Label everything else exploratory. Count failed runs.
6. The unit of replication is the setting, seed or document, never the checkpoint or byte. Give intervals. Report nulls as plainly as wins.
7. Try to break your own result before reporting it: a control that should fail, an independent recomputation, the strongest cheap baseline.
8. Separate proved, computed, measured and conjectured. A result about networks, compressors or toy worlds is not evidence for the physics.
9. Finish with `README.md`, one page: answer first, headline numbers, limits, exact commands. Save raw results as JSON (keep the folder under 20 MB).
