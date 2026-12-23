# Plan: two transfer probes (frozen 23 December 2026, before the confirmatory run)

Development used task seeds from 310000 up. Confirmation uses 64-bit seeds starting at 320000 x 100000, which no development run
touched. Everything here concerns small networks on finite tables. No independent reviewer read the design.

## Step 1. Are the probes well posed?

**What the proofs say.** `ProbeIsolation.agda` proves that a prober that has seen neither side of a swap cannot tell it from the
identity. So telling every single swap (and the identity) apart needs 2^K-1 point probes in the worst case. `OrbitBlockImprimitivity.agda` proves that
words over complement-commuting generators keep commuting. The 1+ceil(log2 K) figure and the extra frame bit are counting facts for
chosen examples and for a receiver that must answer every query exactly.

**Probe 1 as written is partly ill posed.**
- No learner can know an exception it has not seen, so failure there is certain, and ordinary unseen accuracy hides it (2 inputs of 2^K).
- The two numbers are not comparable: one is for chosen examples, the other is the worst case including "no swap". With random
  examples and a swap known to exist, the best learner succeeds half the time after 1-sqrt(1/2) = 29.3% of the domain.
- "Grok one and not the other" is certain for a hidden exception: nothing in the data points to it.
- *Not* guaranteed: (a) how many random examples a network needs for the rigid rule compared with the optimum; (b) whether it
  completes a half-shown swap (f(a)=g(b) seen, f(b)=g(a) hidden), which a learner that knows exceptions are swaps can do;
  (c) whether a shown exception damages the rule nearby; (d) whether generalization is delayed.
- Repair: measure (a) to (d). If a network never completes, it must see both sides, so exact recovery cannot reach 50% before
  sqrt(1/2) = 70.7% of the domain. This is a parameter-free floor. Spillover can only push it higher.

**Probe 2 as written is ill posed in three ways.**
- Adding a generator is already a discrete change, so any difference is a "jump".
- "One extra bit" is a statement about codes in bits. One real number can hold any number of classes, so real width need not move.
- For a network with every answer right, output rank is set by the answer table, so its increase is certain.
- The extra bit is caused by a doubling of distinguishable frames, not by group size. Exact enumeration (`p2_groups.py`): at K=3 the
  antipodal swap takes the group from 48 to 384 elements with 24 classes throughout. A relabelled copy of the *same* 48-element group has 48.
  At K=2, relabelled sets can break complement and still have 4 classes, because another hidden symmetry survives. So "breaks
  complement" alone does not force a bit: what counts is the part of the frame group that commutes with every generator.
- Repair: cross symmetry with class count. Sets are relabelled by h, which keeps the abstract group, its order, all cycle types and the
  number of generators. `keep` uses h that commutes with complement, `break` uses a random h. Frame lists are chosen so that both
  kinds occur with 24 and with 48 distinct classes (192 and 384 at K=4). `large` adds the antipodal swap before relabelling.
- For a real discontinuity test, turn a dial: weight eps on the queries that need the extra bit, under an explicit price
  lambda x (sum of squared weights). The theorem demands the bit for every eps>0. A priced learner may not take it.

## Step 2. Confirmatory runs and predictions

Probe 1: one hidden layer, 128 ReLU units, AdamW 3e-3, decay 0.1, 3000 full-batch steps. 24 fresh tasks per cell. `m50` is the number of
random examples at which half the networks are right on the whole domain (monotone fit, log-m interpolation, bootstrap over tasks).
Controls: lookup (one-hot inputs), untrained, linear, literal selector (right symmetry), swap-aware (both sides supplied when either is seen),
and the Bayes-optimal chance of recovery computed on the same samples.

| # | Prediction | Fails if |
|---|---|---|
| 1a | Rigid rule, K=4..10: selector m50 is within a factor 1.35 of the optimum at every K. MLP m50 is over 4 times the optimum at K=10 and its log-log slope in K (K=5..10) has a 95% interval above the optimum's | any part false |
| 1b | Half-shown swap: hidden partner gets the swapped answer in at most 2% of networks, pooled over K=5..9. Also with up to 48 complete swaps shown as evidence, and after 20,000 steps | any over 2% |
| 1c | Exact recovery of rule + swap: m50/2^K is at least 0.70 at every K=6..9 and in [0.68, 0.82] at K=9 | outside |
| 1d | Spillover: with one side shown and half the domain in training, error at Hamming distance 1 from the exception is over 10% at K=7 and smaller at K=9. At distance 3 it is under 2% at K=8 and 9 | any part false |
| 1e | No strong grokking of the rigid rule: under 10% of networks have unseen accuracy under 50% when training is first fitted, later reach 95%, and take at least 5 times as long | 10% or more |

Probe 2: frame table -> bottleneck of width w -> 32 ReLU units (64 for bits) with the query added -> softmax over states. AdamW 5e-3, decay 0.01,
3000 steps. `w*` is the smallest tested width with at least 99% of all answers right. The unit is the relabelling h (16; 8 for bits and K=4).

| # | Prediction | Fails if |
|---|---|---|
| 2a | K=3, real width: doubling classes at fixed symmetry raises mean w* by at least 1. Breaking symmetry at fixed classes changes it by less than half as much. The larger group does not raise it | any part false |
| 2b | K=3, bits: 24 classes reach 99% at the bound of 5 or at 6 (median). 48 classes need at least 8 (median), 2 over the bound, with symmetry kept or broken | any part false |
| 2c | K=3, w=16: hidden effective rank (weighted by outgoing norm, so rescaling cannot change it) rises by a factor of 1.0 to 1.3 when classes double, and by less than 10% with symmetry at fixed classes | outside |
| 2d | K=4, w=10, 128 units: accuracy falls with class count and also with broken symmetry at fixed count | either interval includes 0 |
| 2e | Dial, K=3, lambda = 1e-5, 3e-5, 1e-4: mean sign use S rises gradually (no step over 0.5 between eps values a factor 1.78 apart), and the eps where S=0.25 scales as lambda^b with b in [0.75, 1.25] | either false |

Intervals are 95% bootstraps over tasks or relabellings. Failed or non-fitting networks are counted, not dropped.

---
**Amendment 1 (23 December 2026, after probe 1, before any probe 2 result existed).** The first probe 2 run crashed in its first batch, which mixed
24-frame and 48-frame tables. `confirm.py` now batches equal frame counts together. Settings, seeds, tests and thresholds are unchanged. `FROZEN.sha256`
holds the hashes from before this change. `recheck.py`, an independent recomputation, was also added and is not a registered test.

**Amendment 2 (23 December 2026, after the results).** The plan treats every random relabelling as giving 48 classes at K=3. That is wrong: 12 of the 105
possible images of complement are other symmetries inside the frame group, and those sets keep 24 classes. It happened for 2 of 16 relabellings
(numbers 0 and 11, so 1 of the 8 used for bits). The registered analysis keeps them. A post hoc analysis drops them.
