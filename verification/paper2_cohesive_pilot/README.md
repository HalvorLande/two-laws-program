# How much of a continuous spacetime survives a finite record?

[Paper 2 research supplement](../../output/pdf/paper_2_continuity_and_finite_records.pdf) · [LaTeX](continuity_and_finite_records.tex) · [Cubical Agda guide](../../proofs/agda/CohesivePilot/README.md)

This pilot develops the reconstruction in [Paper 2, §3](../../papers/paper_2_the_great_occlusion.pdf). Start with a supplied smooth chart. A local instrument reports a word about an event. A pair of words certifies only those comparisons valid for every compatible pair of positions. When the instrument appends bits, previous certificates remain valid.

## Reproduce the checks

From the repository root, with Python 3.10+ (standard library), Agda 2.8.0 and the registered library `cubical-0.9`, run

```powershell
python verification/paper2_cohesive_pilot/check_jet_tower.py
python verification/paper2_cohesive_pilot/verify_records.py
python verification/paper2_cohesive_pilot/check_smooth.py
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/CohesivePilot/Arrow.agda
```

The last command imports all three new safe modules. They are independent of the 140-module Paper 1 suite. The three Python scripts also run under `python verify_all.py --geometry-only`. Run the Agda command separately. The scripts use no input files, network or random seeds. To build the PDF run `pdflatex -halt-on-error continuity_and_finite_records.tex` three times in `verification/paper2_cohesive_pilot/`.

## What each test can establish

| Question | Result | Check |
|---|---|---|
| Can a pointed infinitesimal probe be the whole guard? | Evaluating at zero defeats unrestricted Löb at the empty type. A shift works but loses multiplication. Feeding a Taylor derivative back as the guard can force the first coefficient to equal itself plus one. | [Tower argument](jet_tower.md), [exact rational example](check_jet_tower.py), [Guard.agda](../../proofs/agda/CohesivePilot/Guard.agda) |
| Does a rotation identify time with space? | A transported assignment may change with the frame. Requiring the old assignment to be fixed is an additional premise. | [Separation.agda](../../proofs/agda/CohesivePilot/Separation.agda) |
| What would force one time direction? | Given both metric signs and one invariant time orientation, a negative two-plane is impossible. The positive one-time case uses preservation of the time component's sign along the identity component. | [Arrow.agda](../../proofs/agda/CohesivePilot/Arrow.agda) checks the half-turn obstruction. [Plane tests](check_smooth.py) check polynomial identities. The connected-group argument is in §5. |
| Does the memory size determine the recovered geometry? | Two six-bit codes identify a fine label with the same probability, 1/64, but certify 49/64 versus zero of the event pairs. | [Finite decoder and amplitude tests](verify_records.py), [capacity and lower bounds](records.md) |
| Can a smooth sampler keep its old labels? | Exact dyadic halves obstruct continuity. Nested overlapping supports admit smooth probabilities, irreversible prefixes and compatible finite derivatives. | [Support, probability and derivative checks](check_smooth.py), §§6–9 |
| Is the continuum present in the records? | Prefixes plus possible paired reports at every depth give a topological quotient. Prefixes alone do not supply the contact relation. | §9 proves the all-depth result. The finite test checks endpoints through depth nine. |

## Three different experiments

1. **Two independent events.** Each local record has at most $M$ messages. With independent uniform events and zero false comparisons the optimal probability of declining is $\Theta(M^{-1/2})$ in the supplied null square and $\Theta(M^{-1/4})$ in the supplied four-dimensional Minkowski box. The [analytic argument](records.md) includes a fixed quantum readout and an error-sensitive lower bound. The [ensemble entropy crossover](../paper2_public_ledger_capacity/DERIVATION.md) is a separate quantity.
2. **One event recorded twice.** The instruments use independent randomness at one unchanged input with a full-support prior. Simultaneous positive probability detects contact of the closed cells for the chosen widths. Repeating an already stored bit cannot do this. Full-support noise destroys an exact support test.
3. **One laboratory refining a record.** At resolution $n$, each coordinate has $n$ recorded bits. The formula $w_n=2^{-n}(1+c-c2^{-n})$ with $c=1/16$ leaves overlap $c2^{-2n-1}$ for the next split. Smooth child weights add to the parent weight. Summing sibling weights and truncating the Taylor expansion commute at every finite order. The number of bits, the order of differentiation and elapsed physical time are independent parameters.

The smooth code uses conservative closed-box comparisons. Its exact integrated coverage in the four-dimensional box is about 19.46%, 54.55% and 77.16% at 8, 12 and 16 bits per event. Integration checks the plateau condition through depth four. The program computes rational masses and squared-distance distributions before rounding. Its derivative comparisons use floating point. The asymptotic results rely on proofs.

## Scope

The old theory contributes hypotheses about cohesion, the guarded shift, modal roles, public confluence and half-densities. The [fixed-jet interface](../../proofs/agda/Wall1/FixedJet.agda) is tested separately on infinitesimal shape in §3. The ordinary Cahiers semantics and the univalent tower calculation are separate models. No proof here derives the smooth site, observer chart, physical clock, quantum measurement, metric or spacetime dimension from the two laws.

The [calibration experiment](../paper2_chart_free/README.md) removes the shared chart. It charges for optical alignment and tests which comparisons survive when shared receivers stay in service.
