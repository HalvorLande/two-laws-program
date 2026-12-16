# Paper 3 | Which gravitational records survive recovery?

[Local certification](../finite_reports/README.md) adds a target-dependent check to [the causal relay](verify_causal_locality.py). At the common record the three scenarios agree on attainability of 0.80 and exclusion of 0.85. They disagree at 0.83. The test checks both equality boundaries and all nonempty subsets of scenarios.

**The answer depends on two times.** Increasing the time between splitting and recombination can produce more radiation that distinguishes the paths. Increasing the time allowed for recovery can give the observer more control over records already produced. They are different operations. For the mirror source studied here, even the best correction begun after recombination cannot cancel the persistent horizon models' growth with the hold. For a fixed finite history the residual coherence is nonzero.

[Two-page comparison](../../output/pdf/paper_3_horizon_access.pdf) · [Paper 3 v1.2.0](../../papers/paper_3_the_two_sides_of_the_turnstile.tex) · [Earlier decoder audit](decoder.md) · [Tidal detector and recovery](tidal_channel.md)

## The common experiment

Use two reflected mass histories in linearized gravity. The mass $m$ reaches $+d/2$ or $-d/2$, with a recoiling support mass $M=10m$. The apparatus returns to its initial configuration. Use the same proper-time profile for all cases, with one ramp lasting $T$, a stationary hold $H$, and a return lasting $T$. The first unequal mass moment is an octupole. The pulse is smooth enough that the free radiation has finite norm. Use $m=m_P$, $d=1\,\mathrm{mm}$ and $cT/d=100$ for numerical examples. This is a specified, highly idealized family. Forces holding the states in place differ across spacetimes. The notes give those assumptions explicitly.

Compare the two conditional coherent field states using their squared displacement $N=-2\ln V$, with $V$ the visibility after tracing out the field. Give the lab an unknown path qubit entangled with a reference. Let $N_{\rm res}$ be the squared distance of that displacement from the real space of field profiles the lab can control. For this free-field access model the optimal recovery obeys

$$
\lambda_{\rm opt}=e^{-N_{\rm res}/2},\qquad
F_{\rm rec}=\tfrac12(1+\lambda_{\rm opt}).
$$

The first quantity is the recoverable phase multiplier. The second is the best overlap with the original Bell state. $N$, $1-\lambda_{\rm opt}$ and $1-F_{\rm rec}$ are three different quantities. None is a number of classical bits.

## 1. Catching a record versus acting after it has passed

**Pre-positioned collectors.** The [collector derivation](collector.md) gives a phase measurement that reveals no branch label. Conditional phase feedback restores the unknown state. It also gives a commuting observable that proves the optimality of the real-subspace projection for general operations within the specified algebra. The argument does not factor the vacuum into independent temporal bins.

In a far-zone model of three angular sectors at 20, 40 and 80 metres, the ideal recoverable coverage reaches 39.75%, 91.29% and 100% at deadlines of 134.4, 267.9 and 534.7 ns after opening. At 90% uniform efficiency, all reports still leave 10% of the original $N$. These are timings of an illustrative array, without any claim that existing hardware can measure the required quadratures. Launch after the wavefront has passed cannot catch those same rays in free space.

**Only later control.** Grant an observer who missed the pulse every real outgoing field profile between two later cuts. This is a generous upper bound on what a constrained actuator can repair. The [finite-cut calculation](horizon_cut.md) uses [optimal horizon purification](https://arxiv.org/pdf/2501.04773#page=6) and the [operator-algebraic information and decoherence framework](https://arxiv.org/abs/2512.20754). The finite-deadline extension maps the interval by a Möbius transform. It uses the signed waveforms, including their phase, with branch-independent propagation delays accounted for per generator.

With $H=T$, allowing all future correction immediately after closure removes about **18.43 parts per million** of $N$ in free space. For the illustrative Rindler and de Sitter cases at $k=1$ it removes **3.585 and 1.511 parts per million** respectively. Starting later can only decrease the gain. These are fractions of a small exponent, not absolute changes in probability. A pre-positioned collector and a later pulse are different access models.

## 2. Which records continue to grow?

Let $k=\beta T$, with $\beta=a_{\rm acc}/c$ for the accelerated source and $\beta=c/R_{\rm dS}$ for the central de Sitter source. Write $q=m/M$, $J=2m(1-q^2)(d/2)^3$ and $B=2GJ^2/(945\hbar c^7)$. In the first three rows the slope is the limit of $N/H$ as $H$ grows, **also after the best post-return correction** with no prior collection.

| Geometry and state | Late slope | Why |
|---|---:|---|
| [Inertial Minkowski vacuum](escaped_radiation.md) | $0$ | A finite switching contribution survives. Its magnitude at fixed $H/T$ scales as $T^{-6}$. |
| [Uniform acceleration in Minkowski vacuum](rindler_spectrum.md) | $148 B\beta^7/\pi$ | The support needed to maintain the specified proper density adds a second angular component. |
| [Central geodesic in de Sitter, Euclidean vacuum](curved_horizon.md) | $36 B\beta^7/\pi$ | The outgoing third-order profile has a nonzero plateau on the horizon. |
| [Far Schwarzschild hole, regular equilibrium horizon](schwarzschild_rate.md) | $160 GJ^2 r_g^5/(3\pi\hbar D^{12})$ | Leading horizon term for a prescribed tide at distance $D\gg r_g=GM_{\rm BH}/c^2$. The finite-cut bound there uses the slow-response model only. |

The accelerated and cosmological results were obtained from the local tidal correlations and checked against the retarded horizon profiles. At equal horizon frequency the de Sitter slope is $9/37$ of this supported Rindler slope. The ratio depends on the choice of accelerating stresses. A constant temperature alone leaves the coupling unspecified.

**Why later control cannot undo the slope.** For this pulse the correction to $N$ is bounded uniformly in $H$ by a constant times the common source prefactor $B/T^6$. The proof uses the vanishing affine moments of the signed outgoing data. A bounded correction preserves any term growing linearly in $H$. For large intervention delay $sT$ and a fixed pulse, the maximum remaining improvement falls as $s^{-8}$ in inertial space, $e^{-6ks}$ in the matched Rindler case and $e^{-8ks}$ in de Sitter. These are distinct from the growth rates with hold time.

**A useful order-of-limits test.** Keep a nonzero mass difference signal, a fixed ramp, and no original collector. Take an ideal persistent nonzero $\beta$ first and let the hold grow without bound. Then $\lambda_{\rm opt}\to0$. Take $\beta\to0$ first at a fixed finite hold. Both horizon models approach the inertial result, where even an infinite hold leaves $\lambda_{\rm opt}>0$. The limits do not commute. This is a statement about ideal stationary backgrounds. It licenses no infinite-duration extrapolation for an actual apparatus.

## 3. Size of the effect

At $k=1$ the illustrative acceleration is about $9\times10^{17}\,\mathrm{m\,s^{-2}}$ or the cosmological radius is 0.1 m. Even in these extreme examples $N$ at $H=T$ is only about $1.55\times10^{-10}$ and $1.38\times10^{-10}$ respectively, compared with $1.30\times10^{-10}$ for the inertial history. The horizon contribution can be hidden beneath the opening and return.

* At the radius $1.65\times10^{26}\,\mathrm m$ used in Paper 3, the de Sitter **late slope times one expansion time** is $7.36\times10^{-179}$ for the benchmark. It excludes the switching contribution.
* For a far Schwarzschild example with $r_g=15$ km and $D=100r_g$, the leading applied-tide horizon term gives $dN_H/dH\simeq1.82\times10^{-63}\,\mathrm{s}^{-1}$. The full fast-ramp scattering solution and radiation to infinity are excluded. This extra example has a narrower scope than the first three.

In the linear-growth regime a fixed operational loss target $N_{\rm res}=N_*$ would give a characteristic mass proportional to $H^{-1/2}$ at fixed geometry and support ratio. A positive late slope does not provide a time-independent sealing mass. Nor does a nonzero record imply a full bit or a breakdown of unitary evolution.

## 4. Can the eventual existence of a horizon decide a past seal?

Consider two experiments with the same initial state and the same acceleration, source motion and local couplings through recombination. Only afterward does one lab stop accelerating while the other continues forever. The first has no permanent acceleration horizon. The second does. At closure the state in their common history is identical. For any earlier record effect $E$ its probability is $\operatorname{tr}(E\rho)$ in both continuations, since the later trace-preserving operations have adjoints that fix the identity. In the prescribed-source model a common later drive also leaves the field displacement difference unchanged. This argument compares *the same past* in a single background. It does not equate different spacetimes with different vacuum correlations.

The two observers can have different future access. Stopping acceleration, however, does not make a missed light ray return. Even a no-horizon lab can fail to recover. Conversely, prior collection can change the record that would reach a horizon. The evidence supports an observer-relative loss of control. The existence of an eventual event horizon alone cannot decide an earlier local outcome in a causal model.

**[One-bit causal test](verify_causal_locality.py).** A pre-armed relay receives a phase signal and sends a single bit along $t-X=5$ in units $c=a_{\rm acc}=1$. The coasting lab at $X=0$ receives the report at proper time five. The continuously accelerating lab has $t-X=1-e^{-\tau}<1$ and never receives it. With $N=1$ and contrast $0.8$, the optimal Bell overlap is 0.803265 for both until receipt. Only the coaster then improves to 0.849107. Dropping the report or making it uninformative removes the improvement. This is one ideal matched mode with a bounded readout. It tests the limit on using the actual future as an input to a local decision in [Paper 0, Definition 5](../../papers/foundations_reality.tex#L324).

## Reproduction and relation to Paper 3

The [original SNR and area audit](decoder.md) and [area asymptotics](area_tail.md) explain why the old numerical bracket does not give a decoder threshold. The [finite receiver](tidal_channel.md), [switching bounds](window_bound.md) and [recovery criterion](record_recovery.md) separate detection from irreversible record loss. Sections 2–6 of [Paper 3 v1.2.0](../../papers/paper_3_the_two_sides_of_the_turnstile.pdf) incorporate these results. The [earlier manuscript](https://github.com/HalvorLande/two-laws-program/blob/v1.1.0/papers/paper_3_the_two_sides_of_the_turnstile.tex) documents the superseded interval.

Run the six access and horizon checks from the repository root with the repository requirements installed. They also run under [the default verification suite](../../verify_all.py).

~~~sh
python verification/paper3_horizon_turnstile/verify_collector.py
python verification/paper3_horizon_turnstile/verify_rindler_spectrum.py
python verification/paper3_horizon_turnstile/verify_curved_horizon.py
python verification/paper3_horizon_turnstile/verify_horizon_cut.py
python verification/paper3_horizon_turnstile/verify_schwarzschild_rate.py
python verification/paper3_horizon_turnstile/verify_causal_locality.py
~~~

See also the [decoder summary](../../output/pdf/paper_3_decoder_audit.pdf) and the [tidal readout summary](../../output/pdf/paper_3_tidal_recovery.pdf). With optional ReportLab 4, [render_horizon.py](render_horizon.py) rebuilds the summary. The scripts test identities and numerical consistency within the indicated models. They do not certify physical realizability or replace a formal proof checker.
