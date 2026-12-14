# Can a finite optical experiment rule out a flat spacetime?

[Paper 2, §§3–5](../../papers/paper_2_the_great_occlusion.pdf) · [Continuity and finite records](../paper2_cohesive_pilot/README.md) · [Calibration](../paper2_chart_free/README.md)

A coordinate change around a loop cancels by composition. Physical parallel transport can give a nonzero rotation. Arrival times by themselves do not measure that rotation. These three experiments deliberately change what the laboratory records.

| Data | Cost per test | Flat explanation tested | What defeats the inference |
|---|---:|---|---|
| [Two apertures, two directions and two frequencies](holonomy.md) | 480 bearing bits | A static plane with an oriented normal, fixed local axes and bounded angular systematics | Arbitrary link-specific achromatic steering reproduces every raw bearing |
| [Six ranges at two frequencies](ranges.md) | 144 bits per ring | Any mutually stationary Euclidean placement with bounded excess delay and the stated dispersion law | Achromatic delay can hide small rings exactly |
| [Four marked events](motion.py) | 252 receipt bits | Any inertial worldlines in Minkowski space with calibrated rates, direct rays and bounded additive receiver delays | Uncontrolled acceleration, clock drift, multipath or delay beyond the bound lie outside the test |

Each budget counts retained words with a fixed public schedule and labelled channels. No minimization of bits is claimed. Hardware, stability of the clocks and independent validation of the error bounds are physical inputs. Results from different rows cannot be combined by silently giving one row the assumptions of another.

## How to test arbitrary inertial motion with no shared epoch

Four laboratories numbered 0 through 3 each mark an event $P_i$ at local proper time zero. The marks need not be simultaneous. Use $c=1$ and a fixed proper-time unit. A receiver may log a light pulse late by an independent amount in $[0,\eta]$ in its own proper time. This is a bound on total excess receipt time. Pulses depart at the programmed epochs, independently of earlier receipts. There is no requirement of reciprocal delays.

**A necessary condition for a flat fit.** For $i<j$ let $\tau^-,\tau^+$ be the proper times on the inertial worldline of $i$ at which a direct light ray could depart for $P_j$ and a ray from $P_j$ could arrive. In the rest frame of $i$ write $P_j-P_i=(t,\mathbf r)$. The two roots are $t-\|\mathbf r\|$ and $t+\|\mathbf r\|$. Therefore

$$
 S_{ij}=-\tau^-_{ij}\tau^+_{ij}=\|\mathbf r\|^2-t^2.
$$

This product is frame invariant. In the rest frame of lab 0 recover the mark times $T_0=0$ and $T_j=(\tau^-_{0j}+\tau^+_{0j})/2$. The six **squared spatial** distances between the marked events in that one frame must satisfy

$$
 D_{ij}^2=S_{ij}+(T_j-T_i)^2,\qquad
 \sum_{\rm sides}D_{ij}^2-\sum_{\rm diagonals}D_{ij}^2
 =\|\mathbf x_0-\mathbf x_1+\mathbf x_2-\mathbf x_3\|^2\ge0.
$$

The first step is the inertial case of [Perlick's radar construction](https://arxiv.org/abs/0708.0170). The last identity follows by expansion. No relative velocity appears in this condition. The $T$ correction matters. On a flat square of side $1/2$, alternating mark times $0,1/8,0,1/8$ give a false diagonal excess of $1/16$ if one uses $S$ alone. With $D^2$ the excess is zero.

**A finite way to bracket the roots.** Set $h=1/4096$, $\eta=1/128$, $q=2833h$ for sides and $q=1$ for diagonals $(0,2),(1,3)$. These are predeclared test settings. They need not describe any true length. For each $i<j$ run the following three shots.

1. Lab $i$ emits at $-q-\eta-2h$ and $-q+\eta+2h$. Lab $j$ checks that the first recorded receipt is at or before its mark and the second at or after local time $\eta$. The first direct arrival was then no later than the mark, and the second no earlier. Direct arrival order is increasing along timelike worldlines. Indeed a later departure cannot reach a receiver at or before the direct ray from an earlier one. The two departure settings therefore bracket $\tau^-$.
2. At $P_j$, lab $j$ sends a pulse to $i$. Require its recorded receipt in $[q-h,q+\eta+h]$. The true $\tau^+$ is in $[q-h-\eta,q+\eta+h]$.
3. Retain each time in a 14-bit bin of width $h$ on $[-2,2)$. Test the whole closed bin against each requirement. A missing, ambiguous or out-of-range receipt causes abstention. An always-rejected bin in each channel can serve as a failure code. All times are local and the two early shots are scheduled before the marks. No shot is selected using an unrecorded arrival time.

If all requirements hold, both $-\tau^-$ and $\tau^+$ lie within $e=\eta+2h$ of $q$. Each $|T_j|\le e$. Every flat fit would then have a diagonal excess of at least

$$
 2(1-e)^2-4\left[(2833h+e)^2+4e^2\right]
 =\frac{25609}{4194304}>0.
$$

This contradicts the identity above. The 18 bins cost 252 bits. A reader trusting the local comparisons could use 18 flags at the expense of losing the raw timestamps. The test assumes calibrated *rates*, stable inertial motion under the flat alternative and a finite observation window. Arbitrary clock resets and frame-dependent latency beyond the stated model are not priced away.

**Positive realization.** Use the unit-radius ultrastatic sphere of [the range experiment](ranges.md) at ring radius $r=1/2$, with static stations marking equal product times. The actual diagonal flight time is 1. The actual side satisfies $2833h<s<2834h$ by the cosine enclosures in [ranges.py](ranges.py). Thus all receipt gates pass even at the extremes of the allowed independent delays. Equal product time is used to construct a target that triggers the test. The rejection of flat alternatives grants them unrestricted mark offsets. Doubling the delay cap loses the displayed margin. Failure to certify alone would not exhibit a flat fit.

The angular defect tests spatial transport. The range tests reject specified classes of flat explanations. None of these experiments determines a general curvature tensor, vacuum field equation or mechanism creating the geometry. In the [ultrastatic product](https://arxiv.org/abs/1004.1714) the static time-space tidal components vanish, so [Paper 3's tidal channel](../paper3_horizon_turnstile/README.md) needs a different curvature component.

## From a flatness test to a conditional field equation

[What would the Two Laws have to explain for gravity to follow?](einstein.md) derives a statistical metric from independent trials, then separates the extra assumptions needed to interpret distance, measure spacetime curvature and obtain dynamics. In a smooth spacetime a freely falling radar clock sees an additional tidal term. On unit de Sitter space it makes the raw estimate tend to five times the spatial curvature. Correcting the term and rotating two instrument frames allows all twenty components to be recovered at leading order.

The central physical hypothesis is that equal energy densities imply equal leading area deficits at fixed volume. At one event this forces the Einstein form with local coefficients. Sharing two energy levels across each calibrated overlap fixes the coefficients across sites. The note gives counterexamples to inferring either premise from general covariance or finite record costs alone.

| Check | Scope |
|---|---|
| [Independent reports](record_metric.py) | Exact discrimination, refinement, a curved report family and a test of entropy stationarity |
| [Ordered face cancellation](../../proofs/agda/Wall1/InfinitesimalCurvature.agda) | Safe Cubical Agda on triangles, tetrahedra and a cube with nontransitive adjacency |
| [Heading transport and reconciliation](../paper2_geometry_origin/soldered_holonomy.md) | Cone defects, optimal transport on spherical caps and a flat imitation using altered weights |
| [Actual null propagation](radar_enclosures.py) | Rational finite-radius bounds on an ultrastatic sphere and in de Sitter space |
| [Rings and equal-energy observers](einstein_radar_balance.py) | Exact inversion of leading curvature coefficients and ranks for comparing two sites |
| [Local conservation](balance_symbol.py) | Algebra underlying the independent uniqueness argument and a higher-derivative counterexample |

## Does Law 2 force equilibrium?

[Selection, reversible exchanges and equilibrium](exchange_equilibrium.md) tests the missing entropy-stationarity premise. Independent binary commitments can give Gibbs statistics for an average cell under nearly full use of a routed store. A specified cell can keep a biased distribution even at maximal bit capacity. A one-transfer limit can stop growth much earlier.

* [Exchange.agda](../../proofs/agda/RecordGeometry/Exchange.agda) separates an unbeaten proposal from a stable outcome and verifies a uniquely selected circulating trajectory.
* [Exchange selection](exchange_selection.py) distinguishes sampling per activation from sampling per unit time.
* [Exchange resonances](exchange_resonance.py) tests which probability ratios exact equal-energy exchanges can constrain.
* [Exchange capacity](exchange_capacity.py) tests the matching obstruction, an explicit reversible decoder and the gap between average and local responses.

## Does an independently usable local right favor Gibbs?

[Local access and the cost of a persistent population](local_equilibrium.md) compares exact replay, statistical recovery and passive exchange. With the same energy and noise, some nonthermal records cost less to restore exactly. An unbiased exchange process can still mix the visible levels. An observer able to track their identities can see a different population.

* [LocalEquilibrium.agda](../../proofs/agda/RecordGeometry/LocalEquilibrium.agda) formalizes local rights, reserve equivalence and the extra statistical invariance needed for Gibbs ratios.
* [Minimum repair charges](local_repair.py) computes the crossover between exact and statistical obligations.
* [Equal-cost codes](local_codes.py) constructs two maximal stores with different local entropy derivatives.
* [Contact and replay](local_contact.py) tests how much of the exchange history must remain unobserved for the visible marginals to mix.

## Can an observer lose enough microscopic history to see a thermal region?

[Exchange history and local equilibrium](history_equilibrium.md) separates the cost of saving a transcript from that of predicting its effects. For a specified family of local energy transfers it proves a sharp memory threshold for a one-pass observer. Below it, the word approaches uniformity on its exact energy shell even jointly with the retained record. A small region approaches Gibbs in the large-store limit. Site swaps alone can fail completely.

* [HistoryAccess.agda](../../proofs/agda/RecordGeometry/HistoryAccess.agda) checks exact named and late queries and distinct transcripts with identical effects.
* [History mixing](history_mixing.py) tests the two-copy action, a sharp compression example and a finite-time bound valid for arbitrary memory updates.
* [Rates and entropy](history_rates.py) checks the local constructions behind the time bound and a nonzero energy perturbation.
* [Probe comparison](history_probe.py) tests three ways to fulfill the same isolated read and how the entropy response depends on including the protected degrees of freedom.

## Can repeated measurements prevent local equilibration?

[Active observation and equilibrium](active_observation.md) compares predicting a site, driving its physical population and recovering an old answer. A hidden exchange imposes an entropy cost on sustained physical bias. A powered boundary controller can pay it even as the store grows.

* [One-bit tracking](refresh_tracking.py) checks adaptive access bounds and prediction after an unseen exchange.
* [Physical feedback](refresh_feedback.py) compares independent and periodic triggers, disturbance recovery and active transfers.
* [Growing store](refresh_local.py) checks a positive-temperature endpoint, the entropy cost per local time and a test after the meter is removed.
* [Old-answer recovery](refresh_recovery.py) checks the exact correction rate and noisy loss of information. [Refresh.agda](../../proofs/agda/RecordGeometry/Refresh.agda) proves the binary correction criterion.

## Can a finite boundary apparatus maintain regions of different temperatures?

[Boundary control and local equilibrium](boundary_equilibrium.md) proves concentration for every stationary energy-preserving controller confined to a fixed prefix of this path. The physical law far from it tends to the Gibbs product. Increasing the reach to $k$ cells allows a fixed nonthermal endpoint at physical entropy cost of order $1/k$ per local time.

* [Order checks](boundary_order.py) compare the original ticket kernel to directed proposals and solve an adaptive controller. [BoundaryOrder.agda](../../proofs/agda/RecordGeometry/BoundaryOrder.agda) verifies the deterministic cumulative energy bound.
* [Suffix entropy audit](boundary_entropy.py) tests the spatial decay argument and local exchange bounds.
* [Profile control](boundary_profile.py) tests a low-cost two-temperature candidate against stationarity.
* [Reach experiment](boundary_reach.py) restores a mixture with exactly the specified mean using only actions inside the controlled prefix.

## Which conclusions survive on square and cubic lattices?

[Paper 2 freeze note](lattice_equilibrium.md) gives the finite-reach concentration and distant Gibbs results for open boxes, the physical entropy scale and upper bounds on exterior imbalance. [Eight-cell controllers](lattice_controller.py) and [reciprocal area checks](lattice_capacity.py) test the finite kernels and stationary constructions. The first script uses NumPy for speed when available and also runs with the standard library alone.

## Reproduce

Run from the repository root with Python 3.10+ and its standard library. Assertions must be enabled.

~~~powershell
python verification/paper2_curvature/holonomy.py
python verification/paper2_curvature/ranges.py
python verification/paper2_curvature/motion.py
python verification/paper2_curvature/record_metric.py
python verification/paper2_geometry_origin/verify_soldered_holonomy.py
python verification/paper2_curvature/radar_enclosures.py
python verification/paper2_curvature/einstein_radar_balance.py
python verification/paper2_curvature/balance_symbol.py
python verification/paper2_curvature/exchange_selection.py
python verification/paper2_curvature/exchange_resonance.py
python verification/paper2_curvature/exchange_capacity.py
python verification/paper2_curvature/local_repair.py
python verification/paper2_curvature/local_codes.py
python verification/paper2_curvature/local_contact.py
python verification/paper2_curvature/history_mixing.py
python verification/paper2_curvature/history_rates.py
python verification/paper2_curvature/history_probe.py
python verification/paper2_curvature/refresh_tracking.py
python verification/paper2_curvature/refresh_feedback.py
python verification/paper2_curvature/refresh_local.py
python verification/paper2_curvature/refresh_recovery.py
python verification/paper2_curvature/boundary_order.py
python verification/paper2_curvature/boundary_entropy.py
python verification/paper2_curvature/boundary_profile.py
python verification/paper2_curvature/boundary_reach.py
python verification/paper2_curvature/lattice_controller.py
python verification/paper2_curvature/lattice_capacity.py
~~~

For the finite transport and selection proofs use Agda 2.8.0 with Cubical 0.9 registered.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/Wall1/InfinitesimalCurvature.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Exchange.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/LocalEquilibrium.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/HistoryAccess.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Refresh.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/BoundaryOrder.agda
~~~

The checks use exact counting, rational arithmetic and certified trigonometric enclosures. Some asymptotic examples and entropy slopes use floating point for numerical comparison. General geometric, probabilistic and time bounds are analytic arguments. No laboratory data were used.
