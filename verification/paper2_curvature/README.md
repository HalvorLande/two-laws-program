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

## Reproduce

Run from the repository root with Python 3.10+ and its standard library. Assertions must be enabled.

~~~powershell
python verification/paper2_curvature/holonomy.py
python verification/paper2_curvature/ranges.py
python verification/paper2_curvature/motion.py
~~~

The checks use rational arithmetic and certified trigonometric enclosures. The geometric identities and uniform bounds over continuous model classes are analytic arguments. No laboratory data were used.
