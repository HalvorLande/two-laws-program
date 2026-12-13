# When do six round-trip times exclude every flat configuration at rest?

Four labelled stations, one range per pair, suffice in a controlled positive-curvature example. The test uses only clock intervals. It does **not** measure vector holonomy. It excludes an explicit flat model and cannot by itself distinguish curvature from motion, clock-rate error, an unmodelled medium or a failure of direct propagation.

## Which measurements count?

Compare stations at rest in a single Minkowski rest frame of any spatial dimension with static stations in the product metric
\[
 -dt^2 + R^2(d\theta^2+\sin^2\theta\,d\phi^2) + dz^2,\qquad c=1.
\]
Hold \(z\) fixed. In either model future causal travel times are at least the corresponding spatial path lengths. Light along the shortest spatial geodesic attains that bound. Assume direct propagation, corrected turnaround time, a common proper-time unit and stable stations. One clock per round trip suffices, with arbitrary time zero. The observable is half the corrected elapsed time. For a fixed link and frequency the excess is the mean of its outgoing and returning delays. Reversing the exchange leaves a reciprocal delay intact.

The test knows the cyclic station labels and the measurement bounds. The radius, spatial coordinates, central position and designed angles are inputs to the example only. No cross-scale range measurements are given.

## A flat quadrilateral must obey one inequality

For any Euclidean positions \(x_1,\dots,x_4\) in cyclic label order, expanding squares gives
\[
 \sum_{\rm sides}\ell_{ij}^2-\sum_{\rm diagonals}\ell_{ij}^2
 =\|x_1-x_2+x_3-x_4\|^2\ge0.
\]
Given certified length intervals, reject flatness only when the sum of the **lower** diagonal squares strictly exceeds the sum of the **upper** side squares. Otherwise abstain. Any three exact metric distances fit a Euclidean triangle by the triangle inequalities, even if the original three stations lie on a sphere. A single closed timing triangle need not reveal curvature.

On the sphere, take four stations at colatitude \(x=r/R\in(0,\pi/2)\) with successive quarter turns in longitude. Dot products of unit position vectors give
\[
 s=R\arccos(\cos^2 x)=2R\arcsin(\sin x/\sqrt2),\qquad d=2r
\]
for all sides and both diagonals respectively. The flat inequality fails by the range gap
\[
 g=d-\sqrt2\,s=\frac{r^3}{6R^2}+O(r^5/R^4)>0.
\]
Indeed \(g(0)=0\) and \(g'(r)=2-2\cos x/\sqrt{1-\sin^2 x/2}>0\). The fractional gap \(g/r\) is quadratic in the loop size at leading order. This is a spatial sectional-curvature example with vanishing time-space tidal components for static observers.

## Reciprocal achromatic delays give two sharp thresholds

Allow a separate excess \(a_{ij}\in[0,\eta]\) on every half-round-trip. Symmetric one-way delays realize every such choice.

* **Clean sphere.** Its exact measurements fit a delayed flat model iff \(g\le\eta\). Necessity follows from true flat diagonals of at least \(d-\eta\) and sides of at most \(s\). A flat square of side \(s\) with diagonal excess \(g\) realizes equality of the records.
* **Delays allowed in both models.** Their record sets overlap iff \(g\le(1+\sqrt2)\eta\). Any compatible flat model must have diagonals at least \(d-\eta\) and sides at most \(s+\eta\). Conversely set \(t=g/(1+\sqrt2)\). Use a curved side delay \(t\), a flat square of side \(s+t\) and flat diagonal delay \(t\). The resulting two sets of readings are identical because \(\sqrt2(s+t)+t=d\).

Both imitations survive frequency changes and path reversal. They can be performed on concentric flat squares independently across scales when only within-ring links are read. A scale dependence alone cannot defeat arbitrary link-dependent delays. Larger rings help if the same absolute delay bound holds.

## Two frequencies remove a specified dispersive term

Assume a stationary link obeys \(m_f=\ell+a+b(f_0/f)^2\), with independent unknown coefficients per link and all readings in range. Then
\[
 (4m_{2f_0}-m_{f_0})/3=\ell+a.
\]
For \(n\)-bit words on \([0,W)\) the raw bin width is \(h=W2^{-n}\). Closed enclosures of the corrected combination have width \(5h/3\). Subtract \(\eta\) from the lower endpoint and clip it at zero. A sufficient condition for **every** delayed spherical transcript to reject the flat model is
\[
 g>(1+\sqrt2)(\eta+5h/3).
\]
Indeed each lower diagonal endpoint is at least \(d-\eta-5h/3\) and each upper side endpoint is at most \(s+\eta+5h/3\). This is a sufficient finite-bin bound. The exact overlap thresholds above are for unquantized measurements. The protocol stores \(12n\) bits per ring using a fixed schedule for six round trips at each of two frequencies. It does not charge instrument construction or temporary timing arithmetic.

## Reproduction

Run `python verification/paper2_curvature/ranges.py` with Python 3.10+ from the repository root. The [standard-library script](ranges.py) encloses spherical distances by alternating cosine series and rational bisection. Only printed decimal summaries use floating point.

At \(R=1,\eta=1/128,W=2,n=12\), the robust sufficient threshold is about \(0.02082574\). Each ring costs 144 bits.

| \(r\) | \(g\) | Consequence |
|---:|---:|---|
| \(1/4\) | 0.00263280 | Flat delays reproduce even a clean sphere. |
| \(3/8\) | 0.00900781 | Exact clean readings exclude flatness, but delayed model classes overlap. |
| \(1/2\) | 0.02176268 | All allowed sphere readings exclude the flat model at this bit depth. |

As a falsification control, use a real flat square with side \(1/2\) and diagonal-only dispersion \(b=1/16\). Treating the first frequency as achromatic falsely rejects flatness. The paired readout removes this rejection. The cancellation requires the stated frequency law and stability across the two measurements.
