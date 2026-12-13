# A closed optical triangle detects one curvature component if angular systematics are bounded

[Exact check](holonomy.py) · [Independent frame calibration](../paper2_chart_free/README.md)

A change of inertial coordinates around a triangle telescopes algebraically, including on a curved manifold if the changes are merely chart transitions on one common patch. A physical transport along each leg is a different experiment. Here the extra data are six **bearings of the forward light tangent**, recorded in persistent, oriented local frames. Three transit times alone do not supply these bearings.

## Which connection is being measured?

Use a static product geometry in units with light speed one,

\[
 ds^2=-dt^2+R^2(d\theta^2+\sin^2\theta\,d\phi^2)+dz^2 .
\]

Three stationary laboratories occupy the same \(z\)-slice. They agree on a normal and handedness, use locally fixed axes, identify the legs, and measure direct geodesic light rays. The flat control has the same setup with a Euclidean plane replacing the sphere. Assume that a station can wait for the next reading without changing its axes. Clocks need no common zero. Active relays may redirect a flash. At a reception use its propagation direction, adding a half-turn if the instrument points back toward the source.

Because the metric is a direct product, a null geodesic at fixed \(z\) traces a spatial geodesic at unit speed. The spatial unit tangent and its oriented quarter-turn form a parallel basis along the leg. The time and \(z\) vectors are separately parallel. Thus the Levi-Civita rotation on the surface plane is determined by comparing the endpoint bearings. This construction uses neither a raw optical phase nor the assumption that one polarization gives a full tangent frame. The light path returns to the first laboratory at a later time. Close it mathematically along that lab's worldline, whose parallel transport on the static axes is trivial. The experiment never requires a closed causal curve.

For edge \(i\to j\) let \(\omega_{ij}=\beta^{\rm arr}_j-\beta^{\rm dep}_i\) in turns modulo one. Rotating each local frame by \(g_i\) adds \(g_i-g_j\) to the link. The oriented loop sum therefore survives independent changes of axes. Under a general change of tetrad, the full connection product changes by conjugation at the initial station, so a nonidentity product cannot be gauged to identity. The scalar measurement here depends on the physically supplied stationary frames and oriented plane.

## An exact area law with two apertures

Let \(A\) be the north pole, \(B\) the equatorial point at longitude zero and \(C\) the equatorial point at longitude \(0<\lambda<\pi\). Set \(h=\lambda/(2\pi)\). Choose the ambient \(x,y\) basis at \(A\) and the east, north basis at each equatorial point. Direct great-circle tangents give the following readings in turns.

| Leg | Departure | Arrival |
|---|---:|---:|
| \(A\to B\) | \(0\) | \(-1/4\) |
| \(B\to C\) | \(0\) | \(0\) |
| \(C\to A\) | \(1/4\) | \(1/2+h\) |

The signed sum is \(h\). Reversal negates the result, since each forward bearing acquires half a turn and endpoints exchange. The area is \(R^2\int_0^\lambda\int_0^{\pi/2}\sin\theta\,d\theta\,d\phi=R^2\lambda\). Thus \(2\pi h=\mathcal A/R^2\) exactly. Both apertures share the meridian \(AB\). This varies area while retaining a fixed leg length. It is not a small-loop expansion. For the general relation with Gaussian curvature see [Peskin, *Parallel Transport and Gaussian Curvature*](https://math.nyu.edu/~peskin/gauss.pdf).

A flat direct triangle gives zero. More generally, for a graph of planar frame rotations, pick a root and integrate the observed edge rotations along a spanning tree. An extra edge is compatible with such an exact assignment if and only if its fundamental cycle sums to zero, assuming reversal supplies the inverse. This concerns the rotation part only. Vanishing angles alone do not establish a global metric fit.

## A falsifiable test against angular and timestamp errors

Each of six readings has bounded angular error \(\epsilon\) plus nearest-grid error \(2^{-n-1}\) for an \(n\)-bit circular register. Put \(e=\epsilon+2^{-n-1}\). Without extra systematic errors, a single loop of \(6n\) bits excludes the flat model if its circular distance from zero exceeds \(6e\). A true distance exceeding \(12e\) guarantees exclusion. Pure timestamp delays in \([0,\eta]\) never enter the bearing equations, provided rays remain straight along their intended geodesics, the labs hold fixed axes, reports can be matched and no deadline is missed. Steering, moving receivers, rotation during a wait or altered optical trajectories would break this premise.

For apertures \(s=1,2\), orientations \(\sigma=\pm1\), and frequencies \(f_0,2f_0\) put \(x=(f_0/f)^2\). Model each signed loop reading by
\[
 C_{s,\sigma,x}=\sigma h_s+a_{s,x}+
          \sigma(b_s+x d_s)+r_{s,\sigma,x},\qquad |r_{s,\sigma,x}|\le6e .
\]
Use \(h_s=0\) for a flat geometry. Require a known principal branch with the predicted value plus the error margin strictly inside \((-1/2,1/2)\) turns. Otherwise abstain or retain all wraps. The term \(a_{s,x}\) is direction-even. The odd dispersive term has the specified inverse-square frequency law, an explicit instrument model. With
\[
 D_{s,x}=\tfrac12(C_{s,+,x}-C_{s,-,x}),\qquad
 \widehat h_s=(4D_{s,1/4}-D_{s,1})/3
\]
the even term cancels and the dispersive term vanishes. Hence
\[
 |\widehat h_s-h_s-b_s|\le10e .
\]
This factor comes from the sum of absolute coefficients \(5/3\) times \(6e\). If independent instrument calibration bounds \(|b_2-b_1|\le\delta\), a flat model requires
\[
 |\widehat h_2-\widehat h_1|\le \rho=20e+\delta .
\]
A true gap greater than \(2\rho\) guarantees a strict rejection. The charge is \(T=48n\) retained bearing bits for fixed labelled slots, with no assumed reuse of shared legs. The calibration of the bound \(\delta\), apparatus, labels and any additional timing records are separate resources. No optimality of this cost is claimed. Two frequencies remove the specified nuisance only. They cannot validate its frequency law from those same two samples.

## How a flat experiment can counterfeit both apertures

Allow unrestricted, link-dependent, achromatic angular biases. In the plane place \(A,B\) at distance \(\pi R/2\) and each \(C_s\) at distance \(\pi R/2\) from \(A\), with opening angle \(2\arcsin(\lambda_s/\pi)\) at \(A\). The chord \(BC_s\) then has length \(R\lambda_s\). All measured side lengths agree exactly, including the shared \(AB\). No link between the two \(C_s\)'s is measured. Let \(a\) denote the flat opening in turns. Take the planar analogue of the local axes above, with tangential and inward axes at the two outer vertices. The flat \(BC\) bearings are \(a/2,-a/2\), and the \(CA\) arrival is \(1/2+a\). Add biases \(-a/2,+a/2\) at the two \(BC\) endpoints and \(h-a\) at the \(CA\) arrival. Use the same endpoint correction when a ray reverses. Every raw bearing now agrees, in both directions and both frequencies. The same timestamps can be used in both worlds.

These angular offsets produce \(b_s=h_s\) in flat space. They violate a sufficiently tight differential bound. Thus an area-dependent signal that reverses and survives a frequency change still needs a calibrated restriction on angular errors. This observable tests one spatial sectional curvature within a static model. It cannot by itself identify vacuum Weyl curvature, a general tidal tensor, a metric in motion, or the origin of a connection from the two laws.

## Reproduce

Run `python verification/paper2_curvature/holonomy.py` with Python 3.10 or newer. The script uses rational turns. At \(n=10,\epsilon=1/4096,\delta=1/512\) it tests \(h_1=1/16\), \(h_2=1/8\). The charge is 480 bits and \(\rho=17/1024\), so \(h_2-h_1>2\rho\). It enumerates all 64 corners of each six-bearing error box under two axis choices, then chooses the most adverse corners for the signed difference. Only the spherical case excludes flatness. The exact flat mimic is checked as an affine identity in \(a\) by evaluation at two values. The geometry, matching of side lengths, and bounds on continuous errors are analytic arguments.
