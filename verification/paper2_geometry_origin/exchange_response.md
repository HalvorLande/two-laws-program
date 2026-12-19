# Which conversion rule synchronizes clocks?

19 December 2026 · Gap 2, A9.1 · [Agda ledger](../../proofs/agda/RecordGeometry/ClosedExchange.agda) · [Independent controls](verify_exchange_response.py) · [B8 proof](../../proofs/agda/SelectionDepth/ClockEquivalence.agda) · [B8 experiment](../probes_b/lapse_clock_and_backreaction_probe.py)

**Result.** Two species may exchange reversibly and settle every bill while falling differently. A sharper sufficient condition for a constant relative clock rate is an exact, work-free exchange of whole quanta at every point plus continuity on a connected space. The integer exchange counts can vary. On a refining graph a nonconstant smooth profile requires growing conversion lots or another way of settling energy differences.

## 1. What the two-site argument needs

Let $E_s(x)=m_sN_s(x)>0$ be the conserved-clock energy per resting quantum. Take constant positive $m_s$. In B8, balance at site 2 and zero **transport-only** work for the same lots give balance at site 1 by cancellation. The direct Agda theorem proves the cross product equality without a redundant hypothesis. Its natural numbers allow zero lapse values, so interpreting the cross product as a ratio uses positivity. Extending to all sites needs a connected comparison network. Interpreting a constant ratio as common free fall further needs the common optical metric, static geodesic model and absence of other forces used in [A8](warped_ports.md).

Two controls use exactly the same split lapse as B8, with all energies doubled.

- **Variable lots.** At the crest exchange three A worth 2 each for two B worth 3 each. Move them to the base, extracting 2. There each B yields one A worth 2. Returning those A leaves one A missing. Replacing it consumes the entire 2. The alleged gain is a change in inventory.
- **Same lots with a paid conversion.** Move one A from base to crest at zero cost. To make one B deposit 1. Return B and recover 1, then exchange at the base for free. Both species interact, the bank is restored, and the lapse ratio still varies. B8's mismatch of 1/2 in original units is the omitted conversion price. If a cost-free 1:1 crest exchange is stipulated, the mismatch is real.

[ClosedExchange](../../proofs/agda/RecordGeometry/ClosedExchange.agda) proves that chains of locally balanced moves satisfy starting energy plus deposits equals ending energy plus withdrawals. A cycle with equal endpoint energy cannot make a profit. It also checks the specific paid exchange, unequal ratios and the signed-flux application below. Stored energy is a projection of the state. Equal energy need not mean equal inventory.

## 2. A continuity and resource bound

At each site allow a reversible work-free exchange of $p$ A for $q$ B with no ancillary changes, where $p,q$ are positive integers. Then
$$
R=E_B/E_A=p/q.
$$
On a connected continuum a continuous rational-valued function is constant by the intermediate value property. This also holds without a uniform upper bound on lot size. Requiring the exchange only at a dense subset does not suffice.

On a connected graph suppose adjacent physical rates differ by at most $Lh$ and allowed rational rates approximate them to absolute error $\delta$. If all denominators are bounded by $B$, two distinct rates differ by at least $1/B^2$ by cross multiplication. Thus
$$
Lh+2\delta < 1/B^2
$$
forces **one common quoted rate**, with physical variation at most $2\delta$. The bound also applies to exact exchanges with $\delta=0$.

A stronger asymptotic test follows when the physical rates span a fixed nontrivial interval. Choose a fixed rational $a/b$ strictly between the extrema, with margin exceeding $\delta$. Along a path joining them, some neighboring quoted rates straddle or touch $a/b$ with at least one different endpoint. That endpoint lies at least $1/(bB)$ away. Hence $B\ge 1/[b(Lh+2\delta)]$. With exact exchanges, an order $1/h$ inventory is necessary and attainable. On $x=i/N$, $R=1+x$ uses $(N+i)$ A for $N$ B. It attains denominator $N$ at $i=1$. Rounding to quarters instead keeps denominators at most four with tolerance 1/8. Any actual residual must still be booked. In a varying-mass theory these bounds constrain the **products** $m_sN_s$, with no independent inference about the lapse factors.

This identifies the extra premise to test. Do local obligations require exact whole-quantum exchange, or only energy conservation including an accessible bank? Even a fully connected network with fixed lots escapes in the latter case.

## 3. The discrete gradient and what reversed

For one edge or group write its wave potential as $c(H)g(u)/2$, with $g$ a sum of squared differences. Endpoint averages denoted by bars give the identity
$$
\Delta(cg)/2=\bar c\,\Delta g/2+\bar g\,\Delta c/2.
$$
Pair the first term with the midpoint wave momentum and the second with the record momentum using the secant of $c$. This proves energy conservation for an exactly solved symmetric discrete gradient. With $a=1+H_0,b=1+H_1$, the two secants for exponents $-2,+2$ are $-(a+b)/(a^2b^2)$ and $a+b$. These avoid the small-denominator switch in B8. Its implementation has a 40-iteration cap and returns the last iterate even if the tolerance fails.

The independent matrix-free check uses these factored secants. It tests 50, 100 and 200 steps to time one, reverses each run, checks a fresh residual and fails on nonconvergence. The stripe reproduces B8. For a compact experiment, start a single site at 1/2 with zero momenta and load, use a record at every vertex, and average the two endpoint conductances on **both** axes. Each endpoint receives half the edge's squared gradient. All checks use a 16 by 16 torus and stiffness 4. The time-one results at 50 steps are

| Source | Exponent | Centre H | Centre K | Record energy gained |
|---|---:|---:|---:|---:|
| Stripe | −2 | 0.03509527 | 1.75969659 | 0.00444612 |
| Stripe | +2 | −0.03569571 | 1.91710128 | 0.00461348 |
| Point | −2 | 0.03127691 | 1.15041636 | 0.01572003 |
| Point | +2 | −0.03208672 | 1.30213128 | 0.01628052 |

The stripe uses A8's trapezoids. The point case uses the nodal conformal diagnostic $L_{\rm grid}\log f/(h^2 f^2)$ for the positive graph Laplacian and $f=c^{-1/2}$. These magnitudes concern different models. Across the twelve runs absolute energy drift stayed below $3.1\times10^{-15}$ and reverse error below $6\times10^{-15}$. Finer time steps reduce successive changes in the measured curvatures. This tests time refinement on one mesh.

**The sign of H flips, the curvature sign does not.** With exponent +2 the optical length is $1/(1+H)$. Starting flat with zero record momentum, the initial response at a coupled site is $\ddot c=-(c')^2 g/(2M)$, in either sign convention. Local gradient energy initially slows those ports. A crest can therefore give positive curvature for either sign. Initially the record sector has zero energy. It gains energy from the wave. Positive spatial curvature alone does not imply attractive acceleration of a body at rest with constant lapse. A reversible record coordinate can decrease and is not itself an irreversible commitment log.

**Zero mode.** The periodic record Laplacian sums to zero. For B8's exponent −2 and $H>-1$, the sum of record momenta increases whenever a vertical gradient is active. The midpoint secants have the same sign. A static periodic solution with that one-sided nonzero source is impossible without a compensating term. In one dimension shift the face fluxes by a common constant to make them nonnegative. Summing the positive source along a periodic flux chain gives zero by the Agda lemma. This is also why the [static lens](torus_lens.md) includes compensation. A finite-time response supplies no static estimate of Newton's constant.

**Step control.** A pure alternating stripe with the wave turned off has squared frequency 16. The midpoint fixed-point solver multiplies its error by $-4\Delta t^2$ every two iterations. At $\Delta t=3/5$ this is $-36/25$, so the iteration diverges despite the exact implicit map conserving energy. Convergence and energy conservation are separate checks.

## 4. Cutoff audit

B8's spherical proper cutoff gives the same integral in both orientations after rescaling momenta and dividing by proper area. This is a correct symmetry check on the assumed radial logarithmic kernel. It does not evaluate the restricted Gaussian covariance entropy of [the earlier lattice](verify_slab_modes.py). In particular, a cubic proper cutoff with axis permutation symmetry also passes the two-axis test. Retain the disk and add $p_x^4/4$ to the transverse gap when x is transverse. Keeping the longitudinal prescription fixed, the modified proxy ratio is 1.101851. This deliberately anisotropic kernel illustrates the extra assumption on the integrand. It is neither an entropy calculation nor a fully regulated longitudinal theory.

Replay with Agda 2.8.0 and Python 3.10+ with NumPy.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ClosedExchange.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_exchange_response.py
~~~
