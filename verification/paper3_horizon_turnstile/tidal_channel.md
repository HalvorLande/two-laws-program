# A finite gravitational recording channel for Paper 3

**Question.** Can one compute a branch record from an interaction, without setting the noise by hand? Yes, once a source, a receiver and a field state are specified. This example gives a closed-form channel for two local quadrupoles in linearized gravity. The gravitational signal, vacuum covariance and emitted field of the probes follow from the same coupling. The experiment requires a prepared apparatus. It does not explain the spontaneous appearance of such an apparatus at a horizon.

**Result.** At the operating point below the best measurement of the probes has error 10%. The [source can nevertheless be restored perfectly](record_recovery.md) if the only inaccessible system is the field radiated by the probes. Coherently copying the measured outcome into a different outgoing gravitational mode leaves the readout statistics intact and reduces recovery fidelity. Motion of the source during splitting and recombination contributes a [separate radiative record](escaped_radiation.md).

This extends the [decoder audit](decoder.md). That calculation postulated an oscillator with a calibrated strain response. Here a different detector measures the electric tidal tensor on two finite world tubes. It does not measure the scalar area or the null-screen projection of [Paper 3](../../papers/paper_3_the_two_sides_of_the_turnstile.tex).

[Read the two-page summary](../../output/pdf/paper_3_tidal_recovery.pdf). To rebuild it with the optional dependency `reportlab>=4`, run `python verification/paper3_horizon_turnstile/render_tidal.py` from the repository root.

## 1. Geometry, reference and timing

Work to first order in metric perturbations about Minkowski space, with $x^0=ct$. Use a laboratory tetrad fixed by the midpoint, a clock and an oriented axis $e_z$. The separation and positions below are background proper lengths. Changes of the tetrad or sampling points of first perturbative order multiply a curvature already of first order. The linearized Riemann tensor on the flat background is gauge invariant. A material laboratory and its noise are still physical resources.

* A sphere of mass $m$ has center $s_b z_0$, with $s_b=(-1)^b$ and $z_0=d/2$. The support of mass $M=m/\gamma$ sits at $-s_b\gamma z_0$. Both have radius $a$ and are spherical. The mass dipole is zero. [A conserved source](escaped_radiation.md) implements the opening, hold and return. Use the stationary portion here. Assume the source has settled early enough for its retarded field to cover both sampling regions. Subtract the known common field of the frame.
* Identical probes are centered at $-L$ and $+L$ on this axis. Each has spatial support of radius $\ell$, with $L>z_0+a+\ell$. Each samples during $[-T/2,T/2]$. A midpoint diamond $|\mathbf x|+c|t|\le R$ contains the interaction for $R\ge L+\ell+cT/2$. This also allows the results to reach the midpoint at the light-travel limit. Real processing requires extra margin. Preparation can precede the diamond. A diamond specifying access is different from a permanent causal horizon.
* Fix $d=1$ mm, $a=50\,\mu\mathrm m$, $\gamma=0.1$, $L=0.75d$, $\ell=0.025d$, $cT=0.40d$. Both probes fit at $R=d$ and their sampling regions are spacelike separated. They can share a logical qubit prepared beforehand. Each reads locally and they compare outcomes in the common future.
* Use one pair of probes, one use, equal branch priors and zero-one decision loss, without postselection. Optimize the minimum mass reaching 10% error with other geometry fixed. The receiver may choose its coupling strength for a known candidate mass. It has a phase reference and access to the probes only. Take the incoming transverse-traceless (TT) modes in the Minkowski vacuum. Neglect incoming radiation, thermal, technical and frame noise, nonlinearities, detector recoil and radiation reaction. Treat the two matter histories as prescribed and controlled by a path qubit.

A hold longer than $T+2(L+\ell+z_0+a)/c$ centered on the sampling interval is sufficient to exclude the source switching fronts from that interval in this flat retarded model. This specification matters if $R/c$ is short.

## 2. A local coupling with a conserved stress

Set $E_{ij}=c^2R_{0i0j}$. In the stationary Newtonian field $E_{ij}=\partial_i\partial_j\Phi$ in our sign convention. Outside the sources $E$ is traceless and $E^{\rm TT}_{ij}=-\ddot h^{\rm TT}_{ij}/2$. Split the constrained field sourced by the apparatus from the freely propagating fluctuations. See [Perche, Ragula and Martín-Martínez, pp. 6–8](https://arxiv.org/pdf/2210.14921#page=7) for the tidal coupling and the limits of free TT quantization.

At one station let $F$ be a unit-integral radial spatial profile, $w$ a unit-integral temporal profile and $f(t)=T w(t)$. The tensor $D=e_z e_z^\top-I_3/3$ selects $E_{zz}$ in vacuum. A conserved two-state control $Z_j$ chooses the signed change of the mass quadrupole

$$
Q_{ij}(t)=q f(t) Z_j D_{ij}.
$$

Here $q$ is a time-averaged quadrupole in $\mathrm{kg\,m^2}$. One explicit effective stress perturbation in coordinates centered on the probe is

$$
\delta T^{00}=\frac{c^2}{2}Q_{ij}\partial_i\partial_j F,\qquad
\delta T^{0i}=\delta T^{i0}=-\frac c2\dot Q_{ij}\partial_j F,\qquad
\delta T^{ij}=\frac12\ddot Q_{ij} F .
$$

Its divergence vanishes in both components. Its mass and first moment vanish, and integrating $x_i x_j\,\delta T^{00}/c^2$ gives $Q_{ij}$. Add a static common body if positive total density is required. This signed perturbation specifies a conserved stress, without demonstrating a material implementation of such rapid switching. Controls throughout a station must be prepared in advance or encoded locally with commuting signs.

Integrating $\tfrac12\int h_{\mu\nu}\delta T^{\mu\nu}\,dt\,d^3x$ by parts gives $-\tfrac12\int Q_{ij}F E_{ij}\,dt\,d^3x$. Thus the tidal interaction has the factor $1/2$. Encode logical $Z=\pm1$ in opposite eigenvalues $(Z_-,Z_+)=(Z,-Z)$ at the two stations. Denote a spatial average by a bar. In the interaction picture,

$$
H_I(t)=\frac{q}{2}Z f(t)
  \left[\bar E_{zz}(t,-L)-\bar E_{zz}(t,+L)\right] .
$$

The two couplings are local. The common operator $Z$ is their restriction to the prepared logical subspace. All controls commute with their free dynamics during interrogation. Dynamics that flips a quadrupole during sampling lies outside this model.

### The classical displacement follows from recoil

The axial derivative of $-Gm/|z-z_b|$ gives $E_{zz}=-2Gm/|z-z_b|^3$. Each exterior component is harmonic. Spherical averaging against $F$ therefore gives its central value exactly. Define $u=z_0/L$ and $B(u)=(1-u)^{-3}-(1+u)^{-3}$. The signed, time-averaged difference has conditional mean

$$
s_b\mu,\qquad
\mu=\frac{2Gm}{L^3}[B(u)-\gamma^{-1} B(\gamma u)] .
$$

Since $B(u)=6u+20u^3+O(u^5)$, the dipole cancels, and the first surviving term is proportional to $(1-\gamma^2)u^3$. We use the exact expression. Equal masses give zero signal, since the reflected density is then identical.

## 3. Vacuum covariance from the same sampling functions

Use $e^\lambda_{ij} e^{\lambda'}_{ij}=2\delta_{\lambda\lambda'}$ and the quadratic action

$$
S_{\rm TT}=\frac{c^2}{64\pi G}\int dt\,d^3x\,
[\dot h_{ij}\dot h_{ij}-c^2\partial_k h_{ij}\partial_k h_{ij}].
$$

For $d^3k/(2\pi)^3$ and $[a_{\lambda\mathbf k},a^\dagger_{\lambda'\mathbf k'}]=(2\pi)^3\delta_{\lambda\lambda'}\delta^3(\mathbf k-\mathbf k')$, the plane-wave coefficient of $h_{ij}$ is $\sqrt{8\pi G\hbar/(c^2\omega)}e^\lambda_{ij}$, $\omega=c|\mathbf k|$. The electric tensor contributes $\omega^2/2$. For $\xi=\hat{\mathbf k}\cdot e_z$ the polarization sum for $zz$ is $(1-\xi^2)^2$, with angular integral $32\pi/15$. This agrees with the local vacuum normalization in [Kanno, Soda and Tokuda, Eq. (3.19)](https://arxiv.org/pdf/2007.09838#page=12) after accounting for polarization conventions.

Let $N(b)$ be the symmetrized covariance at baseline $b$ of the time averages $\int w\bar E^{\rm TT}_{zz}\,dt$. Write $t_P=\sqrt{\hbar G/c^5}$ and use Fourier transforms without a factor of $2\pi$ on the forward transform. Performing the angular integral gives

$$
\begin{aligned}
W(y)&=\frac{15}{16}\int_{-1}^1(1-\xi^2)^2\cos(y\xi)\,d\xi
     =\frac{15 j_2(y)}{y^2},\qquad W(0)=1,\\
N(b)&=\frac{8t_P^2}{15\pi}\int_0^\infty
 \omega^5|\widetilde w(\omega)|^2|\widetilde F(\omega/c)|^2 W(\omega b/c)\,d\omega,\\
\sigma^2 &=2[N(0)-N(2L)] .
\end{aligned}
$$

The last line is the variance of the **difference** and has units $\mathrm{s}^{-4}$. Dropping the cross term fails for slowly varying modes. Identical simultaneous samplings have zero commutator by parity. This covariance weights temporal frequency and baseline, with low-frequency cancellation $1-W(y)\sim y^2/14$. It supplies no identification with the [relative-shear area norm](area_tail.md).

For the first pulse convolve eight centered rectangular densities of width $T/8$. For the aperture convolve four uniform ball densities of radius $\ell/4$. Both are normalized and compact. With $\operatorname{sinc}x=\sin(x)/x$ the transforms are

$$
\widetilde w(\omega)=\operatorname{sinc}^8(\omega T/16),\qquad
\widetilde F(k)=[3j_1(k\ell/4)/(k\ell/4)]^4.
$$

No physical frequency cutoff is added. For the differential variance in units of $t_P^2/T^6$, the omitted tail above $U=\omega_{\max}T$ is at most $(32/15\pi)16^{16}/(10 U^{10})$, using $|W|,|\widetilde F|\le1$. The scripts refine both numerical range and resolution and check the cross covariance separately in real space.

## 4. From the interaction to a probability law

Let $\widehat B$ be the integrated TT difference with weight $w$. It is centered Gaussian in the vacuum with variance $\sigma^2$. Write $g=qT/\hbar$ in seconds squared, $\varphi=g\mu$, and $x=g\sigma$. Because the free field commutator is a scalar and $Z^2=I$, time ordering adds a common phase only. With the static tide present, the conditional evolution is

$$
U_b=\exp[-iZ(s_b\varphi+g\widehat B)/2].
$$

This is exact within the linear driven-field, fixed-control model. Prepare logical $|{+X}\rangle$. The overlap of the field states produced by the two eigenvalues of $Z$ is $\langle e^{-ig\widehat B}\rangle=\exp(-x^2/2)=v$. Tracing over the TT field gives

$$
\rho_b=\tfrac12[I+v(\cos\varphi\,X+s_b\sin\varphi\,Y)],\qquad
p(y\mid b)=\operatorname{tr}(E_y\rho_b).
$$

For a general qubit effect $E_y=a_y I+\mathbf b_y\cdot\boldsymbol\sigma$ the probability is $a_y+v(b_{y,x}\cos\varphi+s_b b_{y,y}\sin\varphi)$. Thus a detector without access to the odd component is blind. The difference $\rho_0-\rho_1=v\sin\varphi\,Y$ has eigenvalues $\pm v\sin\varphi$. Measuring $Y$ achieves the minimum error over **all** probe POVMs. Since logical $Y$ is $Y_-\otimes X_+$ on the chosen subspace, comparing the product of local outcomes suffices. No individual station can decode the label.

$$
p(y\mid b)=\frac{1+y\,s_b v\sin\varphi}{2},\quad y=\pm1,\qquad
e_*=\frac{1-v|\sin\varphi|}{2}.
$$

The mutual information of this readout is $1-h_2(e_*)$ bits. It is optimal here even among measurements with many outcomes. The two equal-length Bloch vectors have squared root fidelity $1-v^2\sin^2\varphi$ by the qubit formula $\operatorname{tr}(\rho_0\rho_1)+2\sqrt{\det\rho_0\det\rho_1}$. The [conditional-entropy proof in the decoder audit](decoder.md#3-how-much-information-is-available) applies with the root fidelity as the lower bound on every classical Bhattacharyya coefficient, by applying the pure-state argument to maximizing purifications. The $Y$ measurement saturates it. Finite nonzero $x$ precludes one perfect bit.

### The threshold depends on strength and pulse shape

For a fixed strength $q>0$ the first mass for target error $\epsilon$ solves $\varphi=\arcsin[(1-2\epsilon)/v]$ if $v\ge1-2\epsilon$. Otherwise the target is unattainable. Larger masses can **lose** distinguishability again when the phase wraps. There is no monotone threshold for a fixed device.

Allow $q$ to be retuned to the known source mass. Let $r=\mu/\sigma$ be the half-separation in noise units. At fixed $r$ maximize $e^{-x^2/2}|\sin(rx)|$. Folding to the first rising quarter-wave only reduces $x$ at fixed absolute sine. Differentiation gives the unique optimum in that interval. Inverting the maximum for a specified error gives

$$
x^2=\varphi\cot\varphi,\qquad
e^{-\varphi\cot\varphi/2}\sin\varphi=1-2\epsilon,\qquad
\frac{m_*}{m_P}=\frac{\varphi}{x}\frac{\sigma}{\mu_P},
\quad \mu_P=\mu(m_P).
$$

At 10% error, $x=0.606888$, $\varphi=1.293369$, $v=0.831805$ and $r=2.131149$. The channel has columns $(0.9,0.1)$ and $(0.1,0.9)$, carrying 0.531004 bits. For the eight-box pulse $\mu_P=1.56490\times10^{-7}\,\mathrm{s}^{-2}$, $\sigma=1.12486\times10^{-5}\,\mathrm{s}^{-2}$, and $q_*=4.26428\times10^{-18}\,\mathrm{kg\,m^2}$.

| Change in test | Minimum $m/m_P$ for the optimized qubit at 10% error |
|---|---:|
| Eight-box pulse, $cT/d=0.40$ | 153.189 |
| Same aperture and duration, trial shape proportional to $(1-4t^2/T^2)_+^{5/2}$ | 26.863 |
| Eight-box pulse, $cT/d=1$ | 10.014 |
| Eight-box pulse, $cT/d=2$ | 1.255 |
| Eight-box pulse, $cT/d=4$ | 0.151 |

The last three rows require successively larger diamonds. At fixed $L,\ell$ and long $T$, $1-W(2\omega L/c)\sim(2\omega L/c)^2/14$ implies $\sigma\propto T^{-4}$ for the eight-box family. The optimized quadrupole then grows as $T^3$. Increasing the observation time while keeping a bounded strength is a different experiment.

**Bound across pulses.** The [finite-window proof](window_bound.md) places the infimum over common nonnegative normalized envelopes at $cT/d=0.40$ between **19.83 and 28.24 Planck masses** for the freely retuned logical qubit. The trial is feasible in the effective model. No claim of optimality for that trial or engineering feasibility of the switch is needed. The interval is for a detector family, with no bound on peak quadrupole beyond the assumptions of the effective theory.

### A stronger control across different meters

Suppose the meter can use only the same pair of integrated tides through conserved, mutually commuting generators. It may use arbitrary initial probes, ancillas and final POVMs. With those generators time ordering gives a known branch-independent meter unitary. The two simultaneous field averages commute and have a joint Gaussian spectral measure. After tracing out the field the meter channel is a mixture of unitaries driven by **classical Gaussian draws** with the two branch-dependent means and common covariance $N$. This follows by diagonalizing the integrated field observables, or by using their joint characteristic function for every pair of generator eigenvalues.

The common sum is independent of the difference and has the same distribution in both branches. Consequently the entire meter experiment is a postprocessing of a single draw $U\sim\mathcal N(s_b\mu,\sigma^2)$. Even granting the receiver that draw directly gives

$$
e\ge\Phi(-\mu/\sigma),\qquad
m/m_P\ge\Phi^{-1}(1-\epsilon)\,\sigma/\mu_P .
$$

Here $\Phi$ is the standard normal CDF. At 10% the eight-box experiment therefore requires at least $92.12\,m_P$ for **any** such meter. Combining the nonnegative-envelope variance bound with this inequality gives $11.92\,m_P$ across those pulses. The [signed-envelope bound](window_bound.md) still gives $7.96\,m_P$ if sign changes are allowed. These are lower bounds under the same common filter and support, with no claim that a finite meter attains direct access. Neither the argument nor these numbers apply to extra field modes, noncommuting time-dependent controls, a different field state or a different placement. The single-use readout by itself does not demonstrate quantization of gravity.

## 5. Which record escapes?

The same coupling determines the radiation sourced by the probes. The TT difference between the two quadrupole signs has Fourier stress proportional to $-q T\omega^2 D\widetilde w\,\widetilde F$ times the two-site phase difference. Quantizing this linear drive gives two coherent outgoing states whose displacement difference has squared norm $x^2$. Equivalently, the overlap of the conditional displacements is $v=e^{-x^2/2}$. Counting this radiation again as independent phase noise would double count the same field.

The drive distinguishes **probe sign**. Only the static phase $s_b\varphi$ depends on the **source branch** during the hold. The [recovery proof and escaped-copy experiment](record_recovery.md) separate these two labels. [Opening and return](escaped_radiation.md) can add genuine source-dependent radiation. This calculation neither derives a permanent loss of access from a finite diamond nor selects an autonomous sealing law.

## Reproduce the channel

From the repository root run the following commands after installing the repository requirements.

~~~sh
python verification/paper3_horizon_turnstile/verify_tidal_channel.py
python verification/paper3_horizon_turnstile/verify_window_bound.py
python verification/paper3_horizon_turnstile/verify_record_recovery.py
python verification/paper3_horizon_turnstile/verify_escaped_radiation.py
~~~

The [tidal checks](verify_tidal_channel.py) compare the mean with direct angular averaging, the TT factor with a polarization integral, and the optimized receiver with direct trace probabilities, eigenvalues and a grid search. [Independent window checks](verify_window_bound.py) use Bessel functions and a real-space moment expansion. All four are included in [the default suite](../../verify_all.py).
