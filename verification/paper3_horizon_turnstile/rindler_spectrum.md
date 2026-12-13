# Rindler vacuum signal of the recoiling mirror

For the [same two supported masses and pulse](escaped_radiation.md), accelerate the laboratory along its separation axis. A finite opening and return in inertial vacuum gave a plateau as the hold grew. A uniformly accelerated laboratory instead has a **positive late slope** for the global squared field displacement when the two masses differ. Its leading proper-acceleration dependence is seventh power because the first unequal mass multipole is an octupole.

The calculation is for visibility on tracing the **complete** field. The fidelity relevant to recovery by a specified observer also requires an access model. In particular a thermal wedge marginal and its purification need not retain the same distinguishing information.

## 1. Match the source before comparing environments

Write $\beta=a_{\rm acc}/c$ in inverse seconds, reserve $a$ for the body's radius, and measure the central proper time $\tau$ in seconds. A Born-rigid chart of flat spacetime has metric

$$
ds^2=-c^2 n(Z)^2 d\tau^2+dZ^2+d\mathbf X_\perp^2,\qquad
n(Z)=1+\beta Z/c.
$$

The center has $Z=0$. Require $\beta(z_0+a)/c<1$. Hold the proper positions of the two bodies at $z_0=d/2$ and $-qz_0$ on one branch and their negatives on the other, $q=m/M$. During the opening and closing, $z(\tau)=z_0 F(\tau/T)^{1/3}$ with the same unit-area beta pulse, ramp duration $T$ and hold $H$ as in the inertial calculation. The two matter profiles share a common spherically symmetric shape. The frame acceleration is prescribed throughout the interaction. Support stresses may change when the acceleration changes.

Let $\Delta\rho$ be the difference of local mass densities at fixed chart time. Its integral and first axial moment vanish **on each transverse line**, so there is a compact axial kernel

$$
K(\tau,\mathbf X_\perp,Z)=\int_{-\infty}^Z (Z-Z')\Delta\rho(\tau,\mathbf X_\perp,Z')\,dZ',
\qquad \partial_Z^2 K=\Delta\rho .
$$

Use the linear interaction action for the difference source

$$
\Delta S=-\int d\tau\,d^3X\, K\,n\,E,\qquad
E=c^2 R_{\hat0\hat Z\hat0\hat Z}^{(1)} .
$$

This gives one particular completion of the signed density by supporting stresses. Linearized curvature is invariant under linearized diffeomorphisms on the flat background. Thus the stress obtained by varying this compact linear functional of the metric has zero background covariant divergence, by integration by parts against any gauge vector. To check the density, vary only the lapse. For an arbitrary lapse on flat static spatial slices $E=c^2\partial_Z^2 n/n$, so $\delta(nE)=c^2\partial_Z^2\delta n$ about the flat chart. Consequently $\delta\Delta S=-c^2\int\Delta\rho\,\delta n\,d\tau\,d^3X$. At zero acceleration the same coupling gives the inertial axial stress by conservation and compact support. This specifies the *difference* source for a linear field calculation. A causal, stable actuator carrying the stress and resetting all its own records would need a separate construction.

The kernel is odd and $\int ZK\,d^3X=JF/6$, with $J=2m(1-q^2)z_0^3$. Its first term in a spatial expansion is therefore

$$
\Delta H(\tau)=\frac{JF(\tau/T)}6 A_1(\tau),\qquad
A_\lambda=\left(\partial_Z+\frac{\lambda\beta}{c}\right)E\bigg|_{Z=0}.
$$

The value **$\lambda=1$** is fixed by this lapse and mass-density matching. A bare proper gradient ($\lambda=0$) would introduce a quadrupole term under lapse variation. Neither general acceleration-dependent apparatus stresses nor other curvature couplings are fixed by the prescribed positions alone. The expansion requires the source size to be small against $c/\beta$ and the wavelengths carrying the pulse. The low-frequency finite-size check below keeps $K$ without this expansion.

## 2. Vacuum curvature spectrum on the orbit

Let $\varrho=1/\beta+Z/c$ and $\eta=\beta\tau$, so Minkowski time and axial position divided by $c$ are $(\varrho\sinh\eta,\varrho\cosh\eta)$. Boosts along this axis preserve the bivector defining $E$. On the axis the [TT vacuum normalization](tidal_channel.md) gives the Wightman kernel

$$
\langle E E'\rangle=\frac{64t_P^2}{\pi} s^{-3},\qquad
s=\varrho^2+\varrho'^2-2\varrho\varrho'\cosh[\beta(\tau-\tau'-i0)],\qquad
t_P^2=\hbar G/c^5.
$$

One way to fix the constant is to integrate $\omega^5 e^{-i\omega(t-i0)}$ with the inertial factor $8t_P^2/(15\pi)$ at zero spatial separation and use boost invariance on the axis. The boundary value is a distribution. Plain integration through its coincident pole is invalid.

At equal radii $1/\beta$, $s=-4\beta^{-2}\sinh^2[\beta(\tau-\tau'-i0)/2]$. Differentiate with respect to the two radii **before** identifying them. With $f_j=s^{-j}$ on the central orbit,

$$
\partial_\varrho s^{-3}=-3\beta f_3,\qquad
\partial_\varrho\partial_{\varrho'} s^{-3}=6 f_4+9\beta^2 f_3,
\qquad
\langle A_\lambda A_\lambda'\rangle
=\frac{64t_P^2}{\pi c^2}[6 f_4+(\lambda-3)^2\beta^2 f_3].
$$

For the two-sided transform $\int e^{i\omega t}f_j(t)\,dt$, the periodic poles of $f_1$ give $2\pi\omega/(1-e^{-2\pi\omega/\beta})$ by summing the double-pole residues. The recurrence $f_j''=j^2\beta^2 f_j-2j(2j+1)f_{j+1}$ gives all higher terms. Combining both frequency signs for a real sampling function $w$ yields

$$
\begin{aligned}
\left\langle\left(\int w A_\lambda\,d\tau\right)^2\right\rangle
&=\frac{8t_P^2}{105\pi c^2}\int_0^\infty |\widetilde w(\omega)|^2 P_\lambda(\omega,\beta)\,d\omega,\\
P_\lambda&=\omega(\omega^2+\beta^2)(\omega^2+4\beta^2)
    (\omega^2+[9+7(\lambda-3)^2]\beta^2)
    \coth(\pi\omega/\beta).
\end{aligned}
$$

Here $\widetilde w=\int w(\tau)e^{i\omega\tau}\,d\tau$. The mass-matched final factor is $\omega^2+37\beta^2$. The gradient alone gives $\omega^2+72\beta^2$. The boost thermal factor comes from the Minkowski vacuum two-point function. Adding another independent Unruh noise term would count the same fluctuations twice.

## 3. Global visibility, transient and late rate

A compact linear drive of a free Gaussian field gives a displacement up to a phase. The squared difference $N$ of the two Minkowski coherent amplitudes is the above variance for $w=F(\tau/T)$ times $(J/6\hbar)^2$. In particular, with $F_T(\tau)=F(\tau/T)$,

$$
N=\frac{2GJ^2}{945\hbar c^7}
\int_0^\infty\frac{d\omega}{\pi}
 |\widetilde F_T(\omega)|^2 P_1(\omega,\beta),
\qquad V_{\rm uncorr}=e^{-N/2}.
$$

The inertial limit $P_1\to\omega^7$ gives exactly the earlier mirror result. For $\beta>0$, $P_1(0,\beta)=148\beta^7/\pi$. To calculate the late slope, write
$|\widetilde F_T|^2=2[1-\cos((T+H)\omega)]|\widetilde p(\omega T)|^2/\omega^2$
where $p$ is the unit-integral ramp derivative. Subtract $P_1(0,\beta)$ from $P_1|\widetilde p|^2$. The difference divided by $\omega^2$ is integrable at both ends. The oscillatory part of this remainder tends to zero, and its derivative tends to zero by the original smooth pulse's high-frequency decay. The constant part of the kernel integrates to $P_1(0,\beta)(T+H)$. Hence

$$
\boxed{\lim_{H\to\infty}\frac{dN}{dH}
=\frac{2GJ^2}{945\hbar c^7}\,\frac{148}{\pi}\beta^7 .}
$$

This is the leading octupole rate for $N$. The exponential visibility decay rate is half as large. [Danielson, Satishchandran and Wald, Eq. (3.33)](https://arxiv.org/pdf/2301.00026#page=10) obtain linear proper-time growth with a fifth power of acceleration for a gravitational quadrupole difference. Here the reflected, recoil-compensated masses have identical even mass moments. The two extra inverse length powers follow from the first unequal moment. The result presumes the acceleration and field state persist throughout the hold. A finite pulse can produce the same uncorrected visibility even if the observer later stops accelerating.

### Affine horizon waveform

To describe what reaches a cut, retain the signed waveform. Use coordinates $U=t-z/c$, $V=t+z/c$ and $\mathbf y=\mathbf x_\perp/c$, so the background line element divided by $c^2$ is $-dU\,dV+d\mathbf y^2$. Write $h$ for the corresponding dimensionless perturbation. The future horizon is $U=0,V>0$. The following formula gives the difference of the **radiative** transverse metrics there to the same point-octupole order.

Work with free on-shell modes in light-front gauge $h_{V\mu}=0$, removing trace and divergence. For nonzero affine frequency the constraints give $h_{AA}=0$ and $2\partial_V h_{U\mu}=\partial_A h_{A\mu}$. The electric tensor contraction at the source is invariant under axial boosts. Therefore

$$
E=4R_{UVUV}^{(1)}=-2\partial_V^2 h_{UU}
  =-\tfrac12\partial_A\partial_B h_{AB}.
$$

These relations are for the line element divided by $c^2$ and coordinates in seconds. One may use them in the coupling to free modes and propagate their shift to the horizon, which is strictly to the future in $U$ of the driven source. This avoids treating gauge constraints as sourceless equations at the matter. We fix the radiative strain to vanish before the pulse, with no added homogeneous or affine zero mode.

The action $-\int\Delta H\,d\tau$ inserts $+(J/12c)F_T(\partial_\varrho+\lambda\beta)\partial_A\partial_B h_{AB}$ per unit central proper time. The kinetic action for the two transverse polarizations has coefficient $c^5/(64\pi G)$ in time coordinates. Its retarded response multiplies the insertion by $32\pi G/c^5$ and the two-dimensional symmetric trace-free projector. At $U=0$ the retarded scalar Green function for $\partial_t^2-\nabla^2$ is

$$
G_{\rm ret}=\frac{\delta(V-V_s-y^2/(-U_s))}{2\pi(-U_s)},\quad
U_s=-\varrho e^{-\beta\tau},\quad V_s=\varrho e^{\beta\tau}.
$$

Here $y^2=|\mathbf y|^2$. Taking the transverse source derivatives twice and projecting removes the trace term. The remaining expression is $4y_{\langle A}y_{B\rangle}\partial_V^2\delta(V-V_s-y^2/(-U_s))/[2\pi(-U_s)^3]$, where $y_{\langle A}y_{B\rangle}=y_A y_B-\delta_{AB}y^2/2$. Integration in $\tau$ gives

$$
\Delta h_{AB}=\frac{16GJ}{3c^6} y_{\langle A}y_{B\rangle}
  (\partial_\varrho+\lambda\beta)\partial_V^2
  \frac{V^2 F_T(\tau_*)}{\beta(\varrho^2+y^2)^3},
\qquad
\tau_*=\beta^{-1}\ln\!\frac{V\varrho}{\varrho^2+y^2}.
$$

The radial derivative originally displaces the source at **fixed rapidity**, with the central clock, $\beta$ and the imposed pulse fixed. After performing the time integral, differentiate at fixed $V,\mathbf y,\beta$ and only then set $\varrho=1/\beta$. Put $\xi=(\varrho^2-y^2)/(\varrho^2+y^2)$. At that radius $\partial_\varrho\tau_*=-\xi$ and the logarithmic derivative of the radial prefactor is $-3\beta(1+\xi)$. Since $\partial_V^2(V^2 f)=(V\partial_V+1)(V\partial_V+2)f$, with $D=\partial_{\tau_*}$ the result is

$$
\boxed{\Delta h_{AB}(V,\mathbf y)
=\frac{16GJ}{3c^6}\frac{y_{\langle A}y_{B\rangle}}{\beta^3(\varrho^2+y^2)^3}
(D+\beta)(D+2\beta)
\left[(\lambda-3)\beta-\xi(D+3\beta)\right]F_T(\tau_*) .}
$$

It vanishes for $V\le0$. Reversing the branch subtraction flips the overall sign. The $\xi$-dependent part has a definite sign relative to the constant part. A cut at fixed $V$ samples different $\tau_*$ for different transverse radii.

**Normalization check.** On a complete null plane the radiative number norm is $c^5/(32\pi^2G\hbar)$ times $\int d^2y\int_0^\infty dk\,k|\widetilde{\Delta h}_{AB}(k,\mathbf y)|^2$, summed over $A,B$, with $k$ conjugate to $V$. This is the null symplectic norm of the two free polarizations with the kinetic normalization above. For each generator, changing $V$ exponentially to $\tau_*$ replaces the affine weight $k$ by $\omega\coth(\pi\omega/\beta)$ acting on the proper-time transform. Indeed the cosine kernel is $-\operatorname{Re}(V-V'-i0)^{-2}$ and its transformed kernel including the two Jacobians is $\operatorname{Re}f_1$. The squared geometric factor integrates as

$$
\frac{y_{\langle A}y_{B\rangle}y_{\langle A}y_{B\rangle}\,d^2y}
{\beta^6(\varrho^2+y^2)^6}
\ \longrightarrow\ \frac{\pi}{60}\frac{15}{16}(1-\xi^2)^2 d\xi
$$

after azimuth integration and ordering $\xi$ from $-1$ to $1$. The normalized angular measure has mean zero and second moment $1/7$. Averaging the last operator's modulus squared gives $(\lambda-3)^2\beta^2+(\omega^2+9\beta^2)/7$. Together these factors reproduce §3 exactly. This check uses the whole null-plane norm. Cutting the data short and Fourier transforming a sharp truncation would give a different, potentially ultraviolet-divergent quantity.

## 4. Independent static transverse-mode check

Use the on-shell Minkowski measure in transverse momentum and axial rapidity, with $r=c|\mathbf k_\perp|/\beta$. The measure is proportional to $r\,dr$ times rapidity and azimuth. The squared $E$ polarization factor is proportional to $\omega_{\rm inertial}^4(1-\cos^2\theta)^2=c^4|\mathbf k_\perp|^4$. At zero boost frequency the rapidity transform of the plane wave contributes $2K_0(r n)$ by [the integral representation of the modified Bessel function](https://dlmf.nist.gov/10.32.E7). Thus, up to common factors, the static auto spectrum has radial norm $\int_0^\infty r^5 K_0(r)^2\,dr=16/15$. Applying $cA_\lambda/\beta$ replaces $K_0$ by $\lambda K_0-rK_1$. The ratio of the squared radial norms is

$$
\frac{\int_0^\infty r^5(\lambda K_0-rK_1)^2\,dr}
{\int_0^\infty r^5 K_0^2\,dr}
=(\lambda-3)^2+\frac97 .
$$

For example, integration by parts using $K_0'=-K_1$ gives the cross ratio 3. The $r^7 K_1^2$ ratio is $72/7$ by inserting [the exponential integral](https://dlmf.nist.gov/10.32.E10) for each Bessel factor and integrating over $r$. This independently recovers the last polynomial factor.

To estimate the finite-size correction to the late rate, replace $K_0-rK_1$ in the numerator by the full plateau form factor

$$
\mathcal B(r)=\frac{6c}{\beta J}
 \int d^3X\, K(\mathbf X)n(Z)K_0(r n(Z))
                 \exp(i r\beta X/c),
$$

where $X$ is one transverse coordinate. Before convolution with the density ball, the axial kernel is $m z_0 k(Z/z_0)$ times a transverse delta function. On positive $u$, $k(u)=(1/q-1)u$ up to $q$, then $1-u$ up to 1, then zero. Extend by oddness. The script averages the shifted kernel over the sphere using a disk transform $2J_1(v)/v$ on each transverse slice. With $a/z_0=0.1$, $q=0.1$ and $\beta z_0/c=0.005$ the resulting full-to-leading rate ratio is **1.0000248944**. This controls the zero-frequency contribution. It does not certify all transient frequencies.

## 5. Numerical example

Use $d=1$ mm, $m=m_P$, $M=10m$, $a=50\,\mu\mathrm m$, $T=100d/c$. Put $b=\beta T$ and $h=H/T$. At $b=1$ the acceleration is about $8.99\times10^{17}\,\mathrm{m\,s^{-2}}$. These are parameter studies, with no claim of laboratory feasibility.

| $b$ | $N(h=1)$ | $N(h=100)$ | Late $dN/dh$ |
|---:|---:|---:|---:|
| 0 | $1.29744274\times10^{-10}$ | $1.29744105\times10^{-10}$ | 0 |
| 0.1 | $1.29986543\times10^{-10}$ | $1.29986388\times10^{-10}$ | $6.10745726\times10^{-22}$ |
| 1 | $1.54946332\times10^{-10}$ | $1.55551087\times10^{-10}$ | $6.10745726\times10^{-15}$ |
| 2 | $2.44820284\times10^{-10}$ | $3.22213999\times10^{-10}$ | $7.81754529\times10^{-13}$ |

A positive late slope can be hidden beneath the switching transient. Even at $b=1$ it takes roughly $2.5\times10^4$ ramp durations for the linear contribution to match that transient. An estimate made using only a short hold could easily miss the asymptotic effect. Extrapolating to extremely long boosts also requires control of the drive and the ultraviolet validity of the model.

Run [the numerical checks](verify_rindler_spectrum.py) from the repository root with NumPy and SciPy.

~~~sh
python verification/paper3_horizon_turnstile/verify_rindler_spectrum.py
~~~

The script verifies the ramp transform by direct quadrature, the zero-acceleration normalization, the large-hold slope by finite differences, the boost zero mode by a separate radial integral, and the finite-size result by panel refinement. These are numerical consistency checks of the model.
