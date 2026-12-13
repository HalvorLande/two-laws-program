# A gravitational record that leaves the laboratory

Can an isolated interferometer retain a recoverable phase after its outgoing waves have escaped? In linearized gravity on Minkowski space, **only the part of the outgoing field that differs between branches carries path information**. For the mirror histories below the leading difference is a mass octupole. Its squared coherent displacement scales as the inverse sixth power of the switching time at fixed relative hold. The full-band signal approaches a finite plateau as the hold grows.

This calculation treats the freely radiated field as the recorder. It is independent of the [calibrated oscillator example](decoder.md). The result applies to an inertial lab in vacuum, without an absorber, a persistent Killing horizon, sustained acceleration or a separate monitoring detector. Those systems can have additional channels. See the [combined recovery calculation](record_recovery.md#4-closing-the-source-trajectory) for axial probes sharing the same radiation modes. The notation here uses $T$ for a source ramp and $q$ for a mass ratio.

## A conserved source with recoil

Let $d$ be the maximum separation of the signal mass across branches, $z_0=d/2$, $q=m/M\le 1$. On one branch the two centers along the unit axis $e$ are $z(t)$ and $-qz(t)$. Reflect both positions for the other branch. Start and finish at rest at zero. The two components are ideal overlapping spherical distributions with the same unit-integral density profile $w$ of radius $a$. This approximates neither contact forces between rigid spheres nor a detailed apparatus. We prescribe the complete source including the stress needed for acceleration.

Write $w_A=w(\mathbf x_\perp,Z-z_A(t))$, $W_A=\int_{-\infty}^Z w(\mathbf x_\perp,s-z_A(t))\,ds$. In coordinates $x^0=ct$ take the nonzero components

$$
T^{00}=c^2(\rho_{\rm frame}+\sum_A m_A w_A),\qquad
T^{0Z}=T^{Z0}=c\sum_A m_A\dot z_A w_A,\qquad
T^{ZZ}=\sum_A m_A(\dot z_A^2 w_A-\ddot z_A W_A).
$$

The frame density is static and common to both branches. It can be chosen large enough to support the axial stress while remaining weakly gravitating. The net stress has compact support since $\sum_A m_A\ddot z_A=0$ and the transverse profiles agree. Using $\partial_t w_A=-\dot z_A\partial_Z w_A$ and $\partial_Z W_A=w_A$ gives $\partial_\mu T^{\mu\nu}=0$ exactly on the background. The construction specifies a conserved source for a field calculation. It leaves open a material realization, causal control and other possible records of the actuator. We assume the latter are reversibly reset and neglect radiation reaction.

Set $u=t/T$ for opening duration $T$, $h=H/T$ for hold time $H$, and $L=1+h$. With $n=14$ define the probability density $p(u)=u^n(1-u)^n/B(n+1,n+1)$ on $[0,1]$ and zero elsewhere. Let $P$ denote its CDF. Choose

$$
F(u)=P(u)-P(u-L),\qquad z(t)=z_0 F(u)^{1/3}.
$$

Thus the **octupole** ramps with derivative $p$, holds for $H$, then returns in time $T$. The positions start and finish as the fifth power of distance in time from the endpoint. The center of mass stays fixed. Spherical internal second moments contribute only traces to the mass octupole. All even mass multipoles coincide on the two branches. There is no radiating current multipole for this axisymmetric nonrotating longitudinal motion.

## Radiated difference and the quantum state

Use the outgoing weak-field solution at large radius $r$,

$$
h_{ij}^{\rm TT}=\frac{4G}{c^4r}\Lambda_{ij,kl}(\mathbf n)
  \int T^{kl}(t-r/c+\mathbf n\cdot\mathbf x/c,\mathbf x)\,d^3x ,
$$

where $\Lambda$ projects transverse and trace-free. Let $\mu=\mathbf n\cdot e$ and $\Delta$ subtract the reflected history. The equal-time stress integrals agree. The first retardation term uses

$$
\int Z\,\Delta T^{ZZ}\,d^3x =\frac16\frac{d^2}{dt^2}
\int Z^3\,\Delta T^{00}\,d^3x/c^2
=\frac{J}{6}\frac{d^2}{dt^2}F(t/T),\qquad
J=2m(1-q^2)z_0^3.
$$

This follows by two integrations by parts using conservation. Hence $\Delta h_{ij}^{\rm TT}=2GJ\mu\,\Lambda_{ij,kl} e_k e_l\,\partial_t^3 F/(3c^5r)$ to leading order, evaluated at retarded time. Its angular norm uses $\|\Lambda(ee)\|^2=(1-\mu^2)^2/2$. Integrating the flux $c^3 r^2\|\partial_t\Delta h^{\rm TT}\|^2/(32\pi G)$ gives

$$
P_\Delta(t)=\frac{2G J^2}{945 c^7}[\partial_t^4 F(t/T)]^2,\qquad
w_\Omega=\frac{105}{32\pi}\mu^2(1-\mu^2)^2,\quad \int w_\Omega\,d\Omega=1 .
$$

As a normalization check, the STF tensor $e_{\langle i}e_j e_{k\rangle}$ has squared norm $2/5$, giving the same result from the $1/189$ luminosity coefficient in [Simone, Poisson and Will, Eq. (2.1)](https://arxiv.org/pdf/gr-qc/9506080#page=2). $P_\Delta$ is the power **of the difference waveform**. Each individual branch also emits common quadrupole radiation. Subtracting the two branch energies would miss the record entirely.

For a prescribed branch source the free radiative field starts in vacuum and is driven linearly. Its interaction-picture commutator at unequal times is a scalar, so time ordering gives a displacement times a phase. With the same static dressing before and after, the conditional outgoing states are coherent. In orthogonal outgoing modes the squared displacement difference is $N=\|\alpha_0-\alpha_1\|^2=\int dE_\Delta/(\hbar\omega)$. See [Danielson, Satishchandran and Wald, §II](https://arxiv.org/pdf/2301.00026#page=4) for the coherent-state argument and its gravitational extension.

Take $\widetilde F(x)=\int F(u)e^{ixu}du$, $x=\omega T>0$. Parseval and $F'=p(u)-p(u-L)$ give

$$
\begin{aligned}
N&=\frac{2GJ^2}{945\hbar c^7 T^6}\,\mathcal I(h)
=\frac{8}{945}\left(\frac{m}{m_P}\right)^2(1-q^2)^2
  \left(\frac{z_0}{cT}\right)^6\mathcal I(h),\\
\mathcal I(h)&=\frac1\pi\int_0^\infty x^7|\widetilde F(x)|^2 dx
=\frac2\pi\int_0^\infty x^5|\widetilde p(x)|^2[1-\cos(Lx)]\,dx .
\end{aligned}
$$

Here $m_P^2=\hbar c/G$. The frequency integrand goes as $x^7$ near zero for fixed $h$. The energy has an additional factor $\hbar x/T$ under the integral. Since the two switching pulses have disjoint interiors, $E_\Delta=2GJ^2[2\int_0^1(p''')^2du]/(945c^7 T^7)$, independent of hold time. The number retains an interference term.

## Hold-time theorem

Let $U,V$ be independent draws from $p$. Define $A=\int_0^\infty x^5|\widetilde p(x)|^2dx$. Then

$$
\boxed{\mathcal I(h)=\frac2\pi\left[A+120\,\mathbb E(L+U-V)^{-6}\right]} .
$$

Indeed $|\widetilde p|^2=\mathbb E\exp[ix(U-V)]$. Insert $e^{-\delta x}$ in the cosine term and integrate at fixed $U,V$. The real part of $120/[\delta-i(L+U-V)]^6$ tends to $-120/(L+U-V)^6$. Its absolute value is dominated by the positive reciprocal power, integrable even at $L=1$ because both endpoints vanish to order 14. The original frequency integral converges absolutely. Thus the full-band number **decreases strictly** to a nonzero plateau for $q<1$, with excess asymptotic to $240/(\pi L^6)$ in $\mathcal I$. A frequency filter can change monotonicity.

For an independent normalization, [Poisson's Bessel formula](https://dlmf.nist.gov/10.9.E4) gives $\widetilde p(x)=e^{ix/2}(2n+1)!!\,j_n(x/2)/(x/2)^n$ with spherical Bessel $j_n$. Using [DLMF 10.22.57](https://dlmf.nist.gov/10.22.E57) at order $n+1/2$ and exponent $2n-4$ gives

$$
A=64\,\frac{[(2n+1)(2n-1)(2n-3)]^2}{(2n-2)(2n-3)(2n-4)} .
$$

## Retardation and finite-size check

For these specific sources one can keep the full spatial phase. With $k=\omega/c$, $k_Z=k\mu$, and common form factor $W(ka)$ the spatial Fourier transform at fixed time obeys

$$
\int e^{-ik\mathbf n\cdot\mathbf x}\Delta T^{ZZ}(t,\mathbf x)\,d^3x
=\frac{2im W(ka)}{k_Z^2}\partial_t^2
  [\sin(k_Z z(t))-q^{-1}\sin(q k_Z z(t))] .
$$

This follows directly by conservation in spatial Fourier space, with the continuous limit at $k_Z=0$. For a uniform ball $W(v)=3(\sin v-v\cos v)/v^3$. Relative to the leading waveform the temporal transform of $F$ becomes that of $W Q_y(F)$, where $y=k_Z z_0$ and

$$
Q_y(f)=\frac{-6[\sin(y f^{1/3})-q^{-1}\sin(qy f^{1/3})]}{(1-q^2)y^3},
\qquad
Q'_y(f)=\operatorname{sinc}\left(\frac{1+q}{2}y f^{1/3}\right)
\operatorname{sinc}\left(\frac{1-q}{2}y f^{1/3}\right).
$$

Here $\operatorname{sinc}(v)=\sin(v)/v$, $q<1$. The equal-mass difference vanishes exactly. The script integrates the differentiated pulse with $Q'_y$, then the reflected return, before squaring and integrating over directions and frequency.

There is also a full-band plateau at finite size. At each $\mu$, the transformed opening derivative $W\int p(u)Q'_y(P(u))e^{ixu}du$ is the characteristic function of

$$
Y=U+\frac{a}{cT}B+\frac{\mu z_0}{cT} P(U)^{1/3}
  \left[\frac{1+q}{2}D_1+\frac{1-q}{2}D_2\right]
$$

with mutually independent $U$ as above, $D_i$ uniform on $[-1,1]$ and $B$ the projection of a point uniform in the unit ball on a fixed axis. Denote the characteristic function by $g(x)$. The full differentiated waveform gives $g(x)-e^{ix(2+h)}\overline{g(x)}$ because the return is time reversed. For strictly subluminal switching, the map from $U$ to $Y$ at fixed offsets has derivative bounded away from zero. Its smooth endpoint behavior and the vanishing of $p$ ensure convergence of $A_\mu=\int_0^\infty x^5|g|^2dx$. For $H>2(z_0+a)/c$ the two projected pulses are disjoint. The same damping argument gives the directional shape factor

$$
\frac2\pi\left[A_\mu+120\,\mathbb E(2+h-Y-Y')^{-6}\right]
$$

with $Y'$ an independent copy. Its weighted angular average is strictly decreasing to a finite limit. This result concerns the specified conserved source in linearized gravity. Long-time growth from absorption at an actual [Killing horizon](https://arxiv.org/abs/2301.00026) involves different boundary conditions.

## Escaped modes and the best local reversal

Split the outgoing modes between a controlled set and an escaped set $E$. At leading order obtain $N_E$ by retaining only $(\omega,\Omega)\in E$ in the number integral with measure $w_\Omega\,d\Omega$. A passive beam splitter with lost fraction $\ell(\omega,\Omega)$ into vacuum gives the corresponding weighted integral. For each branch the output factorizes into coherent states on the two sets. With branch priors $1/2$,

$$
V_E=|\langle\alpha_{0,E}|\alpha_{1,E}\rangle|=e^{-N_E/2},
\qquad e_{\rm opt}(E)=\frac{1-\sqrt{1-V_E^2}}2 .
$$

The second quantity is the minimum one-shot error for a hypothetical observer holding all escaped modes, by [binary pure-state discrimination](decoder.md). $V_E$ is the optimal deterministic recovery factor for an **unknown** logical coherence in the lab. While the path qubit can still be controlled, a branch-controlled displacement can reset all available modes to a common state. Correct the known phase. Tracing out $E$ leaves a dephasing channel with off-diagonal multiplier $V_E$.

To see optimality, prior to that displacement the accessible system is isometric to the same dephased qubit, via $|b\rangle\mapsto|b\rangle|\alpha_{b,\rm controlled}\rangle$. The two input states $(|0\rangle\pm|1\rangle)/\sqrt2$ have output trace distance $V_E$. No deterministic local recovery can increase it. The controlled reset attains this distance and preserves the logical populations. This excludes perfect reversal for arbitrary inputs whenever $N_E>0$. It does not exclude preparing a known state from scratch.

A local loss of control is sufficient for this bound. No independent destruction of global coherence has been inferred. Recovering every outgoing mode would allow the inverse, and no finite $N_E$ in this model gives a perfectly readable bit. A freely propagating pulse crossing the edge of a finite causal diamond is inaccessible only relative to a specified observer and recovery region.

## Numerical controls

Run [verify_escaped_radiation.py](verify_escaped_radiation.py) with Python and NumPy from the repository root.

~~~sh
python verification/paper3_horizon_turnstile/verify_escaped_radiation.py
~~~

For $m=m_P$, $M=10m$, $d=1$ mm, $a=50\,\mu\mathrm m$, $cT/d=100$, the leading octupole results with all modes escaping are

| $H/T$ | $\mathcal I$ | $N$ | $1-V_E$ |
|---:|---:|---:|---:|
| 0 | 1,000,893.397 | $1.297586797\times10^{-10}$ | $6.487933984\times10^{-11}$ |
| 1 | 1,000,782.276 | $1.297442736\times10^{-10}$ | $6.487213680\times10^{-11}$ |
| 4 | 1,000,780.978 | $1.297441054\times10^{-10}$ | $6.487205270\times10^{-11}$ |
| $\infty$ | 1,000,780.973 | $1.297441048\times10^{-10}$ | $6.487205238\times10^{-11}$ |

At $H=T$ the difference energy is $7.138\times10^{-34}$ J and the mean angular frequency is $5.217\times10^{10}\,\mathrm{s}^{-1}$. The optimal error from the entire radiative record is **0.4999943**. The northern hemisphere below $\omega T=20$ carries 34.007% of $N$. On the band $\omega T\le80$ the finite-source count divided by the octupole approximation is 0.999645. This comparison controls retardation on that band alone. The exact plateau argument is independent of this numerical cutoff.

The script compares direct Fourier integration with the hold-time identity and Parseval energy, checks the angular normalization and equal-mass null, and recovers the SI count as $E_\Delta/(\hbar\bar\omega)$. At fixed $H/T$ doubling $T$ divides the leading number by 64. Thus a static branch displacement and mass, even together with a finite hold, are insufficient to determine a radiative record.
