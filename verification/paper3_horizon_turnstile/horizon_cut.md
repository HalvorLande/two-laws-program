# How much can a later pulse repair?

**Result for the closed mirror histories.** In a free radiative model the best correction made *after* return removes at most a bounded amount from the exponent of the lost coherence, uniformly in the duration of the preceding hold. The bound includes an unlimited future for sending the correction. The Rindler and de Sitter terms that grow linearly with the hold therefore persist. For fixed hold there is still partial recovery. None of these statements forces a finite-time, exactly orthogonal record.

This is an application of the optimal horizon purification of [Danielson, Kudler-Flam, Satishchandran and Wald (DKSW), Eqs. 27–35](https://arxiv.org/pdf/2501.04773#page=6). [Danielson and Satishchandran, §§II–IV](https://arxiv.org/pdf/2512.20754) develop the broader operator-algebraic framework. Here we specialize to a closed pulse, give the finite-deadline version by a change of affine coordinate, and derive bounds and delay laws for the particular source. We use no tensor product over infinitesimal time bins.

## 1. Define which control is being optimized

Let $f(V)$ be the **difference of the two real outgoing radiative profiles** on a complete null surface in its affine vacuum. Use radiative transverse tensor components and include their angular measure and normalization in the squared norm. $V$ is an affine coordinate along each generator. Data for these histories have compact support, zero final memory and finite norm. For one normalized real component use

$$
\mathcal I[f]=\frac1\pi\int_0^\infty \omega|\widetilde f(\omega)|^2 d\omega
=\frac1{2\pi}\iint_{\mathbb R^2}
   \frac{[f(V)-f(W)]^2}{(V-W)^2}\,dV\,dW .
$$

The right identity follows from Parseval and $\int_{\mathbb R}(1-\cos x)x^{-2}dx=\pi$. For the dimensionless profiles below $N=A\sum_j\mathcal I[f_j]$ is the squared difference displacement, $V_{\rm uncorr}=e^{-N/2}$, and

$$
A=\frac{8}{945}\left(\frac{m}{m_P}\right)^2
 (1-q^2)^2\left(\frac{d}{2cT}\right)^6 .
$$

Here $q=m/M$ and $T$ is the duration of one ramp. The same $A$ applies to the flat, accelerated and de Sitter **point multipole** calculations, with the specified support completions.

Assume no one intercepted the original radiation. An intervention starting at cut $C$ and ending at $D>C$ may add **any** real branch-dependent free data supported on $(C,D)$. Admit limits in the energy norm. We assume all outgoing channels in that interval can be controlled without generating extra records. The target is arbitrary source qubit recovery with access to a branch phase reference. For this control algebra the best remaining factor is

$$
\lambda_{\rm opt}=\exp[-(N-\Delta N)/2],\qquad
\Delta N=A\sum_j\left(\mathcal I[f_j]-\inf_{g_j}\mathcal I[f_j+g_j]\right).
$$

The best entanglement fidelity is $(1+\lambda_{\rm opt})/2$. The [real-subspace projection argument](collector.md#2-exact-optimality-for-a-real-space-of-permitted-smearings) gives both a coherent cancellation and an inaccessible quadrature that bounds even more general recoveries on this algebra. Restricting the actuator to the original source trajectory or a smaller subset of the interval can only reduce the improvement. Allowing access to the **earlier** field via an already deployed collector changes the problem. The cuts denote when data may reach the radiation surface. Translating a finite deadline into a protocol that returns a classical message to the lab can impose further delays.

## 2. Two cuts, two time scales

Suppose $f$ ends at or before $C$. The Möbius map $w=(V-C)/(D-V)$ sends the permitted interval to the positive half-line, and its complement to the negative half-line. For $D=\infty$ use $w=V-C$. The two-point integral for $\mathcal I$ is unchanged because $dw\,dw'/(w-w')^2=dV\,dV'/(V-V')^2$. The pole and infinity exchange points of zero measure. Compactly supported smooth controls in one open interval map to such controls in the other. On both sides set $v=\ln|w|$, and let $p(v)$ be the original data on $w<0$ and $g(v)$ the later control on $w>0$.

For clarity the quadratic form in the common log coordinate is

$$
\frac1\pi\int_0^\infty \nu \left[
 \coth(\pi\nu)(|\hat p|^2+|\hat g|^2)
 -2\,\operatorname{csch}(\pi\nu)\operatorname{Re}(\hat p^*\hat g)
 \right]d\nu .
$$

This follows also by splitting the affine integral into equal and opposite signs of $w$. The two kernels become $1/[4\sinh^2((v-v')/2)]$ and $1/[4\cosh^2((v-v')/2)]$, with the differences retained at coincidence. Completing the square gives $\hat g_*=\operatorname{sech}(\pi\nu)\hat p$. The minimized weight is $\nu\tanh(\pi\nu)$ and is positive at every nonzero frequency. Thus even with no deadline a nonzero earlier pulse cannot be completely canceled. The frequency here is conjugate to **distance from the cuts in log coordinates**, not to the source clock. Applying a thermal fidelity factor directly to the source spectrum would describe a different subsystem.

For $J(V)=|dv/dV|$ and $v(V)=\ln[(C-V)/(D-V)]$ on the original support, the exact improvement per component is

$$
\Delta\mathcal I=\frac1{8\pi}
 \iint f(V)f(W) J(V)J(W)
 \operatorname{sech}^2\!\left(\frac{v(V)-v(W)}4\right)dV\,dW .
$$

Indeed the cosine transform of $2\nu/\sinh(2\pi\nu)$ is $\tfrac18\operatorname{sech}^2(s/4)$. With no deadline take $v=\ln(C-V)$. Delaying the **start** shrinks the allowed space. Extending the **deadline** enlarges it. These two effects have opposite signs.

A bound independent of the detailed shape follows for support in $[B,E]$, width $W_0=E-B$, and gap $g_0=C-E>0$. Grant unlimited future control, use $\operatorname{sech}^2\le1$ and apply Cauchy–Schwarz to $\int |f|/(C-V)$. The exterior part of the two-point norm alone is at least $4\|f\|_2^2/(\pi W_0)$. Consequently

$$
\frac{\Delta\mathcal I}{\mathcal I}
 \le \frac{W_0^2}{32g_0(g_0+W_0)} .
$$

This bound describes a **late start** and makes no small-gap estimate.

## 3. The signed waveform matters

Write $h=H/T$ for relative hold, $u$ for retarded source time in units $T$, and $L=1+h$. Use the original beta pulse $p_{15}$ with CDF $P$. Its octupole history is $F(u)=P(u)-P(u-L)$ with end $u_e=2+h$. The dimensionless surface gravity $k$ is zero in inertial space, $a_{\rm acc}T/c$ in Rindler, and $cT/R_{\rm dS}$ in de Sitter. In equations below $D_u=\partial_u$.

| Environment | Normalized real data, summed as orthogonal components |
|---|---|
| [Inertial null infinity](escaped_radiation.md) | $D_u^3 F$ |
| [Central de Sitter horizon](curved_horizon.md#3-signed-outgoing-horizon-data) | $P_3F$ |
| [Supported axial Rindler horizon](rindler_spectrum.md#affine-horizon-waveform) | $P_3 F$ and $\sqrt{28}\,k P_2 F$ |

Here $P_\ell=\prod_{j=1}^\ell(D_u+j k)$. The source-derived signs are crucial. Replacing any $+jk$ by $-jk$ would preserve the original frequency-domain power and change the recoverability. For Rindler the two angular components are orthogonal after using the same retarded source cut on each generator. The affine scale factor depends on the generator, but cancels separately in its norm. The Rindler result uses the stress that matches the proper mass density. Other ways of holding a source accelerated can have different induced multipoles.

Shift the affine coordinate so the end is zero,

$$
z(u)=\frac{e^{k(u-u_e)}-1}{k},\quad Z=1+kz,\quad
P_\ell F=\partial_z^\ell(Z^\ell F).
$$

Use $z=u-u_e$, $Z=1$ at $k=0$. The identity follows by induction. It gives the first $\ell$ vanishing affine moments by integration by parts. At delays $0\le s<d_{\rm end}$ in ramp units following the end, take $C=z(u_e+s)$, $D=z(u_e+d_{\rm end})$. These are cuts at retarded source time, *not* simultaneous affine intervals of equal length on unrelated generators.

## 4. Positive numerical formula and a bound uniform in hold time

Let $a=1/C$, $b=1/D$, with $a=\infty$ for immediate intervention and $b=0$ for unlimited time. A useful identity for $A_1,A_2>0$ is

$$
\frac{4}{\sqrt{A_1 A_2}(\sqrt{A_1}+\sqrt{A_2})^2}
=\int_0^1 \frac{2t\,dt}{[(1-t+tA_1)(1-t+tA_2)]^{3/2}}.
$$

Substitute $A_i=(1-a z_i)/(1-b z_i)$ and change variables to $r=b+(a-b)t$ in the two-cut kernel. For a component $P_\ell F$, integration by parts yields

$$
\Delta\mathcal I_\ell=\frac{1}{4\pi}\int_b^a(r-b)
 \left[\int_0^{u_e} F(u)Z^{\ell+1}
  \partial_z^\ell\left((1-bz)^{-1/2}(1-rz)^{-3/2}\right)\,du\right]^2dr .
$$

The ramp and its derivatives vanish appropriately at the endpoints. The immediate-start and infinite-deadline limits follow from increasing control intervals. The integrand uses nonnegative weights and avoids subtracting nearly equal large norms.

**Uniform bound.** Maximize the allowed future interval by taking $b=0$, $a=\infty$. Set $y=u_e-u$, $\zeta=-z$. The derivative becomes $(3/2)_\ell r^\ell (1+r\zeta)^{-3/2-\ell}$ with rising factorial $(\cdot)_\ell$. Minkowski's integral inequality and

$$
\int_0^\infty \frac{r^{2\ell+1}dr}{(1+r\zeta)^{2\ell+3}}
= \frac{\zeta^{-2\ell-2}}{2\ell+2}
$$

bound the square root of the improvement. Since $F(u_e-y)=P(y)-P(y-L)\le P(y)$ and $Z/\zeta=k/(e^{ky}-1)\le1/y$, integrating against $P(y)$ yields, for $U\sim\mathrm{Beta}(15,15)$,

$$
\boxed{\Delta\mathcal I_\ell\le
 \frac{[(3/2)_\ell]^2}{8\pi(\ell+1)}
 \left(\frac{\mathbb E\,U^{-\ell}}{\ell}\right)^2}
\qquad(\ell=2,3).
$$

These bounds are 0.928135 for order two and 19.186272 for order three, rounded up. For Rindler add the order-three bound and $28k^2$ times the order-two bound. The estimate is independent of $h$. The nonnegative integral also increases to a finite limit with $h$ at fixed relative cuts, because $P(y)-P(y-L)$ increases pointwise. The visibility papers' terms linear in $h$ therefore survive optimization over all later free data. This claim concerns **control beginning after the prescribed return**, with no access to prior packets.

**Late-start laws.** With $b=0$, $a\to0$ and fixed pulse,

$$
\Delta\mathcal I_\ell\sim
\frac{[(3/2)_\ell]^2 a^{2\ell+2}}{8\pi(\ell+1)}
\left[\int_0^{u_e} Z^{\ell+1}F(u)\,du\right]^2 .
$$

This is the small-$r$ limit of the positive integral. For flat space $a=1/s$ and the leading improvement is $11025(1+h)^2/(2048\pi s^8)$. For $k>0$, $a\sim k e^{-ks}$, giving $e^{-8ks}$ in de Sitter and $e^{-6ks}$ for this Rindler support because of its order-two component. These rates describe **the improvement left to a late intervention**, not the decay of visibility with hold duration.

## 5. Numerical controls

At $H=T$ every entry below is $\Delta N/N$, a **fraction of the exponent**. Each interval is a permitted control window in units of $T$ after the closing ramp. A value of $10^{-6}$ removes one millionth of the exponent. It says nothing about absolute visibility without $N$.

| Setting | $k$ | $[0,0.25]$ | $[0,\infty)$ | $[0.5,\infty)$ | $[2,\infty)$ |
|---|---:|---:|---:|---:|---:|
| Inertial, no collector | 0 | 8.89e−6 | 1.84e−5 | 1.93e−7 | 5.42e−10 |
| Rindler | 1 | 2.08e−6 | 3.58e−6 | 1.17e−8 | 2.37e−13 |
| de Sitter | 1 | 1.02e−6 | 1.51e−6 | 8.43e−10 | 4.16e−16 |
| Rindler | 5 | 1.74e−9 | 1.93e−9 | 2.74e−16 | 7.38e−36 |
| de Sitter | 5 | 4.97e−11 | 5.29e−11 | 2.89e−20 | 2.29e−46 |

At $k=1$ the uncontrolled late slopes in units of $A$ per ramp duration are $148/\pi$ for Rindler and $36/\pi$ for de Sitter. In these same units the maximum correction saturates at approximately 4.286 and 1.609 respectively. A large difference in slopes can coexist with an extremely small absolute effect. The point-source approximation and prescribed support are more consequential than the last digits of these quadratures.

[The implementation](verify_horizon_cut.py) checks the log-coordinate kernel against the positive integral, the hyperbolic Fourier identity, the affine bound, monotonicity, quadrature refinement, the flat limit and the late coefficients. From the repository root run

~~~sh
python verification/paper3_horizon_turnstile/verify_horizon_cut.py
~~~
