# How much can time switching improve the tidal receiver?

Keep the [two-site detector](tidal_channel.md), the aperture, the source plus its support, and the allowed observation time fixed. Permit a **common nonnegative switching profile of unit integral** at the two sites, with opposite signs in the readout. Retune the quadrupole strength for each profile. At the reference geometry, the infimum of the mass for 10% one-shot error lies between **19.83 and 28.24 Planck masses** in this model. An explicit time profile reaches **26.86** numerically. The original eight-box pulse requires **153.19**. The finite time available to the detector matters even when its strength is free.

These results apply to the specified qubit, the vacuum of linearized gravity and a static tide during the entire pulse. They give no mass bound for an autonomous horizon or for general quantum detectors.

## 1. Reduce the aperture to an effective time window

Let $T$ be the full switching duration, $\ell$ the radius of each aperture, and $L$ the distance from the midpoint to either probe along $z$. Use

$$
B=T/2+\ell/c,\qquad A=L/c,\qquad x=A/B,\qquad
\widehat f(\omega)=\int f(t)e^{i\omega t}\,dt .
$$

Let $\chi$ have support in $[-T/2,T/2]$ and unit integral. Let $F$ be the normalized radial spatial weighting on the ball of radius $\ell$. Its on-shell Fourier transform is the characteristic function of $z/c$ under $F$, by rotational invariance. Convolve $\chi$ with that one-dimensional projected distribution to get $f$. Then $f$ has support in $[-B,B]$, unit integral and
$|\widehat f|^2=|\widehat\chi|^2|\widehat F(\omega/c)|^2$.
This is an identity for the vacuum noise. The static mean is unchanged by radial averaging because the exterior Newtonian tide is harmonic on the aperture.

Write $N_0$ for the auto variance of the averaged $E_{zz}$ at one site and $N_{2L}$ for the covariance across both sites. With $t_P^2=\hbar G/c^5$, the transverse-traceless vacuum kernel gives

$$
\begin{aligned}
\mathcal E(f)&=\int_0^\infty \omega^5|\widehat f(\omega)|^2\,d\omega,\\
N_0&=\frac{8t_P^2}{15\pi}\mathcal E(f),\\
N_{2L}&=\frac{8t_P^2}{15\pi}\int_0^\infty
\omega^5|\widehat f(\omega)|^2 W(2A\omega)\,d\omega,\\
W(y)&=\int_{-1}^1 p(u)\cos(yu)\,du,\qquad
p(u)=\frac{15}{16}(1-u^2)^2,\qquad
\sigma^2=2(N_0-N_{2L}).
\end{aligned}
$$

The differential $\sigma$ has units of inverse seconds squared. We restrict to finite $\mathcal E$ for the variance calculation. The two windows enter the readout with opposite signs even when their common envelope is nonnegative.

## 2. A sharp bound on one site's noise

For a real window $f$ supported in $[-B,B]$ let $m_j=\int t^j f(t)\,dt$. The following inequality also allows signed weights,

$$
\boxed{\mathcal E(f)\ \ge\ \frac{384}{B^6}m_0^2+\frac{18432}{B^8}m_1^2.}
$$

For unit integral alone the minimizer in this enlarged space of *effective* windows is $w(t/B)/B$, where

$$
w(t)=\frac{16}{5\pi}(1-t^2)_+^{5/2},\qquad
v(t)=8t w(t).
$$

Consequently $N_0\ge 1024\,t_P^2/(5\pi B^6)$. A fixed spatial filter may prevent the effective window from attaining the minimizer.

### Proof

First set $B=1$. The real inner product is the real part of the polarized integral defining $\mathcal E$. [Poisson's Bessel integral](https://dlmf.nist.gov/10.9.E4) and [the Bessel derivative recurrence](https://dlmf.nist.gov/10.6) give

$$
\widehat w(u)=48J_3(u)/u^3,\qquad
\widehat v(u)=384iJ_4(u)/u^3.
$$

The limits at zero give $\int w=1$ and $\int t v=1$. Parity makes the inner product of the two functions zero. Their squared norms are 384 and 18432 since
$\int_0^\infty J_n(u)^2\,du/u=1/(2n)$ for positive integer $n$. Indeed the derivative of
$J_0^2+2\sum_{k=1}^{n-1}J_k^2+J_n^2$
is $-2nJ_n^2/u$ by the same recurrence, and the expression decreases from one to zero.

For smooth $f$ compactly supported inside $(-1,1)$ the two inner products are

$$
\langle w,f\rangle_{\mathcal E}=384\,m_0,\qquad
\langle v,f\rangle_{\mathcal E}=18432\,m_1.
$$

To see this directly, insert $e^{-\varepsilon u}$ in the frequency integrals. For $\Re p>0$, the Laplace transform of $J_n$ is

$$
D_n(p)=\frac{(\sqrt{1+p^2}-p)^n}{\sqrt{1+p^2}} .
$$

This follows by integrating the [angular representation of $J_0$](https://dlmf.nist.gov/10.9.E2) to obtain $D_0$, using $D_1=1-pD_0$, then applying $D_{n+1}=D_{n-1}-2pD_n$. In particular,

$$
D_3(p)=1+4p^2-\frac{3p+4p^3}{\sqrt{1+p^2}},\qquad
D_4(p)=\frac{1+8p^2+8p^4}{\sqrt{1+p^2}}-4p-8p^3 .
$$

At $p=\varepsilon-it$ the real part of $D_3''$ tends to 8 and the imaginary part of $D_4''$ tends to $48t$ as $\varepsilon\downarrow0$, uniformly on compact subsets of $|t|<1$. Multiplying these by 48 and 384 respectively recovers the two inner products. For a general integrable window of finite energy supported in $[-1,1]$, first compress its support slightly about zero preserving its integral, then convolve with a smooth approximate identity inside the gap. Dilation is strongly continuous in the weighted frequency space and the smoothing multipliers are bounded by one. The approximants converge in energy and in both moments. The identities therefore extend to the closed interval. Orthogonal projection onto $w,v$ proves the inequality, with equality on their span. Applying this to $Bf(Bt)$ restores the two powers of $B$.

## 3. Differential bounds

**Nonnegative envelope with spacelike support.** For $B<A$ the cross term has a nonsingular time representation,

$$
N_{2L}=\frac{64t_P^2}{\pi}
\int\!\!\int\frac{f(t)f(t')}{[(2A)^2-(t-t')^2]^3}\,dt\,dt'.
$$

Indeed $W(y)=15[(3-y^2)\sin y-3y\cos y]/y^5$. With the same exponential regulator, the integral of $\sin(h\omega)\cos(\tau\omega)$ on positive frequencies tends to $h/(h^2-\tau^2)$ for $h>|\tau|$. Applying $15(3-3h\partial_h+h^2\partial_h^2)/h^5$ yields $120/(h^2-\tau^2)^3$. The strict gap makes this limit uniform for $h=2A$ over the support. This ordinary function formula must not be used across the light cone or for the coincident auto term.

For nonnegative $f$ the kernel lies between its values at time differences zero and $2B$. Thus

$$
\frac{t_P^2}{\pi A^6}\le N_{2L}\le
\frac{t_P^2}{\pi(A^2-B^2)^3},\qquad
\boxed{\sigma^2\ge\frac{2t_P^2}{\pi B^6}
\left[\frac{1024}{5}-\frac{1}{(x^2-1)^3}\right].}
$$

**Any duration or sign.** The preceding lower bound weakens near $x=1$. A second bound uses
$f_u(t)=f(t-Au)-f(t+Au)$ and the first moment in §2. This window is supported in $[-B-A|u|,B+A|u|]$, integrates to zero, and has first moment $2Au$. Its squared Fourier magnitude contains $2[1-\cos(2A\omega u)]$. Therefore

$$
\begin{aligned}
\sigma^2
&=\frac{8t_P^2}{15\pi}\int_{-1}^1 p(u)\mathcal E(f_u)\,du\\
&\ge\frac{8t_P^2}{15\pi B^6}\,18432\,(4x^2)
\frac{x^2+5x+8}{56(1+x)^5}.
\end{aligned}
$$

The rational factor is the integral of $p(u)u^2/(1+x|u|)^8$, evaluated by substituting $y=(1+x)u/(1+xu)$ on the positive half. It is positive at every finite baseline. This bound allows a common signed switch with unit DC gain. Independent temporal filters or measurements of additional spatial components define different optimization problems.

## 4. How far can the benchmark improve?

Use $d=1\,\mathrm{mm}$, $L=0.75d$, $cT=0.40d$, $\ell=0.025d$, and support mass ratio $m/M=0.1$. Here $x=10/3$. The spatial filter is the convolution of four normalized balls of radius $\ell/4$. Let $\mu_P$ be the absolute differential tide in one branch at the Planck mass, with the recoil correction. For the specified qubit and a freely retuned coupling, the first mass reaching 10% error satisfies $m/m_P=2.13114913\ldots\,\sigma/\mu_P$.

For a feasible upper bound choose the temporal profile $\chi(t)=2w(2t/T)/T$ **before** applying the fixed spatial filter. Because $|\widehat F|\le1$ and $N_{2L}>0$, this choice gives $\sigma^2\le\frac{2048}{5\pi}t_P^2/(T/2)^6$. The switch has two continuous derivatives at its endpoints and finite noise. With smooth switches alone one can approach it by the interior approximation above.

| Switch or bound | $\sigma^2 T^6/t_P^2$ | 10% mass in units of $m_P$ |
|---|---:|---:|
| Analytic lower bound, common nonnegative switch | 4,115.976 | 19.8306 |
| Trial profile with the fixed aperture, numerical | 7,552.938 | 26.8632 |
| Analytic upper bound on the optimum from that trial | 8,344.303 | 28.2354 |
| Convolution of eight boxes of width $T/8$, numerical | 245,616.562 | 153.1892 |

The trial distributes more weight over the available time and reduces high-frequency noise. The factor of 5.70 improvement depends on the permitted switch and retuning. No bound on peak strength, control bandwidth, or probe backreaction has been imposed. The analytic bracket concerns the infimum over this family. It does not identify the optimizer at fixed aperture.

Run [the independent regression](verify_window_bound.py) from the repository root with NumPy and SciPy.

~~~sh
python verification/paper3_horizon_turnstile/verify_window_bound.py
~~~

The checks integrate the Bessel norms and Fourier transforms, verify the angular integral, and compare both pulses against an independent real-space cross calculation. The latter expands $(1-z)^{-3}$ in positive powers of $z=(t-t')^2/(2A)^2\le0.09$ and computes the moments by convolving the constituent distributions. Only the series remainder has an analytic truncation bound in that check. The reported spectral values use quadrature refinement.
