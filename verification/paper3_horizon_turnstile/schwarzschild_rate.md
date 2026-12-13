# A far Schwarzschild hole exposed to the mirror source

This is a **zero-frequency, applied-tide calculation**. It adds a black-hole check to the [de Sitter calculation](curved_horizon.md), where the entire ramp spectrum is available. For Schwarzschild we calculate the horizon contribution to the **late slope**. The opening and closing transients would require the full frequency-dependent propagation. We do not infer them by extending a low-frequency absorption formula to arbitrarily high frequencies.

## 1. Specify the field incident on the hole

Write $r_g=GM_{\rm BH}/c^2$ (half the Schwarzschild radius), $\kappa=c/(4r_g)$ in inverse seconds, and $D$ for the distance from the hole to the laboratory midpoint, along the source axis. Require $D\gg r_g,d$ with branch masses negligible relative to $M_{\rm BH}$. Work to leading Newtonian order in the stationary applied tide, neglect magnetic tides, and exclude extra branch-dependent tides of the equipment maintaining the lab. Use the regular equilibrium state for the horizon free data. Durations refer to the external time coordinate, equal to lab proper durations to the retained order in $r_g/D$.

The mirror matter has the same two locations and compensating support as the [free source](escaped_radiation.md). The proper-time ramp has a long stationary plateau of duration $H$. At leading order we impose the tidal field created by that mass distribution. This is a boundary condition on the external field. A complete conserved model of the distant support, including the means of holding the lab against gravity, would have to reproduce it. The support of the laboratory as a whole can itself change this input.

With $q=m/M$, $z_0=d/2$ and $J=2m(1-q^2)z_0^3$, the first unequal Newtonian potential at the hole is $-GJ/D^4$ up to orientation. Differentiating twice and imposing axial symmetry and tracelessness gives

$$
\Delta E=\frac{10GJ}{D^6}\operatorname{diag}(1,1,-2),\qquad
\Delta E_{ij}\Delta E_{ij}=600\,G^2J^2/D^{12}.
$$

This **quadrupolar tide at the hole** comes from the **octupole about the lab midpoint**. Local expansion at the distant hole and expansion at the source refer to different origins.

## 2. Normalize with two classical calculations

In coordinates following the generators, [Taylor and Poisson, Eqs. (3.16), (8.1) and (9.1)](https://arxiv.org/pdf/0806.3052#page=24) give the leading horizon deformation and tidal heating law. Set $P=I-\mathbf n\mathbf n^\top$. The dimensionless transverse strain difference on a sphere of radius $2r_g$ at the plateau is

$$
s=-\frac{(2r_g)^2}{6c^2}\,[\,2P\Delta E P+(\mathbf n^\top\Delta E\mathbf n)P\,].
$$

The integral of the squared bracket over the unit sphere equals $(32\pi/5)\Delta E_{ij}\Delta E_{ij}$ by the second and fourth angular moments. Hence

$$
\hbar C_H=\frac{c^3(2r_g)^2}{32\pi G}\int |s|^2d\Omega
=\frac{16r_g^6}{45Gc}\,\Delta E_{ij}\Delta E_{ij}.
$$

Independently, the right side is exactly the coefficient of $\dot F_T^2$ in the leading classical power absorbed from a slowly varying **difference tide** $\Delta E F_T$. This is the power of the difference waveform as in the inertial calculation. Subtracting individual branch powers would also pick up interference with common tides and does not give this coefficient.

## 3. Thermal weight, plateau and domain

In the affine vacuum the squared norm of the strain data restricted to the positive half of the affine line carries the Killing-frequency weight $\omega\coth(\pi\omega/\kappa)$. This is the **uncorrected** norm in [DKSW, Eq. (30)](https://arxiv.org/pdf/2501.04773#page=6). At the adiabatic order where the profile follows the applied tide,

$$
N_H=C_H\int_0^\infty\frac{d\omega}{\pi}
   \omega\coth(\pi\omega/\kappa)|\widetilde F_T(\omega)|^2 .
$$

The zero-frequency weight is $\kappa/\pi$. For any fixed smooth opening and return with the same static response and integrable transient corrections, the long plateau gives the same coefficient of $H$. With $V=e^{-N_H/2}$ for this channel alone, the leading slope is

$$
\boxed{\lim_{H\to\infty}\frac{dN_H}{dH}
 =\frac{C_H\kappa}{\pi}
 =\frac{160}{3\pi}\frac{GJ^2 r_g^5}{\hbar D^{12}}
 =\frac{10}{3\pi}\left(\frac m{m_P}\right)^2
 (1-q^2)^2 \frac{c\,d^6 r_g^5}{D^{12}}.}
$$

The limit denotes the leading stationary-background rate, within the regime in which the environment and driving apparatus can persist. The decay rate of visibility is half that expression. For $r_g=15$ km, $D=100 r_g$, $m=m_P$, $q=0.1$ and $d=1$ mm, the exponent slope is $dN_H/dH\simeq1.82\times10^{-63}\,\mathrm{s}^{-1}$. This is an estimate of the horizon term for the specified illumination. It excludes radiation to infinity, other environments and any claim about the lifetime of an actual hole. A short ramp with $cT=100d$ at that distance is far outside the near-zone switching approximation, so the numerical example quotes only the static coefficient.

**Later control.** In the slow, constant-transfer model, use component $\ell=0$ of the [two-cut calculation](horizon_cut.md) with $k=\kappa T>0$ and $A=C_H$. The same integral bound gives

$$
\Delta N_H\le\frac{C_H}{8\pi}
 \left[\mathbb E[-\ln(1-e^{-kU})]\right]^2,\qquad U\sim\mathrm{Beta}(15,15).
$$

Indeed the integral of $k/(e^{ky}-1)$ from $U$ to infinity equals $-\ln(1-e^{-kU})$. The bound is independent of the hold. Thus even unlimited later control of this idealized adiabatic waveform cannot remove its growing term. This finite-cut statement **assumes the adiabatic response for the whole pulse**, including the end. The full scattering problem can have tails and angle-dependent propagation delays, so we give no exact Schwarzschild finite-cut percentages for the fast lab protocol.

Run [the verification](verify_schwarzschild_rate.py) with NumPy. It compares the direct axial tide with the multipole expansion, integrates the horizon strain independently of the heating formula, tests the radial and equal-mass scalings, and checks the zero-frequency limit and a separate control bound.

~~~sh
python verification/paper3_horizon_turnstile/verify_schwarzschild_rate.py
~~~
