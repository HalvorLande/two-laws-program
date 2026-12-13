# A geodesic laboratory inside a de Sitter horizon

For the [recoiling mirror source](escaped_radiation.md) a central de Sitter observer has **zero proper acceleration and a positive late dephasing rate**. Relative to the flat laboratory the change enters through a different vacuum correlation function. The result also differs from that of an [accelerated flat-space laboratory](rindler_spectrum.md) with the same horizon temperature.

The observable here is the uncorrected visibility $V$ after tracing the field. Write $N=-2\log V$. For the global pure Gaussian vacuum $N$ is a squared displacement norm. It need not equal a particle count in the static patch. The [recovery calculation](record_recovery.md) requires specifying which systems remain under control.

## 1. Same mirror motion, curved support

Denote the de Sitter expansion rate by $h=c/R$ and the hold duration by $H$. Use the central geodesic's proper time $t$, ramp duration $T$ and the same compact beta pulse $p$ as in the flat case. The two centers lie on the axis at $z(t)=z_0 F(t/T)^{1/3}$ and $-qz(t)$, reflected on the other branch. Here $z_0=d/2$, $q=m/M$, $F'(u)=p(u)-p(u-L)$, $L=1+H/T$, and $p$ is the unit-area beta density with parameters $(15,15)$. The leading difference of the mass octupoles has coefficient $JF$ where

$$
J=2m(1-q^2)z_0^3 .
$$

Work in four-dimensional linearized Einstein gravity about de Sitter with constant cosmological constant. Use the Euclidean (Bunch–Davies) state for radiative curvature. Keep the leading spatial multipole, assuming the source size is small compared with $R$ and the radiative wavelengths that dominate the ramp. Neglect the frame's own quantum noise, additional matter fields, nonlinear backreaction and records in the actuator.

**A conserved signed source.** The two prescribed paths alone do not specify the support stresses. Here is one completion in the axial point-body approximation. Let $Z$ be signed proper radial distance. On the axis the static lapse is $n(Z)=\cos(\alpha Z)$, $\alpha=h/c$. Define the signed mass per axial length as the sum of odd pairs $w[\delta(Z-b)-\delta(Z+b)]$ with

$$
(b,w)=(z,m),\quad(qz,-M),\quad(z_f,m_f),\qquad
m_f=\frac{M\sin(\alpha qz)-m\sin(\alpha z)}{\sin(\alpha z_f)} .
$$

The last pair models a small redistribution of a common frame at fixed $z_f=z_0/2$. It vanishes in the flat limit and changes the leading octupole only at relative order $(\alpha z_0)^2$. It cancels the sine moment of the signed density $\Delta\rho$. The cosine moment vanishes by oddness. Thus the solution

$$
K(Z)=\int_{-\infty}^Z \frac{\sin[\alpha(Z-s)]}{\alpha}\Delta\rho(s)\,ds
$$

is compact and odd, with $K''+\alpha^2 K=\Delta\rho$. Use the linear source action difference

$$
\Delta S=-\int dt\,dZ\,K n\,\delta(c^2R_{\hat0\hat Z\hat0\hat Z}+h^2).
$$

The curvature component is in an orthonormal frame. Its background value is $-h^2$ after multiplication by $c^2$, independent of position and frame orientation. Its linear variation is therefore gauge invariant. Varying the compact linear action with respect to the metric defines a background-conserved stress distribution, since its pairing with every pure-gauge perturbation vanishes. A lapse-only variation gives $c^2(\partial_Z^2+\alpha^2)\delta n$ in the integrand multiplying $K$. This follows from the radial sectional curvature $c^2 n''/n$. Integration by parts recovers $-c^2\int\Delta\rho\,\delta n\,dt\,dZ$. This construction fixes the difference source without assuming a particular material can realize it.

For free radiative perturbations the fluctuating part of the orthonormal Riemann component is Weyl. Since $n'(0)=0$ and $\int Z K\,dZ=JF/6$ to leading order, the first coupling is

$$
\Delta H(t)=\frac{J}{6}F(t/T)\,\mathcal A(t),\qquad
\mathcal A=c^2(\nabla_{\hat z} C)_{\hat0\hat z\hat0\hat z}.
$$

The same $1/3!$ appears in the [electric multipole action of Ross, Eqs. (100), (115)](https://arxiv.org/pdf/1202.4750#page=34). The axial projection suffices since the vacuum electric tensor is traceless and its spatial divergence vanishes here. The identical-body case $q=1$ has zero difference including the frame term.

## 2. Local curvature spectrum

Use flat slicing $ds^2=a^2(-c^2d\eta^2+d\mathbf X^2)$ with $a=e^{ht}=-1/(h\eta)$ at the center. The transverse-traceless (TT) metric perturbation $\gamma_{ij}$ sits inside the conformal factor. For $\omega=c|\mathbf k|$ its positive-frequency time factor relative to the flat mode normalization is

$$
u_k(\eta)=\frac{ih}{\omega}(1+i\omega\eta)e^{-i\omega\eta}.
$$

It solves $u''-2u'/\eta+\omega^2u=0$ with early-time behavior $e^{-i\omega\eta}/a$. See [Fröb's Weyl correlator construction](https://arxiv.org/pdf/1409.7964) for the conformally flat treatment. Weyl is used because the background Weyl tensor vanishes. Conformal covariance gives the electric component $-(\gamma_{ij}''+c^2\nabla^2\gamma_{ij})/(4a^2)$, which on this mode is $\omega^2e^{-i\omega\eta}/(2a^3)$. The axial derivative contributes $ik_z/a$. In this projection the tetrad connection mixes $\hat0$ and $\hat z$ only, and every such correction repeats an index inside an antisymmetric pair.

The polarization sum is $(1-\xi^2)^2$, $\xi=k_z/|\mathbf k|$. The additional factor $\xi^2$ reduces the angular integral by $1/7$. With the [flat TT normalization](tidal_channel.md) this gives the Wightman distribution

$$
\begin{aligned}
\langle \mathcal A(t)\mathcal A(t')\rangle
&=\frac{8t_P^2}{105\pi c^2(aa')^4}\int_0^\infty\omega^7 e^{-i\omega(\eta-\eta'-i0)}\,d\omega\\
&=\frac{384t_P^2}{\pi c^2}
 \left[\frac{h/2}{\sinh[h(t-t'-i0)/2]}\right]^8 .
\end{aligned}
$$

Here $a'=a(t')$ in the product, $t_P^2=\hbar G/c^5$. This eighth power is for a gradient. The corresponding **undifferentiated** electric component gives a sixth power, as in [Li, §5](https://arxiv.org/pdf/2501.00213#page=15). The flat limit fixes the normalization independently.

For $B_j=[(h/2)/\sinh(h(s-i0)/2)]^{2j}$, $B_j''=j^2 h^2 B_j+2j(2j+1)B_{j+1}$. The transform with $e^{i\omega s}$ of $B_1$ is $-2\pi\omega/(1-e^{-2\pi\omega/h})$ by the periodic double poles. Recursing to $B_4$ and averaging the two frequency signs gives the symmetrized spectrum $(8t_P^2/105c^2)P_h$, where

$$
\boxed{P_h(\omega)=\omega(\omega^2+h^2)(\omega^2+4h^2)(\omega^2+9h^2)
       \coth(\pi\omega/h).}
$$

In particular $P_h(0)=36 h^7/\pi$. Multiplying only the flat spectrum $\omega^7$ by the thermal factor would miss this term. The curvature-dependent polynomial is essential. The Rindler mass-matched model instead has $37$ in place of $9$ in the final factor. Equal horizon temperatures do not determine equal derivative spectra.

## 3. Signed outgoing horizon data

The local spectrum fixes the modulus of a transfer function. A finite horizon cut also depends on the time profile, including its phase. We can check the signs independently with a retarded solution.

Set $c=1$ temporarily, $f=1-h^2r^2$, $R=1/h$, $x=r_*=\operatorname{atanh}(hr)/h$ and $u=t-x$. For a polar harmonic $Y=P_\ell(\cos\vartheta)$ the exterior de Sitter master equation has potential $\ell(\ell+1)h^2\operatorname{csch}^2(hx)$. Use the de Sitter equations of [Pani et al., Eqs. (3.2)–(3.12)](https://arxiv.org/pdf/0909.0287#page=4), with an outgoing singular multipole in place of a regular center. The operator

$$
A_j=-\partial_x+j h\coth(hx)
$$

intertwines the wave equations of degrees $j-1$ and $j$ by direct differentiation. Applied successively to $F_T(u)=F(u/T)$ it gives a retarded solution with no incoming wave. Near the center $A_\ell\cdots A_1 F_T\sim (2\ell-1)!!\,F_T(t)/r^\ell$. The angular metric perturbation in Regge–Wheeler gauge is $r^2 K_{\rm RW}Y\,\Omega_{AB}$ with $K_{\rm RW}=\ell(\ell+1)\Psi/(2r)+\partial_x\Psi$. For $\ell=3$ its leading term $3\Psi/r$ must match the Newtonian perturbation $2GJ F_T(t)/r^4$ in the buffer region outside the source. Thus $\Psi=(2GJ/45)A_3A_2A_1 F_T$. At the future horizon $\partial_x$ acting at fixed $t$ supplies $-\partial_u$ on outgoing data. Each factor therefore has a **plus sign**.

To relate the master field to the intrinsic metric, use the outgoing chart $ds^2=-fdu^2-2du\,dr+r^2d\Omega^2$, $D=\partial_u$. At the horizon the quoted polar reconstruction gives

$$
K_{\rm RW}=\frac{\ell(\ell+1)}{2R}\Psi-D\Psi,\qquad
fH_1=D(\Psi-RD\Psi),\qquad fH_0=-fH_1.
$$

For a null surface $r=R+\rho(u)Y$ the linear null equation is $2(D-h)\rho=fH_0=R(D-h)D\Psi$. Future stationarity excludes the growing homogeneous solution and gives $\rho=R D\Psi/2$. Its generators have angular velocity $\rho D^A Y/R^2$ with $D_A$ the unit-sphere derivative. Label them from the undistorted past cuts. The angular drift is $\xi^A=\Psi D^A Y/(2R)$. Pulling back the metric gives

$$
\delta q_{AB}/R^2=(K_{\rm RW}+2\rho/R)Y\Omega_{AB}+2D_{(A}\xi_{B)}
   =(\Psi/R)(D_A D_B Y)^{\rm TF}.
$$

Restore seconds for $u$, metres for $R$, and $h=c/R$. The signed strain difference and shear then follow as

$$
\boxed{\frac{\delta q_{AB}}{R^2}
=\frac{2GJ}{45c^5 R}
(\partial_u+h)(\partial_u+2h)(\partial_u+3h)F_T(u)
  (D_A D_B P_3)^{\rm TF}.}
$$

Along the horizon $V_{\rm aff}\propto e^{hu}$ is an affine parameter. The affine shear difference in the generator labels is $\tfrac12\partial_{V_{\rm aff}}\delta q_{AB}$. The metric strain has a constant plateau while $F_T=1$, with zero shear there. The normalization check $\int |(D_A D_B P_3)^{\rm TF}|^2 d\Omega=60(4\pi/7)$ gives the flat power prefactor $2GJ^2/(945c^7)$ after multiplying the squared $u$ derivative of strain by $c^3R^2/(32\pi G)$. At nonzero $h$ the squared transfer modulus is precisely the three-factor polynomial in §2. No monotonicity of the field's local energy with holding time was assumed.

## 4. Visibility and the change of trend

The free field is Gaussian and the drive is linear. Time ordering contributes a phase. Tracing over the complete field leaves $V=\exp(-N/2)$, with $N$ the variance of the integrated interaction difference divided by $\hbar^2$. Hence

$$
N=\frac{2GJ^2}{945\hbar c^7}\int_0^\infty
    |\widetilde F_T(\omega)|^2 P_h(\omega)\frac{d\omega}{\pi},\qquad
\widetilde F_T(\omega)=\int F_T(t)e^{i\omega t}dt .
$$

As $h\to0$, $P_h(\omega)\to\omega^7$ for positive $\omega$, recovering the [flat octupole](escaped_radiation.md) including its coefficient. For $k=hT$ and dimensionless $x=\omega T$, set $P_k(x)=T^7P_h(x/T)$ and

$$
\begin{aligned}
N&=\frac{2GJ^2}{945\hbar c^7 T^6}\,\mathcal I_k(L),\\
\mathcal I_k(L)&=\frac2\pi\int_0^\infty
    P_k(x)|\widetilde p(x)|^2\,\frac{1-\cos(Lx)}{x^2}\,dx .
\end{aligned}
$$

Subtract $P_k(0)$ from $P_k|\widetilde p|^2$. The remainder divided by $x^2$ is integrable. Its oscillating part vanishes at large $L$, and the constant term gives $P_k(0)L$. The slope has the same limit by subtracting a smooth low-frequency cutoff times $P_k(0)$ before differentiating. Thus

$$
\boxed{\lim_{H\to\infty}\frac{dN}{dH}
=\frac{2GJ^2}{945\hbar c^7}\frac{36h^7}{\pi}.}
$$

This is $9/37$ of the [mass-matched Rindler slope](rindler_spectrum.md) at $a_{\rm acc}/c=h$. It applies to the stated leading multipole and prescribed persistent background. The exponent of visibility is half the quoted $N$.

**Transient theorem.** Let $U,W$ be independent draws from the unit ramp density $p$. Twice differentiating in $L$ cancels $x^{-2}$. The real part of the time correlation in §2 gives, for $L>1$,

$$
\mathcal I_k''(L)=\frac{2\cdot 7!}{\pi}
    \mathbb E\left[\left(\frac{k/2}{\sinh[k(L+U-W)/2]}\right)^8\right]>0.
$$

The two ramp supports are disjoint, so no coincident distribution occurs. The endpoint $L=1$ follows by continuity for the smooth beta pulse. This gives a strictly increasing slope even in the flat limit, where it tends to zero from below. In de Sitter the slope can start negative, reach zero exactly once and then become positive. It can also start positive for sufficiently slow switching.

For a nonoscillating evaluation take $z=\exp[-k(L+U-W)]$. Expand $z^4/(1-z)^8$ in nonnegative powers and integrate back from infinity. One obtains

$$
\begin{aligned}
\mathcal I_k'(L)&=\frac{36k^7}{\pi}
\left[1-2\,\mathbb E\frac{z^4(35-21z+7z^2-z^3)}{(1-z)^7}\right],\\
\mathcal I_k(L)&=B_k+\frac{36k^7}{\pi}L+
\frac{2k^6}{\pi}\mathbb E\sum_{n=4}^\infty
 \frac{(n^2-1)(n^2-4)(n^2-9)}{n}\,z^n .
\end{aligned}
$$

$B_k$ is determined by one short-duration spectral integral. These formulas avoid sampling a rapidly oscillating large-$L$ integrand. The sum reduces to rational functions and $\log(1-z)$ as implemented in [the script](verify_curved_horizon.py). As $k\to0^+$ the minimum satisfies $kL_*\to1.48021838\ldots$, by setting $z=e^{-kL_*}$ in the limiting zero-slope equation. The time at which the trend changes depends on curvature. The time at which visibility has appreciably fallen also depends on mass and separation.

## 5. Numerical checks and physical scale

Take $m=m_P$, $M=10m$, $d=1$ mm, $cT/d=100$. At $k=1$ the horizon radius is only $100d$, a deliberately high-curvature example. The columns show $N=-2\log V$ and the hold duration minimizing $N$ in the leading effective model.

| $hT$ | $H/T=0$ | $H/T=1$ | $H/T=10$ | $H/T=100$ | minimizing $H/T$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1.2975868e-10 | 1.2974427e-10 | 1.2974410e-10 | 1.2974410e-10 | infinite limit |
| 0.1 | 1.2983935e-10 | 1.2982502e-10 | 1.2982486e-10 | 1.2982486e-10 | 13.80731 |
| 1 | 1.3807867e-10 | 1.3807134e-10 | 1.3808469e-10 | 1.3821839e-10 | 0.53199 |
| 2 | 1.6651737e-10 | 1.6670477e-10 | 1.6841618e-10 | 1.8553027e-10 | 0 |

At the illustrative $R=1.65\times10^{26}$ m used in [Paper 3](../../papers/paper_3_the_two_sides_of_the_turnstile.tex), $hT\simeq6.06\times10^{-28}$. The asymptotic slope times one expansion time $h^{-1}$ is only $7.36\times10^{-179}$ for this benchmark. That is a rate comparison, not the total visibility loss during the opening and closing. A nonzero long-time coefficient is insufficient to establish an observable tabletop cutoff. Extrapolation to indefinitely fixed backgrounds or arbitrarily long-lived laboratories is a separate physical assumption.

From the repository root with Python and NumPy run

~~~sh
python verification/paper3_horizon_turnstile/verify_curved_horizon.py
~~~

The checks test axial source conservation through lapse variation, the signed radial master equation and horizon reconstruction, the angular normalization, numerical refinement, the flat limit, direct frequency derivatives against the time-domain formula, and the minimum and late slope. The quoted digits refer to the effective model. Finite-size, higher-moment and actuator corrections to a physical experiment have not been estimated here.
