# A compact source, a bent ray and a flat exterior

19 December 2026 · Gap 2, A9.2 · [Exact torus and ray tests](verify_torus_lens.py) · [Ledger and back-reaction audit](exchange_response.md)

**Verdict.** A bent null ray excludes purely conformal rescaling of a flat spacetime in this experiment. One scalar with a refractive coupling already bends light. Even a locally flat exterior can give a finite scattering angle. A static spherical metric can also reproduce the complete Schwarzschild exterior using one harmonic scalar as input. To test for a propagating spin-2 field, leave the static spherical sector.

## 1. Which coefficient is the light cone?

Write $G=-N^2dt^2+h_{ij}dx^i dx^j$ with no shift. The optical metric is $h/N^2$, so the squared coordinate speeds along principal axes are $N^2 h^{ii}$. If a lattice conductance is already the speed squared with unit inertia, it already includes the lapse factor. In particular $G=\Omega^2\eta$ has optical metric $I$ at every site. Feeding $\Omega^{-2}$ directly to a unit-inertia wave equation would implement a different experiment.

Set $V=\epsilon H$ and write the optical line element $A^2 dx^2+B^2dy^2$ with $A=e^{aV},B=e^{bV}$. Local wave coefficients are $A^{-2},B^{-2}$. These constitutive choices are imposed on a common scalar source.

| Model | Lapse | Spatial lengths | Optical exponents $(a,b)$ |
|---|---|---|---|
| Conformal | $e^V$ | $(e^V,e^V)$ | $(0,0)$ |
| Refractive | 1 | $(e^V,e^V)$ | $(1,1)$ |
| Directional | 1 | $(e^V,e^{-V})$ | $(1,-1)$ |

## 2. Exact periodic solve and ray response

A periodic Laplacian has zero total source. A single positive static source is incompatible with the unmodified equation. On the $n\times n$ torus take two localized sites $(0,\pm d)$, $d=n/8$, with strengths $+1,-1$. The second is an explicit sink, so all other sites have **exactly zero scalar source**. This is a compensated model. Adding a uniform background would contaminate every exterior point.

In grid units solve $4H-\sum_{\rm neighbors}H=\rho$ with odd symmetry in y. Rows 0 and $n/2$ vanish. Given row one, marching the recurrence to row $n/2$ yields a circulant linear equation for the unknown row. The script solves it over rationals, reflects and verifies the original stencil at every site for $n=16,32,64$. At $(0,n/4)$ for $n=16$,
$$
D_{xx}H=-1161709283/28262553992,\quad D_{yy}H=-D_{xx}H,\quad D_{xy}H=0
$$
by the stencil and x reflection. The trace vanishes and the shear is nonzero.

Launch along positive x. In x as evolution parameter the ray Hamiltonian is $-A\sqrt{1-p_y^2/B^2}$. In the script, one grid step is a symplectic Euler momentum update followed by a position update. At a column use quadratic interpolation through the three adjacent rows. At $\epsilon=0$ the orbit is straight, and the derivative of the final angle measured in the local optical frame after one x period is exactly
$$
\theta'(0)=a\sum_x [H(x,y+1)-H(x,y-1)]/2 .
$$
Indeed at zero momentum only $\partial_y A$ enters the first variation, and differentiating $\arcsin(p_y/B)$ at zero gives just the momentum variation. The sum $S_y=\sum_x H(x,y)$ is piecewise linear. Its slope drops by one at $d$ and rises by one at $-d$. Zero total slope gives $1-2d/n=3/4$ between them and $-2d/n=-1/4$ on the other arc. The same argument integrates the smooth Poisson equation across x away from compact source supports.

| Model | Exact slope at y=0 | Exact slope at y=n/4 | Angle at y=0 | Angle at y=n/4 |
|---|---:|---:|---:|---:|
| Conformal | 0 | 0 | 0 | 0 |
| Refractive | 3/4 | −1/4 | 0.0075001711 | −0.0025001577 |
| Directional | 3/4 | −1/4 | 0.0074999373 | −0.0025011203 |

Finite angles are numerical radians for $n=32,\epsilon=0.01$. The rays stay within half a cell of their initial row. Centered numerical derivatives agree with the rational result within $10^{-7}$ on all three grids. This measures turning relative to the chosen periodic port frames. It is neither a shortest-path hop count nor a wave-packet simulation. The equality of the linear responses is informative. This direction alone cannot identify the transverse coupling.

## 3. Curvature, vacuum and an exact finite scattering test

In smooth orthogonal optical coordinates
$$
K=-\frac{\partial_x(B_x/A)+\partial_y(A_y/B)}{AB}.
$$
Thus the refractive case gives $K=-e^{-2V}\Delta V$, zero in a harmonic exterior. The directional case gives $K=\epsilon(H_{xx}-H_{yy})+O(\epsilon^2)$. Replacing derivatives by centered grid differences gives the corresponding linear diagnostics in section 2. A harmonic scalar can therefore produce directional curvature. Harmonicity of $H$ also fails to ensure flatness for the alternative index $1+H$, since $\Delta\log(1+H)=-|\nabla H|^2/(1+H)^2$ there.

**Independent finite example.** Put a unit disk inside a larger flat torus and follow one passage before wrapping. In a polar orthonormal basis set radial and tangential optical stretch factors to $r^{-s},r^{-t}$ on $1/4<r<1$. Clamp at the inner radius and match to unit stretch outside. The scalar potential is the clamped $-\log r$. The Poisson source consists of opposite rings. The inner continuation for the directional case can be smoothed to isotropy near the origin without touching the ray. This continuum test uses radial axes, unlike the Cartesian port test above.

For incidence with impact parameter $b_0=1/2$ the turning radius is $b_0^{1/(1-t)}>1/4$ for the cases tested. Conservation of angular momentum gives $b_0=r^{1-t}\cos u$. The single-pass deflection relative to a Euclidean line is
$$
\delta=2\int_0^{\arccos b_0}
\left[\frac{(b_0/\cos u)^{(t-s)/(1-t)}}{1-t}-1\right]du .
$$
The conformal optical control $(0,0)$ gives zero. The isotropic choice $s=t=1/4$ gives exactly $2\pi/9$ (40 degrees), although the open annulus is locally flat. The ray does cross the outer matching ring. This is a conical geometry with global angular mismatch, not local vacuum tidal focusing. For $s=1/4,t=0$ the integral gives approximately 0.27261309 radians. In this case the annular curvature is $-s r^{2s-2}$ by differentiation with respect to proper radius.

**Three meanings of vacuum.** Zero scalar source, zero optical curvature and zero spacetime Ricci tensor are different constraints. For the static spacetime above, $R_{0i0j}=N D_iD_j N$ with $D$ the spatial covariant derivative in this sign convention. The two unit-lapse models have zero time-space tidal tensor even when rays turn. The conformal model can have $R_{0i0j}=\epsilon H_{ij}+O(\epsilon^2)$ with straight null rays. Thus the scalar Hessian alone is not a measurement of gravitational tides.

In 2+1 dimensions Weyl vanishes identically. For Einstein vacuum with zero cosmological constant the Ricci tensor vanishes too, hence the full Riemann tensor vanishes locally. Global holonomy can survive. The two-dimensional intrinsic Einstein tensor identity should not be applied to an arbitrary 2+1 spacetime. See [Carlip's review](https://arxiv.org/abs/2312.12596). A directional ultrastatic field with nonzero K is **not** a 2+1 Einstein vacuum even where its scalar source vanishes.

## 4. A stronger control for the 3D handoff

Outside a spherical source in three spatial dimensions let $U=m/(2r)$ with $0<U<1$. It is harmonic. Prescribe
$$
N=(1-U)/(1+U),\qquad h=(1+U)^4 I.
$$
The areal radius $R=r(1+U)^2$ obeys $dR/dr=1-U^2$ and $N^2=1-2m/R$. Substitution gives the Schwarzschild exterior exactly, including nonzero vacuum tides and null deflection. The script checks the coordinate identities at rational radii. See the [isotropic coordinate transformation](https://relativity.wordpress.ncsu.edu/files/2022/08/SchwarzschildBlackHole.pdf). This construction **imports** a constitutive law. It shows that static spherical data alone cannot identify the number of independently propagating field components.

A more discriminating experiment drives two linearly independent transverse traceless source patterns at the same wave vector. In a homogeneous isotropic linearization, a scalar response at that wave vector followed by any fixed linear readout has rank at most one. A rotation-covariant spatial readout built only from $\delta_{ij}$ and $k_i k_j$ has zero transverse traceless projection. Test for two independent propagating shear responses after removing gauge and constrained modes, with a measured common speed and a source conservation check. Multiple scalar fields or preferred material axes require further controls. Even rank two alone cannot establish nonlinear Einstein dynamics.

Run with Python 3.10+ from the repository root.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_torus_lens.py
~~~
