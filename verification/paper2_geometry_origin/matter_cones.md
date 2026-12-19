# What shares the metric in a joint constraint algebra?

19 December 2026 · A19.1 · [Exact symbolic checks](verify_matter_cones.py) · [Gravity assumptions](metric_bracket.md) · [B18 probe](../probes_b/tilted_slice_and_hkt_control_probe.py)

**Answer.** Ordinary quadratic scalar and Maxwell fields must share the gravitational principal tensor after their kinetic and spatial normalizations are included. The deformation algebra alone does not force every excitation to travel on one cone. An exact nonlinear scalar below closes on the same shift with speed **3/5** on admissible data. Even when the principal tensors agree, the full Einstein equivalence principle needs further assumptions.

## 1. Audit of the radar argument

B18 reproduces the normalized −1/3 defect. Its μ=1/2 comparison checks the bracket on the same data, whose GR Hamiltonian density is then nonzero. The Agda module checks integer orthogonality by substitution, signed shift identities, the natural-number trace equation and cross-multiplied arithmetic. The continuum embedding and the numerical light-ray test are separate.

In a local inertial chart take a neighbor at $(t,X)=(sL,L)$ and observer $X=wt$. Assume symmetric signal speeds ±c, constant clock rate along this worldline, $|w|<c$ and $|cs|<1$. The emission and return times obey
$$
t_e=\frac{L(cs-1)}{c-w},\qquad t_r=\frac{L(cs+1)}{c+w},\qquad
t_e+t_r=\frac{2L(c^2s-w)}{c^2-w^2}.
$$
Thus midpoint synchronization gives $w=c^2s$. At c=1, $s=\epsilon\partial_x N/\sqrt{g_{xx}}$ is the proper spatial slope in the initial chart. Dividing w by $\sqrt{g_{xx}}$ gives the coordinate velocity $\epsilon g^{xx}\partial_x N$. The embedding order in B18 gives the negative of the smearing order used in A18. This is consistent with comparing successive active moves versus Poisson generators.

The calculation assumes the signal cone. It cannot select Lorentzian kinematics from no signal structure. A different signal speed changes the synchronization tilt in the same units. B18's one-dimensional $g_{xx}=(1+0.3\cos x)^2$ is intrinsically flat by $X=x+0.3\sin x$. Its nonuniform coordinate checks the inverse-metric factor. The other warped three-metric in Part 4 does probe curvature. Commuting prescribed vertical moves are possible even on a curved product $-dt^2+g_{ij}(x)dx^idx^j$ by adding lapses at fixed labels. Those moves cease to be current normals on tilted slices. Their commutation alone imposes no flatness.

## 2. Quadratic scalar and Maxwell tests

Use the plus-sign bracket of A18 on a closed slice, $v=\sqrt{\det g}$, $s_i=N\partial_i M-M\partial_i N$, $w^i=g^{ij}s_j$. The metric sector already closes. Require joint equality for arbitrary canonical data and lapses. First take matter coefficients algebraic in configuration fields, without momentum, spatial derivative or curvature dependence. All mixed metric variations are then ultralocal in the lapses and cancel. Other dynamical sectors must have their own brackets checked. A frozen preferred vector does not automatically respect the spatial diffeomorphism bracket.

For a scalar write $d_i=\partial_i\phi$, $B^{ij}=\tilde g^{ij}$ and positive density r. For
$$
{\cal H}_s=\alpha p^2/(2r)+\beta r B^{ij}d_i d_j/2+r U(\phi)
$$
only derivatives of the smearing survive antisymmetrization. Integrating by parts in the field variation gives
$$
\{H_s[N],H_s[M]\}=\int s_i{\cal H}_{s,p}{\cal H}_{s,d_i}
=\int s_i\alpha\beta B^{ij}p\,d_j.
$$
The target is $\int w^j p\,d_j$. Independent currents imply **$\alpha\beta B^{ij}=g^{ij}$** pointwise. To localize the test, the span of $N\,dM-M\,dN$ contains $N\,dM$ by adding $d(NM)$ and dividing by two. Arbitrary momentum and local field gradients probe every component.

For Maxwell take electric density $E^i$, $F_{ij}=\partial_i A_j-\partial_j A_i$, $h=B^{-1}$ and
$$
{\cal H}_e=\alpha h_{ij}E^i E^j/(2r)+\beta r B^{ik}B^{jl}F_{ij}F_{kl}/4 .
$$
Differentiation with respect to $\partial_i A_j$ gives $\beta r B^{ik}B^{jl}F_{kl}$. Pairing with the electric derivative gives the bracket $\int s_i\alpha\beta B^{ik} F_{kj}E^j$. The three currents span pointwise even with divergence-free E. For each coordinate i choose j different, a constant local $E^j=1$ and $F_{ij}=1$. The same tensor condition follows. With $G[\ell]=-\int\ell\,\partial_i E^i$ the canonical Lie generator is $D_e[w]=\int w^i F_{ij} E^j+G[w^i A_i]$. The bracket gives the gauge-covariant generator, or the ordinary generator **modulo Gauss**. Demanding the latter literally off Gauss without its correction fails even for Maxwell.

For $B^{ij}=\Omega g^{ij}+\gamma u^iu^j$ with nonzero u, transverse and parallel tests give $\alpha\beta\Omega=1$ and $\gamma=0$. With unit normalization this fixes B itself. Otherwise e.g. $B=2g^{-1}$ and $\alpha\beta=1/2$ give the same principal tensor. The cone does not determine impedance, masses or potentials. A derivative-dependent preferred vector can invalidate the assumed current formula. 

## 3. A different sound cone with exactly the same shift

Take a minimally coupled scalar density $v f(y,z,\phi)$ with $y=p/v$, $z=g^{ij}\partial_i\phi\partial_j\phi$. The same variation now requires
$$
2 f_y f_z=y .
$$
The nonlinear choice $f=\sqrt{(1+y^2)(1+z)}-1$ satisfies this identically. The mixed metric bracket still cancels. On a spatially uniform background the linearized principal equations in an orthonormal frame at unit lapse are $\delta\dot\phi=f_{yy}\delta y$ and $\delta\dot y=2 f_z\Delta\delta\phi$. Hence
$$
c_s^2=2 f_z f_{yy}=\frac{1}{1+y^2}.
$$
The principal symbol here is the short-wavelength scalar one. In the covariant second-order equations the scalar stress contains first derivatives, and the scalar equation involves at most first derivatives of the metric. Coupling to Einstein gravity therefore leaves the scalar characteristic distinct. See [Babichev, Mukhanov and Vikman on emergent scalar geometry](https://arxiv.org/abs/0708.0561) for context.

On a flat unit 3-torus set $A=a=1,\mu=1/2,\Lambda=0$, $\pi^i{}_j=(2/3)\delta^i_j$, constant $\phi$, $y=4/3$. The gravitational density is $-2/3$, scalar density $+2/3$, all momentum currents zero. Thus the initial constraints hold. Scalar speed squared is $9/25$ while a minimally coupled Maxwell probe has unit speed. No static background is assumed.

**An extra test that restores the quadratic form.** Require unit transverse characteristic speed on every smooth background in this scalar class. For propagation perpendicular to the background spatial gradient, the mixed derivative terms vanish along that direction and the same $2 f_z f_{yy}$ formula applies. Differentiating the closure identity in y then yields $2f_y f_{yz}=0$. On regular connected domains with y nonzero, $f_{yz}=0$. Differentiating in z next gives $f_{zz}=0$. Thus $f=\alpha(\phi)y^2/2+z/(2\alpha(\phi))+U(\phi)$, continued through y=0 by smoothness. The extra propagation requirement carries substantive information.

## 4. Bare and completed curvature couplings

With unchanged GR kinetic term, replacing $-vR$ by $-vF(\phi)R$ alone fails already at spatially constant $\phi$ where $F\ne1$. The derivative-of-lapse part of the gravitational bracket scales by F. The ordinary scalar contributes no missing gravitational momentum. This includes $F=1+\xi\phi^2$.

Here is an explicit completion, in units $A=a=1$. Take $F>0$, $k=F'/F$, trace $\pi=g_{ij}\pi^{ij}$, $P=p-k\pi$, $h=F(1-3k^2)$. Use
$$
{\cal H}=\frac{\pi^{ij}\pi_{ij}-\pi^2/2+P^2/2}{vF}
+v\left[-FR+2\Delta F+\frac h2 z+W(\phi)\right].
$$
The Laplacian cannot be discarded under a spatially varying lapse. One origin is the canonical point transformation $\bar g=Fg$, $\bar\pi^{ij}=\pi^{ij}/F$, $\bar p=P$, with $\bar N=\sqrt F N$ in a minimally coupled Einstein-scalar model. The following direct check also avoids any presumption about field-dependent smearings. For related canonical formulations see [Zhang and Ma](https://arxiv.org/abs/1107.5157).

At a normal-coordinate point put $X=\nabla\nabla N$, $u=\nabla N$, $d=\nabla\phi$. After integration by parts the derivative-of-N parts of the metric and scalar potential variations divided by v are
$$
-F(X-I\,{\rm tr}X)+I(u\cdot\nabla F),\qquad
2F'{\rm tr}X-h u\cdot d .
$$
For the metric variation the cross terms from $-FR$ cancel those from $2\Delta F$ except the displayed trace. Contract with $(2\pi^{ij}-g^{ij}(\pi+kP))/F$ and $P/F$. The result is $-2\pi^{ij}X_{ij}-p\,u\cdot d$ plus $(1-3k^2-h/F)P\,u\cdot d$, which vanishes for the given h. Antisymmetrizing with the other lapse gives the full metric and scalar shift. This is one nonminimal completion. A bare spatial curvature insertion and a spacetime scalar-tensor coupling have different canonical content.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_matter_cones.py
if ($LASTEXITCODE) { throw 'A19 matter failed' }
~~~
