# Changing the lapse from outside a neighborhood

19 December 2026 · A20.1 · [Exact checks and numerical comparison](verify_local_lapse_change.py) · [A19 trace conventions](lapse_consistency.md) · [Matter](matter_cones.md) · [B19 probe](../probes_b/dbi_lagrangian_and_direct_trace_probe.py)

## 1. What B19 checks

Gemini's direct variation of the discretized Hamiltonian gives a useful independent check of the analytic trace equation. On the 64-point grid the maximum error in the target trace rate $11/3$ was about $10^{-8}$. Unit lapse gave rates 2 and 6 at the two extrema. Perturbing the lapse itself gave a rate spread of 2.965687. The separate Gaussian change of the **potential** moved the computed lapse at zero by about 0.002114. That checks sensitivity of the elliptic solve. To change the potential by changing *physical initial data*, one also needs to impose the constraints again. Here is a pair for which that step is exact.

## 2. Two initial data sets that coincide near zero

Use A19's flat $2\pi$-periodic three-torus at $\mu=5/9$, $\Lambda=0$, with a massless canonical scalar and zero scalar momentum. Put
$$
d=6+\cos 2x,\quad b=\sqrt5\sin x/\sqrt d,\quad r=\sqrt7\cos x/\sqrt d,\quad
\pi^{ij}=\operatorname{diag}(1,1+b,1-b),\quad \phi'=2r .
$$
The x-row is constant and $\tau=3$. The relation $b^2+r^2=1$ gives $H=3+2b^2-5+2r^2=0$. The potential in the trace equation is $V=3-2r^2=1+2b^2$.

Let $u(x)=\tfrac12\exp(2-1/(\sin x-1/2))$ where $\sin x>1/2$ and zero elsewhere. This smooth function is supported on $[\pi/6,5\pi/6]$ and lies between 0 and 1/2. Replace b and r by
$$
 b_1=b\sqrt{1+ur^2},\qquad r_1=r\sqrt{1-ub^2}.
$$
Their squares still sum to one. The trace and the x-row are unchanged, so the Hamiltonian, momentum and constant-mean-curvature conditions all hold. Moreover $r_1-r$ is odd about $\pi/2$ inside the support. Its integral is zero. With equal integration constants at zero the two scalar fields are smooth, periodic and **identical outside the support**, including their values. All canonical data coincide near zero. Yet
$$
 V_1-V=2u b^2r^2\ge0
$$
with strict inequality on an open set.

At the same normalization $\dot\tau=11/3$ solve $(-\partial_x^2+V_i)N_i=11/6$ periodically. The original solution is $N=d/6$. Both potentials are at least one, so the periodic operators are coercive, with unique smooth solutions. Both lapses are positive by the minimum principle. Subtraction gives
$$
 (-\partial_x^2+V_1)(N-N_1)=(V_1-V)N .
$$
The right side is nonnegative and nonzero somewhere. The strong minimum principle on the connected circle gives **$N_1<N$ everywhere**, including at zero. The same solutions apply on the full torus by uniqueness. A fixed trace rate matters here. Comparing two global constraint solutions supplies no mechanism for sending an instantaneous message between physical clocks.

| Grid size | $N(0)-N_1(0)$, periodic second differences |
|---:|---:|
| 64 | 0.005196261 |
| 128 | 0.005199848 |
| 256 | 0.005200698 |
| 512 | 0.005200910 |

These numbers concern a different perturbation from B19's Gaussian. The strict inequality follows analytically. Refinement is a numerical check only. In GR one may choose a CMC gauge and encounter elliptic equations too. The distinction in this nonprojectable λ–R family is whether the local constraint consistency argument forces CMC under the compactness and positive-lapse hypotheses.

## 3. Matching the two scalar backgrounds

Write $\sigma=\pm1$, use signature $(-+++)$, $X=-\nabla_a\phi\nabla^a\phi/2$, $z=|\nabla_{\rm space}\phi|^2$, and $y=p/\sqrt{\det g_{\rm space}}$. In units with the nonlinear scale set to one,
$$
 L_\sigma=\sigma(1-\sqrt{1-2\sigma X}),\qquad
 f_\sigma=\sigma(\sqrt{(1+\sigma y^2)(1+\sigma z)}-1).
$$
On the connected branch with both factors positive, $y=L_X\dot\phi$ in the unit normal frame. Solving for the velocity gives $\dot\phi=y\sqrt{(1+\sigma z)/(1+\sigma y^2)}$ and the displayed Hamiltonian is its Legendre transform. Both satisfy $2 f_y f_z=y$. In these conventions the principal tensor from varying $\nabla_a(L_X\nabla^a\phi)=0$ is
$$
 L_X g^{ab}-L_{XX}\nabla^a\phi\nabla^b\phi .
$$
The minus sign corrects the B19 script comment. Its time coefficient and speed calculation are consistent. On a homogeneous background $c_s^2=L_X/(L_X+2XL_{XX})=1-2\sigma X$.

| Branch | Normal velocity | y | $c_s^2$ |
|---|---:|---:|---:|
| $\sigma=1$ | 4/5 | 4/3 | 9/25 |
| $\sigma=-1$ | 4/5 | $4/\sqrt{41}$ | 41/25 |

The two examples match the **velocity**. Reusing $y=4/3$ on the second branch would leave its domain. For a homogeneous flat GR slice with isotropic momentum $\pi^{ij}=\tau g^{ij}/3$ in unit volume coordinates, $\Lambda=0$, the opposite branch requires $\tau^2=6f_-=6(1-5/\sqrt{41})$. Constant data satisfy the momentum constraint.

The B19 Agda header's 25/9 should read 41/25. Its scaled arithmetic and endpoint tests have narrower scope than the continuum argument. Propagating a Gaussian with a prescribed Fourier multiplier checks the linear propagation calculation using that speed as input. The unit-speed run is a reference wave, with no independent Maxwell polarization in one space dimension. The characteristic calculation supplies the cone comparison. No nonlinear wavefront or global stability theorem follows.

**Conditional sign-off.** The restricted metric kinetic family, the nondegenerate quadratic matter classification and the common-front test within the specified scalar class survive these controls. Both displayed scalar actions are covariant by construction. The single flux identity alone does not establish a general reconstruction of four-dimensional spacetime.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_local_lapse_change.py
if ($LASTEXITCODE) { throw 'A20 gravity audit failed' }
~~~
