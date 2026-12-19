# Six independent port loads can pass a two-polarization test

19 December 2026 · Gap 2, A10.1 · [Exact controls](verify_six_loads.py) · [B9 Agda](../../proofs/agda/SelectionDepth/Spin2Polarization.agda) · [B9 probe](../probes_b/spin2_polarization_and_3d_vacuum_probe.py)

**Finding.** A closed wave and port Hamiltonian can have six independent propagating load modes, two nonmixing transverse traceless (TT) responses and one common speed for **all six**. A second choice splits the speeds. Neither has the linearized Einstein source constraint. Conservation of total energy and a two-channel waveform match are insufficient to identify the number of physical modes.

## 1. What the B9 checks establish

The integer Agda proofs check traces, pairings and independence of the two transverse basis elements. The transverse plane has already been selected. The full gauge quotient and Bianchi identity enter separately through the prescribed Einstein operator. The [independent script](verify_six_loads.py) uses rational elimination on that operator and checks every basis strain for the Bianchi contraction and every coordinate gauge vector for kernel inclusion.

| Covector | Rank of $2G^{(1)}$ | Gauge rank | Kernel modulo gauge |
|---|---:|---:|---:|
| $(13/10,0,0,1)$ | 6 | 4 | 0 |
| $(1,0,0,1)$ | 4 | 4 | 2 |
| $(3,1,2,2)$ | 4 | 4 | 2 |
| $(1,0,1)$ | 3 | 3 | 0 |

A pure time-dependent 00 drive increases the augmented rank in each case. A source-free on-shell solution has Riemann equal to Weyl at linear order. The probe's electric Riemann expression does not subtract Ricci terms for general off-shell data.

For k along z, a diagonal spatial response has zero cross pairing. Off axis, distinguish projection from being TT. At $k=(1,1,1)$ choose $u=(1,-1,0), v=(1,1,-2)$. The TT tensors $3uu^t-vv^t$ and $uv^t+vu^t$ have independent diagonals $(2,2,-4)$ and $(2,-2,0)$. Diagonal data can have a rank-two **projection** while containing no nonzero purely transverse diagonal tensor in this direction. Face diagonals suffice for a full symmetric local readout. Other ways to couple directions are possible.

B9's time-domain routine runs the same one-dimensional recurrence twice on the same cosine drive. It checks the energy identity and dispersion of a prescribed reduced equation. There is no six-component update, mixing test, or time-domain gauge constraint in that routine. The Lamé comparison gives two speeds of a three-component displacement model. It does not count six independently dynamical strains.

## 2. A closed countermodel

At each vertex of a periodic cubic graph put independent coordinates $H=(H_{xx},H_{yy},H_{zz},H_{xy},H_{yz},H_{zx})$ and conjugate momenta $\Pi$. Include a scalar wave $u,p$. Orient each undirected link once, using the positive axes and $e_i\pm e_j$ for cyclic pairs $xy,yz,zx$. Assign its stiffness at its designated endpoint x,
$$
c_{xv}=(1+s_v H_a(x)/2)^2
$$
with $s_v=1$ and $a=ii$ on axis i, and $s_v=\pm1/2$ and $a=ij$ on the paired diagonals. Work near zero where all links are strictly positive. The local homogeneous second moment is $5I+H+O(H^2)$ since the two diagonal derivatives cancel on diagonal entries and add on the matching off-diagonal. The dynamics is specified by
$$
\mathcal H=\tfrac12\sum_x(p^2+|\Pi|^2)
+\tfrac12\sum_{x,v}c_{xv}(\Delta_v u)^2
+\tfrac12\sum_{x,i,a} b_a(\Delta_i H_a)^2,\qquad b_a>0.
$$
Here $\Delta_v$ is a forward difference. There are no Lagrange multipliers. Hamilton's equations conserve energy, with wave gain $\tfrac12\sum_{x,v}c'_{xv}\Pi_a(\Delta_v u)^2$ exactly opposite the load-sector gain. On a rational $3^3$ state the two independently accumulated rates are $15595/18816$ and its negative. With the wave initially nonzero, individual forward-neighbor impulses span six local load forces at the origin. This is a local excitation check, not a claim of six independent conserved external stress tensors.

About $u=H=p=\Pi=0$ the interaction begins at cubic order in the energy. At positive grid eigenvalue $\lambda$ the six linearized load frequencies obey $\omega_a^2=b_a\lambda$. Their kinetic Hessian is the identity. An arbitrary spatial source, including a longitudinal zz source at k along z, is admitted off resonance. The spatial divergence of the operator is not identically zero. This is a symmetric tensor material with independent internal coordinates, not a compatible strain field constructed from a displacement.

- With $b=(1,1,1,1,1,1)$ a TT-only drive sees the familiar two channels at precisely the same speed. There are also two vector and two scalar components under rotations about z. The six independent free responses retain rank six after 32 exact rational leapfrog steps at $\lambda=2$, step 1/4.
- With $b=(1,1,2,3,4,4)$ even the plus and cross channels split. The staggered energy remains exactly balanced. Dividing all wave stiffnesses by five would also align the scalar's long-wave speed with the first model without removing any load modes.
- Imposing $H_{zx}=H_{zy}=H_{zz}=0$ and $\operatorname{tr}H=0$ at this k removes four configuration directions. One must constrain the momenta too and preserve those constraints under forcing. Algebraically projecting one mode does not derive a local spacetime gauge theory. Different kinetic degeneracies or constraints could also reduce the count.

## 3. The static test

On the B9 axis, y/z interchange gives $D_{yy}=D_{zz}$. The exterior Poisson stencil then gives $D_{xx}=-2D_{yy}$ exactly. The ratio is a symmetry and trace check, independent of the radial power. Three measurements on a compensated torus cannot establish an asymptotic decay exponent. The actual computed quantity is the scalar Hessian. Calling it a Weyl measurement requires specifying the metric perturbation, matching the discrete derivatives, and checking the remaining Ricci components. The [static spherical control](torus_lens.md) still applies.

For sign-off, retain the conditional Einstein counts and the countermodel. A useful next discriminant is a spatially local constraint whose vanishing propagates under the same sourced Hamiltonian without reprojecting each tick. Check its gauge generator, the admissible source subspace and the unwanted longitudinal response.

Run from the repository root with Python 3.10+.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_six_loads.py
~~~
