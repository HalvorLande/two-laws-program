# Staggered gravity and a direct scalar test

19 December 2026 · A16.1 · [Exact checks](verify_staggered_adm.py) · [B15 under review](../../verification/probes_b/adm_gravity_constraint_probe.py)

**Result.** Half-cell placement removes all seven extra null wavevectors on the even torus. It retains the four cancellations of the linearized ADM update. In a directly coupled quadratic scalar model the same residual laws hold and a third physical mode survives.

## 1. The stencil

Use unit spacing and periodic boundaries. Scalars and diagonal tensors live at sites, vector components i on i-links and off-diagonal tensors ij at ij-face centers. Each component has a half-offset along the axes occurring an odd number of times in its indices. Index samples by the lower corner.

The derivative $D_i$ toggles the i-offset. Use forward difference from offset 0 and backward difference from offset 1/2. The reverse derivative is minus the adjoint, $D_i^2$ is the nearest-neighbor second difference on either grid, and toggles on distinct axes commute. Including each component's offset in its Fourier basis gives symbol $i q_i$ in both directions, $q_i=2\sin(k_i/2)$.

Write $\lambda=q^Tq$, $\Delta=\sum D_i^2$, $d$ for divergence, $I$ for the spatial identity. Contract both off-diagonal entries. Set
$$
K(b)_{ij}=D_i b_j+D_j b_i,\quad L(n)_{ij}=D_i D_j n-I_{ij}\Delta n,\quad R(h)=ddh-\Delta\,{\rm tr}\,h,
$$
$$
2G(h)=K(dh)-\Delta h-DD\,{\rm tr}\,h-I R(h),\qquad B(\pi)=2\pi-I\,{\rm tr}\,\pi .
$$
Summation by parts gives $K^*=-2d,\ L=R^*,\ G=G^*$. Substitute $dK(b)=\Delta b+D\,db$, $\mathrm{tr}K=2db$, $R(I f)=-2\Delta f$ to obtain
$$
dG=0,\quad dL=0,\quad RK=0,\quad R B(\pi)=2dd\pi,\quad G(I f)=-L(f)/2,\quad {\rm tr}G(h)=-R(h)/2 .
$$
For example $2dG=D(ddh-\Delta\,{\rm tr}h-R(h))$. The checker uses impulses spanning all input components up to translations on the 4-cube, plus test fields for adjoint pairings.

**Controls.** The centered symbol $\sin k_i$ vanishes at both 0 and π. A null wavevector needs *all* components in that set. On $6^3$ there are 8 such wavevectors including the constant, leaving 208 ordinary ones. Staggering leaves 215 ordinary ones. At a derivative null, the four vacuum constraints and generators lose rank. A single π component alongside a generic one loses directional resolution even when rank survives. Both stencils have one null on $7^3$. A collocated forward shift with two backward divergences fails. For $b_z=(-1)^z$ the proposed shift has $h_{zz}=-4 b_z$, giving $R=-32 b_z$ with that prescription. The staggered shift gives zero curvature.

## 2. One eigenvalue correction

For $\lambda>0$ rotate the symbol basis to put q along the last axis. The three components with a longitudinal index span the shift image. On the transverse 2 by 2 block H the Einstein operator is
$$
G_\perp(H)=(\lambda/2)(H-I_2\,{\rm tr}\,H).
$$
The two traceless tensors have eigenvalue $+\lambda/2$, the transverse identity **$-\lambda/2$**. B15 prints $-\lambda$ from a literal in the output string. Its numerical assertions check signs and rank. The corrected negative values in its two continuum-symbol examples are $-1/2$ and $-7$. Its inertia count stands. The kinetic Hessian in a Frobenius orthonormal basis has five eigenvalues 2 and one −1. Raw off-diagonal coordinates change the displayed entries.

The momentum constraints remove the three conjugates to the shift directions. The scalar constraint fixes the transverse trace and its gauge flow removes that conjugate. The constraints commute by $RK=0$ and linearity, and have independent differentials for $q\ne0$. Pure vacuum leaves two positive TT pairs. A full spatial trace and a pointwise difference $h_{xx}-h_{yy}$ in a random shift are gauge-dependent. A pure shift already gives nonzero trace. Project onto transverse components at the specified wavevector or test curvature.

## 3. Direct Jordan variables

Here is one explicit linear scalar-tensor completion of B15's spatial conformal relation. It fixes a scalar normalization and a source coupling. We make no claim about an unspecified nonlinear Brans–Dicke parameter. Use canonical pairs $(h,\pi),(\phi,p)$, $a=2\alpha=4/5$, multipliers n and b, and prescribed Jordan sources $(\rho,P,T)$. Set
$$
C=R(h)-2a\Delta\phi-\rho,\qquad M=2d\pi+P,\qquad u=p-a\,{\rm tr}\pi .
$$
Sum the following Hamiltonian over the grid with pairings on corresponding offsets. Vary lapse and shift independently.
$$
\begin{aligned}
\mathcal H={}&\pi:\pi-\tfrac12({\rm tr}\pi)^2+\tfrac12u^2+
 \tfrac12 h:G(h)-a\phi R(h)+\tfrac{3a^2-1}{2}\phi\Delta\phi\\
 &-n C-b\cdot M-\tfrac12 T:h .
\end{aligned}
$$
Canonical variation gives the following kick then drift with step s. These are the implemented equations, without diagonalizing the fields.
$$
\begin{aligned}
(\pi_+-\pi_-)/s&=-G(h)+a L(\phi)+L(n)+T/2,\\
(p_+-p_-)/s&=(1-3a^2)\Delta\phi+aR(h)-2a\Delta n,\\
(h'-h)/s&=B(\pi_+)-a I u_+ +K(b),\\
(\phi'-\phi)/s&=u_+ .
\end{aligned}
$$
Applying the four cancellations yields for arbitrary initial residuals
$$
M_+-M_- = P_+-P_-+s\,dT,\qquad C'-C=s\,dM_+-(\rho'-\rho+s\,dP_+).
$$
Here $R(-aIu_+)$ cancels $-2a\Delta u_+$. Omitting the trace coupling in the metric drift breaks propagation. B15's Agda steps accept the operator cancellations as hypotheses. Its final iteration proof uses natural numbers. The identities above give the signed result by summation. With conserved sources $C_t=C_0+ts\,dM_0$, including the frozen case $dM_0=0$ even for nonzero $M_0$.

**Scalar check.** Subtract a times the trace of the tensor kick from the scalar kick to obtain
$$
(u_+-u_-)/s=\Delta\phi+(a/2)(C+\rho-{\rm tr}T).
$$
Constrained vacuum has a free scalar wave. Both $\phi$ and u commute with the linear constraints, with cancellation between the p and trace terms in u. For $q\ne0$, $R(h)=\lambda\,{\rm tr}H$, so the transverse trace equals $-2a\phi$ in constrained vacuum. This is a gauge-invariant breathing signal. The two TT components still obey the pure equations. Seven canonical pairs minus four first-class pairs leave three. For each reduced amplitude $4\sin^2(\omega s/2)=s^2\lambda$. Use $0<s^2\lambda<4$ for oscillatory stability.

As a cross-check only, the canonical one-form equals $\pi:d(h+aI\phi)+u\,d\phi$. In vacuum the spatial potential becomes the pure Einstein potential of $h+aI\phi$ plus the free scalar gradient term with a lapse shift $\tilde n=n+a\phi/2$ in the multiplier. This sign uses $g_{00}=-1-2n$ and $\tilde g=(1+a\phi)g$. B15's code assigns the transformed lapse freely. Its comment with the opposite sign would require a different convention. Off-constraint scalar dynamics and source couplings must be specified separately. The vacuum decomposition gives positive reduced energy despite the bare gradient coefficient.

**Exact checks.** Four runs on $4^3$ with $s=1/8$, each 20 steps with varying lapse and shift, use integer and rational arithmetic. They cover conserved stress, signed drift, spoiled sources and a breathing wave starting at $\phi=(-1)^z$. At this checkerboard wavevector $\lambda=4$, $\phi'=(15/16)\phi$ on the first step and $R=-8a\phi$ throughout. This verifies a linearized model. The two laws still need to select the Hamiltonian, multiplier variations and nonlinear gauge algebra.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_staggered_adm.py
if ($LASTEXITCODE) { throw 'A16 staggered ADM failed' }
~~~
