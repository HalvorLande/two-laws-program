# When does a private relabeling force Gauss's law?

19 December 2026 · Wave 2, A15.2 · [Agda step lemma](../../proofs/agda/RecordGeometry/GaussStep.agda) · [Exact 2D and 3D checks](verify_gauss_step.py) · [Six-load control](six_loads.md)

**Three distinct claims.** Static invariance of a canonical field Hamiltonian conserves a generator. It does not choose the generator's value. Varying an independent temporal gauge field in a spacetime action supplies the local Gauss constraint. Given that initial constraint, the sourced step below preserves it at every tick iff charge is conserved at every tick. The familiar polarization count also needs a specified vacuum field content and kinetic operator.

## 1. Geometry, signs and generator

Use a periodic cubic lattice of side L in d spatial dimensions, unit spacing, one link in each positive direction and one face per coordinate pair at each site. D is vertex-by-link divergence, +1 at the tail and −1 at the head. The gradient convention is $D^T\chi=\chi_{\rm tail}-\chi_{\rm head}$. C is face-by-link oriented circulation. At every corner of a face one flux enters and one leaves, so
$$
DC^T=0,\qquad CD^T=0 .
$$
With compact link angles $A_e$ modulo $2\pi$ and real electric momenta $E_e$, the classical rotor Hamiltonian is
$$
H_0=\tfrac12 E^TE + V(CA),\qquad V(b)=\beta\sum_f(1-\cos b_f),\quad\beta>0.
$$
This is the classical compact U(1) form corresponding to the [Hamiltonian lattice convention and Gauss sectors](https://arxiv.org/pdf/1905.00652#page=2). There is no quantum flux truncation here. For a real lift the quadratic approximation is $V(b)=\beta b^Tb/2$.

Use canonical brackets $\{A_e,E_{e'}\}=\delta_{ee'}$. With external charge data the generator $G[\chi]=\chi^T(DE-\rho)$ gives $\delta A=D^T\chi,\delta E=0$. Its components mutually commute. Static invariance of $H_0$ gives $D\,\partial_A H_0=0$. On an unrestricted phase space take $\rho=0$, $E=D^Tv$ for any nonconstant v. This gives $DE=DD^Tv\ne0$ and the invariant dynamics keeps that nonzero value. Equating configurations related by static shifts also leaves this invariant flux observable. The zero sector needs justification.

## 2. Exact time step and the source condition

Label adjacent half ticks by − and + and the integer tick by n. On a real lift one first-order discrete action is the sum of
$$
E_+^T(A_{n+1}-A_n)-h\left[\tfrac12 E_+^T E_++V(CA_n)
 + J_n^TA_n+\phi_+^T(DE_+-\rho_+)\right].
$$
The source term $J^TA$ is generally not a single-valued compact potential. Use this expression locally on lifts for prescribed external currents. The corresponding momentum translation is well-defined on the angle cylinder. Section 3 provides a globally periodic dynamical source instead.

Varying $\phi_+$ gives $DE_+=\rho_+$. Independent variations of $A_n,E_+$ give
$$
 E_+=E_- - h[C^Tf(CA_n)+J_n],\qquad
 A_{n+1}=A_n+h(E_++D^T\phi_+),\qquad f=\nabla V.
$$
These are the exact equations of this discrete action. The drift and kick are invertible shears. They are not asserted to integrate the continuous Hamiltonian exactly or conserve its energy exactly. Advance the two equations without projecting E. Writing $G_\pm=DE_\pm-\rho_\pm$ gives the identity
$$
\boxed{G_+-G_-=-\big(\rho_+-\rho_-+hDJ_n\big).}
$$
Thus with $G_-=0$, $G_+=0$ is equivalent to local discrete continuity. A conserved source transports any initial residual unchanged. A violation accumulates with the displayed sign. Cancellation after several ticks is weaker than propagation. Periodicity also requires $\sum_v\rho_v=0$ in the zero sector.

For the action, transform $A_n\mapsto A_n+D^T\chi_n$ and $\phi_+\mapsto\phi_++(\chi_{n+1}-\chi_n)/h$. The electric terms cancel and circulation is unchanged. The remaining variation, up to endpoints, is
$$
-\sum_n\chi_n^T(\rho_+-\rho_-+hDJ_n).
$$
Arbitrary time-dependent parameters with fixed endpoints test continuity locally. This is stronger than invariance of an instantaneous Hamiltonian. The current term alone is generally not invariant under a time-independent shift when $DJ\ne0$. See also [Squire, Qin and Tang on discrete gauge invariance and Gauss conservation](https://arxiv.org/abs/1401.6723).

[GaussStep](../../proofs/agda/RecordGeometry/GaussStep.agda) proves vertexwise cancellation for any list of plaquettes given the entering/leaving incidence identity, both directions of propagation, the extra-impulse test and persistence of a violated vacuum sector. It abstracts addition and divergence. The Python checks construct the actual incidence matrices and the sources independently.

## 3. A fully compact Hamiltonian with local matter

Put a phase $\theta_v$ and canonically conjugate charge $\rho_v$ at each vertex, with positive inertia I. With $B=A+D^T\theta$ use
$$
H=H_0+\tfrac{1}{2I}\rho^T\rho+\kappa\sum_e (1-\cos B_e)
   +\phi^T(DE-\rho).
$$
The generator also sends $\theta\mapsto\theta-\chi$. All angular terms are periodic. The spatial Hamiltonian commutes with every generator and the constraints commute with one another, hence are first class. The temporal multiplier is independent. Taking the potential kick then the kinetic drift gives
$$
J_n=\kappa\sin B_n,\qquad \rho_+=\rho_- - hD J_n,\qquad
\theta_{n+1}=\theta_n+h(\rho_+/I-\phi_+)
$$
with the link equations of §2. Here local conservation follows from the same matter update. No separate charge adjustment or Gauss projection is made.

For exact nonlinear arithmetic the script uses angular units $\pi/2$, $h=\pi/2$, $h\beta=h\kappa=1$, $I=1$. Sines are then exactly 0 or ±1. These are trajectories of the compact equations on an invariant subgrid, not a claim of small-step numerical stability. On both $4^2$ and $4^3$ tori, all 48 inverted steps return their inputs, all 48 change the charge pattern, and independent time-dependent relabelings give equivalent outputs. The real lifted test separately uses $h=1/4$, rational nonuniform currents and individually spoiled local balances.

## 4. Polarization, mass and a countermodel with genuine gauge symmetry

On a Fourier mode set $s_i=1-e^{ik_i}$, $\lambda=\sum_i|s_i|^2$. Then $D^T$ has symbol s and D has symbol $s^\dagger$. The plaquette operator satisfies
$$
C^\dagger C=\lambda\,1-ss^\dagger
$$
in link components, equivalently $C^TC+D^TD=(DD^T)\otimes1_d$ in site-major real coordinates. The script checks the latter matrix identity on both lattices. In the linearized pure vacuum at $\lambda>0$, the constraint removes the longitudinal E and the gauge quotient removes the corresponding A. There are $d-1$ transverse canonical pairs. Nonzero prescribed charge fixes a longitudinal Coulomb field rather than forcing E to be transverse. At zero momentum the periodic lattice retains uniform harmonic links and fluxes, outside this count.

For transverse amplitude a in temporal gauge,
$$
a_{n+1}-2a_n+a_{n-1}=-h^2\beta\lambda a_n,
\qquad 4\sin^2(\omega h/2)=h^2\beta\lambda .
$$
Nondegenerate oscillatory stability requires $0<h^2\beta\lambda<4$. Gauge invariance alone would also allow $\beta=0$, with no wave restoring force.

**Unconstrained vector control.** On real links, discard the multiplier and add $m^2 A^TA/2$. The Gauss update has an extra $-h m^2 D A_n$. For conserved sources it fails generically, though not on every state. For example $A=D^Tv$ with alternating $v=(-1)^{x_1}$ and zero E, charge and current gives $G_+=-4hm^2 v$ on the tested tori. The gauge-equivalent zero potential in the massless theory gives zero. The transverse stiffness becomes $\beta\lambda+m^2$ and the longitudinal stiffness is $m^2$. This last oscillator is dispersionless. For a propagating longitudinal wave add $\eta\|DA\|^2/2$, giving $m^2+\eta\lambda$. A bare quadratic potential is a real-link control, not globally periodic on U(1). Retaining a multiplier while breaking the symmetry instead raises secondary consistency conditions. That is a different model.

**Stronger control.** In §3 linearize the compact matter system around zero, impose Gauss, and use the invariant B. Then
$$
E_+=E_- - h(\beta C^TC+\kappa\,1) B_n,\qquad
B_{n+1}=B_n+h(1+D^TD/I)E_+ .
$$
The transverse squared frequencies before time discretization are $\beta\lambda+\kappa$, the longitudinal one is $\kappa(1+\lambda/I)$. A physical longitudinal matter-field mode exists with an exactly propagated first-class Gauss law. The extra phase supplied an extra canonical pair per vertex. The script checks the longitudinal kick and drift at $\lambda=4$, $I=\kappa=1$. Hence removing a redundant direction and ruling out every observable longitudinal mode are distinct claims.

For a gravitational analog, specify the lapse and shift variations, the discrete generator identities, the source compatibility equation, the kinetic rank and any compensating matter variables before inferring polarization or Einstein dynamics. Static indistinguishability of different names at a vertex does not supply this action.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/GaussStep.agda
if ($LASTEXITCODE) { throw 'A15 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_gauss_step.py
if ($LASTEXITCODE) { throw 'A15 lattice failed' }
~~~
