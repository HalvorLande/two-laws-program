# Shared wave cones and the role of reversible control

18 December 2026 · [Port convention](boundary_and_fronts.md) · [Earlier strict front](homogeneous_fronts.md) · [MovingGate.agda](../../proofs/agda/RecordGeometry/MovingGate.agda) · [Controls](verify_port_cones.py)

**Summary.** For massless fields in the specified conservative wave model there is one infrared cone precisely when the second spatial moments of the port couplings factor through the inertia matrix. A positive transverse spectral gap alone implies no such identity. The proposed two-sheet example has a gapped branch with a different quadratic form. For strict worst-case influence, reversible linear cellular automata have a polyhedral limiting hull even with exact cancellations. Two natural ways to make the earlier nonlinear validator reversible admit faster spurious paths.

## 1. When do fields agree on a cone?

Take a fixed return projection with real displacements $v_i$ spanning $V$, one positive port permutation $P_i$ per name, retaining multiplicity. For real vector fields use constant symmetric positive semidefinite port matrices $C_i$, positive definite inertia $H$, a common time step one, and an optional positive semidefinite on-site matrix $M$. Analyze the linearization
$$
 H(\psi_{t+1}-2\psi_t+\psi_{t-1})
 =-M\psi_t-\sum_i C_i(2I-P_i-P_i^{-1})\psi_t .
$$
The scalar step coefficient can be absorbed into $C_i,M$. This excludes damping, odd derivative terms and time-dependent constitutive laws. Assume the normalized spatial operator has spectrum below 4, with positive acoustic stiffness in each nonzero direction. In particular $H^{-1/2}(M+4\sum_i C_i)H^{-1/2}<4I$ suffices. Each eigenvalue $\ell$ gives $4\sin^2(\omega/2)=\ell$ on the branch $0\le\omega<\pi$. At zero frequency the recurrence also admits a uniform drift.

### Exact infrared criterion

For the sheet-constant sector the spatial symbol is
$$
 M+2\sum_i (1-\cos(k\cdot v_i))C_i
 =M+B(k)+O(|k|^4),\qquad B(k)=\sum_i(k\cdot v_i)^2 C_i .
$$
This identity uses only projection of named calls, even on a nonperiodic lift. Put $M=0$ first. For a unit covector $n$ the squared long-wave phase speeds are the eigenvalues of $D(n)=H^{-1/2}B(n)H^{-1/2}$, since $\omega^2=\ell+O(\ell^2)$. All polarizations have a common cone exactly when
$$
 \boxed{\quad \sum_i v_{ia}v_{ib} C_i=A_{ab}H \quad\text{for every } a,b \quad}
$$
for one positive definite spatial matrix $A$. Indeed a symmetric matrix with one repeated eigenvalue equals that scalar times identity. Its scalar here is $\operatorname{tr}D(n)$ divided by the number of fields, a quadratic form in $n$. Polarization gives the boxed equalities and substitution proves sufficiency. In practice it suffices to check the basis covectors and all pair sums. In a common clock the velocity surface is $v^T A^{-1}v=1$.

For two fields in a given direction the two squared speeds are
$$
 \tfrac12\left(\operatorname{tr}D\ \pm\sqrt{(D_{11}-D_{22})^2+4D_{12}^2}\right).
$$
The radicand quantifies the splitting, including cross-gradient interactions. If eigenvectors vary with direction the branches need not be two quadratic metrics. An on-site nonlinear interaction whose linearization has no derivative term does not change this criterion for the principal part.

* For diagonal inertia $h_s$ and stiffnesses $c_{si}$ compare $A_s=\sum_i(c_{si}/h_s)v_iv_i^T$. Proportional conductances with fixed equal inertia give speeds differing by $\sqrt\lambda$. Matching the inertia ratio removes that difference. With no common time calibration, proportionality determines only a spatial shape.
* Equality of the normalized port weights is necessary when the rank-one matrices $v_iv_i^T$ are linearly independent. Otherwise their linear kernel is exactly the freedom left. For $e_1,e_2,e_1+e_2,e_1-e_2$, weights $(4,4,1,1)$ and $(2,2,2,2)$ both give $6I$. At $(\pi,\pi)$ their exact lattice symbols are 32 and 16. Scaling all stiffnesses by $1/32$ keeps the example stable. Using half their difference as the off-diagonal entries of the port matrices gives genuinely coupled positive port energies with zero off-diagonal second moment. In contrast, with identical diagonal moments $6I$, putting a unit off-diagonal term on only the first port splits the first-axis eigenvalues to 5 and 7 before common scaling. Full lattice degeneracy would require the whole normalized trigonometric symbol to be scalar at every $k$.
* For diagonal sectors the extrema of squared phase-speed ratios are the smallest and largest eigenvalues of $A_1^{-1/2}A_2 A_1^{-1/2}$. These ratios are unchanged by a single spatial basis change. Rescaling coordinates separately for the two fields would change the comparison.

### Locking and massive modes

For $M\ne0$ restrict the normalized quadratic perturbation to $\ker(H^{-1/2}MH^{-1/2})$ for the acoustic test. Elimination of the gapped block costs $O(|k|^4)$ because the off-diagonal perturbations are $O(|k|^2)$ and the complementary block has bounded inverse near zero. For instance adding a spring $\kappa(\psi_1-\psi_2)^2/2$ with equal unit inertias leaves only one acoustic mode with stiffness $(A_1+A_2)/2$. It can mask two unequal bare stiffnesses. A single surviving mode alone cannot test universality.

For an isolated eigenvalue $0<\mu<4$ with perturbation $b(k)+O(|k|^4)$ about a band minimum, let $m=\arccos(1-\mu/2)$. Then
$$
 \omega^2=m^2+\frac{m}{\sin m}\,b(k)+O(|k|^4).
$$
Even the discrete clock changes the quadratic coefficient. The continuum principal cone, curvature near a massive minimum, finite-frequency dispersion and strict stencil front are separate measurements. Agreement of the first supplies no law of universal gravitational coupling.

## 2. A test of the proposed two-sheet mass formula

Use exactly the signed steps of [the twisted probe](../probes_b/polytope_to_sphere_homogenization.py). They are $v_1=(1,0,0)$ with a sheet flip, $v_2=(0,1,0)$ with a flip if physical $x$ is odd, and $v_3=(1,1,1)$ without a flip. Use unit ports and an overall $\alpha>0$. Write $\theta_i=k\cdot v_i$. In the even sheet mode the eigenvalue before multiplying by $\alpha$ is $2\sum_i(1-\cos\theta_i)$, giving the expected acoustic form $\alpha\sum_i\theta_i^2$.

In the odd mode use a plane wave times two amplitudes indexed by physical $x$ parity. **Both** the first and third shifts toggle this parity. Writing $X$ for exchange of the two amplitudes and $Z=\operatorname{diag}(1,-1)$, the symbol and its eigenvalues are
$$
 L_-=6I-2[(\cos\theta_3-\cos\theta_1)X+\cos\theta_2 Z],
 \qquad
 \lambda_{\pm}=6\pm2\sqrt{(\cos\theta_3-\cos\theta_1)^2+\cos^2\theta_2}.
$$
The minimum is $\mu_0=6-2\sqrt5$ at, for example, $\theta_*=(0,0,\pi)$. At zero the lower eigenvalue is 4. Around $\theta_*+q$ the lower branch is
$$
 \lambda_-=\mu_0+(2q_1^2+q_2^2+2q_3^2)/\sqrt5+O(|q|^4).
$$
Thus $m=\arccos(1-\alpha\mu_0/2)$ and the coefficients of $\omega^2-m^2$ at $\alpha=1/8$ are approximately $(0.115504,0.057752,0.115504)$ against $(0.125,0.125,0.125)$ on the acoustic branch in the same coordinates. The discrepancy survives any common coordinate change. A general nonperiodic lift with a transverse gap need not have Bloch bands at all.

### A group-speed bound that does survive

For scalar positive ports with periodic unitary internal shifts, write $A=\sum_i c_i v_i v_i^T$, $S=\sum_i c_i$ and assume $\alpha S<1$. At a differentiable band with normalized eigenvector $u$, put $r_i+\mathrm{i}s_i=\langle u,e^{\mathrm{i}k\cdot v_i}U_i u\rangle$, where each $U_i$ is the port's internal unitary. Then $r_i^2+s_i^2\le1$, $\lambda=2\sum_i c_i(1-r_i)$ and differentiation of the eigenvalue equation gives $\nabla\lambda=2\sum_i c_i s_i v_i$. Weighted Cauchy–Schwarz yields
$$
 \|\nabla\lambda\|_{A^{-1}}^2\le4\sum_i c_i s_i^2
 \le4S-4(\sum_i c_i r_i)^2/S=4\lambda-\lambda^2/S .
$$
Using $4\sin^2(\omega/2)=\alpha\lambda$, for $\lambda>0$,
$$
 \boxed{\ \|\nabla\omega\|_{A^{-1}}^2
 \le \alpha\,\frac{1-\lambda/(4S)}{1-\alpha\lambda/4}<\alpha\ } .
$$
On a gapped branch substitute its lower bound for $\lambda$ on the right because the ratio decreases. The limiting acoustic speed in this metric is $\sqrt\alpha$. This is a bound on differentiable group velocities, independent of any common massive curvature. It does not constrain the strict support to that interior cone.

## 3. Reversibility and strict influence

As in [the strict front test](homogeneous_fronts.md), a displacement belongs to $S_t$ if two legal initial configurations differing only at one site can give different readings of the full state there after $t$ ticks, measuring displacement from the changed site. Use all backgrounds unless a restriction is stated.

### Why the two history lifts fail

Fix the static controls of the earlier validator at $a=1,b=q=0$, all fluxes zero. The local flux check fails everywhere. For the irreversible rule every mask is forced to zero after four ticks. Consider the common reversible replacement of the dynamic part $F$,
$$
 (A,B)\longmapsto (B\oplus F(A),\,P A)
$$
where $P$ is identity or a one-cell shift in an extra history direction. Recover $A$ by undoing $P$ and then recover $B$ by XOR. Each cell stores the four mask bits and the current and old data bit in each layer. Static controls stay fixed.

Choose the mask word $(1,0,0,0)$ in **both** layers at every site. Its update under $F$ is zero, so both masks remain fixed in the lift. The data gate is now always open. With $q=0$ the updating current data bit in $F$ just reads the predecessor at $(x-1,z-1)$. Flip one current bit of $A$ at the origin. The displacement $(t,t)$ at transverse coordinate zero is reached for every $t$, since only the forward choice at every tick can increase both coordinates by $t$. The delayed XOR term cannot cancel that leading path. The previous-data bit is never read on this background.

For every earlier normal $(2p,1-p^2)$, $0<p<1$, the projected stencil bounds normal speed by $2p+1-p^2$. This witness attains it, exceeding the former bound 1. The whole proposed arc is hidden behind one corner. Initializing the history tracks blank would exclude the witness but would change the worst-case test. More generally, a surjective system cannot have a nonsurjective update as an onto deterministic factor. A four-step mask eraser on the fixed invalid substrate is nonsurjective. A clean-history simulation on selected starts need not be such a factor.

### A general obstruction for independently controlled wires

Consider any autonomous surjective control evolution with a chosen right inverse, and a prescribed sequence of gates along a path. Suppose a local edit can always open the gate at visit $i$, and the edit leaves **every later reading on the path** unchanged after the appropriate number of ticks. For example, the forward influence of the edited patch might miss every later read patch. These conditions are on the control variables only.

Every finite prefix of gates can be forced open. Build the suffix first, take a preimage under the control update, then open the first gate. By hypothesis the suffix is preserved. If open gates transmit a chosen payload bit unchanged, the same control configuration works for either bit, giving a strict influence witness whenever the two payloads differ just at the source. [MovingGate.agda](../../proofs/agda/RecordGeometry/MovingGate.agda) proves this induction and copying statement. The assignment of edits, the independence condition and the single-site input pair must be checked for the physical rule. Overlapping reads, feedback from the payload and cancellation can invalidate these hypotheses.

### Exact obstruction for every reversible linear rule over a finite field

Let $T$ be the matrix of Laurent polynomials of a finite-range translation-invariant linear update on finitely many tracks over a finite field. A coefficient at exponent $x$ denotes transmission by displacement $x$. Suppose it is reversible. The exact-time influence set is the union of the exponent supports of entries of $T^t$. Form
$$
 D(s)=\det(I-sT)=1+\sum_{j=1}^m d_j(X)s^j.
$$
The limit of the convex hulls divided by $t$ is exactly
$$
 \boxed{\ \operatorname{conv}\{x/j: 1\le j\le m,\ x\in\operatorname{supp} d_j\}\ } .
$$
Include the origin for cumulative hulls. This formula accounts for cancellations in the field itself, including characteristic two.

**Proof.** For a direction $n$ let $a_t$ be the maximum $n\cdot x$ for $T^t$. Invertibility ensures nonempty supports. Subadditivity gives a limiting speed. Let $h$ be the maximum $n\cdot x/j$ on the displayed list. The matrix characteristic identity gives $a_t\le\max_j(a_{t-j}+jh)$ for $t\ge m$, omitting zero coefficients. Hence $a_t\le th+O(1)$. Conversely suppose the limiting speed is below $h$. Give $X^x s^j$ weight $n\cdot x-jh$. The series $G=\sum_{t\ge0}s^t T^t$ has all its term weights tending uniformly to minus infinity with time degree. Thus the maximal-weight parts of $G$ and $\det G$ are finite polynomials whenever nonzero. In fact every weight cutoff leaves finitely many terms, a property preserved by finite products and sums. Since $D\det G=1$, the maximal-weight parts multiply to 1. Their product cannot cancel identically because Laurent polynomials over a field have no zero divisors. But the top part of $D$ has weight zero and contains both 1 and a positive power of $s$ by the definition of $h$. Such a polynomial cannot have a polynomial inverse in nonnegative powers of $s$. This contradiction proves the lower bound in every direction. Uniform boundedness of the stencil gives convergence of convex hulls by a finite net of directions. Affine translations of the update cancel from the difference equation.

For a check over $\mathbb F_2$, take $f=X+X^{-1}+Z+Z^{-1}$ and conjugate $\left(\begin{smallmatrix} f&1\\1&0\end{smallmatrix}\right)$ by the upper triangular unit shear with off-diagonal $X^5$. The one-step stencil reaches 10 horizontally. The determinant polynomial stays $1+fs+s^2$, so the limiting hull is the unit diamond. A second example with zero diagonal and off-diagonal entries $X,Z$ has limiting velocity $(1/2,1/2)$.

### What changes with restricted backgrounds?

One can recover the earlier circular arc **on the subspace of legal static tilings**. Require all four local flux constraints of [§2](homogeneous_fronts.md#2-a-curved-boundary-of-the-strict-influence-hull) everywhere. Leave two payload bits per site free. Move the main bit from row $z-1$ to row $z$ by displacement $(a_z,1)$, then swap it with the site's buffer if $q_z=1$. Each row translates bijectively because $a_z$ is constant across it. Undo the swaps and then the translations for the inverse. Crossing a row costs $1+q_z$ ticks, with at most one tick of endpoint error. The previous averaging bound and periodic witnesses give the same exposed arc for this reversible rule. Indeed, isolated changes to a static row or column bit are forbidden by the tiling equations, and the payload never reads the fluxes. Thus legal single-site perturbations add no faster modes.

These results give obstructions for both proposed history lifts, independently controlled fast paths and all finite-field linear systems. They leave open whether an arbitrary nonlinear reversible cellular automaton on the **unrestricted full shift** has a curved worst-case hull. A reversible restricted system, a prepared initial state and a reversible full shift are distinct tests.

## 4. Reproduction

Run from the repository root with Agda 2.8.0 and Python 3.10+.

~~~powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/MovingGate.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_port_cones.py
~~~

The Python audit checks redundant moments, coupled and locked sectors, both odd bands at 343 wavevectors, finite differences near the correct minimum, both history lifts to 96 ticks, and 48 powers of the sheared rule in 25 directions. The history test keeps only the dependent bits on the stated invariant mask background. The matrix, dispersion, support and legal-tiling arguments are mathematical proofs outside Agda. Finite samples alone cannot certify asymptotic hulls.

## 5. Independent check of the corrected stationary comparison

The [corrected Stream B probe](../probes_b/stationary_opt_markov_phi.py) implements the right exterior marginal constraint. Its floating-point tangent LP is valuable numerical evidence. A returned approximate primal LP objective alone does not give a rigorous lower bound, and both feasible TV signs must enter that bound. The following independent replay encloses the minima by exact inequalities. It requires NumPy for proposing witnesses.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_stationary_intervals.py
~~~

Use only the eight specified open boxes, two units of total energy, reach two, corner mean $2/N$, full observation and arbitrary conditional resampling within the interior. Write $T=K/h$ with $h=1+9|\mathcal E|$ for physical edge set $\mathcal E$. Construct the integer numerator on unordered pairs of occupied sites with repetition, counting each transfer from a doubly occupied site once. It is symmetric and doubly stochastic after normalization. For the exterior marginal map $E$ require $E(T-I)p=0$. This is necessary and sufficient here, since restoring the interior distribution conditional on the observed exterior then restores $p$ without changing total energy.

With fixed mean, the corner probability changes relative to the uniform law on pair states have the form $(a,-2a,a)$. Thus TV $=0.01$ fixes the double occupancy probability to $1/\binom{N+1}2\pm1/200$. At $N=24$ the minus branch is negative. For a lower threshold rather than equality, mixing any qualifying law with the uniform stationary law reaches equality without increasing the convex cost. Let $A p=b$ include normalization, the mean, that branch and the exterior equations after dropping one redundant row. Here $A$ is a constraint matrix unrelated to the metric in §1.

**Upper bound.** [The audit](verify_stationary_intervals.py) converts an approximate point $p$ and approximate right inverse $R$ to dyadic rational witnesses. Check $\eta=\|I-AR\|_\infty<1$ by integer row sums (induced matrix norm). The exact point
$$
 p'=p+R(AR)^{-1}(b-Ap)
$$
is feasible with error at most $\delta=\|R\|_\infty\|b-Ap\|_\infty/(1-\eta)$ by geometric series. The audit checks that every coordinate throughout this correction lies in $[2^{-32},1]$. The same holds after $T$.

For $\Phi(p)=(h/9)[\sum p_i\log p_i-\sum(Tp)_i\log(Tp)_i]$ on the positive orthant, the gradient is $g=(h/9)(\log p-T^T\log(Tp))$ and $\Phi(p)=g\cdot p$. Each log changes by at most $2^{32}\delta$ along the correction, so an upper bound is
$$
 g_{\rm hi}\cdot p + \dim(p)\delta\left(\|g\|_\infty^{\rm upper}+2h\,2^{32}\delta/9\right).
$$

**Lower bound.** The cost is convex by the log-sum inequality, or directly by applying weighted Cauchy–Schwarz to its Hessian and extending by continuity to zero probabilities. Every feasible law $z$ satisfies $\Phi(z)\ge g\cdot z$. Hence for **any** rational price vector $y$ we have
$$
 \Phi(z)\ge b^Ty+\min_i(g_{\rm lo}-A^Ty)_i.
$$
No LP optimality or convergence assertion is needed. For both bounds, reduce each log argument by powers of two to $[1,2]$. Evaluate $2\operatorname{atanh}((x-1)/(x+1))$ there with 25 downward-rounded rational terms and an explicit geometric remainder. The same procedure bounds $\log 2$. The signs of the nonnegative kernel entries give the gradient enclosure. Only the proposal step uses floating point.

The run gave the following outward-rounded endpoints in units of $10^{-10}$, after taking the minimum of lower and upper endpoints separately over feasible branches.

| Sites | Shape | Lower | Upper |
|---:|---|---:|---:|
| 16 | (16) | 4201836 | 4201837 |
| 16 | (4,4) | 8362202 | 8362203 |
| 16 | (2,2,4) | 12819015 | 12819016 |
| 16 | (2,2,2,2) | 18059556 | 18059557 |
| 24 | (24) | 6672644 | 6672646 |
| 24 | (4,6) | 13086755 | 13086756 |
| 24 | (2,3,4) | 20321265 | 20321266 |
| 24 | (2,2,2,3) | 28227731 | 28227732 |

Both suites separate strictly in the listed order. This is a finite comparison for specific shapes and a dilute two-unit experiment. It does not prove an ordering at fixed positive density, at arbitrary reach, for a restricted controller, or for all manifolds of a given dimension.
