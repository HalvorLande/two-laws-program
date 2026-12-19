# Classical records, back-reaction and relay fidelity

19 December 2026 · A12.1 · [Exact checks](verify_cq_response.py) · [Relay assumptions](relay_seal.md)

**Answer.** A positive product floor requires a calibrated response of the classical variable to the quantum alternatives. For fixed response, *long coherence* requires more diffusion. Stronger decoherence permits less diffusion. Neither heat nor an objective choice of one history follows from complete positivity (CP).

## What is being compared

For the hybrid master-equation result see Oppenheim, Sparaciari, Šoda and Weller-Davies, [published paper](https://www.nature.com/articles/s41467-023-43348-2), [preprint Eq. (23) and Appendix A](https://arxiv.org/pdf/2203.01982#page=7). In their conventions the coupling matrix obeys
$$
D_1^{\rm br}D_0^+(D_1^{\rm br})^\dagger\preceq 2D_2
$$
with support on the coupled subspace of the decoherence matrix $D_0$ (generalized inverse). A mode with zero back-reaction need not diffuse. This is a constraint on master-equation coefficients. A particular visibility decay and a measured noise spectrum require a choice of states, operators, response and units. The following finite record inequality is an independent derivation in operational variables.

## One-step bound with arbitrary flag-dependent recovery

Use an untouched reference and one half of a Bell pair in the path basis. A deterministic quantum instrument has a genuinely classical output y. The receiver may use y and any quantum side system for recovery to a qubit, never the reference. The same instrument and recovery apply to both path preparations, with no postselection. Let $p_i(y)$ be the flag law from basis input i, $q_y$ a real readout, $\mu_i$ its mean and $\sigma_i^2$ its variance. Define $B=\sum_y\sqrt{p_0(y)p_1(y)}$.

Absorb the recovery into Kraus matrices $A_{yj}$ for each classical branch. Its trace preservation within each branch preserves $p_i(y)=\sum_j\|A_{yj}|i\rangle\|^2$. The unconditional Bell overlap satisfies
$$
F=\tfrac14\sum_{y,j}|\operatorname{tr} A_{yj}|^2
\le\tfrac14\sum_y(\sqrt{p_0(y)}+\sqrt{p_1(y)})^2=(1+B)/2.
$$
The bound uses the triangle inequality on the two vectors of diagonal entries indexed by j. It is attained by diagonal Kraus matrices with entries $\sqrt{p_i(y)}$. The classical-output assumption matters. A still-coherent quantum record could be uncomputed.

Put $u_i=\sqrt{p_i}$ and $Q=\operatorname{diag}(q_y)$. The vector $(Q-\mu_i)u_i$ is perpendicular to $u_i$ with norm $\sigma_i$. Subtract the two centered expressions for $\langle u_0,Q u_1\rangle$, projecting the other vector perpendicular to $u_i$ in each term. Hence
$$
|\mu_0-\mu_1|B\le(\sigma_0+\sigma_1)\sqrt{1-B^2}.
$$
With $V=(2F-1)_+$ and $W=(\sigma_0^2+\sigma_1^2)/2$, we obtain the directly testable inequality
$$
\boxed{(\mu_0-\mu_1)^2 V^2\le4 W(1-V^2).}
$$
It needs no Gaussian approximation or independent increments. It applies also to a real statistic of a whole classical trajectory. The analog for densities follows by the same inner products with a common dominating measure. To exclude the model use a lower confidence bound on response and V and an upper bound on W, all for the same protocol.

**Sharp control.** For B11's symmetric two flags $q=\pm1$ at strength $\eta=4/5$, their conditional means are $\pm4/5$, $W=9/25$, $B=3/5$, $F=4/5$. Both inequalities are equalities. The physical dimension and size of a gravitational kick remain unspecified by those dimensionless flags.

## Diffusion limit and its direction

Take an infinitesimal time h with conditional increment means differing by $2gh+o(h)$, average within-preparation variance $W=2Dh+o(h)$ and $V=1-\Gamma h+o(h)$ after optimal permitted correction. Then
$$
\boxed{\Gamma D\ge g^2/4}.
$$
This uses $D$ equal to half the variance rate. With diagonal positive monitoring and no extra loss, V is the usual visibility. The operational rate need not equal any particular entry of $D_0$. If the two states source the same drift, this test has zero right-hand side. A classical drive acting on matter alone can be noiseless. For example a deterministic q can set a Z rotation while unrelated phase damping acts on S. Projective recording in one finite jump also permits zero *conditional* variance with $V=0$, outside the finite-rate expansion.

For an exact saturating sequence take $g=1$, $h=1/k^2$, $t=s/k<1$, $\eta=2t/(1+t^2)$ and $q=\pm h/\eta$ with probabilities $(1\pm\eta)/2$ on input 0, reversed on 1. Then $B=(1-t^2)/(1+t^2)$ and
$$
(1-B)/h=2s^2/(1+t^2),\qquad W/(2h)=(1-t^2)^2/(8s^2).
$$
The limiting pairs $(\Gamma,D)=(2,1/8),(8,1/32),(32,1/128)$ have identical response. The finite secant product is **below** 1/4, so applying the limiting inequality per finite tick would be an error. A record-dependent Z rotation supplies feedback without changing either flag law. Its inverse using the record restores the bound.

**Heating requires an additional mechanism.** If the noise is an additive momentum kick on a free test mass with variance $2D_p h$ independent of previous momentum, the contribution to mean kinetic energy per unit time is $D_p/m$ after removing systematic drift. A noisy coordinate could instead couple through a commuting Hamiltonian, leaving energy populations invariant. For example a q-dependent phase generated by the test Hamiltonian preserves its energy exactly. Relating a field increment to $D_p$ requires a force transfer function, correlations and observation bandwidth. The bound alone supplies no universal measurable heating rate.

## Audit of B11

1. The safe Agda module proves an additive-map implication and two finite separations. The Python signal needs the local rule applied separately to the remotely steered pure components. Assuming direct access to a remote decomposition is consequential. The examples exclude particular ensemble-sensitive rules under no-signalling. Nonlinear *normalized conditional* updates from a linear instrument survive.
2. The numerical Hamiltonian uses $t=\omega=\gamma=1$ and freezes the initial Z expectation throughout a single exponential. For the Z inputs, rotation of the Bloch vectors around $(1,0,\mp1)/\sqrt2$ gives average x component $-(1-\cos(2\sqrt2))/2$. The X ensemble averages to zero, so trace distance is $(1-\cos(2\sqrt2))/4=0.487841\ldots$. This checks the implemented step. A self-consistent nonlinear trajectory would update the expectation continuously. Removing X entirely makes these particular ensembles agree.
3. The nonlinear flag already signals by itself. A stricter control sends Z eigenstates to joint classical pairs 00 and 11, X eigenstates to 01 and 10, each pair equiprobable within its ensemble. Both separate marginals agree while joint distance is one. Conversely the same unflagged $3/5$ dephasing can come from a publicly reported random Z flip with probability $1/5$, giving perfect corrected recovery. The instrument matters.
4. The four-input dilation verifies a single reduced channel at one duration. For interventions over time one must match the **process**, including readable flags. Reusing a single secret phase sign twice restores coherence while independent signs leave $9/25$. Fresh inaccessible ancillas per step and copies of classical outcomes in hidden orthogonal registers do realize a matching dilation for a memoryless instrument. Thus a relay can constrain extra loss under calibrated access. Neither this nor the trade-off distinguishes pruning from that matching enlargement.

The [script](verify_cq_response.py) uses rational arithmetic for 860 two-flag saturations, 3,675 three-flag tests, fixed-drift sequences and the access controls. The inequalities and continuous limit are analytic.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_cq_response.py
if ($LASTEXITCODE) { throw 'A12 CQ failed' }
~~~
