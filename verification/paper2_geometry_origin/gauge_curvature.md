# Can an edge connection match the acoustic curvature?

18 December 2026 · [Shared cones](port_cones.md) · [Cell proof](../../proofs/agda/RecordGeometry/CubicFlux.agda) · [Numerical controls](verify_gauge_curvature.py)

**Yes for link-only periodic unitary models.** A scalar two-sheet graph with six unit-weight positive ports matches at the bottom of the odd sector. A second example uses only the three ordinary nearest-neighbour directions and matches on a higher band. Neither uses an on-site potential or a first-order evolution. Both require tuning, either of the time step or of the unitary links. A strict obstruction holds at the bottom of a fixed sector when all steps have equal length in the acoustic metric.

Terminology matters. A **pure gauge** in the literal sense has parallel transport removable by a sitewise unitary change of frame. Conjugation then gives copies of the ordinary unweighted-internal-space operator. On the infinite translation graph there is no new transverse spectral gap from that operation. A global twist on a finite torus can shift allowed momenta. One must distinguish that finite-size gap or a folded band from a gapped sector of the infinite graph. The flux examples in [B5a](../probes_b/twisted_massive_band_and_speed_bound.py) and below use nontrivial holonomy. We use **link-only** for the intended broader question with zero on-site mass.

## 1. The comparison and a conditional obstruction

Write the common Bloch family with a periodic cell in physical coordinates as
$$
 L(k)=\sum_i c_i(2I-e^{ik\cdot v_i}U_i-e^{-ik\cdot v_i}U_i^*),
 \qquad A=\sum_i c_i v_i v_i^T,\qquad S=\sum_i c_i.
$$
Here $U_i$ is unitary, each $c_i>0$, and the $v_i$ span dimension $d$. Include the ordinary acoustic sector. Use the same leapfrog step in all sectors, $4\sin^2(\omega/2)=\alpha\lambda$, with $\lambda$ an eigenvalue of $L$ and $\alpha S<1$. A band with
$$
 \lambda(k_*+q)=\mu+q^TBq+O(|q|^4),\qquad
 m=\arccos(1-\alpha\mu/2)>0
$$
has squared-frequency coefficient $\alpha(m/\sin m)B$. Thus **matching is equivalent to** $B=(\sin m/m)A$. In particular a spatial coefficient strictly smaller than $A$ may work. At a smooth minimum the group velocity vanishes. A first-derivative speed ceiling below the acoustic speed is consistent with the desired second derivative.

**Bottom of a sector.** Suppose this is the lowest eigenvalue of a fixed invariant sector near $k_*$ and all ports satisfy $v_i^TA^{-1}v_i=d/S$. This includes a basis of equal-weight steps, including skew bases. It also includes equal-length cubic shells with isotropic second moment. Choose any unit minimizing vector $u$ there and put $r_i=\operatorname{Re}\langle u,e^{ik_*\cdot v_i}U_i u\rangle$. The fixed-vector Rayleigh quotient bounds the band from above. Adding the bounds at $q$ and $-q$ cancels the linear terms. Hence
$$
 B\preceq\sum_i c_i r_i v_i v_i^T,\qquad
 \frac1d\operatorname{tr}(A^{-1}B)
 \le\frac1S\sum_i c_i r_i
 =1-\frac{\mu}{2S}<\cos m<\frac{\sin m}{m}.
$$
The last step follows by integrating the strictly decreasing cosine on $[0,m]$. This excludes the match even for a degenerate minimum with a common quadratic expansion. It does not apply to an excited branch with mixing into lower eigenstates. For unequal step lengths the trace deficit weights each $1-r_i$ by $c_i v_i^TA^{-1}v_i/d$, while the gap weights it by $c_i$. Those averages can differ.

**Clock control.** For a continuous-time wave equation $\omega^2=\alpha\lambda$, a lowest branch with every $v_i\ne0$ cannot match at positive gap even with unequal step lengths. Indeed $B=A$ in the Rayleigh inequality would force every $r_i=1$, so $\mu=0$. In discrete time, simply adding a commuting mass while keeping $B=A$ overshoots the target by $m/\sin m$. In either case a claim about a single quadratic coefficient is weaker than identity of the entire dispersion or a universal Lorentz symmetry.

## 2. An equal-weight two-sheet counterexample at a genuine sector bottom

At $x\in\mathbb Z^3$ use a sheet bit. A positive step along $e_j$ toggles it by the parity of $\sum_{i<j}x_i$. The inverse has the same toggle. Also include a positive step $4e_j$ with no toggle for each $j$. Each of these six ports costs one tick and has conductance one on both sheets. The long edges connect distinct sites. They implement the same endpoint as four short calls. A plaquette in any coordinate plane switches the sheet, so the graph is connected and balanced return is uniformly bounded by four. All six ports are physical links. No connection is confined to one base vertex.

On the even mode $A=17I$. On the odd mode the three short parity-cell matrices $P_j$ are symmetric involutions and anticommute in pairs. Thus $(\sum_j P_j\cos k_j)^2=(\sum_j\cos^2 k_j)I$ and zero trace gives both signs. The long links act trivially on parity. The lower odd band is
$$
 \lambda_-(k)=6-2\sqrt{\sum_j\cos^2 k_j}+2\sum_j(1-\cos4k_j).
$$
At zero both terms attain their global minima. Thus $\mu=6-2\sqrt3$ and $B=(16+1/\sqrt3)I$. The ratio $r=(16+1/\sqrt3)/17$ lies strictly between $\sin(1/2)/(1/2)$ and 1. For example the alternating Taylor upper bound $1-1/24+1/1920$ suffices for the first comparison. There is a unique $m\in(0,1/2)$ with $\sin m/m=r$. Choose
$$
 \alpha=\frac{2(1-\cos m)}{6-2\sqrt3}.
$$
Then $\alpha S<6/(4\mu)<1$. Exactly, $\omega_-^2=m^2+17\alpha|k|^2+O(|k|^4)$ and $\omega_{\rm ac}^2=17\alpha|k|^2+O(|k|^4)$. Numerically $m=0.387680155401$ and $\alpha=0.058528726637$. The gap comes from the short links. The unfrustrated long links increase the spatial second moment without increasing the gap. Dropping those links recovers the B5a cubic control and the obstruction in §1.

[CubicFlux.agda](../../proofs/agda/RecordGeometry/CubicFlux.agda) checks the short-call action modulo parity, the inverse and fourth power there, the three sheet-switching commutators and the impossibility of eliminating such a flip by a separating sheet reading. The full lattice translation and the spectral calculation are analytic. This is a real scalar second-order wave on a graph. The signed parity matrices have a Clifford algebra relation, but no first-order spinor dynamics has been assumed.

## 3. Nearest neighbours suffice for a higher unitary band

Here the positive spatial ports are exactly $e_1,e_2,e_3$, each with weight one. Use the direct sum of the ordinary scalar sector and the following six-dimensional real internal representation. This example uses orthogonal links, with no claim that they are permutations of six sheets.

Take a unit vector $o$, an orthogonal plane containing three unit vectors $g_j$ spaced by $120^\circ$, and three more orthonormal vectors $f_j$ perpendicular to all the preceding ones. Set
$$
 w_j=(2o+g_j)/\sqrt5,\qquad t_j=(-o+2g_j)/\sqrt5.
$$
Let $U_j$ rotate $(w_j,f_j)$ with cosine $1/4$ and sine $\sqrt{15}/4$, negate $t_j$, and fix the remaining directions. In particular $\langle o,U_j o\rangle=0$. All couplings are between neighbouring sites with the same scalar coefficient as the acoustic sector.

At zero the symbol is diagonal in the decomposition into $o$, the plane, and the $f_j$. Its eigenvalues there are respectively $6,21/4,3/2$. To check, sum $2(I-\operatorname{Re}_{\rm Herm}U_j)$ using $\sum_j g_j=0$ and $\sum_j g_jg_j^T=(3/2)I_{\rm plane}$. The Rayleigh quotient on $o$ is exactly 6 at **every** wavevector. Hence the top band has global minimum 6 at zero and is simple near zero.

There is no direct quadratic term on $o$. The first derivative in direction $j$ connects $o$ only to $f_j$, with squared modulus $4(4/5)(15/16)=3$. Eliminating the complementary components of the eigenvector to second order gives a positive correction $3/(6-3/2)=2/3$ per axis, with no cross term because the $f_j$ are orthogonal. Equivalently, solve the lower block for its first-order response by applying $(6I-L(0)|_{o^\perp})^{-1}$ to the linear coupling and substitute into the first row. Reality of the links and simplicity make this eigenvalue even in $k$, so
$$
 \lambda_{\rm top}(k)=6+\tfrac23|k|^2+O(|k|^4).
$$
Choose the unique $m\in(0,\pi/2)$ with $\sin m/m=2/3$, which exists since $2/\pi<2/3$. Then $\alpha=(1-\cos m)/3$ has $3\alpha<1$. The squared-frequency coefficient equals $\alpha I$ exactly, the same as on the acoustic branch. Numerically $m=1.495781568222$ and $\alpha=0.308351858551$. This example evades the bottom-band hypothesis. The match concerns a neighbourhood of the specified minimum. It does not require an isolated eigenvalue throughout the Brillouin zone.

**Keeping the original clock.** One can even fix any $0<\alpha<1/3$ in this nearest-neighbour family. Put $m=\arccos(1-3\alpha)$, $r=\sin m/m$ and $c=2(1-r)/(2+r)\in(0,1)$. Replace the rotation cosine by $c$ and put $b=1/(1+c)$,
$$
 w_j=\sqrt b\,o+\sqrt{1-b}\,g_j,\qquad
 t_j=-\sqrt{1-b}\,o+\sqrt b\,g_j .
$$
The centre still has expectation $bc-(1-b)=0$ per link. The three levels of $L(0)$ are now $6,6-3c,2-2c$. The curvature is $4b(1-c^2)/(4+2c)=2(1-c)/(2+c)=r$. With the B5a clock $\alpha=1/8$, this takes $c\approx0.089457298973$ and gives the acoustic coefficient $1/8$. This tuning is an existence result and provides no selection principle.

## 4. Final review of B5

### B5a. Dispersion and measured packet motion

The asymmetric twist has the shifted minimum and quadratic splitting in [the previous calculation](port_cones.md#2-a-test-of-the-proposed-two-sheet-mass-formula). The 30-cubed sweep in the probe computes both eigenvalues but uses only the lower one in the speed test. Our replay checks both on that grid. The largest sampled speeds are 0.235019314 and 0.207666562. The inequality for all differentiable points comes from the analytic bound. The symmetric cubic coefficient $1/\sqrt3$ in B5a is for the spatial eigenvalue. For squared frequency multiply by $\alpha m/\sin m$.

The packet experiment overwrites its first density with $|u|^2+|u-v|^2$ and divides the final absolute centroid by 22. That is a position proxy. For the same real initial data and signed nearest-neighbour links $\sigma_{ij}=\pm1$, use $\delta=u-v$, $s=u+v$ and the conserved positive sum
$$
 \frac{1-3\alpha}{2}\sum_i\delta_i^2
 +\frac{\alpha}{8}\sum_{\{i,j\}}
 \left[(\delta_i+\sigma_{ij}\delta_j)^2+(s_i-\sigma_{ij}s_j)^2\right].
$$
Expansion gives $(\|\delta\|^2+\alpha\langle u,Lv\rangle)/2$, invariant by the recurrence. Assign half of each edge contribution to each endpoint. The new check verifies conservation to relative error below $10^{-12}$ and compares centroids on the same wrapped box.

| Launch at offset 0.55 | Original proxy | Conserved-energy centroid change per tick |
|---|---:|---:|
| First axis | 0.1257510 | 0.1182328 |
| Second axis | 0.0595828 | 0.0521379 |

The ratios are about 2.11 and 2.27. Neither finite-packet ratio is the exact Hessian ratio. The launch uses the eigenvector at the minimum for a packet centred away from it, plus a single temporal phase for an envelope with many wavevectors. The two-to-one coefficient is an analytic small-offset result.

### B5b. What the classical controls establish

[The classical probe](../probes_b/classical_3d_quantum_independence.py) samples balanced translations, adds fixed alternative weights, enumerates local deterministic CHSH strategies and evaluates a Bell example. Its raw positive weights need not sum to one. The independent check uses 969 normalized rational triples including a residual no-detection outcome. For disjoint events in a single fixed probability space, inclusion-exclusion gives zero second and third interference terms. Changing the apparatus between contexts need not implement set union. The CHSH ceiling assumes one joint, setting-independent distribution over local strategies. The displayed violating state and measurement matrices are entirely real, so this example cannot distinguish complex from real amplitudes.

There is a useful restricted non-implication. Fix a classical substrate and suppose the geometric postulates only inspect its records, ports, budgets, fields and fixed experiments, with no coupling to an auxiliary tie register. Extend it with a finite probability simplex and affine reversible maps with affine inverses. Such maps permute the vertices, since a nontrivial decomposition of an image would pull back to one of the vertex. A continuous path of permutations starting at the identity is constant. Thus a continuous reversible nontrivial mixing of those alternatives fails. A second extension with a real two-component amplitude and rotations admits continuous mixing while leaving the same inspected substrate untouched. This proves separation for the specified decoupled language. It presupposes a substrate satisfying that language. It does not establish either extension for every axiom of the full program.

In particular zero displacement alone does not construct the fresh comparison service, an irreversible ledger or its valuation. The script does not execute the complete internal realization, selection, feedback and grounding conditions in one world. The static autonomy theorem and the conditional three-direction menu remain conditional. [AmplitudeBridge.agda](../../proofs/agda/SelectionDepth/AmplitudeBridge.agda) proves an algebraic obstruction, an integer cancellation example and the roots 0 and 2 of a particular dimension-count equation. Applying that equation requires the Hermitian parameter counts and composition assumptions. Identifying the field and deriving a probability exponent require additional hypotheses. Neither the script nor that module proves that continuous mixing and local tomography alone imply complex quantum theory or the Born rule.

## 5. Replay

From the repository root with Agda 2.8.0, Python 3.10+ and NumPy, run

~~~powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/CubicFlux.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_gauge_curvature.py
python -B -X utf8 verification/probes_b/twisted_massive_band_and_speed_bound.py
python -B -X utf8 verification/probes_b/classical_3d_quantum_independence.py
~~~

[The numerical audit](verify_gauge_curvature.py) builds the eight-state parity-cell matrices and six-dimensional orthogonal links, checks the spectra on finite grids and tests all 26 nonzero directions in $\{-1,0,1\}^3$ by centred differences with extrapolation. It checks that halving each tuned clock breaks matching and that the cubic example differs at fourth order. The exact matches follow from the formulas and monotonicity of $\sin m/m$, not from rounded parameter values.
