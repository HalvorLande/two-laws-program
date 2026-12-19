# A nonlinear metric bracket with six independent tests

19 December 2026 · A18.2 · [Symbolic and rational checker](verify_metric_bracket.py) · [Earlier linearized calculation](staggered_adm.md)

**Result.** For a single metric pair in three space dimensions, an ultralocal DeWitt kinetic term with constant coefficients and a potential depending algebraically on the metric and spatial Ricci tensor, the specified strong normal-deformation bracket forces the GR trace coefficient and an affine scalar-curvature potential. Six exact integrals on periodic backgrounds already decide the four-parameter potential in 020. This is a conditional representation result. Public agreement still needs to imply this particular geometric algebra.

## 1. Conventions and scope

Take a smooth positive metric g on a closed three-manifold, or use compactly supported smearings. Its canonical momentum $\pi^{ij}$ is a symmetric density of weight one, $\pi=g_{ij}\pi^{ij}$, and $\{g,\pi\}$ has the positive symmetrized delta sign. With $v=\sqrt{\det g}$ take
$$
H[N]=\int N\left[\frac A v(\pi^{ij}\pi_{ij}-\mu\pi^2)-v(F(g,R_{ij})-2L)\right],\qquad
D[w]=\int\pi^{ij}\mathcal L_w g_{ij}.
$$
Assume $A\ne0$, scalar F differentiable in its Ricci argument, no derivatives of Ricci, no momentum derivatives or odd momentum term, no backgrounds, no extra constraints. Use arbitrary smooth phase-space independent lapses N,M. The target for **every** field configuration is
$$
\{H[N],H[M]\}=\sigma D[w],\qquad
w^i=g^{ij}(N\partial_j M-M\partial_j N),\qquad \sigma=\pm1.
$$
The plus sign is the Lorentzian convention used here and in 020. A chosen sign is part of the hypothesis. The other brackets are $ \{D[u],D[w]\}=D[[u,w]]$ for fixed vector fields and $\{D[u],H[N]\}=H[\mathcal L_u N]$, by the canonical Lie action and scalar-density transformation law.

This is a restricted calculation in the spirit of [Hojman, Kuchař and Teitelboim](https://doi.org/10.1016/0003-4916%2876%2990112-3). See also [Gomes and Shyam](https://arxiv.org/abs/1608.08236) for a different rigidity analysis. We do not assume either uniqueness conclusion.

## 2. Local proof using the lapse Hessian

The kinetic-kinetic bracket cancels by ultralocality. Potentials commute. In the two cross terms every undifferentiated NM term cancels. After varying the potential and integrating derivatives off the metric variation, the resulting identity is linear in **undifferentiated** momentum. The target is already in that form since
$$
D[w]=2\int\pi^{ij}(N\nabla_i\nabla_j M-M\nabla_i\nabla_j N).
$$
Arbitrary localized momenta therefore test the tensor coefficient pointwise. At a point in orthonormal normal coordinates choose N locally 1, M and its gradient zero there, and $X=\nabla\nabla M$ arbitrary. Put $B^{ij}=\partial F/\partial R_{ij}$ using the full symmetric contraction. All terms with derivatives on B now vanish there. The second-derivative part of the Ricci variation on h, with each pair of derivatives replaced by X, is
$$
L_X h=\tfrac12(Xh+hX-{\rm tr}(X)h-{\rm tr}(h)X).
$$
Its adjoint acting on B is
$$
S_B(X)=\tfrac12(BX+XB-{\rm tr}(X)B-{\rm tr}(BX)I).
$$
This follows by cycling the trace pairing. Contracting with the kinetic derivative $2A(\pi_{ij}-\mu g_{ij}\pi)/v$ cancels the volume factor. The strong bracket requires
$$
A[S_B(X)-\mu\,{\rm tr}(S_B(X))I]=\sigma X .
$$
Diagonalize B with eigenvalues $b_i$. Testing each off-diagonal X gives $A(b_i+b_j)/2=\sigma$ for every pair. Hence all $b_i=\sigma/A$. The diagonal test then reduces to $(2\mu-1){\rm tr}(X)=0$.

These are local probes at arbitrary Ricci tensors. For example a conformal metric $g=e^{2f}I$ with f and its gradient zero at the point has $R_{ij}=-f_{ij}-\delta_{ij}\Delta f$ there, an invertible linear map of the Hessian in three dimensions. A smooth cutoff localizes the example. Integrating the constant Ricci derivative on the connected domain yields $F=(\sigma/A)R+\mathrm{constant}$, with the constant absorbed in L. No further metric-only scalar is available without background structure.

**Sufficiency.** For $F=aR$ the differentiated lapse term in the metric variation of the potential is $-a v(\nabla^i\nabla^j N-g^{ij}\Delta N)$. Thus the full nonlinear answer is
$$
\{H[N],H[M]\}=Aa\left(D[w]+2(2\mu-1)\int\pi(N\Delta M-M\Delta N)\right).
$$
The trace term vanishes identically at $\mu=1/2$ and $Aa=\sigma$ sets the speed and sign convention. With constant $\pi/v$ the extra integral happens to vanish by self-adjointness. That restricted test cannot determine the trace coefficient.

For the Lagrangian combination $K_{ij}K^{ij}-\lambda_{\rm kin}K^2$ the momentum is proportional to $v(K^{ij}-\lambda_{\rm kin}g^{ij}K)$. Tracing and inverting gives $\mu=\lambda_{\rm kin}/(3\lambda_{\rm kin}-1)$. Hence $\mu=1/2$ means $\lambda_{\rm kin}=1$. The singular value $\lambda_{\rm kin}=1/3$ introduces a trace constraint and needs a different analysis.

## 3. Independent integrated certificate

The [checker](verify_metric_bracket.py) also computes the bracket **before** transferring derivatives off the metric variation. It takes
$$
g_{ii}=e^{2q_i(x)},\qquad P_i=2g_{ii}\pi^{ii}\ \text{(no sum)},\qquad
\delta_N q_i=NA(P_i-\mu\sum_j P_j)/(2v).
$$
Here indices 0,1,2 denote three spatial axes. Lapses and fields depend only on periodic x along axis 0. Diagonal momenta imply diagonal kinetic velocities, so the full potential variation along those velocities is obtained by this substitution. No assertion that a truncated gravity theory is dynamically complete is needed.

With primes for x derivatives the three sectional curvatures are
$$
k_{0i}=-e^{-2q_0}(q_i''+(q_i')^2-q_0'q_i'),\quad i=1,2,\qquad
k_{12}=-e^{-2q_0}q_1'q_2'.
$$
The orthonormal Ricci eigenvalues are the sums of the two curvatures touching each axis. The code differentiates each invariant with respect to $q_i',q_i''$ and evaluates $v(M\delta_N F-N\delta_M F)$. Derivatives act on the momentum profile as well as the lapse and volume. The two integrands may differ by a total derivative. Compare **integrals**.

On $t=\cos x$ use scale factors $(1,b,c)=(1,1,1),(1,2+t,1),(1,2+t,3-t)$ and lapses $1,t$. Turn on one $P_i=(bc)^3 f$ at a time for $f=1,t,t^2$. Integrands become polynomials in t. The checker averages odd powers to zero and even powers $t^{2n}$ to $\binom{2n}{n}/4^n$. It extracts six independent rows among 27 tests for
$$
F=aR+c_1R^2+c_2R_{ij}R^{ij},\qquad
z=(Aa,Aa\mu,Ac_1,Ac_1\mu,Ac_2,Ac_2\mu).
$$
The retained rows in traversal order have determinant **4851/16**. The unique result is $z=\sigma(1,1/2,0,0,0,0)$. Even treating the six products as independent creates no extra solution. The constant column vanishes identically. Another lapse pair checks GR and spatially constant lapses give only zeros for every candidate. This is continuum calculus on smooth periodic data, with no lattice product-rule assumption.

**Failure even on the candidate constraint surface.** On a flat unit metric torus set $A=a=1,\ L=c_1=c_2=0$, $\mu=5/9$ ($\lambda_{\rm kin}=5/6$) and $\pi^{ij}=\mathrm{diag}(0,t,2t)$. Divergence vanishes. The kinetic constraint is $(5-9\mu)t^2=0$ pointwise. Yet for $N=1,M=t$ the volume-normalized bracket is **−1/3** while $D[w]=0$. The script verifies this separately. One counterexample to weak closure does not classify all possible secondary constraints.

## 4. What can evade the conclusion?

- **Normalization and signature.** Any nonzero A with $a=\sigma/A$ and arbitrary L works. In the usual positive Lorentzian normalization $A=16\pi G_N$ and $L=a\Lambda$. The algebra does not give numerical values. Reversing the relative curvature sign realizes the opposite sign algebra. It fails the specific plus-sign test. Projectable lapses, a vanishing normal bracket, deformed structure functions or additional restrictions change the problem.
- **Canonical counterexample.** Let $E^{ij}=R^{ij}-g^{ij}R/2$. Translate $\pi^{ij}$ by $\gamma vE^{ij}$, the metric derivative of $-\gamma\int v R$ on a closed slice. This is canonical because it shifts by an exact functional gradient. The contracted Bianchi identity leaves D unchanged, and the metric in w is unchanged. Substituting in GR produces a potential addition $A\gamma^2 v(R_{ij}R^{ij}-3R^2/8)$ and a matching linear term $2A\gamma(\pi_{ij}E^{ij}-\pi\,{\rm tr}E/2)$. The exact algebra survives. These are new coordinates on GR, not evidence of new dynamics. Dropping the linear term loses the cancellation. Curvature squares use second derivatives of the spatial metric but generally yield fourth spatial derivatives in the equations.
- **Extra fields.** A four-dimensional metric $f({}^{(4)}R)$ theory with a dynamical scalar is distinct from adding $(^{(3)}R)^2$ alone to this H. See [scalar-tensor Hamiltonian analysis](https://arxiv.org/abs/1107.5157). A simple exact comparison is a canonical scalar with density $\alpha p^2/(2v)+v[\beta|\nabla\phi|^2/2+U(\phi)]$. Direct variation gives $\alpha\beta D_\phi[w]$ where $D_\phi[w]=\int p\,w^i\partial_i\phi$. The mixed metric brackets cancel by ultralocal metric dependence. Closure requires $\alpha\beta=\sigma$, leaving U arbitrary. Derivative couplings to momenta or geometry require recomputing mixed brackets.
- **Logical boundary.** Local schedule agreement alone has yet to supply a metric phase space, arbitrary independent lapse functions, the metric-dependent tangential shift and equality away from the constraints. Even an ultralocal Hamiltonian with no curvature has mutually commuting normal updates. Its bracket fails the required nonzero shift. This distinguishes simple clock commutation from geometric refoliation.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_metric_bracket.py
if ($LASTEXITCODE) { throw 'A18 gravity failed' }
~~~
