# Which clock schedules survive a changed kinetic trace?

19 December 2026 · A19.2 · [Symbolic check and examples](verify_lapse.py) · [Finite Agda analogue](../../proofs/agda/RecordGeometry/TraceRigidity.agda) · [Starting bracket](metric_bracket.md)

**Answer.** In the nonprojectable λ–R model on a smooth connected compact slice without boundary, a nonvanishing lapse and local constraint preservation first impose spatially constant mean curvature (CMC). Preserving CMC then gives an elliptic lapse equation with a spatially constant right-hand side. A lapse may be spatially varying while already fixed up to a global choice. This removes arbitrary local schedules. Projectability imposed in the action gives a different constraint problem.

We use the conventions of A18, $A=a=1$, $v=\sqrt{\det g}$, $\Delta=\nabla_i\nabla^i$, $\tau=g_{ij}\pi^{ij}/v$, $\mu=\lambda_{\rm kin}/(3\lambda_{\rm kin}-1)$, $\lambda_{\rm kin}\ne1/3$. Assume no lapse derivatives in the Hamiltonian and no extra kinetic terms. See [Loll and Pires, §2.3](https://arxiv.org/pdf/1407.1259#page=10) for the compact λ–R analysis. The scalar example below is an additional check.

## 1. Preserving the local Hamiltonian constraint

For $\mu\ne1/2$ the remaining bracket on $H=D=0$ is proportional to
$$
\int v\,\tau (N\Delta M-M\Delta N).
$$
Here N is the evolution lapse. M ranges over all test functions because the Hamiltonian constraint is local. A canonical massless scalar adds the correct matter momentum to D and leaves the anomaly unchanged. Integrating by parts in M gives
$$
N\Delta\tau+2\nabla N\cdot\nabla\tau=0 .
$$
This is first order in N. Multiply by N to obtain $\nabla_i(N^2\nabla^i\tau)=0$. Multiply by $\tau$ and integrate again to get $\int vN^2|\nabla\tau|^2=0$. Thus $\tau=\tau(t)$ for nonzero lapse on a connected slice. The invertible kinetic relation makes $\tau$ proportional to the extrinsic curvature trace. In a Dirac count that includes the primary lapse momentum, CMC is a tertiary constraint. The nonconstant trace in A18's −1/3 example is already excluded here.

For GR the anomalous coefficient vanishes before these steps. One may still choose CMC as a gauge. In this λ–R branch it is forced. Boundary flux, noncompact ends, degenerate lapses or additional terms can change the argument. Restricting M to the evolution lapse itself would erase all information by antisymmetry.

## 2. Preserving CMC

Let $T=(\pi^{ij}\pi_{ij}-\mu\pi^2+p^2/2)/v^2$ and $G=|\nabla\phi|^2/2$, with $\pi=v\tau$. Omit p and G in vacuum. The Hamiltonian constraint reads $T-R+2\Lambda+G=0$. The trace generator $\int f\pi$ sends $g_{ij}$ to $g_{ij}+f g_{ij}$ and $\pi^{ij}$ to $\pi^{ij}-f\pi^{ij}$ to first order. The variations of v and R are $3fv/2$ and $-fR-2\Delta f$. The kinetic density scales by $-3f/2$ and the spatial gradient density by $f/2$. Using the negative of this Hamiltonian variation for $\dot\pi$ gives
$$
\dot\pi/v=N(3T/2+R/2-3\Lambda-G/2)-2\Delta N,\qquad
\dot v/v=(1-3\mu)N\tau
$$
with shift omitted. Its Lie action on constant $\tau$ vanishes. Substitute the local constraint to obtain
$$
\boxed{(-\Delta+V)N=\dot\tau(t)/2,\qquad
 V=R-3\Lambda-G+\tfrac12(3\mu-1)\tau^2 .}
$$
In vacuum decompose $\pi^{ij}/v=S^{ij}+g^{ij}\tau/3$ with S traceless. Then $V=|S|^2+(\mu-1/3)\tau^2/2-\Lambda$. The cosmological term and the chosen time normalization matter. Demanding $\dot\tau=0$ from the outset could discard admissible data.

For $V>0$, two solutions with the same right-hand side differ by a function u satisfying $\int v(|\nabla u|^2+Vu^2)=0$, so they coincide. A kernel can give residual freedom or compatibility conditions. Even with a kernel the elliptic equation does not admit arbitrary compactly supported changes of N. If $V=0$ identically, integrating forces $\dot\tau=0$ and N is constant. A constant lapse works in some examples without being a general consequence.

## 3. Exact nonconstant solution on a torus

Take a flat $2\pi$-periodic 3-torus, $\Lambda=0$, $\mu=5/9$ ($\lambda_{\rm kin}=5/6$), $p=0$. Put
$$
d=6+\cos(2x),\quad b=\sqrt5\,\sin x/\sqrt d,\quad
\pi^{ij}=\operatorname{diag}(1,1+b,1-b),\quad
\phi'=\sqrt{28}\,\cos x/\sqrt d .
$$
The scalar derivative changes sign under a half-period shift, giving a smooth periodic primitive. The x-row of the momentum is constant, so the momentum constraint vanishes. The trace is 3. Direct substitution gives $T+G=3+2b^2-5+14\cos^2x/d=0$. Therefore all local constraints and CMC hold.

Now
$$
V=(11-4\cos(2x))/d,\qquad N=d/6,\qquad
(-\Delta+V)N=11/6 .
$$
Here $1\le V\le3$ and $5/6\le N\le7/6$. Thus at $\dot\tau=11/3$ this **unique positive lapse varies in space**. The unit lapse gives different rates 2 and 6 at x=0 and x=π/2. It immediately violates preservation of CMC. This is an exact initial-data and tangency test, with no assertion of global existence in time.

## 4. Finite controls and limits

[TraceRigidity](../../proofs/agda/RecordGeometry/TraceRigidity.agda) proves that zero total integer-weighted squared differences imply identical natural trace labels along every path of positive-weight edges. It also proves the obstruction from distinct endpoint labels. It formalizes the finite energy argument only. The continuum integration by parts and elliptic analysis are separate. The symbolic script checks the first consistency equation, conformal trace variation and the periodic example. A six-cycle with all positive weights has one zero mode. Cutting two links gives two. Changing a potential at one site alters all six solution values in a separate invertible example.

A projectable lapse $N(t)$ varied in the action imposes only an integrated Hamiltonian constraint. It changes the starting assumption of arbitrary test M. Theories with lapse gradients, preferred-frame fields, degeneracies or a different structure function also require their own analysis. Within the fixed λ–R family, GR is the member with arbitrary local lapse and the ordinary deformation algebra. This does not classify every theory of gravity or derive the algebra from public agreement alone.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/TraceRigidity.agda
if ($LASTEXITCODE) { throw 'A19 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_lapse.py
if ($LASTEXITCODE) { throw 'A19 lapse failed' }
~~~
