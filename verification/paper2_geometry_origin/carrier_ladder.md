# What the carrier and anomaly tests select

19 December 2026 · A13.2 · [Carrier checks](verify_carrier_ladder.py) · [Charge checks](verify_charge_branches.py) · [Paper 2, §7 and postscript](../../papers/paper_2_the_great_occlusion.tex)

**Result.** Multiplicative positive norm is a substantial extra demand on a bilinear product. Ordinary reversible transport need not carry such a product. On the specified five chiral multiplets, with a nonzero quark-doublet charge and all four anomaly equations, the usual charge ratios follow up to exchange. Adding one singlet restores freedom even under a common central quotient and Yukawa constraints. The carrier, chirality and number of families are inputs.

## 1. Which multiplication must be reversible?

Use the real Cayley–Dickson rule
$$
(a,b)(c,d)=(ac-\bar d b,da+b\bar c)
$$
with standard conjugation and $N(x)=\sum x_i^2$. The basis at each doubling is the old basis followed by the new copy. The script collects every coefficient of $N(xy)-N(x)N(y)$ as an integer in commuting real coordinates. There are zero nonzero coefficients in dimensions 1,2,4,8. This proves the identity for **all** coordinates in these tables, so left and right multiplication by a nonzero element have zero kernel and are bijective in finite dimension. Unit-norm factors act isometrically. Classifying *all* finite-dimensional real unital positive normed composition algebras requires the external Hurwitz theorem, reviewed in [Baez, The Octonions](https://math.ucr.edu/home/baez/octonions/).

In dimension 16 the defect has 168 nonzero monomials. Explicitly
$$
(e_3+e_{10})(e_6-e_{15})=0,\qquad N(x)=N(y)=2 .
$$
Here $e_3e_6=e_5$, $e_3e_{15}=e_{12}$, $e_{10}e_6=e_{12}$ and $e_{10}e_{15}=e_5$ under the specified convention. The defect is −4. Even after unit normalization this particular left multiplication loses information. This excludes the entire sedenion multiplication law as a universal normed carrier. It leaves orthogonal operations on a 16-dimensional real space available.

Even in dimension 8, $(e_1 e_2)e_4=e_7$ while $e_1(e_2 e_4)=-e_7$. A path of left multiplications acts by associative composition of operators, but its composite need not be left multiplication by the product. Also the real tensor product $\mathbb C\otimes\mathbb H\otimes\mathbb O$ already has zero divisors. For $z=i\otimes j\otimes1$ with $j^2=-1$, one has $z^2=1$ and $(1-z)(1+z)=0$. The tensor product can be a representation space without being a division algebra.

## 2. What is sealed when carriers accumulate?

[The earlier project audit](../paper2_parity_and_continuum/gauge_selection_audit.py) already exhibits a sedenion obstruction and tests derivations by floating-point singular values. Here the linear system is reduced over the rationals. Its 64 unknowns are the entries of D. For each ordered basis pair require $D(e_i e_j)=(D e_i)e_j+e_i(D e_j)$. Direct substitution checks the resulting nullspace vectors. Fix $i=e_1$ and $H=\mathrm{span}(1,e_1,e_2,e_3)$.

| Constraint on octonion derivations | Dimension |
|---|---:|
| Only the product rule | 14 |
| Also $D i=0$ | 8 |
| Also $D(H)\subseteq H$ | 4 |
| Instead fix H pointwise | 3 |

For the eight-dimensional solution the script checks skew symmetry, commutation with $J=L_i$, annihilation of $1,i$, and $\operatorname{tr}_{\mathbb R}(JD)=0$ on their orthogonal complement. Here $J^2=-I$ by the basis multiplication rule. Skew symmetry gives real trace zero, and the last trace gives zero imaginary part of complex trace. Restriction is faithful. Since traceless skew-Hermitian three-by-three matrices have real dimension eight, the resulting Lie algebra equals $\mathfrak{su}(3)$. The **group** identification uses the [stabilizer of a unit imaginary octonion in G₂](https://arxiv.org/pdf/1209.0161#page=4). Lie dimension alone would not establish it.

There is a specific reason for the drop to four. The chosen quaternion copy marks a complex line in $\mathbb C^3$. Its stabilizer inside $SU(3)$ is $S(U(1)\times U(2))$. Fixing that line pointwise leaves $SU(2)$. Thus requiring every older **embedded** carrier to remain distinguished can remove color generators. Paper 2 uses separately active spaces with a common complex direction. It does not require the color action to stabilize this embedded quaternion copy.

The conditional construction also needs the following choices.

- Use complex phase multiplication on the line and left unit-quaternion multiplication on a separate weak doublet with commuting right complex structure. Use octonion automorphisms fixing i on the color triplet.
- Require all three actions to be independently local and fully available. Exclude generators mixing the blocks. Specify matter representations and which central transformations count as identical.
- Unitarity alone allows arbitrary $U(n)$. A rotation mixing one weak and one color coordinate with entries $3/5,4/5$ in a real determinant-one plane lies inside $SU(5)$ and preserves norm. On imaginary octonions the sign change of $e_1,e_4$ alone lies in $SO(7)$ but fails to preserve $e_1 e_2=e_3$. Both are reversible alternatives under the weaker demand.

## 3. Complete one-family charge calculation

Use left-handed Weyl fields $Q,u^c,d^c,L,e^c$ and optionally $\nu^c$ of charges $q,u,d,\ell,e,r$. Set $r=0$ to omit the last field in these equations. Take $N\ge3$ colors, the first field in $(N,2)$, the two quark singlets in the antifundamental of color, L a colorless weak doublet, and the last fields singlets. For the conventional anomaly constraints compare [Lohitsiri and Tong](https://arxiv.org/abs/1907.00514) and [Witten on the doublet parity obstruction](https://doi.org/10.1016/0370-2693(82)90728-6). We explicitly impose the mixed gravitational equation.

The pure color cubic anomaly cancels by $2-1-1=0$. The weak fundamental has no perturbative cubic anomaly. The ordinary weak global check requires an even number of doublets, here $N+1$ per family. The mixed color, mixed weak, gravitational and cubic Abelian conditions respectively are
$$
2q+u+d=0,\quad Nq+\ell=0,\quad 2Nq+N(u+d)+2\ell+e+r=0,
$$
$$
2Nq^3+N(u^3+d^3)+2\ell^3+e^3+r^3=0 .
$$
Solve the linear equations by writing
$$
(u,d)=(-q-x,-q+x),\quad \ell=-Nq,\quad(e,r)=(Nq+y,Nq-y).
$$
The cubic becomes **$6Nq(y^2-x^2)=0$**. This is a classification over the rationals, with integral charges obtained after clearing denominators. The script checks the polynomial identity by interpolation on four distinct nodes per variable. Each individual degree is at most three, so these 256 evaluations suffice independently of the bounded search.

- **Five fields.** $y=Nq$. For $q\ne0$, $x=\pm Nq$. Taking $N=3$, $q=1/6$ yields $(1/6,-2/3,1/3,-1/2,1)$ up to quark-singlet interchange. For $q=0$ the entirely separate branch $(0,-x,x,0,0)$ survives. Thus unqualified uniqueness fails.
- **Six fields.** For $q\ne0$, swap quark labels if necessary and write $x=y=t$. At $N=3$ the solution is $2tY_{\rm SM}+(3q-t)(B-L)$ where $B-L=(1/3,-1/3,-1/3,-1,1,1)$. At $q=0$ the two opposing pairs $(-x,x)$ and $(y,-y)$ are independent. For example $(0,1,-1,0,2,-2)$ lies outside the aligned family. A neutral singlet sets $r=0$ and restores the five-field calculation.
- **Families.** For $N=3$ any positive number of identical copies passes these checks, including 1,3,4. Without per-family cancellation even the five-field ratio can fail. With $q=1$, $y=3$ and $x=1,1,5$ in three respective families the cubic residuals are $144,144,-288$. Each linear equation holds. Their sum vanishes. This example does not impose universal Yukawas or a specified central quotient. A spectrum plus its conjugate also passes by cancellation, so chirality is not selected. Odd $N=5$ passes the analogous one-family checks. For even N, an even number of copies can pass the weak parity test. These are anomaly controls, not complete phenomenological rivals.

## 4. Extra stress test on the faithful quotient

Normalize **integer** $q=1$, $N$ odd and $x=y=t\in\mathbb Z$ with one Higgs doublet of charge t. The sums $q+u+t$, $q+d-t$, $\ell+e-t$, $\ell+r+t$ vanish. Write a central transformation as $(\omega_N^a,(-1)^b,z)$. A kernel element must be central because the two non-Abelian fundamental actions on Q have scalar tensor product. Q forces $z=(\omega_N^a(-1)^b)^{-1}$. As N is odd, these give all $2N$-th roots exactly once. L is then unchanged. Invariance of the Higgs reduces to $z^{t-N}=1$ since $z^N=(-1)^b$. All other fields follow by the four Yukawa relations. Thus
$$
|\ker|=\gcd(2N,t-N).
$$
At $N=3$, both $t=3$ and $t=9$ have the **same** six-element kernel. The second charges $(1,-10,8,-3,12,-6)$ satisfy all equations but give a charged extra singlet. More generally every $t=3+6k$ retains the kernel. Specifying that kernel and allowing a single Higgs with charge determined by the Yukawas does not force neutrality. Fixing the Higgs charge independently in the same normalization would be a stronger premise. The conventional faithful image divides by the full common kernel. Lie algebra and local anomaly tests alone do not demand that global choice.

The sharp next test is which publicly required operations would distinguish separate weak and color spaces from a nested quaternion subspace, and which independently motivated charge measurement excludes the singlet branch. Neither the tensor product nor the anomaly equations supply these requirements.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_carrier_ladder.py
if ($LASTEXITCODE) { throw 'A13 carrier failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_charge_branches.py
if ($LASTEXITCODE) { throw 'A13 charges failed' }
~~~
