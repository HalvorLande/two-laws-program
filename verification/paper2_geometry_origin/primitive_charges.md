# How far does the minimum charge argument travel?

19 December 2026 · A14.1 · [Exact controls](verify_primitive_charges.py) · [Field conventions and anomaly equations](carrier_ladder.md)

## Single and doubled color carriers

The B13 script uses a numerical singular-value threshold for its nullspaces. The two dimensions are correct. Using the earlier exact octonion derivations, the new script solves $XD=DX$ over the rationals for the entire color basis with and without $X^T=-X$. The constraints have rational entries, so their ranks are unchanged over the reals. It also checks the off-block entries, commutators on the color block and all 24 mixed brackets on the doubled carrier exactly.

The real color representation on a single octonion splits as two trivial real lines and the realification of the complex fundamental. On the latter, commuting with the complex scalar center element $e^{2\pi i/3}I$ forces complex linearity. Commutation with the diagonal torus then forces diagonal matrices, and the cyclic permutation forces equal diagonal entries. There are no mixed intertwiners since the center has no fixed vectors on this block. Thus the real linear commutant is $M_2(\mathbb R)\oplus\mathbb C$. The skew part is $\mathfrak{so}(2)\oplus\mathfrak{u}(1)$. Even on the trivial plane there is no nonzero compact $\mathfrak{su}(2)$ action. An invariant positive form would make it a subalgebra of $\mathfrak{so}(2)$ after change of basis.

On two copies the skew commutant is $\mathfrak{so}(4)\oplus\mathfrak u(2)$ of dimension ten by the same argument. A diagonal weak action on both multiplicity spaces is possible. It is an additional choice. The quark doublet alone needs 12 real dimensions. The two specified chiral doublets together need 16. No uniqueness of an octonionic realization follows. The Agda proof checks the arithmetic given the representations.

## Variable color count and primitive integer charges

Assume one family including the extra singlet, odd $N\ge3$ colors (ordinary weak doublet parity), a single Higgs of charge t and all four Yukawa sums zero. In left-handed notation the charges are
$$
(q,-q-t,-q+t,-Nq,Nq+t,Nq-t),\qquad q\ge0,\quad \gcd(q,t)=1 .
$$
The gcd condition is precisely primitive integer normalization in this family. The [anomaly calculation](carrier_ladder.md) gives zero. Counting fermions with their dimensions gives
$$
S_2=2(N+1)(2Nq^2+t^2).
$$

Write the color and weak central phases as a and b and the Abelian phase as z. The Higgs fixes $b=z^{-t}$ and Q fixes $a=z^{t-q}$. The complete kernel conditions are $z^{2t}=z^{Nq+t}=1$. They imply $a^N=1$ since $N(t-q)=(N+1)t-(Nq+t)$ with N odd. The remaining singlet conditions follow directly. Thus the kernel is cyclic of order
$$
K=\gcd(2t,Nq-t).
$$
This also handles $q=0$ and $t=0$ separately. For $K=6$, t is a multiple of three and has the parity of q. Primitivity forces both odd, $3\nmid q$, $3\mid N$, $q\ge1$ and $|t|\ge3$. The score increases strictly with each of these positive magnitudes. Therefore **120 is the exact minimum**, attained only at $(N,q,|t|)=(3,1,3)$. For larger N the first possible value is 9, giving **540** at $(9,1,3)$, which really has $K=6$. For N=3, the next $|t|$ is 9 with score 696, or q is at least 5 giving at least 1272. Thus 696 is a fixed-color rival floor, not the global runner-up. Adding $2t^2$ for the Higgs preserves the minimum.

**What keeps the winner in place?**

- At $q=0$ primitivity forces $|t|=1$, giving $K=1$ and score 8 for three colors. Even with positive q, dropping the kernel test permits $(3,1,0)$ with score 48 and $K=3$, or $(3,1,1)$ with score 56 and $K=2$ if a charged Higgs is required. These are algebraic controls only.
- Even without matched Yukawas the minimum survives for the same fermion list normalized primitively **on the fermions**, odd N, and fermion kernel of order six. At $q\ne0$ the cubic gives $x=\pm y$, equivalent by exchanging singlets to the same charge table. L and the two lepton singlets imply $b=z^{Nq}=z^{-t}$ and $z^{2t}=1$ without using the Higgs. At $q=0$ the general opposite pairs $\pm x,\pm y$ have trivial kernel because Q and L fix both non-Abelian phases and $\gcd(x,y)=1$.
- The objective is normalization-sensitive. Holding the Higgs hypercharge at $1/2$ instead gives $S_2/(4t^2)$. Then $696/324<120/36$ and the preferred rival reverses. A physical comparison requires fixing the Abelian generator and coupling, or a reason to price primitive lattice labels. Minimizing a bare sum of squares is extra input.
- A bare Majorana term for *one* of the two individual singlets requires that singlet to have zero Abelian charge, hence is equivalent to an unnamed neutral singlet here. For $N=3,q=1$ both the trace target and the burden criterion single out the same score. These are different motivations, not three logically independent observations. No unified representation or Majorana mass is proved by arithmetic.

The script separately enumerates 2,592 signed kernel cases and checks exact rational ranks and brackets. The unrestricted minimum and second-place statements use the inequalities above.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_primitive_charges.py
if ($LASTEXITCODE) { throw 'A14 charge audit failed' }
~~~
