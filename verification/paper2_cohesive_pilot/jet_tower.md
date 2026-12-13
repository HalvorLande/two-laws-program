# What a guarded tower adds to a smooth space

**Result.** A tower over the Cahiers topos supports guarded recursion. Taking the stages to be curve jets gives a concrete example. Two maps from a jet to a delayed tangent object then appear. One discards the unknown coefficient and licenses recursion. The other carries the derivative and can reveal the very coefficient being solved for. They already disagree at first order.

The historical inputs are *The Answer Is Two*, short draft, lines 1056–1083, the working note *The Dynamical Cohesive Topos* (5 July 2026, §§2, 4–5), and the corresponding audit, item E2. The working note explicitly drops self-composition in its guarded fragment. We check that fragment here, without assuming its other exchange laws. The proofs below are mathematical arguments. The [Python check](check_jet_tower.py) tests their finite examples.

## A pointed infinitesimal cannot by itself justify recursion

Work in a nondegenerate topos, with initial object $0$ and terminal object $1$. Write $T X=X^D$ and choose a point $0_D:1\to D$. Evaluation there gives $T X\to X$. If $N X\simeq T X$ and every $f:N X\to X$ yields a fixed point, applying the rule to the resulting $N0\to0$ produces $1\to0$. The contradiction uses only point evaluation and existence of the output. Nilpotence plays no role.

A stronger restriction survives the move away from $T$. **If $N$ preserves binary products and supports this rule, a single map $N^2 0\to N0$ forces $N A\simeq1$ for every $A$.** Applying the rule at $N0$ gives a point $p:1\to N0$. Because $0\times A\to0$ is an isomorphism, so is the projection $N0\times N A\to N0$. Pull it back along $p$. Thus a nontrivial product-preserving guard cannot also have the historical multiplication $N^2 A\to N A$ on all objects. No associativity or unit equations for multiplication are needed.

## The shift supplies a well-founded order

Let $\mathcal C$ be the ordinary Cahiers sheaf topos, with smooth line $R$ and $D$ the formal locus of the dual numbers. The construction of $T$ and of the formal test spaces follows [Benini and Schenkel, §2](https://arxiv.org/pdf/1602.00708#page=4). Take towers $X_0\leftarrow X_1\leftarrow\cdots$ in $\mathcal C$, writing $r^X_n:X_{n+1}\to X_n$. Put

$$
(\triangleright X)_0=1,\qquad
(\triangleright X)_{n+1}=X_n,\qquad
N X=\triangleright(TX).
$$

Here $T$ acts pointwise, equivalently by exponentiation with the constant tower $D$. At stage $n$, a map into this exponential is determined by its component at $n$ and restriction to earlier stages. The first restriction of $N X$ is unique, and each subsequent restriction applies $T$ to the corresponding restriction of $X$. The map $\nu:X\to N X$ is unique at zero and at $n+1$ sends $x$ to the constant infinitesimal curve at $r^X_n x$.

For any tower arrow $f:B\times N A\to A$, the unique $h:B\to A$ with $h=f\langle\mathrm{id},\nu h\rangle$ is given, in generalized elements, by

$$
 h_0(b)=f_0(b,*),\qquad
 h_{n+1}(b)=f_{n+1}\big(b,\mathrm{const}(h_n(r^B_n b))\big).
$$

Restriction commutes with $f$ and with constant curves. Restricting the right side once therefore gives $h_n(r^B_n b)$ by induction, starting with the unique restriction to $1$. The same recursion forces each component of any solution. The construction commutes with substitution in $B$. Taking $B=A^{N A}$ and evaluation gives the internal fixed-point operator. This is the parameterized shift argument of [Birkedal et al., Theorem 2.4](https://arxiv.org/pdf/1208.3596#page=7), applied to $f$ precomposed with the constant-curve inclusion.

In particular, **the fixed point samples only the zero-slope part of the tangent input**. Taking $D=1$ leaves the recursive argument intact. At the empty tower, $N0$ starts $1\leftarrow0$, while $N^2 0$ starts $1\leftarrow1$. Multiplication already fails at stage one.

## Curve jets give the stages a geometric meaning

Choose $D_n$ to be the formal locus of $\mathbb R[t]/(t^{n+1})$. Thus $D_0=1$ and $D_1=D$. For a smooth space $M$, the tower $J_n M=M^{D_n}$ restricts along $D_n\hookrightarrow D_{n+1}$. For $M=R$, a generalized element is a polynomial through degree $n$, with coefficients in the ring of the test stage. This follows by adjoining $t$ to that ring and reducing modulo $t^{n+1}$. Restrictions discard the highest coefficient. Other towers need not have this interpretation.

Addition $D_n\times D\to D_{n+1}$ is defined because $(t+\epsilon)^{n+2}=0$ when $t^{n+1}=\epsilon^2=0$. Precomposition gives a second tower map $c:J M\to N(J M)$. On the line, writing $p$ for a polynomial through degree $n+1$,

$$
 \nu_{n+1}(p)=p(t)\bmod t^{n+1},\qquad
 c_{n+1}(p)=p(t)+\epsilon p'(t)\bmod t^{n+1}.
$$

The target consists of pairs $a(t)+\epsilon b(t)$, both polynomials through degree $n$. Both formulas commute with dropping the highest coefficient and restricting the target accordingly. At order two the image of $c_2$ is precisely

$$
 p_0+p_1t+p_2t^2\longmapsto (p_0,p_1,p_1,2p_2).
$$

For example $(2,3,3,10)$ is attained and $(2,3,4,10)$ is not. The two independent linear directions of $T^2R$ give four real coordinates, while $J_2R$ has three. Their smooth dimensions differ, so they cannot be isomorphic as Cahiers objects. In general $T^k R$ has $2^k$ square-free coefficients and $J_kR$ has $k+1$. The order filtration is extra structure.

## Derivative feedback can destroy the fixed point

Take $A=J R$. Set $f_0(*)=0$. For positive stages use the tower arrow

$$
 f_{n+1}(a+\epsilon b)=\int_0^t (1+b(s))\,ds.
$$

This is formal integration with zero constant term. Dividing the coefficient of $s^i$ by $i+1$ after shifting it up one degree makes the restriction squares commute. The ordinary guarded equation $p=f(\nu p)$ has solution $p=t$. In contrast, $p=f(c p)$ would imply $p=t+p-p(0)$ at every positive order. At first order it already requires $p_1=1+p_1$. **The geometric translation therefore cannot replace the guarded unit in a general fixed-point rule.** The example tests this substitution on one tower, without postulating a natural translation on arbitrary towers.

There is a constructive use for the filtration. Supply the initial condition and equation $x(0)=1$, $x'=x$. Put $g_0(*)=1$ and $g_{n+1}(a+\epsilon b)=1+\int_0^t a(s)\,ds$. Then $x=g(\nu x)$ gives $x_j=x_{j-1}/j$ for $j\ge1$. The check reaches $x_{12}=1/479001600$ by exact rational arithmetic. The integration rule and differential equation are supplied. An arbitrary compatible tower need not determine a unique smooth trajectory. For example, zero and the smooth function $e^{-1/t^2}$ extended by zero at the origin have identical jets there. Each derivative away from zero is the exponential times a polynomial in $1/t$, tending to zero at the origin.

## Which operations can an observer use?

With $\flat=\mathrm{Disc}\,\Gamma$ in $\mathcal C$, $\flat(TR)$ retains discrete labels for both position and velocity. But $T(\flat R)\simeq\flat R$ because a map from the infinitesimal locus to a discrete object is constant in that direction. The exchange induced by evaluation at zero forgets velocity. Also, $\flat R$ has all real points as labels. A finite observer needs a further encoding, such as the one tested in [the record experiment](verify_records.py).

The [Paper 1 contract](../../proofs/agda/Wall1/FixedJet.agda#L13) requires the unit at $F A$ to be an equivalence. With the constant-curve unit, $T R\to T^2R$ adds zero outer slope and misses nonconstant tangents. The guarded $\nu_{N0}$ also fails at stage one. Neither construction supplies the idempotent operation required there. The question of transport over a fixed idempotent jet remains separate.

**Optional check on exchange.** Take $\sharp=\mathrm{codisc}\,\Gamma$ levelwise and $\Diamond A$ an initial algebra of $Y\mapsto A+N Y$ in the tower. If $\sharp\Diamond A\to\Diamond\sharp A$ must commute with the unit of $\sharp$, it fails at $A=1$, stage zero. There $\Diamond1$ has precisely the two discrete tags of $1+1$. Commutation would retract their codiscrete reflection. Any two points of a codiscrete sheaf are joined by a map from $R$ since any set function on points lifts by adjunction. Every map from $R$ to two discrete tags is constant. A bare natural map without this compatibility can instead return the always-waiting fixed point of the second constructor, losing both tags. This checks only these specified meanings of exchange.

## Reproduction

Run `python verification/paper2_cohesive_pilot/check_jet_tower.py` from the repository root. The script checks the order-two example, restriction squares on monomial bases, the incompatible feedback coefficient and the positive recursion through order 12. The arguments above establish the general statements. The model assumes a smooth site and a tower index. It provides neither a univalent universe nor a derivation of a spacetime signature or a time scale.
