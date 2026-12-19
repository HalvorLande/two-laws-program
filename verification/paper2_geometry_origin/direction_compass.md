# A compass test using only probabilities

19 December 2026 · Wave 3 Target A · [Exact rational checks](verify_compass.py) · [One-bit assumptions](operational_bits.md)

**Result.** Suppose a single spatial direction sets each preparation and each binary detector, the joint probabilities are unchanged by rotating both, and the sign-sensitive part of the probability table has rank exactly three. Then the spatial dimension is three. This version needs no postulated map from spatial rotations to qubit rotations. For a qubit the rank upper bound is automatic given a fixed affine measurement model. A nonzero 3 by 3 minor supplies the remaining premise. A weaker requirement of transmitting distinct directions admits a planar compass.

This is a separate conditional argument inspired by [Müller and Masanes, *Three-dimensionality of space and the quantum bit*](https://arxiv.org/abs/1206.0630). Their framework studies minimal direction information and interacting systems. Here a rank assumption replaces the need to reconstruct the state space. The earlier [A7 result](operational_bits.md) establishes the ball dimension only in its specified family with its composition and interaction hypotheses.

## 1. An operational condition

Let $D\ge2$. Write $p(x,y)$ for the probability of a specified outcome, with preparation direction x and detector direction y on the spatial unit sphere. The choices are independently set. Assume
$$
p(Rx,Ry)=p(x,y)\qquad(R\in SO(D)).
$$
No unspecified transverse frame, hidden laboratory axis or additional shared orientation is allowed in these settings. Define the signed contrast
$$
K(x,y)=\tfrac12[p(x,y)-p(-x,y)-p(x,-y)+p(-x,-y)].
$$
This kernel is odd separately in x and y. Its rank means the supremum of the ranks of finite tables. For $p(x,y)=a_y+b(x)\cdot m_y$ in a fixed three-dimensional Bloch space, K factors through three coordinates via the differences $b(x)-b(-x)$ and $m_y-m_{-y}$. Hence rank at most three. A single nonzero third-order minor is a concrete signal that all three coordinates participate. This does not require certainty, pure states, faithful dynamics, a common angle calibration, or access to all pure Bloch states.

**Excluding D=2.** Let J be the physical quarter-turn. On the real span of functions $K(x,\cdot)$, replacing x by Jx acts linearly, since by covariance it is precomposition with $J^{-1}$ on the argument. Its square is minus the identity by oddness. In odd dimension its real determinant would have square −1. Rank three is impossible.

**Excluding every D≥4.** For $D\ge3$, two pairs with the same dot product are related by a proper rotation. If needed adjust the determinant in a spare orthogonal direction. Thus $K(x,y)=g(x\cdot y)$ with g odd. Pick any t with $g(t)\ne0$, and orthonormal directions $e_i$. For each i choose $j\ne i$ and average the two detector columns at
$$
y_i^\pm=t e_i\pm\sqrt{1-t^2}\,e_j .
$$
On preparation rows $e_\ell$ that average equals $g(t)\delta_{\ell i}$. Opposite arguments cancel on row j. The resulting matrix has rank D and column averaging cannot increase rank. This works even if $g(1)=0$. Four orthogonal directions already contradict the qubit bound.

**D=3 works.** The qubit rule $p=(1+x\cdot y)/2$ gives $K=x\cdot y$ and the identity matrix on the three axes. Any constant nonzero visibility up to one also works. No inference about a lattice growth exponent follows without a coupling to these directions.

### Finite precision

For the four-axis test, if the observed averaged diagonal magnitudes are at least v and off-diagonals at most ε, then $v>3\epsilon$ implies rank four. Apply a hypothetical null relation at a largest coefficient. This threshold is sharp for those entry bounds. Four mixed Bloch vectors at the even-sign corners $(\pm1,\pm1,\pm1)/2$ give diagonal $3/4$, off-diagonal $-1/4$ and rank three. These are a matrix control, not a covariant four-dimensional compass.

In a planar candidate, enlarge a 3 by 3 witness to a 6 by 6 table A by adjoining the quarter-turned settings on both sides. Write $J_6$ for the signed block swap with square $-I$. Exact covariance and oddness give $A=J_6 A J_6^T$. The average B of these two matrices commutes with $J_6$. Its singular values occur in pairs since each eigenspace of $B^TB$ carries a complex structure. If A has rank at most three, then
$$
\sigma_3(A)\le 2\|A-B\|_2=\|A-J_6 A J_6^T\|_2 .
$$
Indeed $\sigma_4(A)=0$, $\sigma_3(B)=\sigma_4(B)$, and the singular values shift by at most the operator-norm perturbation by min-max. This provides a covariance error test. Experimental estimates also require uncertainty bounds on entries and rank. A measured matrix with noise is generically full rank.

## 2. The rotation homomorphism version

Now assume a continuous homomorphism $\Phi:SO(D)\to SO(3)$ and a direction-only preparation $b(Rx)=\Phi(R)b(x)$. At a reference axis e, $b(e)$ must be fixed by the image of the entire stabilizer $SO(D-1)$. Conversely any such fixed vector defines a well-defined covariant orbit. This stabilizer condition is crucial in four dimensions.

- **D=2.** A nontrivial circle image fixes an axis. After a basis choice its angle is $m\theta$ for a nonzero integer m by periodicity. An equatorial orbit with $m=1$ encodes every planar direction injectively. A tilted latitude can even span all of $\mathbb R^3$ linearly. Its affine dimension and signed rank are at most two. Reaching the whole sphere is a stronger demand.
- **D=3.** A nonzero differential is an isomorphism by simplicity and dimension. The image is the whole connected rotation group and the discrete normal kernel is central, hence trivial in $SO(3)$. The identity is a witness. A reference vector on the stabilizer axis gives the usual compass up to basis and scale.
- **D=4.** Regard spatial vectors as quaternions. Unit pairs $(l,r)$ act by $x\mapsto lxr^{-1}$. The two commuting imaginary quaternion triples span the six-dimensional Lie algebra, so the connected image is all of $SO(4)$. The kernel is the simultaneous sign. The two triples are simple and commute. A nonzero Lie map to $\mathfrak{so}(3)$ maps one triple isomorphically onto the target and kills the other, whose image must commute with the entire target. Both projections descend via conjugation. The stabilizer of 1 contains all $(l,l)$, which project onto **all** Bloch rotations in either case. Only the zero Bloch vector is fixed. Thus for either nontrivial projection a direction alone yields the maximally mixed state, and a pure direction-only map is impossible. A trivial action permits a constant state.
- **D≥5.** The algebra is simple by the elementary argument below. Its dimension exceeds three. The differential and hence the homomorphism on this connected group are trivial. This statement covers a closed, single Bloch ball with the specified action.

**Why the Hopf map fails here.** $h(x)=x i x^{-1}$ on unit quaternions is equivariant under left multiplication with Bloch conjugation. It identifies right phases commuting with i, including 1 and $(3+4i)/5$. But right multiplication by $j^{-1}$ sends $h(1)=i$ to $-i$ even though the left projection of that rotation is trivial. It is not an equivariant map for the full spatial rotation group. A frame with a second axis, a preferred complex structure or a smaller physical group changes the problem.

**Simple algebra without a classification table.** In $\mathfrak{so}(D)$ put $J_{ij}=E_{ij}-E_{ji}$. An ideal is invariant under conjugation by plane rotations by exponentiating the adjoint, hence by every determinant-one diagonal sign matrix. A plane has sign character $s_i s_j$. Two characters agree only when the pairs coincide or their symmetric difference is the entire index set. Otherwise flipping one index inside the difference and one outside separates them. For D=3 and D≥5 distinct pairs are separated. Averaging the conjugates of a nonzero ideal element weighted by one of its nonzero plane characters isolates that plane. Then $[J_{ij},J_{jk}]=J_{ik}$ and further brackets generate all planes. In D=4 complementary pairs have equal characters as expected. The standard continuous Lie group argument here only needs that one-parameter rotations map to one-parameter rotations, with the product and commutator limits giving linearity and bracket preservation. Plane rotations generate the group.

## 3. Countermodels and scope

1. **Scalar register.** Take $\Phi=1$ with arbitrary internal gates selected independently of direction. A constant preparation gives zero contrast. Internal qubit kinematics alone imposes no spatial dimension.
2. **Broken covariance.** In a fixed planar laboratory use $b(\theta)=(\cos\theta,\sin\theta,\cos3\theta)/2$ for preparation and measurement vector in $p=(1+b(x)\cdot b(y))/2$. This is inside the ball and has signed rank three. Even $p(x,x)$ changes under rotation. The rational checker exhibits a nonzero minor.
3. **Composite system.** For any D choose $2^k\ge D+1$. Embed $\mathrm{diag}(1,R,I)$ in $SU(2^k)$ and prepare $(|0\rangle+\sum_i x_i|i\rangle)/\sqrt2$. The reference amplitude distinguishes antipodes. Testing the corresponding projector for y gives $p=(1+x\cdot y)^2/4$, hence $K=x\cdot y$ of rank D. This requires collective access. A tensor product on which each individual qubit transforms trivially still transforms trivially under that product action.
4. **One-bit capacity alone.** A D-dimensional generalized ball can carry $p=(1+x\cdot y)/2$ in any D with binary capacity. Restricting the family and interaction law, or testing rank independently, is essential.

**Audit.** [The standard-library checker](verify_compass.py) evaluates exact coordinate brackets, sign-character orthogonality and composite ranks through D=8, both commuting quaternion triples, a failed right action, latitude and scalar controls, a noncovariant minor and the four-axis bound. The arguments for arbitrary D are analytic. This is a conditional physical identification. It leaves open why nature supplies a single direction-only carrier and three independently visible signed contrasts.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_compass.py
if ($LASTEXITCODE) { throw 'A17 compass failed' }
~~~
