# A finite rotation orbit can beat the icosahedron

19 December 2026 · A14.2 · [Outward-rounded verification](verify_rotation_floor.py)

Let $G\le SO(3)$ act on unit directions. For a single orbit define the worst angular error
$$
R(Gx)=\sup_{y\in S^2}\inf_{g\in G}\arccos(y\cdot gx).
$$
This measures directions. Covering all rigid frames in a metric on $SO(3)$ is a different problem.

| Single-orbit question | Answer in degrees |
|---|---:|
| Six centered toy directions | 54.73561 |
| Icosahedral vertices or their dual 20 face normals | 37.37737 |
| **Best finite orbit with antipodes** | **19.34826 to 19.34827**, attained |
| **Best finite orbit without requiring antipodes** | **18.71254 to 18.71871**, bounds only |
| Any subgroup preserving an unoriented axis | At least 45 |

Thus 37.38° is **not** the finite-group threshold. Even with antipodes a finite transitive orbit beats it by over 18°. More than 60 directions in one irreducible orbit, or a covering radius below 18.71254° in any one orbit, forces dense rotations. Requiring all antipodes raises the latter threshold to the exact value in §3.

## 1. Scope of the group argument

Use the [classification of closed subgroups of SO(3), Olive, §3](https://msp.org/memocs/2019/7-3/memocs-v7-n3-p01-p.pdf#page=7) or the [finite subgroup proof by Bui](https://math.uchicago.edu/~may/REU2020/REUPapers/Bui%2CAn.pdf). The finite irreducible cases are tetrahedral, octahedral and icosahedral with orders 12, 24 and 60. Irreducibility excludes preservation of a **line as a set**. Merely lacking a common nonzero fixed vector does not exclude the rotational dihedral groups. For any line-preserving group an orbit lies on one or two latitudes. At polar angle $\theta$ of the nearer latitude, pole and equator test points require radius at least $\max(\theta,\pi/2-\theta)$.

Here is a direct closure argument. An infinite subgroup of the compact rotation group has nonidentity rotations approaching the identity by taking differences along a convergent subsequence. Pass to convergent axes. Powers with exponents chosen to approximate any given angle give the full circle about the limiting axis in the closure. If the line is not invariant, conjugation gives a second, nonparallel circle. Their infinitesimal generators and their bracket span the three rotation directions. Equivalently rotate the second axis a quarter turn about the first to get three independent generators. The product of the three one-parameter maps has invertible derivative at zero, so the closure is open and hence all of connected $SO(3)$.

In two dimensions an n-gon has cyclic rotations of order n inside $SO(2)$, and a full dihedral group of order $2n$ inside $O(2)$. The radius $\pi/n$ tends to zero even along nested finite cyclic groups. In three dimensions, arbitrarily many separate orbits can also refine the sphere while keeping one finite group. Take any finite fine net and close it under that group. Counting labels, pooling different orbits or using approximate group laws does not prove the single-orbit claim. Allowing orientation reversal changes the finite irreducible order ceiling to 120.

For the toy bit, [the four ontic labels and six pair states](https://arxiv.org/pdf/0707.0074#page=4) give centered directions proportional to permutations of $(1,1,-1,-1)$ in the zero-sum subspace. They are three orthogonal antipodal pairs. The worst nearest dot product is $1/\sqrt3$ by the maximum-coordinate bound. The permutation action has determinant equal to permutation sign on this subspace. Only 12 of the 24 toy operations are proper rotations in this realization. The proper octahedral group is abstractly isomorphic to $S_4$ but is a different action.

## 2. Geometric lower bound for every finite orbit

For the octahedral group use a coordinate axis and a body diagonal. Every pair of points from these respective test sets has distance at least $\arccos(1/\sqrt3)$. If an orbit covers both within R, rotate their respective approximants back to the same seed. The transformed test points are still in their sets, giving $2R\ge54.7356^\circ$. The tetrahedral group is a subgroup after changing coordinates, so the same bound holds.

For the icosahedral group, subdivide every spherical face into six **flags**, each with corners A at a vertex, B at the face center and C at an incident edge midpoint, all normalized. There are 120 congruent triangles. Their side reflections are symmetries. The 60 rotations act transitively on the 60 flags of a given orientation. The full reflection group includes inversion. Write $U=[A\ B\ C]$ and $G_0=U^TU$. The right angle at C gives
$$
p=A\cdot C=\sqrt{(1+1/\sqrt5)/2},\quad
r=A\cdot B=\sqrt{(5+2\sqrt5)/15},\quad q=B\cdot C=r/p.
$$
Indeed adjacent vertices have dot product $1/\sqrt5$ from the usual cyclic permutations of $(0,\pm1,\pm(1+\sqrt5)/2)$ after normalization. Normalize the sum of two or three adjacent vertices for C or B.

Move the seed x into the standard flag by a symmetry, allowing a reflection which conjugates the rotation group to itself. The closest vertex, face center and edge center to x are A, B and C, respectively, with possible ties. To see this, reflect a competing corner across any violated wall. Its dot product with x cannot decrease. For an interior auxiliary point the dot product increases strictly, ensuring termination on the finite set. Each corner type has just one representative in the closed flag. All three types are individually transitive under rotations. In particular the orbit's nearest dot products at A, B, C are exactly the three components of $U^Tx$.

Put $v=G_0^{-1}\mathbf1$, whose entries are positive by the checked intervals. Then
$$
\min_i(U^Tx)_i\le\frac{x\cdot Uv}{\mathbf1^Tv}
\le c_0=(\mathbf1^TG_0^{-1}\mathbf1)^{-1/2}.
$$
Hence the universal lower bound $\arccos c_0=18.71255\ldots^\circ$. The vertex orbit alone has radius $\arccos r$ since in the flag the farthest point from A is B. This follows for the whole triangle from normalizing nonnegative sums of its corners. The same reasoning with A and B exchanged gives the dual orbit radius.

## 3. Sharp optimum with antipodes

If a rotation takes x to $-x$, it is a half-turn about an axis normal to x. Composing with inversion gives a mirror fixing x. Conversely a point on any mirror has its antipode in the rotation orbit. The mirrors are precisely the flag walls and their translates. Indeed the interiors are fundamental regions of the reflection group, with trivial stabilizers. Thus a seed with antipodes can be taken on a wall. On AC it is at least $\arccos q$ away from B, and on BC at least $\arccos p$ away from A, by the right angle at C.

On AB let the angular parameter from A be $\theta$, and put $k=(q-pr)/\sqrt{1-r^2}$. The three dots are
$$
\cos\theta,\qquad r\cos\theta+\sqrt{1-r^2}\sin\theta,\qquad
p\cos\theta+k\sin\theta.
$$
The first and third cross at
$$
\boxed{\theta_*=\arctan((1-p)/k)=19.348266\ldots^\circ.}
$$
The third increases up to that crossing, the first decreases afterwards, and the second is strictly higher at the crossing. The script verifies these signs as well as the two other wall bounds. The orbit reaches the bound globally. Each flag contains the corresponding image on its AB wall, since a reflection fixing the seed converts any orientation-reversing map to a rotation on that point. The cap containing all three corners contains the normalized positive cone they span. The seed is interior to the wall so its rotation orbit has 60 members. This proves optimality for antipodal single orbits among all finite rotation groups.

## 4. A closer non-antipodal example

Choose $w=(1,1,1+1/1500)^T$, $v=G_0^{-1}w$, $c=(w^Tv)^{-1/2}$ and $x=cUv$. All components of v are positive. This interior seed gives 60 directions. Its own orientation of flags is covered to nearest dot at least c by the corner argument. The other orientation needs a check because only rotations are allowed.

In a flag of the other orientation the three neighboring flags supply the reflections of the standard seed across each side, in the local coordinates of that flag. For a point $y=U\lambda/\|U\lambda\|$, $\lambda\ge0$, the best of these three dots equals
$$
c\frac{w^T\lambda-\min_i d_i\lambda_i}{\|U\lambda\|},
\qquad d_i=\frac{2v_i}{(G_0^{-1})_{ii}} .
$$
Indeed the side normals are proportional to the dual basis $U G_0^{-1} e_i$. On the region where index i gives the minimum, the numerator is linear. Its cone is generated by the other two coordinate rays and $z=(1/d_i)_i$. Subtract $\min_i(d_i\lambda_i)\,z$ to see this directly. The triangle inequality therefore reduces the lower bound c to checking those rays. The coordinate rays pass since $w_j\ge1$. The remaining inequality is
$$
w^Tz-1 \ge \sqrt{z^TG_0z}.
$$
The script certifies it strictly, so every flag is covered. A is a witness for equality by §2. This gives $\arccos c=18.71870\ldots^\circ$. The gap from the lower bound is under $0.0062^\circ$. **No claim of optimality for this non-antipodal example.**

## 5. What density buys a finite observer

Take rotations about x and z with cosine $3/5$ and sine $4/5$, and their inverses. Every finite word is rational. The angle has infinite order since a finite-order eigenvalue and its inverse would sum to the rational algebraic integer $6/5$, impossible. Both axes yield full circles in the closure. The group is countable and dense. It omits a 45° rotation about z. The latter is available with a T gate on the Bloch sphere. Clifford+T is another countable example, **not a rational-matrix example**. H swaps x and z while reversing y, so conjugating T gives the x-axis 45° rotation. No common line exists, and the irreducible finite groups have no element of order eight. Thus these gates also generate dense rotations.

- For any fixed finite test using continuous outcome probabilities, dense gates approximate its whole outcome law arbitrarily well. On a finite adaptive tree approximate every conditional probability vector to total variation $\epsilon/m$ for depth m, uniformly over the finitely many branches. Coupling or telescoping then costs at most $\epsilon$ at the leaves. This is approximation, not equal exact probabilities. A discontinuous exact membership oracle is an extra measurement assumption.
- Cost matters. At word budget L there are at most $1+4\sum_{j=0}^{L-1}3^j$ reduced words for the four rational letters. To cover $S^2$ to angular error $\epsilon$ needs at least $2/(1-\cos\epsilon)$ points by cap area. A fixed budget cannot meet arbitrarily small tolerances. The script finds 81 directions already at depth four. This finite list is not a group.
- Orbit closure gives $S^2$. To infer the **closed ball** also require a closed convex state space in these coordinates, containing the orbit and bounded by the unit ball. Even a real convex hull of a countable dense sphere subset omits every missing extreme point. Closure of available transformations is another premise. The argument gives no physical time-continuous interpolation, complex composition rule, exact tomography or smooth clock gradient from the two laws.

The script uses rational intervals with outward rounding, integer square-root enclosures, alternating-series bounds for Machin's formula for pi and cosine, and exact integer gates. The orbit geometry is analytic. The numerical brackets are interval certificates, not sampled meshes.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_rotation_floor.py
if ($LASTEXITCODE) { throw 'A14 rotation proof failed' }
~~~
