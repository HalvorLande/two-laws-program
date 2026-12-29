# From a replay restriction to a measurement claim

## Project scope

Source snapshot cfa8b03420720d1719abdcfd8ffcf22944abcdbd on origin/main, also remote main when checked. Relevant sources are LawZeroReplay.md under proofs/agda/Wall1, sections 3–5 of [routing.md](https://github.com/HalvorLande/two-laws-program/blob/cfa8b03/verification/paper2_geometry_origin/routing.md), sections 4–5 of order_replay.md, section 4 of record_scale.md, and [Paper 2](https://github.com/HalvorLande/two-laws-program/blob/cfa8b03/papers/paper_2_the_great_occlusion.tex) lines 257–269 and 310–328. The previously established chart is an induced graph, which is a statement about adjacent vertices. This note tests the stronger all-pairs measurement claim one might infer.

1. Law 0 does not itself deliver every event. A robust replay obligation with only a batch tally can force commutation when local evidence fails to distinguish orders. The separately priced right to store order information can instead tolerate noncommutation. The new capacity results and the priced replay model attach different units to different resources.
2. Commuting total reversible calls on a connected graph produce an orbit of a free abelian group. Fixing a base site identifies that orbit with integer vectors modulo the stabilizer. An inherited full-cycle successor gives uniform cyclic shifts since commuting with the successor forces F(x+1)=F(x)+1. Reversibility and equal forward/backward time give the quotient Manhattan metric. Without a full-cycle generator the quotient need not be cyclic. Without transitivity separate orbits may differ.
3. Commutation places no growing lower bound on the shortest relation. The pair 1,2 has relation (−2,1) of length three at every n≥5. It creates triangles and diameter of order n. The project's separate worst-delay comparison over all new shifts and retained ties yields diameter D of order n^(1/k) for fixed k and sufficiently large n. The existing slice bound s ≥ n/V_{k−1}(D) then guarantees s at least a constant times D. Consequently the smaller all-pairs window below still grows as a fixed fraction of D.
4. Even an exact hop chart does not supply a rotationally invariant physical metric. Paper 2 explicitly treats the static direct-ray experiments separately and locates the three-dimensional argument in Physics I. The result below tests a proposed identification between the two sections, without disputing a derivation based on other assumptions.

## Three radii and one sharp error formula (written proof)

Let π map integer vectors to the sites and Λ be its kernel. Let s be the shortest nonzero ℓ₁ norm in Λ. Consider the canonical chart restricted to the closed integer ℓ₁ ball of radius r. Assume s≥2. Every vector z of length ≤2r occurs as x−y with x,y in the ball by splitting signed unit steps. The product grid has a shortest route through the ball between those points, by executing all decreases in absolute coordinate value before all increases. In the full network the length is

    d(πx,πy) = min over λ in Λ of ‖z−λ‖₁.

If 2r≥s, a shortest relation gives a collision. Otherwise all sites are distinct. An unexpected edge requires a nonzero relation of length ≤2r+1. At equality, deleting one step from a shortest relation supplies the extra edge. This proves the vertex and induced thresholds.

For t=‖z‖₁ ≤ s every nonzero translate has norm at least s−t. Following the first t steps of a shortest relation attains this lower bound for one such translate. The largest loss at fixed t is therefore max(0,2t−s). Setting t=2r gives max(0,4r−s) for 2r ≤ s. Beyond this range a collision already destroys isometry. Equality 4r=s allows routes of tied length. The chart still preserves distances. No uniqueness of shortest paths is claimed.

At n=1,009 and shifts 1,320, a shortest relation is (−3,41). The coordinates (−1,20) and (2,−19) name sites 345 and 985. They are 21 from the origin. Their difference has norm 42, while two 320-steps connect their images. At n=1,228 the four winners 108,392,394,426 give s=46,49,48,49 respectively. Thus even ties in lifetime worst delay need not agree on the ambient radius.

## Four reports that reject the wrong metric

Within an exact ambient chart take 0, h e₁, h(e₁+e₂), h e₂, with 2h ≤ floor(s/4). The sides cost h and diagonals 2h. The Euclidean four-point sum of squared sides minus squared diagonals would be −4h². It must be nonnegative in every Euclidean space by the identity in Paper 2. The gap is (2−√2)h, linear in scale. For equal nonnegative delay allowances η in both hypotheses, the two record sets overlap exactly when

    η ≥ (2−√2)h/(1+√2) = (3√2−4)h.

Indeed any matching Euclidean candidate has sides ≤h+η and diagonals ≥2h−η, so its four-point identity forces this threshold. At equality take a Euclidean square of side h+η and common reported sides h+η and diagonals 2h. The same reports work for larger allowances. For h=5 the threshold is about 1.213 hops. The zero-delay records are *not* evidence for a sphere. They can arise from uniform axis-by-axis routing on a commuting graph.

More generally, when the exact chart radius is at least k, it contains a Hamming k-cube. Its least possible multiplicative distortion in a Euclidean embedding is √k, the classical Enflo bound (see [Naor, MAT529, Theorem 3.4.3](https://web.math.princeton.edu/~naor/mat529.pdf)). To see the lower bound, sum squared antipodal distances over the cube. This is at most the sum over all vertices and all directions of squared edge distances. Expanding each coordinate in the orthogonal sign characters gives weight 4 on odd subsets and 0 on even subsets on the left, versus 4 times subset size on the right. Normalize the largest edge to one. Some antipodal pair of graph distance k then has Euclidean distance ≤√k. The natural inclusion attains distortion √k on the whole exact chart by norm comparison. This is an application of known mathematics.

## A pricing correction separate from the chart result

Let h be the number of isolated replay holders among n=1,228 and c the common positive integer call charge. Use order_replay.md's published diameter gains and the project’s conservative equal price for one new reversible call. The commuting score is 589/c. The best one-bit score is 596/(c+h/n). Strict commuting victory requires h/n > 7c/589. The project's remaining bounds 601/(c+4h/n) and 608/(c+9h/n) are lower at this threshold, and bundles cannot compete. The smallest integral h is floor(7cn/589)+1. At c=84 with h=307 the one-bit rival wins, although all holders at c=84 restore the commuting win. This uses the published rival search as input.

Suggested replacement for the finite-size clause at Paper 2 line 323:

> With all 1,228 stations holding replay rights, commuting wins for every positive integer c through 84. At c=21 it suffices for 307 stations to hold the right, and at c=11 it suffices for 161. The resulting neighborhoods are lattice graphs with distances measured in routing hops.

The latest abstract at line 99 also uses “whenever every station holds late-replay rights” while the body allows a fourth-step rival. Restrict the claim to the priced 1,228-site comparison and the asymptotic fixed-stage result.
