# How many bits must survive between calibration and observation?

A light signal can calibrate a clock without giving its owner a permanent copy of its arrival time. The answer depends on which records survive. We can show this exactly in two dimensions, then prove a dimension-dependent lower bound for nearby inertial frames.

| What the laboratories retain | Consequence for fresh events |
|---|---|
| Two central clocks and all scalar light timings in \(3+1\) | A rotation about the baseline can remain invisible forever. |
| A \(K\)-bit archive of an unknown \(p\)-parameter relative frame | Even exact event coordinates leave worst-case ambiguity at least \(c\,2^{-K/p}\) in the local experiment below. |
| Two static clocks in \(1+1\), with offset and distance unknown | The optimal calibration cost has a closed form for a square alphabet. |
| Exact pulse readings retained until the event, free of charge | In the same static experiment, one can subtract each reading locally before writing any bits. |

The calibration cost here is a **worst-case digital storage** cost. We specify what crosses the boundary between the calibration stage and the fresh-event stage. Energy, flight time and the cost of constructing instruments are separate. The proof uses the local event model in [the finite-record analysis](../paper2_cohesive_pilot/records.md).

## Which information has to be paid for?

Use units with light speed one. Each laboratory has a local inertial convention and a clock. Their relative transformation is unknown. For analysis only, write \(G_\theta X\) for the coordinates in B of an event reported locally as \(X\) at A. B reports its event as \(Y\). No such transformation is given to a reader. The task asks which of chronological future, chronological past or spacelike separation describes \(Y\) relative to \(G_\theta X\). *Unknown* abstains. A false assertion must have probability zero at each allowed frame. A null or coincident pair admits no strict answer.

1. Before the events arrive, the joint archive \(J\) has at most \(M=2^K\) distinguishable values. The calibration experiment can be stochastic, interactive and arbitrarily accurate. Its only surviving influence on later processing is \(J\). Grant all parties access to this archive, even when a laboratory would actually know only its own part. A fixed schedule with two separate registers costs the sum of their bit widths. If arrival times, analog clock adjustments, lengths of messages or hidden states convey additional information, they must also be counted or excluded.
2. Draw \(L\) fresh pairs independently, uniformly in their respective local windows. The law of the local numbers does not depend on \(\theta\) or \(J\). Each lab separately encodes its own event, with \(B_A,B_B\) bits respectively, possibly using \(J\) and independent randomness. There is no later access to the calibration experiment and no negotiation over the fresh inputs. A reader may use every archived word. Independent shared random seeds can be revealed and conditioned on throughout.
3. Write \(U\) for the supremum over frames of the expected fraction of unknowns. For fixed widths the total archive size is \(T=K+L(B_A+B_B)\) bits. We count each retained word once. If full duplicate copies at separate sites are required, the physical storage charge changes.

Local windows are either the null square \([0,1)^2\), with \(u=t+x,\ v=t-x\), or a Cartesian cube \([0,1)^D\) for \(D=2,4\), with metric \(-dt^2+|d\mathbf x|^2\). Granting full local coordinates makes all lower bounds apply to clocks or event detectors that convey less information under the same assumptions. Attaining a bound also requires the appropriate local readouts. In the [shared radar experiment](radar.md) stations remain available during observation. This changes which information crosses the calibration boundary.

## Two clocks cannot detect a rotation about their baseline

In \(3+1\), put the origins at rest, separated along the first spatial axis by \(1/4\), with equal clock rates and offsets. Compare two possibilities for B's axes in A's frame, the identity and \(R=\mathrm{diag}(1,-1,-1)\) on space. Both are proper rotations. Every scalar pulse between the two origins arrives \(1/4\) after emission, including pulses chosen adaptively from past clock readings. All such transcripts therefore have identical laws. Only the origins exchange these calibration pulses. No off-axis stations, direction measurements or external landmarks are supplied.

Give the reader the exact local numbers
\[
 X=(1/4,1/8,1/4,1/8),\qquad Y=(5/8,1/8,1/4,1/8).
\]
Here we express B in A for convenience, by adding the baseline to the rotated B position. The time gap is \(3/8\). The squared distances are \(1/16\) and \(3/8\), respectively. The first geometry makes \(Y\) chronologically later and the second makes the separation spacelike.

Perturb all eight numbers independently by less than \(1/64\). The change of a signed time gap minus distance is bounded by \(2(1+\sqrt3)/64<1/8\), smaller than both strict margins. Thus even infinitely accurate central timings leave \(U\ge(1/32)^8\) under the stated uniform prior. More bits cannot distinguish observationally identical frames. Off-axis calibration can remove this particular symmetry.

## Two offset readings give an exact minimax problem in \(1+1\)

Assume relative rest, known spatial orientation, known units, and that A lies on B's right or at the same location. The unknown clock offset and separation enter as
\[
 G_{a,b}(u,v)=(u+a,v-b),\qquad 0\le a,b\le h,\quad 0<h\le1.
\]
This is a specified compact range of relative placements. In B's frame, A's origin has \(x=(a+b)/2\) and \(t=\tau_A+(a-b)/2\). Both origins emit a pulse at their own reading \(-2\). The left-moving A pulse has constant \(u\), reaching B at \(-2+a\). The right-moving B pulse has constant \(v\), reaching A at \(-2+b\). No simultaneous emission is presumed. These ideal readings give B the number \(a\) and A the number \(b\).

First grant the reader both **exact fresh local events**, charging only the archive of the calibration. Define
\[
 F(z)=z-z^2/2\quad(0\le z\le1),\qquad H=F(h).
\]
For at most \(M\) archive values, even allowing arbitrary stochastic calibration, the worst-case unknown probability satisfies
\[
 \boxed{\displaystyle U\ \ge\ 2H/\sqrt M-H^2/M.}
\]
Equality holds for every square alphabet \(M=n^2\). With separate fixed-width binary registers this uses \(2\lceil\log_2 n\rceil\) bits, exactly \(\log_2 M\) when \(n\) is a power of two. For example, with \(h=1/2\) and two bits per reception, the optimal worst-case unknown fraction is \(183/1024\).

**Attainment.** Define \(d_1=Y_u-X_u,\ d_2=X_v-Y_v\). The signs of \(d_1-a\) and \(d_2-b\) determine the relation. Positive then negative means future, negative then positive means past, and two equal strict signs mean spacelike. Each \(d_i\) has density \(1-|z|\) on \([-1,1]\), independently. Consequently a threshold interval \([r,s]\subset[0,h]\) catches a difference with probability \(F(s)-F(r)\). Store the bin of each reception among \(n\) bins of equal width in \(F\). Answer when both differences avoid their respective reported intervals. At every frame the failure probability is \(1-(1-H/n)^2\). Endpoints can be included conservatively. Powers of two give nested archives and preserve existing certificates.

**Converse.** Take a proof prior making \(F(a),F(b)\) independent uniforms on \([0,H]\). The prior mean of the unknown fraction lower-bounds the worst case. For archive word \(j\) of prior probability \(m_j>0\), let \(S_j\subset[0,H]^2\) be the set where the probability of issuing this word is positive. Its area is at least \(H^2m_j\) since this probability is at most one. Write \(w_1,w_2\) for the side lengths of its essential bounding rectangle in these transformed coordinates. The conditional frame law has positive density almost everywhere on \(S_j\).

At any fixed local input, if different strict relations have positive conditional probability, the reader must abstain almost surely. This applies for almost every input by integrating the nonnegative error probability. Revealing the exact events lets the reader simulate any separately encoded words. Other independent fresh inputs give no further information about the frame.

* When one difference lies strictly inside its projected threshold interval and the other lies outside its own, one sign can change while the other is fixed. The two disjoint cases contribute \(w_1(1-w_2)+w_2(1-w_1)\).
* When both differences lie in \([0,h]\) and \((F(d_1),F(d_2))\in S_j\), almost every such pair sees threshold sets of positive area in all four strict quadrants about it. Its relation is ambiguous too. This disjoint contribution is at least \(H^2m_j\), since the transformed difference density on this square is one.

For the quadrant assertion, take the exceptional points of \(S_j\) seeing zero area of \(S_j\) strictly northeast. Divide the square into \(q^2\) equal cells. Two cells with both indices strictly increasing cannot both contain positive exceptional area. Otherwise every exceptional point of the first would see positive area in the second. There are only \(2q-1\) diagonals of constant index difference, each with at most one such cell. The exceptional area is at most \((2q-1)H^2/q^2\), which tends to zero. Reflect axes for the other quadrants.

Put \(z=\sqrt{w_1w_2}\). Then \(H\sqrt{m_j}\le z\le H\le1/2\). By the arithmetic-geometric mean inequality and monotonicity of \(2z-2z^2\), the conditional probability \(U_j\) of declining satisfies
\[
 U_j\ge w_1+w_2-2w_1w_2+H^2m_j
 \ge 2H\sqrt{m_j}-H^2m_j .
\]
The function \(m\mapsto 2H m^{3/2}-H^2m^2\) is convex on \([0,1]\) because its second derivative at positive \(m\) is \(3H/(2\sqrt m)-2H^2\ge0\). Sum with weights \(m_j\), include zero-probability words, and apply Jensen's inequality to obtain the bound.

### What changes when the events must also fit in the archive?

Give each null coordinate at A and B a bin of width \(1/n_A,1/n_B\), respectively. The difference intervals now have width \(w=1/n_A+1/n_B\). If either intersects the reported threshold interval, the corresponding true difference lies in that interval enlarged by \(w\) on both sides. Its density is bounded by one. The union bound gives \(U\le 2H/n+4w\). Taking \(n=2^{\lfloor K/2\rfloor}\) and similarly for each event budget gives the upper rate. At \(a=b=0\) the [single-event converse](../paper2_cohesive_pilot/records.md) applies separately to either event. Together with the calibration converse this yields
\[
 U^*=\Theta\!\left(2^{-K/2}+2^{-B_A/2}+2^{-B_B/2}\right)
\]
for fixed \(h>0\). With one pair and optimized allocation the exponent is \(1/6\) in total bits.

**Control with an uncharged analog memory.** Let each station keep its exact reception until after the fresh event. Then A can encode \((X_u,X_v-b)\) and B can encode \((Y_u-a,Y_v)\). Comparing the two first coordinates and the two second coordinates gives the right null gaps. Quantize these adjusted numbers on fixed bounded intervals. A true gap within \(O(2^{-B_A/2}+2^{-B_B/2})\) of zero is the only possible source of abstention. The bounded density and the identity-frame lower bound now give the original one-pair rate \(\Theta(2^{-T/4})\) in final digital bits. Even a physical clock reset can retain the offset. This is why the pre-event storage boundary matters.

## The calibration exponent counts the effective relative frame parameters

Here is the general local converse. Take a fixed small \(p\)-dimensional parameter cube of positive side length, and write \(G_\theta x=A_\theta x+b_\theta\). Assume

* each \(G_\theta\) sends \(C=[3/8,5/8]^D\) inside \(I=[1/4,3/4]^D\),
* the maximum absolute entry of the difference of the affine coefficients of two maps is at least \(c_1\|\theta-\theta'\|_\infty\), for fixed \(c_1>0\).

These hypotheses hold on small cubes about the identity for relative, future-oriented Poincaré transformations in \(D=2,4\), with \(p=D(D+1)/2=3,10\), respectively. In two dimensions use the two translations and \((u,v)\mapsto(e^r u,e^{-r}v)\). In four dimensions let \(\eta=\mathrm{diag}(-1,1,1,1)\), choose six independent entries of a skew matrix \(S\) and put \(Q=\eta^{-1}S\). The linear part \((I_D+Q)(I_D-Q)^{-1}\) preserves \(\eta\) because \(Q^{\mathsf T}\eta+\eta Q=0\). It is connected to the identity locally. The inverse formula \(Q=(A-I_D)(A+I_D)^{-1}\) has bounded derivative near the identity. Add four translations. A fixed shift of the local coordinate origin, exchanging the two labs, or a factor of two in the parameters merely changes the constants. A common change of frame applied to both labs is absent from this count.

**Different frames disagree on a region of proportionate measure.** For \(x,x'\in I\), the probability over \(Y\) of different relations to these points is at least \(c_D\|x-x'\|_\infty\). In the null square the strips with one sign change have area \(d+e-2de\ge\max(d,e)\) for coordinate differences \(d,e\le1/2\). In the Cartesian four-cube use the [future-cone shell proof](../paper2_cohesive_pilot/records.md#what-happens-in-a-supplied-four-dimensional-box), with \(c_4=\pi[(1/8)^3-(1/16)^3]/12\).

For the Cartesian square write \(x=(t,z)\), \(x'=(t',z')\), exchanging points if needed so that \(t'\ge t\). Put \(\rho=\|x-x'\|_\infty\). Choose the second spatial position at distance \(r\in(1/16,1/8)\) from \(z\) on the side away from \(z'\), and its time in \((t+r,t+r+\rho/4)\). This strip stays inside the unit square. Its points lie in the strict future of \(x\), while the future of \(x'\) starts at \(t'+r+|z'-z|\ge t+r+\rho\). This gives \(c_2=1/64\) in the Cartesian case.

Take \(f(x)=G_\theta x-G_{\theta'}x=P x+q\), and let \(Z\) be uniform on \(C\). Write \(s=\mathbb E\|f(Z)\|_\infty\). Then \(\mathbb E[(Z_j-1/2) f_i(Z)]=P_{ij}/192\), so \(|P_{ij}|\le24s\). Taking the expectation of \(f\) gives \(|q_i|\le(1+12D)s\). Integrating the preceding disagreement bound over \(X\in C\) therefore gives
\[
 \Pr_{X,Y}\{\text{the two frames require different answers}\}
 \ge \frac{|C|c_D c_1}{1+12D}\|\theta-\theta'\|_\infty .
\]

**The archive must cover the whole parameter cube.** Give the reader all exact fresh local events. Under a uniform proof prior on a cube of side \(s_0\), a word of mass \(m_j\) is compatible with a set of volume at least \(s_0^p m_j\). By Fubini, one may discard a null subset so each remaining frame has zero error for almost every fresh input given the word. For any fixed pair of remaining frames the reader sees the same conditional input law. It must abstain on their disagreement set. This also bounds the expected fraction for \(L\) fresh pairs, by applying the argument to each pair with the others supplied. Taking a supremum over such frame pairs, their sup-norm diameter is at least \(s_0m_j^{1/p}\). Thus
\[
 U\ge c\sum_j m_j^{1+1/p}\ge c\,2^{-K/p},
 \qquad c=s_0|C|c_D c_1/(1+12D)>0 .
\]

**Each fresh event also costs bits.** At the identity frame, condition on the calibration word and grant the reader everything except A's first event, for which only its local report survives. For each such report \(i\) let \(q_i\) be the probability of that report and \(X\in I\). Its compatible set in \(I\) has volume at least \(q_i\), even after discarding the null subset where conditional zero error may fail. The same diameter and disagreement argument gives an unknown fraction for this pair at least
\[
 c_D\sum_i q_i^{1+1/D}\ \ge\ c_D |I|^{1+1/D}2^{-B_A/D}.
\]
Indeed each report has total probability at least \(q_i\) and \(\sum_i q_i=|I|\). Apply the same argument to B and each of the other pairs.

When the allowed set includes the identity, these event bounds and the calibration converse give
\[
 U\ \gtrsim\ \max\{2^{-K/p},\,2^{-B_A/D},\,2^{-B_B/D}\}
 \ \ge\ 2^{-T/(p+2DL)}
\]
up to the fixed positive constant in the first inequality. The last step compares the minimum of the three normalized budgets to their weighted average. For fixed unequal widths across pairs, average each laboratory's widths over pairs and apply Jensen's inequality. When a calibration construction provably bounds the frame uncertainty by \(O(2^{-K/p})\), giving all three normalized budgets equal values up to rounding attains the exponent. Without an identifiable frame the first counterexample takes precedence.

### Does a small allowance for false certificates evade the obstruction?

For the general calibration converse let \(U_\theta,E_\theta\) denote the expected fractions of abstentions and false assertions at frame \(\theta\). Write \(U_{\theta,j},E_{\theta,j}\) for these fractions conditional on word \(j\). Given a word, draw two frames independently from its posterior law. On a disagreement a common answer either abstains or errs in at least one of the two frames. Thus the posterior mean of \(U_{\theta,j}+2E_{\theta,j}\) bounds the disagreement probability from above.

The posterior density is at most \(1/(s_0^p m_j)\). Given the first draw, the second lies within sup distance \(r\) with probability at most \((2r)^p/(s_0^p m_j)\). Integrating the complementary bound up to \(s_0m_j^{1/p}/2\) gives expected distance at least \(p s_0m_j^{1/p}/[2(p+1)]\). Apply the same geometric and convexity bounds, then average over the word. This gives
\[
 \sup_\theta (U_\theta+2E_\theta)\ \ge\
 \frac{p}{2(p+1)}\,c\,2^{-K/p}.
\]
The factor two counts the two possible errors in this argument. It specifies no physical loss function. A fixed error allowance can make the implied bound on abstentions vacuous at large \(K\).

These bounds concern a fixed archive boundary. They neither price a noisy physical realization nor determine a numerical gravitational information capacity. A frame prior concentrated on a lower-dimensional family, a common analog reference, or observations drawn from a frame-dependent joint law could change this experiment.

## What the finite check covers

Run `python verification/paper2_chart_free/check_obstructions.py` from the repository root with Python 3.10 or newer. It checks the rotation margins and pulse signs, and exhausts all nonempty unions of cells on a \(4\times4\) transformed threshold grid at \(h=1/2\). It computes each ambiguity probability by strict relation labels, including the shared spacelike label in opposite sign quadrants. The continuum bounds above are analytic.
