# How much causal order survives a finite record?

The arena, observer chart and event distribution are inputs. The test asks how often a reader can certify a causal relation from two local records without ever reporting a false relation. A reader can always decline to answer.

**Result.** With at most \(M\) messages **per event**, the smallest possible probability of declining is of order \(M^{-1/2}\) in a uniform \(1+1\) Minkowski diamond. This includes stochastic encoders using independent local randomness. A corresponding \(3+1\) box gives order \(M^{-1/4}\) under the same measurement assumptions. Both are resolution laws conditional on geometry. They do not select a dimension or a signature.

Run `python verification/paper2_cohesive_pilot/verify_records.py` from the repository root with Python 3.10 or newer. The [script](verify_records.py) uses only the standard library and exact counts and fractions, apart from printing a base-two logarithm. It checks a finite \(1+1\) example. The general bounds below are analytic arguments.

## Which comparisons can be certified?

Use \(c=1\), \(u=t+x\), \(v=t-x\), \(ds^2=-du\,dv\). Choose independent points \(X,Y\) uniformly on the ordinary-point window \([0,1)^2\) in these coordinates. One record contains \(\lfloor 2^a u\rfloor,\lfloor 2^b v\rfloor\). This is an external measurable partition of ordinary points. Neither the discontinuous binning rule nor a preferred grid follows from a cohesive modality.

A pair of records certifies that \(Y\) is strictly to the future of \(X\) when both indices increase, strictly to the past when both decrease, and spacelike when the two changes have opposite signs. A tie in either coordinate leaves alternatives in at least two classes, so the decoder returns *unknown*. Certificate errors have to vanish. The secondary objective minimizes the probability \(U\) of *unknown*. No prior on later choices is used.

In both dimensions the three assertions are **chronological future**, **chronological past** and **spacelike separation**. In Cartesian coordinates these respectively mean \(\Delta t>\|\Delta\mathbf x\|\), \(-\Delta t>\|\Delta\mathbf x\|\) and \(|\Delta t|<\|\Delta\mathbf x\|\). The fourth output *unknown* makes no assertion. A null or coincident pair satisfies none of the three strict tests. Its prior probability is zero here. Lebesgue measure in each displayed unit window is the probability measure, independently for the two points. Each local readout uses only its own event, without a side channel or a round trip.

The resulting strict future relation on cells is transitive. Refining a dyadic record keeps every existing certificate. For a fixed finite set of sample events with no equal null coordinates, sufficiently fine prefixes recover every pair relation. A null or coincident pair stays unresolved at every finite level. The zero measure of these pairs under this prior does not remove that limitation.

For \(a+b=B\), independence gives

\[
 1-U=(1-2^{-a})(1-2^{-b}).
\]

One quarter of this probability is future, one quarter past and one half spacelike. Among coordinate-wise encoders with \(2^a,2^b\) outputs, the probability of a collision on each individual coordinate is at least \(2^{-a},2^{-b}\), respectively. Independent coordinate channels and an independent prior therefore give the displayed upper bound on certification. Equal-width contiguous bins attain it. Splitting \(B\) as evenly as possible is optimal in this class because it minimizes \(2^{-a}+2^{-b}\).

## Can an arbitrary stochastic encoder evade the rate?

Allow any measurable kernel \(k_i(x)=P(i\mid X=x)\), \(i=1,\dots,M\), with nonnegative entries summing to one. Grant the decoder **the entire second point** \(Y\). This only helps, since it can simulate an independently encoded second record. It has no other information about \(X\). Write \(m_i=\int k_i(x)\,dx\).

For \(m_i>0\), a decoder with almost surely no wrong certificates has a set \(A_i\) of first points of full \(k_i(x)\,dx\) mass where it makes no errors for almost every second point. This follows by integrating the nonnegative error probability first over \(Y\) and any decoder randomness. Take \(A_i\) inside \(\{k_i>0\}\). Its area is at least \(m_i\), since \(k_i\le1\). For any **fixed pair** \(x,x'\in A_i\), the decoder sees identical input \(i,y\). It must decline for almost every \(y\) at which the two true answers differ.

One quadrant of side \(1/2\) contains at least \(m_i/4\) area of \(A_i\). Its intersection with \(A_i\) therefore has sup-norm diameter at least \(\sqrt{m_i}/2\). For two points there with coordinate differences \(d,e\) in absolute value, consider the second points between them on exactly one axis. On that set one sign changes, switching between timelike and spacelike. Up to null boundaries its area is

\[
 d+e-2de\ \ge\ \max(d,e),\qquad 0\le d,e\le 1/2.
\]

Taking the supremum over these pairs bounds the conditional probability of declining given \(i\). Weighting by the message probabilities and applying convexity gives

\[
 U\ \ge\ \frac12\sum_{i=1}^M m_i^{3/2}
 \ \ge\ \frac1{2\sqrt M}.
\]

For \(M=n^2\), \(n\) equal bins per axis give \(U=2/n-1/n^2\). For other \(M\) take \(n=\lfloor\sqrt M\rfloor\). The exponent follows without assuming a product encoder in the lower bound. The argument does not cover a joint encoder seeing both points before communication, extra side information about the first point, repeated uncharged sampling or a nonzero error allowance.

The upper bounds require localized response. Even an arbitrarily small admixture of independent uniform message noise gives every output positive probability everywhere. Then every pair of messages is compatible with all three strict classes on sets of positive probability. A zero-error decoder must always decline. Any treatment of realistic full-support noise would need an explicit nonzero error budget.

## What happens in a supplied four-dimensional box?

Here \(X=(t,\mathbf x)\), \(Y=(s,\mathbf y)\) are independent uniform points in \([0,1)^4\) with Minkowski metric \(-dt^2+|d\mathbf x|^2\). Keep the same decision task and channel restrictions. Use the interior cube \(I=[1/4,3/4]^4\), and write \(q_i=\int_I k_i\). Then \(\sum q_i=1/16\), \(q_i\le m_i\), and \(A_i\cap I\) has sup-norm diameter at least \(q_i^{1/4}\) for \(q_i>0\).

Take two such points with sup-norm separation \(\rho>0\), swapping names so \(t'\ge t\), and set \(\delta=\mathbf x'-\mathbf x\). Choose

\[
 \mathbf y=\mathbf x+r\mathbf n,\quad 1/16<r<1/8,\quad
 |\mathbf n|=1,\quad \mathbf n\cdot\delta\le-|\delta|/2,\quad
 t+r<s<t+r+\rho/4 .
\]

The shell stays inside the box since \(\rho\le1/2\). These points are to the future of the first event. The second event's future boundary starts at

\[
 t'+|r\mathbf n-\delta|\ \ge\ t'+r-\mathbf n\cdot\delta
 \ \ge\ t+r+\rho/2.
\]

Thus the two classifications differ on volume at least \(c_0\rho\), where \(c_0=\pi((1/8)^3-(1/16)^3)/12\) uses a quarter of the solid angle and time width \(\rho/4\). The same argument gives

\[
 U\ \ge\ c_0\sum_i m_i q_i^{1/4}
 \ \ge\ c_0\sum_i q_i^{5/4}
 \ \ge\ (c_0/32)M^{-1/4}.
\]

For the upper bound, use a cubic grid of side \(h=1/\lfloor M^{1/4}\rfloor\). Certify only relations common to every pair of points in the two reported cells. Each of the functions \((s-t)\pm|\mathbf y-\mathbf x|\) varies across the product of these cells by at most \(2(1+\sqrt3)h\). An unresolved pair therefore lies within this tolerance of one of their zeros. Conditional on the spatial coordinates and \(t\), the uniform \(s\) lies in the union of two intervals of total length at most \(8(1+\sqrt3)h\). This proves the matching exponent. Smooth stochastic local readouts also attain the exponent by replacing each axis grid with normalized smooth bumps centered at \(j/n\), \(0\le j\le n\), positive for distances below \(1/n\) and zero otherwise. Each support is at most twice as wide, and \((n+1)^4\) messages suffice. No claim about optimal constants is needed.

## Does a fixed quantum receiver with many outcomes beat the dimension rate?

Let the first event determine a normalized state \(\rho_x\) supported on one common \(r\)-dimensional space. Read it once by a **fixed finite POVM** independent of the second point, retaining only the classical result. Compress the effects \(E_i\) to the common space. Their traces \(t_i\) sum to \(r\). Omit zero effects. Even when there are more than \(r\) outcomes,

\[
 k_i(x)=\operatorname{tr}(E_i\rho_x)\le t_i .
\]

The preceding support measures are now bounded below by \(m_i/t_i\) and \(q_i/t_i\), respectively. With weights \(t_i/r\), convexity gives

\[
 \begin{aligned}
 U_{1+1}&\ge\tfrac12\sum_i t_i(m_i/t_i)^{3/2}\ge 1/(2\sqrt r),\\
 U_{3+1}&\ge c_0\sum_i t_i(q_i/t_i)^{5/4}\ge(c_0/32)r^{-1/4}.
 \end{aligned}
\]

Orthogonal encodings of coarse cells and a fixed basis measurement attain the corresponding exponents. This conclusion uses dimension directly, without bounding the number of POVM effects by the dimension. It excludes a reader holding two quantum systems for a joint measurement, or one choosing its first measurement after seeing the second event. It assumes no residual quantum memory available to the decision after the readout.

## What if a false certificate has a finite cost?

Let \(E\) be the unconditional probability of making a false assertion, with unknowns counted separately. For a fixed first message \(i\), write \(U_i\) for the probability of declining over the independent second point and the decoder randomness. This is the same for every first point giving that message. Let \(e_i(x)\) be the corresponding probability of error at first point \(x\). The set of second points on which \(x,x'\) require different answers has measure at most

\[
 U_i+e_i(x)+e_i(x').
\]

Indeed, at each disagreement any answer other than *unknown* must err for at least one first point. For each \(i\) take the mean error \(\bar e_i\) under the conditional first-point law, restricting and renormalizing to the interior cube in the four-dimensional proof. Discard points with \(e_i(x)>2\bar e_i\). At least half the respective mass \(m_i\) or \(q_i\) remains by Markov's inequality. Use the same diameter proof on this subset with \(U_i+4\bar e_i\) in place of \(U_i\). After weighting by \(m_i\) or \(q_i\), respectively, the left side is bounded above by \(U+4E\). Thus for \(R=M\) classical messages or \(R=r\) dimensions with a fixed readout,

\[
 U_{1+1}+4E_{1+1}\ge\frac{1}{2\sqrt{2R}},
 \qquad
 U_{3+1}+4E_{3+1}\ge\frac{c_0}{32(2R)^{1/4}}.
\]

These are necessary conditions. A stipulated tolerance \(E\le\varepsilon\) can make the resulting lower bound on \(U\) vacuous at large \(R\). The coefficient four comes from the proof and supplies no physical price for error.

## A capacity proxy does not specify which geometry is retained

In the [companion capacity calculation](../paper2_public_ledger_capacity/DERIVATION.md), \(K_{\rm cap}=-\log_2(2^{-n_p}+2^{-n_g})\) marks a half-slope in the *leading annealed purity model*. For illustration take \(n_p=n_g=6\), giving \(K_{\rm cap}=5\). Separately supply a pointer and intermediate channel of dimensions \(p=g=64\), so \(r=\min(p,g)=64\). Identifying entropy bits with log dimensions is an extra calibration. An entropy value alone gives no such upper bound on rank. We test explicit classical basis codes within those dimensions. They are not samples from the random-code ensemble.

Fix **one** fine input with \(K=12\) uniform bits, the first six digits on each axis. Retain \(B\le6\) selected digits as an orthogonal message. Measuring in the message basis recovers the selected digits with probability one. Within each word the \(2^{12-B}\) fine labels have identical states. Thus guessing one representative per word is optimal for the fine label, with success \(2^{B-12}\). More generally, for any equiprobable code in rank at most \(r\), \(P_{\rm fine}^{\rm opt}\le\min(1,r/2^K)\) by summing effects' traces on the occupied subspace.

| Retained bits per event | Axis digits | Optimal fine-label success | Pair relations certified | Unknown |
|---:|---|---:|---:|---:|
| 4 | leading 2 + 2 | 1/256 | 9/16 | 7/16 |
| 5 | leading 2 + 3 | 1/128 | 21/32 | 11/32 |
| 6 | leading 3 + 3 | 1/64 | 49/64 | 15/64 |
| 6 | trailing 3 + 3 | 1/64 | 0 | 1 |

The script exhausts all 792 five-digit selectors and all 924 six-digit selectors. Only the two balanced prefixes win at five bits. The 3 + 3 prefix uniquely wins at six bits. Trailing digits alone leave interlaced cells, with both orderings possible on each axis. The two six-bit codes have identical occupancy and Gram spectra, and radically different geometric utility.

As an explicit decision target, require at least 75% certified comparisons and no erroneous certificates. Six leading bits meet this target, five digits never do in the tested family. A separate 90% exact fine-label target is impossible throughout by the rank bound. Neither target follows from a purity formula. Two records must be accessible for comparison. This is a per-event budget, not the price of storing both.

For the **same** event the leading and trailing six-bit records admit a common refinement by concatenation. All 4096 joint labels occur. A single 64-symbol store cannot preserve both losslessly even though each separately fits. The two projections are consistent whenever the refinement is available. This checks compatibility in a classical partition model. It supplies no general quantum nondemolition or gravitational descent theorem.

## What does refinement recover for a continuous amplitude?

Use the same window with a different preparation, \(\psi(u,v)=\sqrt3\,u\), relative to \(du\,dv\). This is a normalized \(L^2\) amplitude. The **uniform fine-label** decoding results above are not applied to its nonuniform probabilities. Multiplying the reference measure by \((1+u)^2\) and dividing \(\psi\) by \(1+u\) leaves every cell probability unchanged.

On each square of side \(h=2^{-k}\), take the cell-mean amplitude \(\psi_k=\sqrt3\,u_{\rm mid}\). Integrating the polynomials gives

\[
 \|\psi-\psi_k\|_2^2=h^2/4,\qquad
 \big\||\psi|^2-|\psi_k|^2\big\|_1=3h/4,\qquad
 \|\psi_k\|_2^2=1-h^2/4 .
\]

Normalizing the approximant costs at most another \(h^2/4\) in \(L^1\), so probability total variation is at most \((3h+h^2)/8\). The code checks these integrals through \(k=6\). The convergence statement compares **densities on the common window**, with increasing resolution. A fixed register cannot execute arbitrarily fine refinement. Point masses at cell centers would have total variation distance one from the continuous law at every finite level.

In fact a discrete distribution on those centers with the same cell masses exactly reproduces that finite record law. Successful finite sampling alone cannot certify an underlying continuum, its topology, or its metric.
