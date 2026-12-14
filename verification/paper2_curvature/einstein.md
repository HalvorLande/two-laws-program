# What would the Two Laws have to explain for gravity to follow?

A laboratory can ask how many repetitions distinguish two preparations. It can also ask whether a small ball has less surface area than a flat ball of the same volume. The first question gives a Riemannian metric on **reports**. The second gives a component of the Einstein tensor **once a spacetime metric exists**. The crucial question for dynamics is which changes to the matter inside that ball may leave the answer unchanged.

**Main result.** Suppose two freely falling observers at one event who measure equal matter energy density must measure equal leading area deficit at fixed volume. This one implication forces $G=\kappa_p T-\Lambda_p g$ at that event. No linear response, action, area law, equilibrium or field equation enters the proof. Two shared energy values on each calibrated overlap suffice to identify both coefficients throughout a connected network of nondegenerate sites. An explicit conserved counterexample defeats the inference to a universal coupling from comparisons within sites alone.

The assumption about equal energies is a **physical hypothesis**. The [Two Laws](../../papers/foundations_reality.tex) require respect for equivalent presentations and evaluate continuations using accessible commitments, costs and opportunities. They do not say that two observers at different velocities have equivalent records, or that energy exhausts what matters to a geometric measurement. The gap is testable.

| Question | What we add to the Two Laws | What follows |
|---|---|---|
| How far apart are two public reports? | Independent repetitions, calibrated error, positive finite outcome laws | A quadratic statistical metric, even with no assumed smooth cost |
| Does closing a transport loop require another field to cancel its boundary? | Reversible maps on specified edges | Exact ordered cancellation on a cube, even for noncommuting maps |
| What can a laboratory read? | A smooth Lorentz metric, geodesic clocks, calibrated marks and direct null rays | Ten independent observer sums recover $G$. Reoriented rings recover all twenty curvature components |
| When does matter determine that reading? | Equal energy implies equal area response on specified classes of observations | The local Einstein form, then a common coupling under cross-calibration |
| Is there an independent route? | A universal second-order metric response and algebraic matter response, both locally conserved in the specified sense | Uniqueness up to constants, conditional on imposing a balance between them |

We use $c=1$, signature $(-+++)$, $R(X,Y,X,Y)>0$ on an orthonormal pair on a round sphere, and $\mathrm{Ric}_{bd}=g^{ac}R_{abcd}$. Write $G=\mathrm{Ric}-\tfrac12 Rg$ and reserve $G_N$ for Newton's constant. All numerical examples are model calculations.

## 1. The cost of distinguishing records gives a Riemannian metric

### An executable comparison selects the quadratic form

A report has probabilities $p_i>0$ on finitely many labels. A nearby preparation has probabilities $p_i+t v_i$, with $\sum_i v_i=0$. Law 1 motivates identifying relabelings of an experiment. A stronger, explicit choice of interface also identifies splitting one label into sublabels with fixed conditional probabilities independent of preparation. A random splitter and a deterministic merge simulate each experiment from the other for inference about the preparation. They cannot recover the particular random sublabel after erasure. This distinction matters if the sublabel itself was promised for replay.

Give a laboratory the following task. It receives $n$ independent samples from one of two equally likely preparations. It must decide which preparation produced them, paying one unit per trial. A sufficient service achieves a specified error. Its performance can be evaluated from the two proposed laws before observing any future data. This implements one possible Law 2 client. It needs actual fresh evidence, an agreed loss and a calibrated unit of work.

Take $t=1/\sqrt n$. Under $p$ the log likelihood ratio for $p+tv$ against $p$ is

$$
 L_n=\frac1{\sqrt n}\sum_{j=1}^n \frac{v_{X_j}}{p_{X_j}}
 -\frac1{2n}\sum_{j=1}^n\frac{v_{X_j}^2}{p_{X_j}^2}+O(n^{-1/2}).
$$

All scores are bounded. Their mean is zero and their variance is $I_p(v)=\sum_i v_i^2/p_i$. The central limit theorem and the law of large numbers give $L_n\Rightarrow N(-I/2,I)$. The exact optimal error is $\tfrac12\mathbb E_p\min(1,e^{L_n})$. The integrand is bounded and continuous, so integration of the limiting normal yields

$$
 P_{\rm err}^*\longrightarrow \Phi(-\sqrt{I}/2).
$$

Here $\Phi$ is the standard normal distribution function. This is the finite-alphabet case of [local asymptotic normality](https://www.stat.yale.edu/~pollard/Courses/618.fall2010/Handouts/LAN.pdf). At a fixed target $0<e<1/2$, the minimum count for $p$ versus $p+t v$ satisfies $n_*t^2 I_p(v)\to 4[\Phi^{-1}(1-e)]^2$ for $v\ne0$. To see this, bracket the target with two nearby limiting errors and use monotonicity in sample count. Polarization gives

$$
 h_p(v,w)=C\sum_i \frac{v_i w_i}{p_i},\qquad C>0.
$$

That is the Fisher metric. The multiplier fixes the unit. No smoothness of the *one-trial* loss has been assumed.

**Why this matters for the origin question.** One observation has error $(1-|t|\,\mathrm{TV}(v))/2$, where $\mathrm{TV}(v)=\tfrac12\sum_i|v_i|$. Unlimited copies of that observation have exactly the same error. This service respects precisely the same reversible splits. Yet $x=(1,-1,0)$ and $y=(0,1,-1)$ give $\mathrm{TV}(x+y)^2+\mathrm{TV}(x-y)^2=5$ against $2\mathrm{TV}(x)^2+2\mathrm{TV}(y)^2=4$. It fails the parallelogram identity. A permanent, perfectly copyable record supplies no independent repetitions by itself.

[record_metric.py](record_metric.py) compares two directions at the **same** uniform ten-label law. Group either five or two labels together and shift the group probability by $1/(2\sqrt n)$ or $2/(5\sqrt n)$, respectively, retaining uniform conditional labels. Both directions have $I=1$. Exact optimal binomial errors at $n=4096$ are 0.308540 and 0.309562, approaching 0.308538. Exact copies give 0.496094 and 0.496875.

### A different assumption gives the same metric

Suppose instead that a smoothly calibrated regret has a continuous, nonzero positive semidefinite second variation on the positive simplices, numerically invariant under every reversible split above and under permutations. At the uniform $n$-label law permutation symmetry gives $h=c_n\sum_i v_iw_i$ on the zero-sum subspace. Splitting each label into $k$ equal parts gives $c_{nk}=k c_n$. Common multiples imply $c_n=Cn$. For $p_i=m_i/N$ split each label into $m_i$ equal sublabels. The resulting law is uniform and the pulled-back metric is exactly the displayed $h_p$. Continuity extends the calculation to every positive $p$. This elementary form of [the Fisher characterization by sufficient statistics](https://arxiv.org/abs/1207.6736) is checked on 627 rational refinements, including all cross terms on a tangent basis. An invariant preference order alone supplies no such cardinal Hessian.

### A round sphere and a flat space are both possible

The map $p_i\mapsto 2\sqrt{Cp_i}$ identifies the simplex interior isometrically with the positive part of a round sphere of radius $2\sqrt C$. For independent factors the score cross term vanishes because both scores have mean zero. Hence the product family has the sum metric. A binary report with $p=\sin^2(\theta/2)$ gives $C\,d\theta^2$.

* Three independent binary reports give a flat three-dimensional patch.
* One unrestricted ternary report and one independent binary report give a patch of $S^2_{2\sqrt C}\times\mathbb R$. The code checks the ternary sectional curvature $1/4$ directly in probability coordinates at $C=1$ and $p=(1/2,1/3,1/6)$.

If a spatial event $x$ determines a smooth family of reports, the pullback is $h_{ab}=C\sum_i\partial_a p_i\,\partial_b p_i/p_i$. It is nondegenerate precisely when the report map has full differential rank. To interpret it as spatial distance requires a reason that independent probes agree on this calibration. Blind directions, changed exposure and different sensors can change the result. Adding an ideal separate clock by $g=-dt^2+h$ is another assumption. With $C=1/4$, the second family then gives exactly the local [ultrastatic sphere of Paper 2](ranges.md). We have constructed that geometry from a statistical experiment and specified the extra identifications. We have no selection of its dimension, signature, or matter content from the two laws alone.

## 2. Reversible edge actions already obey an ordered Bianchi identity

[InfinitesimalCurvature.agda](../../proofs/agda/Wall1/InfinitesimalCurvature.agda) works in safe Cubical Agda. Give every selected edge an equivalence $U_{AB}$ between its endpoint fibers. The inverse traverses that same edge backwards. Adjacency need not be transitive. Multiplication acts from right to left.

For a triangle with all three edges supplied, let $H_{ABC}=U_{AC}^{-1}U_{BC}U_{AB}$. Fixing a value is equivalent to agreement on that value between the direct and two-step transports. A change intertwining the actions also intertwines the defect. On four vertices the two decompositions of a boundary give

$$
 H_{ACD}H_{ABC}=H_{ABD}\,(U_{AB}^{-1}H_{BCD}U_{AB}).
$$

The file proves this pointwise in **Tetrahedron.paste**. **JetTriangles** compares it to [Connection.agda](../../proofs/agda/Wall1/Connection.agda) when the direct edge there is the specified composite path. It never infers a new neighbor from two old ones.

**Cube.bianchi** needs only the twelve edges of a cube. Label $A,B,C,D,E,F,G,H$ by $000,100,010,001,110,101,011,111$. Write $S(ABEC)=U_{AC}^{-1}U_{CE}^{-1}U_{BE}U_{AB}$ for the square based at $A$ and $[h]_B=U_{AB}^{-1}hU_{AB}$ for moving a loop at $B$ back to $A$. Then

$$
 [S(BFHE)]_B\,S(ADFB)\,[S(DGHF)]_D\,S(ACGD)\,[S(CEHG)]_C\,S(ABEC)=1.
$$

Following the six changes of route from $A$ to $H$ gives $xyz\to yxz\to yzx\to zyx\to zxy\to xzy\to xyz$. Intermediate paths cancel. **CubeGraph** verifies reflexive, symmetric, nontransitive adjacency. **Control** swaps red with green on $AB$ and green with blue on $EH$. Omitting the last change of base or interchanging the last two faces changes the observed color.

This is an exact closure identity for defects made from edge actions. It requires no separate three-dimensional correction field. It cannot prohibit independent higher data or turn the logical depth of [Paper 1](../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex) into the differential order of a field equation.

### Which loops measure physical curvature?

A loop acting on arbitrary private labels can rotate with no corresponding change in spatial direction. Even when labels are physical headings, neither a smooth limit nor its normalization follows just from a loop. [The graph and sphere comparison](../paper2_geometry_origin/soldered_holonomy.md) tests this by transporting a local heading around a defect and comparing the result to the cost of reconciling two distributions of neighbors.

To read a Riemann curvature tensor from sufficiently small smooth loops requires tangent vectors, a smooth connection and area scaling. For a metric-compatible **torsion-free** connection the metric fixes the coefficients by

$$
 \Gamma^a_{bc}=\tfrac12 g^{ad}(\partial_b g_{dc}+\partial_c g_{db}-\partial_d g_{bc}).
$$

These follow by cyclically combining the metric-compatibility equations and using symmetry in $b,c$. Clock trajectories alone cannot establish all these premises. Add $g^{ad}H_{dbc}/2$ to this connection for any three-form $H$. It remains metric-compatible and has the same affinely parametrized geodesics because $H_{dbc}\dot x^b\dot x^c=0$, while its torsion changes. Similarly a four-point inequality for one observed configuration does not establish the parallelogram law for all displacements in a tangent vector space.

## 3. Light clocks see an extra tidal term

Assume a smooth four-dimensional Lorentz spacetime with the metric connection. At $p$, choose a unit future velocity $u$ and an orthonormal spatial triad $e_1,e_2,e_3$. Mark six events $\exp_p(\pm\ell e_i)$ in a convex normal neighborhood. Through each mark run a geodesic clock with initial velocity given by radial parallel transport of $u$ and proper time zero at the mark. This is a calibrated arrangement. [The older 252-bit flatness test](README.md) required much less preparation.

For marks $x=\exp_p(\ell X)$ and $y=\exp_p(\ell Y)$ take the two proper times $\tau^-,\tau^+$ on the clock through $x$ null-related to $y$. Let $P(X,Y)=-\tau^-\tau^+$. This equals the squared interval of the marks for inertial clocks in Minkowski space. The identity generally fails in curved spacetime.

### Deriving the correction

Write $A=\log_x y$, $w$ for the velocity at $x$, $\Delta=Y-X$, $E(Z,Z)=R(u,Z,u,Z)$, $E_i=E(e_i,e_i)$ and $K_{ij}=R(e_i,e_j,e_i,e_j)$. The squared geodesic interval between two vectors $V,W$ exponentiated at a common origin has expansion

$$
 (V-W)^2-\tfrac13 R(V,W,V,W)+O(\ell^5).
$$

Indeed the quadratic correction to the normal-coordinate metric at $z$ on a vector $v$ is $-R(v,z,v,z)/3$. Integrate along the straight segment. Alternation makes the correction constant along it, and the geodesic's $O(\ell^3)$ deviation contributes only beyond fourth order by stationarity of the flat segment. See [Brewin on normal-coordinate expansions](https://arxiv.org/abs/0903.2087).

Apply this first at $x$ to $V=\tau w,W=A$. The two roots solve

$$
 0=A^2-2\tau\langle w,A\rangle-\tau^2[1+\tfrac13 R_x(w,A,w,A)]+O(\ell^5).
$$

Since they are separated by order $\ell$, the remainder changes each root by $O(\ell^4)$ and their product by $O(\ell^5)$. Apply the expansion again at $p$ for $A^2$ and use the radial frame $A=\ell\Delta+O(\ell^3)$ at leading order. This yields

$$
 P(X,Y)=\ell^2|\Delta|^2-\frac{\ell^4}{3}
 \left[R(X,Y,X,Y)+|\Delta|^2E(\Delta,\Delta)\right]+O(\ell^5).
$$

The second term inside the brackets comes from signal propagation on the measuring clock. It survives even in a ring that is perfectly centered.

Average each product over exchange of the clock and target and over simultaneous sign reversal of $X,Y$. The latter removes the fifth-order term. The scaled null equation in $\tau/\ell$ has simple roots at $\ell=0$, so its root product admits this smooth expansion. Let $A_i$ be the resulting diameter product for axis $i$ and $S_{ij}$ the **sum** of the four symmetrized side products between the two axes. Then

$$
 \begin{aligned}
 A_i&=4\ell^2-\tfrac{16}{3}\ell^4 E_i+O(\ell^6),\\
 S_{ij}&=8\ell^2-\tfrac{\ell^4}{3}\left[4K_{ij}+8(E_i+E_j)\right]+O(\ell^6).
 \end{aligned}
$$

The direct flat-space subtraction therefore measures a mixture. The second combination isolates the spatial section.

$$
 \begin{aligned}
 H_{ij}&=\frac{3}{4\ell^4}(A_i+A_j-S_{ij})=K_{ij}-2(E_i+E_j)+O(\ell^2),\\
 \widehat K_{ij}&=\frac{3}{8\ell^4}(A_i+A_j+8\ell^2-2S_{ij})=K_{ij}+O(\ell^2).
 \end{aligned}
$$

For a symmetric static ring with diameter $d=2\ell$ and side $s$, the corrected expression reduces at leading order to $6(d-\sqrt2\,s)/\ell^3$, as in [the range experiment](ranges.md). A general moving clock requires the extra information above.

### An exact optical counterexample has a factor of five

On the unit ultrastatic sphere a static clock gives $P=d^2$ for spatial distance $d$. On unit de Sitter space use its time-symmetric unit three-sphere. Represent two marks by ambient vectors $X,Y$ with $X\cdot Y=\cos d$ and let $U$ be their common ambient unit time vector, parallel along this slice. The clock through $X$ is $X\cosh\tau+U\sinh\tau$. Its direct null relation to $Y$ requires $\cos d\cosh\tau=1$. Thus $P=\operatorname{arcosh}^2(1/\cos d)$. In both models a diameter has $d=2\ell$ and a side has $\cos d=\cos^2\ell$.

[radar_enclosures.py](radar_enclosures.py) solves these actual null equations with rational enclosures. It also bounds the Taylor residual for **every** $0<\ell\le1/4$. The middle column is the polynomial subtracted from the estimate.

| Unit-curvature plane and estimator | Through order $\ell^2$ | Absolute remainder | Value at $\ell=1/256$ |
|---|---|---|---:|
| Ultrastatic, either | $1+2\ell^2/15$ | $<\ell^4/400$ | 1.000002035 |
| de Sitter, raw | $5+142\ell^2/15$ | $<19\ell^4$ | 5.000144453 |
| de Sitter, corrected | $1+62\ell^2/15$ | $<10\ell^4$ | 1.000063071 |

Reducing the aperture cannot remove this bias in the raw estimate.

## 4. Ten observer velocities distinguish curvature from its source

In the orthonormal frame of $u$, $\mathrm{Ric}(u,u)=\sum_i E_i$ and $R=2\sum_{i<j}K_{ij}-2\sum_i E_i$. Hence

$$
 \mathcal A_p(u):=\lim_{\ell\to0}\sum_{i<j}\widehat K_{ij}
 =\sum_{i<j} K_{ij}=G_p(u,u).
$$

The same quantity controls the area of a small geodesic sphere at **fixed enclosed volume**. The spatial slice obtained by exponentiating $u^\perp$ has vanishing second fundamental form at the center, so its intrinsic scalar curvature there is $R_3=2\mathcal A_p(u)$. Integrating the spatial volume density $1-\mathrm{Ric}^{(3)}_{ij}x^ix^j/6+O(|x|^3)$ gives $V(r)=4\pi r^3(1-R_3r^2/30+O(r^4))/3$ after angular averaging. Differentiate to obtain the area, then set $V=4\pi\ell^3/3$. This gives

$$
 A|_V-4\pi\ell^2=-\frac{4\pi}{15}\ell^4\mathcal A_p(u)+O(\ell^6).
$$

Thus the observable above is a normalized area **deficit**. No claim about entanglement or saturation of a finite budget is needed to define it.

There is also a way to salvage the raw readings. Their sum tends to $Q(u,u)=G(u,u)-4\mathrm{Ric}(u,u)$, so in four dimensions

$$
 Q=-3G+2(\operatorname{tr}_g G)g,\qquad
 G=-Q/3+(2/15)(\operatorname{tr}_g Q)g .
$$

A single raw sum generally lacks the trace information. A collection of observers can supply it.

### A full-rank arrangement with rational coefficients

In an initially calibrated tetrad use ten vectors $w$ and construct tetrads by

$$
 w\in\{0,\ \pm e_i/3,\ (e_i+e_j)/3\ (i<j)\},\qquad
 a=\frac{2}{1-|w|^2},\quad u=(a-1,aw),\quad b_i=(0,e_i)+aw_i(1,w).
$$

Here $w$ parametrizes a boost and is not its physical velocity. Measure planes $12,13,23$ in each frame. The ten rows $u^a u^b$ acting on symmetric tensors have rank ten. Subtraction of the rest reading leaves rank nine with kernel spanned by $g$. This is why a vacuum offset is invisible to observer differences alone.

For the full curvature tensor, use symmetric bilinear forms on the six bivectors $(01,02,03,12,13,23)$ and eliminate one entry with $R_{0123}-R_{0213}+R_{0312}=0$. Both raw and corrected layouts initially have rank **18 of 20**. At $w=e_1/3$ rotate $(b_2,b_3)$, and at $w=e_2/3$ rotate $(b_1,b_3)$, by the matrix

$$
 \frac15\begin{pmatrix}3&4\\-4&3\end{pmatrix}.
$$

Both ranks become **20** while the sums stay unchanged. [einstein_radar_balance.py](einstein_radar_balance.py) selects twenty independent rows, reconstructs every basis tensor exactly and checks the sums against a separate Lorentz contraction. For background on other gravitational measurement protocols see [Puetzfeld, Obukhov and Lämmerzahl on clock compasses](https://arxiv.org/abs/1805.10673).

| Test geometry | Corrected rest | Boost along first axis | Boost along third axis | Raw rest |
|---|---:|---:|---:|---:|
| Minkowski | 0 | 0 | 0 | 0 |
| Exterior Schwarzschild | 0 | 0 | 0 | 0 |
| Unit ultrastatic sphere times a line | 1 | 25/16 | 1 | 1 |
| Uniform star at the test radius | 48/25 | 402/125 | 402/125 | −528/125 |
| Unit de Sitter | 3 | 3 | 3 | 15 |

The axial boosts have speed $3/5$. The sphere has $G=\mathrm{diag}(1,0,0,-1)$ with the line last. Its response changes for boosts tangent to the sphere. In Schwarzschild the static spatial sections are $(-1,-1,2)M/r^3$ with the radial axis first. The raw individual readings reverse the signs, yet both sums vanish for **every** observer by the tensor identity. A vanishing sum is compatible with measurable tidal curvature.

For the two stellar checks the script differentiates the input line element $-A^2dt^2+dr^2/f+r^2d\Omega^2$ using
$E_r=(fA''+f'A'/2)/A$, $E_\theta=E_\phi=fA'/(Ar)$, $K_{r\theta}=K_{r\phi}=-f'/(2r)$ and $K_{\theta\phi}=(1-f)/r^2$. Use $G_N=1$, surface radius one and $2M=16/25$. Outside, $f=A^2=1-2M/r$ at $r=16/9$. Inside, $f=1-2Mr^2$ and $A=(3\sqrt{1-2M}-\sqrt f)/2$ at $r=3/4$. The [constant-density interior solution](https://arxiv.org/pdf/gr-qc/0306038#page=6) gives $8\pi\rho=48/25$ and pressure $\rho/5$. The ten reconstructed entries agree with $8\pi T$ independently computed from that fluid. This checks the inversion on known solutions. Only the two symmetric models in §3 received finite-radius light-path enclosures.

### Smaller rings eventually magnify measurement error

If $|\tau^\pm|\le3\ell$ and each root has absolute error at most $\delta$, each product error is bounded by $6\ell\delta+\delta^2$. Averaging preserves that bound even with correlated errors. At known radius and with the prescribed placement,

$$
 |\widehat K_{ij}^{\rm measured}-K_{ij}|
 \le C_0\ell^2+\frac{15}{4\ell^4}(6\ell\delta+\delta^2).
$$

Here $C_0$ must control geometric remainders in the actual patch and chosen frames. Triple the bound for sums. The largest absolute row sum of the ten-observer inverse is $41/9$. The chosen twenty-row corrected inverse has factor $243541/4050$ in the stated component basis. These are sufficient error bounds for those decoders. Consistency under arbitrary root errors requires control on the scale $\delta=o(\ell^3)$ for this worst-case bound to vanish. An error in the radius term alone can also enter at order $|\delta\ell|/\ell^3$. Uncontrolled mark offsets or curvature-dependent link delays can invalidate the model.

Counting twenty free components consequently does not establish a universal twenty-parameter surcharge on [flat calibration](../paper2_chart_free/README.md). The link model, instrument preparation, derivatives across the patch and which entries must be recoverable all matter.

## 5. Equal-energy comparisons force the Einstein form locally

**The proposal to test.** At one event $p$, let the matter record of a freely falling observer be the measured energy density $e_p(u)=T_p(u,u)$. Suppose there is a public comparison that promises

$$
 e_p(u)=e_p(v)\quad\Longrightarrow\quad \mathcal A_p(u)=\mathcal A_p(v)
 \tag{1}
$$

for all future unit timelike observers. This says nothing about how the response changes between distinct energies. It does not presuppose monotonicity or a shared function across events. Equalities are useful here because they can be compared without a conversion factor between energy units and curvature units.

Passive changes of coordinates already preserve both scalars when everything transforms together. Changing the velocity relative to fixed matter creates a different experiment. Law 1 does **not** imply (1). For example, if a laboratory also distinguishes momentum flux or tidal shear, energy need not be a sufficient public record. Equation (1) asks for this sufficiency only for the scalar area response. Directional curvature readings may still differ.

### One regular energy level suffices

**Proposition.** For symmetric $T,G$ at a Lorentzian event in dimension four, (1) implies

$$
 \boxed{G=\kappa_p T-\Lambda_p g.}
$$

If $T$ is not proportional to $g$, both coefficients are unique. No diagonalizability of $T$ is needed.

**Proof.** If the energy is constant on unit timelike vectors, homogeneity and polarization on the open timelike cone make $T$ proportional to $g$. The same argument applies to $G$ by (1). Only the combined offset is identifiable in this case.

Otherwise the energy range contains an interval. Pick an interior value $e$ avoiding the finitely many roots of $\det(T+e g)=0$. Write $d$ for the common area reading at this energy. Then $A=T+e g$ is nonsingular and indefinite. The quadratic form $B=G+d g$ vanishes on an open patch of its null cone, namely the positive scalings of that timelike energy shell.

Here is the needed elementary fact. Pick a null vector in the patch and a second null vector paired nontrivially with it. In a basis adapted to this pair write $A=2xy+q(z)$ where $q$ is a nondegenerate form in the remaining two coordinates. Normalize the chosen vector to $(1,0,0)$. Write $B=a x^2+2bxy+c y^2+xL(z)+yM(z)+N(z)$ with $L,M$ linear and $N$ quadratic. Substitute $(1,-q(z)/2,z)$. The polynomial vanishes near zero, so comparing degrees $0,1,2,3,4$ gives $a=0,L=0,N=bq,M=0,c=0$. Hence $B=bA$ and $G=bT+(be-d)g$. Independence of $T,g$ proves uniqueness. $\square$

**Finite test.** For unit-density dust in its rest frame take $u=(5/4,3n/4)$ with $n=\pm e_i$ and $n=(3e_i+4e_j)/5$ for $i<j$. All nine have energy $25/16$. Their eight differences have exact rank eight on the ten symmetric components, leaving precisely the span of $T,g$. The code verifies the rank again on the optical measurements. Fewer than nine observers on a single shell cannot give eight independent scalar differences.

**What finite precision permits.** Suppose the nine true area readings on this dust shell have spread at most $D$. A measured spread $d$ and per-reading error bound $\epsilon$ from §4 give $D=d+2\epsilon$, provided the velocities and energy shell are calibrated. Write $\gamma=5/4$, $r=3/4$, $a=3/5$, $b=4/5$, and $F(n)=G((\gamma,rn),(\gamma,rn))$. The differences $F(e_i)-F(-e_i)=4\gamma r G_{0i}$ and averages $B_i=[F(e_i)+F(-e_i)]/2=\gamma^2G_{00}+r^2G_{ii}$ give

$$
 |G_{0i}|\le \frac4{15}D,\qquad |G_{ii}-G_{jj}|\le\frac{16}9 D.
$$

Eliminating the mixed time components gives, for distinct spatial indices,

$$
 2r^2ab\,G_{ij}=F(ae_i+be_j)
 +\sum_{(k,t)\in\{(i,a),(j,b)\}}
 \left[\frac{t(1-t)}2 F(-e_k)-\frac{t(1+t)}2 F(e_k)\right].
$$

The positive and negative weights each have total magnitude $6/5$. Hence $|G_{ij}|\le 20D/9$. These three bounds are sharp for unconstrained symmetric tensors. The code independently inverts the shell with $G_{00}=0$ as a choice of representative and tests all 512 corners of the unit range of readings. Neither the common reading nor the choice of representative affects these differences. The two free coefficients themselves are invisible to the spread.

### What laboratories must share to obtain common constants

At a nondegenerate site the scalar relation just proved is $\mathcal A_p(u)=\kappa_p e_p(u)+\Lambda_p$. Two sites that agree on the area reading at **two different common energies** have the same slope and intercept by subtraction. Thus a connected network of such comparisons gives a common $\kappa,\Lambda$ without any common coordinate system. This requires calibrated physical units and genuinely available comparisons. It does not require the energy values to be the same on every link. In the two-site dust check the ranks on twenty unknown entries are 16 for internal ties, 17 after one shared energy and 18 after two. The two surviving directions are a common coupling and a common offset.

At a site with $T$ proportional to $g$, one comparison to the calibrated line at its sole energy fixes the combined reading. On a connected vacuum region (1) gives $G=-\Lambda g$ and the contracted Bianchi identity makes $\Lambda$ constant. Matching to other regions needs continuity or another comparison. If $\kappa$ is already universal and $\nabla^aT_{ab}=0$, Bianchi likewise fixes $\Lambda$ on each connected smooth domain. A condition that the response strictly increases with energy would fix the positive sign of $\kappa$. Its numerical value, conventionally $8\pi G_N/c^4$ in physical units, needs an independent calibration.

If the local affine laws hold exactly but two calibrated cross-site differences are bounded by $\epsilon$ at energies $e_1\ne e_2$, subtraction bounds $|\kappa_p-\kappa_q|$ by $2\epsilon/|e_1-e_2|$ and $|\Lambda_p-\Lambda_q|$ by $\epsilon(|e_1|+|e_2|)/|e_1-e_2|$. Nearly equal reference energies give poor calibration. These bounds do not correct an unknown systematic error in the energy readings.

**Counterexample even with conservation.** Use the ultrastatic product of §1 and put $T=f\,G$, where $f$ is any smooth positive nonconstant function on the sphere, constant along the time and line directions. Here $G$ has support only in those last two directions, so $(\nabla^a f)G_{ab}=0$. Both tensors are conserved. Local equalities (1) and strict increase hold everywhere with $\kappa_p=1/f(p)$. No single pair of constants works. This is a mathematical stress assignment, with no assumed microscopic dynamics. It shows exactly what an argument relying only on local ties and conservation would miss.

There is a further ambiguity. At one event the raw observable $Q(u,u)$ is an affine transformation of $G(u,u)$ with slope $-3$ and an offset depending on the local trace. It preserves every within-site equality in (1). Specifying the area measurement and comparing different sites thus do different work.

## 6. A separate conservation argument also selects the Einstein form

A second route starts with the information available to a local rule. Suppose the geometric response $E$ is a symmetric tensor, continuously differentiable in its inputs, determined only by the metric and its first two derivatives at an event, and natural under smooth coordinate changes. It has no auxiliary fields or preferred frame. Impose the identity $\nabla^a E_{ab}=0$ for **every** smooth metric, before any matter equation is imposed.

This last requirement has a precise operational interpretation. Contract the response with a test vector field of arbitrary value and zero covariant derivative at the center. Require the net flux of that current through every shrinking regular box to be little-oh of its four-volume. By the divergence theorem its limiting flux per volume is $(\nabla^a E_{ab})v^b$. Cancellation of contributions at shared faces alone holds for any consistently assigned flux and leaves this possible bulk term untouched.

### Why the geometric response is affine in the second derivatives

The following is a dimension-four argument for the relevant case of [the Lovelock classification](https://arxiv.org/abs/1306.4354). Fix coordinates with $g=\mathrm{diag}(-1,1,1,1)$ and $\partial g=0$ at the event. Do not impose any higher normal-coordinate conditions. The 100 entries $J_{ab,cd}=\partial_c\partial_d g_{ab}$, symmetric separately in each pair, are free. For covectors $\alpha,\beta$ set

$$
 H(\alpha,\beta)_{ab,cd}=\alpha_a\alpha_b\beta_c\beta_d,\qquad
 u=\alpha\cdot x,\quad v=\beta\cdot x.
$$

1. **Conservation annihilates one direction.** Perturb the metric by $\alpha_a\alpha_b v^3/6$. The lower derivatives through order two are unchanged at the origin. Subtracting the two divergence identities therefore gives $\beta^a(DE_J[H])_{ab}=0$.
2. **A relabeling annihilates the other.** The coordinate change generated by the cubic covector $\xi_i=(\alpha_i u v^2-\beta_i v u^2)/4$ contributes $H(\alpha,\beta)-H(\beta,\alpha)$ to $J$ via $\partial_i\xi_j+\partial_j\xi_i$. The Jacobian is the identity at the point. Naturality makes $DE_J$ kill this difference. Thus $DE_J[H]$ also annihilates $\alpha^\sharp$.
3. **Four dimensions remove nonlinearities.** Integrating along a line in jet space shows that $\Delta_H E(J)=E(J+H)-E(J)$ kills both directions. The mixed difference $\Delta_{H'}\Delta_H E$ therefore kills the two directions from each pair, since the differences commute. Four generic covectors span dimension four, so the mixed difference vanishes. Continuity extends this to every pair and arbitrary step lengths. Symmetric squares span each symmetric factor, so these directions span the entire jet space. Every such increment is independent of the base point, proving affinity.
4. **Only one linear coefficient survives.** The constant Lorentz-invariant term is $b g$. For orthonormal spacelike $\alpha,\beta$, the linear part on $H$ vanishes on their plane. Invariance under the stabilizer of that pair makes it proportional to the metric on its orthogonal complement. The Einstein tensor of that jet is exactly $(g-\alpha\otimes\alpha-\beta\otimes\beta)/2$. The coefficient is common by frame invariance. Replacing $\beta$ by $\beta+t\alpha$ changes $H$ by pure gauge. A generator is $t(\alpha_i u^2v/4-\beta_i u^3/12)+t^2\alpha_i u^3/12$. Thus scaling and orthogonalization extend agreement to every spacelike pair. Polynomial dependence on $\alpha,\beta$ extends agreement from this open set to all pairs, which span.

Consequently $E=aG+b g$. The proof assumes neither initial linearity in the curvature nor polynomial dependence of the response on general jets.

### Why a universal algebraic source has a single coupling

Assume a symmetric natural response $S(g,T)$ depending differentiably only on the metric and local stress, required to be conserved for **every** conserved symmetric stress. This is stronger than conservation for one particular matter model.

In flat space probe $T=T_0+(\xi\cdot x)\,v\otimes v$ with $\xi^av_a=0$. Conservation demands $\xi^a (D_T S[v\otimes v])_{ab}=0$ for every such $\xi$. Thus $D_T S$ sends each symmetric square to a multiple of itself. A linear map with this property is scalar. Apply it to $(v+w)^{\otimes2}+(v-w)^{\otimes2}=2v^{\otimes2}+2w^{\otimes2}$ for independent $v,w$ and compare coefficients of $vv,vw+wv,ww$. All multipliers agree. Since the derivative is scalar at every $T$, each output component depends only on the corresponding input component, and the derivatives of any two components must agree for independent input values. The scalar is constant on the full stress space. Naturality fixes the remaining constant tensor, giving $S=s T+c g$.

[balance_symbol.py](balance_symbol.py) verifies curvature rank 20, Einstein rank 10, and an 80-dimensional coordinate kernel generated by cubic relabelings. It checks the contracted Bianchi identity on all 200 third-derivative basis inputs, the exchange and shear formulas on 100 spanning jets and the projection formula on a spanning set of spacelike sections. Sixteen rank-one stress probes give 192 exact constraints of rank 99 on the 100 entries of a source differential. The continuous uniqueness arguments are the proofs above.

**What is still assumed.** To get dynamics one must require $E=S$ and $a\ne0$. Then $G+\Lambda g=\kappa T$ with $\Lambda=(b-c)/a$ and $\kappa=s/a$. Neither conservation identity forces a nonzero coupling. A stress defined by varying a matter action would also require specifying the action and using its matter equations for the usual conservation argument. An arbitrary stabilization score is not automatically that action.

### A locally executable rival survives if the input includes higher derivatives

For $f(R)=R+\alpha R^2$ the [metric field tensor](https://arxiv.org/abs/1002.4928) is

$$
 E_{ab}=G_{ab}+\alpha\left[2R\,\mathrm{Ric}_{ab}-\tfrac12 R^2 g_{ab}
 +2(g_{ab}\Box-\nabla_a\nabla_b)R\right].
$$

It is covariant and identically conserved. In a Minkowski chart change only $g_{yy}$ to $1+\epsilon x^4/24$. At the origin all metrics agree through third derivatives, but $R_{,xx}=-\epsilon$ and $E_{tt}=2\alpha\epsilon$. The script verifies this distinction. This alternative cannot be excluded by saying every curvature-square theory has a spin-two ghost. Nor does [Paper 1's fixed jet problem](../../proofs/agda/Wall1/Connection.agda) identify the physical order of derivatives accessible to a gravitational response. Excluding this rival requires a substantive restriction on which records can affect the answer.

## 7. Finite capacity supplies a possible calibration only under equilibrium

For comparison, [Jacobson's entanglement-equilibrium argument](https://arxiv.org/abs/1505.04753) supplies a physical motivation for energy sufficiency in a restricted setting. Add a maximally symmetric vacuum reference, entropy proportional to area with density $\eta$ in **nats** per area, fixed-volume stationarity of total entropy, and the conformal vacuum first law for a small ball. For a smooth first variation the modular integral gives

$$
 \delta S_{\rm matter}=\frac{2\pi}{\hbar}\int_{r<\ell}
 \frac{\ell^2-r^2}{2\ell}\,\delta\langle T(u,u)\rangle\,d^3x
 =\frac{8\pi^2}{15\hbar}\ell^4\delta\langle T(u,u)\rangle+o(\ell^4).
$$

The geometric variation is $-(4\pi/15)\eta\ell^4\delta\mathcal A_p(u)+o(\ell^4)$. If these two variations cancel, then

$$
 \delta\mathcal A_p(u)=\frac{2\pi}{\hbar\eta}\delta\langle T(u,u)\rangle .
$$

For bits per area use $\eta=\eta_{\rm bits}\ln 2$. Choosing $\eta=1/(4G_N\hbar)$ reproduces $8\pi G_N$ in these units. This does not predict $G_N$. The calculation is first-order about the reference. General nonconformal theories require care, as [Casini, Galante and Myers](https://arxiv.org/abs/1601.00528) demonstrate.

A finite ceiling is an inequality. A saturated value is an equality. Stationarity under every allowed perturbation is a further condition. [Paper 0's critical sufficiency](../../papers/foundations_reality.tex) does not yield all three. A channel with spare capacity can still be sufficient. Even taking a coupling to zero leaves vacuum Weyl curvature possible, as the exterior example in §4 illustrates.

## 8. A finite example rules out a shortcut from general record costs

Can we justify (1) simply because identical energy and information content should imply equal stabilization cost? Return to the minimum-trial task from §1. Place two four-valued registers $X,Y$ in a fixed volume. One sample costs one unit. In either experiment an unobserved equiprobable label $b$ selects a row of weights. Draw $X$ uniformly and independently draw $D$ from the row divided by ten. Report $X,Y$ with $Y=X+D\bmod4$. The complete record is available to the decoder.

| Experiment | Weights for $b=0$ | Weights for $b=1$ | Optimal error, one sample | Two independent samples at the same label |
|---|---|---|---:|---:|
| A | $(1,2,3,4)$ | $(4,2,3,1)$ | $7/20$ | $11/40$ |
| B | $(3,1,2,4)$ | $(2,3,4,1)$ | $3/10$ | $1/4$ |

Both registers are individually uniform even conditioned on the label. Every additive local energy has the same expectation, including $H=X+Y$ with mean 3. The mixed **joint** distribution is identical since the column sums are $(5,4,6,5)$ in both experiments. Every conditional row is a permutation of the same weights. Thus both the conditional entropies and the single-sample mutual information agree. But the overlaps of the two conditional laws differ. [The exact enumeration](record_metric.py) sums $\tfrac12\min(P_0,P_1)$ over records. At target error $1/3$, A requires two samples and B only one.

This counterexample concerns a specified inference cost, with equal **mean** energy. It does not violate general relativity or compare two measured gravitational fields. It defeats a proposed identification of arbitrary public decoding cost with a function of energy and entropy. The response in (1) would have to select a particular physical quantity.

### A positive result identifies when the first variation forgets these differences

Change the task to lossless compression of independent records. For a finite positive law $p$, the leading ideal code length per trial in nats is $H(p)=-\sum_i p_i\ln p_i$. Indeed for blocks of length $n$ an optimal prefix code has mean length in bits between $nH(p)/\ln2$ and that value plus one, by the prefix bound and rounding the ideal lengths up. This is a different service with a specified asymptotic cost.

Fix level energies $E_i$. **The first variation of this cost depends only on the variation of mean energy for all normalized perturbations if and only if the reference law is Gibbs**, $p_i=e^{-\beta E_i}/Z$. To prove this, write $dH_p(v)=-\sum_i v_i\ln p_i$ for $\sum_i v_i=0$. This vanishes for every additional constraint $\sum_i E_i v_i=0$ precisely when $-\ln p$ lies in the span of the constant vector and $E$. Normalization gives the stated law. Conversely it gives $dH_p(v)=\beta\,d\langle E\rangle(v)$. The result allows either sign of $\beta$. If some perturbations are forbidden, the conclusion need only hold on the accessible subspace.

For $E_i=i$, $i=0,1,2,3$, [the exact check](record_metric.py) finds just 14 of 20,736 positive integer weight rows with entries from 1 to 12 that pass, exactly the geometric progressions. The laws $(8,4,2,1)/15$ and $(7,6,1,1)/15$ have identical mean energy. Along the same zero-energy tangent $(1,-2,1,0)$ the first derivative is respectively $0$ and $\ln(36/7)$.

Even at a Gibbs reference, finite changes obey $H(q)-H(p)=\beta(\langle E\rangle_q-\langle E\rangle_p)-D_{\rm KL}(q\Vert p)$. The last term reintroduces the distinguishability metric of §1 at second order. This explains how a linear energy response can coexist with different finite task costs. If applied to shrinking balls, the size dependence of the remainder must still be compared with $\ell^4$.

**Follow-up.** [Does an unbeaten continuation put public records in equilibrium?](exchange_equilibrium.md) tests whether the allowed exchanges enforce stationarity. A large, nearly saturated store of independent answers gives Gibbs statistics at a random cell under high-entropy use. A specified cell can retain a nonzero fixed-energy entropy derivative even at maximal bit capacity. Recovering the spatial weight $(\ell^2-r^2)/(2\ell)$ in §7 and showing why the response must balance measured area remain independent tests.

[Reproduction commands and scope of the older optical controls](README.md)
