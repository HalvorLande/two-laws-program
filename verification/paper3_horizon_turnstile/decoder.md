# Can a horizon read the branch? A decoder audit for Paper 3

**Result.** Two measurements of the **same received states on the same diamond** reach a 10% error target at different masses. A detector with only reflection-invariant outcomes cannot beat a coin toss. Within the coherent-state model below, a squared signal-to-noise ratio of one permits **at most 0.16604 bits** in one use. Perfect recovery requires orthogonal supports, which these states never have at finite mass. The physical sealing mass remains undetermined.

This is a supplement to [Paper 3 v1.2.0, §2](../../papers/paper_3_the_two_sides_of_the_turnstile.tex). It corrects the interpretation of the [earlier numerical window](https://github.com/HalvorLande/two-laws-program/blob/v1.1.0/papers/paper_3_the_two_sides_of_the_turnstile.tex). The [summary PDF](../../output/pdf/paper_3_decoder_audit.pdf) gives the main comparisons. [The separate area calculation](area_tail.md) proves why the coefficient near 85 depends on the geometry.

## 1. Specify the experiment before optimizing

| Quantity | Fixed in the main comparison |
|---|---|
| Source | Static weak-field uniform sphere, radius $a=50\,\mu\mathrm m$, separation $d=\Delta x=1\,\mathrm{mm}$. Vary mass at fixed size. |
| Geometry | Diamond centered at the midpoint, spatial rim $R=d$. For branch $b=0,1$ the sphere center is $z_b=(-1)^b d/2$. |
| Task | One draw of $B$, equal priors. One receiver use. Output a label, no abstention, no repeated sampling. Loss $\mathbf1_{\hat B\ne B}$. |
| Criterion | Smallest $m$ with average error at most $\epsilon=0.10$. This is an illustrative operating point. Exact one-bit recovery is a separate target. |
| Access | Only one oscillator storing a signed angular projection. The axis, branch templates and oscillator phase are known. No branch tag, source, bath or other readout is available. |
| Coupling and noise | Conditional coherent displacement, then pure loss into vacuum with intensity transmission $\eta$. Vacuum variance of $X=A+A^\dagger$ is one. Input calibration $\nu L_P/R$ per unit of $X$. Set $\eta=\nu=1$ in the comparison. |

The two source configurations define a discrimination experiment. Treating their label as classical for this test leaves open the evolution of a coherent superposition. An engineered oscillator is an explicit example of an accessible subsystem. GR has supplied neither this oscillator nor its state preparation.

### One signed geometric observable

Write $\mu=\cos\vartheta$, $z_0=d/2$ for the positive offset and $r_g=Gm/c^2$. Enclosure of both spatial supports requires $R\ge z_0+a$. At the reference size the geometric minimum is $0.55d$ and the historical tight prescription gives $0.60d$. We use $R=d$ throughout the primary comparison. The historical diffraction ratio cancels $R$, and a decreasing strain proxy attains its maximum at whatever lower endpoint was imposed.

On the exterior rim [the linearized screen component](causal_diamond_exact.py) is

$$
C_{11}^{(b)}(R,\mu)=-\frac{3r_g z_0^2(1-\mu^2)}
 {(R^2+z_0^2-2R z_b\mu)^{5/2}}.
$$

For $\langle f,g\rangle=\tfrac12\int_{-1}^1 fg\,d\mu$, choose $u_3=\mu(1-\mu^2)/\sqrt{8/105}$ of unit norm and set $h_b=R^2\langle C_{11}^{(b)},u_3\rangle$. This uses a **single screen component** with its sign. The factor $R^2$ makes $h_b$ dimensionless.

To evaluate the projection, expand the exterior potential as $-Gm\sum_{\ell\ge0}(z_b/R)^\ell P_\ell(\mu)/R$. Applying $(1-\mu^2)\partial_\mu^2$ and dividing by $c^2 R^2$ gives $C_{11}$. The monopole and dipole vanish. Even multipoles cancel in the branch difference. The associated Legendre functions of order two are orthogonal, with $P_3^2=15\mu(1-\mu^2)$ in associated-function notation. Thus the projection extracts exactly the first surviving odd mode even at finite exterior radius,

$$
h_1=-h_0,\qquad h_1-h_0=\frac{15}{4}\sqrt{\frac{8}{105}}\,\frac{r_g}{R}\left(\frac dR\right)^3
=\sqrt{\frac{15}{14}}\,\frac{r_g}{R}\left(\frac dR\right)^3 .
$$

The fixed-source calculation omits apparatus recoil and switching. For an isolated experiment one must include the apparatus. [Belenchia et al., pp. 6–7](https://arxiv.org/pdf/1807.07015#page=6) discuss how conservation of center of mass removes a gravitational dipole from their experiment. Here the angular operator itself kills the dipole and reflection cancels the quadrupole in the difference.

### From a classical mean to a density matrix

Prepare $|\alpha_b^{\rm in}\rangle$ with $\alpha_b^{\rm in}=h_b/(2\nu L_P/R)$. Mix the mode with a vacuum environment on a beam splitter of transmissivity $\eta$ and discard the environment. A coherent input gives a product of coherent outputs with amplitudes $\sqrt\eta\,\alpha_b^{\rm in}$ and $\sqrt{1-\eta}\,\alpha_b^{\rm in}$ up to a bath phase. With $m_P=\sqrt{\hbar c/G}$ and $L_P=\sqrt{\hbar G/c^3}$ the receiver sees

$$
\rho_b=|\psi_b\rangle\langle\psi_b|,\quad
|\psi_b\rangle=|t_b s/4\rangle,\quad
t_b=2b-1,\quad
s=\frac{\sqrt\eta\,(h_1-h_0)}{\nu L_P/R}
=\underbrace{\frac{\sqrt\eta}{\nu}\sqrt{\frac{15}{14}}\left(\frac dR\right)^3}_{g}\frac{m}{m_P}.
$$

Here $s$ is the **full difference** of the two $X$ means in units of one conditional standard deviation. The noise scale is an imposed transducer calibration. In particular this derivation does not evaluate a vacuum curvature two-point function on a sharp null surface. Such a calculation would need physical smearing, a reference system, a coupling and a specified field state.

## 2. Optimize each allowed class on those states

For a positive operator-valued measure (POVM) $E$, set $p_b(y)=\operatorname{tr}(E_y\rho_b)$, with densities for continuous measurements. The best decision for each outcome chooses the larger likelihood. Its risk is $\tfrac12\int\min(p_0,p_1)$ and the information before any binning is

$$
I(B;Y)=\frac12\sum_b\int p_b(y)\log_2\frac{2p_b(y)}{p_0(y)+p_1(y)}\,dy.
$$

**Reflection-invariant effects.** Let $P=(-1)^{A^\dagger A}$ exchange the two states. If $P E_y P=E_y$ outcome by outcome, then $p_0(y)=p_1(y)$ for every $y$. For example, number counting gives a Poisson law of mean $s^2/16$ in both branches. The minimum error is $1/2$ and $I=0$. A symmetric apparatus may still keep a signed record if reflection *exchanges* its two outcomes. Only the restriction to invariant effects forces blindness. An invariant scalar area readout with reflection-symmetric noise has this problem.

**One quadrature and arbitrary classical processing.** A linear phase-sensitive receiver reads $X_\theta=Ae^{-i\theta}+A^\dagger e^{i\theta}$ via the quadrature spectral measure. Its Born density is

$$
p_b(x)=|\langle x_\theta|\psi_b\rangle|^2
=\phi(x-t_b s\cos\theta/2),
$$

where $\phi,\Phi$ are the standard normal density and CDF. The log likelihood ratio is $s x\cos\theta$. The largest separation is at $\theta=0$ up to sign, and the optimum decision is the sign of $x$. Thus $e_X=\Phi(-s/2)$. All other quadratures follow by attenuation and independent Gaussian noise. Even randomizing the angle cannot help. The full analog record gives

$$
I_X=1-\mathbb E_{Z\sim N(0,1)}
  \log_2(1+\exp(-s^2/2-sZ)).
$$

**All POVMs on the received mode.** This is the best possible one-shot decision with arbitrary coherent processing. In the even/odd superposition basis of the two states, with $c_*=\langle\psi_0|\psi_1\rangle=e^{-s^2/8}$, the states and the optimal effects are

$$
\psi_b=\begin{pmatrix}\sqrt{(1+c_*)/2}\\ t_b\sqrt{(1-c_*)/2}\end{pmatrix},
\qquad
E_y=\frac12\begin{pmatrix}1&t_y\\t_y&1\end{pmatrix},\quad y=0,1 .
$$

Split the unoccupied complement equally. At $s=0$ the states coincide and a coin suffices. Any POVM followed by a decision reduces to two effects. Maximizing success amounts to maximizing $\operatorname{tr}[E_1(\rho_1-\rho_0)]$ over $0\le E_1\le1$. The eigenvalues are $\pm\sqrt{1-c_*^2}$, so the positive projector achieves the maximum. Direct substitution gives

$$
p_b(y)=\frac{1+t_y t_b\sqrt{1-c_*^2}}{2},\qquad
e_H=\frac{1-\sqrt{1-e^{-s^2/4}}}{2}.
$$

Both decisions give binary symmetric channels with diagonal $1-e$ and off-diagonal $e$. These errors agree with the coherent-signal formulas of [Takeoka and Sasaki](https://arxiv.org/pdf/0706.1038#page=1) at $|\alpha|=s/4$. Their Gaussian receiver result gives a wider operational justification for the linear benchmark. The availability of either receiver on a gravitational horizon remains a separate premise.

## 3. How much information is available?

**The optimum above also maximizes the full mutual information in this binary pure-state experiment.** Here is a proof that allows arbitrarily many outcomes. Let $w=(p_0+p_1)/2$, $t=2\sqrt{p_0 p_1}/(p_0+p_1)$ where $w>0$, and $h_2$ be binary entropy in bits. Completeness and Cauchy–Schwarz for each positive effect give

$$
c_*\le\int|\langle\psi_0|E_y|\psi_1\rangle|\,dy
\le\int\sqrt{p_0p_1}\,dy=\mathbb E_w t .
$$

The conditional entropy is $\mathbb E_w f(t)$ with $f(t)=h_2((1-\sqrt{1-t^2})/2)$. This function is increasing and convex. For $u=\sqrt{1-t^2}$, $f''(t)=(\operatorname{atanh}u-u)/(u^3\ln2)\ge0$ in the interior. Jensen's inequality yields $H(B\mid Y)\ge f(c_*)$. The two projectors above attain equality with constant $t=c_*$. Therefore $I_{\rm acc}=1-h_2(e_H)$. This argument makes no such identification for arbitrary mixed states.

| Measurement at $s^2=1$ | Minimum error | Information retained (bits) |
|---|---:|---:|
| Invariant effects | 0.500000 | 0 |
| Aligned quadrature, sign retained | 0.308538 | 0.108522 |
| Aligned quadrature, full real value retained | 0.308538 | 0.160747 |
| Optimal unrestricted POVM | 0.264841 | 0.166036 |

One full bit requires $H(B\mid Y)=0$, hence disjoint outcome supports up to null sets. The nonzero overlap at every finite $s$ forbids this. Postselecting only successful trials would change the task. For a binary symmetric decision at 10% error the information is $1-h_2(0.10)=0.531004$ bits.

### Sensitivity at fixed geometry and state preparation

For $0<\epsilon<1/2$ and $g>0$, inversion gives the minimum masses

$$
m_H=\frac{2m_P}{g}\sqrt{-\ln[4\epsilon(1-\epsilon)]},
\qquad m_X=\frac{2m_P}{g}\Phi^{-1}(1-\epsilon).
$$

| Error target | All POVMs ($\mu\mathrm g$) | One quadrature ($\mu\mathrm g$) |
|---:|---:|---:|
| 25% | 22.56 | 28.36 |
| 10% | 42.51 | 53.89 |
| 5% | 54.19 | 69.17 |
| 1% | 75.57 | 97.83 |
| 0% | No finite mass | No finite mass |

At 10% the required separations are 2.02154 and 2.56310. The second threshold is **26.79% higher**, independent of a common gain. Invariant effects have no threshold below 50% error. For $R=d$ the old example masses $2.36$ and $21.8\,\mu\mathrm g$ give unrestricted errors about 47.2% and 25.7%.

Vary one input at a time. Halving the transmitted amplitude ($\eta=1/4$) doubles both masses. Total loss gives identical states. Changing $R$ alone with the same calibration law multiplies the masses by $(R/d)^3$ relative to the reference. At $R=0.60d$ the 10% pair becomes $(9.18,11.64)\,\mu\mathrm g$. At $R=2d$ it becomes $(340.04,431.14)\,\mu\mathrm g$. Any selection of a domain for $R$ or a radius-dependent calibration is additional physics.

## 4. Can the old area calculation itself be used?

The [historical SNR table](verify_snr_cutoff.py) uses 85 as input. The [area proof and independent quadrature](area_tail.md) give two different limits for the original quadratic functional, with $z=d/(2a)$ and $D=R/a$,

$$
K(z,z+\lambda)=\frac{\pi}{2}\ln z+O_\lambda(1)
\quad(\lambda\ge1\ \text{fixed}),\qquad
K(z,\kappa z)\sim9\pi(\kappa-1)^2 z^2
\quad(\kappa>1\ \text{fixed}).
$$

The large lever arm formula cannot be extrapolated to fixed clearance. In particular $K(z,z+2)$ passes through 85 and keeps growing. Both branches have equal scalar area by reflection. The quadratic proxy squares a difference of directional shears, which requires **both** templates. The difference between two squared norms would instead vanish.

**A second, explicitly different encoding.** Give the area proposal a direct operational interpretation by granting access along the cone to one matched mode. In physical units define real templates in $L^2(dr\,d\Omega)$ by

$$
v_b(r,\Omega)=\sqrt{\frac{Rr(R-r)}{2L_P^2}}\,\sigma_{11}^{(b)}(r,\Omega),
\quad
u=\frac{v_1-v_0}{\|v_1-v_0\|}.
$$

The unit vector uses the known geometry and cancels the overall mass. It is odd under reflection. For the true branch the receiver reads only $\langle u,v_b\rangle$, after subtracting any known common offset. Cauchy–Schwarz makes $u$ optimal among unit linear filters **if** the noise variance is the same in that norm. Postulate that these projections give the coherent pointer's $X$ means with unit conditional variance and $\eta=1$. Interchanging the two radial integrals as in the area proof gives exactly

$$
s^2=\|v_1-v_0\|^2=K(z,D)(m/m_P)^2 .
$$

This realizes the most direct SNR interpretation of the proxy through a *signed* observable. The assumed noise metric and the ability to combine the distributed signal coherently supply new physical input. The quadrature and unrestricted receivers are optimized on the same state pair **within each row**.

| $d/a$ | $R/a$ | Calculated $K$ | $s=1$ mass | 10% all POVMs | 10% quadrature |
|---:|---:|---:|---:|---:|---:|
| 20 | 20 | 2210.246 | 0.463 | 0.936 | 1.187 |
| 20 | 12 | 74.396 | 2.523 | 5.101 | 6.467 |
| 250 | 127 | 85.517 | 2.354 | 4.758 | 6.032 |

Masses are in $\mu\mathrm g$. The last line explains the old $2.36\,\mu\mathrm g$ scale. Even granting that encoding, it is a **unit separation** scale. The 10% masses multiply it by the same 2.02154 and 2.56310 as before. Compare the first row with §3 to isolate the effect of changing the mode and calibration at exactly the same geometry. A growing integral by itself grants no additional physical access.

## 5. How little can a strain record determine?

Now **relax the state assumption**, holding the entire $X$-channel fixed. Even within coherent states, amplitudes $t_b(1+i q)s/4$ give exactly the original $p_b(x)$ at every $q$, while the unrestricted error becomes $e_H(s\sqrt{1+q^2})$. The missing conjugate displacement carries extra signal and costs energy.

**Sharp marginal-only bound.** Over arbitrary one-mode density operators consistent with $p_b(x)=\phi(x-t_b s/2)$, with no energy or preparation constraints, the range of the optimal one-shot error is the whole interval $[0,e_X]$. The sign measurement proves the upper bound. Two constructions in $L^2(\mathbb R,dx)$ attain the endpoints.

1. Choose wavefunctions $\psi_0=\sqrt{p_0}$ and $\psi_1=\sqrt{p_1}\exp(2\pi i\Phi(x))$. Their overlap is $e^{-s^2/8}\int\phi(x)\exp(2\pi i\Phi(x))\,dx=0$ by substitution. The phase stores additional information invisible to $X$.
2. Let $q_0(x)=\min(p_0(x),p_1(x))$, $\chi=\sqrt{q_0}$ and $r_b=\sqrt{p_b-q_0}$. The mixed states $\rho_b=|\chi\rangle\langle\chi|+|r_b\rangle\langle r_b|$ have trace one and the required diagonals. The common term cancels and the residuals have disjoint supports. Hence $\tfrac12\|\rho_0-\rho_1\|_1=1-\int q_0$ and the minimum error is $\tfrac12\int q_0=e_X$.

Convex interpolation preserves the densities, and the trace distance varies continuously. These examples establish an identifiability result. They carry no claim of admissibility for gravitational vacua. In particular the sharp residual construction imposes no finite-energy constraint. At $s=1$ identical full analog data can coexist with optimal errors anywhere from zero to 30.85% if the state model is unspecified.

## 6. What would make this a prediction?

There are two logically distinct requirements.

1. **A physical recording channel.** Derive a relational, spacetime-smeared observable for a source plus support apparatus and a finite collection time. Compute its two conditional displacements, conjugate correlations and noise from an interaction and a field state. Identify which phases, memories and collective measurements the boundary can actually use. For classical Gaussian records with a common nonsingular covariance $N$ the squared optimal linear separation is $s^2=\Delta h^\top N^{-1}\Delta h$. The area weighting would need to follow from this inverse covariance on the source differences. A scalar noise scale alone does not supply that metric.
2. **A reason for irreversible commitment.** In a controlled unitary model $|b\rangle|0\rangle\mapsto|b\rangle|\psi_b\rangle$, discarding the ideal pointer multiplies the branch coherence by $\langle\psi_1|\psi_0\rangle$. At the 10% Helstrom operating point this factor is still $0.6$. If both systems stay accessible, the inverse unitary restores their input. Local trace-preserving processing of an already separated pointer leaves the unconditional source marginal unchanged. With extra loss one must include the bath overlap too. A detector's ability to guess the label and a law that makes a public record irreversible are separate statements.

The near-term physical test is whether a specified causal detector's noise covariance actually realizes the relative-shear norm in §4 and whether it can retain its odd sign. Until these questions and a loss criterion are fixed, the original $2.4$–$22\,\mu\mathrm g$ interval cannot serve as an upper or lower bound on autonomous sealing.

**Follow-up.** A [finite gravitational detector](tidal_channel.md) now gives one explicit channel. Its vacuum covariance has frequency and baseline dependence. The [recovery analysis](record_recovery.md) separates recording from irreversible loss, and [the source calculation](escaped_radiation.md) treats free radiation without probes.

## Reproduction

From the repository root with Python and NumPy, run

~~~sh
python verification/paper3_horizon_turnstile/verify_decoder.py
python verification/paper3_horizon_turnstile/verify_area_tail.py
~~~

[The decoder checks](verify_decoder.py) independently integrate both exact branches on the rim, compute Born probabilities from the effects, integrate the analog densities, compare the spectral optimum, invert each risk and test both marginal-only constructions. [The area checks](verify_area_tail.py) integrate the signed shear before squaring, refine the quadrature and test both limits. Both run under [the default verification suite](../../verify_all.py). Passing these checks tests the specified models and numerical implementations. It does not validate the proposed coupling to gravity.

To regenerate the [two-page brief](../../output/pdf/paper_3_decoder_audit.pdf), install the optional package `reportlab>=4` and run `python verification/paper3_horizon_turnstile/render_decoder.py`. The numerical checks do not depend on ReportLab.
