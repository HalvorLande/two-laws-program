# Derivation and simulation of the public-ledger capacity transition

## Result in one line

Conditional on the HUZ closed-universe observer code and the Internal Record
Actualization Axiom, the natural second-Renyi ledger-capacity proxy is

\[
C_2(K)=-\log_2\!\left(2^{-K}+2^{-n_p}+2^{-n_g}\right),
\]

where \(K\) is the entropy in prospective independent records, \(n_p\) is the
observer pointer's Renyi-2 entropy in bits, and
\(n_g=\log_2(Z_1^2/Z_2)\) is the gravitational Renyi-2 bottleneck in bits.  It
has a smooth crossover at

\[
K_{\rm cap}
=-\log_2(2^{-n_p}+2^{-n_g})
=\min(n_p,n_g)-\log_2\!\left(1+2^{-|n_p-n_g|}\right).
\]

For equal channels, \(n_p=n_g=n\), this leading model gives
\(K_{\rm cap}=n-1\).  This is a soft-min effect from adding two equal purity
floors.  It is not a universal one-bit law of gravity.

## 1. Imported structure

Harlow, Usatyuk, and Zhao construct an observer-relative real quantum code in a
closed universe.  Their equation (4.5) gives the exact simple Haar-orthogonal
average purity.  Equations (4.18)-(4.19) add the gravitational saddle and give,
to leading order,

\[
\overline{P_2}
=e^{-S_2(\chi)}+e^{-S_2(\omega)}+\frac{Z_2}{Z_1^2}
+\text{product and higher-order terms}.
\]

Here the bar denotes the code/path-integral average.  Define

\[
B_2=\log\frac{Z_1^2}{Z_2},\qquad
n_p=\frac{S_2(\omega)}{\ln2},\qquad
n_g=\frac{B_2}{\ln2}.
\]

The paper establishes an effective observer code and a capacity-like entropy.
It does **not** define a Two-Law public event, an append-only ledger, or an event
extractor \(\mathcal Q_p\).

Primary source: Harlow, Usatyuk, and Zhao,
[*Quantum mechanics and observers for gravity in a closed universe*](https://arxiv.org/abs/2501.02359),
v2 (2025), especially equations (4.5), (4.18), (4.19), and Appendix B.

## 2. Record specialization

Let a candidate actualization carry \(K\) independent balanced binary record
bits.  Before actualization its reference reduction is maximally mixed on
\(m=2^K\) alternatives:

\[
\chi_{M'}=\frac{I_m}{m},\qquad
a:=\operatorname{Tr}\chi_{M'}^2=2^{-K}.
\]

Write the pointer and gravitational purity floors as

\[
b=2^{-n_p},\qquad c=2^{-n_g}.
\]

The leading three-saddle law is therefore

\[
\boxed{\overline{P_2(K)}=a+b+c}.
\]

This formula requires balanced independent alternatives, large entropies, and
fixed pointer/bottleneck resources.  For correlated or biased histories,
\(K\) must be replaced by \(S_2(\chi)/\ln2\).

## 3. Capacity and transition

Define the annealed effective record dimension and its bit capacity by

\[
D_{\rm eff}(K)=\frac1{\overline{P_2(K)}},\qquad
C_2(K)=\log_2D_{\rm eff}(K).
\]

With

\[
F=b+c,\qquad D_{\rm cap}=F^{-1},\qquad
K_{\rm cap}=\log_2D_{\rm cap},
\]

straight algebra gives

\[
D_{\rm eff}(K)=\frac{2^KD_{\rm cap}}{2^K+D_{\rm cap}},
\]

and

\[
\boxed{
C_2(K)=K-\log_2\!\left(1+2^{K-K_{\rm cap}}\right)
}.
\]

The continuous marginal capacity is logistic:

\[
\boxed{
\frac{\partial C_2}{\partial K}
=\frac1{1+2^{K-K_{\rm cap}}}
}.
\]

It falls from one retained bit per proposed bit to zero, and equals \(1/2\) at
\(K=K_{\rm cap}\).  The discrete backward increment is

\[
\eta_K=C_2(K)-C_2(K-1)
=\log_2\frac{F+2^{1-K}}{F+2^{-K}}.
\]

At \(K=K_{\rm cap}\), this discrete quantity is
\(\log_2(3/2)\simeq0.58496\), not \(1/2\).  Confusing the derivative and the
one-bit difference would create a false numerical claim.

The asymptotic regimes are

\[
C_2(K)\simeq
\begin{cases}
K,&K\ll K_{\rm cap},\\
K_{\rm cap},&K\gg K_{\rm cap}.
\end{cases}
\]

Thus the transition is not a discontinuous shutdown.  It is a Page-like
crossover from an unsaturated ledger to a saturated one.

## 4. Structured finite-dimensional correction

The real contractions listed in HUZ Appendix B motivate a structured code with

\[
A\in\mathbb R^{p\times g},\qquad
B\in\mathbb R^{g\times m},\qquad V=AB,
\]

where \(p=2^{n_p}\), \(g=2^{n_g}\), and \(m=2^K\).  For independent real
Gaussian entries, the nine Wick contractions give the ratio of moments

\[
\frac{\mathbb E\,\operatorname{Tr}(V^TVV^TV)}
     {(\mathbb E\,\operatorname{Tr}V^TV)^2}
=a+b+c+ab+ac+bc+3abc.
\]

Equivalently,

\[
P_{2,\rm Wick}(K)=A_0+L2^{-K},
\]

with

\[
A_0=b+c+bc,\qquad L=1+b+c+3bc.
\]

This yields

\[
C_{2,\infty}^{\rm Wick}=-\log_2A_0,
\qquad
K_\times^{\rm Wick}=\log_2\frac{L}{A_0}.
\]

Two quantities must not be conflated at finite dimension:

\[
\frac{\mathbb E X}{(\mathbb E Y)^2}
\ne
\mathbb E\frac{X}{Y^2}.
\]

The left side is the Wick/path-integral moment ratio.  The right side is the
mean purity of a normalized code in each Monte Carlo realization.  They
converge as normalization fluctuations concentrate, but they differ visibly
for small \(m,p,g\).  The output reports both.

## 5. Operational public seals

Capacity alone is not yet an event extractor.  To make the bridge testable,
normalize the \(m\) columns of \(V\) to codewords \(|\psi_i\rangle\).  Call the
candidate history **Born-weighted \(\varepsilon\)-publicly sealable** when a
POVM \(\{M_i\}\) on the internal record satisfies

\[
P_{\rm succ}=\frac1m\sum_{i=1}^m
\langle\psi_i|M_i|\psi_i\rangle\ge1-\varepsilon.
\]

This definition is new bridge content.  It turns the phrase "available to the
observer" into a decoding certificate.

The structured matrix has rank at most

\[
r=\min(p,g).
\]

For any POVM and equiprobable pure codewords,

\[
P_{\rm succ}
\le\frac1m\sum_i\operatorname{Tr}M_i
=\frac rm,
\]

with the trivial cap at one.  Hence

\[
\boxed{P_{\rm succ}^{\rm opt}\le\min(1,2^{\min(n_p,n_g)-K})}.
\]

This is a rigorous dimension bound.  The simulation also evaluates the
pretty-good measurement (PGM), which is a constructive lower bound on optimal
success.  No arbitrary \(\varepsilon\) is selected: choosing the physical
sealing tolerance remains additional bridge content.

## 6. Reproducible simulation

The simulation uses real, not complex, random matrices.  This matters because
HUZ use Haar orthogonal codes and their real fourth moment contains the extra
transpose contraction.

There are two numerical models.

### Exact one-stage control

Draw a real Gaussian \(p\times m\) matrix \(G\) and normalize its vectorization.
This is exactly a Haar-real sphere sample.  The mean reduced purity is

\[
\boxed{\mathbb E P_2=\frac{m+p+1}{mp+2}}.
\]

The control tests random-number generation, normalization, and purity
calculation independently of the gravity surrogate.

### Structured bottleneck

Draw independent real Gaussian \(A\) and \(B\), form \(V=AB\), and measure

\[
P_2=\operatorname{Tr}\left(
\frac{V^TV}{\operatorname{Tr}V^TV}
\right)^2.
\]

For each grid point the runner reports mean purity, annealed and quenched
capacities, the Wick ratio-of-moments estimator, PGM success, standard errors,
and the rank bound.

The default run uses

\[
n_p=n_g=5,\quad K=1,\ldots,9,
\]

with 800 trials per one-stage point, 400 trials per structured point, and seed
`250102359`.

## 7. Numerical result

For the default equal-channel case:

\[
K_{\rm cap}^{\rm leading}=4.0000,\qquad
C_{2,\infty}^{\rm Wick}=3.97763,\qquad
K_\times^{\rm Wick}=4.06907.
\]

The exact one-stage Monte Carlo means are all within 2.24 standard errors of
their finite-size Haar-real predictions.  The structured ratio-of-moments
estimates are all within 1.22 standard errors of the Appendix-B Wick formula.
The independent normalized-code curve approaches the predicted plateau.

Selected structured-code results are:

| \(K\) | annealed \(C_2\) (bits) | mean PGM success | rank upper bound |
|---:|---:|---:|---:|
| 2 | 1.6501 | 0.9542 | 1.0000 |
| 3 | 2.3773 | 0.8932 | 1.0000 |
| 4 | 2.9630 | 0.7779 | 1.0000 |
| 5 | 3.3791 | 0.5721 | 1.0000 |
| 6 | 3.6481 | 0.3303 | 0.5000 |
| 9 | 3.9377 | 0.0456 | 0.0625 |

The capacity crossover and high-fidelity sealing threshold are therefore not
the same number.  At the entropy crossover, many histories remain partially
distinguishable; a stringent public seal must operate below it.  For example,
in this finite run the PGM remains above 95% through \(K=2\), but not through
\(K=3\).  That statement is decoder- and tolerance-dependent, unlike the
analytic capacity curve.

## 8. What has and has not been derived

### Derived, conditional on HUZ

- the two-floor purity law;
- the harmonic-sum effective dimension;
- the logistic marginal-capacity transition;
- the soft-min crossover and the equal-floor \(n-1\) result;
- the structured Wick corrections;
- a rigorous rank bound on simultaneous record decoding.

### Added bridge definitions

- identifying actualized histories with append-only public-ledger entries;
- interpreting \(C_2\) as a retained public-record capacity proxy;
- defining an \(\varepsilon\)-public seal by an internal decoding certificate;
- requiring saturation to return "unsealed" or a declared lossless abstraction,
  rather than manufacturing mutually inconsistent public facts.

### Still open

- deriving the physical tolerance \(\varepsilon\);
- deriving which sufficient statistic is retained when raw records are
  compressed;
- proving that the actual Two-Law extractor \(\mathcal Q_p\) implements the
  PGM or an optimal decoder;
- replacing the real-Gaussian structured surrogate with a full regulated
  gravitational path-integral calculation;
- determining whether \(n_p\) and \(n_g\) can be independently measured in a
  physical observer.

The strongest defensible conclusion is therefore conditional: the upgraded
theory predicts the *shape and location of a record-capacity crossover once the
two Renyi-2 resource entropies are specified*.  It does not yet predict those
entropies or uniquely derive the public-event extractor.
