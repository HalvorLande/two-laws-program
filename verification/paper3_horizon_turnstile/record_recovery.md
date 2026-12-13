# When does a gravitational record prevent reversal?

The [finite tidal detector](tidal_channel.md) gives two conditional states and an optimal readout. Now keep the source in a coherent superposition. The operational question is whether a laboratory can deterministically restore **any unknown source qubit**, even one entangled with a reference. Recreating a known fringe is a weaker task. We allow arbitrary coherent control of the source and the retained systems, including the branch phase reference, with no postselection. The results are upper limits on what a more constrained laboratory can recover.

**Criterion.** Exact recovery is possible precisely when the inaccessible systems, taken *jointly*, have identical conditional density matrices for the two source labels. Full loss of recoverable phase requires orthogonal inaccessible supports. Between those endpoints the loss is partial. A record is irreversible here relative to an explicitly specified set of operations and a recovery region.

## 1. Exact optimization over all deterministic recoveries

For a path-preserving isometry write

$$
|b\rangle_S\longmapsto |b\rangle_S |D_b\rangle_{AE},\quad
X=\operatorname{tr}_E |D_0\rangle\langle D_1|,\quad
\tau_b=\operatorname{tr}_A|D_b\rangle\langle D_b|.
$$

$A$ is everything the lab retains besides the path, and $E$ comprises all inaccessible systems, including purifiers of any initially mixed noise. Use **root fidelity** for two states, $F_r(\tau_0,\tau_1)=\|\sqrt{\tau_0}\sqrt{\tau_1}\|_1$. The optimal recovery factor and entanglement fidelity are

$$
\boxed{\lambda=\|X\|_1=F_r(\tau_0,\tau_1),\qquad
F_{\rm rec}=\frac{1+\lambda}{2}.}
$$

Here $F_{\rm rec}$ is the overlap with the original pure Bell state, without a square root. The same optimum holds for worst-case input overlap including arbitrary reference systems.

* **Upper bound.** Feed half a Bell pair into the channel. In the final Bell overlap the two diagonal terms are at most one each before the common factor $1/4$. Each coherence term is at most $\||0\rangle\langle1|\otimes X\|_1=\|X\|_1$ by trace norm contraction under any completely positive trace-preserving recovery. This contraction follows by duality from the operator norm contraction of its unital completely positive adjoint.
* **Attainment.** A controlled polar unitary on $A$ aligns the two purifications, so the off-diagonal multiplier after discarding $A$ is $\max_U|\operatorname{tr}(UX)|=\|X\|_1$. This is [Uhlmann's characterization of fidelity](https://cs.uwaterloo.ca/~watrous/TQI-notes/TQI-notes.04.pdf). Restrict to the occupied finite spans in the examples below, or allow an auxiliary system. For any pure source-reference input with path weights $p,1-p$, the resulting overlap is $1-2p(1-p)(1-\lambda)$, minimized at $p=1/2$.

In particular, if an observer using only $E$ can decode the path at error $\epsilon\le1/2$, then $\lambda\le2\sqrt{\epsilon(1-\epsilon)}$. Apply fidelity monotonicity to the two decision outcomes, then Cauchy–Schwarz with the two conditional error rates. At 10% error the lab has $F_{\rm rec}\le0.8$. This bound concerns a readable record **outside** lab control.

## 2. A detector can be readable while the source remains recoverable

For now hold the source stationary and isolate radiation produced by the detector. Use the [notation of the channel](tidal_channel.md). The joint state of the retained logical probe $D$ and its outgoing TT modes $G$ is

$$
|D_b\rangle_{DG}=\frac{1}{\sqrt2}
 \sum_{z=\pm1}e^{-i s_b z\varphi/2}|z\rangle_D|\beta_z\rangle_G,
\quad \langle\beta_-|\beta_+\rangle=v=e^{-x^2/2}.
$$

Common displacements and known phases have been removed. The reduced state of $G$ is $\tfrac12\sum_z|\beta_z\rangle\langle\beta_z|$, independent of $b$. Therefore $\lambda=1$ with only $G$ lost.

There is an explicit reversal. Measure the probe generator $Z$, obtaining a fair sign $z$ independent of $b$. Multiply each path amplitude by $e^{i s_b z\varphi/2}$. The residual field then depends only on $z$, and the unknown input and its reference are restored for every outcome. This is an example of [measurement-assisted correction](https://arxiv.org/abs/quant-ph/0209025). The protocol uses the generator instead of first making a permanent copy of the incompatible $Y$ readout. It restores the source without resetting the field.

If both $D$ and $G$ are inaccessible the multiplier is $|\langle D_1|D_0\rangle|=|\cos\varphi|$. The same cosine gives the source's uncorrected visibility in this ideal stage. Local trace-preserving processing of $D$ alone leaves the unconditional source state unchanged.

## 3. Let the measured outcome leave as a gravitational wave

A second apparatus writes a coherent copy of the logical $Y$ eigenvalue $y=\pm1$ into initially empty modes $C$. Bring the logical probe under joint control in the common future of the two stations. Use the isometry

$$
|y\rangle_Y|0\rangle_C\longmapsto |y\rangle_Y|c_y\rangle_C,\qquad
\langle c_-|c_+\rangle=\kappa\in[0,1].
$$

Only the orthogonal $Y$ basis is copied. The two outgoing wave packets need not be orthogonal. Discarding $C$ dephases the probe in the $Y$ basis. **Every probability for the $Y$ readout is unchanged**, including its optimal error in this experiment.

### A physical implementation within the same effective theory

Use a further quadrupole station on the symmetry axis with the [conserved stress](tidal_channel.md) controlled by $Y$. Orient its trace-free tensor along $D_w=(e_x e_x^\top-e_y e_y^\top)/\sqrt3$. It has the same squared norm $2/3$ as the previous axial tensor. Its azimuthal dependence has order two. By rotational symmetry its radiation is orthogonal to the axial radiation of the probes and the source. Explicitly, for $P=I-\mathbf n\mathbf n^\top$, the mixed polarization sum $2\operatorname{tr}(PDPD_w)-\operatorname{tr}(PD)\operatorname{tr}(PD_w)$ averages to zero in azimuth at every polar angle. Time shifts and translations along the axis preserve the orthogonality. Complete angular collection or loss of these mode sectors is assumed here.

The static axial field gives no relative writer phase on axis. A single station of strength $q_w$ with the same aperture and pulse shape has the auto variance $N(0)$ by isotropy. Driving the field with opposite signs gives

$$
N_w=\|\alpha_{C,+}-\alpha_{C,-}\|^2
      =(q_w T/\hbar)^2N(0),\qquad
\kappa=e^{-N_w/2}.
$$

For the reference eight-box pulse $q_w=1.16998\times10^{-17}\,\mathrm{kg\,m^2}$ gives $\kappa=1/2$. This is an actively driven example. Recovering all outgoing packets restores the possibility of undoing the write. Complete copying $\kappa=0$ is a limiting case for coherent radiation. It can also describe an ideal orthogonal memory. Multiple independently emitted packets conditioned on the same $y$ multiply their overlaps. They need not supply independent draws of $b$.

### What is lost, exactly?

With $Y$ the logical Pauli matrix, use $X_D,Z_D$ for the other two. Tracing only the first field gives the cross operator

$$
X_{\rm before}=\tfrac12[\cos\varphi\,I+vX_D-i\sin\varphi\,Z_D].
$$

Tracing the copy as well multiplies both $X_D$ and $Z_D$ by $\kappa$. The squared trace norm of the resulting matrix $B$ is $\operatorname{tr}(BB^\dagger)+2|\det B|$, with $4\det B=\cos^2\varphi+\kappa^2(\sin^2\varphi-v^2)\ge0$. This gives the third row below. When only $C$ is lost, its two states are mixtures of $|c_y\rangle$ with weights $[1+y s_b v\sin\varphi]/2$. The two-state fidelity formula gives the second row.

| Inaccessible set | Optimal $\lambda$ |
|---|---:|
| First field $G$ only | $1$ |
| Outcome copy $C$ only | $\sqrt{1-(1-\kappa^2)v^2\sin^2\varphi}$ |
| Both fields $G,C$ with probe retained | $\sqrt{1-(1-\kappa^2)\sin^2\varphi}$ |
| All of $D,G,C$ | $|\cos\varphi|$ |

At the 10% probe operating point the following are **recovered Bell overlaps**.

| Copy overlap $\kappa$ | Lose $C$ | Lose $G,C$ | Lose $D,G,C$ |
|---:|---:|---:|---:|
| 1 | 1.000000 | 1.000000 | 0.636941 |
| 0.5 | 0.860555 | 0.776703 | 0.636941 |
| 0 | 0.800000 | 0.636941 | 0.636941 |

The full-copy limit illustrates the role of correlations. When $v=0$ and $\varphi=\pi/2$, neither marginal $G$ nor $C$ reveals the path, yet the joint lost state distinguishes it perfectly. This is a limiting control, since $v>0$ at finite Gaussian noise. A copy of $Z$ instead of $Y$ still permits the explicit correction in §2 even when both fields are lost. Thus radiation, decoherence of the *probe*, and loss of recoverability of the *source* can vary independently.

## 4. Closing the source trajectory

The stationary analysis excludes the task of moving the source. [The free radiation calculation](escaped_radiation.md) derives the distinguishable radiation from a complete separation, hold and return with a compensating support. Use $\tau$ for that note's ramp duration $T$, distinct from the probe duration. When no probes are present the escaped coherent displacement difference gives $\lambda=e^{-N_{\rm esc}/2}$. For the slow mirror source in vacuum the first difference is the mass octupole. At fixed hold-to-ramp ratio, $N_{\rm esc}\propto(m/m_P)^2(d/c\tau)^6$ at leading order for full escape. Lengthening the hold alone gives a finite plateau.

**The two axial fields can occupy the same modes.** One cannot generally multiply independent overlap factors for the source and probe radiation. For an explicit check, let all axial radiation escape, keep the probe, and omit the second write. Linear driving gives amplitudes $\alpha_b+z\beta$ up to known phases, with $\delta=\alpha_0-\alpha_1$, $N_s=\|\delta\|^2$, $2\|\beta\|=x$. The two lost states are equal mixtures over $z$ for each $b$. Their root fidelity is the trace norm of the two-by-two matrix of cross overlaps divided by two. Row and column phases remove all phases of this matrix since the term $zz'\langle\beta,\beta\rangle$ is real. Its entries after phase removal are

$$
\frac{e^{-N_s/2}}2
\begin{pmatrix}1&v e^{-u}\\v e^{u}&1\end{pmatrix},
\qquad u=2\operatorname{Re}\langle\delta,\beta\rangle .
$$

The nonnegative determinant gives the exact result

$$
\lambda=e^{-N_s/2}\sqrt{1+v^2\sinh^2 u},\qquad
|u|\le x\sqrt{N_s}.
$$

If the displacements are orthogonal in the real inner product the free radiation factor is recovered. For any nonzero $\delta$ the field marginals differ at least in their means. In the example $c\tau/d=100$, hold $H=\tau$, $m=153.189\,m_P$, and $x=0.606888$, the leading source calculation gives $N_s=3.045\times10^{-6}$. Bounding the unknown mode overlap yields $0.99999848\le\lambda\le0.99999887$ to the shown precision. These are rounded bounds using the leading octupole approximation. They concern field loss before a copied readout. The stationary table is not an exact prediction for a full trajectory with every channel present.

## 5. Consequences for Paper 3

* If a record means **any** inaccessible branch information, arbitrarily weak escape already prevents exact restoration. This criterion gives no positive mass threshold here.
* If a record means **one complete bit**, finite coherent radiation has nonorthogonal conditional states. The permanent loss of an actively prepared orthogonal memory would require its own physical justification.
* If a record means a **specified recovery failure**, the natural quantity to bound is $F_r(\tau_0,\tau_1)$ for the actual exterior algebra. For example $F_{\rm rec}\le0.8$ for pure escaped radiation alone requires $N_{\rm esc}\ge-2\ln(0.6)\simeq1.022$. This is a choice of operational criterion.

The unresolved premise is the persistent restriction of access. In a flat laboratory a finite diamond limits which operations can finish by a deadline. A pulse beyond the diamond can sometimes be collected later. The [Killing-horizon calculation of Danielson, Satishchandran and Wald](https://arxiv.org/abs/2407.02567) motivates testing a persistent horizon with its own field state and low-frequency spectrum. It gives no license to impose those boundary conditions on every finite diamond. The [horizon comparison](README.md) now treats collection, later control, permanent acceleration and de Sitter, with a separate low-frequency black-hole check.

[The recovery regression](verify_record_recovery.py) constructs the joint states, traces out each lost subset, explicitly applies the optimal correction, checks the TT polarization sums and tests the shared-mode expression on complex coherent-state Gram matrices. Run it with Python and NumPy from the repository root.

~~~sh
python verification/paper3_horizon_turnstile/verify_record_recovery.py
~~~
