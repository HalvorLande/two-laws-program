# When a relay stays out of reach, what was decided?

19 December 2026 · Gap 4, A11.2 · [Exact rational controls](verify_relay_seal.py) · [Paper 3, bounded correction and local certification](../../papers/paper_3_the_two_sides_of_the_turnstile.tex)

## 1. Smallest pure-dilation control

Take a path qubit S and one inaccessible record qubit E. Copy the path basis into a blank E by a controlled flip. Starting from a plus state, compare the pure joint state $(|00\rangle+|11\rangle)/\sqrt2$ with a commitment to 00 or 11 with equal probabilities. For the second model an unconditioned observer has the classical mixture. Both give the identical local density $I/2$. In fact the induced channel on **every** input is the same dephasing map, even with a reference. One hidden dimension could not do this by pure unitary dilation, since it would leave a pure input pure. Two path levels and two hidden levels suffice.

If E never couples back, every allowed sequence of local instruments, adaptive choices and private ancillas has identical joint outcome probabilities. Compose the maps along any branch and take its trace on the same reduced input. Conditioning on any non-null observed prefix also preserves equality. The pure global state still has $\langle X_S X_E\rangle=1$ versus 0 in the mixture. An external observer able to test that correlator has different access. No local experiment distinguishes these hypotheses in the permanently cut continuation. Even documentation of exact permanent local loss would not select one of them.

**One-bit rescue.** Replace the known input with half of a Bell pair RS. Keep reference R protected, with measurement access for joint scoring only. This rules out simply preparing a fresh plus state. After the copy the pure state is $(|000\rangle+|111\rangle)/\sqrt2$ in RSE order. A relay measuring E in X and reporting its single classical sign lets S apply a conditional Z. The Bell overlap is 1. With earlier complete path pruning it is $1/2$. The two relay signs alone are equally likely in both worlds. It is the phase correlation that distinguishes them. Measuring E in Z instead yields no such recovery. Perfectly identifying the path is compatible with zero phase recovery.

**Robust witness.** Suppose a fraction c of runs really lose the off-diagonal terms by an outcome selection in the path basis, leaving R separable from all available systems on that fraction. Any deterministic later protocol acting outside R yields Bell overlap at most $1-c/2$, by convexity and the $1/2$ maximum on product states (Cauchy–Schwarz). Therefore an achieved unconditional overlap F implies
$$
c\le 2(1-F).
$$
The bound is tight for the ideal relay. It presumes an independently chosen later protocol, no postselection, no bypass of the protected reference, and no surviving entangled resource with R on the pruned branch. A low F is inconclusive. The mixture also describes tracing a further inaccessible copy. A single actual result with a still-coherent guiding state need not implement pruning. Nothing here selects a unique ontology.

## 2. Finite visibility and a uniform bound on repair

Paper 3 bounds how much of an exponent can be removed within a specified class of later pulses. This does **not** imply zero visibility at every finite hold duration. The orthogonal label above is the exact-zero endpoint, outside the finite-log calculation below.

For a finite toy family make n records by controlled rotations taking a blank to $q|0\rangle+\sqrt{1-q^2}|1\rangle$ on path 1 and leaving it blank on path 0. Choose $q=3/5$. The joint state is pure for every n. Permit later receipt of at most k record qubits, with the remaining records isolated and no other record channel. For a fixed returned subset of size $r\le\min(k,n)$, controlled inversion on the returned records gives
$$
V_r=q^{n-r},\quad F_r=(1+V_r)/2,\quad
N_0=-2n\log q,\quad \Delta N_r=-2r\log q\le-2k\log q.
$$
This suffices to model unbounded linear growth and uniformly bounded repair with no outcome selected. The resources are finite at every n and grow with n. No gravitational dynamics is being simulated.

**Optimality.** After tracing the unavailable records the available state is a mixture with weight $V_r$ on the maximally entangled encoded state and weight $1-V_r$ on its branch-diagonal separable version. Thus even arbitrary trace-preserving processing of S and those r records cannot beat $F_r$ against the untouched R. Inversion attains it. For independent pruning probability c the coefficient becomes $(1-c)V_r$. The trace distance between the two available hypotheses (unitary versus full pruning) is $V_r/2$, attained by the decoded Bell projection. Distinguishability may be tiny but is positive at finite n for $q>0$.

## 3. Same past and two continuations

Keep the setup and every instrument through the decision time fixed. After that time choose independently between an eternal cut and a later relay. For any earlier instrument branch y with unnormalized joint state $\rho_y$ and either later trace-preserving continuation $\Lambda_j$,
$$
\Pr(y\mid {\rm do}(j))=\mathrm{Tr}\,\Lambda_j(\rho_y)=\mathrm{Tr}\,\rho_y.
$$
Earlier **distributions** agree. Independent trials need not produce the same sample. The earlier Bell test and the later recovery score can be measured on separate runs. Future-conditioned subsamples do not count as interventions.

A rule that already deletes coherence at the common prefix precisely when the later choice will maintain the horizon gives an early Bell probability $1/2$ instead of $4/5$ for a single $q=3/5$ record. The early gap is **3/10**. Such a rule fails the shared-past test. At $q=0$ the same early test has zero gap. Hidden pruning confined to permanently inaccessible correlations can evade this operational test. A causal later collapse, or an earlier stochastic collapse whose rate ignores the future drive, also evades this particular contradiction. Equal observed distributions do not establish equality of hidden histories.

This is a discriminator for a particular physical effect of outcome selection. The unresolved step is an independently justified causal rule that predicts *which* records undergo that effect and at what rate, while maintaining consistent probabilities for remote preparations. A mere change of description, including a stochastic unraveling of the same channel with no accessible record, cannot supply the discriminator.

## Replay

The script constructs normalized conditional record vectors, undoes all possible return counts by symmetry, traces the remaining labels exactly and checks 210 rational cases plus the classical relay and sample instrument tests. The channel and optimality arguments above are analytic.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_relay_seal.py
if ($LASTEXITCODE) { throw 'A11 relay failed' }
~~~
