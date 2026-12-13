# What does it cost two laboratories to agree on causality?

[Paper 2, §4](../../papers/paper_2_the_great_occlusion.pdf#page=5) places this result between the topology experiment and the [tests of a flat fit using optical loops](../paper2_curvature/README.md).

[Research supplement](../../output/pdf/paper_2_relational_radar.pdf) · [LaTeX](relational_radar.tex) · [First experiment with a supplied chart](../paper2_cohesive_pilot/records.md)

Two laboratories can compare events without knowing one another's coordinates in advance. The price depends on when the laboratories lose access to their reference signals. The main experiment removes the calibration apparatus before observation and counts every retained frame-dependent register.

## The law when the archive must stand on its own

Use independent uniform events in each lab's local Minkowski unit box. Each event gets a separate word. A reader in the common future may assert chronological future, past, spacelike separation or abstain. A wrong assertion is forbidden. Let $U^*$ be the best worst-frame expected fraction of abstentions, $D$ the spacetime dimension, $p$ the dimension of the relative frame, and $L$ the number of pairs. A stable proper, future-preserving relative inertial frame lies in a compact family containing an identity neighborhood. Local clocks and rulers work, the proper-time unit is known and direct light propagation is assumed.

For $K$ calibration bits and $B_A,B_B$ bits per local event, the supplement proves

$$
 U^*=\Theta\!\left(2^{-K/p}+2^{-B_A/D}+2^{-B_B/D}\right).
$$

With $T=K+L(B_A+B_B)$ retained bits, balancing these three terms gives $U^*=\Theta(2^{-T/(2DL+p)})$. Every exponent is an asymptotic order under the specified assumptions. These counts do not include construction of a local array, energy, bandwidth, duplicate storage or arbitrary unrecorded physical adjustments. A fixed prearranged slot schedule supplies identities. No other receipt times are available to the reader.

| Experiment | Calibration parameters | Denominator in the optimized exponent for $L$ pairs |
|---|---:|---:|
| Supplied common frame | 0 | $2DL$ |
| 1+1 at relative rest, unknown offset and separation | 2 | $4L+2$ |
| 1+1 with a relative boost | 3 | $4L+3$ |
| 3+1 with relative translation, boost and rotation | 10 | $8L+10$ |
| 3+1 with unknown relative unit as well | 11 | $8L+11$ |

At fixed bit charge per event $b=T/(2L)$, a growing batch recovers the original slope in $b$. Matching the original rate **within constant factors** as $b$ grows requires $b/L$ bounded. A new frame for each pair loses that benefit. The charge is for distinguishable digital records. The [gravitational purity estimate](../paper2_public_ledger_capacity/DERIVATION.md) does not supply a digital register size by itself.

## What the measurement has to recover

1. **Separate the poses.** Sections 2–3 of the [supplement](../../output/pdf/paper_2_relational_radar.pdf) give a finite coarse survey followed by three or ten scalar arrival readings. Locally the timing differential can be inverted by subtraction. A clipped iteration turns quantized readings into a rigorous position error. The number of coarse slots may be large, but is independent of target precision. [Exact decoder](verify_calibration.py).
2. **Prove a price even with the fresh events revealed.** Frames consistent with a single word disagree on a region of the local event boxes. Its volume forces abstention. For two static clocks on a line the calibration-only minimax value is exactly $1-(1-(h-h^2/2)/n)^2$ for an $n^2$-symbol archive and the stated offset square of side $h$. [Proofs and counterexamples](obstructions.md) · [finite checks](check_obstructions.py).
3. **Test the physical assumptions.** At relative rest two central clocks can miss a rotation. An extra unknown one-way delay bounded by $\eta$ in either direction can imitate a time translation even with off-axis receivers. In the worst-case model of §5.2 the optimum is $\Theta(2^{-T/(2DL+p)}+\eta)$ for small $\eta$. Reciprocal delays exclude that particular example.
4. **Require one geometry for all observers.** For fixed $m$ labs, one event per lab per round and all pair comparisons, §9 gives the denominator $mLD+(m-1)p$. A spanning tree suffices. The lower bound varies the $m-1$ relative poses independently near the identity. Rounding links independently can create a false cycle. The timing checks include an exact three-clock example.

## If the reference stays in service

* In 1+1, two opposed detectors can use **within-clock order** on matched flashes. Independent strictly increasing clocks preserve the classification. Arbitrary monotone quantization can force universal abstention, so a resolution rate also needs control of the mass of each bin. [Safe Cubical Agda results and assumptions](../../proofs/agda/RelationalRadar/README.md).
* In 3+1, four noncoplanar co-moving transponders suffice without spatial coordinates at the probes. An explicit survey and delayed echoes cost $(6+8L)n$ public bits at depth $n$, or $(6+10L)n$ retaining every raw range and receipt at that precision. This is an achievable cost for this apparatus. It uses the shared array during observation and a common rest frame. [Radar derivation](radar.md) · [interval tests](verify_radar.py).

## Reproduce from the repository root

Use Python 3.10 or newer with its standard library, Agda 2.8.0 and the registered Cubical library.

~~~powershell
python verification/paper2_chart_free/verify_calibration.py
python verification/paper2_chart_free/check_obstructions.py
python verification/paper2_chart_free/verify_radar.py
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RelationalRadar/Timing.agda
~~~

The inversion script checks the local equal-unit construction on 1,400 stress cases per dimension and the Jacobian ranks for both choices of unit. At 24 bits per scalar it retains 1,358 and 1,304 certificates, respectively, with zero false labels. The obstruction script exhausts 65,535 nonempty unions on a transformed four-by-four grid. The radar test at depth 16 resolves all 3,984 strict comparisons among 4,096 ordered pairs. The formal proof covers order and quantization on a line. The continuous bounds, compact pose survey and network theorem are analytic. The finite samples are deliberately constructed tests, not fitted asymptotic rates.

For background on ambiguity in relativistic positioning, see Coll, Ferrando and Morales on [two-dimensional light coordinates](https://arxiv.org/abs/gr-qc/0602015) and [the four-dimensional bifurcation problem](https://arxiv.org/abs/1204.2241). The resource bounds here concern a separate decision problem.
