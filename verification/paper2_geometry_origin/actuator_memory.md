# An actuator test for memory, prediction and imitation

19 December 2026 · A20.2 · [Agda](../../proofs/agda/RecordGeometry/ActuatorMemory.agda) · [Exact controls](verify_actuator_memory.py) · [Paper 5](../../papers/paper_5_compression_is_not_a_witness.tex)

**Result.** A single stored bit raises success from 1/2 to 1 in a particular feedback task. Exactly the same behavior is available to a two-state lookup machine with no labeled self-model. The demonstrable advantages are over a memoryless policy and, in a growing family, over a literal table representation. Neither comparison diagnoses experience.

## 1. Remove every cue except the action and its return

A binary actuator has a polarity p, hidden and stable across one probe and the subsequent test. Its effect is $y=a\oplus p$. The experiment gives a probe goal, obtains a command a, and later returns the effect y. The final request contains only a **new** goal g. Its sensor is cleared of the probe, command, echo and reward. The test scores 1 when the new command produces g. No prompt, clock or external store readable at test carries the missing bit. Use a uniform polarity and a test goal independent of polarity. Both polarities can be tested at either goal.

**Reactive baseline.** For every $a=f(g)$ and each g, precisely one polarity succeeds. Thus every deterministic map scores 1/2, and so does a random mixture with coins independent of p. Against adversarial polarity a deterministic map has a losing instance. A controller with a persistent sensor, a host-held log, hysteresis or even a latched success light has a different interface. We deliberately use the stateless baseline of 022.

**Feedback controller.** Its current model m predicts $\hat y=a\oplus m$. Set
$$
a=m\oplus g_{\rm probe},\qquad
m'=m\oplus(y\oplus\hat y)=a\oplus y=p,\qquad
a_{\rm test}=m'\oplus g .
$$
The middle term is a prediction error over bits. Because the old m cancels, the same physical bit can first store the estimate, then the outgoing action while awaiting the echo, then the corrected estimate. Event tags supply the phase. No hidden second bit stores the old goal. This works for any initial m and any actual probe action copied correctly. Repeated trials reuse the estimate. The update gives a model of the effective action-to-sensor relation. An actuator flip and a sensor inversion are indistinguishable without a separate intervention.

**Causal control.** Force the actually issued probe action to a fair bit independent of p, with the copy tapped after the intervention. The echo alone is independent of p. Even a controller that remembers the echo but lacks access to the randomized command scores 1/2. A correct copy restores score 1. Inverting just that copy with the plant unchanged gives score 0. Conversely, with a public constant-zero probe, the echo alone suffices. And if the polarity flips independently with probability q before the test, the unchanged rule scores $1-q$. A fresh fair polarity destroys the advantage. This is a test of which signals the implementation uses. Other representations remain possible.

## 2. A literal table passes every adaptive behavioral trial

Each entry gives (reply, next state). The echo acknowledgement is a constant zero. The ready state is an estimate and the pending state stores the issued action. The external event type disambiguates them.

| State | Probe 0 | Probe 1 | Echo 0 | Echo 1 | Test 0 | Test 1 |
|---|---|---|---|---|---|---|
| 0 | 00 | 11 | 00 | 01 | 00 | 10 |
| 1 | 11 | 00 | 01 | 00 | 11 | 01 |

[ActuatorMemory](../../proofs/agda/RecordGeometry/ActuatorMemory.agda) proves the stateless obstruction, prediction-error compression, identification, successful control and equality with this literal table for every finite decision tree whose next event can depend on all prior replies. It even covers inconsistent raw echoes. Coins can be fixed and the argument applied for each realization. This is an explicit negative control for the inference from adaptive success to an internal narrative. A targeted reset can reveal where the bit lives only relative to a specified intervention map. A table with the same intervention behavior can pass that test too.

## 3. Exactly how much has to be remembered?

Let K independent ports have polarities $p_i$. Probe one port at a time. After each command the next event is a single unlabelled echo bit, with no port index. Test requests do not return a new echo. They specify a nonempty mask x and a goal g. The plant effect is
$$
y=a\oplus\bigoplus_{i:x_i=1}p_i .
$$
This choice of plant is an explicit compositional assumption. Basis probes identify all its parameters. Activating all ports separately is enough to calibrate it, even if no composite mask has ever appeared. A new probe of one port can replace its polarity without changing any others.

**Ready memory.** All $2^K$ vectors are reachable and distinguishable by one basis request with goal 0. Hence K retained bits are both necessary and sufficient for exact service at the ready boundary. This counts every accessible store, as in Paper 5's future-profile criterion.

**Pending memory.** Require correctness even when the tested port has just changed and either issued action is allowed. When probing j, overwrite $m_j$ by the actual action and call the resulting word b. Store j. The two possible echoes give the two ready words
$$
b,\quad b\oplus e_j .
$$
The ordered pair recovers both b and j. All $K2^K$ pairs are reachable by varying the untouched polarities, address and action. They are distinguishable by choosing one echo then a basis test. Both echoes are allowed at the pending boundary because the selected polarity is being calibrated. Thus **$K+\lceil\log_2 K\rceil$ bits** are necessary and sufficient there. A returned address supplied by the environment reduces the controller's requirement to K bits. If the controller must itself reject out-of-phase inputs, phase storage requires separate accounting. Agda proves the componentwise recovery of both the intercept and change mask. The counts and reachability argument are given here.

| K | Ready states | Pending states | Peak bits with external phase | Test table bits |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 1 | 4 |
| 2 | 4 | 8 | 3 | 24 |
| 4 | 16 | 64 | 6 | 480 |
| 5 | 32 | 160 | 8 | 1,984 |
| 6 | 64 | 384 | 9 | 8,064 |

**Representation cost.** With an explicit entry for each (ready state, nonempty mask, goal), a literal response ROM contains $2^{K+1}(2^K-1)$ one-bit entries. The factored response circuit uses K two-input AND gates and K XOR gates, including the goal. With a parallel mask input, a balanced reduction has logarithmic depth. This comparison excludes the common state register and update interface. Including probe and waiting transitions gives $2^K[2(2^K-1)+4K]$ legal rows of varying content. At K=6 there are 9,600 rows. The table has the **same minimal dynamic state requirement** as the factored rule. Exponential savings apply only against an uncompressed materialized table. A compiler can synthesize the same tiny circuit from the table. No exponential lower bound on arbitrary programs follows.

**Transfer and its failure.** For a frozen calibrated vector a single polarity flip changes the correct answer for exactly $2^{K-1}$ masks at each fixed goal. A materialized answer cache needs that many bit changes, whereas the factorization updates one polarity. A table indexed by a model state can switch rows instead, paying for precomputation. For K≥2 a rival plant can agree on every singleton but flip the output of every composite mask. It defeats the learned parity prediction on every held-out composite. More generally each unobserved mask can carry an unconstrained exception bit. With independent fair exceptions no singleton-only learner beats chance on such masks. Transfer comes from a structural restriction on possible worlds.

## 4. What five bits would buy

At a **single ready boundary**, allow a B-bit message from training and no additional data-dependent state. With uniform p score the complete vector of K basis answers before any new feedback. Each message can decode at most one fully correct word. Thus the optimal all-correct probability is $\min(1,2^{B-K})$, attained by transmitting the first B coordinates and guessing the rest. Randomized coding cannot improve it by conditioning on all coins.

For K=6 and B=5, exact full-vector success is at most **1/2**. On one uniformly sampled coordinate the optimal score is **11/12**. At least 32 of the 64 words differ from their decoded vectors in at least one place. Truncation misses exactly one coordinate on each of 32 words and attains the bound. This is a specific distortion criterion. A sequence of B-bit reports or an external address register changes the budget. Paper 5 distinguishes chunks in memory from a rate in bits per second. Neither fixes this experiment's B.

**Opacity control for B20.** Show the low five bits of a six-bit state. Under increment modulo 64 the next visible report is determined by the current one. Under a swap of the high bit and low bit every current report admits two next reports. Both hidden updates are permutations with the same 64-to-32 observation map. In the swap example two successive reports recover the entire initial state, because the new low bit reveals the old high bit. Under increment the two possible initial states stay separated by 32 forever and give identical reports at all times. Counting forces collisions. Closed macroscopic dynamics additionally require compatible transitions within each fiber. A self/other boundary and a unique subject require more evidence still.

## 5. Relation to Paper 5

The pilot changes the sensory return and that return affects later actions. This isolates reciprocal coupling and a minimal memory of consequences. An estimator volatile under reset has no independently enforceable public obligation. This toy neither initiates repair of an unmet promise nor protects its own records or power supply. It cannot certify all four tests in Paper 5. A one-bit prediction loop is therefore a useful weak proxy for one proposed Tier 3 mechanism. It neither establishes subjecthood nor distinguishes ground awareness from its absence.

**Verification.** Python exhausts all four reactive response maps and sixteen echo-only maps, checks all one-bit ROM entries, compiles all legal rows through K=6 and tests every polarity vector and pilot-goal vector in fixed port order. It enumerates both possible echo continuations for every pending state, checks arbitrary updates, tests every mask and goal after calibration, and verifies the two opacity controls. Unbounded K is covered by the analytic argument.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ActuatorMemory.agda
if ($LASTEXITCODE) { throw 'A20 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_actuator_memory.py
if ($LASTEXITCODE) { throw 'A20 actuator failed' }
~~~
