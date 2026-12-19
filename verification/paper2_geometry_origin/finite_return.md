# A reversible frontier can fool every fixed finite predictor

19 December 2026 · A16.2 · [Agda recurrence](../../proofs/agda/RecordGeometry/FiniteReturn.agda) · [Exact controls](verify_frontier.py)

**Three different experiments.** Ask for the distribution of a transcript starting now, the time frequencies along one indefinitely long run, or the fate of global coherence. An expanding deterministic machine with a finite seed can pass every fixed finite-memory next-bit frequency test in the second experiment. It cannot supply an unlimited independent fair transcript in the first. A quantum circuit with fresh pure registers gives a third possibility. Its records have the fair Born weights while the entire experiment can still be undone.

## 1. Recurrence and the information budget

Let a fixed autonomous map permute N states including all clocks and controller memory. Each state lies on a cycle of length at most N. Among the first N+1 visits two coincide, and injectivity cancels the common prefix. The permutation order P is the least common multiple of the cycle lengths. It divides $\mathrm{lcm}(1,\ldots,N)$ and may exceed N. A 3-cycle alongside a 5-cycle gives P=15 on eight states. [FiniteReturn](../../proofs/agda/RecordGeometry/FiniteReturn.agda) proves the positive per-state bound for a decidable carrier and an injective update given an N-entry cover of those visits. Its bounded search removes one occupied slot and cancels one step on return. The lcm and entropy conclusions are analytic.

For an ensemble, permutation preserves Shannon entropy. Every fixed local marginal repeats, so its signed entropy changes telescope to zero over P ticks. An m-state patch has at most $\log_2 m$ bits of net increase at any time. This does **not** bound the sum of positive increments, repeated one-step uncertainty given only the present patch, or heat without a thermodynamic model. A prescribed aperiodic schedule outside the N states escapes the autonomy assumption.

Now let $S_{t+1}=F_t(S_t)$ on growing spaces with each $F_t$ injective. Dimensions can grow while the occupied support stays the same size. For deterministic observations, including adaptive queries with their controller included in the seed,
$$
H(S_t)=H(S_0),\qquad
\sum_{t=1}^T H(X_t\mid X_{<t})=H(X_{1:T})\le H(S_0).
$$
The entropy inequality even holds for noninjective dynamics. If there are N seed possibilities, the event “one of the generated transcripts occurs” gives
$$
\mathrm{TV}(\mathcal L(X_{1:T}),\mathrm{Fair}_T)\ge \max(0,1-N/2^T).
$$
For a target kernel whose largest conditional atom is at most r at every history, replace $2^{-T}$ by $r^T$. Conditional entropy at least h bits at every step needs at least Th bits of initial entropy. This applies to the **gate tickets** in [LocalBrick](local_brick.md), even if the patch hides their effects. A fixed **deterministic** seed gives zero path entropy. Growing blank space alone changes none of this.

**Tight short-run control.** Read a uniformly phased cyclic 00010111. Every 3-bit word occurs once. Starting now gives exactly fair transcripts through three bits, after which the next bit is determined. The TV bound is attained for every T, reaching 511/512 at T=12. Conversely, a two-sided shift of a preloaded infinite fair tape is invertible and supplies exact iid bits at the origin. It assumes all cylinder probabilities at the start. A uniformly random time in an ever-longer finite run also adds an expanding index distribution. There is no countably additive uniform choice of an integer tick.

## 2. A local growing machine with one fixed seed

Here is a deterministic alternative to a supplied infinite tape. Use two oppositely moving bit tracks forming a folded delay line of even length $n=2,4,6,\ldots$ and a fixed port at its near end. Initially the two slots are zero. Mark the least significant slot. A plain port emits only the incoming bit. At the marker start carry 1. On each bit x pass $x\oplus c$ to the return track and update carry to $xc$. Thus a round trip emits one binary word least significant bit first while forming its successor. At width n all $2^n$ words appear once.

On return of a marker with carry still set, the previous round overflowed. The line now contains only zeros. Send the marker on a growth trip, inserting one more site with two zero slots at the far turn. A local turn rule can route that marker through the new pair before reflecting it and leave the turn there. Resume at its return. Charge $n+2$ zero outputs for the trip. No instantaneous broadcast of n is needed. The checker models the line by arrival order and collapses this all-zero trip to its delay. Holding the line at a fixed width and wrapping instead gives a periodic control.

**Resource account.** The counter update by itself need not be invertible on arbitrary inputs. For each local next-state function f retain the input x and XOR f(x) into a blank target. This gate is its own inverse even on dirty targets. Use fresh targets for every site of the new slice and keep all earlier slices. Equivalently, at the active row write the next row on a neighboring blank row, then move the old slices one step down perpendicular archive tracks while the computed row takes the fixed active position. Neighbor reads and the archive shifts have bounded range and degree. A growing archive uses a new outer layer at each step. The inverse on the image pulls back the old slices and uncomputes the targets. This is an embedding into larger spaces, with a reversible extension on supplied registers. It spends blank storage and retains history, with no random bath or free erasure. The observer sees the output wire only. Access to the carry, history or expanding clock changes the experiment. A seed holder can compute any future output. Recovering the seed from a local record is a separate inverse problem.

## 3. Why every fixed finite-state predictor scores 1/2

Consider any fixed deterministic Q-state predictor. It predicts before reading each bit, updates from the bit, and receives no outside clock. Score +1 for correct and −1 for incorrect. For a word w of length n and initial predictor state j write the total score as $S_j(w)$. Over the complete list of words, each next bit is balanced for every prefix. All cross terms in the squared score therefore cancel, giving
$$
\sum_w S_j(w)^2=n2^n .
$$
Starting states can depend on preceding words. Even allowing a different worst starting state for every word, Cauchy gives
$$
\sum_w\max_j |S_j(w)|\le 2^n\sqrt{Qn}.
$$
This bounds every partial list of complete words. An unfinished word and growth trip add at most $2n+2$. At any point in stage n the previous stage alone has length at least $(n-2)2^{n-2}$ for $n>2$. Summing the geometric bounds through n and dividing by elapsed ticks gives absolute mean score $O(\sqrt{Q/n})+o(1)$. Accuracy tends to 1/2 along **all** prefixes. This is an asymptotic result for each fixed machine. Width grows only logarithmically in elapsed time, so convergence can be slow.

Compare two predictors differing only in one state's guess. Their score difference shows that the signed next-bit imbalance at that state divided by elapsed ticks tends to zero. Every state of positive lower visit density therefore sees balanced next bits. The same argument with a suffix register gives each fixed length-k window limiting frequency $2^{-k}$ by induction on k. It does not protect sparse events, increasing memory or arbitrary interventions. In particular a rule-aware unbounded observer can predict perfectly. A simple growing stream of zeros fails even the one-state test. Growth permits this construction without forcing its statistics.

## 4. Quantum record control

Start one qubit in zero. At each tick use a Hadamard and a controlled copy of the computational basis into a new zero qubit. After T steps the record string w has amplitude
$$
2^{-T/2}(-1)^{\sum_{i=1}^{T-1} w_i w_{i+1}}
$$
paired with the last bit on the active qubit. Distinct records are orthogonal. Reading the records in that basis with the Born rule gives equal weights. Dephasing them gives the same classical distribution. The pure state retains off-diagonal terms globally. Apply the full inverse and test for **all** zeros. The coherent success probability is 1. Complete record dephasing gives $\sum_w (2^{-T})^2=2^{-T}$. This is a global access test. An inaccessible purifying environment can defeat the echo even in unitary dynamics. Failure alone cannot establish fundamental collapse.

The quantum extension consumes pure registers. It supplies no derivation of the Born rule or selection of a single outcome. Likewise a self-location prior on observer times is extra probabilistic structure. The useful next question is which resources the observer may recover, how many independent interventions are allowed and what conditions the asserted fresh law must survive.

## Replay

Python exhausts 46,233 permutations through N=8, the eight-phase control, 291,342 port ticks through width 14 including growth trips, every two-state binary predictor at width 10 and record paths through T=10. The local XOR check covers every target for the ordinary port gate. The full spatial implementation is an analytic construction.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/FiniteReturn.agda
if ($LASTEXITCODE) { throw 'A16 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_frontier.py
if ($LASTEXITCODE) { throw 'A16 frontier failed' }
~~~
