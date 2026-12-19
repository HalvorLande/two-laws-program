# What the echo measures, and who can reset the work

19 December 2026 · A17.1 · [Agda access lemmas](../../proofs/agda/RecordGeometry/CopyAccess.agda) · [Exact circuit controls](verify_copy_access.py) · [B16 probe](../probes_b/two_run_reset_and_freshness_probe.py)

**Answer to 019.** A balanced k-bit summary gives the proposed $2^{-k}$ echo, including one parity bit for every positive T. The general answer is the collision probability of the summary. A fixed inverse, the best reset with a sealed copy and the best reset allowed to read the copy are three distinct interventions.

## 1. Exact echo

Write $|\psi\rangle=U|0\rangle$ for the work state, including all T record qubits and the active qubit. Let $P_c$ project onto records with summary $f(w)=c$, and $p_c=\langle\psi|P_c|\psi\rangle$. Compute **only** the summary coherently into orthogonal labels of a separate register. Ignore that register and apply the original $U^\dagger$ to work. The reduced state before inversion is $\sum_c P_c|\psi\rangle\langle\psi|P_c$. Consequently
$$
P_{\rm echo}=\sum_c|\langle0|U^\dagger P_c U|0\rangle|^2=\sum_c p_c^2 .
$$
This argument also covers a classical readout dephased only between different c. Copying the entire history and deleting most of it from the observer's diary can leave a full environmental record. In that case the finer dephasing persists. With uniform transcripts and groups of size $n_c$ the result is $\sum n_c^2/4^T$. If there are r occupied labels in a k-bit register, Cauchy gives
$$
P_{\rm echo}\ge 1/r\ge 2^{-k}.
$$
Equality at the right requires all $2^k$ labels equally probable. The negative base-two logarithm is collision entropy. A one-bit flag for the all-zero string of length six has echo $1985/2048$, versus $1/2$ for parity. Any additional dephasing resolving a group into probabilities a and b lowers the echo by $2ab$. At the other extreme, an imperfect pure tag $|e_w\rangle$ per path with weight $p_w$ gives $\|\sum_w p_w |e_w\rangle\|^2$ by projecting onto the initial work state. This depends on tag phases and overlaps. There is no general law in terms of register width alone.

## 2. Reset with and without side information

For every occupied c let $|v_c\rangle=P_c|\psi\rangle/\sqrt{p_c}$. These vectors are orthonormal. Suppose the reset may read $g(c)$ as a control, must preserve the copy and may use an initially pure m-dimensional scratch register to receive waste. No other environment, postselection or dependence on the unread part of c is allowed. The work alone must finish in its designated pure blank. For each observable label b, sort the corresponding **unconditional** masses in descending order $p_{b,1},p_{b,2},\ldots$. Pad with zeros. Then
$$
\boxed{P_{\rm best}(m,g)=\sum_b\sum_{i=1}^m p_{b,i}.}
$$
For fixed b, the target subspace blank-work times scratch has dimension m. The squared projections of the orthonormal output vectors onto it are each at most 1 and sum to at most m. The weighted sum is maximized by filling the largest masses first. Map those inputs to distinct basis states in the target and complete to a unitary. Exact reset thus needs $m\ge\max_b |\{c:g(c)=b,\ p_c>0\}|$. This is a dimension bound for specified operations. It does not count the original blank used to create the copy.

- **Sealed copy.** With no scratch the best probability is $\max p_c$. The original inverse achieves this for balanced groups. A perfect blind reset with a balanced k-bit copy requires k additional blank qubits if they alone can receive the waste. For a rare flag of length six the best blind success is $63/64$, higher than the original echo.
- **Readable copy.** With access to c, choose a unitary $V_c$ taking the known pure conditional vector to blank. Extend each branch map to an orthonormal basis. The block diagonal control preserves a classical record and needs no extra scratch. Circuit complexity and control access still matter. Unknown states or hidden finer records can invalidate the pure conditional hypothesis.
- **Explicit full-copy circuit.** The occupied basis label is $(S,R)=(w_T,w)$. Use the saved w as CNOT controls into R, and its last bit into S. This permutation on the entire basis clears work on every occupied input while preserving w. If the label was kept coherent the path phases now reside on the copy. A classical copy stays classical. With only b readable bits of a full uniform T-bit copy the other $T-b$ bits can be deposited in scratch, attaining the bound.

[TwoRunResetTest](../../proofs/agda/SelectionDepth/TwoRunResetTest.agda) correctly refutes a map clearing **every** arbitrary work bit for each fixed copy value. Its proof uses two different work bits paired with the same copy. Only one of these occurs under perfect copying. [CopyAccess](../../proofs/agda/RecordGeometry/CopyAccess.agda) proves the recovery obstruction within a common view and a controlled transposition clearing the known occupied label while remaining an involution everywhere. Its Boolean instance uses XOR. The Hilbert-space dimension bound above is analytic.

These conclusions concern logical reversibility. Work, heat and time require a physical implementation. The information in a still-readable copy matters for erasure, as in [del Rio et al. on erasure with side information](https://arxiv.org/abs/1009.1630). The copy itself eventually requires storage, uncomputation or disposal. A reduced echo alone establishes no universal thermal price.

## 3. What two runs can identify

At T=6 the repeated and freely advancing eight-phase controls both give TV $511/512$ from uniform pairs. Their match probabilities are respectively 1 and 0. Two independent uniform draws match with probability $1/64$. A 12-bit preloaded seed with two six-bit blocks exactly reproduces that joint distribution. A fixed finite support becomes testable against longer transcripts once its size is bounded.

The no-copy echo assigned to fresh classical tickets in B16 is an input to the table. A coherent inverse has to be specified to compare it. A fully dephased quantum record followed by the same inverse does yield $2^{-T}$. A reversible source with accessible past tickets permits different interventions. Likewise a kept copy alone does not force independent future data.

| Operation after full copy | Probability the next recorded string equals the copy |
|---|---:|
| Apply the original inverse and then the original forward circuit with no intervening observation | 1 |
| Use the readable copy to clear work, then apply U to blank work and read in the record basis | $2^{-T}$ |
| Supply independent fresh uniform classical tickets | $2^{-T}$ |
| Rewind the same deterministic seed | 1 |

In the first row $UU^\dagger=I$ branch by branch. In the second the reinitialized work is a product with the copy. That preparation and the Born rule give independence. Equal statistics for the stipulated observations do not prove metaphysical equivalence or select a unique outcome. Access to a purification, additional dynamics or a different intervention can change the test.

**Audit scope.** B16's quantum amplitudes use floating point with tolerances. This checker propagates signed integers, omitting a known common normalization per layer. It covers 516 small summary maps, every prefix width and parity through eight ticks, balanced and rare labels, the full six-bit controlled permutation, and a recurrence control. It also verifies conditional reflections when the group size has an integer square root. B16's Agda power identity counts the available pairs. Sampling those pairs uniformly and independently is an assumption.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/CopyAccess.agda
if ($LASTEXITCODE) { throw 'A17 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_copy_access.py
if ($LASTEXITCODE) { throw 'A17 echo failed' }
~~~
