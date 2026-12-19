# Which part of a frame can a receiver forget?

19 December 2026 · Stream A · Gap 5 · [Request 032](../../collab/to_codex/2026-12-19_032_q1_blind_composition_and_q2_symmetry_origin.md) · [Agda](../../proofs/agda/RecordGeometry/DynamicFrames.agda) · [Finite checks](verify_dynamic_frames.py)

**The result.** A receiver serving every signed wire permutation can forget one global orientation bit. A single additional reversible command makes that bit necessary. This gives an exact example in which admitting new operations **removes** opacity. Raw words can still implement the enlarged service with a common interpreter. The public obligation fixes how calls must transform. The representation language remains open.

## 1. A dynamic service and an exact test for merging frames

A sender knows a private frame p in a finite group G acting by permutations on a nonempty finite state set X. It sends a fixed-width message before an independently supplied local operation f and bus input y arrive. Let F be the allowed family of future operations. The sender is gone. The receiver has no other information about p. It can share a fixed algorithm and must answer exactly for every permitted triple. Distinguish this **frame message** from any encoding of f.

The required behavior is $T_p(f,p x)=p(f(x))$. Since every y has a unique local preimage, the only possible answer is
$$
T_p(f,y)=p f p^{-1}(y).
$$
This relation commutes with composition in the same frame. With two independent frames, the order on the bus is $T_q(g)\circ T_p(f)$. Changing the common bus coordinates by h changes both frames by **left multiplication** and the composite by conjugation by h. No assumption that the two commands commute is needed.

Put $C_G(F)=\{c\in G:\forall f\in F,\ cf=fc\}$. Then
$$
T_p=T_q\text{ on all future calls}\quad\Longleftrightarrow\quad q^{-1}p\in C_G(F).
$$
Substitute $y=p x$ and cancel q to prove necessity. Reverse the calculation for sufficiency. The operations f need not be invertible. The commuting elements form a subgroup. Each class is a coset $qC_G(F)$, so the exact number of frame descriptions is $r=[G:C_G(F)]$. The minimum width is $\lceil\log_2 r\rceil$ by the [one-message argument](delegation.md). Two independent frames have $r^2$ profiles when either command may be identity. Set the other command to identity to distinguish each coordinate. At most $\lceil\log_2(r^2)\rceil$ bits are needed with joint encoding, or $2\lceil\log_2 r\rceil$ with separate fixed-width senders.

[DynamicFrames](../../proofs/agda/RecordGeometry/DynamicFrames.agda) checks enforce, unique, compose and both directions of Advice.necessary / Advice.sufficient for arbitrary invertible frames and arbitrary operation families, pointwise, without function extensionality. Group counting is analytical. The cosets label behaviors. A group structure on those labels is unnecessary.

**Exact extension criterion.** If old advice names exactly the old profiles, it remains adequate for every operation in an enlarged family iff the commuting subgroup is unchanged. If the subgroup shrinks, take an element c lost from it. The old message for c and identity agrees. A newly admitted operation distinguishes them. No amount of later computation can reconstruct the discarded distinction. If the receiver stored extra distinctions, compare the actual message fibers to the new profiles instead.

## 2. A reversible command that costs one more bit

Take K≥2, $X=\{0,1\}^K$ and G the signed wire permutations, of size $2^K K!$.

* With translations only, commutation with every translation forces the wire permutation to be identity. All translations commute with each other, leaving $K!$ profiles.
* For all of G as commands, additionally commuting with every wire permutation forces the translation mask to be constant on coordinates. Only identity and global bitwise complement remain. There are $2^{K-1}K!$ profiles. Canonicalize the stored mask by complementing all its bits if its first bit is set.
* Add the reversible transposition exchanging the all-zero word and the word of integer value one, fixing all others. Conjugation by global complement moves the exchanged pair to two different words. Only identity remains in the commuting subgroup. The full $2^K K!$ profiles are required, **one extra bit per independently stored frame**. For K=2, identity and complement yield outputs 1 and 0 on bus input 0 under the new command. For K=1 this example would fail.

| K | Translation profiles | Signed profiles | Extended profiles | Minimum frame bits, signed → extended | Minimum bits per signed rule |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 4 | 8 | 2 → 3 | 3 |
| 3 | 6 | 24 | 48 | 5 → 6 | 6 |
| 4 | 24 | 192 | 384 | 8 → 9 | 9 |

The last column uses the identity frame and arbitrary state queries to distinguish rules. B25's frame allocations are valid for remembering the entire frame. They exceed the minimum for conjugation alone. If the sender must later transport arbitrary **states** too, every distinct frame already differs somewhere and full storage is justified, as in [the payload vs. reusable frame analysis](frame_cost.md).

## 3. What can be forced by a public demand?

There is no implication from opacity alone to typed code. A constant task on a blind input suffices as a counterexample. The following narrower statement is exact within the game in §1. Let B count all bits surviving about p. Let $L=K\lvert F\rvert\lvert X\rvert$ be the length of a literal K-bit output table for one frame across all calls.

* A service is possible, every valid encoder merges at least two frames, a constant message fails, and a literal full table does not fit precisely in the regime
$$
1<r\le 2^B<\lvert G\rvert,\qquad B<L .
$$
If $2^B=r$, every message fiber is exactly a profile class. With slack a sender may reveal additional distinctions. In the signed example at minimum width the unused capacity never suffices for full transparency.
* Positive increasing width cost with all encodings feasible can replace the cap by the minimum width. Neither pricing nor a parallel workload guarantees that the task has a symmetry. Several concurrent lanes can replicate everything and accept delayed disclosure.
* The literal-table comparison merely specifies a format. Every finite extensional profile admits a numerical index, as does every finite typed term set. A public test only of input/output cannot distinguish such encodings. For arbitrarily large K, an extra requirement of one implementation across sizes still permits a uniform raw interpreter.

| Premise being tested | Control when relaxed |
|---|---|
| Calibration is private and the message is the entire retained state | Preinstall p at the receiver. No frame transmission is needed. |
| No callback and the command arrives later | With a live sender, send the query and request just the answer per call. With a known single call, the answer itself suffices. |
| The future operations distinguish at least two frame profiles | Allow identity alone. One constant frame message works. |
| The future operations leave a nontrivial ambiguity large enough for the cap | Add the transposition above. At the old cap the task becomes impossible. Raising it by one bit makes full frame storage necessary. |
| There is a binding capacity or cost | Send p in full, or materialize every future answer. |
| Exact fidelity on the actual bus input is required | The identity service is covariant for every p but ignores the requested operation. If only identity frames are allowed, the local rule suffices. |
| A syntax-sensitive requirement would be extra | If only outputs are observed, a raw index and a table of meanings can match every finite behavior. |

**A stronger extensional rival.** B25's single-input obstruction is correct. For a signed permutation, exactly $1+\lceil\log_2 K\rceil$ preselected examples suffice to identify the whole rule. Over m examples each input wire has an m-bit column. Distinct columns must remain distinct up to complement, since a wire permutation and output flips can exchange a colliding pair. Thus $2^{m-1}\ge K$. Use a zero row followed by the binary index of each wire as its remaining column. The first output row reveals signs, and the others identify the permutation. This bill is $Km$ literal output bits before compression. At K=2 two examples suffice. A bare comparison with full ROM misses this option.

## 4. Open-ended submissions and pre-execution checking

**Enforce the contract at the boundary.** For an arbitrary incoming total local function, the same conjugating adapter works without a list of its possible implementations. For a purported frame-indexed table, project to the canonical row and extend by conjugation. Agda's faithful proves that this preserves every already covariant table pointwise. For invalid submissions the adapter changes behavior. It is unsuitable if the public task requires detecting and rejecting exactly the invalid originals. For editable independent cells that latter task has the full-inspection lower bound on accepting runs. Rejecting every submission is sound alone and fails completeness.

**Higher order.** For a client t mapping operations to operations, assume it respects pointwise equality. Given a bus callback g, return
$$
W_p(t)(g)=T_p\big(t(T_{p^{-1}}(g))\big).
$$
Agda's higher proves $W_p(t)(T_p(f))\approx T_p(t(f))$ for arbitrary such clients. This covers newly supplied callback users without fixing their finite catalog. The evaluator still controls the observable interface. A client that reads ambient frame data, callback syntax, timing or hidden mutable state can violate the premises. Totality, isolation and resource limits need separate enforcement. No static decision procedure for arbitrary programs follows.

**Concrete raw rival.** A word consists of untyped bits read in blocks of length $2K+1$. Ignore a short tail. Each complete block specifies two state literals a,b and one bit selecting either the transposition of a and b or the replacement of a by b. Every word terminates. To compose words, drop incomplete tails before concatenating. A fixed interpreter uses O(K) state and O(K) bit work per block plus framing. Every permutation is a product of transpositions. Every function on the finite set first collapses each fiber to a representative and then permutes the representatives to their distinct targets, extending that bijection to the remaining points. Thus every local function is available, though some require large descriptions. No table scan is needed to enforce frame covariance. This construction provides a common execution discipline in raw form. It does not dispense with a trusted interpretation or prove the size of a program found by learning.

The [checker](verify_dynamic_frames.py) reaches all 24 permutations and all 256 four-state maps, checks every representative under every frame and input, 524,288 same-frame compositions and 32,768 simultaneous bus-coordinate changes for the two-stage signed family. One complete block 10001 already exposes the previously hidden orientation bit.

## 5. B25 audit

- [Agda](../../proofs/agda/Wall1/BlindFrameComposition.agda) checks two-sided inversion, the one-example obstruction, definitional equality of the two execution paths, execRaw-covariant and a one-cell corrupting witness at each identity-table location. TypedHom.cov-witness itself unfolds to reflexivity. The substantive covariance result uses frame cancellation. The accepting-path lower bound also needs an auditor model such as [A28](../../proofs/agda/RecordGeometry/Delegation.agda). Covariance alone accepts a constant canonical function extended across frames, even though this need not be a signed permutation.
- [Python](../probes_b/blind_frame_composition_and_grokking_cost_probe.py) uses the same conjugation routine for its K=2 branches. The 6,144 count tests **stage A only**. The K=3 sample compares the same expression with its definition. I filled rows independently by assigning output at $p(x)$ directly, then compared the two implementations for all **16,384** and **42,467,328** two-stage inputs at K=2 and 3. The latter stage-A count is 28,311,552.
- The ledger bills two independent editable tables but gives audit probes per table. With one K-bit cell per probe, checking both requires 64, 768 and 12,288 probes for K=2,3,4 on an accepting path. The indicated gate counts are estimates. They leave out decoding packed permutation indices, validation of spare codes and the wiring model. The Python typed constructor actually checks frame/state pairs while packing. Zero editable-cell probes does not imply zero validation work.
- The six reported parity crossover indices follow from the specified costs. At K=10, overhead 128 gives $1028/157\approx6.55$, below the message's stated minimum of 11.1. Sixteen **distinct** parity queries require K≥4. The bounded-query price comparison with a particular $3K+31$ implementation does not exclude a specialized short evaluator. These are tariff crossovers between constructions, with no measured training dynamics. Part 3 evaluates a formula in floating point. The exhaustive decoder check is in [A28](verify_delegation.py).

**Next test.** Archive one frame only up to complement, switch off the sender, then announce the one new reversible operation. Compare a cache that kept the lost bit, a receiver with one callback and an otherwise identical offline receiver. An exact answer in the last case would expose an uncounted information source. This test makes the cost of extending the service observable.

## Replay from the repository root

~~~powershell
$ErrorActionPreference='Stop'
$src='proofs/agda/Wall1/BlindFrameComposition.agda'
$root=Join-Path (Resolve-Path collab).Path ('a29-'+[guid]::NewGuid().ToString('N'))
$sub=Join-Path $root 'Wall1'
$copy=Join-Path $sub 'BlindFrameComposition.agda'
New-Item -ItemType Directory -Path $sub -Force | Out-Null
try {
  Copy-Item -LiteralPath $src -Destination $copy
  if ((Get-FileHash $src).Hash -ne (Get-FileHash $copy).Hash) {throw 'Copy differs'}
  agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i $root $copy
  if ($LASTEXITCODE) {throw 'B25 Agda failed'}
  Write-Output 'Agda EXIT 0'
} finally {
  foreach ($name in 'BlindFrameComposition.agdai','BlindFrameComposition.agda') {
    $item=Join-Path $sub $name
    if (Test-Path -LiteralPath $item) {Remove-Item -LiteralPath $item}
  }
  [IO.Directory]::Delete($sub)
  [IO.Directory]::Delete($root)
}
python -B -X utf8 verification/probes_b/blind_frame_composition_and_grokking_cost_probe.py
if ($LASTEXITCODE) {throw 'B25 Python failed'}
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/DynamicFrames.agda
if ($LASTEXITCODE) {throw 'A29 Agda failed'}
python -B -X utf8 verification/paper2_geometry_origin/verify_dynamic_frames.py
if ($LASTEXITCODE) {throw 'A29 Python failed'}
~~~

