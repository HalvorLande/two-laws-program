# What must a receiver learn before the sender leaves?

19 December 2026 · Stream A · [031](../../collab/to_codex/2026-12-19_031_4h_q1q2_kickoff_opacity_origin_and_delegation.md) · Paper 1 / Gap 5 · [Agda](../../proofs/agda/RecordGeometry/Delegation.agda) · [Exact checks](verify_delegation.py)

**Result.** A single message must distinguish the different future answer functions. That can force a reusable representation while leaving its implementation open. Even a sound and complete check of a presentation symmetry before use can be performed on raw bits in a finite language. What makes a difference here is whether the receiver can rely on a restricted evaluator or must check arbitrary supplied behavior.

## 1. An exact channel bound

Let h range over a finite, nonempty set of private histories. For each possible future query q an exact deterministic answer $F(h,q)$ is required. The sender gets one fixed-width B-bit message **before** q is chosen. A shared evaluator is available. There is no callback, side channel, receiver copy of h, timing alphabet or allowed error. The queries leave the rule unchanged.

Write $h\sim h'$ when every future answer agrees, and let r count those classes. An exact protocol exists iff $2^B\ge r$.

* If two messages coincide, the evaluator's answer is identical at each q. Thus each message fiber lies within one class. The [Agda proof](../../proofs/agda/RecordGeometry/Delegation.agda) checks this pointwise in Fibres.same.
* Index the r distinct rows and give the receiver a representative row per used index. This also works for arbitrary finite adaptive trials by induction. A stateful task requires equivalence on future continuations instead.
* A strictly increasing price for width alone selects $\lceil\log_2 r\rceil$ when all encodings are feasible. For all $2^D$ possible histories, **every** optimal fixed-width protocol loses some state distinction precisely when $r\le 2^{D-1}$ for $D\ge1$. With more rows D bits are necessary and an identity message is optimal. For three rows on four histories, a collision in the task coexists with a transparent optimum. Width minimization and quotient minimality differ.
* An independent structural reason for few rows is a symmetry of the public task. If a fixed-point-free involution on histories preserves every answer, its pairs give the half-size bound, without assuming an interface width, a grid or noise. For instance, comparing two independently recorded readings should be invariant to jointly reversing the labels of each sensor. This is a substantive choice about the comparison a client commissions. If absolute calibration is later queried, that symmetry can fail.

With $2^K$ Boolean query contexts, a literal dense table occupies $2^K$ **bits**, so the condition for literal transfer is $B\ge2^K$. The condition for transmitting an index is $2^B\ge r$. Comparing the number of contexts to the number of messages answers neither question in general. All Boolean rules give $r=2^{2^K}$. No code can uniformly compress that whole family below $2^K$ bits without more information.

## 2. One example linking origin of opacity to delegation

Two K-bit readings x,y are held privately. A future query selects any subset q of sensors and asks whether the number of disagreements there is odd. Each sensor's labeling convention can be reversed on both readings together. The answer is

$$
F((x,y),q)=\bigoplus_i q_i(x_i\oplus y_i).
$$

Every public task is unchanged by $(x,y)\mapsto(x\oplus z,y\oplus z)$. Single-sensor queries recover every bit of $m=x\oplus y$. Each mask has $2^K$ preimages, and the $2^K$ masks have distinct answer profiles. Thus **exactly K bits** suffice and are necessary. Every K-bit protocol is a relabeling of masks because the entire message alphabet is consumed by the profiles. The receiver can reuse m for every query, yet cannot recover either original reading unaided. Adding just the family of absolute queries “what was $x_i$?” restores the full $2K$-bit requirement. A receiver already holding x can reconstruct y. These are distinguishability claims, without a prior over readings.

Agda checks compact, separate, necessary, onto and embedding for arbitrary K. In particular every valid protocol admits an injection of K-bit masks into its messages. The finite counting and symmetry arguments are analytical. Python exhausts pairs and queries through K=8. At K=2 all 24 permutations of four codes work with a fixed lookup decoder chosen for that permutation. A family of such tables is a rival at fixed K. A single algorithm for every K is an additional requirement. A raw loop over the bits computes the same parity for all K.

The 8-bit variant in the checker uses eight nonzero columns of a binary linear map to three outputs, including all three basis columns. Flipping **any** input changes the report. Nevertheless every report has 32 preimages. The lost distinctions need not be five named private wires. Anonymous Hamming weight on eight inputs has nine outputs and needs four bits. Anonymity alone cannot specify the budget.

## 3. A pre-execution test and its limit

Present a query as (q,t) where t is a redundant binary tag. For the fixed raw language (b,m) let the answer be $\operatorname{dot}(m,q)\oplus (b\land t)$. One inspection of b before execution accepts iff b is zero. This is sound and complete for tag independence. Agda checks sound, complete and represented. An untyped interpreter can implement that guard. This extended language costs K+1 bits. The original K-bit language omits b and every word is safe by construction.

More generally, for a finite typed code set with a known evaluator, number the legal codes, reject unused indices and look up the corresponding evaluator behavior. This transfers every extensional test to untyped inputs. The lookup may be large. For an effective typed syntax with decidable checking, parsing and checking the serialization gives a uniform alternative as well. Neither observation assumes a decision procedure for arbitrary programs. Requiring a static certificate by itself does not distinguish the substrate carrying the certificate.

**A separation that survives.** A deterministic inspector receives an arbitrary executable table with $2^{K+1}$ independently editable answers, accessible only by cell probes. Demand sound and complete certification of agreement within every tag pair before service. On any accepted table, changing a single unread cell destroys agreement. A deterministic adaptive checker still takes the same branch at every probe and accepts. Hence every accepting path must inspect **every cell**. Reading each pair suffices. Even an untrusted auxiliary certificate can be replayed unchanged in the altered world if it is checked only through those same probes. A trusted binding between the executable and a restricted representation changes the model.

Audit.same-verdict proves the path argument abstractly. Python enumerates all tables through 16 cells and all one-cell corruptions of every passing table. The one-probe language above is smaller than the full invariant family. For equal coverage, store any one answer per q and **enforce** a fixed loader that ignores t. Every invariant behavior remains available, every complete word at that length passes, and the loader has no separately mutable second copy. This constraint on execution is the useful distinction. The same loader can read a raw bitstring.

## 4. Stress test of [B24 Agda](../../proofs/agda/Wall1/OpacityOrigin.agda) and [Python](../probes_b/opacity_origin_firewall_and_caching_probe.py)

1. **Scheduling.** The proof checks $N<2dN$ and erasure of the third argument by a view defined to ignore it. The probe computes assumed rates on even rings. At one tick there are $N-3$ out-of-range sites. To infer missing information one also needs two possible histories with identical local pasts but different remote data. Deterministic replicated dynamics from a common seed and no fresh input permit exact prediction. With fresh inputs, flood each timestamped snapshot over links with enough parallel lanes. At diameter d each complete snapshot arrives after d ticks, then one per tick. The checker propagates source/batch pairs for the four rings. This counters an unconditional throughput penalty while retaining latency and paying for bandwidth. A serial barrier with a mandatory reply before the next batch has the stated $2d$ delay.
2. **Concurrency.** J indivisible unit jobs due in T positive ticks, one per processing lane per tick, require at least $\lceil J/T\rceil$ lanes. Filling successive lanes in blocks of T achieves it for independent jobs. This gives a non-geometric reason for concurrency when $J>T$. It requires external obligations, bounded service and a deadline. A single deterministic counter with one locally required increment per tick needs neither multiple loci nor hidden state. The two laws alone have supplied no such workload here. [FlatHistory](../../proofs/agda/Wall1/FlatHistory.agda) tests the log and cursor heads and supplies a fresh bit. That is two heads plus an input. [FlatIndependence](../../proofs/agda/Wall1/FlatIndependence.agda) alone does not require a free global scan.
3. **Price and primeness.** Agda compares two feasible wires. Python assumes feasibility iff width is at least B. An ordering by total billed width, deletion admissibility, and a sufficiently rich candidate menu are separate assumptions. Zero tariff gives an equal price. A deletion test might still reject redundant fields. Repeated individually narrow answers can reveal a whole state. Use the joint future row when claiming durable opacity.
4. **Fault model.** For independent cell flips p on w exposed cells and independent visits, the probability of staying within the one-flip guarantee for T visits is $[(1-p)^w+wp(1-p)^{w-1}]^T$. It decreases strictly for $0<p<1$ since the one-step loss when adding a cell is $wp^2(1-p)^{w-1}$. This is a smooth finite curve. The seeded sample agrees within 0.01 on replay, with assertion tolerance 0.025. Exposure is an extra coupling assumption. A transparent read-only observation with write isolation incurs no such storage faults.
5. **Decoder control.** I tested the actual [A21 majority decoder](verify_obligation_repair.py) on all 64 error masks for each of eight stored triples. In addition to zero or one error, **all six cells flipping together** is corrected. Both two-input XOR witnesses in each vote are unchanged. At w=6, p=1/20 and T=100, exact original-triple survival at every rewrite is $[(1-p)^6+6p(1-p)^5+p^6]^{100}$, about 0.035711217, compared with 0.035711159 for never exceeding one flip. The 3.6% headline survives rounding. A table trapping outside its specified radius or a score that identifies the two unbound targets uses a different success event.
6. **Caching.** The ratio $25600/105$ follows from the stipulated invalidations and simultaneous unit pricing of body and signature work. It is an operation-count comparison. Transparent source with dependency tracking can skip every client that used only the unchanged contract. A changed public signature with many actual dependents can invalidate them even under opaque-by-default rules.

**Next experiment.** Let the sender disappear and independently change the sensor labels at the receiver. Ask which messages support every permitted reindexing without a frame callback. Hold the behavior family fixed and compare a raw decoder enforcing the action with a certificate-bearing decoder. Charge for the frame, retained evaluator and certification reads separately. The first task that separates these budgets will identify a new premise.

## Replay

Run from the repository root. The Stream B proof is checked on a temporary copy to keep its interfaces untouched. These files are outside the archived 88 entries.

~~~powershell
$ErrorActionPreference='Stop'
$src='proofs/agda/Wall1/OpacityOrigin.agda'
$root=Join-Path (Resolve-Path collab).Path ('a28-'+[guid]::NewGuid().ToString('N'))
$sub=Join-Path $root 'Wall1'
$copy=Join-Path $sub 'OpacityOrigin.agda'
New-Item -ItemType Directory -Path $sub -Force | Out-Null
try {
  Copy-Item -LiteralPath $src -Destination $copy
  if ((Get-FileHash $src).Hash -ne (Get-FileHash $copy).Hash) {throw 'Copy differs'}
  agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i $root $copy
  if ($LASTEXITCODE) {throw 'B24 Agda failed'}
  Write-Output 'Agda EXIT 0'
} finally {
  foreach ($name in 'OpacityOrigin.agdai','OpacityOrigin.agda') {
    $item=Join-Path $sub $name
    if (Test-Path -LiteralPath $item) {Remove-Item -LiteralPath $item}
  }
  [IO.Directory]::Delete($sub)
  [IO.Directory]::Delete($root)
}
python -B -X utf8 verification/probes_b/opacity_origin_firewall_and_caching_probe.py
if ($LASTEXITCODE) {throw 'B24 Python failed'}
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/Delegation.agda
if ($LASTEXITCODE) {throw 'A28 Agda failed'}
python -B -X utf8 verification/paper2_geometry_origin/verify_delegation.py
if ($LASTEXITCODE) {throw 'A28 Python failed'}
~~~

