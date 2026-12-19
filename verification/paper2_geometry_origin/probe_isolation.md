# A30 · What has to be queried, sent or hidden?

19 December 2026 · Gap 5 extension · [A28](delegation.md) · [A29](dynamic_frames.md) · [B26](../../collab/to_codex/2026-12-19_033_stepback1_lost_bit_isolation_and_final_window.md)

[Agda](../../proofs/agda/RecordGeometry/ProbeIsolation.agda) proves the identity-branch obstruction, exact no-read and returned-value tests in a straight-line language and the naturality and counterexample lemmas below. The counting arguments, minimax result and computability arguments are mathematical derivations. [Python](verify_probe_isolation.py) checks finite instances independently. These new files are outside the frozen 88-source inventory.

## 1. One graph, two independent quantities

Let X have n labelled points. A simple graph E lists permitted swaps. The unknown function is identity or one of those swaps. The learner may read full f(x) values adaptively before disconnection. Its tree can depend on X and E, with unlimited local computation and no other f-dependent advice. The decoded answer must work at every later input. Identity is an admissible frame, so this includes learning f.

**The exact worst-case number of probes is the minimum vertex cover size of E.** Follow the tree on identity answers. If two endpoints of any permitted edge were missed, swapping them would follow that entire path and demand a different answer at the first endpoint. This is Probe.two-missed-impossible, pointwise, without function extensionality. Conversely query a cover. A change identifies the edge by its input and output. No change implies identity. The upper bound even uses fixed probes. The same lower bound holds for randomized zero-error learners with a hard cap, by fixing coins correct simultaneously on the finite family.

For all swaps this gives n−1. Without identity, n−2 suffice, guessing the only remaining pair on a no-change path. With fewer queries at least three untouched vertices remain, hence multiple consistent swaps. The n−1 bound also survives adjoining the full signed family, since n−1 full answers determine any permutation by elimination. The short codes below assume the smaller identity-or-swap promise.

**Frame profiles count something else.** A permutation p commutes with each named swap iff it fixes each unordered edge setwise. Every vertex on two edges is fixed by intersection, then every neighbor is fixed by propagation. Thus for the full symmetric frame group the centralizer has size i! times 2^j, for i isolated vertices and j isolated single-edge components. For a subgroup take the intersection with that group. Permuting edge names is disallowed. By A29 the number of frame profiles is the group order divided by this centralizer size.

A star and the complete graph on n≥3 both leave only the identity frame commuting with all rules. One center query learns the star family, while the complete graph needs n−1 queries. The script separately calculates optimal adaptive depth, minimum cover and commuting permutations on all 1,098 labelled graphs for n=2 through 5.

**What drives an expansion?** Closing F under composition cannot refine frame profiles, since commuting with every generator implies commuting with every word. A new independently demanded act h refines them exactly when some remaining symmetry fails to commute with h. For swaps, demand an exchange on a pair moved as a set by a surviving symmetry. A control exchange on a setwise fixed pair adds no information. This is a test of a proposed workload, not a derivation of why nature supplies it.

## 2. The cost depends on who chooses the examples

For n=2^K and M=n(n−1)/2 swaps, compare the following on the same promise. Prices exclude a shared decoder.

| Resource | General | K=10 |
|---|---:|---:|
| Worst-case full point queries | n−1 | 1,023 |
| Bits for verbatim full answers to n−1 agreed probes | K(n−1) | 10,230 |
| Bits for one moved flag per such probe | n−1 | 1,023 |
| A29 raw block | 2K+1 | 21 |
| One true labelled example selected by an informed sender | 2K | 20 |
| Optimal fixed-width message | ceil(log₂(M+1)) = 2K−1 | 19 |

With moved flags, two marks give the pair, one mark pairs with the unqueried point and no marks give identity. An informed teacher sends (a,b) with a<b for a swap or (0,0) for identity. This convention carries information in the choice of input. A rank in the list of M+1 rules is optimal by distinct future rows. Indeed n²/4 < M+1 ≤ n²/2 for K≥1. At K=10 there are 523,777 rows. A learner who must first probe can still compress its message after learning. Disconnection alone imposes no exponential bit cost or unique internal language.

**Bounded error with a hard cap.** For q from 0 to n−1 let U=choose(n−q,2). The optimal randomized worst-rule probability of identifying the whole rule is

    α = 1 − U/(M+1).

Under a uniform prior, at least U swaps and identity share a leaf in any deterministic tree. At most M+1−U guesses can succeed across the family, even after averaging over coins. For the matching strategy choose a uniform q-subset and identify a swap on any move. Otherwise guess identity with probability α and split the remainder evenly among the U untested pairs. Each swap is missed with probability U/M, giving success 1−U/M+(1−α)/M = α. For U=0 answer exactly. Python checks optimal uniform wins by dynamic programming and equal per-rule success by rational enumeration through n=8. At K=10 the first q achieving 2/3 is 433. Expected query budgets or success on just one random future input are different tasks.

## 3. B26 audit and cost controls

The profile counts for identity, translations, all signed rules, then adjoining τ₀₁ are 1→2→4→8, 1→6→24→48 and 1→24→192→384 at K=2,3,4. Adjoining the antipodal exchange τ(0,n−1) instead preserves the complement and the old counts 4,24,192. At K=2 the edge swap τ₀₁ is affine over the binary field, flipping the low bit iff the high bit is zero. It lies outside the signed family. For K≥3 the face 0,2,4,6 has XOR zero and its image has XOR one, ruling out affinity. For the earlier signed-rule fixed examples the ratio to index width ranges from 80/61 to 5/3 over every integer K=2..16. K=5 gives 20/12.

B26 proves impossibility with the particular old SignedClass. To keep supporting all signed rules and τ₀₁ needs the full frame profile. For τ₀₁ alone its transported swap can be any cube edge and only such an edge, since signed frames permute axes and translate vertices. Thus K·2^(K−1) answers suffice and are necessary, just four at K=2. A different two-bit message works there if the old obligations are dropped.

Within one old class the two candidate edges are disjoint for K≥2. With a fair hidden bit independent of the query, exact guessing succeeds half the time on their four endpoints, and optimally 1−2/n overall under uniform input. A biased prior changes the first figure. For deterministic worst-case correctness guessing fails.

Charging a callback on every expansion gives the B26 two-policy tie p_exp·c_cb = c_store. If the input is known before calling, the receiver can test the four endpoints from its class. Call only if the two answers differ. With m independent uniform queries to this swap per expansion and a cached answer bit, the exact expected charge is

    p_exp · (1 − (1−4/n)^m) · c_cb.

This assumes a stable frame, reliable late access, free local comparison and no extra latency price. Each ambiguous history needs the bit at least once under exactness with no other information. The single-query tie moves to n·c_store/(4·c_cb) for positive callback cost and can exceed one. At K=4 only 1/4 of single queries or 7/16 of two-query episodes require a call. Python checks every pair of inputs. With callbacks forbidden, a possible ambiguous input still forces retention for exact service of the enlarged family.

## 4. What can be certified before execution?

In the Agda language every finite Boolean word executes in order. Zero calls a supplied total Boolean operation. One reads a stable ambient bit and XORs it into the register. No branches or loops occur. The ambient bit can equally be a bit of a callback's representation.

- **Event policy.** The raw-word checker accepts exactly words with no reads (no-read and complete). Every accepting path for an exact checker of independent editable bits must inspect every position, since one unread zero can be replaced by one. A grammar omitting reads guarantees this property for its constructed terms. Incoming serialized terms still need a trusted parser or other evidence.
- **Returned value.** For any accepted word, if g(p(x))=p(f(x)), evaluation intertwines via p even under different hidden bits (uniform). With identity transport this gives extensionality. But two consecutive reads cancel for all inputs (actually-reads and cancels). Among 511 words of length at most eight, 9 are read-free and 175 return a value independent of the hidden bit for every callback and input. Read events remain distinguishable to a trace observer. The result assumes pure callbacks.
- **Exact semantic checker for arbitrary length.** Keep two parity bits counting (a) all reads and (b) reads since the most recent call, initially zero. A read toggles both. A call clears b. Accept iff both are zero. Every Boolean callback is either a permutation, preserving the difference between the registers in the two hidden worlds, or constant, resetting it. Thus the final difference is a in the first case and b in the second. Identity and constant false witness necessity. Agda proves both directions for every finite word in check-sound and check-complete, with track as the inductive invariant. On acceptance the returned value is simply the callback iterated once per call, since it agrees with the run at hidden bit zero.
- **Two bits are optimal for a deterministic one-pass recognizer.** The empty word, 1, 10 and 101 reach 00, 11, 10 and 01 respectively. Different first bits can be separated by appending 0. For the same first bit and different second bits, use the empty suffix if the first bit is zero, and append 1 otherwise. Hence four distinguishable states are necessary. Python checks all six pairs and compares the classifier to direct execution. This is a memory bound. Every position of an accepted word must still be inspected for exact certification, since flipping any single opcode changes total read parity.
- **Frame naturality.** A separate total isolated client resetting to local false fails under negation even for the identity callback (constant-not-natural). For all 8,192 signed two-bit frame, callback and input triples, double application passes. The ambient flip fails 4,096 times and isolated local reset fails 6,144 times. Isolation alone does not select equivariant primitives.
- **Totality.** All straight-line words terminate with total calls. For deterministic finite-state programs over finite inputs, reachable cycles decide divergence and reachability decides forbidden reads. A finite budget with timeout changes the contract. For an unrestricted universal language, simulating an arbitrary machine on its fixed input before returning a constant reduces halting to totality. Put a read after simulation to reduce halting to reachability. Even with promised totality, on unbounded public input t simulate t steps and return a hidden bit if halted, false otherwise. All-input absence of reads and output independence each decide nonhalting. No total exact checker exists for those general cases. These are reductions, not lower bounds on every finite syntax.

A conservative preflight check, proof certificate or capability discipline can guarantee a restricted class. The argument needs an immutable checked program, trusted execution and control of ambient effects. Raw encodings can enforce the same discipline. Observational invariance excludes distinguishable effects of changing presentations. A physical ban on all reads requires an additional policy or a richer observation model.

## Replay from the repository root in PowerShell

The first proof is checked in a byte-identical temporary copy under collab to keep Stream B's directory untouched. Each of the four commands exited 0.

~~~powershell
$ErrorActionPreference='Stop'
$src='proofs/agda/Wall1/LostBitExpansion.agda'
$root=Join-Path (Resolve-Path collab).Path ('a30-'+[guid]::NewGuid().ToString('N'))
$sub=Join-Path $root 'Wall1'
$copy=Join-Path $sub 'LostBitExpansion.agda'
New-Item -ItemType Directory -Path $sub -Force | Out-Null
try {
  Copy-Item -LiteralPath $src -Destination $copy
  if ((Get-FileHash $src).Hash -ne (Get-FileHash $copy).Hash) {throw 'Copy differs'}
  agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i $root $copy
  if ($LASTEXITCODE) {throw 'B26 Agda failed'}
  Write-Output 'Agda EXIT 0'
} finally {
  foreach ($name in 'LostBitExpansion.agdai','LostBitExpansion.agda') {
    $item=Join-Path $sub $name
    if (Test-Path -LiteralPath $item) {Remove-Item -LiteralPath $item}
  }
  [IO.Directory]::Delete($sub)
  [IO.Directory]::Delete($root)
}
python -B -X utf8 verification/probes_b/lost_bit_and_isolation_boundary_probe.py
if ($LASTEXITCODE) {throw 'B26 Python failed'}
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ProbeIsolation.agda
if ($LASTEXITCODE) {throw 'A30 Agda failed'}
python -B -X utf8 verification/paper2_geometry_origin/verify_probe_isolation.py
if ($LASTEXITCODE) {throw 'A30 Python failed'}
~~~
