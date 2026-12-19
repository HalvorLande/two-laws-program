# Which tasks fail behind a finite readout?

19 December 2026 · A13.1 · [Constructive proof](../../proofs/agda/RecordGeometry/FiberReply.agda) · [Exact controls](verify_frame_cost.py) · [Live-service assumptions](live_tape.md)

A collision of public observations is a structural loss of information. Whether it obstructs a reply depends on what is being asked. Fix the full public transcript x available by the deadline, including any usable memory, known calibration and side information. For each possible history h let $R_h$ be its acceptable replies.

**Exact one-shot test.** A service exists iff for each x we can choose a reply in $\bigcap_{o(h)=x}R_h$. For a finite nonempty reply alphabet and finite decidable data, a failed service is equivalent to an empty intersection on some reachable fiber. For general constructive data one must supply a uniform selector. Mere failure to find one does not produce an empty fiber. The Agda maps toMeet and fromMeet take selectors as data. With M possible auxiliary messages, toCover and fromCover instead require an M-indexed list of replies on each fiber plus a history-dependent index hitting the correct menu. This assumes a sender knowing h, a shared codebook, and deterministic zero-error performance.

**Controls.** The identical blind observation on two histories permits a constant false task and blocks recall of the hidden bit. One private bit repairs recall. For the three menus 01, 02, 12 interpreted as sets, every observation from three histories to a bit collides. Only the two constant maps block the task. The six nonconstant maps leave at most a pair in each fiber. Thus the pigeonhole and triple examples in B12 cannot simply be concatenated. Even a collision at every instant need not persist in the transcript. The histories 00,01,10 are distinguished in two one-bit readings. A fixed cap on the entire usable transcript is a different hypothesis. A deterministic reversible cycle can also exhibit coarse readout collisions at equilibrium with zero global entropy gain.

## What a frame costs

Let $y=gx$ be a moved tape for an unknown element of a finite group G acting on all possible words. No prior or restricted input pairs. With no assistance the exact recoverable questions about x are orbit-invariant. There are n+1 orbits for slot permutations and one for independent flips plus permutations. These are numbers of equivalence classes, not numbers of predicates.

1. **One payload.** If a helper knows both x and y, the least message alphabet for exact x is the largest orbit size. For fixed y all its orbit members are possible original words. Encode the rank of x within that orbit. This yields B12's bit counts after rounding up the logarithm.
2. **One reusable frame.** If the helper must send a description depending only on g before any payload is chosen, the exact alphabet size is the size of the image of G in the permutation group of words. Two distinct inverse actions disagree at some y. They must get different messages, and indexing the action suffices. The actions here are faithful, so the sizes are $n!$ and $2^n n!$ respectively.

At n=5 the two prices are 4 versus 7 bits for permutations, and 5 versus 12 for signed permutations. The script checks every action through n=5. A raw frame-independent decoder fails for a private flip. A lookup table, payload-specific advice or accessible parallel transport can each provide a remedy under different budgets. The odd triangle rules out compatible static charts for that connection. A running XOR suffices for a binary transport task along an observed route. Neither an unrestricted history register nor a particular higher-type calculus follows.

## Scope of mandatory extension

The B12 Agda module receives a constructive child witness. Its implementation does add one cell each time, though the record ValidTape n does not state a length equation. [FiberReply](../../proofs/agda/RecordGeometry/FiberReply.agda) checks both actual length and retention of the previous tape. This gives an irrevocable solution with a supplied extension routine. It does not supply a decision procedure for all of Law 1 or show that every counterfactual branch must be extendible. A single infinite legal spine plus a dead sibling suffices for one continuing history. Even universal extendibility allows a delayed ban on an answer that was never legal. It excludes a delayed constraint that strands an admitted prefix.

I recommend closing this finite observer test conditionally. Deriving the physical access policy, a need for nontrivial transport, or a cosmological horizon from the two laws remains open.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/FiberReply.agda
if ($LASTEXITCODE) { throw 'A13 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_frame_cost.py
if ($LASTEXITCODE) { throw 'A13 frame failed' }
~~~
