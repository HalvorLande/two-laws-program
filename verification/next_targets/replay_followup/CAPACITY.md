# How many bits must the mover see?

For the published growing log and its original two compulsory quotations, the worst-case minimum active sight alphabet depends on the permitted orders.

| Class covered by one guarantee | Minimum symbols | Fixed-width bits | Proofs |
|---|---:|---:|---|
| Every fair order | 8 | 3 | Capacity.memory_impossible and Sight.triple_* |
| Every order with bounded gaps, bound unknown | 4 | 2 | Bounded.stored, legalAddr, delivers, start_gap, first, need_four |

These are worst cases over classes. Alternation already informs both labs under the original rule (TurnOrders.alternating_informs). No claim that every sparse order requires three bits.

## Contract

Time and turn order are public and fixed independently of writes. Each binary history is legal with the corresponding forced quotations. Only the mover gets a symbol. A deterministic decoder must recover both the previous bit and the published cursor bit by the current turn, using its own earlier sights and acts if needed. Empty reads give false. Memory for replay is perfect. The eventual batch query supplies the count of calls of each kind in that batch, not running totals. There is no additional message from legal acts, other labs, timing or off-turn sights. We count the on-turn alphabet, not a separate off-turn blank, memory, random bits or cost of reading the log.

These are extra service requirements. Law 0 alone does not demand them. The proofs are Lean results for the TurnOrders model, not Agda proofs about every World.

## Why seven fail

Give one lab the turns t = 3a with a = 8,16,32,… . In Lean we use the predicate in Capacity.sparse, prove those turns are included and use the predicate directly for all of its turns. The other lab takes the rest. Both move forever. At each sparse turn, the previous event is 3a−1 and the global cursor quotes a−3. These positions fall in different residues modulo eight (7 and 5). Neither is a sparse write (residue 0), nor event 0 or 1. Each quote position can be prescribed independently and uniquely for its turn.

Fix a decoder and a prior transcript. Four possible quote pairs compete for seven symbols. At least one pair has at most one symbol. Prescribe that pair. If it has none, exact decoding already fails. Otherwise the signal is forced. Repeat using the forced transcript as the decoder's past. This construction works even for a time-dependent decoder with unbounded recall. It makes no causality assumption about the encoder.

Capacity.world realizes all those prescriptions on two histories beginning 01 and 10. Sparse writes are always false. Previous forced quotes are recoverable from the previous transcript, so they supply no independent information. Capacity.locked proves by induction that the two transcripts agree forever. The first two calls have equal tallies but composing constant-false and constant-true maps in opposite orders gives different outputs. Thus even that one replay query fails. Smaller alphabets embed in seven by padding. Eight suffice by the earlier three-cell construction.

## Why four suffice under bounded gaps

Always show the tip. On the first encounter with a cursor position show the original cursor bit. On subsequent encounters the lab knows that bit from its first encounter, so use the second channel to send the next event in chronological order, starting at event zero. Public turn history determines which interpretation applies. The bit at a given cursor position never changes. No transmission occurs before the event exists (legalAddr).

If a lab moves within B turns of any starting time, consider windows ending at 2^m−3 and starting B turns earlier. For sufficiently large m the cursor descends from B+1 to 1 in that window. Some cursor position therefore recurs infinitely often for that lab. Hence infinitely many repeat slots are available (free), and the nth such slot transmits event n (delivers). No bound is needed by the policy. The decoder can always retrieve the old quote by the present turn (stored). This is eventual delivery, with no useful uniform delay promised.

Three symbols cannot suffice for the class. A lab can first move at time 4 and every other turn thereafter, with gaps bounded by five including startup. At its first turn the tip is event 3 and the cursor reads event 1. All four pairs occur with identical empty local history. Four distinct symbols are necessary.

## Checks and limits

Run sh check.sh as described in README.md. The script compiles against TurnOrders.lean in a temporary directory. No Mathlib required. The stages are separately proved, with the interpretation of interface and alphabet padding above supplied in prose. During development the finite-count proof needed explicit case equations, the recursive prefix needed unfolding, and two arithmetic tactics ran after simplification had closed their goals. The final run has no warnings or placeholders. The construction uses perfect recall and adaptive indexed sight. Neither lower bound covers a model supplying free side information about past writes.
