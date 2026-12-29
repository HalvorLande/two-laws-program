# The exact price of replay for one fixed pair

**A public batch tally cuts the required sight alphabet from eight symbols to four precisely for distinct commuting calls.** Equal calls always need four. Noncommuting calls always need eight. This is a worst-case result over all fair orders in the two-laboratory growing log. No assumptions of invertibility, finite sites or cancellation are needed.

## Machine-checked statement

Let A,B be fixed self-maps of any Lean type X. For **each** fair public turn order, allow the encoder and decoder to be chosen for that order. Both labs must recover the tip and global cursor quotations by their current turn. Perfect memory includes prior on-turn symbols and the lab's own writes. An encoder maps the public log state to one of m symbols. The off-turn blank is free. A finite batch query gives the starting index and length, optionally the total number of B calls in that batch or its parity. It gives no rolling counts. Eventually all histories still compatible with these observations must induce the same transformation of **every** later input.

| Lean theorem in Algebra.lean or Parity.lean | Necessary and sufficient condition |
|---|---|
| Algebra.with_tally | m ≥ 4 and (m ≥ 8 or A ∘ B = B ∘ A) |
| Algebra.parity | m ≥ 4 and (m ≥ 8 or both A ∘ B = B ∘ A and A ∘ A = B ∘ B) |
| Algebra.without_tally | m ≥ 4 and (m ≥ 8 or A = B) |

The lower bound allows even schedule-specific codes. The upper bound uses the same causal constructions for every schedule. Resource accounting covers only the active signal alphabet. The base price of four comes from the two required quotes, even when replay itself would be free.

## Proof

* On Bounded.start the first move of one lab sees two independent quotations. Three symbols cannot distinguish them. The earlier Sight.triple construction gives eight symbols and eventually reveals every event.
* Capacity.locked forces histories beginning 01 and 10 into identical sparse-lab transcripts at seven symbols. The decoder reduction in locked_pair preserves full memory because both histories give that lab only false own writes. The length-two tally agrees. Replaying on every input forces A(B(x)) = B(A(x)). Without a tally even the first singleton must agree, forcing A = B. The proof uses padding to cover every smaller alphabet.
* Conversely, with commuting calls each batch acts by a power of B after a power of A. Length and tally determine both exponents. If A = B, length alone suffices. Just transmit the two compulsory quotations.

## One bit per query

Parity alone supplies an intermediate case. The same locked 01 and 10 histories require commutation. Toggling the second write before presenting the history to the encoder also locks 00 against 11, because neither compulsory quotation on any sparse turn involves event 1. Equal parity then requires equal squares. Conversely, under those two identities replace every pair of B calls with two A calls after reordering. Only length and parity matter. No cancellation is used. For example identity and Boolean negation need only parity, whereas identity and a three-cycle commute but have unequal squares.

## Controls and reproduction

Lean checks an unequal commuting pair (identity and negation) and a noncommuting pair of involutions (swap two bits and flip the first bit). An independent Python enumeration over all 746 ordered pairs of self-maps on 1–3 sites and words of lengths 0–6 found exactly 152 pairs whose action is determined by length and tally, 64 by parity and length, and 32 by length alone. This checks the algebraic part only. The initial development needed three Lean elaboration fixes in the normal form and controls, plus a parity induction fix. Final clean reruns reject warnings and sorryAx.

Run from this directory. TARGETS may point to another checkout's verification/next_targets directory. FOLLOWUP may override ../replay_followup.

    sh check.sh
    python3 finite.py | diff - results.json

The bounded-gap result from replay_followup permits four symbols even for noncommuting calls under that narrower guarantee. This theorem neither derives a sight budget from Law 0 nor claims that physical space commutes. It sharpens the project's tally argument by allowing alternate encodings with memory and classifying their exact cost for a fixed pair.
