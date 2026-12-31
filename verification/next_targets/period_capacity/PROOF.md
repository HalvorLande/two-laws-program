# Counting finite reports from unary machines

## 1. The normal form

Assume m ≥ 2, q ≥ 1, D ≥ 0. On each visit output the current state's label and take one transition, with no changing external input. Initial state, labels and transitions may depend on the message. Count the union of all output words. A code for M messages exists iff that count C(m,q,D) is at least M. Assign different words to messages and specify one generating machine for each word. The machine description is available from the message. Only the current state must persist between visits.

For D ≤ q every word works. For D = q+k with k > 0 the state just after visit q must repeat some earlier state. To see this even when the orbit has fewer than q states, once any state repeats the path stays on its cycle. Conversely take the first q letters as labels of a path, then jump back p states to start a cycle of length p. Thus the final k letters must copy those starting p positions earlier for some p in 1..q, permitting overlap. This criterion also suffices. A full fixed q-cycle with labels alone varying gives exactly m^min(q,D) words, the best any fixed starting state and fixed transition can achieve.

Reverse the word. The condition becomes a second occurrence of its length-k prefix starting at offset p ≤ q. Let E_p be this event in a uniformly chosen word. Its probability is m^(−k), since the first p symbols determine the first p+k under E_p. Write

    C / m^q = m^k P(union E_p) = q − δ,
    δ = sum over p of P(some earlier E_i | E_p).

These probabilities are normalized counts. For fixed k, C/m^q is nondecreasing in q because it asks for a recurrence by an increasing horizon.

## 2. Exact saturation and the penultimate count

Under E_p the first p+k symbols repeat a uniformly chosen p-block. An earlier match at offset i < p imposes equalities on the block at starts 0 through k−1 with targets shifted by i modulo p. When k ≥ p−1, these imply agreement on every start, since at most one directed edge is missing from a union of cycles. Thus E_p is the first match iff the block is primitive, meaning it is not a repetition of a shorter complete block.

Let A(p) count primitive p-blocks. Partitioning by shortest repeating block gives A(p) = m^p − Σ A(d) over proper divisors d of p. The first-match masses therefore give

    C∞(m,q) = Σ_{p=1}^q A(p) m^(q−p) = m^q (q − α_q),
    α_q = Σ_{p=1}^q (1 − A(p)/m^p).

Every D ≥ 2q−1 realizes this count. For q ≥ 2, at D = 2q−2 the exact deficit is φ(q)m(m−1), where φ counts positive residues below q coprime to q. At q = 2 this follows directly. For q ≥ 3 only the term p = q can lose first matches. A primitive block with an earlier match now has two missing edges, from consecutive starts q−2 and q−1. If gcd(i,q) > 1, those edges lie on different cycles and the equalities would already force a proper period. Otherwise the shift is one cycle with two cuts. The two connected parts must have different labels, giving m(m−1) choices. Each is primitive. If it had a proper repeating block of length d dividing q, then q−2 ≥ d−1 matching starts would force invariance on that whole block under shift i, and coprimality would make it constant.

No such primitive block is counted twice. A primitive cyclic q-block has at least min(r+1,q) distinct cyclic length-r factors. Starting with one empty factor, whenever the number is below q it must increase in the next length. Otherwise each factor has a unique extension and two occurrences would agree forever, violating primitivity. At r = q−2 a triple occurrence would leave at most q−2 distinct factors. This proves the deficit and strict final increase. For q = 1, one visit already distinguishes all m constant words.

## 3. The exact bit price

For m ≥ 2, unprimitive probability is bounded by the union over all candidate repeating lengths up to ⌊p/2⌋, hence by 2 · 2^(−⌈p/2⌉). The tail after 2T is at most 4 · 2^(−T). A sharper comparison across alphabets follows for m = 2^w. Project each symbol onto one of its bits. Any repeat in the symbol block implies a repeat in that bit, so α_q(m) ≤ α_q(2). For binary symbols the divisor recurrence gives

    α_28 = 92788213 / 67108864,
    1.382 < α_28 ≤ α_∞ ≤ α_28 + 4/2^14 < 1.383.

For binary q ≥ 4, α_4 = 1 and α_q > 1 for q > 4. Thus the largest integer payload is q + ⌊log₂(q−2)⌋, checking q = 4 directly. At q = 1,2,3 the values are 1,2,4.

For m = 2^w and q = 2^b, b ≥ 1, the factor q − α_q lies in [q/2,q). At q = 2 use α_2 = 1/m. Thus exactly wq+b−1 whole bits fit at saturation. A zero-bit state register has one state and delivers at most w bits.

**Deadline.** At N ≤ wq bits, simply use ⌈N/w⌉ labels. Otherwise write K = 2^(N−wq) ≤ q/2 for a feasible payload. If w divides N, at D = N/w we would need *every* length-D word. A word of all zeros followed by one is impossible when D > q, since the final state would have occurred earlier. In this case add one visit. In all other cases take D = ⌈N/w⌉. For either choice let k = D−q. Then m^k ≥ 2K and k ≤ log₂ K + 1.

Consider the L = 2K−k+1 offsets k through 2K. They are within the horizon and each candidate block lies outside the initial prefix. For two such offsets, the probability of matching both is exactly m^(−2k). Indeed the candidate blocks agree with probability m^(−k) even if overlapping, by prescribing the later block from the earlier symbols in order. The independent prefix agrees with this common block with another factor m^(−k). Subtracting pair intersections gives

    C/m^q ≥ L − L(L−1)/(2 m^k) ≥ K + (2K−k(k−1))/(4K) ≥ K.

The last inequality uses r(r+1) ≤ 2^(r+1) for every integer r = log₂ K ≥ 1, by checking r ≤ 2 then inducting. This proves the exact deadline for fixed bit budgets.

**If priced by arbitrary state counts.** For binary N ≥ 1 let q* be the least q with C∞ ≥ 2^N. At D = N, exactly N states are necessary and sufficient. For D ≥ N+1, at most q*+1 states are needed, even if the deadline has not reached saturation. If q*+1 < N, set K = 2^(N−q*−1). Since C∞ ≤ q* 2^q*, we have 2K ≤ q*. The same pair-intersection argument applies using q*+1 states. The extra state can really be necessary, as shown next.

## 4. When the exact state count needs extra time

Let q ≥ 4, j = ⌊log₂(q−2)⌋. The maximum q+j binary bits always fit at D = q+2j. Indeed for fixed k = 2j the normalized capacity increases with q, so it suffices to test q = 2^j+2. At those q, for every j ≥ 4 this deadline is sharp.

Here are explicit estimates proving the infinite part. For 2 ≤ k < q, the first k+1 terms in δ equal α_{k+1}. For p > k+1 the probability of E_i given E_p is

    2^(−min(k,p−gcd(i,p))).

The p cyclic equality constraints have gcd(i,p) cycles. Omitting p−k consecutive starts breaks exactly min(p−k,gcd(i,p)) cycles. All edges except one per unbroken cycle are independent. For p ≥ 2k this yields 2^(−k) per earlier offset. For p < 2k the probability is at most 2^(−⌈p/2⌉). Sum the union bounds. At k = 2j this gives

    δ ≤ α_∞ + q(q−1) / (2 · 2^k) + 4k · 2^(−j).

Here the last term bounds the sum over p ≥ 2j+2 below 2k by a geometric series. For q = 2^j+2, j ≥ 10, the right side is below 2 already at j = 10 and decreases thereafter.

For k = 2j−1 and p ≥ 2k, retain only earlier offsets k through p−k inside the p-block. Conditional on E_p the prefix and these candidate blocks are uniform, and the same pair bound as before applies. With H = q−2k+2,

    δ ≥ α_{k+1} + binom(H,2) / 2^k − binom(H,3) / 2^(2k).

For j ≥ 10, H−1 ≥ 0.95 · 2^j and H ≤ 2^j. The right side is at least 1.25 + 0.95² − 2/(3 · 2^j) > 2 since α_8 > 1.25. This proves the failure one visit earlier. The remaining cases j = 4 through 9 are evaluated by exact integers in check.py and saved under sharp_base in results.json. For j = 1,2,3 the deadlines at the first q in each range are 6, 9 and 15 respectively, all ≤ q+2j.

## 5. Exact counts at intermediate deadlines

For each k-prefix P, a border of length h is a nonempty proper prefix equal to the suffix of length h. Group prefixes by their descending list B of all border lengths. For a proposed largest border h and smaller list B′, start with the number of h-words of border list B′. If 2h ≤ k, multiply by m^(k−2h) to account for the free middle. Otherwise require overlap 2h−k in B′. This counts all words having h as a border and exactly B′ below h. Subtract already counted lists with a larger border and the same ending (h,B′). Every lesser border is a border of the h-prefix, and conversely, so the subtraction is exact. The remaining words have no border.

For one such prefix let R(z) count possible continuation strings ending at a return of P, with weight z per added symbol and including the empty continuation. Let F(z) count continuations to the first positive return. Then

    R(z) = 1 + Σ_{h in B} z^(k−h) + z^k / (1−mz),
    R = 1 + F R.

A shorter-than-k return is possible exactly at a period of P, with one forced extension. At longer offsets the last k symbols are prescribed. Splitting at the first return proves the second identity. Tails with no return have series (1−F)/(1−mz) = 1/((1−mz)R). Compute its coefficient at q by multiplying by the denominator and comparing coefficients. Subtract from m^q and sum with the multiplicities above. This avoids iterating over all m^k prefixes or all q^q transition tables. The implementation favors short excess deadlines k or the saturation regime and makes no polynomial-time complexity claim.
