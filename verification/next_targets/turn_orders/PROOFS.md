# Proofs

Notation: s(t) is the lab that moves at time t. Event n is the free bit f(n) written at time n. Lean names refer to [TurnOrders.lean](TurnOrders.lean).

## 1. The model
At time t the state is the log f(0..t-1) and a cursor holding its p(t) oldest entries. Only the mover sees anything: the last entry f(t-1) and the top of the
cursor, f(p(t)-1). It must quote both, and it writes f(t). If p(t) = 0 the audit shows nothing and the cursor is reset to the whole log, so p(t+1) = t+1.
Otherwise p(t+1) = p(t)-1. Every bit stream is lawful. A lab remembers all it saw, quoted and wrote, and knows the order s.

**Schedule** (`audit_iff`). *Event n is audited at time t iff t > n and t+n+3 is a power of two.* By induction there is a k with t+p(t)+2 = 2^(k+1) and
2^k <= t+1. A step inside a sweep keeps the sum. A reset doubles it. ∎

## 2. The criterion
Let T(n) = {n, n+1} ∪ {2^k-3-n : 2^k >= 2n+4}: the times at which the mover makes, sees or quotes event n.

**Theorem 1** (`criterion`). *Lab w comes to know event n iff it moves at some time in T(n).* If it does, it has met the bit. If not, flip f(n) alone. Every
view of w is unchanged for ever, and the new history is lawful. ∎ This holds for any number of labs and any schedule that depends on time only.

With two labs: **both are informed iff every n has a t > n with s(t) ≠ s(n) and either t = n+1 or t+n+3 a power of two.**
Since s is public, an event known to both labs is then also common knowledge between them.

**Theorem 2** (`alone_iff`, `replays_iff`). *Let U be the set of events w never learns.*
(i) *Without the tally, w replays all batches of one pair A ≠ B iff U is empty.* A batch of one call reveals the bit.
(ii) *With the tally, w replays all batches of all pairs iff U has at most one element.* One unknown call is fixed by the tally. If i < j are both unknown, take
f(i) ≠ f(j) and exchange them. w notices nothing, the tally of the batch i..j is unchanged, but its last call differs, which constant maps reveal. ∎
(iii) *With the tally and one fixed pair A, B: iff each distance d between neighbours of U satisfies A X B = B X A for all words X of length d-1.* Exchanges of
neighbours generate all rearrangements of the unknown calls. If one distance fails, fill the known calls between with a bad X. ∎ (paper only)

*The converse of "informed implies replay" fails.* Let s(t) = k mod 2 for 2^k-1 <= t <= 2^(k+1)-2, except s(t) = 0 for t in T(0). Every event n >= 1 is audited
in all but finitely many sweeps, at times outside T(0), so by both labs. Lab 1 misses event 0 only. It is not informed, yet it replays everything given the tally.

*Fixed invertible pairs.* The good distances are the multiples of some g, or none. d is good iff A^d commutes with B and BA^-1 commutes with all A^i(BA^-1)A^-i.
(Write a word as a product of conjugates of C = BA^-1.) So g = 1 iff A and B commute, g = 2 for two noncommuting swaps of S3, and g = 3 for some pairs in A4.

## 3. Periodic orders
Let the period be N = 2^a q with q odd, and P the residues that 2^k mod N takes for arbitrarily large k. These are the multiples 2^a y with y a power of 2 mod q.
**Corollary.** Both are informed iff no residue r has s(r) = s(r+1) = s(h-3-r) for all h in P. A bad residue is missed infinitely often, so for periodic
orders being informed, replay with the tally (all pairs) and replay without it coincide.

**Theorem 3 (equal runs).** *Runs of length L = 2^b q, q odd. If q+1 is not a power of two, both labs are informed wherever the runs start. If it is, and L > 1,
then (L+2^b-2)/2 of the L possible starts fail.* The number missed per run starting at s is #{0<=t<2^b : 0 <= c-t <= L-2} with c = 2^(b+1)-3-2s mod 2L.

*Proof.* The period is 2L and P = 2^(b+1)·{powers of 2 mod q}. Event r is missed iff r, r+1 and the translate P-3-r lie in one run. So P must fit into L
consecutive residues, which leaves a gap of more than half the circle. Scale to mod q and let 2^I be the largest power of 2 below q. The gaps between
1, 2, 4, ..., 2^I are below q/2, so only the gap from 2^I round to 1 can be large. It has length q+1-2^I and exceeds q/2 only if q > 2^(I+1)-2, so q = 2^(I+1)-1.
In that case P has span L-2^b and fits into a run in 2^b ways: it starts at place t = 0..2^b-1 of the run. With r at place j = 0..L-2 this reads j+t ≡ c.
For fixed s this gives the count. As s runs through the residues mod L, c runs through the odd residues mod 2L, and the count is positive iff c <= L+2^b-3. ∎

L = 2: fails for starts at even times. L = 3: for starts ≡ 2 mod 3. L = 4: unless the start is ≡ 3 mod 4. L = 5: never.

## 4. Coin-toss orders
**Theorem 4.** *Let the turns be independent fair coin tosses. With probability one both labs learn every event and the share missed for ever is 0. The mean delay is
infinite. At times 2^k-2 the share of events not yet known to both labs tends to 1/3, and between those times it falls as low as 11/36.*

*Proof.* T(n) is infinite, so the other lab almost surely moves in it. There are countably many n. After i audits event n is unknown with chance 2^-(i+1) (unless
the first audit falls at n+1), and the next wait is proportional to 2^i. So every term of the mean is bounded below. At time 2^k-2 the newest half of the events has had no
audit, the next quarter one, and so on: Σ 4^-(i+1) = 1/3. At time 2^k(1+x) the expected share is (1/3+x/4)/(1+x) for x <= 1/2,
which falls to 11/36. After that the count grows at a rate of at least 3/8 per event, so the share rises back to 1/3. Each toss affects at most three events, and each event depends on O(log N) tosses.
So the variance is O(log N/N), and Chebyshev along N = i² gives almost sure convergence. ∎

If a lab moves with chance π per turn, the chance that it still lacks an event after x times the event's age falls like x^log2(1-π). Its mean delay is finite iff π > 1/2, so never for both labs.

## 5. More laboratories
**Theorem 5.** *Strict rotation of m >= 3 labs always leaves infinitely many events unknown to some lab.* Let s(t) = t mod m. If m is a power of two, P = {0} and
an event reaches at most 3 labs, fewer than m >= 4. Otherwise 0 is not in P, so lab -3-n is reached only if -3-n ≡ n or n+1, i.e. m
divides 2n+3 or 2n+4. This fails at n = 0 unless m = 3, where it fails at n = 2. ∎

**Theorem 6.** *For every m there is a periodic order that informs all.* Take period 3^k >= 2m+1. Since 2 generates the units mod 3^k, event r reaches every place x with
x+r not divisible by 3. A lab with two places that differ mod 3 is always reached. Put lab i at i and i+e with e = m or m+1, whichever is not a multiple of 3. ∎

**Capacity.** A turn brings its mover at most two events of others. So at every time at most a share 2/(m-1) of all deliveries is complete, for every order and
every schedule with one audit per turn. For m >= 4 a growing backlog cannot be avoided, even if each event arrives in the end.

## 6. Changing what is audited
Weakest condition on the pair, by Theorem 1: *for each n, the labs moving at n, at n+1 and at the audits of n are all the labs.*

**Theorem 7** (`no_fixed_schedule`). *No schedule fixed in advance works for every fair order.* Let it audit every event for ever, as Law 0 asks. Let lab 0 move at times
0, 1, 2 and at all audits of events 0 and 1, and lab 1 at all other times. Both move for ever and hand over for ever. Lab 1 never learns events 0 and 1, so it cannot replay
these two calls if their order matters, even with the tally. ∎

**Theorem 8 (three ways out).** *In each case every lab learns every event.*
(i) *Wait*: keep the cursor in place until every lab has moved. Works for every fair order. Each sweep is finite and passes every older event before every lab. ∎
(ii) *Known bound*: if every lab moves within g(t) turns after each time t, hold an entry reached at time t for g(t)+1 turns. If the waits are bounded by an unknown
constant, hold entries k turns in sweep k. A closed (hence compact) set of fair orders always has such a g, so one fixed schedule serves all of it. ∎
(iii) *Chance*: at each time audit event e < t with a fixed probability p_e > 0, independently of the past and of the order. For each order in which every lab moves for ever, everything is learned with
probability one, by the second Borel-Cantelli lemma. The exceptional draws depend on the order, so Theorem 7 is not contradicted. ∎

The published proof of Law 0 (`Rota` in `LawZeroReplay.agda`) for the growing world uses the cursor in three ways only: its position does not depend on the bits, it shows one entry
at a time, and it returns to every entry for ever. All three schedules keep these properties (the third with probability one). So Law 0 should survive the change. This is a
reading of the Agda proof and has not been machine-checked. Rule (i) makes the world's own law refer to who is moving, which the present `World` type does not allow.
