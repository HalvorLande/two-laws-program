# What must be ready before anyone asks?

[Geometry investigation](README.md) · [Proof of the state bound](../../proofs/agda/RecordGeometry/Standby.agda) · [Finite checks](verify_standby.py) · [What this selects](locality.md)

A clerk closes a register. Tomorrow an auditor may ask for **one** entry of their choice. No one can contact the sources after closing. Even if the auditor never arrives, the clerk has to close with enough information to answer **every** allowed question. Now give the clerk a working line that can return one requested bit before the deadline. The extra copy can disappear entirely.

This distinction matters for [Paper 0, §§4–5](../../papers/foundations_reality.tex). Commitment preserves the fact that an act occurred. It need not keep the act readable. An outstanding promise of exact access by a specified stage is a stronger commitment. Law 1 requires an implementation once the promise is binding. Law 2 can compare the additional resources required to take it on. The following test specifies one such resource.

## 1. Test access without installing it

1. Fix the participating records, protocol, available channels, receiver's old information and a local completion event. Fix who can intervene and what may vary. Keep those choices fixed across tests.
2. After installation the sources receive fresh values. Vary one independently while holding the other inputs fixed. Allow the protocol to prepare the receiver. Preparation ends at a local receipt or seal, before the challenge is chosen.
3. The challenger can now request an allowed coordinate or subset, or make **no** request. It cannot supply the answer or create a new route. Require the correct answer by the receiver's prescribed local stage. Count every source-dependent distinction available by then, including timing, silence, routing and side information. The schedule itself cannot encode a free answer.

A successful sample establishes a use. A guarantee needs a protocol correct across all admissible alternatives. An impossibility needs a bound on all allowed protocols or an indistinguishable pair with different required answers. Mere silence leaves the question open.

**What interventions still miss.** Two installed devices have the same public input and output ports and fixed reply slot. One can return any one requested bit. The other can return a whole vector internally but emits precisely the same one-bit answer on singleton challenges. Both are silent without a challenge. Even adaptive repetitions with fresh inputs see the same public transcript, by induction on the challenges. If the existing ports also allow a pair request, the second can answer both in one slot. The first, with no advance information and just two possible reply states, cannot distinguish four alternatives. Thus the class of tests defines which access one can infer. A private channel count is not identifiable from singleton service alone.

## 2. The minimum state is the table of possible answers, up to equality

Fix a value $y$ of the old information. Let $X_y$ be the possible source inputs, $Q_y$ the allowed late questions, and $v_y(x,q)$ the required answers. Assume finite sets, deterministic zero-error service, shared knowledge of $y$ and a fixed-width local reserve. Nothing further may arrive from the sources. Write

$$
R_y(x)=(v_y(x,q))_{q\in Q_y},\qquad
B_{\min}=\left\lceil\log_2\max_y |R_y(X_y)|\right\rceil .
$$

**Proof.** The stored state and $y$ must determine the answer for each $q$. Two inputs stored identically must therefore have identical rows. Conversely the encoder can number the distinct rows for each $y$ and the decoder can look up an entry. The same indices can be reused at different $y$. This proves the fixed-width formula. If the encoder cannot see $y$, the lower bound still holds but the numbering may fail. The Cubical Agda module proves the factorization, sufficiency of the answer vector and injectivity for independent inputs. The cardinality argument here is separate. $\square$

For $k$ independently settable bits and an arbitrary late singleton read, all $2^k$ rows differ. This is the deterministic one-way [INDEX argument](https://theory.stanford.edu/~tim/w15/l/w15.pdf#page=33). Independence here means that every combination remains feasible with the old information fixed. It requires no probability law. Changing names or recoding a value bijectively does not change the row count.

* **No read occurs.** All future choices, including no read, share the same preparation. The reserve is still $k$ bits. If the absence of a read is known and releases the promise *before* preparation, only one row remains.
* **A read is named in advance.** One bit suffices. Seven names for one common unknown bit also cost one bit. Seven independent bits with three already locally available cost four.
* **The data change.** Hold even the old reserve fixed and admit an arbitrary independent new vector. The new state must again separate $2^k$ possibilities. If the only way it learns the update is a fixed-width incoming transcript, that transcript needs at least $k$ bits in the worst case. A frozen value need not be sent repeatedly.

These are bounds on distinguishability and on a specified communication task. They do not price energy, hardware, or a perpetual flow of messages. A pre-existing shared reader that remains accessible by the deadline can make the marginal reserve zero. A reserved channel can still have an opportunity cost if there is a competing binding use. One must specify that use to charge it.

## 3. One late reply bit can change the answer discontinuously

Allow a joint encoder to see the full $k$-bit vector $x$. It leaves $B$ bits at the receiver. Later it learns a request $S$ of up to $r$ indices and can return $c$ more bits. The answer must be $x|_S$. The request is available to both sides, with no charge here for its address. The reply budget includes all additional source-dependent information. Distributed senders unable to cooperate need not attain these bounds.

**Exact criterion.** Partition the cube into classes $F$ of inputs leaving the same advance state. A code using at most $2^B$ classes works precisely when

$$
|\{x|_S:x\in F\}|\le 2^c\qquad\text{for every class and allowed }S .
$$

The reply must distinguish these projections. Their rank in an agreed list suffices. For $1\le r\le k$ this gives the following exact cases.

| Late request | Minimum advance bits |
|---|---:|
| $r\le c$ | $0$ |
| $r\ge 2^c$ | $k-c$ |
| $r=2^c-1$ with $c\ge 2$ | $k-\lfloor\log_2(k+1)\rfloor$ |

For the first row return the requested bits. For the second, take any $2^c+1$ different words in a putative class. While two words still agree on the chosen coordinates, add a coordinate where they differ. Each step increases the number of groups. At most $2^c$ coordinates separate all the words, contradicting the criterion. So each class holds at most $2^c$ words. Copying all but $c$ bits early and sending the rest late attains the bound.

In particular, with one late bit, any one read needs **zero** advance bits. Any pair needs **all but one**. The result holds even if the receiver only ever asks once or never asks at all.

### Why an intermediate case can beat literal copying

For the third row, view a word as its set of ones. Move a set containing index $i$ to its version without $i$ whenever that version is missing. Apply this simultaneously along one coordinate at a time until no move is possible. Total weight decreases. The size is preserved and no projection grows. Indeed, for a projection containing $i$, its two slices after the move are the union of the previous projected slices and a subset of their intersection. Other projections are unchanged.

In the resulting downward-closed class, if fewer than $r$ indices occur, projecting onto all of them gives size at most $2^c\le k+1$. Otherwise any set containing two indices would, on an $r$-set of active indices including those two, give the empty projection, $r$ singletons and that pair. This exceeds $2^c=r+1$. Thus the class has at most $k+1$ members. A fixed-width code needs at least $k-\lfloor\log_2(k+1)\rfloor$ bits.

For attainment put $m=\lfloor\log_2(k+1)\rfloor$, $n=2^m-1$. Use the [binary Hamming code construction](https://web.stanford.edu/class/ee179/lectures/notes18.pdf#page=14) on the first $n$ bits. XOR the indices of the ones, indexed from 1. If the result is nonzero, flip the bit at that index. The resulting center has XOR zero. Its $m$ power-of-two positions are determined by the rest. Store the other positions and the untouched suffix in $k-m$ bits. The original differs from this center in at most one place. Return the position of that difference **within the requested list**, or zero if absent. There are at most $r+1$ replies. The protocol and bound agree. This argument does not classify the remaining parameters.

[The script](verify_standby.py) exhausts every nonempty possible class through $k=4$ and checks explicit decoders against every input and allowed request in the stated examples. For seven fresh bits the minimum advance reserve is

| Late bits | Up to 1 read | Up to 2 | Up to 3 | Up to 4 |
|---|---:|---:|---:|---:|
| 0 | 7 | 7 | 7 | 7 |
| 1 | 0 | 6 | 6 | 6 |
| 2 | 0 | 0 | 4 | 5 |

## 4. When can several reserves be added?

Give each of several receivers a separate memory that it must be able to use in isolation. Apply the row bound to each receiver with only its own prior information. The sum is a lower bound on **installed local capacity** and direct copies attain it when fan-out is allowed. The copies may be perfectly correlated across stations. Counting them as independent information about the world would be wrong.

If recipients can keep using a shared store, one copy can serve many. Likewise a single buffer used successively for nested sets of the same records only needs the largest set. The [selection experiment](locality.md) makes these alternatives consequential. A promise to keep answers available can impose a burden, but the two laws alone do not specify where the answers must be available or when communication ends.
