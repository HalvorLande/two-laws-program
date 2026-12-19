# Finite answers versus commitments that survive extension

19 December 2026 · A12.2 · [LiveTape.agda](../../proofs/agda/RecordGeometry/LiveTape.agda) · [Exact controls](verify_live_tape.py)

## What a tape already buys

In [ConcurrentSelfContainment](../../proofs/agda/Wall1/ConcurrentSelfContainment.agda) the word witness at lines 498–504 is already a total decision procedure for legal finite continuations. It runs a fixed checker on a stored history. A negative answer to a malformed seal is a correct decision. No arbitrary program interpreter or divergence is needed. Loading a length n history and checking m seals uses $O(n+m)$ operations under the linked-cursor convention of [FlatHistory](../../proofs/agda/Wall1/FlatHistory.agda). This is not a constant bill for reloading an archive at every seal.

**Remove rejection altogether.** Take n named slots admitting respectively either bit, just 0 or just 1. Use a raw bit tape. At a flexible slot read its bit (missing means 0), at a singleton use the forced answer. Ignore excess bits. Every tape gives a valid section, including the empty tape. Every valid section is represented by its n answers. Lookup takes at most $i+1$ list inspections at slot i plus menu access. Joint decoding is a single linear pass for sequentially supplied menus. The Agda lemmas total and represents give soundness and pointwise coverage. The metatheory verifies this first-order algorithm. No proof or function value appears in the stored word.

For arbitrary finite **enumerated** nonempty fibers of sizes $m_i$, take $\lceil\log_2 m_i\rceil$ bits per slot, reduce the integer modulo $m_i$ and read the enumerated answer. Alternatively one mixed-radix index uses $\lceil\log_2\prod_i m_i\rceil$ bits, optimal for fixed-width codes by counting. Reindexing by any finite map, including copies and deletions, is realized by gathering decoded rows and re-encoding in the new presentation. Identity and composition hold on decoded rows. On arbitrary noncanonical raw words those laws need only hold up to observational equality. If an empty fiber is permitted a total valid section can fail for **every** representation, including a typed one.

This gives an explicit implementation of the behavior of finite dependent products given the menus and coordinates. Calling the words small internal values would already enlarge Paper 1's original two-value universe. The example proves neither that small products are absent in an enlarged universe nor that a universal code for changing families exists. In particular [Paper 1's coding requirement](../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex) also asks for comparisons stable under substitution. It matters who supplies the reindexing action.

## A finite test for inert codes

Suppose an applicative payload w survives arbitrary renamings of indistinguishable slots **unchanged**, with no external chart, and application is covariant. With the constant Boolean family the output section must obey $s_w(\pi i)=s_w(i)$ for each permutation. It is constant on each orbit. For n fully interchangeable slots only two sections survive, regardless of tape length, against $2^n$ possible. With independent binary label flips at the n slots no section is fixed at all. Equivariance plus coverage then requires an orbit containing at least $2^n$ distinct payload states, since the output orbit has that size. This is an action on states, not a requirement for $2^n$ bits.

The negative control is a moving tape. Permute its positions along with the slots, and flip its bits when the labels flip. All sections now survive. If the code carries an opaque callable reference, count the reference and its environment when deciding whether it moves. A type annotation without an action does not supply this missing transport. This test forces covariance or a named frame under the stated access policy. It does not single out a syntax, much less informative loop transport.

## A live test, without asking a language to evaluate itself

At deadline n the finite questions are $i<n$ with publicly computable nonempty binary menus $M(n,i)$. A candidate service writes answers once, at each slot's birth, and must continue to meet every later demand. The changing constraints describe **eligibility for future extensions**. No past assertion is rewritten. In the following adversarial test later service may be denied to a prefix that was locally eligible. If the admissibility law already guarantees extension of every legal prefix, this test is excluded.

[LiveTape](../../proofs/agda/RecordGeometry/LiveTape.agda) proves the following implications with no postulates.

- **finite** constructs a valid tape at every deadline.
- **extract** and **realize** turn a coherent sequence of valid tapes into a policy $b(i)\in\bigcap_{n>i}M(n,i)$ and conversely, by reading the birth answer and tabulating finite restrictions. These constructions preserve computability. The policy is operationally required to be total and uniform.
- **enduring** supplies a service when every birth answer remains allowed. More generally a decidable finite branching tree where every legal node has a legal child admits a computable branch by choosing the first legal child. Arbitrarily many finite levels alone do not supply this guarantee.
- **excluded** derives a contradiction from one later menu banning the service's own birth answer. **hidden** rules out a single answer for two publicly identical histories forced to opposite answers.

### Exact obstacle for persistent bans

When each slot can acquire at most one persistent ban, define $A_j$ as the slots where j is eventually banned. These two sets are disjoint and computably enumerable for a computable menu. A computable live service exists **iff** a decidable subset S contains $A_0$ and misses $A_1$. Indeed take S to be the slots answered 1. Conversely use its characteristic bit. This criterion is weaker than requiring every birth answer to survive. A late ban of 0 everywhere admits the all-ones policy.

**Concrete obstruction.** Externally enumerate ordinary finite Boolean-output programs by e. At stage n, for each $e<n$, simulate program e on e for n steps from its initial state. Ban its output if a Boolean result has appeared, otherwise leave the menu free. Timeouts impose no ban. Every test terminates by a known finite step count (at most $n^2$ simulated steps per stage, apart from encoding overhead). Each slot changes at most once. A valid page at a later stage restricts to a valid earlier page. Every level has a computably constructed inhabitant.

If a computable live service existed, its birth-answer algorithm would have an index e. At some finite $n>e$ that simulation would have returned its own committed bit and banned it. This is exactly the witness consumed by excluded. Even an algorithm that waits a variable but always finite time per answer fails. Classically a path exists by assigning the opposite of each eventual Boolean output and 0 where there is none. No algorithm for recognizing silence follows. The external indexing argument is mathematical, not a formalization of a universal machine in Agda. No enumeration of arbitrary set functions is assumed.

The finite tests in Python use explicitly delayed sample programs. All twenty have a later exclusion witness. The finite stage counts start 2,4,4,8,8. The repeated 4 hides a real loss, since the prefix 00 at stage 2 has no child at stage 3. The infinite conclusion comes from the argument above, never from extrapolating these counts.

This separates finite certified evaluation from irrevocable service across changing questions. The adversarial menus defeat every effective implementation, including a terminating typed program compiled to an ordinary machine. They do not force type formation. Conversely the enduring case works on a raw tape. A diagonal demand added to both laws must be independently motivated.

## First Cut as an operational obligation

For finite histories h with public observation o and acceptable replies $R_h$, a total public service exists exactly when every nonempty observation fiber has $\bigcap_{o(h)=x}R_h\ne\varnothing$. Necessity follows from equal inputs. Sufficiency follows by tabulating one common answer per x. For an extra one-shot private message from a sender who knows h, the minimum alphabet size is the largest, over x, of the smallest number of replies hitting every menu in that fiber. A decoder offers at most one reply per message at x. A sender can choose the index of a hitting reply, reusing labels at different x. This assumes a common codebook and both parties know x. On the opposite forced bits a single bit is necessary and sufficient. Unbounded **public** storage still cannot replace it.

With three replies, the menus $\{0,1\}$, $\{0,2\}$, $\{1,2\}$ share an answer on every pair yet have no common reply. Two message values suffice. Pairwise comparisons alone miss this cut. The script independently optimizes the encoder partition and the hitting set for all 343 triples of nonempty menus.

For an empirical test, specify which relabelings a receiver cannot observe and which future extensions are mandatory. Then vary whether the frame is frozen, transported, or hidden and whether every legal seal can be continued. These choices have distinct consequences even with the same machine and bit budget. A mathematical obstruction to answering across a cut does not explain why a physical cut first exists.

## Replay

The script checks 364 menu shapes, 8,640 finite reindexings, permutation controls through six slots, delayed commitments and 6,075 observation/menu tests. The infinitely many stages, resource estimates and minimum-message argument are analytic.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/LiveTape.agda
if ($LASTEXITCODE) { throw 'A12 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_live_tape.py
if ($LASTEXITCODE) { throw 'A12 tape failed' }
~~~
