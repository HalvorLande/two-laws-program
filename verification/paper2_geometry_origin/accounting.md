# The same work supports different spaces of possible records

A control for [Paper 0](../../papers/foundations_reality.tex) and [Paper 2](../../papers/paper_2_the_great_occlusion.tex). We vary one public question and keep the offers, work, and integration rule fixed. No location, clock rate or physical distance enters this experiment.

## Two streams, one eligibility rule

History is a finite word over two distinct receipt types A and B. Each single act appends a fresh receipt indexed by its rank within its type. It also checks that receipt against every earlier opposite receipt once. Each append and each check costs one. Write $a,b$ for counts, $n=a+b$ and $z$ for the number of ordered subsequences AB. Then

* A adds $1+b$ work and leaves $z$ unchanged.
* B adds $1+a$ work and increments $z$ by $a$.

Every cross-pair is checked when its later member appears. Total burden is $W=n+ab$ in both experiments.

For a concrete open regime, fix the tests “replay receipt of type and rank” and “certify that pair $(A_i,B_j)$ was checked.” The latter certifies occurrence only. Neither test discloses the step number or checker. Every old answer persists. Each new receipt and each new pair certificate opens one fresh test. Require a positive gain set $\Delta$ with $|\Delta|\ge\kappa$, where $\kappa$ is added work. This explicit threshold is a model input. Each singleton attains equality. Prefer gain-set inclusion at no greater cost as in [Marginal.agda](../../proofs/agda/Wall1/Marginal.agda). A and B are incomparable because their new tests are disjoint. Both remain eligible. A longer bundle has a sufficient first act, so it fails primeness. There is no inherited unpaid duty.

Checks are finite, local to the current receipts, and equivariant under consistent renaming of types, tests and account roles. The types have distinct operational roles and duplicate encodings are disregarded. The binding word remains part of history. The controller below need only answer its designated client. A past log of all historical readings would be a stronger interface.

## Which histories must remain distinguishable?

Two words agree for a client if the client gets equal reports after **every common finite suffix**, including the empty suffix.

| Current readout | Minimal exact predictive state | Why the hidden count is necessary |
|---|---|---|
| Pooled checks $(n,ab)$ | $(a,b)$ | A further B raises $ab$ by $a$. |
| B account $(n,z)$ | $(n,a,z)$ | A further B raises $z$ by $a$. |

These tests recover $a$ and then $b=n-a$. The update rules above suffice for every suffix, proving both minimalities. The remaining account is $ab-z$, so reporting both accounts preserves the second classification. [PairCharge.agda](../../proofs/agda/RecordGeometry/PairCharge.agda) proves necessity and sufficiency for the B account. The public gain tests depend only on counts and change neither classification.

At fixed $a,b$ every $z=0,\ldots,ab$ occurs. Move from all B's first to all A's first by swapping neighboring BA to AB, gaining one each time. Thus through $N$ acts the pooled state count is $\binom{N+2}{2}$ and the separate count is
\[
 \sum_{a+b\le N}(1+ab)=\binom{N+2}{2}+\binom{N+2}{4}.
\]
For the extra term, sum $a(n-a)$ at each depth $n$, giving $\binom{n+1}{3}$. The fourth power counts a coordinate $z$ of quadratic range in addition to the two counts.

## Charge the work too

For total work at most $M$, write $L=M+1$, $x=a+1$, $y=b+1$. Then $xy\le L$. Pooled and separate state counts are respectively
\[
 \sum_{xy\le L}1=L\log L+O(L),\qquad
 \sum_{xy\le L}(xy-x-y+2)=\tfrac12 L^2\log L+O(L^2)
\]
with positive integers $x,y$ and natural logarithms. Indeed summing $\lfloor L/x\rfloor$ gives the first estimate. With $m=\lfloor L/x\rfloor$, the $xy$ term contributes $xm(m+1)/2=L^2/(2x)+O(L)$ for each $x$. The linear terms together cost $O(L^2)$. The budget filters reachable states after defining the predictive equivalence. It does not cut off the client's suffix tests.

## Why these states cannot be counted as coexisting events

One run visits only $N+1$ prefixes. Distinct length-two prefixes AB and BA reach the same state after different suffixes in ABBA and BAAB. More generally at equal counts a gap $d$ in $z$ requires at least $\lceil 2\sqrt d\rceil$ extra acts on each side to merge by possibly different suffixes. The bound is attained since equal suffix counts $u,v$ allow every charge difference up to $uv$, maximized by balancing them. A common suffix preserves the gap.

Suppose instead that acts are occurrences in a finite partial order and that every serialization respecting it must give the same final report. An antichain containing $r$ A's and $s$ B's can be scheduled consecutively by first scheduling all its strict predecessors. Holding the rest fixed, its internal orders change $z$ by every integer from zero through $rs$ above a common baseline. Any one order-independent prediction therefore has worst absolute error at least $rs/2$. Exact invariance is possible precisely when every mixed pair is comparable, since in that case all AB contributions are fixed. Pooled work is invariant regardless. Counting only A's in each B's causal past would allow mixed concurrency, but it would require an independent account of that past.

Run `python verification/paper2_geometry_origin/verify_charges.py` from the repository root with Python 3.10+. The [finite check](verify_charges.py) exhausts words through ten acts, giving 66 pooled and 561 separate states. At work ten these become 29 and 52. The asymptotic and partial-order arguments are analytic.
