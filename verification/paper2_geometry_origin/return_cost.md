# When does reconciliation force a spatial dimension?

18 December 2026 · [Internal realization](internal_realization.md) · [Earlier order-replay contract](order_replay.md) · [Finite control](verify_return_cost.py)

A local exchange may be fully consistent while a long sequence leaves its participants far apart. This note studies two additional public demands. The first asks how far one must travel to undo the displacement. The second asks how much information survives if a later user must reproduce the effect of the ordering. They have different answers, even on a strip two sites wide.

**Main result.** With finitely many reversible operation types, sublinear worst-case return distance for balanced trips from **one** base forces the entire connected access graph to have integer polynomial growth. That base's worst return distance is then uniformly bounded. With a uniform bound across bases, the rescaled geometry approaches a normed vector space with a polyhedral unit ball. The dimension remains free. A separate finite test can certify the uniform bound from an order receipt.

## 1. What counts as coming back?

Consider one fixed connected system of sites $X$. There are $k$ named calls, each a permutation of $X$ with its inverse available. Every signed call has cost one hop. The graph distance $d$ counts shortest walks. Calls may have different effects at different sites. They need not commute, act freely or preserve the other links. Names and the pairing of inverse operations must have consistent public meaning across sites.

For a word $w$, write $xw$ for its endpoint, $|w|$ for length and $c(w)\in\mathbb Z^k$ for signed net counts. A trip is **balanced** if $c(w)=0$. It may execute the inverse calls in a different order from exact retracing. From a base $o$ define

$$
 D_o(R)=\max_{|w|\le R,\ c(w)=0}d(o,ow).
$$

Interpret this as an unavoidable return cost. A practical protocol must also find the return route. If actual extra travel and search work are $o(R)$ for every such trip then this distance condition follows. Repeating a fixed route with bounded work per hop, or permitting exact retracing with linear work, need not give the condition. All tests are worst case over available interleavings, without a probability distribution.

This test concerns two parties as well. Suppose they start together at $x$ and follow words $u,v$ with $c(u)=c(v)$. From $xu$ the word $u^{-1}v$ is balanced and reaches $xv$. Thus a bound uniform over starting sites controls the separation of the two endpoints in terms of $|u|+|v|$. The converse follows by letting one party stay put. A bound at one fixed origin controls only the corresponding rooted experiment directly. The growth theorem below explains its wider implications.

## 2. Return theorem

Suppose $D_o(R)/R\to0$ at **one** base. Then there are an integer $0\le d_*\le k$ and a finite $M$ such that at every site $x$,

$$
 |B_X(x,R)|=\Theta((1+R)^{d_*})
$$

with constants independent of $x$. In fact, $X$ projects onto an abelian translation graph with exactly $M$ sites above each point. No chart, embedding or commutation relation is assumed. The hypotheses include a fixed repertoire of globally meaningful reversible actions.

### Step A. Net counts modulo returns

Let $L=\{c(w):ow=o\}$. Concatenation and reversal make this a subgroup of $\mathbb Z^k$. At another base, precede a loop by a connecting walk and follow it by the inverse walk. The net counts of the connector cancel. Applying this in both directions shows the same subgroup works at every base.

Every path to $x$ now defines the same class

$$
 \pi(x)=c(w)+L\in Q=\mathbb Z^k/L,\qquad ow=x.
$$

Indeed a path followed by the reverse of any other path to $x$ is a loop at $o$. Every generator adds its own class under $\pi$, and $\pi$ is onto. The base fibre $F=\pi^{-1}(0)$ consists exactly of endpoints of balanced trips. If $c(w)\in L$, precede $w$ by a loop of count $-c(w)$. Every other fibre is the bijective image of $F$ under any word realizing the corresponding class. This argument uses actual reversible moves. Quotienting arbitrary irreversible updates would require a different proof.

### Step B. A short walk to the base fibre can be balanced at linear cost

There is a finite constant $C_o$ such that any $z\in L$ is the count of a loop at $o$ of length at most $C_o\|z\|_1$.

To prove this, induct on $k$. A zero first projection reduces immediately to $k-1$ counts. Otherwise the first projection is $g\mathbb Z$ for some $g>0$. Fix a loop with first count $g$, counts $v$ and length $a$. Subtract $z_1/g$ copies of $v$. The remainder has first count zero and norm at most $(1+a)\|z\|_1$. Apply the induction to the subgroup with first coordinate zero, using loops realizing its generators at the original base. Restore the removed copies with the appropriate signs. The added cost is at most $a\|z\|_1$. Equivalently this elimination constructs a finite list of basis loops with linearly bounded integer coefficients. The zero subgroup takes no moves.

For $y\in F$, choose a shortest path to $y$ of length $m$. Its counts have norm at most $m$ and belong to $L$. Prefix the correcting loop. A balanced trip of length at most $(1+C_o)m$ reaches $y$. Thus

$$
 D_o((1+C_o)m)\ge m.
$$

Unbounded distances in $F$ would give a sequence of ratios at least $1/(1+C_o)$, contradicting the hypothesis. In particular even a sufficiently small fixed eventual slope, depending on $L$ and its realization, suffices. Finite branching makes bounded $F$ finite. Write $M=|F|$.

**Exact gap.** At the chosen base sublinear worst-case displacement is equivalent to bounded displacement and to finiteness of $F$. An infinite fibre forces a positive limsup. These statements concern the total endpoint displacement after a balanced trip, with every intermediate repair deferred until the end.

### Step C. Count the accessible sites

Use the signed generators on $Q$. Projection carries each ball onto the corresponding quotient ball since every word lifts at its given start. Hence

$$
 |B_Q(0,R)|\le |B_X(x,R)|\le M\,|B_Q(0,R)|.
$$

Put $V=\mathbb R^k/\mathrm{span}_{\mathbb R}L$ and $d_*=\dim V$. Choose $d_*$ independent images of the coordinate vectors spanning $V$. They generate a copy of $\mathbb Z^{d_*}$ in $Q$. Every remaining coordinate has a positive integer multiple in this subgroup. Indeed the corresponding linear relation can be solved over the rationals in the chosen basis together with integer vectors of $L$, then cleared of denominators. There are just finitely many remainders. A ball contains all integer combinations of the chosen letters with total absolute coefficient at most $R$. In the opposite direction all coefficients grow at most linearly in $R$ and only finitely many remainders occur. This proves the stated growth estimate including $d_*=0$.

### What the large-scale metric remembers

Let $b_x=\sup_R D_x(R)$. Lift a shortest quotient path **backwards** from the desired endpoint $y$. It arrives in the same fibre as $x$, so a balanced trip from $x$ can reach this arrival point. Consequently

$$
 d_Q(\pi x,\pi y)\le d(x,y)\le d_Q(\pi x,\pi y)+b_x.
$$

The one-base theorem guarantees finite $b_x$ for each $x$ individually. Uniformity of the cardinality $M$ does not guarantee uniformity of these radii.

If $b_x\le B$ everywhere, the error is uniformly bounded. On $V$, take the norm with unit ball the convex hull of the projected signed generators. For $d_*=0$ the limit is a point. Otherwise each hop lies in this ball. Conversely, represent a projected displacement by real coefficients with minimum total absolute value and round each toward zero. The residual projected displacement is bounded, so only finitely many residual classes in $Q$ are possible by the rational lattice and finite-remainder argument above. They cost bounded extra hops. Thus $d_X$ differs from the norm of the projected displacement by a uniform additive constant. Projected sites are a bounded distance from every vector by rounding in the chosen basis. Dividing distances by $R$ gives vanishing errors on bounded rescaled regions.

**Isotropy obstruction.** For $d_*\ge2$ a finite polytope has boundary segments, whereas an inner-product unit ball is strictly convex. With equal hop times and a fixed finite repertoire, this strong form of reconciliation yields anisotropic fastest travel even in the limit. A different physical propagation law could have a different effective cone. A common smooth Lorentz metric has yet to be explained.

## 3. A finite experiment with stronger consequences

Use the [detached replay service](order_replay.md). After a batch only its counts and a receipt survive. Its actual effect must be reproducible on **any** starting site, which can be specified later. Use point-separating tests. For $r\ge0$ let $E_r$ be the set of permutations realized using exactly $r$ of each positive and each negative letter, in arbitrary order. Put $N(r)=|E_r|$. Exactly $\lceil\log_2 N(r)\rceil$ fixed-width bits suffice as a count of distinguishable effects when a decoding table is supplied. The bound is informational and excludes the cost of implementing that table.

Let $G$ be the group of actual transformations and $H=[G,G]$ its commutator subgroup. Use $|H|=\infty$ for infinite $H$. Then In this section the permutations act on sites directly. A presentation by words alone is insufficient if distinct permutations have the same public readings.

$$
 \boxed{\min(r+1,|H|)\ \le\ N(r)\ \le\ |H|.}
$$

**Proof.** Balanced words represent exactly $H$. Each becomes the identity when all letters commute. Conversely a product of commutators of words has a balanced spelling. Any finite balanced word can be padded by inverse pairs to one common inventory, so $E_r$ increase from the identity to $H$.

From any element of $E_r$, either conjugate by a signed generator or multiply by a basic commutator of two distinct generator types. One extra unit of each sign per letter is enough for either operation, padding unused pairs. If $E_{r+1}=E_r$, the set is closed under both operations. Starting at the identity one can now multiply by any conjugate of any basic commutator by conjugating out, multiplying, and conjugating back. The inverse commutator is obtained by exchanging its letters. These generate $H$, since killing them makes all generators commute. Thus every layer adds at least one new effect until saturation. This proves the bound.

**One finite certificate.** If at any $r\ge1$ the complete inventory admits at most $r$ different receipts with exact replay, then $H$ has at most $r$ elements. All its elements already occur at inventory $r-1$. Consequently $b_x\le2k(r-1)$ at every site. With a $b$-bit receipt one can take $r=2^b$. The underlying reason is that each balanced trip represents an element of $H$ with a uniformly short spelling. Its inverse physically returns the endpoint. The test requires a proof of coverage of all interleavings and all late starts. Sampling finitely many starts in an unknown world cannot certify it. The structural group-theory background is classical, including the [finite commutator and central quotient results discussed by Yadav](https://arxiv.org/abs/1011.2083). The elementary inventory argument above supplies its own proof for this contract.

## 4. Controls that constrain the interpretation

| Network and operations | Physical repair | Late receipt |
| --- | --- | --- |
| Translations in $\mathbb Z^d$ | Zero for every balanced trip | Zero bits. Every $d$ is possible. |
| The [growing paired tree](internal_realization.md), viewed on its completed links | $a^r b^r a^{-r}b^{-r}$ is a geodesic of length $4r$ | At least $\binom{2r}{r}$ effects by permuting the first half and fixing the suffix. Pad the lane call by immediate inverse pairs. |
| Same unlabelled line, two alternating matchings | Balanced words can finish $4r$ hops away | $2r+1$ effects, just logarithmic bits. |
| Two lanes, translation, global lane exchange and a switch only at column zero | At most one hop at every site | At least $2^r$ effects. |
| Same strip with only the switch at zero and translation | Finite at each base, unbounded across bases | Still at least $2^r$ effects. |

**Why the matching example matters.** Write the two reflections on integer labels as $A(x)=-x$ and $B(x)=1-x$. The orbit graph is a ray with a loop at zero. To obtain a full unlabelled line, use the two perfect matchings of the integer line, $A$ swapping $2j,2j+1$ and $B$ swapping $2j,2j-1$. In each action, a nonempty reduced alternating word of even length moves a site by repeated two-step translations. Odd length reverses parity on the full line and is a reflection in the integer-label model. Thus the same word pairs give distinct transformations in both actions. On the full line, start at zero and alternate $A,B$ for $4r$ steps. Assign each type $r$ positive and $r$ negative names, since it is its own inverse. Adjacent repetitions cancel. The possible reduced words are the identity and the two alternating orders of lengths $4,8,\ldots,4r$. All occur by padding. The identical simple line with translations has zero repair. Operation identity is a substantive input. A law about physical geometry needs a reason for its choice of transport operations.

**Why the strip distinguishes the demands.** Walk $r$ columns forward and back. On the outward leg, apply the exceptional switch at an arbitrary even subset of the $r+1$ visited offsets, padding the remaining switch budget by inverse pairs. A late start at column $-j$ tests membership of offset $j$. These $2^r$ effects remain distinct. For any fixed start the net displacement is at most a lane change when the global exchange exists. With only the origin switch, a lane change from column $j$ costs $2|j|+1$. A balanced trip can effect it by switching at zero and at the nonzero starting column. The two versions distinguish local reunion, uniform reunion and global replay.

## 5. Where the foundational question has moved

The negative model pays for every message. It could also afford to retrace a trip for work proportional to its length. The condition that makes a difference is a right to reunite **with vanishing proportional overhead**, or an independently justified finite boundary that must reproduce an arbitrarily long private ordering on a fresh input. The founding acts and the two laws supply neither the right nor the stable set of inverse-labelled calls.

A direct next experiment is to let two parties execute interleaved calls independently and hold them responsible for a joint obligation after their private trails expire. Permit waiting, acknowledgements, replication and route changes. Compare a fresh exact joint judgment with a single shared bit of agreement. Price all preserved state and require the same ordinary service in both regimes. The target is a reason for sublinear repair that survives these competing protocols. If an inexpensive linear return remains admissible, record the extra demand as a physical hypothesis.

## 6. Reproduce

From the repository root with Python 3.10+ and Agda 2.8.0, with no outside libraries needed for these checks.

~~~powershell
python verification/paper2_geometry_origin/verify_internal.py
python verification/paper2_geometry_origin/verify_return_cost.py
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/InternalLine.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/InternalRelay.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ReturnCost.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ReconciliationBound.agda
~~~

[ReturnCost.agda](../../proofs/agda/RecordGeometry/ReturnCost.agda) checks the confinement and lifting inequalities given shortest routes and the linear loop estimate. [ReconciliationBound.agda](../../proofs/agda/RecordGeometry/ReconciliationBound.agda) proves the finite test for an arbitrary finite family of operations with agreement preserved under each operation. The proof exhaustively searches short words using decidable receipt equality only, constructs a stable layer, then shortens longer words by induction. The group application, inventory padding, lattice elimination, rank and large-scale norm arguments are mathematical proofs in this note.

[The finite check](verify_return_cost.py) covers all 15,017 ordered pairs of permutations on one through five sites via 983 representatives, grouping only by relabelling the first permutation. It checks 335,721 within-component distance inequalities with multiplicities. The first full balanced inventories occur at $r=1,2,3,4,5$ on 3,953, 2,304, 5,880, 2,400 and 480 pairs respectively. Here the scan starts at one, so a trivial group is counted at one. The script also tests the infinite examples on bounded input families. No finite census substitutes for the unbounded arguments.
