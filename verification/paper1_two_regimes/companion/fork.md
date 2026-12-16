# Two later clients of one open Unit computation

**Two individually valid answers can disagree about the earlier computation.** With the first client using a constant family and the second retaining an opaque family, every pair of answer values is attainable from some common source. Yet 72 of the 81 ordered pairs of source choices fail when the first choice fixes the source for both clients. The difference is between asking whether a common source exists and checking the source already promised.

## What the experiment keeps

Run [fork.ps1](fork.ps1) from the repository root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\fork.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The script builds the original RCS-1 interpreter with a separate driver on an isolated copy of core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. It uses Rust 1.88.0, locked and offline. It pins the companion sources and the original RCS-1 and UPA-1 result files. [One process](fork.rs#L147) issues the nine open records. [Three more](fork.rs#L178) independently reopen the same table, reconstruct both checked substitutions and UPA transports at every index and save their mapped replies. [The reader](fork.rs#L613) recomputes all records and maps. The retained table and chosen index are supplied by the experiment. A UPA proof authenticates one step. It has no field requiring two later requests to share that index.

In $P:U\to\mathcal U_0,\ m:P(\star)$ put

$$
K=\lambda u.P(\star),\qquad W=\lambda u.P(u),\qquad G=P.
$$

Each [source word](specialize.md) is $E\,Q_2\,(E\,Q_1\,m\,\star)\,\star$. Number the words from 0 to 8 in lexicographic order of $(Q_2,Q_1)$ over $(K,W,G)$. Each takes two steps to the same $m$. The replies contain the full two freshly issued normalized UPA step and transport records. The table index and diagnostic class label are excluded when comparing replies.

## When the first reply determines the second

The three later maps keep $m$ fixed in the same context. They send $P$ to $K$ (C, constant), $W$ (D, dependent lambda) or $G$ (O, opaque). The respective numbers of distinct replies are 1, 4, 9. For each ordered pair of words the [stock check](fork.rs#L284) also compares their starting terms and tries reusing $d:D(\mathrm{start})$ at the other start for a fresh predicate $D$. Both tests fail exactly when the replies differ. The failure counts are 0, 56, 72.

[Every pair of maps](fork.rs#L221) is tested on every source. “Shared” counts distinct answer pairs obtainable from one word. “Duplicates” counts the nine words minus that number. “Independent” counts the Cartesian product of distinct answer values. The last two columns instead count ordered source choices $(i,j)$ out of 81, with the first request answered from $i$ and the second from $j$.

| First | Second | Shared | Duplicates | Independent | Some common word | Fixed word $i$ |
|---|---|---|---|---|---|---|
| C | C | 1 | 8 | 1 | 81 | 81 |
| C | D | 4 | 5 | 4 | 81 | 25 |
| C | O | 9 | 0 | 9 | 81 | 9 |
| D | C | 4 | 5 | 4 | 81 | 81 |
| D | D | 4 | 5 | 16 | 25 | 25 |
| D | O | 9 | 0 | 36 | 25 | 9 |
| O | C | 9 | 0 | 9 | 81 | 81 |
| O | D | 9 | 0 | 36 | 25 | 25 |
| O | O | 9 | 0 | 81 | 9 | 9 |

These three maps compose to the less discriminating map. Thus the second reply can be recovered from the first for all nine words exactly when the second map is at most as discriminating as the first. With all three possible future requests the opaque client alone forces nine distinguishable retained states for exact recovery in this panel. A fixed index into the known table suffices. The test establishes no general storage cost.

The [explicit challenge](fork.rs#L528) holds word 8 fixed. Word 4 gives precisely the same first answer under C and even under D. Its O answer passes independent verification. Paired with the C answer, it passes a check against word 4 and fails the [driver's check](fork.rs#L512) against word 8. Keeping the two substitutions lets the driver reconstruct the expected answers directly. A changed source proof also fails.

## What the original clients actually require

* [RCS-1 archive](fork.rs#L365). All nine shared programs and all nine expanded programs from `docs/open_s0/pen_replacement_sharing/result.json` reproduce the archived evidence. Six typed maps send each generic schema and its continuation equation to the corresponding Unit and Unit-to-Unit cases. The driver also substitutes $A=P(\star)$ and $x$ equal to each start into the archived generic pair's continuation. Each projected equation normalizes to equality of the selected start with itself. This is a typed substitution into that equation. The archive constructs the concrete programs independently.
* In a combined run of two archived pair clients, keeping separate references for Unit computation and Unit-to-Unit transport succeeds. Retargeting the latter to the former while retaining its expectation fails with `reference changed expected boundary`. The RCS interpreter checks the expectation against the referenced schema before execution. It has no operation accepting a single prior word followed by two later maps.
* [Additional RCS programs](fork.rs#L434). Starting from the pair pattern, use $(x,\mathrm{word})$ with $x:P(\star)$ last in the context and a wrapped word in the second component. All four first projections and their continuation transports have identical checked results. The original Unit transports distinguish the words. All 16 independently referenced pairs pass. Only the four diagonal pairs pass when both consumers name one step. The checker enforces these supplied references. The archived programs do not install this four-way choice.
* [UPA-1 archive](fork.rs#L317). Rechecking the eight archived equations and transports from `docs/open_s0/pen_unit_audit/result.json` succeeds. Applying their checked maps to the nine words produces 9, 9, 4, 1, 1, 1, 1, 4 distinct complete replies in archive order. For a single step the bare and wrapped dependent motives have different raw substituted claims in all eight cases and coincide after normalizing the images in six. The generic and weakening cases retain the distinction.

## Distinguishing power versus a typed factorization

For $R(a,b)=E\,(\lambda u.U)\,a\,b$ define $s(u)=u$, $t(u)=R(\star,u)$ and $w(u)=R(t(u),t(u))$. The [additional test](fork.rs#L551) assigns $P$ to $\lambda u.Q(h(u))$ and $m$ to a fresh method at $Q(h(\star))$ for each $h=s,t,w$. All three partition the nine words identically, with class labels $0,1,1,2,3,3,2,3,3$.

The typed maps from $s$ to $t$ and from $t$ to $w$ send the intermediate family to $\lambda x.Q(R(\star,x))$ and $\lambda x.Q(R(x,x))$ respectively. Both composites agree with the direct assignments on both steps of every word. Keeping the family and method literally unchanged going backwards from $t$ to $s$ fails typing. This last control rules out only that proposed reverse map.

## Sixteen assignments with the same method type

The [depth-four test](fork.rs#L709) uses all binary strings $b$ of length four. Reading from the outside in, a bit of 0 selects $\star$ and a bit of 1 selects $u$ for the corresponding left leaf. The final right leaf is always $u$. Put

$$
h_b(u)=R(l_1,R(l_2,R(l_3,R(l_4,u)))).
$$

All 16 assignments $P\mapsto\lambda u.Q(h_b(u))$ use the same target context. At $\star$ each method type normalizes to the literal $Q(R(\star,R(\star,R(\star,R(\star,\star)))))$. The driver checks that the same free method has this type for every assignment. The stock kernel distinguishes all 120 unordered pairs of motives. The [Agda antichain theorem](../../../proofs/agda/Wall1/ForkAntichain.agda#L91) supplies the stronger conclusion for its substitution calculus. A factor between two such assignments implies equal strings. The finite kernel comparisons on their own establish only inequality.

The 16 assignments each give the same four classes of complete replies on the nine words, with labels $0,1,1,2,3,3,2,3,3$. Across all 144 combinations there are 49 distinct normal starting terms. The word with two frozen motives gives the single common start. The other three classes give different starts for every assignment.

For each source, target and word, the [reader](fork.rs#L649) inspects just the two outer motives of the normal start. A body is frozen if it agrees with its image after substituting the point and weakening. The [renderer](fork.rs#L691) receives those two bits and the target assignment. It reproduces the full normal starting term in all $16\times16\times9=2{,}304$ cases. Each expected term was independently checked using the target substitution, both UPA steps and their transports. This mirrors [Reader.recovers](../../../proofs/agda/Wall1/ForkAntichain.agda#L119). Reading the bits and constructing the requested term are driver operations.

| Control | Failed comparisons out of 2,304 |
|---|---:|
| Copy the source term unchanged | 1,920 |
| Always return the target with both motives frozen | 2,048 |
| Choose the most frequent target separately for each pair of assignments, ignoring the observed term | 1,280 |

## One normalized input, two required outputs

The [open query test](fork.rs#L827) uses $t(u)=R(\star,u)$ and $s(u)=R(u,u)$. In the context $P:U\to\mathcal U_0,\ m:P(R(\star,\star)),\ u:U$ the client receives the image of $P(t(u))$ and asks for the corresponding image of $P(s(u))$. Extend the same context by $v:P(t(u))$ and check two maps into it.

| Map | Normalized input | Required output | Does $v$ inhabit the output? |
|---|---|---|---|
| Ordinary weakening | $P(t(u))$ | $P(s(u))$ | No |
| $P\mapsto\lambda x.P(t(u))$, $m\mapsto v$, $u\mapsto u$ | $P(t(u))$ | $P(t(u))$ | Yes |

The raw inputs differ. Their normal forms agree literally. The stock kernel distinguishes the two outputs. Keeping the map lets the driver apply it to the requested query and verify the correct result on both paths. Both crossed choices fail. So does reusing fixed evidence $d:D(\mathrm{output})$ in either direction for a fresh $D:\mathcal U_0\to\mathcal U_0$. After closing $u$ at $\star$ with both $m$ and $v$ still free, both inputs and outputs normalize to $P(R(\star,\star))$ and $v$ works on both paths.

[Wall1.ForkAlias](../../../proofs/agda/Wall1/ForkAlias.agda) proves the general obstruction when only the normalized query is delivered and further assignments can change $P$. [Wall1.ForkExtension](../../../proofs/agda/Wall1/ForkExtension.agda) treats the separate requirement of commuting with substitution at the fresh variable. The native driver supplies these two test maps and the request for the second image. It establishes no historical obligation for a registered client to answer after the map has been discarded.

## Output checks

| File | SHA-256 |
|---|---|
| `fork-wire.json` | `8C821E8BDA2FF496613DC84B5D96923F0E261085E36B538563A308DABD8C0AE6` |
| `constant.json` | `7227E3FA99FD66B99F406B743BB769D8077108F1466FB9024D3D0F2C43278D9D` |
| `dependent.json` | `726D91F6133E841CBE4F11BD5BCCDD82711F61D1EDDF2A1BD74900A336B473CC` |
| `opaque.json` | `C74C23E26DD707D10575765637EE3686A57EA9A148AE0E9849473B791AE810F0` |
| `fork.json` | `4B73D49B3C99802531038A2E6076C6CAE98C8C882C7F058C41B7ED821165184D` |
| `spines.json` | `A900E2C89C40F48115B64AAFED6C8E5417BE93165252923E8EBAD36B26826B34` |
| `alias.json` | `43BAA92B656BF9CC32175FBC99F57100267878569010539358900B748910B845` |
