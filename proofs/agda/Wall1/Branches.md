# Which program was selected?

[Paper 1, Technical Postscript 3ab.1–3ab.7](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=61) continues the [test of actual clients](Consumer.md). The central results are [the exact two minima](BranchOpaque.agda) and [the additional obstruction for two presentations of the motive](BranchHead.agda).

**A choice can be made early. The verified Unit obligation still selects one filler.** The new minima apply if a caller can require the exact result of a selected program at an independent fresh argument. The [source audit](../../../verification/paper1_two_regimes/companion/branches-audit.md) and [two-process native check](../../../verification/paper1_two_regimes/companion/branches.md) separate this premise from the registered search.

## 1. Three answers and two kinds of equality

Write $P^\circ=\lambda u.P(u)$ and $K_t=\lambda u.P(t)$ for an opaque family $P$ and a term $t$ independent of $u$. Given $m:P(\star)$ and a free $z:U$, compare

$$
a(z)=E\,P^\circ\,m\,z,\quad
b(z)=E\,K_z\,a(z)\,z,\quad
c(z)=E\,P^\circ\,(E\,K_\star\,m\,z)\,z.
$$

At $\star$ the respective lengths of the authenticated chains to $m$ are 1, 2 and 2. The direct one-step requests for the longer programs fail. At fresh $z$, holding evidence indexed by $b(z)$ fixed and using it at $c(z)$ fails in the native checker. The same test succeeds for a constant family, even with the method still free. The tests repeat with bare $P$ throughout in place of $P^\circ$.

In Agda, [direct programs](DirectedEvidence.agda) start at $\star$, end at $z$ and use conversion, composition and calls moving from $P(A[\star])$ to $P(A[t])$. Auxiliary symbols are binary Unit operations. Their assigned bodies can use their inputs, $\star,z,R$, with $R(b,\star)\simeq b$. The ambient $z$ is fixed up to conversion. There is no operation taking or returning the opaque evidence. [The answer syntax](SuffixSyntax.agda) compares terms by congruence, symmetry, transitivity and constructor computation. The native stock kernel treats $E$ as opaque. A chain of authenticated steps need not be a single accepted instance. No theorem here identifies the two checkers.

## 2. One necessary step, with all surviving calls on either side

The following lists are in execution order. The Agda lists put the newest call first.

* [BranchMotive](BranchMotive.agda) classifies the motive of any surviving contextual call. With $t$ different from point after normalization, $A[t]\simeq\star$ forces $A\simeq\star$. At $A[t]\simeq z$ either $A$ returns the free variable or it returns its bound input and $t\simeq z$.
* [BranchFlow](BranchFlow.agda) uses pruning before any operation assignments. Every intermediate index prunes from $z$, so its normal form is $\star$ or $z$. A return from $z$ to $\star$ is impossible. The unique change has a fixed position in the original program. The calls staying on each side may disappear when assigned point arguments. `real` compares this analysis with the actual [evidence compiler](TerminalEvidence.agda).
* [BranchMarked](BranchMarked.agda) recovers a pair $(u,v)$ of lists of nonpoint normal Unit arguments. The answer applies the $K_\star$ calls of $u$, the one $P^\circ$ call at $z$, then the $K_z$ calls of $v$. `classifies` and `class-eq` give the representation and reconstruction, `stable` and `unique` give necessity, and `layout` and `delivers` realize the two banks of positions. `erased` forgets the position of the change.
* [BranchHead](BranchHead.agda) extends the language with a bare $P$ step and both constructor rules, without eta. `classify` proves that every open derivation fixes the presentation of the changing call before assignment. `seen` detects a surviving bare call and respects conversion. Expanding bare calls recovers the previous lists. `recover` proves sufficiency of these observations. `Menu.uniform` rules out a mixture of heads, `Two.impossible` already with both lists empty. `Menu.With` implements either uniform head at the exact minima below. `at-point` checks computation after assignment.

## 3. Exact cost for one fixed evaluator

For $M>0$ distinct requested pairs with a common presentation, define $L=\max_i|u_i|$ and $R_{\max}=\max_i|v_i|$. There are two independent resources.

| Resource | Least amount | Scope of necessity |
|---|---|---|
| Calls acting on evidence in the original program | $L+1+R_{\max}$ | Even arbitrary correlated assignments of Unit operations |
| Reusable binary fields | Least $k$ satisfying $M\le 2^k$ | Projection fields, including every assignment satisfying the guard |

[BranchOpaque](BranchOpaque.agda) proves `Menu.lower`, `Menu.bits`, `Minimum.least` and `Minimum.With.exact`. Finite maxima have witnesses. No single row need attain both. [BranchSelectors](BranchSelectors.agda) compiles the padded rows into trees of Unit expressions, using the same selector fields across all positions. Spare codes select an existing row. The Agda interface takes a proof of the chosen numerical capacity. The lower and upper bounds together give the least $k$. These are measures of a fixed program and its inputs. They do not count tree size, all calls inside Unit subterms, evaluation time or storage of raw certificates.

For $a,b$ the minima are two positions and one bit. For $b,c$ they are **three positions and one bit**. Put $F(\star,z)$ before the central call and $F(z,\star)$ after it. First projection gives $b$, second gives $c$. At constant Unit with point method both replies have word $zz$, costing two positions and zero bits.

[BranchGuard](BranchGuard.agda) derives projectionhood from the equation $F(t,t)\simeq t$ at a genuinely fresh $t$. A diagonal using only the old $z$ admits the ambient return. In the one-variable grammar $R(F(z,z),F(\star,\star))\simeq z$ suffices. The guard is a test on assignments, with no new reduction rule. `Recovery` normalizes arbitrary passing assignments to the binary service. Without the test even one unrestricted body can choose among many arguments of a single optional call.

## 4. The weaker observation and the timing of storage

At $P$ constantly Unit and $m=\star$, [BranchPivot](BranchPivot.agda) proves a necessary occurrence of $z$ in the open program. [BranchWords](BranchWords.agda) reads the surviving word of right arguments back from the resulting Unit expression. [BranchPlan](BranchPlan.agda) proves that an evaluator exists exactly when each word has a chosen $z$ with at most $l$ earlier and $r$ later letters for some common $l,r$. Its cost is minimized over $l+1+r$. [BranchSearch](BranchSearch.agda) computes a minimum or refutes feasibility for a finite list. [BranchBounds](BranchBounds.agda) proves cost $N$ for powers through length $N$, worst case $2N-1$ for arbitrary admissible words through length $N\geq1$, and impossibility for unbounded powers.

[BranchRecord](BranchRecord.agda) distinguishes the open constructor law from computation after assignment. [BranchOpaque](BranchOpaque.agda) extends the obstruction to the full pairs in `Menu.unguarded`. With completely opaque auxiliary operations the open law forces every requested pair to agree. The finite construction requires the constructor equation after choosing an admitted assignment.

[BranchGround](BranchGround.agda) proves a separate storage obstruction for contextual replies. Allow any sets of earlier Unit and evidence fields, and a fixed reader that can also see the old inputs and a fresh $z$. Specialize all old Unit variables to $\star$ and all earlier evidence to one method, leaving the later $z$ and $P$ independent. `typed` verifies legality. `collapse` shows that every field then loses its influence. `collision` excludes even $b,c$ under this requirement. An operation accepting a later argument, access to raw syntax or a restriction on the permissible substitutions changes the experiment.

## 5. Replays and the remaining obligation

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) checks these fourteen safe modules and the [independent enumeration](../../../verification/paper1_two_regimes/branches.mjs). The latter compares the positional formula with exhaustive padding of all nine layouts for 17 marked rows of length at most three over $z,R(\star,z)$. The $131{,}071$ nonempty menus have counts $1,12,738,15120,115200$ at minima one through five. Forgetting the mark saves zero, one or two positions in $44{,}069$, $77{,}146$ and $9{,}856$ cases, respectively. It reduces the binary minimum in $51{,}772$ cases. The check separately tests 4,040 unmarked menus, 58,100 code readings and 15,764 raw selector bodies.

The [native launcher](../../../verification/paper1_two_regimes/companion/branches.ps1) runs separately or via `-OpenSeeds`. An earlier Functions client checks a chosen body at a fresh argument, but its archived assignment leaves that body open. Specializing its equation to either later program passes stock typing and function beta. Rerunning the literal expression through the contextual dispatcher redirects it to the Unit profile and fails. The experimental policy that rechecks the original certificate, support and typed image is an additional control.

**Follow-up.** [Authenticated replay](Specialize.md) traces shared computation and later continuation tests. In the outer Unit fragment the normalized endpoints determine the current list of instances. They may lose the earlier choice and earlier permission requirements. A constant family can merge every normalized start at fixed length and method in the common-type profile.
