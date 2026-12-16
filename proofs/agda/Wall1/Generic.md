# Which changes can one reader recover?

[Paper 1, Technical Postscript 3ae.1–3ae.8](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=83) follows the [question about the generic target](Fork.md) through two assignments to one registered Use section. The generic application is available after publication. The source, its checked maps and its method can be retained. The [audit](../../../verification/paper1_two_regimes/companion/generic-audit.md) finds no requirement for a client to edit an earlier assignment solely from a later observation.

## An example that separates the requirements

Stock conversion uses beta and pair projections. The published $E$ stays opaque. Its computation at the point is separately authenticated. Write $R(a,b)=E\,(\lambda x.U)\,a\,b$. A tree has leaves $u,\star$ and nodes $R$. It is live if $u$ occurs. Write $t[c]$ for plugging $c$ into all variable leaves. Let $H_t(g)=\lambda x.g(t(x))$ and $C_t(g,b,a)=E\,H_t(g)\,b\,a$.

Take $L=R(\star,u)$, $D=R(u,u)$ and $r=R(\star,\star)$. Change $L$ to $D$, keeping the later assignment $(g,b,a)$ fixed. Both methods have domain $g(r)$.

| What the reader sees | Task | Result |
|---|---|---|
| Source and supplied assignment | Reissue the use | Substitute the entries |
| A forward reduct of $C_L(g,b,a)$ | Return $C_D(g,b,a)$ up to conversion | Works after every further substitution |
| Any triple including the generic one | Extend that edit naturally to all applications | Impossible |
| Just normal $g(L(a))$ | Recover $g(D(a))$ | Impossible even with live trees |
| Normal $g(r)$ and $g(L(a))$ | Recover $g(D(a))$ | Works for arbitrary raw $g,a$ admitting the two observations |
| The same two types plus a commutation requirement at $(P(\star),P(u))$ | Recover the type and honor that generic request | Impossible |

[GenericBoundary](GenericBoundary.agda) puts these tests on the same example. The wrapped generic call is outside the input domain even up to conversion (`outside`). The final two impossibility proofs for generic extension are `no-square` and `no-pair-square`. There is also a collision of complete composite assignments when the first index is constant. An implementation editing a designated earlier stage can keep the later map separately.

## What exactly is proved?

The proofs quantify over raw syntax. A changed method domain must be checked to use an answer as a typed application. A method type alone supplies no inhabitant, publication or computation receipt.

1. **Recovering the source entries.** [GenericCall](GenericCall.agda) recovers all three entries from any forward reduct of an opaque application. Conversion of whole applications is equivalent to componentwise conversion. Every source expression replays up to conversion. [GenericCallPaths](GenericCallPaths.agda) compares $C_t(P,m,u)$ with $E\,P\,v\,t(u)$ in one target. The two types agree. The direct terms are stock distinct even at the identity tree. The method domains agree exactly at the two leaves.
2. **Delivered applications.** [GenericMark](GenericMark.agda) locates inserted copies using the minimum application depth of a marked variable, including under binders. [GenericImage](GenericImage.agda) lifts reductions through inert insertion and edits the resulting motive even when $g$ is arbitrary. In [GenericService](GenericService.agda), `Partial` exists iff $t$ is live or $s=t$. Correctness on every forward reduct already implies congruence and commutation with all substitutions on this domain (`DeliveredLaws`). A common reduct forces a common answer. No normal form is assumed here.
3. **Generic applications.** [GenericRight](GenericRight.agda) proves and decides exactly when a raw answer specializes to $H_s(P)$ under $P\mapsto H_t(P)$. [GenericOutput](GenericOutput.agda) proves the corresponding necessity for arbitrary raw replies specializing to whole applications, without assuming an $E$ head on the reply. [GenericService](GenericService.agda) proves `Total` exists iff $s=t[c]$. Its value at the generic triple represents all replies. Even `Square` at the wrapped generic input forces this condition. Compare [the opposite order](ForkFactor.agda), a subsequent map acting on $H_t(P)$, which requires $s=c[t]$.
4. **One method domain.** [GenericFixed](GenericFixed.agda) relates domain conversion to $t[\star]=s[\star]$. Under this condition both factor tests reduce to leaving the tree alone or freezing every variable to the point. With a live target only the first is possible. The generic specialization keeps the method slot name while changing its declaration from $m:P(\star)$ to $m:P(t(\star))$.
5. **One type.** [GenericHidden](GenericHidden.agda) proves that a reader of only the normal result type exists iff $s=t$. Two live tests suffice even when both hidden choices are live. [GenericCost](GenericCost.agda) fixes $a=r$ and takes distinct $t,s$ agreeing at the point. Over tree families $Q(h(-))$, the right-associated index with $n+1$ copies of $t[r]$ has exactly $2^{n+1}$ different replies and the same minimum number of messages. Each position was the variable or a literal copy. Fixing the last position to the variable gives a live subfamily with exact cost $2^n$. These counts concern that fibre at fixed argument.
6. **Two types.** [GenericObservation](GenericObservation.agda) proves necessity (`Lower`) and sufficiency (`suffices`) for a reader of just the normal method and result types. The criterion is $t[\star]=s[\star]$ together with liveness of $t$ or $s=t$. [GenericTemplate](GenericTemplate.agda) proves that for a fork the inputs share one normal open body, without assuming normalization of $a$. [GenericAnchor](GenericAnchor.agda) reconstructs the desired instance of this body by comparing the two inputs at bounded application depth. The result is correct up to conversion.
7. **One more pair.** [GenericPair](GenericPair.agda) proves commutation for every correct reader on actual observations whenever the new observations can be normalized. Just one additional equation at the generic pair forces $s=t$ or $s=t[\star]$. Abstract the generic reply over $u$ to obtain the preimage of $H_s(P)$ and apply the factor test. Either projection gives the corresponding total reader. The lower bound needs no assumption that the two observations may be supplied independently.

## Checks and next experiment

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) includes all fifteen safe modules and [an independent tree enumeration](../../../verification/paper1_two_regimes/generic.mjs). At depth three it compares 2,090,916 ordered pairs. Only 2,866 of the 163,220 pairs with a shared method domain pass either factor test. All of those pass both. At depth two the two-type test covers 366 choices of live $t$ and compatible $s$, each with 38 families and 38 arguments. All 528,504 trials succeed. Omitting the method type creates conflicts for all 333 nonidentity edits.

The separate [native reproduction](../../../verification/paper1_two_regimes/companion/generic.md) includes eight constructor cases, the two paths, sixteen comparisons of later families and 42 typed assignments with independent argument changes. It pins three output hashes. The source checks and bounded examples do not prove general adequacy between Rust and Agda.

**Follow-up.** [Authenticated transport](Transport.md) compares the two closed routes, gives the least number of directed uses, and tests the generic obstruction again with the judgmental equation in conversion. A method type that distinguished two requests in stock syntax can lose that distinction after normalization.
