# Does Use have to answer the same open query twice?

**A single published operation supplies both terms. The two requests to it still have different arguments.** The registered key identifies the section. None of the contracts examined makes the normalized type of a later application the complete input to a reader that changes the motive or reverses a specialization.

## Two routes in one context

Write $U$ for Unit, $*$ for its point and $E$ for the admitted opaque eliminator. Put $t(u)=E\,(\lambda x.U)\,*\,u$. Work in a common target

$$
P:U\to\mathcal U_0,\quad m:P(t(*)),\quad v:P(*),\quad u:U.
$$

Take the generic use $E\,A\,b\,x:A(x)$ with $b:A(*)$. Both maps below give the type $P(t(u))$ by ordinary stock conversion.

| Route | Images of $A,b,x$ | Term at that type |
|---|---|---|
| Change the family | $\lambda z.P(t(z)),m,u$ | $E\,(\lambda z.P(t(z)))\,m\,u$ |
| Change the argument | $P,v,t(u)$ | $E\,P\,v\,(t(u))$ |

The first route uses the same $u$ and changes the family. The second specializes the fresh variable in the ordinary use $E\,P\,v\,u:P(u)$. These are typed applications of a single open section. Their terms are distinct stock normal forms. Neither the point computation nor a claim about the first method's type has been used to identify $m$ with $v$. The authenticated computation for $t(*)$ is separate from stock conversion. Before the fresh head is admitted, the example is available only hypothetically or with a supplied operation of the requisite type.

For a reader converting the first route back to the generic family, success would give $F(P(t(u)))\simeq P(u)$. If it also owes $[t]F(P(u))\simeq F([t]P(u))$, these demands are inconsistent by [ForkExtension](../../../proofs/agda/Wall1/ForkExtension.agda). The actual Use checker is given a term and context as well as a type. Even an interface reissuing specialized terms under every admissible map can keep the original section and map. It need never implement this $F$.

There is a separate stronger test. Postcompose a family with $P(x)=Q(g(x))$, then ask for the old output at a new tree $s$. The visible index is $g[t]$ and the requested one is $g[s]$. If the assignment also changes the family on the second route, its answer must change accordingly. Keeping that second route fixed while altering only the first is an **independent** pair of requests. It is not the specialization of both occurrences by one common map. A requirement to forget those assignments while preserving the chosen replies needs its own authority.

## Which identity survives?

* The maintained `C:/DEV/book/appendices/app_a_two_laws_formal_axioms.tex` lines 98–113 and 126–136 require certified presentation changes and the specified typed congruence. Lines 300–346 and 400–406 require replay, a section per premise key, total specialization and retention of the family identity. The physical record condition at 789–810 refers to already retained claims. It does not declare each formal query type a complete record.
* `docs/LAW_V2_GENESIS_SCHEME_CALCULUS_V1.md` lines 425–444 and 469–473 put the checked context map on a premise occurrence outside the shared key. Lines 855–890 retain the family and sequential substitution in an instance. Lines 909–913 require quotient witnesses to respect the substitution action. Lines 1119–1148 distinguish total formation from transporting a coherent discharge, and 1202–1224 require weakening and replay of earlier discharges. The theorem concerns a family with its parameters. It supplies no quotient identifying applications by their result types alone.
* In `crates/pen-demand/src/gsc/compiler.rs` lines 26–81 and 189–230, the parameters are motive and method. The argument of Use is bound in its output. Compute references Use at the **identity** parameter map and evaluates the section at the point. See also `manifest.rs` line 654 there and `crates/pen-gf2/src/operational.rs` lines 2333–2358 for the checks on key, map and filler. Neither of the two later routes is a new premise edge here.
* The archived `docs/open_s0/public_use_v2/boundary.json` lines 59–77 and 206–224 and `reindexing_problem/result.json` lines 220–240 agree on Use family/port `8b013de6/176a97f4` and Compute `4836eb9e/b4f411c7` (digest prefixes). The latter's lines 280–389 and 535 onward record the source and actual constructor/weakening substitutions. Lines 3–11 report a proven raw algebra and an unresolved general dependent typing theorem. The closed specialization API in `crates/pen-demand/src/scheme.rs` lines 359–420 checks a different scope. The separate totality token in `crates/pen-type/src/dependent_context.rs` lines 697–716 and 768–808 requires no new beta boundary and tests closed assignments. Neither establishes a universal change-of-family reader on open Unit applications.

## A repeated open query in the recorded data

Paths below are under `docs/open_s0`. I compared the parsed normalized judgments. Both use B3 digest `4ca5ab35…` and eliminator `b8a64785…`.

| Record | Checked term | Checked type |
|---|---|---|
| `pen_unit_audit/result.json` lines 648–712 | $E\,P\,v\,u$ | $P(u)$ |
| `pen_contextual_rules/result.json` lines 5370–5474 | $E\,(\lambda z.P(z))\,v\,u$ | $P(u)$ |

The contexts, goal types, global heads, methods and arguments match literally. The motives differ. One experiment accepts a directly supplied open judgment. The other compiles a contextual motive under a lambda. See `experiments/pen-unit-audit/src/main.rs` lines 141–144, 198 and 238, `src/proof.rs` lines 317–335 there, and `experiments/pen-contextual-rules/src/main.rs` lines 86–98, 233–249 and 371–400 plus `src/syntax.rs` lines 240–249 and 333–341 there. The two different terms are compatible with one old Use operation. These archives exhibit the overlap at the identity tree. The nested $t$ example above is a derived comparison.

I traversed every object tagged `node = unit_elim` in the result files, counting occurrences including copies in transport schemas. CRP-1 has 31, four with nonconstructor scrutinee. All four enclosing `unit_dependent_use` execution records agree structurally, at lines 5370, 27233, 38279 and 43771. Its driver reruns the submitted schema at each publication (lines 451–474). THN-1 has three occurrences and repeats exactly that open schema once in `pen_token_history/result.json` lines 777–838. RCS-1 has 105, all at the constructor. None of UPA-1's eight `instances` contains a global in its submitted images or target context. Occurrence counts include repetitions of data and are not independent calls to one stored earlier assignment.

## Where a stronger demand could enter

Appendix A lines 180–236 and 239–254 provide a route through certified essential public use and a manifest-selected polarity. The registered declarations alone fail the particular deletion test in `public_use_v2/result.md` lines 49–95. The later `consumer_scope/laws/CS-U.md` lines 3–28 asks for dependent transport of an already registered comparison. Its sole base comparison is at the constructor. `activation_260913/IFR-1/contract.md` lines 14–31 explicitly retains the parameter package, and `activation_260913/EGR-1/contract.md` lines 8–23 concerns actual prefix overlaps, not coincident application types. The foundational [report condition](../../../papers/foundations_reality.tex#L394) concerns reader-chosen groupings of outcomes of a completed experiment. It cannot by itself license a new typed query or require one to discard an input before reissuing it.

## Source check

The companion root is `C:/DEV/old atomic folders/atomic-m1-integrated` at core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. I checked the four experiment registration and result hashes against their execution records and all recorded exit codes. This is a source and data check. I did not rerun the Rust experiments.

| File | SHA-256 prefix |
|---|---|
| Maintained Appendix A | `c2e77b77234b1c8a` |
| GSC specification | `2717b39ab3368f74` |
| PUD-v2 boundary | `71b153561bc93f12` |
| Reindexing result | `8d7ef4bb2b250ddb` |
| UPA-1 result | `d50f43e251ebe00b` |
| CRP-1 result | `dedb2cfa2694a6a8` |
| THN-1 result | `5c5141fcf9b28d09` |
| RCS-1 result | `a6d20b71d3dd8e8b` |
