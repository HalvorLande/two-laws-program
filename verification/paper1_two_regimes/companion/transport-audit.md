# Which dependent use of the inner computation is justified?

**The admitted judgmental equation suffices to compute the argument route in the free completion.** The predicate transport receipt covers a single constructor instance. Using its conclusion inside another dependent expression requires a rule of the consuming calculus. These two statements concern different interfaces.

## The comparison after closing the argument

Use the [two routes](../../../proofs/agda/Wall1/Generic.md) with $U$ the Unit type, $R(a,b)=E\,(\lambda x.U)\,a\,b$ and $r=R(\star,\star)$. Let $h$ be either $L(u)=R(\star,u)$ or $D(u)=R(u,u)$. Both have $h(\star)=r$. Work with $P:U\to\mathcal U_0$, $m:P(r)$ and $v:P(\star)$. Put $k(x)=E\,P\,v\,x$. For contextual motives use the corresponding $E\,(\lambda y.P(y))\,v\,x$ throughout the calculation. Swapping the two spellings mid-proof would need a separate comparison.

| Interface | Consequence for $A=E\,(\lambda y.P(h(y)))\,m\,\star$ and $B=k(r)$ |
|---|---|
| Stock beta and projections | Both have type $P(r)$. The opaque head never contracts. |
| Separate authenticated instances | Obtain $A\to m$, $r\to\star$ and $k(\star)\to v$. The scrutinee of $B$ fails the constructor test. |
| Least typed congruence of the verified judgmental equations | $P(r)\equiv P(\star)$ and $B\equiv k(\star)\equiv v$. Thus $A\equiv B$ if and only if $m\equiv v$ in the converted fiber. |
| Small-predicate transport with instantiation and composition | For each admissible $D(x,z)$ with $x:U,z:P(x)$, carry evidence from $D(r,B)$ to $D(\star,v)$. This is a directed conclusion. |

In the third row, use application congruence at the fixed section $k$ and type conversion along the same inner equation. Symmetry and transitivity give both directions of the test on $m,v$. This argument also works at any closed tree $h(\star)$. A fork reduces by first computing its right branch to $\star$, then taking its constructor computation, then computing the left branch. It gives no equation $u\equiv\star$ for a free variable. The two freely supplied methods still require their own link.

For the last row suppose $e$ acts on every small predicate on $U$ along $r\to\star$ and $b$ acts on predicates on $P(\star)$ along $k(\star)\to v$. A client that can instantiate and compose these actions can send $d:D(r,B)$ to

$$
 b\bigl(\lambda z.D(\star,z)\bigr)
 \bigl(e\bigl(\lambda x.D(x,k(x))\bigr)\,d\bigr)
 \;:\; D(\star,v).
$$

The middle type is exactly $D(\star,k(\star))$. This uses a predicate on the graph of $k$, so no sum type or equality-valued large motive is needed. In the same way, to transport $F(R(a,b))$ first transport along the right branch under $y\mapsto F(R(a,y))$, then along the constructor step and the left branch. This is a mathematical composition of rules. A program using $e,b$ as object functions requires those terms and application to be available. A contextual implementation can instead check the two specialized judgments and their matching intermediate boundary.

The graph argument concerns the paired index and value. A separate question fixes a particular action $\tau_P=e(P)$ and asks about $\tau_P(B)$ and $v$ **in one fiber**. For the identity body certified by conversion, the computation in the third row gives the required comparison. For a hypothetical action with just the displayed transport type, the graph argument alone never mentions $e(P)$ and supplies no law relating actions on different predicates. See the [open operand control](action.rs#L52) and [naturality test](../../../proofs/agda/Wall1/Action.md). Small arrows, if available, even let one form a reverse map $e(\lambda x.P(x)\to P(r))\,\mathrm{id}:P(\star)\to P(r)$. Constructing this map does not prove an inverse law. No step in the graph argument changes an earlier assignment or requires the [one generic square](../../../proofs/agda/Wall1/GenericPair.agda).

## Trace of the authority

Source paths below refer to `C:/DEV/old atomic folders/atomic-m1-integrated`, core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. Archive paths are relative to its `docs/open_s0`.

1. **Law and registration.** The maintained `C:/DEV/book/appendices/app_a_two_laws_formal_axioms.tex` lines 126–147 and 765–781 define the free completion by the least typed congruence containing the verified equations and the older judgmental equalities. Lines 316–346 require a common section and its checked specializations. `docs/LAW_V2_GENESIS_SCHEME_CALCULUS_V1.md` lines 366–396 distinguish an equation clause, an existing equality and a path term. Lines 1120–1148 distinguish formation from coherent discharge. `crates/pen-demand/src/gsc/compiler.rs` lines 195–230 bind Compute to Use at the identity map. `consumer_scope/source.json` lines 155 and 250–264 specify `judgmental_fresh_head` and `generated_use_beta` at Use key `8b013de6/176a97f4`. This is the reason for testing judgmental congruence. [Paper 0's report condition](../../../papers/foundations_reality.tex#L384) by itself does not grant a conversion rule.
2. **Scope of a universal transport witness.** `consumer_scope/laws/CS-U.md` lines 3–28 explicitly extend Law 1 for each already required comparison. The small-predicate type $\prod_{F:T\to\mathcal U_0}F(l)\to F(r')$ lives in $\mathcal U_1$. The archive's `consumer_scope/RESULT.md` lines 14–30 and 42–68 give one extra internal comparison for CS-U alone. It depends on the generated use. A test supplying an arbitrary operand checks the client. It does not ground that operand. `reflection_v3/result.md` lines 95–116 and `fixed_adjunction_v4/result.md` lines 70–86 work in an explicit identity-type metatheory.
3. **BT-1 and BR-1.** `beta_transport/RESULT.md` lines 21–66 give the exact identity-body proof by typed weakening, application congruence and conversion. `crates/pen-beta-transport/src/lib.rs` lines 41–116 bind the original equation and seal, then rederive and compare the full receipt. `src/exact.rs` there, lines 80–104, requires the registered goal. `beta_transport_replay/RESULT.md` lines 29–42 limit this add-on to the derived rule. The stock normalizer is unchanged.
4. **UPA-1.** `experiments/pen-unit-audit/src/proof.rs` lines 241–290 instantiate the clause at checked images and check the exact equation. Lines 339–438 require the prescribed $\lambda F.\lambda d.d$ at the transport type. The stock checks cover the reflexive source, the target's formation and weakened premises. The specialized proof rule concludes the converted judgment. Its Rust result is a proof record. The bare lambda alone still has only its ordinary stock typing. `pen_unit_audit/result.json` lines 8166–8233 show the exact $r\to\star$ instance in empty context, with its transport recorded at line 9009. `pen_unit_audit/RESULT.md` lines 93–115 distinguish the other direction $\star\to x$ via the eliminator and the failure of large-motive use.
5. **CRP-1 and RCS-1.** `experiments/pen-contextual-rules/src/syntax.rs` lines 364–377 generate fresh predicate and evidence slots and a conclusion using the evidence slot. `src/main.rs` there, lines 192–228 and 251–294, insist on the literal constructor and exact schema, then compare the converted body against UPA-1. Object functions require their own public support (`src/syntax.rs` lines 154–178, 286–295). A contextual open judgment is already available before that publication. `experiments/pen-replacement-sharing/src/main.rs` lines 152–214 let two consumers share a checked instance. Its native continuation starts from the computed endpoint. See the [specialization audit](specialize-audit.md) and [native transport experiment](transport.md).

## Archive checks

For each directory I checked the registration against its recorded hash, the listed input and artifact hashes, run exit codes and log hashes. The last column counts occurrences of the UPA transport proof rule in `result.json`, then distinct proof records by structural comparison. A dash means the earlier archive predates UPA.

| Directory | Input files | SHA-256 prefix of registration | SHA-256 prefix of result | Occurrences / distinct |
|---|---:|---|---|---:|
| `consumer_scope` | 248 | `adb8d8a4b2f17455` | `13ef8765ded902a2` | — |
| `beta_transport` | 256 | `b92528b5533278be` | `f8b9992458d77c55` | — |
| `beta_transport_replay` | 267 | `a55404e3ddab5aff` | `94b5e585f038df70` | — |
| `pen_unit_audit` | 755 | `8e46fb582f47c346` | `d50f43e251ebe00b` | 8 / 8 |
| `pen_contextual_rules` | 766 | `5a226b78c7b750dd` | `dedb2cfa2694a6a8` | 9 / 3 |
| `pen_replacement_sharing` | 775 | `a5209553e31d4e00` | `a6d20b71d3dd8e8b` | 9 / 9 |

The BR-1 receipt matches the one in the UPA package exactly. Its origin carries the same clause `02a6b302` and extended boundary `43fc6748` as the BT-1 result and CS-1 source. All 26 proof occurrences use the literal constructor and the newly bound evidence variable. The nine contextual records all report stock rejection of the transported judgment and equality of the normalized public and proof targets. This checks those archives, without rerunning their original drivers. The maintained Appendix A, GSC text and CS-1 source have SHA-256 prefixes `c2e77b77234b1c8a`, `2717b39ab3368f74` and `6266b4bcd31cc459`.
