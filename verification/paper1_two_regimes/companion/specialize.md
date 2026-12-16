# What survives a second substitution?

**A public decision about an earlier request cannot in general be recovered from its normalized endpoint, even when the checked composite substitution and lifted evidence map are retained.** The counterexamples below give different public decisions for identical retained data. A fresh endpoint request is still checkable on its own terms.

## Reproduce

Run [specialize.ps1](specialize.ps1) from the repository root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\specialize.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The script builds an isolated copy of core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with Rust 1.88.0, locked and offline. It checks the experiment source hashes, then starts [two separate processes](specialize.rs#L206). The issuer saves the public worlds, registered Unit and Functions computations, transports and two additional Unit chains. The [reader](specialize.rs#L709) reconstructs the authority, reopens the worlds and compares fresh executions with those records. A changed publication and a modified Unit authority fail reconstruction. A saved transport result alone lacks the requisite authority packet. The public state contains publication bundles and grants. Saving particular requests and comparing their executions is an extra driver policy.

| File | SHA-256 |
|---|---|
| `issue.json` | `C626F2846CAD2C1DD87C7DFEBF32153A726296FC3C79E7779514FCE16504B626` |
| `specialize.json` | `112158ED04DB2396EC541C098040E1A4BE225D3152EDFBB88E68050CC8566749` |
| `nine.json` | `3E40872EA5B2C2929EFD4C6AB394CEFECDF9F98D503D9C05499DC3BABD683914` |

## 1. Identical backend judgments with different public decisions

The [first control](specialize.rs#L239) takes the registered `unit_beta` and reifies its contextual family as an ordinary function. The backend equation and its predicate transport are literally identical under both presentations. With Universe and the three Unit rules, CRP accepts only the contextual presentation. With Functions added, it accepts both and returns identical proof bodies. This also holds for the two stages of both [call orders](branches.md).

The reason is visible in `experiments/pen-contextual-rules/src`. The methods `Schema::support` and `reify_family` in `syntax.rs` track the public syntax. In `main.rs` lines 350–379 the world checks that syntax before executing a request. Retaining the backend judgment alone loses this distinction even without any normalization.

## 2. A missing rule can disappear from the composite map

The [Functions test](specialize.rs#L393) uses the registered equation $(\lambda v.K(v))\,z=K(z)$. Instantiate the domain and result with Unit $U$ and leave $L:[U]U$ and $z:U$ open. Write $R(v)=E\,(\lambda u.U)\,\star\,v$. The early world here grants Universe, Functions, Unit formation and introduction. Each row passes ordinary stock equation and dependent transport checks. Public decisions apply to both the submitted equation and its transport.

| Body $K(v)$ | Early CRP | All six rules | First checked map compared with row 1 |
|---|---|---|---|
| $L(v)$ | Accepted | Accepted | Same |
| $L(R(v))$ | Unit elimination missing | Outside Unit equation profile | Different |
| $L((\lambda w.v)\,R(v))$ | Unit elimination missing | Outside Unit equation profile | Same |
| $L(\mathrm{fst}(v,\star))$ | Sums missing | Accepted | Same |

The last two rows illustrate erasure during normalization of a single map. Adding Sums alone suffices for the projection. For the two terms containing $E$, lines 187–203 and 233–249 of `main.rs` route any equation mentioning Unit elimination to a check for an outer Unit redex. The outer function application fails that test even with all permissions.

Now substitute $L:=\lambda u.\star$. All four checked composites agree, including the maps lifted over $D:U\to\mathcal U_0$ and $d:D(\mathrm{left})$. The literal substitution into each public request still produces the decisions in its row. Executing the common request built from the composed map succeeds in the early world, with the same fresh equation and transport record each time. Thus the first two histories alone preclude a function of that common data deciding whether both original stages were publicly executable.

As a control, setting $L$ to identity keeps rows 1 and 2 distinct. Crossing their results or reusing fixed $d$ for the other target fails. These bodies and observations are supplied test inputs. The original registered Functions request leaves $K$ open.

## 3. Unit receipts and the designated method

The [two public chains](specialize.rs#L261) use the wrapped motives from [the order test](branches.md). Each has two authenticated steps with matching intermediate predicates. Sending $P$ to constant Unit gives identical composed maps and freshly issued UPA equations and transports at each stage. The raw substituted old conclusions and transports fail the exact UPA checks. A single direct step to $m$ also fails. The normalized type of the old transported claim agrees with the new one. The [lifting check](specialize.rs#L114) compares the normalized observations for sequential and composed maps. Ordinary stock checking cannot reuse $d$ across a Unit computation, so the driver also checks the actual authenticated transports.

This difference between literal and checked images comes from `crates/pen-semantic-audit/src/substitution_metatheory.rs` lines 248–297 and 430 onward. Composition verifies the substituted images anew. In `experiments/pen-unit-audit/src/proof.rs` lines 259–292 and 377 onward, UPA requires the exact authenticated instance and its exact transport. Supplying raw images with the corrected conclusion changes only the receipt's `images` field. Supplying the normalized images gives identical complete receipts.

The [four wrapped cases](specialize.rs#L572) choose each motive independently from $P^\circ=\lambda u.P(u)$ and $K_\star=\lambda u.P(\star)$. For opaque $P$ and $m:P(\star)$ the six pairwise comparisons of

$$
E\,Q_2\,(E\,Q_1\,m\,\star)\,\star
$$

all fail stock equality. Every chain takes two UPA steps to the same $m$. With $P:=\lambda u.A$ for arbitrary small $A$ and free $m:A$, the four normalized chains have identical full receipts and transports. Write $T(a)=E\,(\lambda u.A)\,a\,\star$. Assigning the old method to $T(m)$ instead produces $T^3(m)\to T^2(m)\to T(m)$. The designated two steps stop at the assigned method. It remains stock-distinct from $m$, and one further authenticated step reaches $m$. Even the full receipt for the second step now coincides with the original first receipt. A client checking the designated discharge needs the stopping condition or the assigned target to distinguish these uses.

## 4. Direct UPA also admits the bare family

The [nine cases](specialize.rs#L555) independently choose $Q_1,Q_2$ from $P,P^\circ,K_\star$. At the opaque family the checked substitutions retain all three normalized motives. All nine starts have type $P(\star)$. All 36 pairwise stock equality checks fail. Each start has two authenticated steps to $m$.

* **Direct UPA.** Sending $P$ to the constant family with arbitrary value $A$ makes all nine chains agree after checked composition. Reissuing from normalized images gives identical complete receipts and transports for the two steps. The same agreement holds with the pending method $T(m)$.
* **Literal substitution.** At the inner step the original conclusion remains exact in the three cases with $Q_1=P$. At the outer step only $Q_1=Q_2=P$ survives. The other cases leave a beta redex in the motive or in the supplied base. The driver checks both choices of assigned method.
* **Contextual CRP.** The usual compiler inserts a lambda. Applying the corresponding public schemas reproduces both original UPA transports exactly in the four wrapped cases above. In the other five it wraps at least one bare $P$, changing the exact instance at opaque $P$. The nine cases count direct UPA inputs in this specified family. They do not count distinct GF2 responses.

These observations constrain any proposed policy that promises to replay earlier public decisions. The pinned checker does not itself impose that historical obligation at GF2.
