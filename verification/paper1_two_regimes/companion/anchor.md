# Which earlier choice does a transport goal identify?

A **trusted complete transport goal** already determines the original equation schema at the context in which the goal was formed. If both the equation and its goal arrive in the same untrusted submission, checking their agreement establishes a link inside that submission. Identifying a particular earlier submission requires independent evidence.

## Recovering the equation

The contextual rule interpreter CRP-1 sends $E=(\Gamma,l,r,T)$ to the typing judgment

\[
  \Gamma,\ Q:[T]\mathcal U_0,\ d:Q(l)\ \vdash\ d:Q(r).
\]

Remove the last two declarations to recover $\Gamma$. Read $T$ from the parameter of $Q$, $l$ from the type of $d$, and $r$ from the conclusion. The [raw schema model](../../../proofs/agda/Wall1/TransportAnchor.agda#L73) proves that this is a left inverse. A complete check must also compare the regenerated goal. Changing the evidence term to the point leaves the extracted equation unchanged and fails the literal check (`still-extracts` and `rejected`).

If a trusted record must recognize the exact earlier equation, it must separate different equations in the admitted family. Otherwise the honest offer for either member of a collision passes for both, even with additional untrusted evidence. [Lower.necessary](../../../proofs/agda/Wall1/TransportAnchor.agda#L114) proves this for arbitrary acceptance relations. Keeping a trusted copy of the goal suffices for the linkage check (`issued` and `linked`). Typing and proof reconstruction remain separate requirements.

For the constant-Unit family $R(t,\star)=t$ with $t=p[z:=\star]$, compare this with [semantic verification](../../../proofs/agda/Wall1/ContextualReceipt.agda). A complete raw goal recovers $t$ and therefore $K(p)=\operatorname{nf}(t)$. The following tests in [After](../../../proofs/agda/Wall1/TransportAnchor.agda#L125) concern the **same erasure** in each column.

| Sources | Raw goals coincide | Keys $K$ coincide |
|---|---|---|
| $\star$ and $z$ | Yes | Yes |
| $p$ and $R(p,\star)$ for every $p$ | No | Yes |
| $\star$ and $S(\star,\star)$ | No | No |

The first row shows the importance of timing. A trusted goal formed after erasure cannot recover a distinction already erased. The second shows why $K$ suffices for the remaining semantic answers yet fails the literal comparison. The third gives two individually matching equation/goal pairs. Crossing only one field fails in each direction. A checker given the same trusted state in both histories cannot enforce historical linkage of the complete pairs.

## Where the rule gets its evidence

Paths below refer to the companion checkout. The core sources use commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. The [contextual](functional.ps1) and [sharing](downstream.ps1) runners pin the additional experimental sources by hash.

| Stage | What is fixed independently of the proposed answer |
|---|---|
| Registered Use and Compute | `crates/pen-demand/src/gsc/compiler.rs` lines 148–168 and 189–230 build the method endpoint and reference the same Use port. `crates/pen-law/src/history.rs` lines 1703–1722 and 1744–1781 check registered sources and port identity. This binds the rule to its source. The method remains a parameter. |
| BR-1 | `crates/pen-beta-transport/src/lib.rs` lines 41–71 and 91–116 reconstruct the registered origin and replay the receipt. `src/exact.rs` in that crate, lines 80–94, fixes the registered transport goal. This opt-in replay covers the original rule. |
| UPA-1 | `experiments/pen-unit-audit/src/proof.rs` lines 241–289 and 339–379 check the packet, typed images and resulting exact equation. Once reconstructed, the private instance fixes its transport goal. The caller provides the instance images. |
| CRP-1 | `experiments/pen-contextual-rules/src/syntax.rs` lines 364–377 construct the displayed goal. `src/main.rs` in the same experiment, lines 252–285, compares it literally before checking the converted target. Lines 371–392 show that the saved world retains publications and grants across calls. It contains no field for the last supplied method. |
| RCS-1 | `experiments/pen-replacement-sharing/src/main.rs` lines 173–228 check references against exact expected schemas. The program constructor supplies the step and the expected schema together. See the [native downstream replay](downstream.md). |

The registered computation imposes a real local link. The readback argument gives no obligation to protect a later choice of method once both the original instance and its goal are gone. It also gives no reason to accept one answer with every input still an independent placeholder. [The contextual compiler](../../../proofs/agda/LawV2/ContextualInternalizationAndCensus.agda#L138) takes the required polarity, genericity and absence of representation as inputs.

The model uses unbounded indices and compares the fields of the raw schema. It does not verify the Rust implementation or decide whether an arbitrary schema is well typed. Recheck the proof from this repository's root with Agda 2.8.0.

~~~powershell
agda --no-libraries --safe --without-K --ignore-interfaces -i proofs/agda proofs/agda/Wall1/TransportAnchor.agda
~~~
