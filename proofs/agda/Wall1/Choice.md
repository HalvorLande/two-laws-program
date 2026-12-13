# Does the choice of projection have to survive?

**Only if that choice was promised and still makes a difference to a licensed observation.** The founding record binds a generic Unit operation and its computation. The two projections can be supplied as different substitutions into that operation. We found no registered pair of histories that retains the same complete public record while owing different answers to the same request.

Once we deliberately commit to one projection before the next argument arrives, the picture changes. A single open query forces the distinction to be recoverable. A retained substitution suffices. Removing it may still leave the same information in a linked equation. Turning this choice into an ordinary variable of a shared evaluator is a further step with a measurable consequence. The generic program then has behavior outside the two globally fixed alternatives.

This follows [the dependent-input test](Suffix.md#next-priority). Write $U$ for the Unit owner, $*$ for its point, $a:U$ for an earlier input and $v:U$ for an argument supplied later. The programs are

$$
 S_a(v)=a,\qquad I(v)=v .
$$

In particular, these are **not** two generic solutions through the same arbitrary seed $a$. At $v=*$ the second returns $*$. Even where $a=*$, agreement on one specialized computation cannot replace the registered section over all its parameters.

## 1. Audit the commitment before searching for a missing type

### The source and the saved world

[The structural audit](../../../verification/paper1_two_regimes/choice-source.mjs#L31) reads the archived founding source separately from the existing byte check. It finds exactly one Use family and one Compute family. Both have the earlier context $(P,b:P(*))$. Use asks for a section $f$ and Compute links to **that** Use port through the identity context map, with endpoints $f(*)$ and $b$. The support positions $[0,1]$ refer to $P,b$. They do not choose between $S$ and $I$. The source declares no new history event. The same structural check accepts the two family records in reversed order and rejects thirteen altered inventories, including coordinated replacement of both references to the port. The structural check verifies the archived schema. It does not certify the kernel proof of the equation.

The registered signature, a client's instance and a promise to replay that instance are three distinct records. The native saved world contains its authority identity, publications and grants. A read-only use produces evidence without adding a publication. A retained instance can include the typed images and the precise expected judgment. If such an instance is already available, ignoring its data can manufacture an apparent collision.

### A receiver after the issuer exits

[The four-process probe](../../../verification/paper1_two_regimes/companion/choice.rs#L148) fixes two additional client records before any late assignment. The native public names for the use and computation are the same. In the earlier context $(P,b,a,t,K)$, $t:U$ is a formal later argument and $K(z):P(*)$ is a contextual premise. The saved substitutions for the three inputs of the use are

$$
 [P,b,a]\qquad\text{and}\qquad[P,b,t].
$$

The wire records **both test cases**, so the test compares two possible client commitments. It does not ask the receiver to infer which of two files was intended. For each case the receiver determines the program from the stored third image and checks the full typed substitution. There is no additional flag selecting a program. This is a two-template protocol with a fixed verifier. The commitments are test inputs outside the original CRP world.

A separate process supplies five assignments for $(a,t)$, namely $(a,v),(a,u),(a,a),(a,*),(*,*)$, with $u,v$ fresh. A third process reopens the state and evaluates each client. A fourth independently reconstructs the original assignments and compares direct evidence. All 30 staged substitution triangles for use, computation and transport pass. Thirty further typed images check the constant-motive case.

Let $z$ be the selected input. [The comparison](../../../verification/paper1_two_regimes/companion/choice.rs#L417) gives the following result.

| Surviving data | Can it distinguish the two choices? |
|---|---|
| Saved world and public rule names | No. Both clients leave exactly the same world. |
| Earlier typed substitution with its formal binder fixed | Yes. Its third image selects the projection before $v$ arrives. |
| Open use $r(P,b,z):P(z)$ | Yes on the three assignments with distinct images. |
| Only the computation $r(P,b,*)=b$ and its transport | No. They agree on all five assignments. The scrutinee is absent. |
| Computation through the seed $K(z)$ with fixed scrutinee in the use | Yes on those same three assignments, including the transport evidence. |
| Constant Unit motive with $z$ as seed | Yes. The computed right side is exactly $z:U$, even though both answer types coincide. |

The point equation thus has different information depending on **where** the choice enters the old operation. Dropping only a field called “choice” does not establish that the information is gone. The two equal assignments also show why a specialized instance is a poor substitute for an open template. If the promise extends to future arguments, equality today cannot justify losing the template.

[Controls](../../../verification/paper1_two_regimes/companion/choice.rs#L346) reject mismatched equation sides, crossed transports, exchanged port names and a well-typed map claiming the wrong client image. Exchanging $a,t$ in the entire earlier test context is nevertheless a typed isomorphism, and applying it twice gives the identity. This matters for presentation invariance. An exchange of two undifferentiated Unit variables may equate the two descriptions. An exchange that changes **which variable must already be available** changes the timing contract.

[One further probe](../../../verification/paper1_two_regimes/companion/choice.rs#L290) uses a common contextual parameter $F(t):U$ in $r(P,b,F(v))$. Both projection images pass the backend substitution and beta checks, including use types and exact computation and transport images. Reifying $F$ as an object function produces the same backend judgment. The public gate denies that presentation before Functions and permits it after the grant. A hypothetical parameter supplies a legal way to pose these calls. It does not give a closed public type of all possible $F$.

## 2. What is invariant, and what must be retained?

### The earlier prefix

Fix a projection $p:X\to A$ forgetting what arrives later. For a result $t:X\to Z$ at a fixed target, say it is available earlier when $t=k p$ for some allowed $k$. If $p$ has a section $s$, [Prefix](ChoiceCover.agda#L148) proves an exact test.

$$
 t\text{ factors through }p
 \quad\Longleftrightarrow\quad
 \forall u,v:Y\to X,\quad pu=pv\Longrightarrow tu=tv .
$$

The reverse implication compares $sp$ with $1_X$ and takes $k=ts$. For Unit, inserting the constructor provides a section. The test survives commuting changes of both contexts with an inverse. It uses no variable position or name. Two trials over the same earlier data with different later results refute factorization. An earlier prefix has to be part of the public contract for this invariant to carry authority.

### One fresh observation

[ChoiceSyntax](ChoiceSyntax.agda#L40) uses the direct Unit grammar of [PointSyntax](PointSyntax.agda#L79) with variables, constructor and nested constant-motive eliminations modulo constructor beta. A template is either $S_a$ with an arbitrary earlier expression $a$, or $I$. Under this comparison the complete behavioral record is

$$
 \operatorname{key}(S_a)=\mathrm{stored}(\mathrm{nf}(a)),\qquad
 \operatorname{key}(I)=\mathrm{later}.
$$

[The proof](ChoiceSyntax.agda#L113) identifies four facts.

* Agreement on a single fresh variable is equivalent to equality of keys and to agreement on all subsequent substitutions and inputs.
* Every correct receiver, even with an arbitrary external record format, allows recovery of the key. Ask once with a fresh variable. Following the seed of the answer identifies the branch on correct replies. In the stored branch substitute $*$ and normalize to recover the earlier expression.
* Saving that key suffices. Substitution may create new beta redexes, so normalize again after specializing.
* When $a$ is already known, [exactly two external cases suffice](ChoiceSyntax.agda#L180). With a restricted class of requests the branch can disappear precisely when the old input and the new argument agree on every admissible assignment. This holds for entirely closed Unit trials in the fragment.

Minimality is by recoverable information. The receiver need not have a separate Boolean field. The syntactic reader proves a theorem for the specified quotient. Raw seed position is not a proposed descriptor for arbitrary presentations.

[Literal replay](ChoiceSyntax.agda#L243) requires a different standard. A redundant redex in the stored input leaves all beta observations unchanged and changes the literal linked packet. The raw production translation proves that a template with the future variable still formal specializes to the exact packet, and the exact template recovers the literal program. Preserving only the normalized behavior need not meet an obligation to reproduce a particular record.

Finally, [no single evaluator in the direct grammar](ChoiceSyntax.agda#L222) can implement both branches with a tuple of previously available Unit inputs. Substituting earlier terms never changes whether the seed leaf of an open answer is the future variable. The external dispatch proof and this obstruction have different allowed inputs.


## 3. A shared evaluator changes which open programs exist

The preceding grammar result has a syntax-independent counterpart. Work over a fixed public base, with the allowed contexts, substitutions and response equality of [Handoff](Handoff.md#4-when-is-a-public-object-forced). A template $p$ includes a parameter context $A_p$ and an answer with the future variable still open. Write $p\preceq q$ when a single allowed preparation $A_p\to A_q$ specializes $q$ to $p$. Substitution gives transitivity.

**Cover theorem.** Suppose the permitted responses are exactly the specializations of a menu $(p_i)$. A shared evaluator within this scope can cover the menu by preparation if and only if one of the original templates covers all of them.

Indeed the evaluator $e$, considered with its own parameter still generic, belongs to the scope. Choose $j$ with $e\preceq p_j$. From $p_i\preceq e$ obtain $p_i\preceq p_j$ for every $i$. Conversely use the dominant template. [The general proof](ChoiceCover.agda#L48) allows overlapping templates, arbitrary index sets and nonunique preparations. For a finite menu, take the maximal classes up to mutual specialization. Each is necessary up to equivalence in any covering menu drawn from the same scope. Together they suffice, since every class lies below a maximal one. This identifies the number of distinct templates needed for coverage, with eligibility as small types still to be checked.

[For two programs](ChoiceCover.agda#L91) the condition is comparability. A response independent of the future variable stays independent after every earlier preparation. A response returning that variable stays the same projection. If they can be separated at a fresh input, neither covers the other. A common evaluator accommodating both must therefore supply a genuinely new **open** program. This conclusion needs no uniqueness or size bound. If the language already includes a contextual parameter for general programs, its generic use is precisely the kind of response omitted by the two-template scope.

This is a limitation on an inference from alternative uses. Being allowed to request either of two programs separately does not itself license a generic program that varies between them. Conversely, once such variation is available, forbidding it in the comparison would undercount the existing language.

## 4. Two slots can run both programs, yet no permitted telescope represents them exactly

Here is a positive model of the extra operation and a separate obstruction to representing it. Use the [ordered model with dependent extension](Suffix.md#6-even-all-dependent-extensions-need-not-represent-functions). Its Unit carrier has order

$$
 o < \ell < m < \{\mathrm{red},\mathrm{blue}\} < t
$$

with the two colors incomparable. Only $o$ is a standard Unit input. The other elements are generalized inputs, with no claim of extra closed Unit constructors. The allowed small codes have thin membership, are closed under the specified raising operation, and have a greatest member below each ambient value. Contexts extend by these codes with the componentwise order and fibers that grow by inclusion.

### A common evaluator

Use the context $H=(a:U,s:F)$ with a constant two-element code $F=\{o,m\}$ ordered as off below on. **Both flag values are standard.** This is allowed in the larger model and is an extra resource relative to the pure Unit syntax. The [previous single-code obstruction](SuffixSize.agda#L310) still applies. A single code has at most six values, while the six constant actions and the identity require seven.

[ChoiceTelescope](ChoiceTelescope.agda#L133) gives the following evaluator on two slots.

| Preparation | Answer on $v$ |
|---|---|
| $(a,\mathrm{off})$ | $a$ |
| $(o,\mathrm{on})$ | $v$ |
| $(a,\mathrm{on})$ with $a\ne o$ | $t$ |

The first two rows deliver both projections. The last is **forced** for these preparations if every individual action must be one of the original seven. Monotonicity places its action above both the constant $a$ and the identity. For $a\ne o$, the identity fails at input $o$. A constant dominating the identity must give $t$ at input $t$. [Forced](ChoiceTelescope.agda#L151) checks the argument. The resulting evaluator is monotone and preserves standard inputs. At each fixed preparation it produces one of the seven original actions. With the preparation open it can specialize to both branches. That distinction explains why the cover theorem and this construction agree.

[The finite audit](../../../verification/paper1_two_regimes/choice.mjs) enumerates all 496 monotone endomaps of the six-stage order and assembles the admissible on-rows. A separate search assigns table cells along cover relations and agrees on the total.

| Additional distinct individual actions | Monotone evaluators with both required preparations |
|---:|---:|
| 0 | 1 |
| 1 | 81 |
| 2 | 809 |
| 3 | 1,390 |
| 4 | 1,061 |
| **Total** | **3,342** |

Of these, 100 commute with exchanging the two colors simultaneously on the stored input, later argument and result. The unique evaluator adding no individual action passes. This symmetry check concerns the displayed order and tag convention.

### Exact representation

The 12 preparations have seven different actions. Normalize every preparation for the constant $t$ to $(t,\mathrm{on})$, leaving the other six actions at their sole preparations. This [monotone idempotent](ChoiceTelescope.agda#L212) preserves every answer and identifies exactly the preparations with the same action. Direct enumeration finds one monotone standard-preserving representative assignment. A receiver can thus prepare, normalize and execute without needing a type that contains only normalized values.

Now let the response scope over $X$ consist of **all** reindexings of this evaluator by maps $X\to H$, with open pointwise equality. This includes its generic use. In the order of individual actions, the six constants have their original order. The identity lies above the bottom constant and below the top constant, incomparable with the four others.

[The seven-element order](ChoiceTelescope.agda#L285) is a valid frame in the ambient mathematics. The maps from preparations to actions and back compose to identity on actions and to normalization on preparations. Evaluation there represents exactly the declared responses, with a unique encoding up to pointwise equality and compatibility with prefix substitution. Even this object would not represent all semantic functions. The [red/blue exchange](ChoiceTelescope.agda#L345) is a valid Unit program in the model that belongs to none of its seven actions.

**No permitted finite telescope represents this scope.** There are two parts to the proof.

1. [Any representative must realize this order](ChoiceTelescope.agda#L235). A proposed telescope $T$ must encode the generic evaluator at $H$ by $f:H\to T$. Its own evaluator must come from a preparation $g:T\to H$. Uniqueness at $T$ gives $fg=1$. Uniqueness at $H$ gives $fn=f$ for the normalizer $n$. Label each element of $T$ by the action of its image under $g$. Send an action back by applying $f$ to its canonical preparation. These assignments are inverse and preserve the orders. Only the two generic contexts were needed. No assumption that each generalized element has a closed name enters the proof.
2. [ChoiceShape](ChoiceShape.agda#L137) rules out this order for every permitted last display, even over an arbitrary preorder. Every last fiber contains $o$ and $m$. For any record $y$ let $Zy,My$ replace its last coordinate by these two values. For a representative $I$ of the identity, $ZI$ represents either the identity or the bottom. In the [first case](ChoiceShape.agda#L188), $MI$ must be the top. Representatives of the three interior constants $\ell<m<\mathrm{red}$ then have equivalent bottom prefixes and strictly increasing last coordinates in $(o,m]$. In the [second case](ChoiceShape.agda#L222), $I$ has minimal prefix and last coordinate at most $m$. Replacing the last coordinate of each of those interior constants by $m$ must give the top, since that replacement is above $I$ and comparable to the constant. Their prefixes are therefore equivalent at the top and the three last coordinates must lie in $[o,m)$. Neither interval contains three distinct comparable values. The empty telescope is excluded separately.

This gives a concrete failure of the splitting condition in [Handoff](Handoff.md#the-criterion), with a working normalization and a genuine common evaluator. Larger records with redundancy, an external restriction to valid states, and a new type for the image are different permissions. The theorem concerns exact representation by an already admitted telescope. The flag, order and class of displays are semantic test choices. None is inferred from the founding acts.

## 5. Consequence for Wall 1

There is a genuine information obligation as soon as the public interface commits to replaying a selected open program. In the native test, retaining the assignment and the verifier meets it. If the assignment is erased while the promise remains binding, the fixed-target computation through the chosen seed is a concrete judgment that loses its specified right side, unless a surviving record already recovers the choice. The founding inventory supplies no independent obligation to erase that assignment or to deliver both programs through a single ordinary type.

The exact branch test, the scope of the generic evaluator, and eligibility of a normalized image are three separate questions. The last may demand a smaller capability than general function formation. Nothing in these tests supplies a proof of underivability for the complete native grammar, activates a new constructor, decides fixed-jet debt or produces an autonomous spine.

### Next priority

**Can a normalization already exercised by the public grammar force a missing type for its image?** Start with typed endomorphisms of actual pre-Functions parameter contexts. Require a witnessed public operation that preserves every registered use and linked equation, identifies interchangeable presentations in the adopted comparison and is stable under substitution. Test whether such an operation already factors as a projection to a shorter public context followed by a section.

First classify idempotent substitutions in the direct Unit grammar, including elimination redexes that vanish only after substitution. Then test the actual dependent $(P,b)$ and linked computation contexts. A theorem that every available normalization already splits would close this route at that boundary. A counterexample must still identify an existing client that needs **the image itself** and cannot use normalized representatives. The seven-action model supplies a control for detecting the difference.

[Follow-up investigation](Image.md) gives the splitting theorems and tests what an actual computation instance retains.

### Evidence and sources

[Reproduce the four Agda modules, census, structural audit and native probe](../../../verification/paper1_two_regimes/README.md#projection-choice). The Agda results are checked in their respective abstract scopes. The native tests establish specific replay and refusal facts. No general equivalence between the Rust checker and the direct grammar is assumed.

* [Paper 1](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L185) distinguishes the founding section from extra representation demands. In `../book/appendices/app_a_two_laws_formal_axioms.tex` see lines 53–81 and 98–113 for public records and presentation equivalence, 175–202 for deletion and 321–346 for typed premise maps and shared sections.
* In `../atomic-m1-integrated/docs/open_s0/` see `source_adequacy/source.json` lines 93–177 and 243–343, `first_transition_v1/result.md` lines 28–37 and 51–57, and `pen_replacement_sharing/RESULT.md` lines 9–17 for the original inventory, specializations and the expected consumer schema.
* In the same checkout see `experiments/pen-contextual-rules/src/main.rs` lines 31–41, 81–99 and 296–400 for the native rule names, permissions and saved state, and `experiments/pen-unit-audit/src/proof.rs` lines 259–290 and 377–433 for the instance receipt and its transport. The native experiment uses the published contextual rule names. The source audit checks the archived family and output identifiers separately.
