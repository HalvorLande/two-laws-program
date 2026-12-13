# How to recover events from one realized record

[Overview](README.md) · [Finite checks](verify_dependencies.py) · [Safe Cubical Agda](../../proofs/agda/RecordGeometry/README.md)

## Start with a question that can be asked without distances

Fix one finite history. A client asks which portions could be restored, with the original witnesses of their commitments, from a blank copy. Restoration does not undo an occurrence or erase a commitment. It is a separate task. The public data can be just a table of allowed portions, with no times, embedding, metric, propagation speeds or graph.

Let $E$ be the distinct tokens of the history and $\mathcal C$ the allowed subsets, called cuts. We test three additional assumptions.

1. The empty and entire records are restorable and some schedule reaches the whole record by single-token steps.
2. Two restorable portions of this one history can be combined. Their union is restorable.
3. What they have in common also suffices to restore their shared tokens. Their intersection is restorable.

These assumptions hold for finite acyclic programs whose installed operations have fixed, verifiable input receipts. They are stronger than the requirements of [Paper 0, §§4–5](../../papers/foundations_reality.tex). In particular a statement that two accepted reports never contradict each other does not confer an executable merge on every pair. If either $a$ or $b$ suffices for $c$, both $\{a,c\}$ and $\{b,c\}$ can work while $\{c\}$ fails. Retaining which particular receipt discharged the request can change that example. This is related to the treatment of configurations and disjunctive causes in [Winskel's introduction to event structures](https://www.cl.cam.ac.uk/~gw104/An_Introduction_to_Event_Structures.pdf).

### The operationally necessary order

Define $e\preceq f$ if every valid restoration containing $f$ contains $e$. This is reflexive and transitive by implication. The single-token schedule separates any two distinct tokens at some prefix, giving antisymmetry. The least restorable record of an occurrence is

$$
 P_f=\bigcap\{C\in\mathcal C:f\in C\}=\{e:e\preceq f\}.
$$

It is a cut by finite intersection. Every cut is a union of these $P_f$, and every downward-closed set is such a union. Thus the original table is precisely the set of order ideals of this dependency order.

Even if the clients lose all token names and retain just inclusion between restorable portions, the $P_f$ can be recovered. They are exactly the nonempty cuts that cannot be written as the union of two strictly smaller cuts. A union covering $f$ must already cover all of $P_f$ in one summand. In the other direction every nonempty cut is the union of the principal cuts of its maximal tokens. If there is more than one maximal token, split this finite list. The **join-irreducibles** therefore reproduce the event order by inclusion. This is the finite order-ideal construction underlying [Birkhoff's representation theorem](https://www-math.mit.edu/~rstan/pubs/pubfiles/14.pdf). Naming those tokens as physical events is an additional claim.

If a later extension only appends tokens and never changes the supports of old ones, each old $P_f$ survives unchanged. A replacement rule that admits new proofs of old receipts without preserving their witnesses could change the recovered past.

### An intrinsic cost of comparison

Assume a separate restorative client and positive additive replay burdens $w_e$ that depend only on the protected receipt. Write $w(S)=\sum_{e\in S}w_e$. Given two cuts, the cheapest way to extend each to a common cut costs

$$
 d(C,D)=\min_{Z\supseteq C,D}\bigl[w(Z\setminus C)+w(Z\setminus D)\bigr]
       =w(C\mathbin{\triangle}D).
$$

Indeed $C\cup D$ attains the lower bound and can be restored by adding missing tokens in dependency order. This is a metric by the pointwise triangle inequality for binary membership. The directed cost $w(D\setminus C)$ vanishes exactly when $D\subseteq C$. Restrict both costs to the recovered $P_f$. We have a measure of reconciliation effort and an order, both invariant under relabelling that transports the weights. This metric is neither a Lorentzian interval nor a proof that energy equals distance. General path-dependent burdens need not have this formula.

With two independently extendible chains, cuts are pairs of prefix lengths $(a,b)$ with componentwise order. Writing $t=a+b,x=a-b$ makes the order exactly $\Delta t\ge|\Delta x|$. This tempting 1+1 example describes versions of two records. The original events are only the two chains, recovered on the axes.

## A robust obstruction to identifying all cuts with spacetime events

Any family closed under union satisfies **interpolation**. If $A,B$ are both below $C,D$ in inclusion, then $A\cup B$ lies above both lower and below both upper records. Intersection closure is unnecessary for this step.

Take four points in 2+1 Minkowski spacetime, padding extra spatial coordinates with zeros in higher dimensions,

$$
 E_\pm=(0,\pm3,0),\qquad F_\pm=(5,0,\pm3).
$$

All four cross gaps are strictly timelike since $5^2>3^2+3^2$. Any event after both $E$ points has time at least 3, since some source is at least three spatial units away. Being before both $F$ points requires time at most 2. Thus no intermediate event exists even in the full spacetime. A map from cuts preserving inclusion into the weak future and reflecting strict future into inclusion cannot hit these four points. The [Agda proof](../../proofs/agda/RecordGeometry/Interpolation.agda) checks the integer instance, including exclusion of every integer intermediate point. The argument here includes real points.

**Stability.** Let $g(p,q)=t_q-t_p-\|\mathbf x_q-\mathbf x_p\|$. Allow each target to be missed by at most $\delta$ in absolute time error plus Euclidean spatial error. Require inclusion to imply $g\ge-\epsilon$ and $g>\epsilon$ to imply inclusion. If

$$
 5-\sqrt{18}>2\delta+\epsilon,\qquad 5+2(\delta+\epsilon)<6,
$$

all four inclusions are still necessary, yet their interpolator would require time at least $3-\delta-\epsilon$ and at most $2+\delta+\epsilon$. The choice $\delta=1/10,\epsilon=1/4$ satisfies both. Rescaling the example gives the same relative tolerance in an arbitrarily small flat patch. This excludes a dense, increasingly accurate identification **with the stated two-sided comparison guarantees**. It does not exclude assigning positions to a selected subfamily of cuts or retaining only one direction of implication.

## Can actualization generate the missing pattern?

Take two independent raw binary questions $X,Y$. Supply one gate type, a programmable binary operation. Offer all truth tables on every available pair. The client has free answer reversal and constants. It gains one capability for a new callable Boolean function up to complement. Immediate arbitrary computation by the client is excluded. All other access is via installed, protected gates. A proper component that already supplies a new service defeats a bundle's primeness. Only singleton additions are needed. Functions are compared over all valuations, and eligible ties remain unresolved. Direct verification from two public input ports is local in the sense of the experiment.

There are five fresh classes. Four single out one input row and one is parity. For the same gain prefer lower replay depth, with any positive depth budget admitting one gate. Take the following two burden conventions.

* **Replay from raw inputs.** Every missing class has a depth-one implementation. Any offer using an earlier gate has greater depth and loses to the direct construction of the same function. If at least two further services are integrated, every eligible history has two independent uses of the same two sources. The resulting four events violate interpolation. Their full cut lattice still satisfies it. The union $P_X\cup P_Y$ is a record that can be restored, without being an actual intermediate act. Appending further gates with fixed earlier uses cannot fill that historical gap.
* **Previously computed values available.** Every binary addition costs one step. An AND service can read $X,Y$ or $X,X\oplus Y$ once parity exists. Both final function sets are the same. With direct reads the four events fail interpolation. With the second implementation the parity event mediates and the four events interpolate. The two histories are distinguished by the recorded uses. A truth-function-only public signature loses that distinction.

There is even a cost-independent constraint in this grammar. After AND, neither AND and $X$ nor AND and $Y$ determine OR. For example fixing $X=0$ leaves AND fixed while OR varies. The converse follows by fixing an input to 1. Thus these two additions must each directly consult both raw ports when they are the first two services. Their selection is not compulsory.

[The script](verify_dependencies.py) enumerates reachable named wirings and possible schedules, with complements identified. It reconstructs events by the lower covers of the abstract cut lattice and compares them against the recorded ancestry. At saturation all 120 raw-replay schedules produce one named wiring. In the cached case 731 of 1,231 named wirings fail interpolation. These counts are checks, not physical probabilities. The script also checks all partial orders on at most five tokens labelled by a fixed linear extension, including 357 on five tokens.

**The crucial control.** Four isolated points in 1+1 dimensions can have the same order pattern. For example $(0,\pm1)$ and $(3,\pm1)$ omit their common intermediate point $(1,0)$. Thus failure on a sparse sample cannot establish two spatial dimensions. The full-space exclusion for cuts and the finite occurrence example make different claims. [The next test](pasts.md) uses whole families of source pasts and does not depend on detecting absent intermediate points.
