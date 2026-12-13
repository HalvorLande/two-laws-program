# Can an open commitment expose an old symmetry?

**Yes in a concrete bounded model.** Keep two old operations available. Offer every reversible command on the four states of an archived example, charge them equally and count the Boolean readings they make executable. The existing [TwoRegimes](TwoRegimes.agda) rule admits eight of the 24 commands. **Every winner immediately singles out one point in each old two-point fiber.** No bonus for marking, moving, swapping or producing a path enters selection. The literal swap from the archive loses.

Two limits determine what this means for [Wall 1](../../../wall_1_progress.md).

* Preserving the old **action** suffices. A one-bit ordinary receipt works as well as a univalent path for the specified later call. An archive that identifies the two actions and has no other correlated information cannot recover the call.
* The selector can force a distinction in a given field of offers. It does not generate that field or decide what is committed. One unrelated productive offer defeats the universal result. If new commands must preserve the old symmetry individually, the mark cannot appear by this mechanism.

This is a follow-up to [Origin](Origin.md#next-priority). The positive example uses an external four-state client and an explicitly supplied open cone. It is separate from the three-act founding run.

## 1. Same permission, same input, same later test

The sibling archive `../atomic-m1-integrated/docs/open_s0/route_descent_v22/` contains two accepted EQ21 certificates $p,q$ at identical endpoints. Their finite invariants differ. The declared route client can hold opaque handles. The **chosen action** in the experiment is additional data. An equality certificate by itself says nothing about how to read a hidden bit. See `candidate.md` lines 29–89 and `result.md` lines 11–35.

Use the archived hidden-bit models. Write the state as $(v,b)$, the earlier reading as $r(v,b)=v$, the two actions as $p(v,b)=(v,b)$ and $q(v,b)=(v,1-b)$. Fix the input $(1,1)$ before varying any receipt. The later observation is always swap followed by the same reader.

| Handle | Output state | Old reading | Later reading |
|---|---|---|---|
| $p$ | $(1,1)$ | 1 | 1 |
| $q$ | $(1,0)$ | 1 | 0 |

The [archive check](../../../verification/paper1_two_regimes/retain-archive.mjs) pins both JSON files, reconstructs the two accepted elementary invariant claims and three rejected controls, and verifies both models. The operations before extension are identity and hidden flip. The richer model adds swap. Closing the reader under all allowed finite continuations changes the payload partition from two classes to four. These are two registered experimental contracts. The archive does **not** record the later contract being selected from the earlier one. The [B3 inventory](../../../verification/paper1_two_regimes/choice-source.mjs) independently licenses the linked Unit use and computation. It contains no such pair of route permissions.

### What precisely has to survive?

Let $s:I\to C$ include **all** surviving data correlated with which earlier request was made. Let $a(i,t)$ be its required answer for a later independent query $t$. A decoder $d$ must satisfy $d(s(i),t)=a(i,t)$. Consequently

$$
  s(i)=s(j)\quad\Longrightarrow\quad\forall t,\ a(i,t)=a(j,t).
$$

[RetainSeal](RetainSeal.agda) proves necessity, sufficiency with supplied representatives for the used code classes, and impossibility of repairing a collision by further processing of the record and query alone. If an issuer can still provide a reference correlated with the operation, count that reference in $C$.

* `Archived.Lost.impossible` rules out every exact decoder from the coarse result. A decoder that guesses which witness was present cannot meet both equations.
* `Archived.Full.paid` and `Archived.Bit.paid` recover the same later observation. `Archived.least` extracts the parity bit from any correct encoding. The bit names the action at fixed endpoints. To store an arbitrary payload for all the later tests requires all four distinguishable states.
* The archive diagnostic also checks 62 oriented words through length four. Endpoints and parity give eight action codes. Many histories can have the same code.

A critical distinction from `../atomic-m1-integrated/docs/open_s0/sealed_extension_v23/result.md` lines 17–46 applies. Let $S$ be established identity and $E_0$ current observational agreement. A lawful same-owner extension can produce $S\subseteq E_1\subseteq E_0$. A distinction inside $E_0$ is possible only if the states were never made equal in $S$. `Collision.no-extension` proves the inconsistent case. If only the receipt was lost, the original states might still differ while the individual old call remains unrecoverable.

### What univalence contributes

[RetainPaths](RetainPaths.agda) isolates the hidden fiber at the same input. The old read is constant there. The later test asks if the resulting bit is true.

| Surviving representation | Can replay the test? | Proof |
|---|---|---|
| Old result alone | No | `no-coarse` |
| Ordinary two-element set of action codes | Yes | `by-code` |
| Identity and flip as univalent loops at Bool | Yes, by transport | `by-path`, `moving`, `distinct` |
| Set truncation of the **space of path witnesses** | Yes, for every later bit | `delayed`, `survive` |
| Only the induced loops in the **set-truncated base** | No | `Flat.impossible`, `no-base-replay` |

A set of operations can retain distinct elements. A set as a base cannot retain distinct parallel paths. A destructive quotient at one seal imposes neither global UIP nor permanent sterility of all future objects. [SetBarrier](SetBarrier.agda) has particular closure hypotheses. The failure here concerns recovery on the same record.

There is also a constraint on symmetry breaking itself. `fixed-impossible` proves the old flip has no lift preserving a chosen true point. `changes-mark` lifts it to the opposite marking. `Scalar.invisible` shows that a global Boolean reader natural over a dependent family cannot distinguish a loop acting on its argument. A later comparison therefore needs a fixed reference, an action on the output, or a change of interface. One cannot insist that the flip remain a symmetry fixing *all* the enriched data and also observe it moving the mark.

This gives operational content to [Paper 0's warning about flat identity](../../../papers/foundations_reality.tex#L303). It does not establish univalence as the sole possible implementation. [Paper 1's depth-two result](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L147) concerns binary naturality and higher structural fillers over a fixed boundary in a particular calculus. It does not choose the exported operations or license the later test. See also [the sealing audit](Sealing.md#1-the-distinction-in-the-sources) for the division between constitutive constraints and actual integration.

## 2. What the existing open rule can force

### First control, leave the old example unchanged

[RetainOpen](RetainOpen.agda) uses the actual `ReturnToOpen.Low` cone, costs and gains. Each eligible $b$ makes precisely its corresponding new service available. A probe $j$ assigns a service to each old position. The selected service breaks the old flip exactly when $j(0)\ne j(1)$. A constant probe leaves both positions alike with the very same winning proposals. `paired` proves both readings. `no-selector` rules out a deterministic equivariant choice of one bit from fixed symmetric data. Increasing the burden recovers the original halt.

The [finite check](../../../verification/paper1_two_regimes/retain.mjs) also inspects the current generator and receipt across all 20 registered profiles. The 44 declaration schemas have no field binding a new command or mark to this old fiber. A finite table of width two offers positions. It does not name a point in a previously sealed pair. The optional `motion` observation in [model.mjs](../../../verification/paper1_two_regimes/model.mjs) is existential and already uses supplied univalence. Nothing in the original census connects that diagnostic to V22.

### Positive experiment, supply a field of commands without a preferred winner

[RetainFour](RetainFour.agda) supplies a **new** cone to the existing `TwoRegimes.Select` on the checked clear inherited ledger of `ReturnToOpen.Next`. That ledger is a model of a paid stage. No historical transition from B3 to V22 is assumed.

1. Keep the old visible reader and the hidden flip. Supply **every** permutation $g$ of the four states as an atomic, admissible command. A transaction introduces one command. All have unit burden and any positive gain clears the bar.
2. A test is an executable Boolean reading of the input, implemented by a finite word in the available commands followed by the visible reader. Only six truth tables are possible for permutations since exactly two states read true. Count each table once. Before the offer only the original visible reading is available.
3. Apply the unchanged rule for primeness and strict Pareto dominance. The selector receives no distinguished input, desired command, route pair, path, chosen point, or reward for a split. It does have access to a carrier with four distinct states, and the action grammar may use the hidden coordinate.
4. Only after selection, ask whether $r(g(v,0))$ and $r(g(v,1))$ differ. This checks the new command itself. Separately check whether some word implements the exact archived swap-read observation.

**Proof for all eligible commands.** The cycle $00\mapsto01\mapsto10\mapsto00$ fixing $11$ implements all six tests. `program` and `works` give the words. It appears as an existence witness after defining the cone. Any eligible rival unable to implement the hidden reading would be strictly dominated at equal cost (`cannot-miss`). If its immediate output respected both old fibers, induction on words would make that reading impossible (`closed` and `breaks`). A bijection preserving the reading on either two-point fiber sends it onto an entire target fiber. Its complement must fill the other fiber. Thus **every eligible command separates both pairs immediately** (`immediate`).

This identifies a point without choosing an old hidden label in the ranking. For each old visible address $v$, define $m_g(v)$ by

$$
  r(g(v,m_g(v)))=1.
$$

`Selected.hit` and `unique` give existence and uniqueness. The polarity 1 is a fixed output convention. Reversing it exchanges the chosen point. `natural` transports the point under a simultaneous change of coordinates and command. `at-archive` distinguishes the two original operations at the original input. `Selected.separated` applies the [OriginSites](OriginSites.agda) criterion on each old fiber with the old identity and flip retained. Its operation space is the maximal compatible policy. The conditional path result still needs natural dependent replay or realization as transport.

**Selective integration has to preserve which command was added.** `best` and `tied` exhibit two eligible commands with all six tests available. They mark opposite points in each old fiber. `no-profile` rules out recovering the particular marks from the profile of available tests alone. This is a second retention issue, now at the new seal. `commuting` also proves that no eligible command in the unrestricted cone commutes with the old flip. The proposal can transform with its presentation. A global endomorphism required to commute with every old change is a more restrictive contract.

### Sensitivity checks

The [enumeration](../../../verification/paper1_two_regimes/retain.mjs) imports the existing `sieve` and computes test closure before scoring. “Exposes” means that some new reading distinguishes the two fixed archived outputs. “Exact” means the specific swap-read truth table is available. All entries count concrete commands before identifying aliases.

| Open field | Offers | Eligible | Exposes | Exact |
|---|---:|---:|---:|---:|
| All permutations at equal cost | 24 | 8 | 8 | 8 |
| Same, count reading orbits under old private recodings | 24 | 16 | 16 | 12 |
| Cost by number of moved states, scale 4 | 24 | 12 | 12 | 10 |
| All deterministic tables at equal cost | 256 | 40 | 40 | 24 |
| Only permutations compatible with earlier coarse state equality | 8 | 4 | 0 | 0 |
| Only maps compatible with that equality | 64 | 48 | 0 | 0 |
| Only permutations commuting with the old flip | 8 | 4 | 0 | 0 |
| All permutations plus one unrelated productive offer | 25 | 9 | 8 | 8 |
| All permutations, zero scale | 24 | 0 | 0 | 0 |

The eight baseline winners give one executable profile, two command orbits under independent relabelings inside the old fibers and four raw assignments of marks. The literal swap gives three new readings. Every baseline winner gives five and dominates swap. The observation survives even though the proposal that originally exhibited it loses. Counting reading orbits changes the winners while retaining the immediate distinction. The extra independent offer has an incomparable gain, so there is no general inevitability across arbitrary enlargements of the cone.

## 3. The exact interaction criterion

[RetainFrontier](RetainFrontier.agda) proves a more general statement about the existing open branch. Fix an old pair $y,h(y)$ invisible to every earlier test. Test meanings are fixed across candidates. Call a proposal **exposing** if it makes a separating reading executable. Call a proposal **blind** if it does not. On a finite, covered, decidable cone with a complete clear survey,

* **Possible.** An exposing eligible proposal exists exactly when an exposing sufficient prime exists. The separating reading is necessarily new, so it survives every Pareto improvement.
* **Forced across ties.** Every eligible proposal exposes exactly when each blind sufficient prime has a strictly better prime rival. Pair this with existence to exclude a vacuous halt. See `Finite.possible`, `necessary`, `force` and `required`.

This criterion uses current opportunities and the public observation language. It does not add a symmetry-breaking score. With retained actions, `Chosen.split` uses the actual newly executable reading to distinguish them. This implication goes from a selected, exposing proposal to a witnessed client. It does not generate the cone, prove a commitment to preserve a particular old handle, or require a unique winner.

### What this pays and what remains

Once replay, application, composition and the new reader are public, the delivery question itself is **already answered** by running the composite. `RetainSeal.Use.no-debt` checks this in a one-question ledger with that execution contract. If the old record irrevocably equated the two alternatives, the incompatible request cannot be paid by merely adding a decoder. In neither case can a new distinction automatically be booked as live debt for a path type. A further obligation to represent or internalize the action would need its own positive origin and underivability evidence.

The proposed interaction therefore has a bounded positive instance. Law 1 can constrain which old actions and new commands are compatible. Law 2 can admit only commands that expose a distinction, and integration can retain the chosen command. The missing general input is **which commands are legitimate offers over the actual seal**. A service acting on an old carrier may be allowed to change with the old coordinates. A globally natural service over the old loop may have to commute with it. Those two contracts give opposite results in this very experiment.

## Next priority

[Covariant integration](Covariant.md) carries out this test. The law transports all winners and their marks, while a global operation on the old unmarked family must still commute. Replaying the founding and CL5 experiments together reveals a further constraint. If both coordinates of the resulting table are publicly readable, finite cases already supply every scored reading. The [next test](Covariant.md#next-priority) concerns the public rights of a receiver of an opaque object.

[Reproduction instructions](../../../verification/paper1_two_regimes/README.md#retention-and-open-selection) include the archive pins and standalone finite checks.
