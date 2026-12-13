# Which rotations can preserve a guarded clock?

The rotation of a vector and a path between two values in a fixed type are different operations. These three Cubical Agda modules check the distinction for one concrete pair of operations and an oriented vector. Neither a metric signature nor a preferred axis is an input to the clock construction.

## Reproduction

Run from the repository root with Agda 2.8.0 and the registered library `cubical-0.9`. The last module imports the other two. All use `--safe --cubical --guardedness`, with no local postulates. The clock is implemented by induction on the stage number.

```powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/CohesivePilot/Guard.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/CohesivePilot/Separation.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/CohesivePilot/Arrow.agda
```

## A single delay changes the empty-object test

[Guard.agda](Guard.agda) takes an inverse chain of types $X_n$, restriction maps $r_n:X_{n+1}\to X_n$, and probes with points $0_n:D_n$ and maps $j_n:D_n\to D_{n+1}$ preserving them. Define

$$
(P X)_n=(D_n\to X_n),\qquad
r^P_n(u)=r_n\circ u\circ j_n,\qquad
(N X)_0=1,\qquad (N X)_{n+1}=(P X)_n.
$$

A fixed probe uses identity step maps. With varying probes the displayed power is a specified levelwise construction. The proof does not identify it with an internal exponential of towers.

* **Why a strict identification fails.** Evaluation at the point gives $P X\to X$. A rule taking every such map to a global element fails at the empty tower. The simpler type-level `direct-obstruction` only needs the forward comparison at the empty type and the empty instance of Löb.
* **What one delay permits.** For $f:N X\to X$ commuting with restriction, set $x_0=f_0(*)$ and $x_{n+1}=f_{n+1}(d\mapsto x_n)$. The square for $f$ and induction imply $r_n x_{n+1}=x_n$. The module `Test.Fix` proves the resulting section solves $f(\mathsf{next}(x))=x$ at each stage, and that every such solution agrees in its values. This is a compatible solution across the tower. An isolated stage does not receive unrestricted fixed points.
* **What the delay forbids.** For the empty tower $E$, the component $(N E)_0=1$ cannot map to $(P E)_0$. At stage one, $(N N E)_1$ has the constant probe into $1$ while $(N E)_1$ has no points. See `Test.no-fusion` and `Test.no-multiplication`.
* **A stronger obstruction.** `Collapse.all-contractible` treats a type operation $N$ satisfying the part of product preservation saying $N0\times NA\to N0$ is an equivalence. A multiplication at $0$ together with Löb at $N0$ yields $p:N0$. Contractibility of the projection fiber at $p$ then makes every $NA$ contractible. This result does not assume a particular tower.

## A rotation lifts precisely when it preserves the assigned roles

[Separation.agda](Separation.agda) gives the two roles the actions $N$ and $P$. The stage-zero empty test already rules out a pointwise equivalence. Let $e:X\simeq Y$ reindex directions, and let $a:X\to\mathrm{Role}$ and $b:Y\to\mathrm{Role}$ denote assignments. Writing $F_a(x)=\mathrm{role}(a(x))$, the checked criterion is

$$
\operatorname{PathP}\big(i\mapsto(\mathrm{ua}(e)(i)\to\mathrm{Op}),F_a,F_b\big)
\quad\Longleftrightarrow\quad
\prod_{x:X} a(x)=b(e(x)).
$$

Here $\mathrm{Op}=\mathrm{Tower}\to\mathrm{Tower}$. The two arrows concern existence of witnesses. They do not assert that all proofs of a lift are identical. The necessity proof reads a dependent path at each transported direction. The converse builds one from agreements of the role tags. See `Pilot.Assignment.necessary` and `sufficient`.

* **Fixed frame.** Put $X=Y$ and $a=b$. Sending a clock direction to a spatial direction prevents the lift. `Pilot.fixed-frame-obstruction` works even for arbitrary operation assignments taking the two given values at the designated directions.
* **Changing frame.** Put $b=a\circ e^{-1}$. Every equivalence lifts by `Pilot.sibling`. When the role pair is independent of the carrier, `Pilot.independent` gives loops for every parameterized family of equivalences of the carrier.
* **Actual identity.** Given $t=s$ in one fixed carrier and an operation assignment on that carrier, ordinary congruence gives $F(t)=F(s)$. This stronger premise suffices even without univalence. A parameterized curve $c:J\to X$ would give an identity by congruence if one also had an identity between the parameter endpoints.

`Pilot.QuarterTurn` checks the endpoint $(a,b,c,d)\mapsto(-b,a,c,d)$ for any involution fixing zero. `Lattice` tests it on $\mathbb Z^4$. Transport along the univalent loop of the carrier sends the first unit vector to the second. The unit vectors are nevertheless unequal inside the fixed carrier. Moving the decoration works, while keeping it fixed fails.

## A single arrow asks more than separating two kinds of direction

[Arrow.agda](Arrow.agda) composes the same quarter-turn twice. If the plane of the first two coordinates consists of two negative axes and its rotations are admitted, the half-turn preserves the class of negative vectors but sends $t=(u,0,0,0)$ to $-t$. The theorem `Plane.no-future` rules out preserving a predicate containing $t$ and excluding $-t$. It needs preservation only at $t$. The theorem `Plane.no-arrow` rules out a univalent loop preserving labels that distinguish the two. This extra requirement concerns a chosen future, even when both axes have the clock role.

For a control, put the distinguished time coordinate fourth and let the same rotation act on the first two spatial coordinates. The label giving the fourth component is preserved and distinguishes the two fourth-axis vectors if $u\ne -u$ (`Plane.preserved`, `Plane.distinguishes`). This checks one rotation. Membership of the rotation in a connected group of isometries and orientation under that entire group require independent geometric arguments.

## Scope

The formalization checks the algebra of inverse chains, adjacent commuting squares, and univalent transport of object assignments. The probe assumptions include the unit type. Thus no conclusion depends on having nonzero infinitesimals. A smooth interpretation would separately have to supply the probes, their inclusions, the smooth maps, and the relation between geometric curves and identity paths. The integer lattice checks the endpoint algebra only. No theorem here selects Lorentzian signature, derives a clock from nilpotence, or identifies an infinitesimal probe with spatial cohesion in general.
