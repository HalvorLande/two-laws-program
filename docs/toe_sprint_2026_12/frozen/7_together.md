# Can the eight premises be true together?

**Frozen in turn 95, 23 December 2026.**
- **Attacked by:** Gemini on five points in turn 92. It held, and the rows for C1 and C2 are more exact since then.
- **Still open:** whether the premises hold exactly in any world, and second order in gravity.

This replaces the versions of turns 91 and 93. If no world satisfied all premises, every step of the chain would be empty. So here is a candidate, tested premise by premise.

## The answer

> **Up to small errors: yes. Exactly: nobody knows.**
> In a world of free matter with weak, quantised gravity, all eight premises hold at first order in gravity. The errors can be made as small as we like by choosing weaker gravity. I found no contradiction. Two premises had to be worded more carefully, and one result of ours does not follow as claimed.

"As small as we like" is enough for this: **no contradiction can be derived from the premises up to any error**, and what follows from them up to an error is true in some world *(Agda: `no-contradiction`, `not-empty`)*. It is not enough to say that they hold exactly in some world *(Agda: `never-exact` is a simple counterexample)*. Whether small errors in the premises lead only to small errors in the results is looked at in `8_small_errors.md`.

## The candidate

- Flat space with three dimensions and unlimited room
- Two kinds of free matter: a neutral one with rest mass, and one that moves at the speed of light
- Gravity, weak and quantised, with everything counted at first order in its strength *G*
- No other force. **Gravity alone does the recording.**

## Premise by premise

| | Holds? | Why |
|---|---|---|
| **Q** | Yes | Free quantum fields, gravity waves included |
| **N** | Yes | The motion can be undone. In a box, free fields have finitely many states below any energy |
| **C1** | Yes, for weak gravity | Published: in this limit, η × area + visible entropy **is** the true entropy of one side, up to a constant that is the same for all states (Witten; Jensen, Sorce and Speranza; and others). The constant is finite only because of the blur. "All states" means those whose cut has the same spread of area. Otherwise the constant shifts by the logarithm of the ratio of the spreads (Gemini, turn 92) |
| **C2** | Yes, up to errors that vanish with *G* | For small changes of empty space the cut itself is the cheapest one, up to second order in the change. For other states the best cut lies a little aside, and the entropy differs by an amount of order *G* (Gemini, turn 92). **That C2 fits quantum theory at all** is shown by a small finite world, see below |
| **V1** | Only up to the blur of V2 | See "Two light cones" |
| **V2** | Yes, and it is needed | The blur must be at least about 11 Planck lengths. Up to the smallest distances ever tested there is a factor of 10¹⁴ left |
| **V3** | At first order, with one addition | The outside sees a body's total energy, momentum, spin **and the place of its centre of mass**, and nothing else (Donnelly and Giddings). The last one was missing in our wording |
| **Law 0** | Yes | See "Gravity as the witness" |

### A finite world with C1 and C2
Think of space as a net of 16 places. Each place holds a random quantum state, and neighbours are glued together. This is an ordinary quantum system with finitely many states. In 72 of 72 random cases, the entropy of a side was **exactly** the price of the cheapest surface that encloses it. When radiation leaves the net, its entropy first grows and then stops, because an island becomes cheaper. So C2, islands included, does not contradict Q, N and C1. Such nets are known (Hayden and others). They have no light cone, so they do not cover V1.

### Two light cones
Quantum theory allows a body to be in two places at once. Then there are two gravitational fields, and so two light cones. And even in empty space, the cone trembles with the gravity waves of the vacuum. **So taken literally, "exactly" in V1 clashes with Q as soon as there is gravity.** Two facts save the premise:
1. **The tremble is tiny.** Its square grows only with the logarithm of the distance, by 8/(3π) Planck lengths squared for each factor *e*. Even for light that crosses the visible universe it is 11 Planck lengths. The blur of V2 covers it.
2. **Whoever can tell two cones apart has thereby settled where the body is.** For this viewpoint there is only one cone. This is Halvor's reading of "settled". With bodies light enough to stay in two places unnoticed, the two cones differ by less than the blur.

### Gravity as the witness
Take a body of one nanogram in two places, 30 micrometres apart. An equal body passes slowly. Gravity alone kicks it by about 250 times its own quantum blur, in one direction or the other. So the choice is recorded. At the same time, space around the body deviates from flat by less than one part in 10³³.
**Both can be had to any accuracy:** make gravity weaker and the body heavier, so that *G M*² stays the same. The record stays as clear, and space gets as flat as we like.

## The side conditions

| Conditions | In the candidate |
|---|---|
| (w), (r), (m), (v), (k), (p), (t), (f), (h), (g) | Hold. (p) holds apart from gravity itself |
| (a) | Compares two worlds, so it does not belong to one |
| (u) | About black holes, outside weak gravity |
| (e), (s) | About the history of a whole, evenly filled world. The candidate is empty far away |
| (c), closed world | **Excludes (r), unlimited room.** No single world satisfies all conditions |

No step uses both (c) and (r), directly or through other steps. The candidate covers all premises and conditions of 15 steps. The other five are 14, 17, 18, 19 and 20.

## What this test found

1. **V1** has to say that "exactly" means up to the blur, and that each possibility has its own light cone.
2. **V3** has to name the centre of mass. Step 5 is not touched: it uses only small changes of empty space, and at first order these carry no energy, no momentum, and do not shift anything.
3. **Step 12 does not follow from (w).** In turns 88 and 89 we said: in two dimensions the gravity of a body does not fade, and that violates (w). But (w) speaks of small changes of empty space, and these carry no energy at first order. For them (w) holds in two dimensions as well. For a body with energy, the area of a far flat cut changes in proportion to the distance, **in two dimensions and in three alike.** The real difference is another one: in two dimensions, two light rays on either side of a body are bent together by the same angle, however far apart they are. In three, the angle fades. So step 12 needs its own condition:
   - **(g)** the gravity of a single body fades with distance.

   That is nearly the same as the result. **So we have no real explanation why there are not two dimensions.**

## What stays open

1. **Exactness.** No theory of quantum gravity is known in which one could check the premises exactly. It is even likely that V1 and V3 cannot hold exactly there.
2. **Second order in gravity** has not been tested here.
3. **The theorems for C1 and V3** are known to me from search summaries, not from reading the papers.
4. **The candidate is standard physics.** Our chain leads to standard physics, so it is no surprise that standard physics satisfies the premises. The test shows that the chain is not empty. It does not show that the premises are true.

Checks: `verification/probes_opus/t091_together.py` (20/20) and `proofs/agda/Opus/Together.agda`.
