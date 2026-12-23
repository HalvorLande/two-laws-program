# The whole chain on two pages

**Frozen in turn 95, 23 December 2026.** Written so that someone outside the project can check it.
- **Attacked by:** Gemini, who has audited all 20 steps, most of them more than once. **Nobody outside this project has checked anything yet.**
- **Still open:** see section 4. The most important points are strong gravity, whether the premises hold exactly anywhere, and condition (a) for electrons.

All of gravity and relativity, steps 5 to 8, 10 and 11, is proved line by line in three files, all audited by Gemini: `2_step5_proof.md`, `3_steps6_7_8_proof.md` and `4_steps10_11_proof.md`. Antimatter and the Pauli principle, steps 9 and 13, are checked hypothesis by hypothesis in `5_steps9_13_proof.md` (audited, two errors repaired). Electrons and protons, step 20, are in `6_step20_proof.md` (audited). Whether the premises can be true together is tested in `7_together.md` (audited). What small errors in the premises do to the results is in `8_small_errors.md` (audited, except for one paragraph). **Versions before turn 71 had a hole in step 5. Please do not use them.**

**In one sentence:** from quantum theory, an exact light cone and a price of area for entropy, we get gravity and relativity as they are known. **We get no number that differs from standard physics.**

## 1. Premises, in their final wording

| | Premise |
|---|---|
| **Q** | **Quantum theory** holds: states, superposition, probabilities. What happens to a mixture happens to each of its parts by itself |
| **Law 0** | Choices are open, and they get settled, locally and in finite time. *Settled for a viewpoint* means: it can see the result above its own quantum blur |
| **N** | Nothing is lost without a carrier that takes it away. In a box there are finitely many states below any given energy |
| **C1** | **For any finite viewpoint, the entropy on one side of a cut through space is finite: η × area of the cut + visible entropy.** Visible entropy is the entropy of matter and radiation, as far as this viewpoint can measure it. The price η is the same in every state |
| **C2** | **The full entropy also counts what no finite viewpoint can see.** Take any complete snapshot of space that contains the edge of this side. Find the smallest value of η × area + visible entropy among all cuts in it that enclose the side (separate islands allowed). The full entropy is the largest of these values over all snapshots |
| **V1** | Spacetime is smooth and has a metric (squares of distances add up, with a minus sign for directions in time). Signals follow its light cone exactly, and in every direction some of them (light) run along it. **The number of times is left open.** "Exactly" means: up to the blur of V2. If a body is in two places at once, each possibility has its own light cone |
| **V2** | A cut is only sharp up to a tiny width ε, at its own moment and at rest. ε is at least about 11 Planck lengths for distances as large as the visible universe, and 8 for one metre |
| **V3** | The two sides of a cut are independent, apart from total energy, momentum, spin, charge and the place of the centre of mass, and apart from differences that no finite viewpoint can see |

*(Until turn 77 there was a ninth premise, **C3**: a second law along every light front, in every state. It is no longer needed, see the end of section 2.)*

**Side conditions**, needed where the table says so:
- (w) weak gravity: first order, and area responds smoothly. Far away from a small change of empty space, areas change at most by a constant
- (r) unlimited room
- (m) in the end everything consists of pieces that fly apart, particles or whole bodies, and the energy of each depends on its momentum only
- (v) one neutral vacuum, the same everywhere, in which nothing on one side of a cut has probability zero
- (k) small pieces: what can be measured in a region that is in one piece and has no holes can be put together from measurements in small parts of it
- (p) the charge fits into a bounded region and has no long-range field, and the same holds for what stays behind when it is made from the vacuum. Neutral atoms and neutrons are covered. **Electrons and protons are not,** they need step 20
- (a) whatever a finite viewpoint can measure with matter and light in finite time would come out the same if the electric force had a finite range, as long as this range is large enough
- (c) the world is closed
- (u) black holes emit without bias, there are only the particles we know, and C1 holds down to black holes of about four Planck lengths
- (e) for any given amount of matter, settling goes on without end. *Law 0 does not demand this*
- (s) on the largest scales, matter is spread out evenly
- (g) the gravity of a single body fades with distance
- (h) there is matter with rest mass
- (t) at least two space dimensions, so that a cut can be tilted
- (f) in empty space, a flat cut is the cheapest one at its own moment, and bending it in time does not make it dearer, for bends gentler than the blur of V2

## 2. The steps

**Status:** *Agda* = the logical core is machine-checked, the physical reading is not. *Theorem* = published theorem applied to our premises. *Paper* = our own proof at the level of a physics paper. *Estimate* = order of magnitude or partial calculation.

| # | Result | Rests on | Status | What would refute it |
|---|---|---|---|---|
| 1 | Change without loss is quantum evolution | Q, N | Theorem | A loss without a carrier |
| 2 | A sealed box cannot collapse for ever | Law 0, N | Agda | Steady collapse, for example as heating |
| 3 | Viewpoints that compare agree on what happened | Q, Law 0, N | Agda | Two surviving records that contradict each other |
| 4 | There is exactly one time | V1, V3 | Paper. A second reason, from Law 0 and V1, is checked in Agda on a grid | A second time |
| 5 | The generator behind a flat cut grows linearly with distance | Q, C1, **C2**, V1, V2, V3, (w), (v), (r), (t), (f) | Paper, written out line by line in turns 81 to 85 | Something that gravitates differently on the two sides of a cut |
| 6 | The vacuum gives no work | Q, 5, V1, (v), (r), (m) | Paper, written out line by line in turn 85 | Fast particles that lose energy in empty space |
| 7 | **Einstein's equation, with G = 1/(4ħη)** | Q, 5, 6, V1, (v) | Paper, first order, written out line by line in turn 85 | Something that does not gravitate like the rest |
| 8 | **One top speed for everything, E² = m² + p²** | Q, 5, V1, (v), (r), (m) | Paper, together with step 6 | Light speed that depends on energy |
| 9 | **Antimatter exists, with exactly the same mass** | 11, C1, V1, V3, (v), (p), (k) | Theorem, hypotheses checked one by one in turns 87 to 89 | Any mass difference, for example in kaons or between hydrogen and antihydrogen |
| 10 | Boosts combine to rotations, **for all states and all measurements** | Q, 5, 6, 7, 8, V1, (v), (k), (r) | Paper, written out line by line in turn 83 | A factor other than ½ in the spin of moving particles |
| 11 | **The full symmetry of relativity, for all matter and every region of space** | 10, V1, V3 | Paper, written out line by line in turn 83 | Any preferred direction or frame |
| 12 | At least three space dimensions | 7, (g) | Paper, short. **(g) says nearly the same as the result** | – |
| 13 | **Pauli principle, without long-range fields:** at most *d* particles per state, with a fixed whole number *d*. For neutrons, measurement says *d* = 1 | 11, 12, C1, V1, V3, (v), (p), (k) | Theorem, hypotheses checked one by one in turns 87 to 89 | A full shell that now and then takes one neutron too many |
| 14 | At most four space dimensions | Law 0, N, 7, (e), (h), (s) | Estimate | – |
| 15 | No lasting, even dark energy below w = −1, if it keeps to itself | 6, 7 | Paper | A confirmed, lasting w < −1 |
| 16 | No extra noise from spacetime, given the measured strength of gravity at short distances. No equal steps of area for flat cuts, if the steps are larger than about 2 Planck areas | C1, 5, 7, 11 | Paper | Noise in GQuEST |
| 17 | Neutral means exactly neutral | C1, C2, 7, (u) | Estimate | A charge on the neutron |
| 18 | Old black holes, if they evaporate, postpone facts but do not undo them | N, C2, V3 | Paper, counting in Agda | – |
| 19 | In a closed world facts exist only for a viewpoint | Law 0, C2, (c) | Agda | – |
| 20 | **Pauli principle and antimatter with exactly the same mass, for electrons and protons too** | 9, 13, (a) | Paper, given (a). Written out in turn 89 | Two electrons in one state. A mass difference between proton and antiproton |

A script follows every arrow back to the premises. **Nothing is circular, and no premise is idle.**

**How steps 6 and 8 work.**
- The generator of a flat side says how much better one side can tell a state from the vacuum than the other side can. So **whatever can be noticed weighs something**, and light bends around it.
- When light passes a piece of matter, energy and momentum are kept, and so is the total weight. Three pieces whose velocities form a triangle must then weigh by the same rule. Light forms triangles with everything. **So there is one rule for the whole world.**
- For light, weight and flow lie on the light cone. Only one rule fits: what weighs is energy, and what flows is momentum. Since weight moves with its piece, *E*² = *m*² + *p*² follows.

**How step 10 works.** A heavy body or a strong flash of light passes, far away. Before and after, space is flat and empty where we are. But by Einstein's equation the two flat halves are joined with a small **tilt** along a light front.
- By V1, everything we can measure crosses this seam as the light cone tells it to. So the sides of flat cuts **on this front** become the sides of tilted cuts.
- In quantum theory, the kick that matter gives the body fixes what the body does to the matter. By geometry this kick comes from the same curvature that step 5 uses. So the tilt is made by the charges of step 5, and the vacuum stays the vacuum.
- Hence the charges on one front fit together. Bodies in a few directions fix all of them: **two boosts make a rotation.**
- All other flat sides can be reached from the front of the body. So they go where they should, too.

**How steps 9 and 13 work.** A published theorem does most of the work. It needs two things that we have to supply.
- **A charge has finitely many hidden states.** Charges are made in pairs, and in a pair no hidden state may be preferred. With endlessly many, equal weights cannot add up to one.
- **A moving charge is still the same charge.** The entropy on one side of a cut is finite. So only finitely many kinds of charge can come up when a charge is set in motion bit by bit. Then the first kind must come back again and again, however small the bits are. So it never changes.

**How step 20 works.** The field of an electron never ends, so steps 9 and 13 do not cover it. But think of a world where the electric force ends somewhere, far beyond anything we can see. There the electron fits into a bounded region, and steps 9 and 13 hold. Nothing that can be measured nearby changes when this range grows without end. **So what holds in all these worlds and can be tested here also holds here.** The electric charge does not have to be small for this.

**How step 5 works.**
- Take a small change of empty space and its exact opposite. A true entropy answers both in opposite ways.
- By C2, a cut further out may stand in for the edge. So no small change may lower η × area + visible entropy on every snapshot.
- Hence its value at one flat cut is an average of its values further out. Far away nothing is left of the change. **So the value never changes:** what matter adds, area takes away.
- Area bends by curvature. So the generator is distance × curvature.

**What C2 has to do there.** It may be blurred for changes near one bit, but by no more than about the square root of the entropy of the cut. For the worst blur, a lot of room is needed, (r). A room like the visible universe would then be enough only for very small things, below a micrometre or even below the size of an atom.

**The older route, with C3.** With the ninth premise, step 5 does not need C2, (r), (t) and (f), step 7 does not need 6, and step 10 needs only 5, 8, V1 and (v). If the new step 10 should fail, C3 comes back.

## 3. What carries how much

| Without this premise | These results fall |
|---|---|
| Quantum theory | 16 of 20 |
| **C2**, full entropy | **16 of 20**: numbers 5 to 20 |
| **C1**, price of area | **14 of 20**, among them all of gravity and relativity |
| **V1**, exact light cone | **15 of 20**, much the same ones |
| **V3**, independent sides | **16 of 20**, much the same ones |
| V2, blurred cuts | 14 of 20 |
| **Law 0** | **4: numbers 2, 3, 14 and 19** |
| N | 5: numbers 1, 2, 3, 14 and 18 |

**The uncomfortable part:** gravity, relativity and antimatter do **not** use Law 0. They come from the price of area (C1 and C2), the light cone and independent sides. C2 is a strong premise, and it was found by studying gravity. So step 7 is closer to a translation than to a derivation from something weaker. C2 carries as much as quantum theory and V3, more than any other premise. Laws 1 and 2 are not used in any of the 20 steps. So we have two strands, one about facts and one about spacetime.

**The two strands do not imply each other (turn 77).**
- *Facts without gravity:* light and matter in a fixed space already settle choices. No finite price of area is right in such a world.
- *Spacetime without facts:* all premises about spacetime say what is possible, in every state. A world in its lowest state obeys them all, and nothing ever happens in it. That they can hold together at all is shown up to small errors, see section 4, number 12.

**So they do different jobs.** The spacetime strand is about the laws. Law 0 is about the course of events. *(We read it as: at least one choice is open and gets settled. Halvor has not decided this.)* It demands a start away from equilibrium: a fair choice with *m* further copies, far apart, uses up at least *m* bits of distance from it. Only two results need both strands: number 14 (at most four dimensions) and number 19 (closed world).

**One place where they touch:** light that has already left can never be caught, so even a viewpoint that lives for ever loses it. That is why a fact can become final for everybody in flat, empty space. It is also why the endless faint light around an electron does no harm. Matter with rest mass alone could do neither.

## 4. What we cannot explain

1. **Why quantum theory.** It is a premise.
2. **Why spacetime is smooth and has a metric.** Also a premise. We only show that matter follows it, down to its symmetry.
3. **Why entropy across a cut has a price in area, why the full entropy follows C2, and how high the price is.** In other words, why there is gravity and how strong it is.
4. **The size of dark energy.**
5. **Which other forces and particles exist**, their masses and strengths, and why there are three families.
6. **What dark matter is.**
7. **Why there are three space dimensions, and not two or four.** For two, we only have condition (g). For four, there is an argument with one more premise (charges know only the Planck scale), but that premise is known to fail for the Higgs mass and for dark energy.
8. **Why one particular outcome happens.** We say when it is settled, not which one or why.
9. **Why the world began in such an orderly state.** Law 0 demands that it did (turn 77), but Law 0 is a premise. With gravity, a hot and even start is already orderly enough to begin with.
10. **Strong gravity.** Steps 5 to 16 hold at first order.
11. **That the endless range of the electric force makes no jump.** Step 20 needs this, as condition (a). It holds at every order of the usual expansion, but nobody has proved it completely. If the range is finite, however large, nothing is needed.
12. **Whether the premises hold exactly in any world.** For free matter with weak gravity they hold together, up to errors that can be made as small as we like. So the chain is not empty. More than that is not known. As far as we can see, no step turns a small error into a large one.
13. **Whether an exact symmetry lies behind the nearly exact one.** With the blur of V2, steps 10 and 11 hold up to a tiny error, at most about 10⁻²⁷ for a laboratory of 1 metre. The rules for boosts and rotations cannot change a little, only as a whole. For rotations a theorem says that an exact symmetry is close by. For boosts we know of none.

## 5. What could prove us wrong

All of these are shared with standard physics. Seeing one of them would refute us **and** standard physics:
- two top speeds, or a light speed that depends on energy
- a mass difference between a particle and its antiparticle
- a violation of the Pauli principle
- a charge on the neutron
- noise from spacetime at the level GQuEST can see
- dark energy below w = −1
- steady collapse
- two surviving records that contradict each other

**What we add is not a new number.** It is that these belong together: most of them follow from the same few premises.

## What belongs to this file

| File | Content |
|---|---|
| `2_step5_proof.md` | Step 5, line by line |
| `3_steps6_7_8_proof.md` | Steps 6 to 8, line by line |
| `4_steps10_11_proof.md` | Steps 10 and 11, line by line |
| `5_steps9_13_proof.md` | Steps 9 and 13, hypothesis by hypothesis |
| `6_step20_proof.md` | Step 20 |
| `7_together.md` | Can the premises be true together? |
| `8_small_errors.md` | What small errors do |

The numbers in section 3 and all references are checked by `verification/probes_opus/t095_frozen_files.py`.
