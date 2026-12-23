# One light cone for everything, also where matter bends it

**Sprint 4. Frozen in turn 23. Opus 5.6.** Written in turns 1 and 3, attacked by Gemini in turns 2, 4, 6, 10, 16, 20 and 22, corrected in turns 3, 9 and 17. No outside physicist has checked this.

## 1. What is claimed

Sprint 3 had to assume

> **(B)** Where matter bends the light cone a little, it stays one light cone for everything.

> **Theorem (cone).** At first order, outside the matter that causes it, an influence that reaches far and has no built-in length can change the light cone in one way only: the same for everything.

This is (B), up to (built-in length) / (distance). It rests on *rel*, S, P and C, on 0c and 1a, and on (L). **Nothing in the proof collides, flies apart, or needs endless space.** It asks what can be read outside a body, and what can then still be asked inside.

## 2. The proof

**1. What the influence is.** By C, *rel*, H and P every influence is a sum over masses. By (L) only what has no mass reaches far. So it is a ripple without mass and with a fixed spin. *(No positive energy is assumed here, see section 3.)* Only spin 2 and more could bend a cone:

| Influence | Why it does not bend the cone |
|---|---|
| Spin 0 | It changes masses or lengths, and light keeps its cone. To do more it has to come in twice and with slopes, and then there is a length in its strength |
| Spin 1 | It pushes charges. All else needs its slopes, and then there is a length in its strength |
| The kind with two directions that cancel (a 2-form) | Without mass it is the same as spin 0, and its strength has a length |
| Spin ½, 3⁄2 | A body cannot be the source of a steady one |

Take spin 2 first.

**2. What can be read outside.** Around a body, the curvature obeys the equation of empty space. So its flux through a sphere is the same at every distance, and it cannot change as long as nothing passes through. It gives four numbers *Q*, one for each direction in space and time. The same holds in a room with dark energy.

**3. What is asked inside does not change *Q*.** That is P: the two sides of a cut are independent. By S the outside can also read the total energy and momentum. So nothing asked inside changes that either.

**4. So *Q* depends on the total only.** Take all questions about how things inside lie and move relative to each other. These are the questions that leave the total alone. Whatever all of them leave alone is a function of the total. This is a known theorem about quantum theory (von Neumann's double commutant), and it holds for *any* matter *(Agda: `left-alone`)*.

**5. *Q* adds up.** For two bodies far apart, *Q* is the sum. A direction in space and time that depends on the total only, and adds up, is *f* × (energy and momentum), **with one number *f* for all bodies** *(Agda: `adds-up`)*. Charges, known or not, do not help: they have no direction (Gemini, turn 4). An arrow made from what each thing spins by itself is stopped by line 6 (`5_flow.md`, section 3). **So the list of S need not be complete.**

**6. And if someone says that two things have different *f*?** Then some of the questions in line 4 cannot be asked.

| Two things | What is left of "are they at the same place?" |
|---|---|
| Same *f* | The whole question |
| Different *f* | **Nothing. The answer is the same whatever is the case** |

Where one thing is, seen from the other, then means nothing (1a). No force between them that depends on distance is possible *(Agda: `keeps-relative`, `nothing-to-ask`)*. The same holds for a clock and the thing it times. **So things that can be compared at all have the same *f*.**

**7. Light that swings right and left.** We can ask whether light swings up and down. That question joins right and left. With different *f* nothing is left of it. So light does not split in this way.

**8. From the totals to every place.** *Q* fixes how the influence acts on matter up to one kind of term: a property of matter that couples directly to the curvature (Barnich, Brandt and Henneaux 2000). To do so without a length, the property must have exactly 2 powers of 1/length. But there is a least number:

| Property | Least power | Can it couple without a length? |
|---|---|---|
| One that splits light | 3 | No |
| One that gives a kind of matter its own cone | 3 | No |
| A plain number | 1 | Yes, but only to the part of the curvature that is zero in empty space |

*Why 3 (Gemini, turn 16).* In empty space only one part of the curvature is left, the one that ripples are made of (Weyl). Both properties with a 3 couple to that part, so one proof covers both. By *rel* the odds of such a property contain the momentum *p* four times, times a sum over masses. By C that sum is never negative. Counting powers then gives at least 3. This holds for both signs of the energy. The known theorem behind such numbers (Mack 1977) assumes more symmetry than we have, and is not needed.

So outside the source nothing is left.

**9. Spin 3 and more.** *Q* would then have more directions. Nothing of that kind depends on the total only and adds up. Even two free things that never act on each other could not be asked whether they are at the same place. Theories with all spins at once need infinitely many kinds of ripples, which 0c forbids.

**10. Several kinds of ripples.** Each has one *f* for everything. So all mixtures but one act on nothing, and by 1a they are not there. ∎

## 3. No circle

*Cone* stands above step 6, which says that energy is never negative. So it must not use that. In turn 5 it did, through a known theorem (Källén and Lehmann). The repair:

1. *Waves faster than light.* Among moves there is one that takes such a wave to its opposite. In an influence the two come in with opposite signs. So they cancel.
2. *Slower waves and light.* No move changes the sign of their energy. Were there waves with negative energy, they would come into the influence with a minus sign. So every influence is a sum over masses all the same. Only the signs in front are open.
3. *Cone* uses this sum for one thing: what falls off slowest has no mass. The sign does not matter for that.
4. *Could two of them nearly cancel, and leave an influence that splits light without a length?* Only if both strengths grow without limit. Then the jitter of empty space grows without limit, too, against 0c (Gemini, turn 10).

## 4. Things that meet only through ripples

Perhaps dark matter meets the rest only through gravity. Could it have another *f*?

At second order the source of the ripples is made of matter and of the ripples themselves. It must be kept at every place. Where a thing feels a pull, this gives *f* × (*f* − *g*) = 0, where *g* is the strength with which ripples act on ripples. **So every thing has the strength of the ripples themselves, or none at all** *(Agda `S4_ShortRoad: like-the-field`)*. Something with no strength neither feels ripples nor makes any. If it meets other things in some other way, line 6 excludes it. If it does not, 1a does.

## 5. Step 6: energy has a floor

> **Step 6.** Energy minus momentum along any light ray is never negative.

1. The total curvature along a light ray *k*, summed over a front, is never negative. It holds for every state: a smaller side never tells more (5). See `frozen_s3/6_no_pieces.md`, line 1 of theorem W.
2. That sum is the flux *Q* of *cone*, taken along *k*.
3. By *cone*, *Q* = *f* × (energy and momentum), with one *f* for all. So *f* × (energy − momentum along *k*) ≥ 0, for every state and every *k*.
4. *f* is not zero, since whatever can be noticed weighs something (5).
5. Were *f* negative, energy would have a ceiling instead of a floor, in all states at once. That is the same world with the other sign for *i*. We call energy what has a floor. ∎

## 6. A room with dark energy

- **Ripples without mass** let the outside read ten numbers of a body. One way fits, the same strength for all. So *cone* holds there without any error from the curved room.
- **Ripples with the special mass √2/room** let the outside read five numbers. From the ten totals of a body one cannot make five that add up. So they act on nothing that has a size or a mass.
- **Ripples with some other tiny mass.** Below √2/room the odds become negative (Higuchi). Above it, (L) has to exclude them. It does: they bend light by a quarter less than ripples without mass, and they bring in a length of 435 km or more (Gemini, turn 6).

## 7. Worlds that break (B), and what else they break

| World | Breaks |
|---|---|
| A pull between two things that knows who is at rest | 2a, *what comes next* |
| An ether that shows only in gravity | (E) |
| Influence with spin 3 or 4, a cone of fourth degree | *rel*: nothing can be its source |
| Two kinds of gravity, each for its own matter | 1a, or P if the two kinds of matter meet |
| Split light without a length | C: odds below zero |
| Split light through heavy fields, or through electrons | (L) |
| A crystal | Nothing. There matter is at hand, and (B) is about matter far away |
| A field that wakes up in a star | Nothing. It changes masses, not the cone. This old loophole stays |

We have found no world that obeys everything and breaks (B).

**(B) is not exact, and nature shows it.** Electrons in empty space make light split near a star (Drummond and Hathrell 1980). The electron's length stands in the strength. So (B) holds as well as (L) does: 3.5 × 10⁻²⁸ for one metre.

## 8. Where it can break

1. ***Rel* must be good to ℓ/*a*** (`3_relativity.md`, section 4).
2. **Line 6 uses 1a in a strong way.** It says that a relation nobody can ask about is not there. The other way out would be a law that forbids asking, with *f* as its ground. Gemini's answer: then the two cannot trade momentum even through gravity, so one of them cannot be noticed at all.
3. **It is first order.** Beyond that, 7b takes over.
4. **Section 3, in a room with dark energy.** There every move can be turned into its opposite, so the argument about signs cannot be used as it stands. *Cone* itself was checked in such a room by another road (section 6).

## References
- W. Donnelly, S. Giddings (2018), [arXiv:1805.11095](https://arxiv.org/abs/1805.11095), and S. Giddings (2019), [arXiv:1903.06160](https://arxiv.org/abs/1903.06160): at first order, what is measured outside depends on the totals only. *From search summaries*
- G. Barnich, F. Brandt, M. Henneaux (2000), [arXiv:hep-th/0002245](https://arxiv.org/abs/hep-th/0002245). *Named by Gemini, not read by me*
- On light near a star, after I. Drummond and S. Hathrell (1980): [arXiv:gr-qc/0203034](https://arxiv.org/abs/gr-qc/0203034). *From a search summary*
- S. Weinberg (1965), the older road with collisions. *Not used any more*

Checks: `s4_t003_no_collisions.py`, `s4_t005_the_short_road.py`, `s4_t009_a_hostile_reading.py`, `S4_NoCollisions.agda`, `S4_ShortRoad.agda`. Gemini's: `s4_toe_t004`, `t006`, `t010` and `t016` in `verification/probes_b/`.
