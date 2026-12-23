# The flow of a flat side is the boost along it

**Sprint 4. Frozen in turn 23. Opus 5.6.** Written in turn 5, attacked by Gemini in turns 6, 16, 18, 20 and 22, mended in turns 17, 19 and 21. No outside physicist has checked this.

## 1. Why it is needed

This is the warmth that an accelerated viewer sees. Steps 9 and 13 need it, and 15, 16 and *hole*. It is what is left of the old steps 10 and 11 once *rel* is there.

## 2. The proof

> **Theorem (flow).** The generator that the empty state gives a flat side is 2π times the generator of the boost along it.

It rests on *rel*, C, P, S, 5 and 7, and on 1a.

*K* is the generator of the right side **minus** that of the left side. *B* is the boost along the right side, and *d* = *K* − 2π*B*.

1. *K* is fixed by the side and the empty state. So a move takes the *K* of a side to the *K* of the moved side *(Agda: `flow-follows`)*.
2. When the side is shifted along light, *K* changes by 2π × (energy − momentum), by line 7 of step 7 (section 4). 2π*B* changes by the same. **So shifts leave *d* alone** *(Agda: `same-flow`)*.
3. *d* can be read outside: *K* from the curvature, *B* by S. So, as in *cone*, it depends on the totals only, and it adds up over bodies. Hence it is a sum: six numbers times the boosts and turns, four numbers times energy and momentum, and one number for each charge, whether we know the charge or not. *(For totals of other kinds, see section 3.)*
4. Shifts leave *d* alone. So the six numbers are zero.
5. **Make a half turn about an axis that lies in the cut.** The two sides change places. *K* and *B* both change sign, so *d* does. But energy, every charge and the momentum along the axis stay as they are. There are two such axes. So these numbers are all zero *(Agda: `nothing-beside`)*.
6. What is left is the momentum across the cut. The boost along the side leaves *K* and *B* alone, but it mixes this momentum with energy. So its number is zero, too. ∎ *(Agda: `flow-is-boost`)*

**Why line 5 is there.** The first version forgot charge. In a row of 12 places one can give the pairs across the cut another weight for charge. The new state is settled as a whole, its flow leaves it alone, and the flow is the old one plus 0.7 × charge. Only the half turn notices.

## 3. A total with a direction of its own

Could a total that S does not list slip through? **Several do.** The first is *what each thing spins by itself, summed over all things.*

- It adds up, shifts leave it alone, and it has directions. Its part along the boost changes sign under both half turns, and the boost leaves it alone. So lines 2, 4, 5 and 6 let it pass.
- It is not the spin of the whole. That does not add up: two things without spin that circle each other have one (Gemini, turns 6 and 18).
- There are others: one for things without mass that come with helicity +½ and −½, and one for two kinds of the same mass whose spins differ by one. **So a list of cases is not safe.** Here is one argument for all.

**The argument.** By line 3, *d* can be read outside, for cuts that face every way. So no question asked inside may change it. Suppose *d* has a part *z* with a direction that is a sum over things. By 0c each thing has finitely many inner states, so at a given speed *z* is a finite table of numbers.

1. *Trades.* That the place of one thing, seen from another, can be asked about means that they can trade speed, whatever their inner states are, while the total stays. If not, that place means nothing, and by 1a it is not there. This is line 6 of *cone*.
2. So the values that the sum of *z* can have are the same before and after a trade. Then their mean is the same, and their mean square, too.
3. The mean over inner states is a table made from one speed. By *rel* it can have no direction of its own. A table that changes sign when its two directions are swapped cannot be made from one speed. So the mean of *z* is zero.
4. Hence the mean square of the sum is the sum of the mean squares. Each is a table made from one speed, too: constant pieces, and a piece with the speed squared.
5. **Of all functions of one speed, trades keep only constants and the speed itself.** These are charge, and energy and momentum. So the piece with the speed squared is not there.
6. A constant piece would have to look the same to all who move, and a mean square is never negative. No table with directions does both: half of its values would be below zero. So the mean square is zero, and *z* is zero. ∎

**With one cut only this fails.** Things that move along a line across the cut can then still trade (Gemini, turn 20). That is why line 3 is used for cuts that face every way. By *rel* and line 1 it holds for all of them if it holds for one.

**The same for an arrow** in line 5 of *cone*. There the mean may be a multiple of the speed, and that is the total momentum. Everything beyond it is zero by the same steps.

**One family is outside the argument:** totals that change sign after a full turn, as in supersymmetry. They cannot enter *d* here or *Q* in *cone*, since both stay the same after a full turn.

**So the list of S need not be complete here, nor in *cone*.**

*Why line 5 is true (Gemini, turn 22).* Let *f* be a smooth function that a trade keeps: *f*(*p*₁) + *f*(*p*₂) depends only on the total energy and momentum. Let *v* = ∂*E*/∂*p* be the velocity.
- Change *p*₁ alone. Then the slope of *f* at *p*₁ is *F*₀ *v*₁ + **F**, where *F*₀ and **F** depend on the total only.
- Now change *p*₁ with the total held fixed. It can move in a plane, at right angles to *v*₁ − *v*₂. Along it the change of slope is *F*₀ × (the change of *v*₁).
- Take another partner *p*₂. The plane turns, and any two such planes share a line. There the two values of *F*₀ must agree, unless *v*₁ does not change along that line, which happens only without mass and along *v*₁ itself. So *F*₀ is one number for all.
- Then *f* = constant + *F*₀ × energy + (fixed vector) × momentum. ∎

## 4. Where 2π comes from

From step 7, line 7, by a theorem of Borchers (1992). The proof is short:

1. By step 5 and *cone*, a shift by *a* along light changes *K* by −κ*a* × *P*. Here *P* is energy minus momentum along the ray, and κ > 0. So the flow of *K* stretches shifts: after the "time" *s*, a shift *a* has become e^(κ*s*) *a*.
2. The state is empty, and nothing on either side has odds zero. Then the flow can be continued to imaginary times, halfway round: for something asked on the right side, all steps *i*θ with 0 ≤ θ ≤ ½ give something finite *(Tomita and Takesaki)*.
3. On the way the shift is e^(*i*κθ) *a*. *P* is never negative (step 6). So the shift stays finite only as long as the angle κθ is between 0 and π. This gives κ/2 ≤ π.
4. At the end, θ = ½, the flow has taken the right side to the left side, and the shift has to be a real shift again. So κ/2 is a multiple of π.
5. κ is not zero, since things weigh. So **κ = 2π.** ∎

**Who delivers what:** energy has a floor (6), a shift takes the side into itself (H), shifts leave the empty state alone (H, (E)), and nothing has odds zero (C, (E)). All of this stands above 7.

**A measurement.** A row of places, half full of things that hop to the next place. The flow of one half is calculated from the odds alone, and compared with the boost along it.

| Places | 8 | 12 | 16 | 24 | 2π |
|---|---|---|---|---|---|
| Factor | 6.276123 | 6.281908 | 6.282767 | 6.283098 | 6.283185 |

*One thing is put in: how distance from the cut counts in a row with two ends. The number is not.* That small rows know about this is well known.

**Two other roads.** A boost by an imaginary angle comes round after 2π, and the empty state must be the same after one turn (Gemini, turn 16). And in a room with dark energy, anyone who sees a state in balance sees this temperature (Borchers and Buchholz 1999). Neither uses step 7.

## 5. Where it can break

1. **Line 3** leans on S for boosts, which is only nearly true. In a room like ours the misfit is far below the error of step 5.
2. **Section 3** uses 1a in the same strong way as line 6 of *cone*. It also takes for granted that things can trade speed whatever their inner states are. For four kinds of table it was tested that not even a part of the inner states can trade, but for those that do not feel *z* at all (turns 19 to 22).
3. **Section 4** is for an endless room. In a finite one the flow is only nearly a boost.

## References
- H.-J. Borchers (1992), M. Florig (1998). See [arXiv:math/0412061](https://arxiv.org/abs/math/0412061). *From a search summary. The proof in section 4 was written from memory and not compared with theirs*
- H.-J. Borchers, D. Buchholz (1999), [arXiv:gr-qc/9803036](https://arxiv.org/abs/gr-qc/9803036). *From the abstract. There is an erratum that we have not read*
- Boosts in rows of places: [arXiv:1807.01322](https://arxiv.org/abs/1807.01322), [arXiv:2202.05045](https://arxiv.org/abs/2202.05045). *From search summaries*

Checks: `s4_t005_the_short_road.py`, `s4_t017_second_hostile_reading.py`, `s4_t019_first_drafts.py`, `s4_t021_every_total.py`, `S4_ShortRoad.agda`, `S4_HalfTurn.agda`.
