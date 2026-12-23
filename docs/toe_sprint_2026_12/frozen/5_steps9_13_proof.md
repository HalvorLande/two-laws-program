# Steps 9 and 13, hypothesis by hypothesis

**Frozen in turn 95, 23 December 2026.**
- **Attacked by:** Gemini in turn 88, who found **two errors**, in line 3 (point 4) and line 4 (point 1). Both are repaired. The repaired version was read again in turn 90.
- **Still open:** the published theorem when its hypotheses hold only nearly, and the far-reaching gravity of every body, see the end.

Both steps rest on a published theorem by Guido and Longo (1995). This file asks whether our chain delivers what that theorem needs. **Two hypotheses were missing. Lines 2 to 4 derive them.** Letters in brackets are the side conditions of the two pages.

## What is claimed

> **Step 9.** Every kind of particle with a charge has an antiparticle, with exactly the same mass.
> **Step 13.** Particles with half-integer spin obey the Pauli principle, particles with whole spin do not. If a particle has a hidden label with *d* values, then at most *d* of them fit into one state. *d* is a fixed whole number.

**Both rest on** step 11, C1, V1, V3 and the conditions (v), (p), (k). **Step 13 also needs** step 12.

**(p) now reads:** the charge fits into a bounded region and has no long-range field, and the same holds for what stays behind when it is made from the vacuum. Neutrons and neutral atoms are covered. Electrons and protons are not, they follow in step 20.

## Line 1. What the theorem needs, and who delivers it

| Hypothesis | Source |
|---|---|
| Measurements in separate regions do not disturb each other | V1 |
| One vacuum, and the world does not split into parts that know nothing of each other | V3, (v) |
| Large regions can be put together from small ones | (k) |
| From any region, the vacuum reaches everything | (v), (k), positive energy from step 11 |
| The flow of a flat side moves **every region** as a boost does | Step 11 |
| Nothing is missing between a region and what lies outside it | For flat sides from step 11, for balls with (k) |
| The charge fits into a bounded region, and that region can be anywhere | (p), step 11 |
| **The charge has finitely many hidden states** ("finite statistics") | **Was missing.** Line 2 |
| **A charge that is turned or set in motion is still the same kind of charge** ("covariance") | **Was missing.** Lines 3 and 4 |
| Only one sign is left open for a full turn | Step 12. In two dimensions there is more freedom |

Not needed: a smallest mass, sharp masses, or that everything consists of particles.

## Line 2. Finitely many hidden states *(v, p)*

A charge is always made together with its opposite. The world as a whole stays neutral (v). So there is a state of the neutral world with the charge here and its partner far away, and the partner fits into a bounded region as well (p).
**The picture:** in such a pair, no hidden state may be preferred. So all of them have the same weight, 1/*d*. If there were endlessly many, equal weights could not add up to one. **There would be no pair, so such a charge could never be made.**

**The proof in general,** where nobody has told us that hidden states exist. Let *ρ* be the charge and *σ* its partner, both irreducible, as maps of the measurements *M* on one side into themselves. The pair gives isometries *R* and *S* with *R a* = *σρ*(*a*) *R* and *S a* = *ρσ*(*a*) *S*. The second one follows from the first, because charges that are far apart can be exchanged (V1).
1. *E*(*x*) = *ρ*(*R*\* *σ*(*x*) *R*) is a conditional expectation from *M* onto *ρ*(*M*).
2. Let *q* be the largest projection with *E*(*q*) = 0. For a unitary *u* in *ρ*(*M*) we have *E*(*uqu*\*) = *u E*(*q*) *u*\* = 0. So *q* commutes with *ρ*(*M*). Since *ρ* is irreducible, *q* is 0 or 1. It is not 1, since *E*(1) = 1. So *q* = 0.
3. Hence *E*(*SS*\*) is not zero, and so *R*\* *σ*(*S*) is not zero.

By a lemma of Longo and Roberts, *ρ* and *σ* are then conjugate to each other, and the dimension *d* is finite. ∎ *(In the picture, the number in 3 is the amplitude 1/d with which a charge changes its partner.)*

## Line 3. Finitely many kinds *(C1, V3)*

Take a ball. How many different kinds of charge can sit in it, if the state on a flat side around the ball differs from the vacuum there by at most a relative entropy *c*?
1. The total charge of the ball can be read off (V3 lists it among the few things that both sides share). In the vacuum it fluctuates, because pairs come and go across the edge. The world as a whole is neutral, so the uncertainty of this label is part of the entropy of the ball. **By C1 that entropy is finite.** So some label *x* has a probability *w* above zero.
2. Now put a charge of kind *i* into the ball. With probability *w* the label is then "*x* and *i*".
3. The state differs from the vacuum by at most *c*. **So the vacuum itself must show the label "*x* and *i*"** with a probability of at least *r* = exp(−(*c* + ln 2)/*w*).
4. **Each label is counted only a limited number of times.** If the charges have hidden states, "*x* and *i*" is not one label but a short list, and lists of different kinds can overlap. But a label *y* is on the list of *i* only if *i* is contained in "*y* and the opposite of *x*". This has *d*ₓ·*d*ᵧ hidden states, and each such *i* takes at least *d*ᵧ/*d*ₓ of them. So there are at most *d*ₓ² of them, whatever *y* is (Gemini, turn 88). All probabilities add up to at most one. **So there are at most *d*ₓ²/*r* kinds.** ∎

**Two shortcuts that fail.**
- "There are at most exp(*c*) states that can be told apart." The vacuum itself is full of all kinds of charge, and with many kinds nothing stands out. This is Casini's answer to the old species puzzle.
- "A bound *c* alone is enough." If charge could take any value and were spread smoothly, there would be a continuum of kinds with small *c*. But then the entropy of the label has no limit. **C1 is needed.**

**A by-product:** charges that fit into a bounded region come in separate kinds, never in a continuum.

## Line 4. A kind of charge cannot change gradually *(11, 2, 3)*

Turn a charge, or set it in motion. By step 11 this takes measurements to moved measurements and leaves the vacuum alone. It gives again a charge that fits into a bounded region, and on the moved side it differs from the vacuum by the same *c*. Is it the same kind?
1. Take a small ball that contains the charge, a larger ball around it, and a flat side with plenty of room around both. After any small motion, the charge is still in the larger ball, and the larger ball is still inside the **moved** side. The moved side differs from the vacuum by *c*, and the ball inside it never tells more. So line 3 applies to this one ball: only finitely many kinds come up, say at most *M*. *(Until turn 87 a smaller flat side stood here instead of the ball. That was wrong: two flat sides that are tilted against each other never lie inside one another. Gemini, turn 88.)*
2. Make *M* equal small steps. Among the *M* + 1 kinds on the way, two agree. Steps can be undone. **So the first kind is back after at most *M* steps, and certainly after *M*! steps.** *(Agda: `comes-back`, `certainly-back`)*
3. Every small motion is made of *M*! equal, still smaller ones. **So no motion changes the kind.** *(Agda: `no-gradual-change`)* Large motions are made of small ones. ∎

So every motion acts on the states of the charge, uniquely up to a phase. By a theorem of Bargmann the phases can be chosen so that only one thing stays open: whether a full turn is +1 or −1 (in three or more dimensions).
**No smoothness is assumed.** The argument is the same as this one: a clock hand that can only show finitely many positions cannot move at all, if every movement can be halved.

## Line 5. Antimatter *(1, 2, 4)*

Now the theorem applies. The mirror of a flat side, together with a half turn, is an operation Θ that takes every region to the opposite one. It takes each charge to its partner from line 2. That is the antiparticle.
**The same mass** is not in the theorem, but it takes only one more line. Θ turns shifts round, and it turns phases round, too. Both together leave energy and momentum as they are. By line 4 the motions of the charge are unique. So charge and partner have the same energies and momenta, and so the same mass. If Θ did not turn phases round, energies would be negative, against step 6. ∎
*Kaons:* the neutral kaon carries no charge that is kept for ever. Here Θ acts within the neutral world, and lines 2 to 4 are not even needed.

## Line 6. Exchange and the full turn *(1, 2, 4, 12)*

The theorem says: **the sign of a full turn is the sign of an exchange.** Half-integer spin gives a minus sign.
What does that mean for a shell? If the particle has a hidden label with *d* values, then the total state changes sign, but the label can take part. So at most *d* identical particles fit into one state. For *d* = 1 that is the Pauli principle in its usual form.
**The theorem does not tell us *d*.** For neutrons, measurement says *d* = 1. For quarks *d* = 3. But *d* is the same whole number everywhere and at any time. ∎

## What was loose before

| Gap | Where | Closed by |
|---|---|---|
| Finite statistics: "infinite statistics would mean infinite entropy". One sentence, no proof | 069, 4.1 | line 2, without entropy |
| Covariance of the charge | **not noticed** for steps 9 and 13. Noted for the electron in 069 | lines 3 and 4 |
| "Same mass" was taken from the theorem, which does not say it | 065 to 085 | line 5 |
| "The Pauli principle" without the hidden label *d* | two pages | line 6 |

## What the proof takes for granted

1. **The theorem of Guido and Longo** (corrected version of 1995), for three space dimensions. I know it through a helper who read the web version. For four space dimensions I have not checked it. The one open sign for a full turn is the same in every dimension from three upwards. The antiparticle needs only the mirror, so it should survive.
2. **The lemma of Longo and Roberts** in line 2, read by a helper.
3. **A charge that is irreducible for the whole world is irreducible for one side.** This is standard if the two sides together fix everything, but I have not redone it.
4. **There is a state with finite *c*.** For a charge with finite energy, Hollands and Longo (2025) give *c* ≤ 2π × size × energy/*ħ* + ln *d* + a small rest. *(Known to me from search summaries.)*
5. **Sharp regions.** With the blur of V2 all this holds for regions much larger than the blur.
6. **Gravity is weak.** Strictly speaking, everything with energy has a long-range field, that of gravity. The theorem is about matter without it. A sign cannot change a little, so step 13 survives a weak disturbance. For the equal mass I rely on the first order.
7. **Exact symmetry.** If the mirror of line 5 keeps energy and momentum only up to a small error, the two masses differ by no more than that error (Gemini, turn 94). That this error is as small as the one for boosts has not been shown.

Checks: `verification/probes_opus/t087_steps_9_and_13.py` (16/16) and `proofs/agda/Opus/Kinds.agda`. They test single lines in small models. They do not replace the proof.
