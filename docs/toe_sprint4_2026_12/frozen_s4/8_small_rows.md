# Small rows, and the known theorems

**Sprint 4. Frozen in turn 23, corrected in turn 25. Opus 5.6.** Sections 1 and 2 were written in turn 9 and held in turn 10, section 4 in turn 17. No outside physicist has checked this.

## 1. Step 15: dark energy below *w* = −1

*Below −1* means: energy + pressure is negative. It rests on 2b, 6, 7 and *flow*.

1. Suppose a part of the world keeps to itself. Then it can be in its state while the rest is empty. Nothing rules this out (2b). So what holds for every state holds for this part alone.
2. The sides along a light front lie inside each other, and each has the boost as its flow (*flow*). For such sides a known theorem holds (Ceyhan and Faulkner 2018): energy density along the ray ≥ (ℏ/2π) × second slope of the openness behind the cut, for each piece of its area. It needs a state with a finite total energy along the ray.
3. If the part is the same everywhere and at all times, the openness behind the cut grows evenly. The second slope is zero. **So energy + pressure is not negative.** ∎
4. *How nearly?* In a growing room the openness *s* per volume thins out. Then energy + pressure may go below zero by about (ℏ*c*/2π) × 3*s*/*R*.

| Part of the world | How far below *w* = −1 it may be |
|---|---|
| As open as today's radiation and neutrinos | 6 × 10⁻³⁴ |
| Enough for *w* = −1.1 | needs an openness of 5 × 10¹²⁰, one part in forty of the whole edge of the room |

**So below −1 must be paid for in openness.** For every part we know of, that excludes a lasting, even dark energy below −1. For a part with more openness than all we know, it is only a bound. It is a proof for a flat room, carried over to a slowly growing one. *A newer paper says that the known theorem is not proved for all states (from a summary).*

## 2. Step 16: no extra noise

It rests on C, *cone*, J, 5, 7, *rel* and *flow*.

1. By C and *rel*, the jitter of space in the empty room is a sum over masses with positive odds. By *cone*, what jitters acts on everything alike.
2. A mass *m* adds to the noise at frequency ω only if *m* < ω, and never more than ripples without mass do, for the same strength. At the distance *c*/ω its pull is weakened by at most *e*.
3. **So the noise at ω is at most *e* × what the strength of gravity at the distance *c*/ω allows.** That strength is measured.
4. More noise would need real ripples, and they weigh (7).
5. *Equal steps of area:* then by J and step 5 some strong boost would do nothing (*flow*). That is wrong for steps above about 2 Planck areas (`frozen/8_small_errors.md`). ∎

## 3. Three notes

- **Row 1, finitely many states.** That nothing is lost is proved in `frozen_s2/2_quantum_theory.md`, section 6. That there are finitely many states is 0c with C: finitely many questions settle what one can know, so the states are density matrices of a finite size.
- ***Hole* rests on *flow*.** That the edge of a hole is warm is *flow*. In Sprint 3 this came in with step 11.
- **T and step 8** are results that nothing rests on any more.

## 4. What the known theorems take for granted

The proofs lean on known theorems. Each of them has premises, and each premise must come from a row *above* the one that uses it. In turn 9 one did not, and that was a hidden circle. So here is the whole list. A script checks it against the table.

| Row | What is taken for granted | From |
|---|---|---|
| *edge* | The answers at all places fix the whole | C |
| H | Small moves make a smooth group (Gleason, Montgomery, Zippin) | *moves* |
| *rel* | No sort of matter has odds zero in the empty state | C, (E) |
| *rel* | Inner changes can be split off (Bargmann) | H, C |
| P | No order, so no disturbance (Lüders) | C, H |
| *cone* | Double commutant (von Neumann) | C |
| *cone* | What has no totals couples to curvature only | *rel* |
| *cone* | Least power 3 for what splits light | *rel*, C |
| *cone* | What falls off slowest has no mass | C, *rel* |
| *cone* | Waves faster than light cancel | *rel*, H, P |
| 6 | A smaller side never tells more | C |
| 7 | Borchers: energy has a floor | 6 |
| 7 | Borchers: a shift takes the side into itself | H |
| 7 | Borchers: the empty state is left alone, and nothing has odds zero | H, C, (E) |
| *flow* | Half turns are moves | *rel*, X |
| *flow* | Charge can be read outside | S |
| *flow* | Each thing has finitely many inner states, and they go along with every move | C, *rel* |
| *reach* | Reeh and Schlieder: a floor for all who move | 6, *rel* |
| 9, 13 | Guido and Longo: the flow moves regions as a boost | *flow*, *rel* |
| 9, 13 | Guido and Longo: a cone reaches everything | *reach* |
| 9, 13 | Finitely many kinds | J, P |
| 9 | Hollands and Longo: finite cost | *flow* |
| 13 | One sign is open for a full turn | X |
| 15 | Ceyhan and Faulkner: flows of the sides on a light front | *flow*, 6 |
| 16 | Noise is a sum over masses | C, *rel* |
| 7b | Lovelock: energy is kept | 7 |
| 7b | A relabelled ripple is no ripple | *cone* |
| 7b | Wald, from the fourth order on: there is an action. *Known only for ripples with many quanta* | C |
| *hole* | The edge is warm | *flow* |
| T | Energy can be read far away, and is a sum over pieces | S, G, D |

*The list is our own reading of the theorems, in many cases from memory. A referee should read this table first.*

## References
- F. Ceyhan, T. Faulkner, [arXiv:1812.04683](https://arxiv.org/abs/1812.04683). *From a search summary.* A newer proof: [arXiv:2503.04651](https://arxiv.org/abs/2503.04651)

Checks: `s4_t009_a_hostile_reading.py`, `s4_t017_second_hostile_reading.py` (part 6). Gemini's: `s4_toe_t010`.
