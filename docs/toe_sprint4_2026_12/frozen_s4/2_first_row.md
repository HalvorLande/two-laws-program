# The first row: where odds come from

**Sprint 4. Frozen in turn 23. Opus 5.6.** Attacked by Gemini in turn 18, and held. No outside physicist has checked this.

All other 39 rows of the chain stand on this one. Until turn 17 it had no proof page.

## 1. What "open" has to mean

"What is open to it is really open" (0g) can be read in two ways.

| Reading | What follows |
|---|---|
| *Bare:* the other answer was possible, too | **Nothing about how often.** Every sequence of answers is lawful *(Agda `S2_EveryRun: no-law-of-frequency`)*. Shares may swing between 1/3 and 2/3 for ever, and then every fixed price can be beaten |
| *Full:* no method can win without limit by betting on it | Odds, as below |

**The chain needs the full reading.** "Counted in bits" cannot take its place, since bits are counted from odds. That would be a circle.

## 2. The proof

> **Theorem (odds).** What is open has odds, the same in alike situations. The odds of all answers to a question add up to 1, and they mix like odds.

It rests on 0g and 2a.

1. *There are prices (0g).* What is open has prices at which no method that can be carried out, betting step by step, gets rich without limit. This alone says nothing: prices that may depend on the whole past always exist (Vovk, Takemura and Shafer 2005).
2. *The price belongs to the situation (2a).* Alike situations have the same price. Here the swinging world falls: its situations are alike, and still the price changes without a ground.
3. *The prices of all answers to one question add up to 1.* Otherwise one can win for sure.
4. *They mix.* Throw a coin and forget it. Every rule but the linear one can be beaten for sure. ∎

**How C goes on from here.** Two situations with the same prices for all questions are the same (1a). To see a difference *d* takes about 1/*d*² tries, and finitely many questions fix the rest (0c). So the states form a closed convex set in finitely many dimensions. That is where `frozen_s2/2_quantum_theory.md` begins.

## 3. What is put in

Lines 3 and 4 are derived. **Lines 1 and 2 are put in.** That there is such a thing as "how likely" is part of what 0g and 2a mean. Nothing in this project derives it from less.

**Is this one more demand?** We say no: it is what a counted clause means. A reader who counts it anyway gets 15.

**Paper 1.** The formal Law 0 there (`tie` in `LawZero.agda`) has the bare reading. It allows every sequence of answers. So the chain does not follow from the formal Law 0 as it stands.

## 4. Where it can break

1. Line 1 speaks of methods that can be carried out. With "any method whatever", no history would pass.
2. No finite past can show that a price is right. This is true of all statements about odds.

## References
- V. Vovk, A. Takemura, G. Shafer, *Defensive forecasting* (2005). *From memory*

Checks: `s2_t003_where_odds_come_from.py`, `s4_t017_second_hostile_reading.py` (part 6), `S2_EveryRun.agda`.
