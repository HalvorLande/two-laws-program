# Law 0 · Stated formally and tested on the flat history

21 December 2026 · [Agda module](LawZero.agda) · Tests [Paper 1](../../../papers/paper_1_the_law_of_appearance.tex#L155), §1.4 · Builds on [Independence](Independence.md)

**The flat history already satisfies Law 0.** Under both selection policies it has finite viewpoints, compulsory comparisons between them and open choices on every lawful history. It still has no small products, no small sums and no informative loop at any positive stage ([`still-flat`](LawZero.agda#L581)). So Law 0 as worded does not exclude the countermodel it was introduced to exclude.

## The definition

A *world* is what Laws 1 and 2 hand over: states, acts, one bit written per act, and which acts are lawful in which state. In the flat world an act is lawful exactly when it is eligible in the original model. Law 0 is then a property any world can have or lack. It asks for at least two viewers, each seeing a function of the one common state, with a capacity that never grows.

| Words of Law 0 | Formal requirement | How the flat history meets it |
| --- | --- | --- |
| *undivided actuality contracts into finite viewpoints* | [`FiniteViewpoints`](LawZero.agda#L74). Nobody is blind. Everyone, on their own turn and arbitrarily late, misses a difference that later decides which acts are lawful. Together, over time, the viewers miss nothing. | Two laboratories take turns. The one acting sees two bits. The other sees nothing. |
| *sets living measures among them* | [`LivingMeasures`](LawZero.agda#L92). For any two viewers, arbitrarily late and on every history, the second must repeat what the first wrote or cannot act. No event is ever finally beyond checking. A misquotation can always be uttered. | Each act must quote the other laboratory's last bit [at once](LawZero.agda#L392), and one older bit. Every old bit [comes round again](LawZero.agda#L412) forever. |
| *plays out open choices* | [`OpenChoices`](LawZero.agda#L107). At every point the other bit was also lawful, the two histories never meet again, and every viewer chooses again and again. | Either bit is eligible at every step, and the log keeps it. |

Two further facts answer likely objections. No viewer with a [fixed memory](LawZero.agda#L614), even one that reads the whole record, can keep apart all histories with different lawful futures. So hiding does not depend on the chosen sights. The comparisons also [survive private codes](LawZero.agda#L619): if each viewer reports in its own code, [one shared event](LawZero.agda#L634) fixes the translation between them.

## The definition is not empty

Each control below fails the named clause for **every** choice of viewers, sights, turns and claims.

| Control world | Clause that fails |
| --- | --- |
| [Unchecked](LawZero.agda#L135): any act is always lawful | `LivingMeasures` |
| [Clockwork](LawZero.agda#L146): only one act exists | `OpenChoices` |
| [Relay](LawZero.agda#L157): quote the last bit, then write either bit | `FiniteViewpoints` |

## What the flat history does not meet

Three stronger demands do exclude it. None is in the wording of Law 0. [Strengthened Law 0](LawZeroStrong.md) repeats the second demand without end and proves what follows.

| Demand | Result | What it would cost |
| --- | --- | --- |
| Every old event is rechecked within one common deadline | [Fails](LawZero.agda#L681) | Auditing $n$ unit receipts within $D$ slots takes at least $\lceil n/D\rceil$ lanes ([A62](../../../verification/probes_a/a62.md)). No fixed number of lanes meets this on a growing record. |
| A viewer stores its four one-bit operations, with application, in one of its own small types | [Fails at every stage](LawZero.agda#L709) | A discrete four-entry table [already suffices](Independence.md#what-self-containment-buys). This alone does not force general products. |
| A reader of the single lamp notices something on every history | [Fails](LawZero.agda#L717) | Needs a rule about which path is actual ([A48](../../../verification/probes_a/a48.md)). |

## Consequences for the papers

Five passages did not hold for this formalization. They were corrected on 22 December 2026.

| Passage | It said | It now says |
| --- | --- | --- |
| [Paper 1, abstract](../../../papers/paper_1_the_law_of_appearance.tex#L96) | Once the activation enters, the architecture of Papers 2–5 "snap[s] into place" | Law 0 names what a shared world needs in addition |
| [Paper 1, §1.4](../../../papers/paper_1_the_law_of_appearance.tex#L150) | One flat, "private", "uncalibrated" stream shows what is missing | Separate countermodels each show a different gap |
| [Paper 1, §1.4](../../../papers/paper_1_the_law_of_appearance.tex#L152) | The architecture "locks tightly into place" | The three moves do not produce it by themselves |
| [Paper 1, §1.4](../../../papers/paper_1_the_law_of_appearance.tex#L168) | The countermodels establish which three ingredients are missing | They do not. That these three are needed is a proposal |
| [Paper 00](../../../papers/paper_00_overview_guide.tex#L259) | The countermodel has "no compulsory cross-viewpoint comparisons" | Claim removed |

Paper 1's [scope box](../../../papers/paper_1_the_law_of_appearance.tex#L170) already agreed with the result. It says the clauses do not replace the quantitative contracts.

## Limits

- This is one reading of the three clauses. A different formal reading could exclude the flat history. It would have to say which further requirement does so, as the table above does for three candidates.
- Reports are single bits, so calibration here means agreeing on a code. Rods, gains, carrier rank and wave propagation from Paper 2 are not represented.
- The result concerns small types. It neither derives nor refutes any physical claim. That the flat model has no spacetime is Paper 1's own description of it.
- "Actuality" enters only as one common state that the viewers jointly exhaust. Nothing here bears on whether that state is experiential.

## Replay

```powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/Wall1/LawZero.agda
```

Checked with Agda 2.8.0, also with `--ignore-interfaces --warning=error --inversion-max-depth=150`. There are no postulates.
