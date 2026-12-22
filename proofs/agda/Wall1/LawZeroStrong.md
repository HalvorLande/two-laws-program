# Law 0 · Strengthened so that flat growth is excluded

22 December 2026 · [Agda module](LawZeroStrong.agda) · Follows [Law 0, stated formally](LawZero.md) · Used in [Paper 1](../../../papers/paper_1_the_law_of_appearance.tex#L167), §1.4

**The flat history already meets Law 0 as first formalized, because its measures belong to nobody.** The rules that compare the two laboratories sit in an external rule book. The strengthened law keeps the sentence and fixes one word. A measure is *living* when it can itself be held, and so be measured in turn:

> Whatever one viewpoint holds, any other can come to hold every yes/no measure on it, and apply it without outside help.

The motive comes from Law 0 itself. If nothing actual lies outside all viewpoints taken together, the measures that relate the viewpoints must also appear to someone. This is still a new premise. Laws 1 and 2 do not imply it.

## The definition

[`Law0⁺`](LawZeroStrong.agda#L326) is the earlier [`Law0`](LawZero.agda#L119) plus two parts.

- [`Holdings`](LawZeroStrong.agda#L301): what each viewer holds. Every held type is finite and has a point. At any one moment there is a largest size.
- [`Living`](LawZeroStrong.agda#L317): on every lawful history, for two different viewers, whatever the first holds, the second later holds all yes/no measures on it. Nobody is ever finally left with nothing.

The demand does not depend on [how either type is presented](LawZeroStrong.agda#L77), as Law 1 requires.

## What it forces

These hold in any world that meets the law, on every lawful history.

| Result | Meaning |
| --- | --- |
| [`flat-excluded`](LawZeroStrong.agda#L452) | The flat small types never meet it, for any choice of viewers, sights, turns, claims or owners. |
| [`no-limit`](LawZeroStrong.agda#L426) | Neither do types below any fixed size. The four-entry table that met the [one-round demand](LawZero.md#what-the-flat-history-does-not-meet) fails one round later. |
| [`products`](LawZeroStrong.agda#L355), [`sums`](LawZeroStrong.agda#L364) | Every dependent product and every dependent sum of held types is held later, with its computation rule. The type of the answer may vary with the question. |
| [`no-self`](LawZeroStrong.agda#L70), [`incomplete`](LawZeroStrong.agda#L387) | Nothing can hold all the measures on itself. So no moment is complete: some measure on something held is held by nobody yet. |
| [`never-stops`](LawZeroStrong.agda#L373) | The state always changes again. Stasis is excluded too. |

The demand mentions only yes/no answers. General answer types follow because held types are finite and keep growing. The converse is [immediate](LawZeroStrong.agda#L405): wherever two answers can be told apart, products already supply the measures. So the new clause asks for no more than it forces.

## What it cannot force

**Informative loops.** Every loop in a finite held type [is trivial](LawZeroStrong.agda#L400). This uses only finiteness. No further strengthening helps while each held type stays finite.

**A right to replay.** Everyone comes to hold a type with room for a record of any batch of calls. The law does not say that everyone learns what happened. [Two orders of turns](LawZeroReplay.md) in the same world show the difference.

## It is consistent, and Law 2 pays

[`Growing`](LawZeroStrong.agda#L693) has [the same lawful histories](LawZeroStrong.agda#L751) as the flat model, event for event. Only the types differ. They start from [Unit alone](LawZeroStrong.agda#L480). Each new type consists of the yes/no measures on the previous one, so the sizes run 1, 2, 4, 16, 65,536 and so on. The laboratories own them in turn: each one's newest type holds the measures on the other's.

The new types are not simply granted. The existing [two-regime selector](TwoRegimes.agda) is given the demand as its ledger, and offers a seal with a package of $k$ new types for any $k$. It selects [exactly one type per act](LawZeroStrong.agda#L680), with [either bit](LawZeroStrong.agda#L677). The ledger [never clears](LawZeroStrong.agda#L649). In this world every act is therefore a required repair, and open choice survives as a tie between two equally good repairs.

[`contrast`](LawZeroStrong.agda#L762) puts both readings side by side. On one and the same history, the flat types never have general products, while each product of the growing types is held later.

## Limits

- The products and sums are finite tables. One rule that works uniformly across contexts, with substitution, is not derived. That part of [Wall 1](Independence.md#what-self-containment-buys) stays open.
- A bare record of events cannot fail the strengthened law. What fails is that record together with what is said to be held. The flat events also admit the growing types.
- "Held" means available as a type, as in the flat model. It does not mean stored. Writing down one measure on the type of size 65,536 takes 65,536 bits, while an act writes one. The selector charges one unit per type, not per bit. A cost in bits would be a separate quantitative contract.
- The selector compares packages of these types only. It was not offered other ways to meet the demand.
- What can be seen at one glance keeps its fixed capacity. What can be held has no fixed bound, only a bound at each moment.
- Nothing here concerns spacetime, interference, gravity or $M_{10}$, or whether the common state is experiential.

## Checks

```powershell
agda --transliterate --safe --without-K --no-libraries -i proofs/agda proofs/agda/Wall1/LawZeroStrong.agda
```

Checked with Agda 2.8.0, also with `--ignore-interfaces --warning=error --inversion-max-depth=150`. There are no postulates. Nine altered copies were rejected, among them: new types that do not grow, one laboratory owning everything, repairs that may misquote, and packages that add nothing.
