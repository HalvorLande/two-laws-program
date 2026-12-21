# What does a seal actually hide?

**The construction body can be private even when its operation is public.** In the companion calculus, opacity enforces a chosen export policy. The depth-two trace theorem leaves that choice open. This is the last finite access test for [Paper 1 v1.2.0, Technical Postscript 3b](https://github.com/HalvorLande/two-laws-program/blob/v1.2.0/papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L400).

## One test at each of two levels

[SealingWitness.Policy](../../../verification/paper1_two_regimes/companion/SealingWitness.agda) imports the pinned companion types. Given any `AdmissibleRawExtension B e` and new policy $p$, `retain` constructs an inhabitant of the same record over `set p`. All three typing families are reused. In particular one can vary just the algebraic export decision while keeping the raw structural clauses and trace export unchanged.

This is a limitation of that **record**. The fields for sealing, opacity and policy soundness store types. They do not demand inhabitants of conditions computed from the policy. The construction does not license arbitrary changes to an existing semantic seal. Compare the companion's `Metatheory/RawStructuralSyntax.agda` lines 39–49, `RawStructuralTyping.agda` lines 135–171, and the paper [*Toward Coherence Depth Two*](https://doi.org/10.5281/zenodo.20235005), under “States, extensions, and public signatures”. There the declaration supplies $\sigma$, and a monotone state preserves its earlier public judgments.

[OpaqueAccess](OpaqueAccess.agda) asks what clients can do after a policy has been specified. Let $s_0=(2\times2,r,q)$, with $r(v,b)=v$ and $q(v,b)=(v,\neg b)$. A receiver has an abstract type, those operations, and the mere fact of being a copy of $s_0$. The receiver even knows the complete isomorphism class. It has no chosen coordinates. Let $u$ be the reference site.

* `chart` and `loop` use univalence to make the flip a path of this very interface. For **any** uniform Boolean reader $F$, `invariant` and `factors` give $F_u(v,b)=a(v)$. Conversely `realize` and `complete` give every such reader. No word-length bound or specific syntax of clients occurs here.
* `rigid` proves that a uniformly chosen global operation on the old interface must commute with the flip.
* For the enlarged input $(s,g)$, `keep` preserves every old reader. `use` applies the public reader after the named command. The implementation $g(v,b)=(b,[v=b])$ exposes the second coordinate. `sibling` and `covariant` prove transport of the parameter and every uniform client across the original flip. This is a path between **marked** presentations.
* `no-forgetting` refutes any old uniform reader reproducing that second projection. Thus a receiver already promised the projection cannot be moved to the smaller API while preserving all its answers.

The two checks are complementary. The first isolates policy as an independent input to the raw record. The second gives an exact semantic consequence of one policy. We have no elaboration theorem identifying the two encodings. The eight-winner count in [Covariant](Covariant.md) uses a word grammar starting with just $r$. The uniform readers here also include arbitrary Boolean postprocessing. We do not transfer the count to that larger language.

## What this settles

The restricted regime is realizable. Its particular restriction does not follow from a trace arity of two. The full case interface already answers the old six tests. The abstract interface gives a precise way to withhold coordinates while keeping a callable operation. Neither result says that every transparent system halts or derives a physical mechanism for [Paper 2's First Cut](../../../papers/paper_2_the_great_occlusion.tex#L70).

The remaining question for structural genesis concerns the verified origin of public, universe-polymorphic operations. A useful next formal test would fix one such judgment and its admissible implementations before examining which operation the verifier cannot eliminate.

## Reproduction

Run from the project root, with the optional companion checkout for the second command.

```powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/Wall1/OpaqueAccess.agda
./verification/paper1_two_regimes/companion/check.ps1 -Repository ../coherence-depth
```

The second command checks the imported record types in the pinned Agda tree `b7672421fe6a9a5e0b950cc03c419d357d048bd4`. The companion emits pre-existing cubical indexed-match warnings. See the [full runner](../../../verification/paper1_two_regimes/README.md#reproduction-and-trust-boundary) for the rest of the suite.
