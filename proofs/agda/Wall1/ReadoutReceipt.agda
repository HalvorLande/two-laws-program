{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutReceipt where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (Lookup; add; _×_; split; result)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CompositionSyntax using (here; up; cut; one; drop; under)
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
open S using (_≈_; _↠_; via; same; by-eq; back; forward; respect; stop; step; stay; move)

open import Wall1.ReflectProbe using (observe)

-- The syntax in Instance::transport_goal and transported_type in
-- experiments/pen-unit-audit/src/proof.rs. T is the carrier, l the
-- original left endpoint and r the endpoint certified by the instance.
-- The right endpoint occurs in the type, not in the proof term.
private variable
  V W : Set
  L : Lookup V
  T U l r F d B : KTm V

predicate : KTm V → KTm V
predicate T = k-pi T (k-sort 0)

at-fresh : KTm V → KTm (Lift V)
at-fresh l = k-app here (up l)

claim : KTm V → KTm V → KTm V → KTm V
claim T l r = k-pi (predicate T) (k-pi (at-fresh l) (up (at-fresh r)))

proof : KTm V → KTm V → KTm V
proof T l = k-lam (predicate T) (k-lam (at-fresh l) here)

half : KTm V → KTm V → KTm V → KTm V
half T l F = k-app (proof T l) F

run : KTm V → KTm V → KTm V → KTm V → KTm V
run T l F d = k-app (half T l F) d

arrow : KTm V → KTm V → KTm V
arrow A B = k-pi A (up B)

-- Even before any authorization for conversion, the original term
-- checks at the reflexive source and the desired type is well formed.
formed : Strict L T (k-sort 0) → Strict L (predicate T) (k-sort 1)
formed t = D.pi t (D.type same) same

fresh : ∀ {T : KTm V} → Strict L l T →
        Strict (add L (predicate T)) (at-fresh l) (k-sort 0)
fresh d = D.app (D.var same same) (D.wk d) same

source : Strict L T (k-sort 0) → Strict L l T → Strict L (proof T l) (claim T l l)
source t a = D.lam (formed t) (D.lam (fresh a) (D.var same same) same) same

target : Strict L T (k-sort 0) → Strict L l T → Strict L r T → Strict L (claim T l r) (k-sort 1)
target t a b = D.pi (formed t) (D.pi (fresh a) (D.wk (fresh b)) same) same

private
  pi-right : ∀ {A : KTm V} {B C} → B ≈ C → k-pi A B ≈ k-pi A C
  pi-right = respect (S.pi (stay _))

  cancel-up : ∀ {a b : KTm V} → up a ≈ up b → a ≈ b
  cancel-up {a = a} {b} p = via (by-eq (sym (drop k-unit a)))
    (via (move (one k-unit) p) (by-eq (drop k-unit b)))

  -- A type for the inner variable is a conversion of its binder.
  inferred : Strict L (proof T l) B → claim T l l ≈ B
  inferred (D.lam _ (D.lam _ (D.var h e) k) j) =
    via (pi-right (via (pi-right (via h e)) k)) j

-- A stock check against the nonreflexive type works exactly at
-- stock-equal endpoints. UPA-1 supplies the separate conversion rule.
requires : Strict L (proof T l) (claim T l r) → l ≈ r
requires h = cancel-up (observe bound (cancel-up (snd (split (snd (split (inferred h)))))))

permits : Strict L T (k-sort 0) → Strict L l T → l ≈ r → Strict L (proof T l) (claim T l r)
permits t d e = D.change (source t d)
  (pi-right (pi-right (respect (S.ren free) (app-cong same (respect (S.ren free) e)))))

plug : ∀ (F l : KTm V) → cut F (at-fresh l) ≡ k-app F l
plug F l = cong (k-app F) (drop F l)

apply-type : ∀ (F l r : KTm V) →
  cut F (k-pi (at-fresh l) (up (at-fresh r))) ≡ arrow (k-app F l) (k-app F r)
apply-type F l r = cong₂ k-pi (plug F l) (trans (under (one F) (at-fresh r)) (cong up (plug F r)))

private
  partial-type : Strict L (half T l F) B → arrow (k-app F l) (k-app F l) ≈ B
  partial-type {l = l} {F = F} (D.app f _ q) =
    via (by-eq (sym (apply-type F l l))) (snd (result {x = F} (inferred f) q))

-- A fixed predicate, even a dependent one, has a strictly weaker
-- condition. Every possible result type is convertible to F(l).
run-type : Strict L (run T l F d) B → k-app F l ≈ B
run-type {l = l} {F = F} {d = d} (D.app f _ q) =
  via (by-eq (sym (drop d (k-app F l)))) (snd (result {x = d} (partial-type f) q))

specialize : Strict L T (k-sort 0) → Strict L l T → Strict L F (predicate T) →
             Strict L (half T l F) (arrow (k-app F l) (k-app F l))
specialize {l = l} {F = F} t a f = D.app (source t a) f (by-eq (apply-type F l l))

deliver : Strict L T (k-sort 0) → Strict L l T → Strict L F (predicate T) →
          Strict L d (k-app F l) → k-app F l ≈ k-app F r → Strict L (run T l F d) (k-app F r)
deliver {l = l} {F = F} {d = d} t a f b e = D.app (specialize t a f) b
  (via (by-eq (drop d (k-app F l))) e)

-- For any predicate, the specialized term still records the source
-- type of its incoming evidence in the remaining lambda annotation.
once : ∀ (T l F : KTm V) → half T l F ≈ k-lam (k-app F l) here
once T l F = via (forward (step (S.beta (stay _) (stay F)) stop))
  (by-eq (cong (λ t → k-lam t here) (plug F l)))

-- Both source annotation and predicate disappear after the second
-- beta. Reduction needs no typing assumption on arbitrary raw terms.
twice : ∀ (T l F d : KTm V) → run T l F d ↠ d
twice T l F d = step (S.app (S.beta (stay _) (stay F)) (stay d))
  (step (S.beta S.var (stay d)) stop)

-- Reindexing the exact receipt commutes with weakening at each binder.
proof-sub : ∀ (σ : Sub V W) T l →
            subst σ (proof T l) ≡ proof (subst σ T) (subst σ l)
proof-sub σ T l = cong (λ a → k-lam (predicate (subst σ T)) (k-lam (k-app here a) here))
  (under σ l)

claim-sub : ∀ (σ : Sub V W) T l r →
            subst σ (claim T l r) ≡ claim (subst σ T) (subst σ l) (subst σ r)
claim-sub σ T l r = cong (k-pi (predicate (subst σ T)))
  (cong₂ k-pi (cong (k-app here) (under σ l))
    (trans (under (lift-sub σ) (at-fresh r)) (cong (up ∘ k-app here) (under σ r))))

run-sub : ∀ (σ : Sub V W) T l F d →
          subst σ (run T l F d) ↠ subst σ d
run-sub σ T l F d = S.under (S.plug (λ x → stay (σ x))) (twice T l F d)
