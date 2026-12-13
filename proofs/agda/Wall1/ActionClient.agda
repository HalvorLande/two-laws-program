{-# OPTIONS --safe --without-K #-}

module Wall1.ActionClient where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; trans; sym; cong; subst)
import Wall1.DependentReplay as R

-- Fixed endpoints. The open predicate F is small. The result is a
-- function, with no element of F x required to ask for that function.
-- Only the external metatheory quantifies over the family of tests.
module At {A : Set} (x y : A) where
  Arrow : (A → Set) → A → Set
  Arrow F z = F x → F z

  launch : (F : A → Set) → Arrow F x
  launch F v = v

  ask : R.Run x y → (F : A → Set) → Arrow F y
  ask r F = r (Arrow F) (launch F)

  -- This one class of squares suffices. Naturality over all small
  -- predicates would also include the path family, which is not used
  -- for the calculation.
  Evaluates : R.Run x y → Set₁
  Evaluates r = ∀ F (v : F x) → r F v ≡ ask r F v

  from-natural : (r : R.Run x y) → R.Natural r → Evaluates r
  from-natural r n F v = n (Arrow F) F (λ _ g → g v) (launch F)

  -- Under the law, a separate operator producing the answer functions
  -- is exactly as powerful on supplied inputs as the original comparison.
  module Test (r s : R.Run x y) (er : Evaluates r) (es : Evaluates s) where
    blind : ∀ F v → ask r F v ≡ ask s F v → r F v ≡ s F v
    blind F v e = trans (er F v) (trans e (sym (es F v)))

    complete : ∀ F v → r F v ≡ s F v → ask r F v ≡ ask s F v
    complete F v e = trans (sym (er F v)) (trans e (es F v))

    split : ∀ F v → ¬ (r F v ≡ s F v) → ¬ (ask r F ≡ ask s F)
    split F v ne e = ne (blind F v (cong (λ g → g v) e))

    -- All such tests, as a scheme, determine the extracted path if
    -- the anchored equality family is available in the metatheory.
    same-path : (∀ F v → ask r F v ≡ ask s F v) → R.extract r ≡ R.extract s
    same-path ok = blind (x ≡_) refl (ok _ _)

  -- Any input supplied by a section of the fixed client family is
  -- transported to the endpoint value. This only needs naturality out
  -- of a constant family. It holds even if the carrier has many loops.
  section : (r : R.Run x y) → R.Natural r → ∀ F (s : ∀ z → F z) → r F (s x) ≡ s y
  section r n F s = n (λ _ → ⊤) F (λ z _ → s z) tt

  -- A section of the anchored arrow family that starts at the identity
  -- would determine all action values on this F. Any observed split
  -- obstructs precisely this kind of endpoint-only explanation.
  obstructs : (r s : R.Run x y) → R.Natural r → R.Natural s →
    ∀ F v → ¬ (r F v ≡ s F v) →
    (k : ∀ z → Arrow F z) → (∀ w → k x w ≡ w) → ⊥
  obstructs r s n m F v ne k start = ne (trans (sym (cong (r F) (start v)))
    (trans (section r n F (λ z → k z v))
      (trans (sym (section s m F (λ z → k z v))) (cong (s F) (start v)))))

-- For any fixed old section operation at the constructor, write L b
-- for its value there. Two possible computation proofs may vary over
-- the seeds. Supplied evidence itself may also depend on b. If its type
-- depends on b only through L b, no such generic evidence sees a split.
module Generic {A : Set} (L : A → A) (p q : ∀ b → L b ≡ b) where
  private
    naturality : {a b : A} (s : L a ≡ a) (t : L b ≡ b) (e : a ≡ b) →
      subst (λ z → L z ≡ z) e s ≡ t → R._∙_ s e ≡ R._∙_ (cong L e) t
    naturality {a} s .s refl refl = right s
      where
      right : {u v : A} (h : u ≡ v) → R._∙_ h refl ≡ h
      right refl = refl

    cancel : {a b c : A} (m n : a ≡ b) (e : b ≡ c) → R._∙_ m e ≡ R._∙_ n e → m ≡ n
    cancel refl n refl eq = trans eq (unit n)
      where
      unit : {u v : A} (h : u ≡ v) → R._∙_ h refl ≡ h
      unit refl = refl

    apd : (F : A → Set) (s : ∀ z → F z) {a b : A} (e : a ≡ b) →
          subst F e (s a) ≡ s b
    apd F s refl = refl

    change : (F : A → Set) (d : ∀ b → F (L b)) {a b : A} (e : a ≡ b) →
             subst F (cong L e) (d a) ≡ d b
    change F d refl = refl

  -- Compatibility of a homotopy L ~ id with its own components.
  triangle : ∀ b → p (L b) ≡ cong L (p b)
  triangle b = cancel _ _ (p b)
    (naturality (p (L b)) (p b) (p b) (apd (λ z → L z ≡ z) p (p b)))

  module Input (F : A → Set) (d : ∀ b → F (L b)) where
    extend : ∀ z → F z
    extend z = subst F (p z) (d z)

    agrees : ∀ b → extend (L b) ≡ d b
    agrees b = trans (cong (λ e → subst F e (d (L b))) (triangle b)) (change F d (p b))

    blind : ∀ b → subst F (p b) (d b) ≡ subst F (q b) (d b)
    blind b = sym (trans (sym (cong (subst F (q b)) (agrees b)))
                        (apd F extend (q b)))

  -- The input to the function-valued test IS generic. Its family
  -- depends additionally on the starting point, so Input does not apply.
  G : (A → Set) → A → A → Set
  G F b = At.Arrow (L b) b F

  returned : (r : ∀ b → L b ≡ b) → ∀ F b → G F b b
  returned r F b = subst (G F b) (r b) (λ v → v)

  apply : (r : ∀ b → L b ≡ b) → ∀ F b v →
          returned r F b v ≡ subst F (r b) v
  apply r F b v = law (r b) v
    where
    law : ∀ {x y} (h : x ≡ y) (w : F x) →
          subst (λ z → F x → F z) h (λ t → t) w ≡ subst F h w
    law refl _ = refl

  distinguish : ∀ F b v → ¬ (subst F (p b) v ≡ subst F (q b) v) →
                ¬ (returned p F b ≡ returned q F b)
  distinguish F b v ne e = ne (trans (sym (apply p F b v))
    (trans (cong (λ f → f v) e) (apply q F b v)))
