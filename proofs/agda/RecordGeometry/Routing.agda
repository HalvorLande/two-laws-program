{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Routing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)

module Orbit (Site : Type₀) (s : Site → Site) where
  power : ℕ → Site → Site
  power zero x = x
  power (suc n) x = s (power n x)

  slide : ∀ n x → power n (s x) ≡ s (power n x)
  slide zero x = refl
  slide (suc n) x = cong s (slide n x)

  powers-commute : ∀ m n x → power m (power n x) ≡ power n (power m x)
  powers-commute zero n x = refl
  powers-commute (suc m) n x =
    cong s (powers-commute m n x) ∙ sym (slide n (power m x))

  -- Witnessed reachability (zero steps allowed), no chosen origin or period.
  Transitive = (x y : Site) → Σ[ n ∈ ℕ ] power n x ≡ y
  Relation = Site → Site → Type₀

  Functional : Relation → Type₀
  Functional R = ∀ x y z → R x y → R x z → y ≡ z

  Inhabited : Relation → Type₀
  Inhabited R = Σ[ x ∈ Site ] Σ[ y ∈ Site ] R x y

  Interchange : Relation → Type₀
  Interchange R = ∀ x y → R x y → R (s x) (s y)

  -- A request is delivered after either ordering, with every declared
  -- test agreeing. Tests have to distinguish the sites to infer equality.
  module Delivery (Test Answer : Type₀) (read : Site → Test → Answer)
                  (separates : ∀ u v → (∀ t → read u t ≡ read v t) → u ≡ v) where
    common : (R : Relation) →
             (∀ x y → R x y → Σ[ z ∈ Site ] R (s x) z ×
                 ((t : Test) → read z t ≡ read (s y) t)) → Interchange R
    common R deliver x y p with deliver x y p
    ... | z , q , agrees = subst (R (s x)) (separates z (s y) agrees) q

  -- Equality of behavior on outputs. No identification of witnesses
  -- of R or uniqueness of the exponent is claimed.
  Graph : Relation → ℕ → Type₀
  Graph R n = (∀ x → R x (power n x)) × (∀ x y → R x y → power n x ≡ y)

  realize : ∀ R n → Graph R n → ∀ x y → power n x ≡ y → R x y
  realize R n (run , _) x y e = subst (R x) e (run x)

  fixed-power : ∀ n → Graph (λ x y → power n x ≡ y) n
  fixed-power n = (λ x → refl) , (λ x y e → e)

  converse : ∀ R n → Graph R n → Functional R × Interchange R
  converse R n (run , exact) =
    (λ x y z p q → sym (exact x y p) ∙ exact x z q) ,
    (λ x y p → subst (R (s x)) (slide n x ∙ cong s (exact x y p)) (run (s x)))

  witness : ∀ R n → Graph R n → Site → Inhabited R
  witness R n (run , _) x = x , power n x , run x

  advance : ∀ R → Interchange R → ∀ x y → R x y →
            ∀ m → R (power m x) (power m y)
  advance R step x y p zero = p
  advance R step x y p (suc m) = step _ _ (advance R step x y p m)

  module Cyclic (reach : Transitive) where
    -- One successful call suffices. Propagate it along the old route.
    classify : ∀ R → Functional R → Inhabited R → Interchange R →
               Σ[ n ∈ ℕ ] Graph R n
    classify R single (x , y , p) step with reach x y
    ... | n , path = n , run , (λ u v q → single u _ v (run u) q)
      where
      start : R x (power n x)
      start = subst (R x) (sym path) p

      run : (u : Site) → R u (power n u)
      run u with reach x u
      ... | m , walk = subst (λ v → R v (power n v)) walk
        (subst (R (power m x)) (powers-commute m n x) (advance R step x _ start m))

    module Two (R T : Relation)
               (fr : Functional R) (ir : Inhabited R) (sr : Interchange R)
               (ft : Functional T) (it : Inhabited T) (st : Interchange T) where
      -- Given either first step, both orders can be completed together.
      square : ∀ x y z → R x y → T x z → Σ[ w ∈ Site ] T y w × R z w
      square x y z p q with classify R fr ir sr | classify T ft it st
      ... | m , runR , exactR | n , runT , exactT =
        power n y , runT y , subst (R z) same (runR z)
        where
        same : power m z ≡ power n y
        same = cong (power m) (sym (exactT x z q)) ∙ powers-commute m n x
             ∙ cong (power n) (exactR x y p)

      commute : ∀ x y z u v → R x y → T y u → T x z → R z v → u ≡ v
      commute x y z u v p a q b with square x y z p q
      ... | w , c , d = ft y u w a c ∙ fr z w v d b
