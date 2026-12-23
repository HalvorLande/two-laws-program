{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 15. Several rooms with their own edges in one whole.
--
--   same-share   two viewpoints about a lump that both can see: if in each room all alternatives
--                are alike, the lump leaves both the same share of their ways
--   two-sharp    the ring with four places: a sharp count of the first edge makes the four
--                alternatives of the crossing room alike. Its own edge needs 81 to 9. Not both
--   add-up       if each counted edge disturbs by at most e, then k edges disturb by at most k * e
module Opus.S3_TwoEdges where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; _≤_; +assoc; +comm; cancelˡ)
open import Opus.S3_OneWorld using (length)

private
  times-zero : ∀ k → k * 0 ≡ 0
  times-zero zero = refl
  times-zero (suc k) = times-zero k

  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = trans (+assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+assoc b c d))
    (trans (cong (_+ d) (+comm b c)) (+assoc c b d)))) (sym (+assoc a c (b + d))))

  times-suc : ∀ a b → a * suc b ≡ a + a * b
  times-suc zero b = refl
  times-suc (suc a) b = cong suc (trans (cong (b +_) (times-suc a b))
    (trans (sym (+assoc b a (a * b))) (trans (cong (_+ a * b) (+comm b a)) (+assoc a b (a * b)))))

  *comm : ∀ a b → a * b ≡ b * a
  *comm zero b = sym (times-zero b)
  *comm (suc a) b = trans (cong (b +_) (*comm a b)) (sym (times-suc b a))

  times-sum : ∀ a b c → (a + b) * c ≡ a * c + b * c
  times-sum zero b c = refl
  times-sum (suc a) b c = trans (cong (c +_) (times-sum a b c)) (sym (+assoc c (a * c) (b * c)))

  *assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
  *assoc zero b c = refl
  *assoc (suc a) b c = trans (times-sum b (a * b) c) (cong (b * c +_) (*assoc a b c))

  no : ∀ {n} → 0 ≡ suc n → ⊥
  no ()

  shorten : ∀ k a b → suc k * a ≡ suc k * b → a ≡ b
  shorten k zero zero eq = refl
  shorten k zero (suc b) eq = absurd (no (trans (sym (times-zero (suc k))) eq))
    where absurd : ⊥ → 0 ≡ suc b
          absurd ()
  shorten k (suc a) zero eq = absurd (no (trans (sym (times-zero (suc k))) (sym eq)))
    where absurd : ⊥ → suc a ≡ 0
          absurd ()
  shorten k (suc a) (suc b) eq = cong suc (shorten k a b (cancelˡ (suc k) _ _
    (trans (sym (times-suc (suc k) a)) (trans eq (times-suc (suc k) b)))))

-- The lump has odds p out of U. In room i it leaves W i of D i ways, and all ways are alike.
same-share : ∀ p U W₁ D₁ W₂ D₂ → W₁ * suc U ≡ p * D₁ → W₂ * suc U ≡ p * D₂ → W₁ * D₂ ≡ W₂ * D₁
same-share p U W₁ D₁ W₂ D₂ one two = shorten U _ _ (trans (turn W₁ D₂ one) (trans (cong (p *_) (*comm D₁ D₂)) (sym (turn W₂ D₁ two))))
  where
  turn : ∀ W D {E} → W * suc U ≡ p * E → suc U * (W * D) ≡ p * (E * D)
  turn W D {E} eq = trans (sym (*assoc (suc U) W D)) (trans (cong (_* D) (trans (*comm (suc U) W) eq)) (*assoc p E D))

four-of-25 : 16 + 4 + 4 + 1 ≡ 5 * 5
four-of-25 = refl

four-of-100 : 81 + 9 + 9 + 1 ≡ 10 * 10
four-of-100 = refl

settled : 3 * 3 + 4 * 4 ≡ 5 * 5
settled = refl

-- w and v: the odds of the first two alternatives of the crossing room, in some unit
two-sharp : ∀ w v → w ≡ v → suc w * 9 ≡ suc v * 81 → ⊥
two-sharp w .w refl eq with shorten w 9 81 eq
... | ()

-- an edge comes with its disturbance and the proof that this is at most e
total : ∀ {e} → List (Σ Nat λ x → x ≤ e) → Nat
total [] = 0
total ((x , _) ∷ xs) = x + total xs

add-up : ∀ e (edges : List (Σ Nat λ x → x ≤ e)) → total edges ≤ (length edges * e)
add-up e [] = 0 , refl
add-up e ((x , d , p) ∷ xs) with add-up e xs
... | c , q = d + c , trans (swap x (total xs) d c) (cong₂ _+_ p q)
