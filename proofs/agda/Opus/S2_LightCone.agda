{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 13. The steps of the light cone argument that are pure logic.
--
--   no-return   if some change of viewpoint turns a displacement into its opposite,
--               it cannot lie between "before" and "after" (no rotating worlds,
--               and nothing outside the light cone)
--   no-reach    if every speed can be added, and a finite viewpoint reaches only
--               finitely far, then nothing at all is reached (no world without a limit)
--   no-share    endlessly many alike and separate ranges of speed cannot share
--               finitely many links (no net without a preferred speed)
module Opus.S2_LightCone where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +suc; +comm; +assoc)

-- ---------------------------------------------------------- before and after

record Order : Set₁ where
  field
    D : Set                         -- displacements between two events
    opposite : D → D
    Change : Set                    -- changes of viewpoint
    act : Change → D → D
    Before : D → Set
    -- no viewpoint is preferred: all of them agree on what came before
    agree : ∀ g p → Before p → Before (act g p)
    -- what is settled before is not settled after
    one-way : ∀ p → Before p → Before (opposite p) → ⊥

module _ (O : Order) where
  open Order O

  no-return : ∀ p → (Σ Change λ g → act g p ≡ opposite p) → Before p → ⊥
  no-return p (g , e) b = one-way p b (move e (agree g p b))
    where
    move : ∀ {x y} → x ≡ y → Before x → Before y
    move refl b = b

-- ---------------------------------------------------------------- finite reach

private
  self : ∀ a n → suc (n + a) ≡ n → ⊥
  self a zero ()
  self a (suc n) q = self a n (cong pred q)

-- Reached t x: something that happened t moments ago, at distance x, can be known.
-- To change speed by one unit moves it by t.
record Reach : Set₁ where
  field
    Reached : Nat → Nat → Set
    any-speed : ∀ t x → Reached t x → Reached t (t + x)
    limit : Nat → Nat
    finite : ∀ t x → Reached t x → x ≤ limit t

module _ (R : Reach) where
  open Reach R

  again : ∀ n t x → Reached t x → Reached t (n * t + x)
  again zero t x r = r
  again (suc n) t x r = move (sym (+assoc t (n * t) x)) (any-speed t (n * t + x) (again n t x r))
    where
    move : ∀ {y z} → y ≡ z → Reached t y → Reached t z
    move refl r = r

  no-reach : ∀ t x → Reached (suc t) x → ⊥
  no-reach t x r with finite (suc t) _ (again (suc (limit (suc t))) (suc t) x r)
  ... | k , p = self (t + (n * t + x + k)) n (trans (sym shape) p)
    where
    n = limit (suc t)
    many : ∀ m → m * suc t ≡ m + m * t
    many zero = refl
    many (suc m) = cong suc (trans (cong (t +_) (many m))
      (trans (sym (+assoc t m (m * t))) (trans (cong (_+ m * t) (+comm t m)) (+assoc m t (m * t)))))
    -- (suc n) * suc t + x + k  =  suc (n + rest)
    shape : suc n * suc t + x + k ≡ suc (n + (t + (n * t + x + k)))
    shape = cong suc (trans (cong (λ z → t + z + x + k) (many n)) (rearrange t n (n * t)))
      where
      rearrange : ∀ a b c → a + (b + c) + x + k ≡ b + (a + (c + x + k))
      rearrange a b c =
        trans (cong (λ z → z + x + k) (trans (sym (+assoc a b c)) (trans (cong (_+ c) (+comm a b)) (+assoc b a c))))
          (trans (cong (_+ k) (+assoc b (a + c) x))
            (trans (+assoc b (a + c + x) k)
              (cong (b +_) (trans (cong (_+ k) (+assoc a c x)) (+assoc a (c + x) k)))))

-- ----------------------------------------------------------------- fair shares

-- m: what one range of speeds holds. n separate and alike ranges hold n * m.
no-share : ∀ total m → (∀ n → (n * m) ≤ total) → m ≡ 0
no-share total zero f = refl
no-share total (suc m) f with f (suc total)
... | k , p = absurd (self (m + rest total + k) total (trans (sym shape) p))
  where
  absurd : {A : Set} → ⊥ → A
  absurd ()
  rest : Nat → Nat
  rest n = n * m
  many : ∀ n → n * suc m ≡ n + n * m
  many zero = refl
  many (suc n) = cong suc (trans (cong (m +_) (many n))
    (trans (sym (+assoc m n (n * m))) (trans (cong (_+ n * m) (+comm m n)) (+assoc n m (n * m)))))
  shape : suc total * suc m + k ≡ suc (total + (m + rest total + k))
  shape = cong suc (trans (cong (λ z → m + z + k) (many total))
    (trans (cong (_+ k) (trans (sym (+assoc m total (rest total))) (trans (cong (_+ rest total) (+comm m total)) (+assoc total m (rest total)))))
      (+assoc total (m + rest total) k)))
