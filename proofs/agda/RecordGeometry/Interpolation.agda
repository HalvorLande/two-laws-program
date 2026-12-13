{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Interpolation where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-comm)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-trans; ≤-+-≤; ≤-·k; ≤-+k-trans; ≤-k+-trans; ¬m<m)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs; _-_) renaming (_+_ to _+ℤ_)
open import Cubical.Data.Int.Properties using (pos0+; injPos; pos+)

-- Geometry here is the target against which the order of cuts is tested.
-- Natural durations enforce the time direction. Spatial differences can
-- be taken in either order since both absolute values are squared.
record Point : Type₀ where
  constructor pt
  field
    time x y : ℤ

open Point

square : ℕ → ℕ
square n = n · n

space² : Point → Point → ℕ
space² p q = square (abs (x q - x p)) + square (abs (y p - y q))

cone : (ℕ → ℕ → Type₀) → Point → Point → Type₀
cone R p q = Σ[ d ∈ ℕ ] ((time p +ℤ pos d ≡ time q) × R (space² p q) (square d))

Future Strict : Point → Point → Type₀
Future = cone _≤_
Strict = cone _<_

E F : ℤ → Point
E u = pt (pos 0) u (pos 0)
F v = pt (pos 5) (pos 0) v

minus3 plus3 : ℤ
minus3 = negsuc 2
plus3 = pos 3

-- Each row computes 5 units of elapsed time and 9 + 9 < 25.
cross-mm : Strict (E minus3) (F minus3)
cross-mm = 5 , refl , 6 , refl

cross-mp : Strict (E minus3) (F plus3)
cross-mp = 5 , refl , 6 , refl

cross-pm : Strict (E plus3) (F minus3)
cross-pm = 5 , refl , 6 , refl

cross-pp : Strict (E plus3) (F plus3)
cross-pp = 5 , refl , 6 , refl

private
  -- Select the endpoint on the opposite side of the origin.
  far : ℤ → ℤ
  far (pos _) = minus3
  far (negsuc _) = plus3

  gap : (u : ℤ) → 3 ≤ abs (u - far u)
  gap (pos n) = n , add-three n
    where
    add-three : (k : ℕ) → k + 3 ≡ suc (suc (suc k))
    add-three zero = refl
    add-three (suc k) = cong suc (add-three k)
  gap (negsuc n) = gap (pos (suc n))

  square-mono : {a b : ℕ} → a ≤ b → square a ≤ square b
  square-mono {a} {b} le = ≤-trans (≤-·k {k = a} le)
    (subst (_≤ square b) (·-comm a b) (≤-·k {k = b} le))

  ticks : {n : ℕ} → 9 ≤ square n → 3 ≤ n
  ticks {zero} p = Empty.rec (¬m<m {m = 0} (≤-trans (8 , refl) p))
  ticks {suc zero} p = Empty.rec (¬m<m {m = 1} (≤-trans (7 , refl) p))
  ticks {suc (suc zero)} p = Empty.rec (¬m<m {m = 4} (≤-trans (4 , refl) p))
  ticks {suc (suc (suc n))} p = gap (pos n)

  no-room : (p : Point) → Future (E (far (x p))) p → Future p (F (far (y p))) → ⊥
  no-room p (a , left , enough) (b , right , more) =
    ¬m<m {m = 5} (subst (6 ≤_) total (≤-+-≤ lower upper))
    where
    lower : 3 ≤ a
    lower = ticks {n = a} (≤-trans (square-mono (gap (x p))) (≤-+k-trans enough))
    upper : 3 ≤ b
    upper = ticks {n = b} (≤-trans (square-mono (gap (y p))) (≤-k+-trans more))
    total : a + b ≡ 5
    total = injPos (pos+ a b ∙ cong (_+ℤ pos b) (pos0+ (pos a) ∙ left) ∙ right)

no-point : (p : Point) →
  Future (E minus3) p → Future (E plus3) p →
  Future p (F minus3) → Future p (F plus3) → ⊥
no-point p left right down up = no-room p (first (x p) left right) (last (y p) down up)
  where
  first : (u : ℤ) → Future (E minus3) p → Future (E plus3) p → Future (E (far u)) p
  first (pos _) l r = l
  first (negsuc _) l r = r
  last : (v : ℤ) → Future p (F minus3) → Future p (F plus3) → Future p (F (far v))
  last (pos _) d u = d
  last (negsuc _) d u = u

-- A cut has a membership predicate on tokens. Union closure is an explicit
-- assumption about the family of restorable cuts, independent of the laws.
module Cuts (Token Cut : Type₀)
  (has : Cut → Token → Type₀)
  (join : Cut → Cut → Cut)
  (includeL : (a b : Cut) (i : Token) → has a i → has (join a b) i)
  (includeR : (a b : Cut) (i : Token) → has b i → has (join a b) i)
  (cases : (a b : Cut) (i : Token) → has (join a b) i → has a i ⊎ has b i)
  where

  infix 4 _⊆_
  _⊆_ : Cut → Cut → Type₀
  a ⊆ b = (i : Token) → has a i → has b i

  least : {a b c : Cut} → a ⊆ c → b ⊆ c → join a b ⊆ c
  least {a} {b} ac bc i h with cases a b i h
  ... | inl l = ac i l
  ... | inr r = bc i r

  interpolate : (a b c d : Cut) → a ⊆ c → a ⊆ d → b ⊆ c → b ⊆ d →
    Σ[ m ∈ Cut ] ((a ⊆ m) × (b ⊆ m) × (m ⊆ c) × (m ⊆ d))
  interpolate a b c d ac ad bc bd = join a b , includeL a b , includeR a b ,
      least {a} {b} {c} ac bc , least {a} {b} {d} ad bd

  -- The map need not be injective, or reflect lightlike comparisons.
  excludes : (f : Cut → Point) →
    ((a b : Cut) → a ⊆ b → Future (f a) (f b)) →
    ((a b : Cut) → Strict (f a) (f b) → a ⊆ b) →
    (a b c d : Cut) → f a ≡ E minus3 → f b ≡ E plus3 →
    f c ≡ F minus3 → f d ≡ F plus3 → ⊥
  excludes f preserve reflect a b c d pa pb pc pd =
    no-point (f m)
      (subst (λ q → Future q (f m)) pa (preserve a m am))
      (subst (λ q → Future q (f m)) pb (preserve b m bm))
      (subst (Future (f m)) pc (preserve m c mc))
      (subst (Future (f m)) pd (preserve m d md))
    where
    mid = interpolate a b c d
      (reflect a c (subst2 Strict (sym pa) (sym pc) cross-mm))
      (reflect a d (subst2 Strict (sym pa) (sym pd) cross-mp))
      (reflect b c (subst2 Strict (sym pb) (sym pc) cross-pm))
      (reflect b d (subst2 Strict (sym pb) (sym pd) cross-pp))
    m = fst mid
    am = fst (snd mid)
    bm = fst (snd (snd mid))
    mc = fst (snd (snd (snd mid)))
    md = snd (snd (snd (snd mid)))
