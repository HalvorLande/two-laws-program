{-# OPTIONS --safe --without-K #-}

module Wall1.ImageRank where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong)
open import Wall1.PointSyntax
open import Wall1.ImageUnit
open Split

private
  variable X Y Z : Set

-- A normalizing substitution can factor through an arbitrary list of
-- intermediate Unit variables. A round trip through that list is not
-- assumed to be the identity on the intermediates.
record Factor {X : Set} (n : X → Tm X) (Y : Set) : Set where
  field
    send : X → Tm Y
    read : Y → Tm X
    ok : ∀ x → plug read (send x) ≈ n x

module Compare {n : X → Tm X} {K L : Set} (s : Split n K) (f : Factor n L) where
  open Factor f
  into : K → Tm L
  into k = plug send (j s k)
  out : L → Tm K
  out l = plug (p s) (read l)

  retract : ∀ k → plug out (into k) ≈ v k
  retract k = chain (flip (as-eq (compose read (p s) (into k))))
    (chain (along (p s) back) (jp s k))
    where
    back : plug read (into k) ≈ j s k
    back = chain (as-eq (compose send read (j s k)))
      (chain (respect ok (j s k)) (fixed s k))

-- A variable reappearing after substitution has a unique source at the
-- head of the substitution tree, regardless of how many beta steps fire.
data Head {X : Set} (x : X) : Tm X → Set where
  var : Head x (v x)
  seed : ∀ {s t} → Head x s → Head x (rec s t)

unique : ∀ {s : Tm X} {x y} → Head x s → Head y s → x ≡ y
unique var var = refl
unique (seed l) (seed r) = unique l r

parent : (σ : X → Tm Y) (t : Tm X) (y : Y) → plug σ t ≈ v y →
         Σ X (λ x → Σ (Head x t) (λ _ → σ x ≈ v y))
parent σ (v x) y p = x , var , p
parent σ pt y p with sound p
... | ()
parent σ (rec a b) y p with parent σ a y (complete (take (plug σ a) (plug σ b) y (sound p)))
  where
  take : ∀ {A : Set} (s t : Tm A) z → nf (rec s t) ≡ v z → nf s ≡ v z
  take s t z h with nf t
  ... | pt = h
  ... | v _ with h
  ...   | ()
  take s t z h | rec _ _ with h
  ...   | ()
... | x , i , eq = x , seed i , eq

module Injection (u : X → Tm Y) (w : Y → Tm X) (law : ∀ x → plug w (u x) ≈ v x) where
  find : X → Y
  find x = fst (parent w (u x) x (law x))

  starts : ∀ x → Head (find x) (u x)
  starts x = fst (snd (parent w (u x) x (law x)))

  returns : ∀ x → w (find x) ≈ v x
  returns x = snd (snd (parent w (u x) x (law x)))

  inject : ∀ x y → find x ≡ find y → x ≡ y
  inject x y e = unvar (sound (chain (flip (returns x)) (chain (as-eq (cong w e)) (returns y))))
    where
    unvar : ∀ {x y : X} → v x ≡ v y → x ≡ y
    unvar refl = refl

module Minimal {n : X → Tm X} {K L : Set} (s : Split n K) (f : Factor n L) where
  open Compare s f
  open Injection into out retract public using (find; inject)

forget : {n : X → Tm X} → Split n Y → Factor n Y
forget s = record { send = p s ; read = j s ; ok = pj s }

-- For two genuine splittings even their comparison substitutions are
-- just mutually inverse renamings modulo beta.
module Unique {n : X → Tm X} {K L : Set} (s : Split n K) (t : Split n L) where
  module A = Compare s (forget t)
  module B = Compare t (forget s)
  module F = Injection A.into A.out A.retract
  module G = Injection B.into B.out B.retract

  private
    source : ∀ {Z : Set} {z t} {a : Tm Z} → Head z a → a ≈ v t → z ≡ t
    source {t = t} {a} h eq with parent v a t (chain (unit-law a) eq)
    ... | z , hi , e = trans (unique h hi) (inject (sound e))
      where
      inject : ∀ {B : Set} {k l : B} → v k ≡ v l → k ≡ l
      inject refl = refl

  gf : ∀ k → G.find (F.find k) ≡ k
  gf k = source (G.starts (F.find k)) (F.returns k)

  fg : ∀ l → F.find (G.find l) ≡ l
  fg l = source (F.starts (G.find l)) (G.returns l)

  renaming-only : ∀ k → A.into k ≈ v (F.find k)
  renaming-only k = chain (as-eq (cong A.into (sym (gf k)))) (G.returns (F.find k))
