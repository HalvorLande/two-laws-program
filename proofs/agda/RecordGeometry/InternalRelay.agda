{-# OPTIONS --safe --without-K #-}

module RecordGeometry.InternalRelay where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (¬_; _×_; _,_)

-- A duplex connector has two slots in TOTAL. Both directions are
-- first-in first-out. A startup blank is an actual zero.
-- west x y holds two messages to the west, with x due first.
data Link : Set where
  west east : Bool → Bool → Link
  both : Bool → Bool → Link

data Left : Link → Bool → Bool → Link → Set where
  L₂ : ∀ {a b x} → Left (west a b) a x (both b x)
  L₁ : ∀ {a b x} → Left (both a b) a x (east b x)

data Right : Link → Bool → Bool → Link → Set where
  R₂ : ∀ {a b y} → Right (east a b) a y (both y b)
  R₁ : ∀ {a b y} → Right (both a b) b y (west a y)

-- If both ends can act, each sees precisely its original input
-- and neither has to learn which end went first.
diamond : ∀ {l a b x y u v} → Left l a x u → Right l b y v →
          Right u b y (both y x) × Left v a x (both y x)
diamond L₁ R₁ = R₂ , L₂

-- A new edge has a parent on its left. Its first output is the
-- only way the child can start. Reversing the roles later is safe.
birth : ∀ x → Left (west false false) false x (both false x)
birth x = L₂

early : ∀ x y → Left (both false x) false y (east x y)
early x y = L₁

receive : ∀ x y z → Right (east x y) x z (both z y)
receive x y z = R₂

no-third : ∀ {x y b z l} → ¬ Left (east x y) b z l
no-third ()

no-spontaneous : ∀ {x y b z l} → ¬ Right (west x y) b z l
no-spontaneous ()

infixr 6 _or_
_or_ _xor_ : Bool → Bool → Bool
false or y = y
true  or y = true
false xor y = y
true  xor true = false
true  xor false = true

record View : Set where
  constructor inputs
  field
    a a′ b b′ twin : Bool

merge : View → Bool
merge (inputs a a′ b b′ t) = a or a′ or b or b′ or t

-- A firing seals the old parity, the new decision and a joint
-- result. It sends only the result over each of the five ports.
record Seal : Set where
  constructor seal
  field
    prior fresh sent : Bool

issue : Bool → View → Bool → Seal
issue p v x = seal p x (merge v xor x)

Allowed : Bool → View → Seal → Set
Allowed p v z = z ≡ issue p v (Seal.fresh z)

eligible : ∀ p v x → Allowed p v (issue p v x)
eligible _ _ _ = refl

forced : ∀ {p v z} → Allowed p v z → Seal.sent z ≡ (merge v xor Seal.fresh z)
forced {p} {v} {z} e = lift e
  where
  lift : ∀ {u w} → u ≡ w → Seal.sent u ≡ Seal.sent w
  lift refl = refl

-- Holding all later decisions fixed, the two histories never
-- recover identical parity, regardless of incoming traffic.
flip : ∀ p → ¬ ((p xor false) ≡ (p xor true))
flip true ()
flip false ()

persists : ∀ {p q} x → ¬ (p ≡ q) → ¬ ((p xor x) ≡ (q xor x))
persists {false} {true} true _ ()
persists {false} {true} false _ ()
persists {true} {false} true _ ()
persists {true} {false} false _ ()
persists {false} {false} x no _ = no refl
persists {true} {true} x no _ = no refl

different : ∀ {p q} v w x → ¬ (p ≡ q) → ¬ Allowed q w (issue p v x)
different v w x no e = no (lift e)
  where
  lift : ∀ {u w} → u ≡ w → Seal.prior u ≡ Seal.prior w
  lift refl = refl

-- Quiet background. A single intervention produces a wave.
quiet : ∀ p → Seal.sent (issue p (inputs false false false false false) false) ≡ false
quiet _ = refl

data High : View → Set where
  at₁ : ∀ {b c d e} → High (inputs true b c d e)
  at₂ : ∀ {a c d e} → High (inputs a true c d e)
  at₃ : ∀ {a b d e} → High (inputs a b true d e)
  at₄ : ∀ {a b c e} → High (inputs a b c true e)
  at₅ : ∀ {a b c d} → High (inputs a b c d true)

spread : ∀ {v} p → High v → Seal.sent (issue p v false) ≡ true
spread p at₁ = refl
spread p (at₂ {a}) with a
... | false = refl
... | true = refl
spread p (at₃ {a} {b}) with a | b
... | true | _ = refl
... | false | true = refl
... | false | false = refl
spread p (at₄ {a} {b} {c}) with a | b | c
... | true | _ | _ = refl
... | false | true | _ = refl
... | false | false | true = refl
... | false | false | false = refl
spread p (at₅ {a} {b} {c} {d}) with a | b | c | d
... | true | _ | _ | _ = refl
... | false | true | _ | _ = refl
... | false | false | true | _ = refl
... | false | false | false | true = refl
... | false | false | false | false = refl
