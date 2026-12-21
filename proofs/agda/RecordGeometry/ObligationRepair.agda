{-# OPTIONS --safe --without-K #-}
module RecordGeometry.ObligationRepair where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

inv : Bool → Bool
inv true = false
inv false = true

infixl 6 _⊕_
_⊕_ : Bool → Bool → Bool
false ⊕ x = x
true ⊕ x = inv x

plant : Bool → Bool → Bool → Bool
plant p a e = a ⊕ p ⊕ e

-- Both causal assignments give the same feedback under every command.
alias : ∀ p a e → plant p a e ≡ plant (inv p) a (inv e)
alias false false false = refl
alias false false true  = refl
alias false true  false = refl
alias false true  true  = refl
alias true  false false = refl
alias true  false true  = refl
alias true  true  false = refl
alias true  true  true  = refl

data Probes : Set where
  end : Probes
  send : Bool → (Bool → Probes) → Probes

observe : Bool → List Bool → Probes → List Bool
observe p [] t = []
observe p (e ∷ es) end = []
observe p (e ∷ es) (send a k) =
  plant p a e ∷ observe p es (k (plant p a e))

invert : List Bool → List Bool
invert [] = []
invert (x ∷ xs) = inv x ∷ invert xs

blind : ∀ p es t → observe p es t ≡ observe (inv p) (invert es) t
blind p [] t = refl
blind p (e ∷ es) end = refl
blind p (e ∷ es) (send a k) rewrite alias p a e =
  cong (plant (inv p) a (inv e) ∷_) (blind p es (k (plant (inv p) a (inv e))))

cancel : ∀ x y → x ⊕ (x ⊕ y) ≡ y
cancel false y = refl
cancel true false = refl
cancel true true = refl

quiet : ∀ a p → a ⊕ plant p a false ≡ p
quiet false false = refl
quiet false true  = refl
quiet true false  = refl
quiet true true   = refl

attribute : ∀ p a e → (a ⊕ p) ⊕ plant p a e ≡ e
attribute p a e = cancel (a ⊕ p) e

-- Keep a polarity, a binding flag and a target. Nonbinding targets
-- are semantically equivalent. The code corrects all eight messages.
record Duty : Set where
  constructor duty
  field polarity bound target : Bool

record Store : Set where
  constructor cells
  field a b c ab ac bc : Bool

save : Duty → Store
save (duty p b c) = cells p b c (p ⊕ b) (p ⊕ c) (b ⊕ c)

data Fault : Set where
  clean f1 f2 f3 f4 f5 f6 : Fault

hit : Fault → Store → Store
hit clean w = w
hit f1 (cells p b c d e f) = cells (inv p) b c d e f
hit f2 (cells p b c d e f) = cells p (inv b) c d e f
hit f3 (cells p b c d e f) = cells p b (inv c) d e f
hit f4 (cells p b c d e f) = cells p b c (inv d) e f
hit f5 (cells p b c d e f) = cells p b c d (inv e) f
hit f6 (cells p b c d e f) = cells p b c d e (inv f)

vote : Bool → Bool → Bool → Bool
vote true true z = true
vote false false z = false
vote true false z = z
vote false true z = z

read : Store → Duty
read (cells p b c d e f) =
  duty (vote p (b ⊕ d) (c ⊕ e))
       (vote b (p ⊕ d) (c ⊕ f))
       (vote c (p ⊕ e) (b ⊕ f))

-- A bundle of seven checks per message, all by computation.
record Protected (s : Duty) : Set where
  constructor checked
  field
    c0 : read (hit clean (save s)) ≡ s
    c1 : read (hit f1 (save s)) ≡ s
    c2 : read (hit f2 (save s)) ≡ s
    c3 : read (hit f3 (save s)) ≡ s
    c4 : read (hit f4 (save s)) ≡ s
    c5 : read (hit f5 (save s)) ≡ s
    c6 : read (hit f6 (save s)) ≡ s

protected : ∀ s → Protected s
protected (duty false false false) = checked refl refl refl refl refl refl refl
protected (duty false false true) = checked refl refl refl refl refl refl refl
protected (duty false true false) = checked refl refl refl refl refl refl refl
protected (duty false true true) = checked refl refl refl refl refl refl refl
protected (duty true false false) = checked refl refl refl refl refl refl refl
protected (duty true false true) = checked refl refl refl refl refl refl refl
protected (duty true true false) = checked refl refl refl refl refl refl refl
protected (duty true true true) = checked refl refl refl refl refl refl refl

correct : ∀ s f → read (hit f (save s)) ≡ s
correct s clean = Protected.c0 (protected s)
correct s f1 = Protected.c1 (protected s)
correct s f2 = Protected.c2 (protected s)
correct s f3 = Protected.c3 (protected s)
correct s f4 = Protected.c4 (protected s)
correct s f5 = Protected.c5 (protected s)
correct s f6 = Protected.c6 (protected s)

data Command : Set where
  idle : Command
  write : Bool → Command

record Answer : Set where
  constructor answer
  field external : Bool
        order : Command

act : Bool → Bool → Bool → Bool → Command
act p false c y = idle
act p true false false = idle
act p true true true = idle
act p true false true = write (p ⊕ false)
act p true true false = write (p ⊕ true)

respond : Duty → Bool → Bool → Answer
respond (duty p b c) a y = answer ((a ⊕ p) ⊕ y) (act p b c y)

-- An autonomous retry in a quiet slot restores either promised bit.
next : Bool → Bool → Command → Bool
next p y idle = y
next p y (write a) = plant p a false

restores : ∀ p c y → next p y (act p true c y) ≡ c
restores p false false = refl
restores p true true = refl
restores false false true = refl
restores true false true = refl
restores false true false = refl
restores true true false = refl

-- Each visit includes write-back. Future challenges may depend on
-- both the attributed disturbance and the physical command.
data Trial : Set where
  stop : Trial
  tick : Fault → Bool → Bool → (Answer → Trial) → Trial

ideal : Duty → Trial → List Answer
ideal s stop = []
ideal s (tick f a y k) = respond s a y ∷ ideal s (k (respond s a y))

run : Store → Trial → List Answer
run w stop = []
run w (tick f a y k) with read (hit f w)
... | s = respond s a y ∷ run (save s) (k (respond s a y))

chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl q = q

survives : ∀ s t → run (save s) t ≡ ideal s t
survives s stop = refl
survives s (tick f a y k) =
  chain (cong (λ d → respond d a y ∷ run (save d) (k (respond d a y))) (correct s f))
        (cong (respond s a y ∷_) (survives s (k (respond s a y))))
