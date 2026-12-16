{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitAudit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (¬_; cong; trans; sym)
open import Wall1.RetainFour using (Word; stop; prior; add)
open import Wall1.OrbitHistory using (xor)
open import Wall1.OrbitDebt using
  (Input; Triple; bits; save; sample; answer; Summary; frame; zero; one; two
  ; transform; summarize; representative; realize; append-g; append-conflict)
open import Wall1.OrbitRollback using
  (back; undo; rewinds; involutive; observe; observes)

-- The syntactic inverse acts as the actual inverse on all three
-- coordinates. In particular these identities hold on every saved input.
private
  cancel : ∀ p a → xor p (xor p a) ≡ a
  cancel false a = refl
  cancel true false = refl
  cancel true true = refl

  first : ∀ p s → xor (xor p s) p ≡ s
  first false false = refl
  first false true = refl
  first true false = refl
  first true true = refl

  second : ∀ p s → xor s (xor p s) ≡ p
  second false false = refl
  second false true = refl
  second true false = refl
  second true true = refl

unapply : ∀ f t → transform (back f) (transform f t) ≡ t
unapply (frame zero p s) (bits a b c)
  rewrite cancel p a | cancel s b | cancel (xor p s) c = refl
unapply (frame one p s) (bits a b c)
  rewrite first p s | cancel (xor p s) a | cancel p b | cancel s c = refl
unapply (frame two p s) (bits a b c)
  rewrite second p s | cancel s a | cancel (xor p s) b | cancel p c = refl

reapply : ∀ f t → transform f (transform (back f) t) ≡ t
reapply f t = trans
  (cong (λ h → transform h (transform (back f) t)) (sym (involutive f)))
  (unapply (back f) t)

undo-forward : ∀ w t → transform (summarize (undo w)) (transform (summarize w) t) ≡ t
undo-forward w t rewrite sym (rewinds w) = unapply (summarize w) t

forward-undo : ∀ w t → transform (summarize w) (transform (summarize (undo w)) t) ≡ t
forward-undo w t rewrite sym (rewinds w) = reapply (summarize w) t

-- The two observations are coordinate zero of the action and coordinate
-- zero of its inverse. The signs below are in that order. At rotation
-- zero both observations see the same sign, leaving the other sign hidden.
data Audit : Set where
  fixed : Bool → Audit
  left right : Bool → Bool → Audit

project : Summary → Audit
project (frame zero p s) = fixed p
project (frame one p s) = left p (xor p s)
project (frame two p s) = right p s

audit : Word → Audit
audit w = project (summarize w)

private
  lift : Audit → Summary
  lift (fixed p) = frame zero p false
  lift (left p u) = frame one p (xor p u)
  lift (right p u) = frame two p u

  section : ∀ a → project (lift a) ≡ a
  section (fixed p) = refl
  section (left p u) = cong (left p) (cancel p u)
  section (right p u) = refl

example : Audit → Word
example a = representative (lift a)

attained : ∀ a → audit (example a) ≡ a
attained a = trans (cong project (realize (lift a))) (section a)

-- An actual ten-value store with a public inverse operation. A reader
-- can request the current bit on any input after storage.
reverse : Audit → Audit
reverse (fixed p) = fixed p
reverse (left p u) = right u p
reverse (right p u) = left u p

twice : ∀ a → reverse (reverse a) ≡ a
twice (fixed _) = refl
twice (left _ _) = refl
twice (right _ _) = refl

private
  reverses : ∀ f → reverse (project f) ≡ project (back f)
  reverses (frame zero p s) = refl
  reverses (frame one p s) = refl
  reverses (frame two p s) = cong (left s) (sym (second p s))

reverse-exact : ∀ w → reverse (audit w) ≡ audit (undo w)
reverse-exact w = trans (reverses (summarize w)) (cong project (rewinds w))

peek : Audit → Triple → Bool
peek (fixed p) t = xor p (Triple.a t)
peek (left p _) t = xor p (Triple.b t)
peek (right p _) t = xor p (Triple.c t)

private
  forward : ∀ f i → peek (project f) (save i) ≡ observe f i
  forward (frame zero p s) i = refl
  forward (frame one p s) i = refl
  forward (frame two p s) i = refl

read-now : ∀ w i → peek (audit w) (save i) ≡ answer i w
read-now w i = trans (forward (summarize w) i) (observes w i)

read-inverse : ∀ w i → peek (reverse (audit w)) (save i) ≡ answer i (undo w)
read-inverse w i = trans (cong (λ a → peek a (save i)) (reverse-exact w))
                         (read-now (undo w) i)

-- Three forward readings identify the rotation and first sign. One
-- inverse reading at 000 supplies the extra sign exactly when needed.
private
  x = sample (bits false false false)
  y = sample (bits false true false)
  z = sample (bits false false true)

  decode : Bool → Bool → Bool → Bool → Audit
  decode a b c u with xor a b | xor a c
  ... | true  | _     = left a u
  ... | false | true  = right a u
  ... | false | false = fixed a

  distinguish : ∀ a → decode (peek a (save x)) (peek a (save y))
                             (peek a (save z)) (peek (reverse a) (save x)) ≡ a
  distinguish (fixed false) = refl
  distinguish (fixed true) = refl
  distinguish (left false false) = refl
  distinguish (left false true) = refl
  distinguish (left true false) = refl
  distinguish (left true true) = refl
  distinguish (right false false) = refl
  distinguish (right false true) = refl
  distinguish (right true false) = refl
  distinguish (right true true) = refl

-- Any exact store admits a retraction onto Audit. The lower bound
-- requires only two readers, without a public inversion operation.
module Lower {R : Set} (store : Word → R) (now past : R → Input → Bool)
             (here : ∀ w i → now (store w) i ≡ answer i w)
             (there : ∀ w i → past (store w) i ≡ answer i (undo w)) where
  unpack : R → Audit
  unpack r = decode (now r x) (now r y) (now r z) (past r x)

  private
    same : ∀ w i → now (store w) i ≡ peek (audit w) (save i)
    same w i = trans (here w i) (sym (read-now w i))

    other : ∀ w i → past (store w) i ≡ peek (reverse (audit w)) (save i)
    other w i = trans (there w i) (sym (read-inverse w i))

  recover : ∀ w → unpack (store w) ≡ audit w
  recover w rewrite same w x | same w y | same w z | other w x = distinguish (audit w)

  retract : ∀ a → unpack (store (example a)) ≡ a
  retract a = trans (recover (example a)) (attained a)

-- Equality of audits is exactly pointwise agreement in both directions.
-- No equality of functions or choice of a quotient type is needed.
record Agree (w v : Word) : Set where
  constructor agree
  field
    now  : ∀ i → answer i w ≡ answer i v
    past : ∀ i → answer i (undo w) ≡ answer i (undo v)

sound : ∀ w v → audit w ≡ audit v → Agree w v
sound w v eq = agree
  (λ i → trans (sym (read-now w i))
    (trans (cong (λ a → peek a (save i)) eq) (read-now v i)))
  (λ i → trans (sym (read-inverse w i))
    (trans (cong (λ a → peek (reverse a) (save i)) eq) (read-inverse v i)))

complete : ∀ w v → Agree w v → audit w ≡ audit v
complete w v (agree now past) =
  trans (sym (Direct.recover w)) (trans equal (Direct.recover v))
  where
  module Direct = Lower (λ u → u) (λ u i → answer i u) (λ u i → answer i (undo u))
                        (λ _ _ → refl) (λ _ _ → refl)
  equal : Direct.unpack w ≡ Direct.unpack v
  equal rewrite now x | now y | now z | past x = refl

-- Empty and q collapse to the same audit. Appending g separates their
-- forward readings. Prepending g separates their inverse readings.
collision : audit stop ≡ audit (prior stop)
collision = refl

no-append-reader : ∀ (D : Audit → Input → Bool) →
                   ¬ (∀ w i → D (audit w) i ≡ answer i (append-g w))
no-append-reader D exact = append-conflict
  (trans (sym (exact stop x)) (exact (prior stop) x))

no-append : ∀ (f : Audit → Audit) → ¬ (∀ w → f (audit w) ≡ audit (append-g w))
no-append f law = no-append-reader (λ a i → peek (f a) (save i))
  (λ w i → trans (cong (λ a → peek a (save i)) (law w)) (read-now (append-g w) i))

private
  conflict : ¬ (answer x (undo (add stop)) ≡ answer x (undo (add (prior stop))))
  conflict ()

no-prepend-reader : ∀ (D : Audit → Input → Bool) →
                    ¬ (∀ w i → D (audit w) i ≡ answer i (undo (add w)))
no-prepend-reader D exact = conflict
  (trans (sym (exact stop x)) (exact (prior stop) x))

no-prepend : ∀ (f : Audit → Audit) → ¬ (∀ w → f (audit w) ≡ audit (add w))
no-prepend f law = no-prepend-reader (λ a i → peek (reverse (f a)) (save i))
  (λ w i → trans (cong (λ a → peek (reverse a) (save i)) (law w)) (read-inverse (add w) i))
