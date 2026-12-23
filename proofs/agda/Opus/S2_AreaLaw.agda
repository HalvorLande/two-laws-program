{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 7. Why the price of a cut is a sum over the cut.
--
-- Two premises about a net of places:
--   contact  places that do not touch share nothing, except through what lies between
--   settled  the whole is settled: it costs nothing, and a part costs as much as the rest
-- If no three places all touch each other, then twice the entropy of any part is
-- the sum, over all pairs (one inside, one outside), of what the two share.
-- Pairs that do not touch add nothing. So only the links that are cut count.
module Opus.S2_AreaLaw where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

infixr 4 _⊎_
infixr 5 _×_ _++_

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

_×_ : Set → Set → Set
A × B = Σ A λ _ → B

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {A B C : Set} (f : A → B → C) {a b : A} {c d : B} → a ≡ b → c ≡ d → f a c ≡ f b d
cong₂ f refl refl = refl

_++_ : {A : Set} → List A → List A → List A
[] ++ B = B
(x ∷ A) ++ B = x ∷ (A ++ B)

-- Amounts can be added, and what is added can be taken away again.
record Amounts : Set₁ where
  infixl 6 _+_
  field
    M : Set
    _+_ : M → M → M
    O : M
    assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    comm : ∀ a b → a + b ≡ b + a
    nil : ∀ a → O + a ≡ a
    cancel : ∀ a b c → a + c ≡ b + c → a ≡ b

-- A small calculator: two sums are equal if they have the same terms.
module Calc (Am : Amounts) where
  open Amounts Am

  infixl 6 _⊕_
  data E : Set where
    v : Nat → E
    _⊕_ : E → E → E
    o : E

  module _ (ρ : Nat → M) where
    eval : E → M
    eval (v n) = ρ n
    eval (a ⊕ b) = eval a + eval b
    eval o = O

    total : List Nat → M
    total [] = O
    total (n ∷ l) = ρ n + total l

  insert : Nat → List Nat → List Nat
  insert′ : Bool → Nat → Nat → List Nat → List Nat
  insert n [] = n ∷ []
  insert n (m ∷ l) = insert′ (m < n) n m l
  insert′ true n m l = m ∷ insert n l
  insert′ false n m l = n ∷ m ∷ l

  add : List Nat → List Nat → List Nat
  add [] l = l
  add (n ∷ k) l = insert n (add k l)

  norm : E → List Nat
  norm (v n) = n ∷ []
  norm (a ⊕ b) = add (norm a) (norm b)
  norm o = []

  module _ (ρ : Nat → M) where
    slide : ∀ a b c → a + (b + c) ≡ b + (a + c)
    slide a b c = trans (sym (assoc a b c)) (trans (cong (_+ c) (comm a b)) (assoc b a c))

    insert-ok : ∀ n l → total ρ (insert n l) ≡ ρ n + total ρ l
    insert-ok′ : ∀ b n m l → total ρ (insert′ b n m l) ≡ ρ n + (ρ m + total ρ l)
    insert-ok n [] = refl
    insert-ok n (m ∷ l) = insert-ok′ (m < n) n m l
    insert-ok′ true n m l = trans (cong (ρ m +_) (insert-ok n l)) (slide (ρ m) (ρ n) (total ρ l))
    insert-ok′ false n m l = refl

    add-ok : ∀ k l → total ρ (add k l) ≡ total ρ k + total ρ l
    add-ok [] l = sym (nil _)
    add-ok (n ∷ k) l =
      trans (insert-ok n (add k l))
        (trans (cong (ρ n +_) (add-ok k l)) (sym (assoc (ρ n) (total ρ k) (total ρ l))))

    norm-ok : ∀ e → eval ρ e ≡ total ρ (norm e)
    norm-ok (v n) = sym (trans (comm (ρ n) O) (nil (ρ n)))
    norm-ok (a ⊕ b) = trans (cong₂ _+_ (norm-ok a) (norm-ok b)) (sym (add-ok (norm a) (norm b)))
    norm-ok o = refl

    same : ∀ a b → norm a ≡ norm b → eval ρ a ≡ eval ρ b
    same a b p = trans (norm-ok a) (trans (cong (total ρ) p) (sym (norm-ok b)))

  env : List M → Nat → M
  env [] n = O
  env (a ∷ l) zero = a
  env (a ∷ l) (suc n) = env l n

  -- a ≡ b follows from a known equation c ≡ d if a and d have the same terms as b and c.
  from : ∀ {a b c d} → c ≡ d → a + c ≡ b + d → a ≡ b
  from {a} {b} {c} refl q = cancel a b c q

module Lists {P : Set} (Other : P → P → Set) where
  Off : P → List P → Set
  Off x [] = ⊤
  Off x (y ∷ A) = Other x y × Off x A

  Distinct : List P → Set
  Distinct [] = ⊤
  Distinct (x ∷ A) = Off x A × Distinct A

record Net (Am : Amounts) : Set₁ where
  open Amounts Am
  field
    Place : Set
    Other Apart : Place → Place → Set
    other-sym : ∀ {x y} → Other x y → Other y x
    S : List Place → M

  open Lists Other

  field
    empty : S [] ≡ O
    order : ∀ P x y A → S (P ++ x ∷ y ∷ A) ≡ S (P ++ y ∷ x ∷ A)
    contact : ∀ x y A → Apart x y → Distinct (x ∷ y ∷ A) →
              S (x ∷ A) + S (y ∷ A) ≡ S (x ∷ y ∷ A) + S A
    no-triangle : ∀ x y z → Distinct (x ∷ y ∷ z ∷ []) → Apart x y ⊎ (Apart x z ⊎ Apart y z)
    share : Place → Place → M
    share-is : ∀ x y → S (x ∷ []) + S (y ∷ []) ≡ S (x ∷ y ∷ []) + share x y

module Law (Am : Amounts) (N : Net Am) where
  open Amounts Am
  open Calc Am
  open Net N
  open Lists Other

  one : Place → M
  one x = S (x ∷ [])

  -- What two places share does not depend on what else is known.
  context-free : ∀ x y A → Distinct (x ∷ y ∷ A) →
    S (x ∷ A) + S (y ∷ A) + S (x ∷ y ∷ []) ≡ S (x ∷ y ∷ A) + S A + (one x + one y)
  context-free x y [] d rewrite empty =
    same (env (one x ∷ one y ∷ S (x ∷ y ∷ []) ∷ [])) (v 0 ⊕ v 1 ⊕ v 2) (v 2 ⊕ o ⊕ (v 0 ⊕ v 1)) refl
  context-free x y (z ∷ A) ((xy , xz , xA) , (yz , yA) , zA , dA)
    with no-triangle x y z ((xy , xz , tt) , (yz , tt) , tt , tt)
  ... | inl apart = cong₂ _+_ (contact x y (z ∷ A) apart ((xy , xz , xA) , (yz , yA) , zA , dA)) pair
    where
    pair : S (x ∷ y ∷ []) ≡ one x + one y
    pair = sym (trans (contact x y [] apart ((xy , tt) , tt , tt))
                 (trans (cong (S (x ∷ y ∷ []) +_) empty) (trans (comm _ O) (nil _))))
  ... | inr (inl apart) =
    from (cong₂ _+_ (cong₂ _+_ (contact x z A apart ((xz , xA) , zA , dA)) (sym second))
                    (sym (context-free x y A ((xy , xA) , yA , dA))))
      (same (env (S (x ∷ z ∷ A) ∷ S (y ∷ z ∷ A) ∷ S (x ∷ y ∷ []) ∷ S (x ∷ A) ∷ S (z ∷ A) ∷ S (x ∷ y ∷ z ∷ A)
                  ∷ S (y ∷ A) ∷ S (x ∷ y ∷ A) ∷ S A ∷ one x ∷ one y ∷ []))
        (v 0 ⊕ v 1 ⊕ v 2 ⊕ ((v 3 ⊕ v 4) ⊕ (v 5 ⊕ v 6) ⊕ (v 7 ⊕ v 8 ⊕ (v 9 ⊕ v 10))))
        (v 5 ⊕ v 4 ⊕ (v 9 ⊕ v 10) ⊕ ((v 0 ⊕ v 8) ⊕ (v 7 ⊕ v 1) ⊕ (v 3 ⊕ v 6 ⊕ v 2))) refl)
    where
    second : S (x ∷ y ∷ A) + S (y ∷ z ∷ A) ≡ S (x ∷ y ∷ z ∷ A) + S (y ∷ A)
    second = trans (cong (S (x ∷ y ∷ A) +_) (order [] y z A))
      (trans (contact x z (y ∷ A) apart ((xz , xy , xA) , (other-sym yz , zA) , yA , dA))
        (cong (_+ S (y ∷ A)) (order (x ∷ []) z y A)))
  ... | inr (inr apart) =
    from (cong₂ _+_ (cong₂ _+_ (contact y z A apart ((yz , yA) , zA , dA)) (sym second))
                    (sym (context-free x y A ((xy , xA) , yA , dA))))
      (same (env (S (x ∷ z ∷ A) ∷ S (y ∷ z ∷ A) ∷ S (x ∷ y ∷ []) ∷ S (x ∷ A) ∷ S (z ∷ A) ∷ S (x ∷ y ∷ z ∷ A)
                  ∷ S (y ∷ A) ∷ S (x ∷ y ∷ A) ∷ S A ∷ one x ∷ one y ∷ []))
        (v 0 ⊕ v 1 ⊕ v 2 ⊕ ((v 6 ⊕ v 4) ⊕ (v 5 ⊕ v 3) ⊕ (v 7 ⊕ v 8 ⊕ (v 9 ⊕ v 10))))
        (v 5 ⊕ v 4 ⊕ (v 9 ⊕ v 10) ⊕ ((v 1 ⊕ v 8) ⊕ (v 7 ⊕ v 0) ⊕ (v 3 ⊕ v 6 ⊕ v 2))) refl)
    where
    second : S (x ∷ y ∷ A) + S (x ∷ z ∷ A) ≡ S (x ∷ y ∷ z ∷ A) + S (x ∷ A)
    second = trans (cong₂ _+_ (order [] x y A) (order [] x z A))
      (trans (contact y z (x ∷ A) apart ((yz , other-sym xy , yA) , (other-sym xz , zA) , xA , dA))
        (cong (_+ S (x ∷ A)) (trans (order (y ∷ []) z x A) (order [] y x (z ∷ A)))))

  shares : Place → List Place → M
  shares x [] = O
  shares x (y ∷ A) = share x y + shares x A

  cross : List Place → List Place → M
  cross [] B = O
  cross (x ∷ A) B = shares x B + cross A B

  -- Adding one place: its own amount, less what it shares with each place already there.
  add-one : ∀ x A → Distinct (x ∷ A) → S (x ∷ A) + shares x A ≡ S A + one x
  add-one x [] d rewrite empty = comm _ O
  add-one x (y ∷ A) ((xy , xA) , yA , dA) =
    from (cong₂ _+_ (cong₂ _+_ (context-free x y A ((xy , xA) , yA , dA)) (share-is x y))
                    (sym (add-one x A (xA , dA))))
      (same (env (S (x ∷ y ∷ A) ∷ share x y ∷ shares x A ∷ S (y ∷ A) ∷ one x ∷ S (x ∷ A) ∷ S (x ∷ y ∷ [])
                  ∷ one y ∷ S A ∷ []))
        (v 0 ⊕ (v 1 ⊕ v 2) ⊕ ((v 5 ⊕ v 3 ⊕ v 6) ⊕ (v 4 ⊕ v 7) ⊕ (v 8 ⊕ v 4)))
        (v 3 ⊕ v 4 ⊕ ((v 0 ⊕ v 8 ⊕ (v 4 ⊕ v 7)) ⊕ (v 6 ⊕ v 1) ⊕ (v 5 ⊕ v 2))) refl)

  shares-join : ∀ x A B → shares x (A ++ B) ≡ shares x A + shares x B
  shares-join x [] B = sym (nil _)
  shares-join x (y ∷ A) B = trans (cong (share x y +_) (shares-join x A B)) (sym (assoc _ _ _))

  off-join : ∀ x A B → Off x (A ++ B) → Off x A
  off-join x [] B d = tt
  off-join x (y ∷ A) B (xy , d) = xy , off-join x A B d

  distinct-join : ∀ A B → Distinct (A ++ B) → Distinct A
  distinct-join [] B d = tt
  distinct-join (x ∷ A) B (d , e) = off-join x A B d , distinct-join A B e

  -- What two parts share is the sum of what their places share.
  two-parts : ∀ A B → Distinct (A ++ B) → S (A ++ B) + cross A B ≡ S A + S B
  two-parts [] B d rewrite empty = comm _ O
  two-parts (x ∷ A) B (d , e) =
    from (cong₂ _+_ (cong₂ _+_ (sym (add-one x (A ++ B) (d , e))) (add-one x A (off-join x A B d , distinct-join A B e)))
                    (cong₂ _+_ (sym (two-parts A B e)) (shares-join x A B)))
      (same (env (S (x ∷ A ++ B) ∷ shares x B ∷ cross A B ∷ S (x ∷ A) ∷ S B ∷ shares x (A ++ B) ∷ S A ∷ one x
                  ∷ S (A ++ B) ∷ shares x A ∷ []))
        (v 0 ⊕ (v 1 ⊕ v 2) ⊕ ((v 8 ⊕ v 7) ⊕ (v 3 ⊕ v 9) ⊕ ((v 6 ⊕ v 4) ⊕ v 5)))
        (v 3 ⊕ v 4 ⊕ ((v 0 ⊕ v 5) ⊕ (v 6 ⊕ v 7) ⊕ ((v 8 ⊕ v 2) ⊕ (v 9 ⊕ v 1)))) refl)

  -- If the whole A ++ B is settled, twice the entropy of A is the sum over all pairs across the cut.
  area-law : ∀ A B → Distinct (A ++ B) → S (A ++ B) ≡ O → S A ≡ S B → S A + S A ≡ cross A B
  area-law A B d whole even =
    trans (cong (S A +_) even) (trans (sym (two-parts A B d)) (trans (cong (_+ cross A B) whole) (nil _)))

  -- Places that do not touch add nothing.
  only-links : ∀ x y → Apart x y → Other x y → share x y ≡ O
  only-links x y apart xy =
    from (trans (cong (S (x ∷ y ∷ []) +_) (sym empty))
           (trans (sym (contact x y [] apart ((xy , tt) , tt , tt))) (share-is x y)))
      (same (env (share x y ∷ S (x ∷ y ∷ []) ∷ [])) (v 0 ⊕ (v 1 ⊕ o)) (o ⊕ (v 1 ⊕ v 0)) refl)
