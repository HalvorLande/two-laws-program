{-# OPTIONS --safe --without-K #-}

module Wall1.OriginHandoff where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; cong; trans; sym; Injective; Iso; iso; iso-to-inj)

-- A joint presentation over a fixed common record. These are requests,
-- not programs. E must be justified on the whole pair over that record.
record Pair (S : Set) : Set where
  constructor slots
  field consumer producer : S

module Boundary {S : Set} (E : Pair S → Pair S → Set)
                (same : ∀ j → E j j)
                (join : ∀ {i j k} → E i j → E j k → E i k) where
  record Policy : Set₁ where
    field
      admits : Pair S → Set
      direct : ∀ a → admits (slots a a)
      respect : ∀ {i j} → E i j → admits i → admits j
  open Policy

  Required : Pair S → Set₁
  Required j = (p : Policy) → admits p j

  Orbit : Pair S → Set
  Orbit j = Σ S (λ a → E (slots a a) j)

  -- Least invariant extension of the direct requests.
  minimal : Policy
  admits minimal = Orbit
  direct minimal a = a , same _
  respect minimal e (a , h) = a , join h e

  exact : ∀ {j} → Required j → Orbit j
  exact r = r minimal

  force : ∀ {j} → Orbit j → Required j
  force (a , e) p = respect p e (direct p a)

  fixed : ∀ {a b} → E (slots a a) (slots a b) → Required (slots a b)
  fixed {a} e = force (a , e)

  cannot-refuse : ∀ {a b} → E (slots a a) (slots a b) →
                  (p : Policy) → ¬ admits p (slots a b) → ⊥
  cannot-refuse e p reject = reject (fixed e p)

  -- One way to warrant a fixed-port change without referring to
  -- acceptance. Glue the two endpoint images of independent recodings.
  Mix : Set
  Mix = ∀ {a b c d e f} → E (slots a b) (slots c d) →
        E (slots a b) (slots e f) → E (slots a b) (slots c f)

  independent : Mix → ∀ {a b} → E (slots a a) (slots b b) → Required (slots a b)
  independent mix h = fixed (mix (same _) h)

  -- Extra promise. Acceptance must produce a local realizer of
  -- the original port at each later input, over each private extension.
  module Service (p : Policy) (History : Set)
                 (Answer : History → Pair S → Set) where
    Honored : Set
    Honored = ∀ h j → admits p j → Answer h j

    deliver : Honored → ∀ j → Required j → ∀ h → Answer h j
    deliver run j must h = run h j (must p)

    obstruction : ∀ h j → Required j → ¬ Answer h j → ¬ Honored
    obstruction h j must block run = block (deliver run j must h)

-- Fix the original consumer input A. A delivery is faithful to precisely
-- the public observation obs. It must return actual evidence at A.
module Witness {A B O : Set} (f : A → B) (obs : B → O) where
  Receipt : B → Set
  Receipt b = Σ A (λ a → obs (f a) ≡ obs b)

  Delivery : Set
  Delivery = ∀ b → Receipt b

  back : Delivery → B → A
  back h b = fst (h b)

  right : Injective obs → (h : Delivery) → ∀ b → f (back h b) ≡ b
  right faithful h b = faithful (snd (h b))

  both : Injective obs → Injective f → Delivery → Iso A B
  both faithful mono h =
    iso f (back h) (right faithful h) (λ a → mono (right faithful h (f a)))

  honor : (r : B → A) → (∀ b → f (r b) ≡ b) → Delivery
  honor r k b = r b , cong obs (k b)

-- The producer presents B. The fixed consumer still expects A. In the
-- matching cases it is enough to supply the very input offered. Only the
-- crossed case has a dependent receipt at the old consumer's type.
module Channel {A B O : Set} (f : A → B) (obs : B → O)
               (E : Pair Bool → Pair Bool → Set)
               (same : ∀ j → E j j)
               (join : ∀ {i j k} → E i j → E j k → E i k) where
  module Law = Boundary E same join
  module W = Witness f obs

  Task : Pair Bool → Set
  Task (slots false false) = A → A
  Task (slots true true) = B → B
  Task (slots true false) = A → B
  Task (slots false true) = W.Delivery

  module Port (p : Law.Policy) where
    module S = Law.Service p ⊤ (λ _ → Task)
    extract : Law.Required (slots false true) → S.Honored → W.Delivery
    extract required h = S.deliver h (slots false true) required tt

    implement : W.Delivery → S.Honored
    implement r _ (slots false false) _ a = a
    implement r _ (slots true true) _ b = b
    implement r _ (slots true false) _ = f
    implement r _ (slots false true) _ = r

    independent-iso : Law.Mix → E (slots false false) (slots true true) →
                      S.Honored → Injective obs → Injective f → Iso A B
    independent-iso mix recode h q i =
      W.both q i (extract (Law.independent mix recode) h)

-- Reauthoring an old consumer k before a seal must preserve its
-- old results. A particular consumer may descend for free.
module Draft {A B : Set} (f : A → B) where
  Rewrite : {R : Set} → (A → R) → Set
  Rewrite {R} k = Σ (B → R) (λ l → ∀ a → l (f a) ≡ k a)

  ready : {R : Set} (l : B → R) → Rewrite (λ a → l (f a))
  ready l = l , λ _ → refl

  Arbitrary : Set₁
  Arbitrary = {R : Set} (k : A → R) → Rewrite k

  extract : Arbitrary → Σ (B → A) (λ r → ∀ a → r (f a) ≡ a)
  extract all = all (λ a → a)

  rebuild : (r : B → A) → (∀ a → r (f a) ≡ a) → Arbitrary
  rebuild r law k = (λ b → k (r b)) , λ a → cong k (law a)

module Controls where
  -- Both presentations can be exchanged jointly. Equality of their
  -- labels is a shared invariant under any single change of coordinates.
  Joint : Pair Bool → Pair Bool → Set
  Joint (slots a b) (slots c d) =
    Σ (Iso Bool Bool) (λ e → Σ (Iso.to e a ≡ c) (λ _ → Iso.to e b ≡ d))

  aligned : ∀ {a b c d} → Joint (slots a b) (slots c d) → a ≡ b → c ≡ d
  aligned (e , p , q) h = trans (sym p) (trans (cong (Iso.to e) h) q)

  flip : Bool → Bool
  flip false = true
  flip true = false

  twice : ∀ x → flip (flip x) ≡ x
  twice false = refl
  twice true = refl

  together : Joint (slots false false) (slots true true)
  together = iso flip flip twice twice , refl , refl

  crossed : ¬ Joint (slots false false) (slots false true)
  crossed e with aligned e refl
  ... | ()

  -- Even independent changes and universal approval do not supply
  -- a local witness. Compare an empty source with a singleton target.
  module Free = Boundary {Bool} (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt)
  must : Free.Required (slots false true)
  must = Free.fixed tt

  module Empty = Witness {⊥} {⊤} (λ ()) (λ x → x)
  denied : ¬ Empty.Delivery
  denied h = fst (h tt)

  -- Full readback at B alone need not recover the old input at A.
  forget : Bool → ⊤
  forget _ = tt
  module Loss = Witness forget (λ x → x)
  section : Loss.Delivery
  section _ = false , refl

  no-left : (r : ⊤ → Bool) → ¬ (∀ x → r (forget x) ≡ x)
  no-left r h with trans (sym (h false)) (h true)
  ... | ()

  no-rewrite : Draft.Arbitrary forget → ⊥
  no-rewrite all = no-left (fst result) (snd result)
    where result = Draft.extract forget all

  -- A coarse public receipt need not even give a section.
  embed : ⊤ → Bool
  embed _ = false
  module Coarse = Witness embed forget
  weak : Coarse.Delivery
  weak _ = tt , refl

  no-right : (r : Bool → ⊤) → ¬ (∀ y → embed (r y) ≡ y)
  no-right r h with h true
  ... | ()
