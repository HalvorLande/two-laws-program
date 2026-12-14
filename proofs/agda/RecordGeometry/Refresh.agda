{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Refresh where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Bool using (Bool; false; true; false≢true; _⊕_; ⊕-invol; ⊕-identityʳ; ⊕-assoc)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)

-- At one deadline, Reach x r b means that some allowed past leaves the
-- physical shell word x, the entire remaining memory r and old promise b.
-- Only x and r are available for further processing. Quantification over
-- a common future fixes fresh tickets and private random coins. For each
-- such choice all later adaptive reads reduce to a function of (x,r).
module Cut {X R B : Type₀} (Reach : X → R → B → Type₀) where
  Exact : (X → R → B) → Type₀
  Exact read = ∀ x r b → Reach x r b → read x r ≡ b

  pullback : {Y : Type₀} (future : X → R → Y) (answer : Y → B) →
             (∀ x r b → Reach x r b → answer (future x r) ≡ b) →
             Σ[ read ∈ (X → R → B) ] Exact read
  pullback future answer works = (λ x r → answer (future x r)) , works

  no-repair : ∀ {x r b c} → Reach x r b → Reach x r c → (b ≡ c → ⊥) →
              {Y : Type₀} (future : X → R → Y) (answer : Y → B) →
              (∀ y s a → Reach y s a → answer (future y s) ≡ a) → ⊥
  no-repair p q apart future answer works =
    apart (sym (works _ _ _ p) ∙ works _ _ _ q)

  -- If every answer can end at the same word, exactness embeds the
  -- answer alphabet into memory. For finite alphabets this gives D ≥ |B|.
  capacity : ∀ x → (∀ b → Σ[ r ∈ R ] Reach x r b) →
             ∀ read → Exact read →
             Σ[ store ∈ (B → R) ] (∀ b → read x (store b) ≡ b)
  capacity x all read works = (λ b → fst (all b)) ,
    λ b → works x _ b (snd (all b))

-- A surjective Boolean decoder is a permutation, hence an XOR mask.
module Bit (f : Bool → Bool) (onto : ∀ b → Σ[ r ∈ Bool ] f r ≡ b) where
  distinct : f false ≡ f true → ⊥
  distinct p = false≢true (sym (snd (onto false))
    ∙ same (fst (onto false)) (fst (onto true)) ∙ snd (onto true))
    where
    same : ∀ i j → f i ≡ f j
    same false false = refl
    same false true = p
    same true false = sym p
    same true true = refl

  mask : ∀ r → f r ≡ f false ⊕ r
  mask false = sym (⊕-identityʳ _)
  mask true = complement (f false) (f true) distinct
    where
    complement : ∀ x y → (x ≡ y → ⊥) → y ≡ x ⊕ true
    complement false false p = Empty.rec (p refl)
    complement false true _ = refl
    complement true false _ = refl
    complement true true p = Empty.rec (p refl)

  injective : ∀ i j → f i ≡ f j → i ≡ j
  injective false false p = refl
  injective false true p = Empty.rec (distinct p)
  injective true false p = Empty.rec (distinct (sym p))
  injective true true p = refl

-- Both answers can reach every word. With just two memory states,
-- exactness leaves no unused (word,memory) pairs.
module Full {X : Type₀} (Reach : X → Bool → Bool → Type₀)
            (cover : ∀ x b → Σ[ r ∈ Bool ] Reach x r b) where
  module Now (read : X → Bool → Bool) (works : Cut.Exact Reach read) where
    onto : ∀ x b → Σ[ r ∈ Bool ] read x r ≡ b
    onto x b = fst (cover x b) , works x _ b (snd (cover x b))

    masked : ∀ x r b → Reach x r b → r ≡ read x false ⊕ b
    masked x r b p = sym (⊕-invol (read x false) r) ∙
      cong (read x false ⊕_) (sym (Bit.mask (read x) (onto x) r) ∙ works x r b p)

    live : ∀ x r → Reach x r (read x r)
    live x r = subst (λ s → Reach x s (read x r))
      (Bit.injective (read x) (onto x) _ r (snd (onto x (read x r))))
      (snd (cover x (read x r)))

    -- A charged signal may be a function of the ticket, the physical
    -- word and the old memory, including an adaptive local transcript.
    -- At full binary capacity it must distinguish precisely the required
    -- changes of mask for fixed ticket and memory. Wider signals also work.
    module Signal {Ticket Y : Type₀} (gate : Ticket → X ≃ X)
                  (sense : Ticket → X → Bool → Y) (next : X → Bool) where
      delta : Ticket → X → Bool
      delta t x = next (fst (gate t) x) ⊕ read x false

      Tracks : (Ticket → Y → Bool → Bool) → Type₀
      Tracks update = ∀ t x r b → Reach x r b →
        next (fst (gate t) x) ⊕ update t (sense t x r) r ≡ b

      Reports : (Ticket → Y → Bool → Bool) → Type₀
      Reports report = ∀ t x r → report t (sense t x r) r ≡ delta t x

      necessary : ∀ update → Tracks update →
                  Reports (λ t y r → r ⊕ update t y r)
      necessary update ok t x r =
        let f = next (fst (gate t) x)
            u = update t (sense t x r) r
        in xor-change f (read x false) r u
          (ok t x r _ (live x r) ∙ Bit.mask (read x) (onto x) r)
        where
        xor-change : ∀ f g r u → f ⊕ u ≡ g ⊕ r → r ⊕ u ≡ f ⊕ g
        xor-change f g r u p = cong (r ⊕_) (sym (⊕-invol f u) ∙ cong (f ⊕_) p)
                             ∙ shuffle r f g
          where
          shuffle : ∀ r f g → r ⊕ (f ⊕ (g ⊕ r)) ≡ f ⊕ g
          shuffle false f g = cong (f ⊕_) (⊕-identityʳ g)
          shuffle true false false = refl
          shuffle true false true = refl
          shuffle true true false = refl
          shuffle true true true = refl

      sufficient : ∀ report → Reports report →
                   Tracks (λ t y r → report t y r ⊕ r)
      sufficient report ok t x r b p =
        let f = next (fst (gate t) x)
        in cong (f ⊕_) (cong (_⊕ r) (ok t x r) ∙ sym (⊕-assoc f (read x false) r))
         ∙ ⊕-invol f (read x false ⊕ r)
         ∙ sym (Bit.mask (read x) (onto x) r) ∙ works x r b p

  -- One blind tick: the update can use the observed ticket and memory,
  -- but cannot read any physical level. The terminal decoder can use all
  -- levels and may already include a common suffix of active observations.
  module Blind {Ticket : Type₀} (gate : Ticket → X ≃ X)
               (idle : Ticket) (stay : ∀ x → fst (gate idle) x ≡ x)
               (update : Ticket → Bool → Bool) (answer : X → Bool → Bool)
               (exact : ∀ t x r b → Reach x r b →
                        answer (fst (gate t) x) (update t r) ≡ b) where
    read : X → Bool → Bool
    read x r = answer x (update idle r)

    works : Cut.Exact Reach read
    works x r b p = cong (λ y → answer y (update idle r)) (sym (stay x))
                  ∙ exact idle x r b p

    open Now read works

    -- Equality for all memory inputs, not merely some protected records.
    transport-law : ∀ t x r → answer (fst (gate t) x) (update t r) ≡ read x r
    transport-law t x r = exact t x r _ (live x r)

    onto-after : ∀ x b → Σ[ s ∈ Bool ] answer x s ≡ b
    onto-after x b = update idle (fst (onto x b)) , snd (onto x b)

    -- A single fixed word makes this ticket's memory update agree
    -- with idle on both inputs. The word need not be a common fixed point.
    same-update : ∀ t z → fst (gate t) z ≡ z → ∀ r → update t r ≡ update idle r
    same-update t z fixed r = Bit.injective (answer z) (onto-after z) _ _
      (cong (λ y → answer y (update t r)) (sym fixed) ∙ transport-law t z r)

    module Connected (fix : ∀ t → Σ[ z ∈ X ] fst (gate t) z ≡ z)
                     (connected : ∀ (p : X → Bool) →
                       (∀ t x → p (fst (gate t) x) ≡ p x) → ∀ x y → p x ≡ p y) where
      independent : ∀ x y r → read x r ≡ read y r
      independent x y r = connected (λ z → read z r)
        (λ t z → cong (answer (fst (gate t) z)) (sym (same-update t
                    (fst (fix t)) (snd (fix t)) r)) ∙ transport-law t z r) x y

      -- Before the tick, memory alone already decodes the old bit.
      protected : ∀ ref x r b → Reach x r b → read ref r ≡ b
      protected ref x r b p = independent ref x r ∙ works x r b p

      impossible : ∀ {x y r} → Reach x r false → Reach y r true → ⊥
      impossible {x} p q = false≢true
        (sym (works _ _ _ p) ∙ protected x _ _ _ q)

-- Active counterpart. Read a binary feature of the current word and
-- the same feature pulled back through the ticket. For a local gate this
-- can be executed on its affected levels when the feature is local.
-- At this interface the update is atomic. No bound on work is assumed.
module Active {X Ticket : Type₀} (gate : Ticket → X ≃ X) (feature : X → Bool) where
  refresh : Ticket → X → Bool → Bool
  refresh t y r = feature y ⊕ (feature (invEq (gate t) y) ⊕ r)

  step : ∀ t x r → let y = fst (gate t) x in
         feature y ⊕ refresh t y r ≡ feature x ⊕ r
  step t x r = ⊕-invol (feature (fst (gate t) x)) _
             ∙ cong (λ z → feature z ⊕ r) (retEq (gate t) x)

  -- Newest ticket first. The memory starts blank for all preparations.
  word : List Ticket → X → X
  word [] x = x
  word (t ∷ h) x = fst (gate t) (word h x)

  memory : List Ticket → X → Bool
  memory [] x = false
  memory (t ∷ h) x = refresh t (word (t ∷ h) x) (memory h x)

  retained : ∀ h x → feature (word h x) ⊕ memory h x ≡ feature x
  retained [] x = ⊕-identityʳ (feature x)
  retained (t ∷ h) x = step t (word h x) (memory h x) ∙ retained h x

  -- Whenever the tracked feature is unchanged, refresh is the identity.
  skip : ∀ t x → feature (fst (gate t) x) ≡ feature x →
         ∀ r → refresh t (fst (gate t) x) r ≡ r
  skip t x p r = cong₂ _⊕_ p (cong (λ z → feature z ⊕ r) (retEq (gate t) x))
               ∙ ⊕-invol (feature x) r

  blank : ∀ h x → word h x ≡ x → memory h x ≡ false
  blank h x p =
    let f = feature (word h x) in
    sym (⊕-invol f (memory h x))
    ∙ cong (f ⊕_) (retained h x ∙ sym (cong feature p) ∙ sym (⊕-identityʳ f))
    ∙ ⊕-invol f false

  -- An all-idle history is enough to exclude a memory-only reader
  -- at that deadline, provided both initial answers are possible.
  no-copy : ∀ h x y → (feature x ≡ feature y → ⊥) → (∀ z → word h z ≡ z) →
            (guess : Bool → Bool) → (∀ z → guess (memory h z) ≡ feature z) → ⊥
  no-copy h x y apart still guess ok = apart (sym (ok x)
    ∙ cong guess (blank h x (still x) ∙ sym (blank h y (still y))) ∙ ok y)

-- Sharpness of the fixed-word assumption. Tickets on a binary word
-- either do nothing or flip it. A register of ticket parity suffices,
-- even though neither bit alone supplies the answer at every deadline.
module Flip where
  word parity : List Bool → Bool → Bool
  word [] x = x
  word (t ∷ h) x = t ⊕ word h x
  parity [] r = r
  parity (t ∷ h) r = t ⊕ parity h r

  cancel : ∀ t x r → (t ⊕ x) ⊕ (t ⊕ r) ≡ x ⊕ r
  cancel false x r = refl
  cancel true false false = refl
  cancel true false true = refl
  cancel true true false = refl
  cancel true true true = refl

  aligned : ∀ h x → word h x ⊕ parity h false ≡ x
  aligned [] x = ⊕-identityʳ x
  aligned (t ∷ h) x = cancel t (word h x) (parity h false) ∙ aligned h x

  forgotten : (read : Bool → Bool) → (∀ t x → read (t ⊕ x) ≡ x) → ⊥
  forgotten read ok = false≢true (sym (ok false false) ∙ ok true true)
