{-# OPTIONS --safe --without-K #-}

-- Paper 3. A record constrains complete histories. The target P may
-- concern arbitrarily late events. No finite bound on the future, or
-- decision procedure for P, is assumed in the logical results.
module SelectionDepth.LocalCertification where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

data ⊥ : Set where

¬_ : Set → Set
¬ P = P → ⊥

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

record _↔_ (P Q : Set) : Set where
  constructor iff
  field
    to   : P → Q
    from : Q → P
open _↔_

private
  absurd : {X : Set} → ⊥ → X
  absurd ()

  sym : {X : Set} {a b : X} → a ≡ b → b ≡ a
  sym refl = refl

  trans : {X : Set} {a b c : X} → a ≡ b → b ≡ c → a ≡ c
  trans refl e = e

  subst : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
  subst P refl p = p

  impossible : false ≡ true → ⊥
  impossible ()

data Member {X : Set} (x : X) : List X → Set where
  here  : ∀ {xs} → Member x (x ∷ xs)
  there : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

-- The positive certificate is maximal in the order of acceptance:
-- every sound local certificate implies it. The negative certificate
-- is obtained by applying exactly the same law to the opposite claim.
module Record {W R : Set} (q : W → R) where
  At : R → Set
  At r = Σ W (λ w → q w ≡ r)

  module Target (P : W → Set) where
    Certain Possible : R → Set
    Certain r = ∀ w → q w ≡ r → P w
    Possible r = Σ W (λ w → Σ (q w ≡ r) (λ _ → P w))

    Sound : (R → Set) → Set
    Sound C = ∀ w → C (q w) → P w

    sound : Sound Certain
    sound w certificate = certificate w refl

    strongest : ∀ {C} → Sound C → ∀ r → C r → Certain r
    strongest ok r proof w refl = ok w proof

    -- Constancy is expressed by mutual implication, since ordered
    -- pairs of histories may be supplied in either direction.
    Constant : Set
    Constant = ∀ u v → q u ≡ q v → P u → P v

    Exact : (R → Set) → Set
    Exact C = ∀ w → C (q w) ↔ P w

    necessary : ∀ {C} → Exact C → Constant
    necessary {C} exact u v e p =
      to (exact v) (subst C e (from (exact u) p))

    sufficient : Constant → Exact Certain
    sufficient stable w = iff (sound w) (λ p v e → stable w v (sym e) p)

    possible-exact : Constant → Exact Possible
    possible-exact stable w = iff
      (λ { (v , e , p) → stable v w e p }) (λ p → w , refl , p)

    -- Boolean implementation is a separate question. On a covered
    -- record space, a representative and a decision on each history
    -- supply a decision for possibility under constancy.
    Decide : (R → Bool) → Set
    Decide d = Exact (λ r → d r ≡ true)

    implement : Constant → (∀ r → Dec (Possible r)) → Σ (R → Bool) Decide
    implement stable check = decide , valid
      where
      decide : R → Bool
      decide r with check r
      ... | yes _ = true
      ... | no _  = false

      valid : Decide decide
      valid w with check (q w)
      ... | yes z = iff (λ _ → to (possible-exact stable w) z) (λ _ → refl)
      ... | no n = iff (λ e → absurd (impossible e))
                       (λ p → absurd (n (w , refl , p)))

    represented : Constant → (∀ r → At r) → (∀ w → Dec (P w)) →
                  Σ (R → Bool) Decide
    represented stable rep check = implement stable decide
      where
      decide : ∀ r → Dec (Possible r)
      decide r with rep r
      ... | v , e with check v
      ...   | yes p = yes (v , e , p)
      ...   | no n = no λ { (w , f , p) → n (stable w v (trans f (sym e)) p) }

    -- More observations can only enlarge the sound acceptance region.
    -- The refinement maps the same histories and keeps the target fixed.
    refine : {T : Set} (later : W → T) (forget : T → R) →
             (∀ w → forget (later w) ≡ q w) →
             ∀ t → Certain (forget t) → ∀ w → later w ≡ t → P w
    refine later forget law t proof w refl = proof w (sym (law w))

  module Audit (P : W → Set) where
    module Pos = Target P
    module Neg = Target (λ w → ¬ P w)

    exclusive : ∀ {r} → At r → Pos.Certain r → Neg.Certain r → ⊥
    exclusive (w , e) p n = n w e (p w e)

    -- A single pair of completions suffices to refute exactness.
    obstruction : ∀ {r} → Pos.Possible r → Neg.Possible r → ¬ Pos.Constant
    obstruction (u , e , p) (v , f , n) stable =
      n (stable u v (trans e (sym f)) p)

    -- No appeal to excluded middle is needed in this direction.
    ruled-out : ∀ r → Neg.Certain r ↔ (¬ Pos.Possible r)
    ruled-out r = iff (λ { n (w , e , p) → n w e p })
                       (λ n w e p → n (w , e , p))

    data Status (r : R) : Set where
      empty : ¬ At r → Status r
      positive : At r → Pos.Certain r → Status r
      negative : At r → Neg.Certain r → Status r
      mixed : Pos.Possible r → Neg.Possible r → Status r

    -- Finiteness is a sufficient implementation condition. Omitting
    -- a continuation from the census invalidates the completeness proof.
    module Finite (ws : List W) (covers : ∀ w → Member w ws)
                  (eq : ∀ a b → Dec (_≡_ {A = R} a b))
                  (check : ∀ w → Dec (P w)) where
      private
        scan : (Q : W → Set) → (∀ w → Dec (Q w)) → (xs : List W) →
               Dec (Σ W (λ w → Σ (Member w xs) (λ _ → Q w)))
        scan Q test [] = no (λ { (w , () , _) })
        scan Q test (w ∷ xs) with test w
        ... | yes h = yes (w , here , h)
        ... | no n with scan Q test xs
        ...   | yes (u , i , p) = yes (u , there i , p)
        ...   | no m = no λ { (_ , here , p) → n p ; (u , there i , p) → m (u , i , p) }

        seek : ∀ Q → (∀ w → Dec (Q w)) → ∀ r → Dec (Target.Possible Q r)
        seek Q test r with scan (λ w → Σ (q w ≡ r) (λ _ → Q w)) local ws
          where
          local : ∀ w → Dec (Σ (q w ≡ r) (λ _ → Q w))
          local w with eq (q w) r
          ... | no n = no λ { (e , _) → n e }
          ... | yes e with test w
          ...   | no n = no λ { (_ , p) → n p }
          ...   | yes p = yes (e , p)
        ... | yes (w , _ , hit) = yes (w , hit)
        ... | no n = no λ { (w , hit) → n (w , covers w , hit) }

        opposite : ∀ w → Dec (¬ P w)
        opposite w with check w
        ... | yes p = no (λ n → n p)
        ... | no n = yes n

        forced : ∀ r → ¬ Neg.Possible r → Pos.Certain r
        forced r n w e with check w
        ... | yes p = p
        ... | no m = absurd (n (w , e , m))

      classify : ∀ r → Status r
      classify r with seek P check r | seek _ opposite r
      ... | yes h | yes k = mixed h k
      ... | yes (w , e , _) | no n = positive (w , e) (forced r n)
      ... | no n | yes (w , e , _) = negative (w , e) (from (ruled-out r) n)
      ... | no n | no m = empty λ { (w , e) → n (w , e , forced r m w e) }

      exact : Pos.Constant → Σ (R → Bool) Pos.Decide
      exact stable = Pos.implement stable (seek P check)

  -- Bounded or unbounded recovery. A protocol may itself be adaptive.
  -- Uniform means it is chosen now, without knowing the completion.
  module Recovery {Protocol : Set} (works : W → Protocol → Set) where
    Recoverable : W → Set
    Recoverable w = Σ Protocol (works w)

    module A = Audit Recoverable
    PerHistory = A.Pos.Certain
    CertainlyLost = A.Neg.Certain

    Uniform : R → Set
    Uniform r = Σ Protocol (λ p → ∀ w → q w ≡ r → works w p)

    weaker : ∀ r → Uniform r → PerHistory r
    weaker r (p , ok) w e = p , ok w e

    seal : ∀ r → CertainlyLost r ↔ (¬ A.Pos.Possible r)
    seal = A.ruled-out

-- Two histories agree at the early record. A later intervention
-- determines whether a specified report reaches the laboratory.
-- This models availability of that report, not permanent loss of
-- coherence under every physically allowed protocol.
module Control where
  module Early = Record (λ (_ : Bool) → tt)
  module Late = Record (λ (b : Bool) → b)
  delivered : Bool → Set
  delivered b = b ≡ true

  module A = Early.Audit delivered
  mixed : A.Status tt
  mixed = A.mixed (true , refl , refl) (false , refl , impossible)

  no-earlier-test : ∀ d → ¬ A.Pos.Decide d
  no-earlier-test d ok =
    A.obstruction (true , refl , refl) (false , refl , impossible)
      (A.Pos.necessary {λ r → d r ≡ true} ok)

  later-test : Late.Target.Decide delivered (λ b → b)
  later-test w = iff (λ p → p) (λ p → p)

  -- Separate experiment. Available protocols are two fixed guesses.
  -- There is no feedback. Both histories admit a recovery protocol
  -- but neither particular protocol succeeds on both histories.
  module Guess = Early.Recovery (λ w p → w ≡ p)
  individually : Guess.PerHistory tt
  individually w _ = w , refl

  no-uniform : ¬ Guess.Uniform tt
  no-uniform (p , ok) = impossible (trans (ok false refl) (sym (ok true refl)))

  not-sealed : ¬ Guess.CertainlyLost tt
  not-sealed n = n true refl (individually true refl)
