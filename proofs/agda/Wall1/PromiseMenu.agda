{-# OPTIONS --safe --without-K #-}

module Wall1.PromiseMenu where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; _⊎_; inl; inr; sym; trans; cong; Iso; Injective)
open Iso
open import Wall1.Marginal using (Dec)
open import Wall1.Commitment using (System; module Reach)
open System
open import Wall1.LocalExtension using (Local; module Fork)
open import Wall1.Reconciliation using (module Pair)
import Wall1.IndependentFork as F
import Wall1.PrivateFrames as Relay
import Wall1.TwoPins as Two

-- The postcondition is a retained fact of the named owner, recoverable
-- from its local view. The list of instructions can depend on the label.
module Program {S : System} {Z : Set} (owner : Local S)
               (label : Z → Fact S)
               (visible : ∀ z h k → Local.see owner h ≡ Local.see owner k →
                          Holds S h (label z) → Holds S k (label z)) where
  open Local owner

  record Success (h : H S) (z : Z) : Set where
    constructor witness
    field
      commands : List Command
      final : H S
      run : Run h commands final
      established : Holds S final (label z)
    keeps : (f : Fact S) → Holds S h f → Holds S final f
    keeps = Reach.persist (steps run)

  lift-run : ∀ {h k z} → see k ≡ see h → Success h z → Success k z
  lift-run {k = k} {z = z} e (witness cs l t p) with replay t k e
  ... | j , tr , q = witness cs j tr (visible z l j (sym q) p)

  -- Apply with the receiver as owner. The previously sealed promise
  -- and the old private postcondition now hold in ONE lawful successor.
  after : ∀ {h k z} → see k ≡ see h → Success h z →
          (f : Fact S) → Holds S k f →
          Σ (H S) (λ l → Holds S l f × Holds S l (label z) ×
                          Σ (List Command) (λ cs → Run k cs l))
  after e u f p with lift-run e u
  ... | w = final w , keeps w f p , established w , commands w , run w
    where open Success

  -- Reverse the order. The private pin y is already sealed at j.
  -- Comparisons below are realizable by alternatives from this ONE
  -- history, even if the two resulting histories cannot be merged.
  module At {X : Set} (x : X) (y : Z) (j : H S)
            (pin : Fact S) (fixed : Holds S j pin)
            (Certified : H S → Iso X Z → Set)
            (deliver : (z : Z) (k : H S) → Holds S k pin → Holds S k (label z) →
                       Σ (Iso X Z) (λ f → Certified k f × (to f x ≡ z))) where
    open Pair X Z
    open Success

    result : (z : Z) (u : Success j z) → Σ Link (λ f → Certified (final u) f × Hit x z f)
    result z u = deliver z (final u) (keeps u pin fixed) (established u)

    lands : (z : Z) (u : Success j z) → Hit x z (fst (result z u))
    lands z u = _×_.proj₂ (snd (result z u))

    -- Permission is generated from actual executable traces. No
    -- recoding, prior family of allowed bijections or totality assumed.
    allow : Z → Link → Set
    allow v f = (v ≡ y) × Σ Z (λ z → Σ (Success j z) (λ u → fst (result z u) ≡ f))

    module M = Policy.At allow x y

    operation : (z : Z) → Success j z → M.Op
    operation z u = fst (result z u) , refl , z , u , refl

    split : Success j y → (z : Z) → ¬ (z ≡ y) → Success j z → M.Split
    split a z diff b = M.split (operation y a) (operation z b) (lands y a)
      (λ hit → diff (trans (sym (lands z b)) hit))

    -- It suffices to replay one successful order from the older
    -- prefix if the matching one is already available.
    from-old : ∀ {h} → see j ≡ see h → Success j y →
               (z : Z) → ¬ (z ≡ y) → Success h z → M.Split
    from-old e a z diff b = split a z diff (lift-run e b)

    -- With no split, a single matching order makes every other
    -- address impossible. Equality is decidable only where requested.
    only : (eq : (u v : Z) → Dec (u ≡ v)) → ¬ M.Split → Success j y →
           (z : Z) → Success j z → z ≡ y
    only eq no a z b with eq z y
    ... | inl p = p
    ... | inr diff = impossible (no (split a z diff b))
      where
      impossible : ⊥ → z ≡ y
      impossible ()

  -- Is the sender really unable to distinguish the private marks?
  -- If every matching call works and each sender can execute only
  -- matching calls, the mark is recoverable at least up to equality
  -- of views. No decision of reachability or search assumption here.
  module Disclosure (marked : Z → H S)
                    (diagonal : (y : Z) → Success (marked y) y)
                    (only : (y z : Z) → Success (marked y) z → z ≡ y) where
    distinct : Injective (λ y → see (marked y))
    distinct {u} {v} p = only v u (lift-run (sym p) (diagonal u))

-- Two callable addresses suffice. Only the order at the matching
-- state is required for each. The one bit of local information tested
-- here is decidable equality with the issuer's view in the true case.
module Alternative {S : System} {X : Set} (sender : Local S)
                   (label pin : Bool → Fact S)
                   (visible : ∀ z h k → Local.see sender h ≡ Local.see sender k →
                              Holds S h (label z) → Holds S k (label z))
                   (marked : Bool → H S) (resident : Holds S (marked false) (pin false))
                   (x : X) (Certified : H S → Iso X Bool → Set)
                   (deliver : ∀ z k → Holds S k (pin false) → Holds S k (label z) →
                              Σ (Iso X Bool) (λ f → Certified k f × (to f x ≡ z))) where
  module P = Program sender label visible
  module A = P.At x false (marked false) (pin false) resident Certified deliver
  open Local sender
  view : Bool → View
  view b = see (marked b)

  verdict : ((b : Bool) → P.Success (marked b) b) →
            ((v : View) → Dec (v ≡ view true)) →
            A.M.Split ⊎ Σ (View → Bool) (λ read → (b : Bool) → read (view b) ≡ b)
  verdict aligned test with test (view false)
  ... | inl p = inl (A.from-old p (aligned false) true (λ ()) (aligned true))
  ... | inr n = inr (read , recovers)
    where
    read : View → Bool
    read v with test v
    ... | inl _ = true
    ... | inr _ = false
    recovers : ∀ b → read (view b) ≡ b
    recovers false with test (view false)
    ... | inr _ = refl
    ... | inl p with n p
    ...   | ()
    recovers true with test (view true)
    ... | inl _ = refl
    ... | inr m with m refl
    ...   | ()

-- On two positions an executable local test for just ONE address
-- is sufficient to decode the other owner's mark in the rigid case.
module OneQuestion {V : Set} (view : Bool → V) (accept : V → Bool)
                   (yes : accept (view true) ≡ true)
                   (only : (y : Bool) → accept (view y) ≡ true → true ≡ y) where
  recover : (y : Bool) → accept (view y) ≡ y
  recover true = yes
  recover false with accept (view false) in p
  ... | false = refl
  ... | true = only false p

module Example (x : Bool) where
  open F
  open Fork
  module Order = Program leftOwner (local L) (λ z h k p q → trans (sym p) q)
  module Choice = Program rightOwner (local R) (λ z h k p q → trans (sym p) q)

  before : (z : Bool) → Order.Success initial z
  before z = Order.witness (z ∷ []) (sent z) (send z) refl

  independent : (z y : Bool) → Choice.Success (sent z) y
  independent z y = Choice.lift-run refl
    (Choice.witness (y ∷ []) (marked y) (mark y) refl)

  -- Here the independent order actually binds delivery. This is a
  -- supplied public meaning for the left bit. Fork alone has no such law.
  module Fixed (y : Bool) where
    module A = Order.At x y (marked y) (local R y) refl
      (λ h f → Retained h (local L (to f x)))
      (λ z k _ q → Relay.relay x z , trans q (sym (cong locked (Relay.hits x z))) , Relay.hits x z)

    comparisons : A.M.Split
    comparisons = A.from-old refl (Order.lift-run refl (before y))
      (Two.flip y) (Two.moved y) (before (Two.flip y))
