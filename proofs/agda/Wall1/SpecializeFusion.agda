{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeFusion where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps
open import Wall1.SpecializeChain
open import Wall1.SpecializeReplay
import Wall1.CompositionSyntax as C

private variable
  V W Z : Set
  a b c : KTm V
  x y : Atom V
  xs ys us vs : List (Atom V)

append : Reissues xs ys → Reissues us vs → Reissues (xs ++ us) (ys ++ vs)
append none k = k
append (next e h) k = next e (append h k)

splice : (i : Image a) (j : Image b) (k : Image c) → Trace a xs b → Trace b ys c →
         decode (nf i) (nf k) ≡ decode (nf i) (nf j) ++ decode (nf j) (nf k)
splice i j k h u = unique-list (recover i k (cut h u)) (append (recover i j h) (recover j k u))

-- Equality of checked images. The direct map may itself already have
-- been normalized and the second map may be replaced pointwise.
module Along {V W Z : Set} (σ : Sub V W) (τ τ′ : Sub W Z) (ρ : Sub V Z)
             (later : τ ≃ τ′) (composite : τ′ ∘s σ ≃ ρ) where

  one : {x : Atom V} {y : Atom W} {a b : Atom Z} →
    Reissue (send σ x) y → Reissue (send τ y) a → Reissue (send ρ x) b → a ≡ b
  one {x = x} (issue p m refl) (issue q n refl) (issue r u refl) = cong₂ atom
    (square σ later composite (motive x) (correct p) q r)
    (square σ later composite (base x) (correct m) n u)

  all : (xs : List (Atom V)) {ys : List (Atom W)} {us vs : List (Atom Z)} →
    Reissues (map-list (send σ) xs) ys → Reissues (map-list (send τ) ys) us →
    Reissues (map-list (send ρ) xs) vs → us ≡ vs
  all [] none none none = refl
  all (x ∷ xs) (next p h) (next q j) (next r k) =
    cong₂ _∷_ (one {x = x} p q r) (all xs h j k)

  -- Decoding the normalized endpoints after the first stage and again
  -- after the second gives the same list as composing before decoding.
  endpoints : {a b : KTm V} (i : Image (subst σ a)) (j : Image (subst σ b))
    (u : Image (subst τ (nf i))) (v : Image (subst τ (nf j)))
    (s : Image (subst ρ a)) (t : Image (subst ρ b)) →
    decode (nf u) (nf v) ≡ decode (nf s) (nf t)
  endpoints {a} {b} i j u v s t = cong₂ decode
    (square σ later composite a (correct i) u s)
    (square σ later composite b (correct j) v t)

  -- Any predicate may contain further dependent binders. Specialize
  -- the complete transport request, including the supplied evidence.
  -- Neither endpoint of the requested action is rewritten by Unit beta.
  predicate : (e : EqContract V) (D : KTm (Lift V)) (d : KTm V)
    {cache : Frame W} → Equivalent (on-frame σ (frame e D d)) cache →
    Equivalent (on-frame τ cache) (frame (subst-eq ρ e) (subst (lift-sub ρ) D) (subst ρ d))
  predicate e D d {cache} ok rewrite sym (frame-law ρ e D d) =
    agrees (at (source-type q) (starts ok)) (at (target-type q) (stops ok))
           (at (subject q) (evidence ok))
    where
    q = frame e D d
    at : (t : KTm V) {c : KTm W} → subst σ t ≈ c → subst τ c ≈ subst ρ t
    at t h = via (both later (back h)) (via (by-eq (subst-comp τ′ σ t)) (replace composite t))

-- Recoverability is stable under further conversion bridges. In the
-- experimental closure, lift each accepted step through a fixed open
-- predicate, allowing cuts at a matching intermediate type only.
module Use {V : Set} (T : KTm V) (Check : Atom V → Set) (D : KTm (Lift V))
           (evidence : KTm V → Set)
           (convert : ∀ {a b} → a ≈ b → evidence a → evidence b)
           (apply : ∀ x → Policy.Ready T Check x →
                    evidence (C.cut (source x) D) → evidence (C.cut (base x) D)) where
  module H = Policy T Check
  transport : ∀ {a b} → H.Run a b → evidence (C.cut a D) → evidence (C.cut b D)
  transport = H.fold (λ a b → evidence (C.cut a D) → evidence (C.cut b D))
    (λ e → convert (fill e D)) apply (λ f g x → g (f x))

-- An earlier Run creates no entitlement to bypass the new authority.
-- Given normal images, only one list of rechecks could possibly work.
module New {V W : Set} (σ : Sub V W) {a b : KTm V} {xs : List (Atom V)}
           (old : Trace a xs b) (i : Image (subst σ a)) (j : Image (subst σ b))
           (T : KTm W) (Check : Atom W → Set) where
  module H = Policy T Check
  wanted = decode (nf i) (nf j)
  new-inputs = recover i j (push σ old)
  require : H.Run (subst σ a) (subst σ b) → Each H.Ready wanted
  require h = H.passed (H.necessary i j h)
  sufficient : Each H.Ready wanted → H.Run (subst σ a) (subst σ b)
  sufficient = replay {T = T} {Check} i j (push σ old)
