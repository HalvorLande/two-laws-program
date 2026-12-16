{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectImageRestriction where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.FunIndexBackend using (C; C-map; C-point; C-exact; C-agree)
open import Wall1.TransportJoin using (_≈_; same; via; back; forward; unique)
open import Wall1.TransportCongruence using (move; apps; ren; by-eq; respect; to-normal)
open import Wall1.FunIndexBackendClients using (Agree; sub)
open import Wall1.ConsumerSyntax using (Empty)
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectImage
open import Agda.Builtin.Nat using (Nat; _+_)
open import LawV2.SelfContainmentGenerativity using (Fin; _≤_; fin-inj-le)
open import Wall1.FunIndexClosed using (Name; prefix; module Answers) renaming (A to fibre)
open import Wall1.FunIndexClosedSyntax using (Der)
open import Wall1.CompositionSyntax using (here; up; one; drop)

-- At a fixed raw fibre, right descends exactly for live indices.
-- For typed data the converse only uses a distinguishable pair.
module At {V : Set} (A r : KTm V) where
  Coherent : Set
  Coherent = ∀ (a b : Image V) → carrier a ≈ A → index a ≈ r →
             a ≃ b → right a ≈ right b

  enough : Live r → Coherent
  enough h a b _ e = second {a = a} {b} (λ d → h (via (back e) d))

  forced : Coherent → ∀ x y → r ≈ k-unit → x ≈ y
  forced h x y e = h (packet A r x x) (packet A r x y) same same
    (same , same , C-agree {z = r} {A = A} (same , inl e))

  needed : Coherent → Live r
  needed h e with unique (λ ()) (λ ()) (forced h k-unit k-unit-ty e)
  ... | ()

  natural : ∀ {W : Set} (σ : Sub V W) (a : Image V) →
            right (act σ a) ≈ subst σ (right a)
  natural σ a = same

  -- On restricted data the exact test is pairwise. Even a
  -- point specialization is harmless if it also merges the pair.
  module Pair (x y v : KTm V) {W : Set} (σ : Sub V W) where
    open Image
    a = act σ (packet A r x y)
    b = act σ (packet A r x v)
    Reflects = a ≃ b → subst σ y ≈ subst σ v
    Condition = subst σ r ≈ k-unit → subst σ y ≈ subst σ v

    necessary : Reflects → Condition
    necessary h e = h (write {a = a} {b} same same same (inl e))

    sufficient : Condition → Reflects
    sufficient h e = either (snd (read {a = a} {b} e))
      where
      either : ((subst σ r ≈ k-unit) ⊎ (subst σ y ≈ subst σ v)) →
               subst σ y ≈ subst σ v
      either (inl p) = h p
      either (inr p) = p

-- Save a static record at a fresh index. The decoder may also
-- inspect the entire resulting packet after every substitution.
-- On the closed answer fragment even this extra input buys no
-- reduction in the required number of records.
module Static (I : Set) (x : KTm (Name I)) where
  module R = Answers I
  Answer : KTm (Name I) → Set₁
  Answer t = Der prefix t fibre
  raw : KTm (Name I) → Image (Lift (Name I))
  raw t = packet (up fibre) here (up x) (up t)
  module Record {X : Set} (save : ∀ {t} → Answer t → X) where
    Recovers : Set₁
    Recovers = ∀ {t u} (h : Answer t) (d : Answer u)
      {W : Set} (σ : Sub (Lift (Name I)) W) →
      act σ (raw t) ≃ act σ (raw u) → save h ≡ save d →
      subst σ (up t) ≈ subst σ (up u)

    module B = R.Record save

    necessary : Recovers → B.Reflects
    necessary ok {t} {u} h d e = via (back (by-eq (drop k-unit t)))
      (via (ok h d (one k-unit)
        (write {a = act (one k-unit) (raw t)} {act (one k-unit) (raw u)}
          same same same (inl same)) e)
        (by-eq (drop k-unit u)))

    sufficient : B.Reflects → Recovers
    sufficient ok h d σ _ e = move σ (ren free (ok h d e))

  attained : Record.Recovers R.origin
  attained = Record.sufficient R.origin R.sufficient

module Count (n k : Nat) (x : KTm (Name (Fin (n + 2)))) where
  open Static (Fin (n + 2)) x
  minimum : (save : ∀ {t} → Answer t → Fin k) →
            Record.Recovers save → n + 2 ≤ k
  minimum save ok = fin-inj-le (R.Record.canonical save)
    (R.Record.injective save (Record.necessary save ok))
