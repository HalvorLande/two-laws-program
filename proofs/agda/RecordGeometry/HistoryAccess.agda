{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.HistoryAccess where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq; compEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Nat using (suc; _+_; +-suc; snotz)
open import Cubical.Relation.Nullary.Base using (Discrete; yes; no)
open import RecordGeometry.LocalEquilibrium using (Word; a; b; level; mirror; shell)

-- Sites carry ordered pairs of total energy 3 each. Histories act only
-- by permuting sites. The newest exchange is at the head of the list.
module Routing {Site Step : Type₀} (action : Step → Site ≃ Site) where
  History = List Step
  State = Site → Word

  net : History → Site ≃ Site
  net [] = idEquiv Site
  net (s ∷ h) = compEquiv (net h) (action s)

  dest : History → Site → Site
  dest h = fst (net h)

  after : History → State → State
  after h x j = x (invEq (net h) j)

  fixed-energy : ∀ h x j → let w = after h x j in level w + level (mirror w) ≡ 3
  fixed-energy h x j = shell (after h x j)

  -- A pre-named site needs a single address register updated online.
  -- For a late query retain the entire destination map, still without
  -- storing the chronological exchange transcript.
  update : ∀ s h i → dest (s ∷ h) i ≡ fst (action s) (dest h i)
  update s h i = refl

  one-read : ∀ h i x → after h x (dest h i) ≡ x i
  one-read h i x = cong x (retEq (net h) i)

  -- Any final word can have resulted from any given history. The
  -- initial word used here stays on the same energy shell.
  before : History → State → State
  before h y i = y (dest h i)

  onto : ∀ h y → after h (before h y) ≡ y
  onto h y = funExt λ j → cong y (secEq (net h) j)

  module Tests (dec : Discrete Site) where
    mark : Site → State
    mark i j with dec i j
    ... | yes _ = a
    ... | no _ = b

    hit : ∀ i → mark i i ≡ a
    hit i with dec i i
    ... | yes _ = refl
    ... | no p = Empty.rec (p refl)

    separate : ∀ i j → (∀ y → y i ≡ y j) → i ≡ j
    separate i j same = test (sym (same (mark i)) ∙ hit i)
      where
      test : mark i j ≡ a → i ≡ j
      test with dec i j
      ... | yes p = λ _ → p
      ... | no _ = λ p → Empty.rec (snotz (cong level p))

    -- The message depends only on history. Even if the decoder can
    -- inspect the entire final state, two histories with the same
    -- message must agree on every destination that may be queried.
    module Service {Code : Type₀} (save : History → Code)
                   (recover : Code → Site → State → Word) where
      Exact : Site → Type₀
      Exact i = ∀ h x → recover (save h) i (after h x) ≡ x i

      final : ∀ i → Exact i → ∀ h y → recover (save h) i y ≡ y (dest h i)
      final i ok h y = cong (recover (save h) i) (sym (onto h y))
                     ∙ ok h (before h y)

      named : ∀ i → Exact i → ∀ h k → save h ≡ save k → dest h i ≡ dest k i
      named i ok h k p = separate (dest h i) (dest k i) λ y →
        sym (final i ok h y) ∙ cong (λ c → recover c i y) p ∙ final i ok k y

      late : (∀ i → Exact i) → ∀ h k → save h ≡ save k → dest h ≡ dest k
      late ok h k p = funExt λ i → named i (ok i) h k p

    -- For a direct one-address read the address itself is forced.
    forced : ∀ h i j → (∀ x → after h x j ≡ x i) → j ≡ dest h i
    forced h i j ok = sym (secEq (net h) j)
                    ∙ cong (dest h) (separate (invEq (net h) j) i ok)

-- Three genuine adjacent transpositions, four sites. Their transcripts
-- can differ even with equal length and exactly the same net action.
module Control where
  data Site : Type₀ where A B C D : Site
  data Step : Type₀ where AB BC CD : Step

  swap : Step → Site → Site
  swap AB A = B
  swap AB B = A
  swap BC B = C
  swap BC C = B
  swap CD C = D
  swap CD D = C
  swap _ i = i

  twice : ∀ s i → swap s (swap s i) ≡ i
  twice AB A = refl
  twice AB B = refl
  twice AB C = refl
  twice AB D = refl
  twice BC A = refl
  twice BC B = refl
  twice BC C = refl
  twice BC D = refl
  twice CD A = refl
  twice CD B = refl
  twice CD C = refl
  twice CD D = refl

  action : Step → Site ≃ Site
  action s = isoToEquiv (iso (swap s) (swap s) (twice s) (twice s))

  open Routing action

  -- There are 3^n distinct such transcripts of length 2n, each made
  -- from genuine exchanges, all leaving every word intact.
  double halve : History → History
  double [] = []
  double (s ∷ h) = s ∷ s ∷ double h
  halve [] = []
  halve (s ∷ []) = []
  halve (s ∷ _ ∷ h) = s ∷ halve h

  decode : ∀ h → halve (double h) ≡ h
  decode [] = refl
  decode (s ∷ h) = cong (s ∷_) (decode h)

  distinct : ∀ h k → double h ≡ double k → h ≡ k
  distinct h k p = sym (decode h) ∙ cong halve p ∙ decode k

  size : ∀ h → length (double h) ≡ length h + length h
  size [] = refl
  size (s ∷ h) = cong suc (cong suc (size h) ∙ sym (+-suc (length h) (length h)))

  invisible : ∀ h i → dest (double h) i ≡ i
  invisible [] i = refl
  invisible (s ∷ h) i = twice s (dest (double h) i) ∙ invisible h i

  untouched : ∀ h x → after (double h) x ≡ x
  untouched h x = funExt λ i → cong (after (double h) x) (sym (invisible h i))
                             ∙ one-read (double h) i x

  -- The first move differs, then AB is common. A moves to B in both
  -- histories, while B ends up at C in one history and A in the other.
  left right : History
  left = AB ∷ BC ∷ []
  right = AB ∷ CD ∷ []

  same-address : dest left A ≡ dest right A
  same-address = refl

  probe : State
  probe C = b
  probe _ = a

  different-net : dest left ≡ dest right → ⊥
  different-net p = snotz (cong (λ f → level (probe (f B))) p)

  -- Even full inspection of the final state cannot repair the loss
  -- when only the tracked address of A is supplied and B is requested.
  lost : (recover : Site → State → Word) →
         (∀ h x → recover (dest h A) (after h x) ≡ x B) → ⊥
  lost recover ok = snotz (cong level (sym (answer left)
                    ∙ cong (λ j → recover j probe) same-address ∙ answer right))
    where
    answer : ∀ h → recover (dest h A) probe ≡ probe (dest h B)
    answer h = cong (recover (dest h A)) (sym (onto h probe)) ∙ ok h (before h probe)
