{-# OPTIONS --safe --without-K #-}

module Wall1.PartialReconciliation where

-- Multiple comparisons without a total matching, inverse, transport
-- family, or a fixed size for the space obtained by reconciliation.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _×_; _,_; cong; trans; sym; Iso; Injective; iso-to-inj)
open Iso

record Contexts (X Y I : Set) : Set₁ where
  field
    space : I → Set
    l : (i : I) → X → space i
    r : (i : I) → Y → space i
    keepsL : ∀ i → Injective (l i)
    keepsR : ∀ i → Injective (r i)

  Joins : I → X → Y → Set
  Joins i x y = l i x ≡ r i y

  -- A recoding of the entire decorated realization. Even the common
  -- space and the names used for both marks are allowed to change.
  record Change (i : I) (x : X) (y : Y) (j : I) (u : X) (v : Y) : Set where
    field
      a : Iso X X
      b : Iso Y Y
      h : Iso (space i) (space j)
      lx : to a x ≡ u
      ry : to b y ≡ v
      left : (s : X) → to h (l i s) ≡ l j (to a s)
      right : (t : Y) → to h (r i t) ≡ r j (to b t)

    carry : ∀ s t → Joins i s t → Joins j (to a s) (to b t)
    carry s t p = trans (sym (left s)) (trans (cong (to h) p) (right t))

    forward : Joins i x y → Joins j u v
    forward p = trans (sym (cong (l j) lx)) (trans (carry x y p) (cong (r j) ry))

    backward : Joins j u v → Joins i x y
    backward p = iso-to-inj h
      (trans (left x) (trans (cong (l j) lx)
        (trans p (trans (sym (cong (r j) ry)) (sym (right y))))))

  -- No marks are inspected by the old rule. A recoding need only
  -- supply another allowed realization with the renamed contacts.
  Closed : (I → Set) → Set
  Closed old = (i : I) → old i → (a : Iso X X) (b : Iso Y Y) →
                Σ I (λ j → old j ×
                  ((s : X) (t : Y) → Joins i s t → Joins j (to a s) (to b t)))

  Overlap : (I → Set) → Set
  Overlap old = Σ I (λ i → old i × Σ X (λ s → Σ Y (Joins i s)))

  module At (x : X) (y : Y) (allow : I → Set) where
    -- Fixed x,y. Requiring all old comparisons to be retained here
    -- is weaker than requiring every future permission to be blind.
    record Split : Set where
      constructor split
      field
        i j : I
        first : allow i
        second : allow j
        hit : Joins i x y
        z : Y
        elsewhere : Joins j x z
        different : ¬ (z ≡ y)

      miss : ¬ Joins j x y
      miss p = different (keepsR j (trans (sym elsewhere) p))

      distinct : ¬ (i ≡ j)
      distinct p = miss (move p hit)
        where
        move : ∀ {k k'} → k ≡ k' → Joins k x y → Joins k' x y
        move refl h = h

      inequivalent : ¬ Change i x y j x y
      inequivalent c = miss (Change.forward c hit)

      -- Allow the two experiments to have entirely different charts.
      survives : ∀ {k u v m s t} → Change i x y k u v → Change j x y m s t →
                 ¬ Change k u v m s t
      survives c d e = miss (Change.backward d (Change.forward e (Change.forward c hit)))

    -- Nonempty overlap is enough. Only the orbits of the particular
    -- old contact matter. No full permutation group has to be generated.
    force : (old : I → Set) → Closed old → (o : Overlap old) →
            ((i : I) → old i → allow i) →
            let s = fst (_×_.proj₂ (snd o))
                t = fst (snd (_×_.proj₂ (snd o)))
            in (a : Iso X X) → to a s ≡ x →
               (b : Iso Y Y) → to b t ≡ y →
               (d : Iso Y Y) → ¬ (to d t ≡ y) → Split
    force old closed (k , ok , s , t , p) keep a u b v d ne
      with closed k ok a b | closed k ok a d
    ... | (i , pi , ci) | (j , pj , cj) =
      split i j (keep i pi) (keep j pj)
        (trans (sym (cong (l i) u)) (trans (ci s t p) (cong (r i) v)))
        (to d t) (trans (sym (cong (l j) u)) (cj s t p)) ne

-- A proper partial overlap. The two embeddings together cover exactly
-- three places. Only one pair of slots is ever identified.
module OneContact where
  open import Wall1.TwoPins using (equal; yes; separates; flip; moved; reach; same-answer)
  open import Wall1.IndependentFork using (local; L; R; pin; Retained; prepared;
                                         left-first; right-first; different-orders)

  data Place : Set where both justL justR : Place

  left right : Bool → Place
  left true = both
  left false = justL
  right true = both
  right false = justR

  left-inj : Injective left
  left-inj {false} {false} _ = refl
  left-inj {true} {true} _ = refl

  right-inj : Injective right
  right-inj {false} {false} _ = refl
  right-inj {true} {true} _ = refl

  only : ∀ u v → left u ≡ right v → (u ≡ true) × (v ≡ true)
  only false false ()
  only false true ()
  only true false ()
  only true true _ = refl , refl

  -- A proposal supplies the two positions to identify, not the marks.
  data Offer : Set where
    tie : Bool → Bool → Offer

  partial : Contexts Bool Bool Offer
  Contexts.space partial i = Place
  Contexts.l partial (tie a b) s = left (equal a s)
  Contexts.r partial (tie a b) t = right (equal b t)
  Contexts.keepsL partial (tie a b) p = separates a (left-inj p)
  Contexts.keepsR partial (tie a b) p = separates b (right-inj p)

  open Contexts partial

  contact : ∀ a b → Joins (tie a b) a b
  contact a b = trans (cong left (yes a)) (sym (cong right (yes b)))

  unique : ∀ a b s t → Joins (tie a b) s t → (s ≡ a) × (t ≡ b)
  unique a b s t p with only (equal a s) (equal b t) p
  ... | u , v = separates a (trans u (sym (yes a))) , separates b (trans v (sym (yes b)))

  proper : ∀ a b t → ¬ Joins (tie a b) (flip a) t
  proper a b t p = moved a (_×_.proj₁ (unique a b (flip a) t p))

  allow : Offer → Set
  allow _ = ⊤

  closed : Closed allow
  closed (tie s t) _ a b = tie (to a s) (to b t) , tt ,
    λ u v p → trans (cong left (same-answer a s u))
        (trans p (sym (cong right (same-answer b t v))))

  seed : Overlap allow
  seed = tie false false , tt , false , false , contact false false

  theorem : ∀ x y → At.Split x y allow
  theorem x y = At.force x y allow allow closed seed (λ _ p → p)
    (fst a) (snd a) (fst b) (snd b) (fst d) (λ p → moved y (trans (sym (snd d)) p))
    where
    a = reach false x
    b = reach false y
    d = reach false (flip y)

  at-history : ∀ x y → ¬ (left-first x y ≡ right-first x y) ×
    Retained (prepared x y) (local L x) × Retained (prepared x y) (local R y) ×
    At.Split (pin (local L x)) (pin (local R y)) allow
  at-history x y = different-orders x y , refl , refl , theorem x y
