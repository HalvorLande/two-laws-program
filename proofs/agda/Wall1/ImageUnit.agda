{-# OPTIONS --safe --without-K #-}

module Wall1.ImageUnit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong)
open import Wall1.PointSyntax

private
  variable X Y Z : Set

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ⊥) → Dec A

Equality : Set → Set
Equality X = (x y : X) → Dec (x ≡ y)

as-eq : {s t : Tm X} → s ≡ t → s ≈ t
as-eq refl = same

unit-law : (t : Tm X) → plug v t ≈ t
unit-law (v x) = same
unit-law pt = same
unit-law (rec s t) = both (unit-law s) (unit-law t)

-- A composite can disappear completely only when both subterms do.
vanish : (s t : Tm X) → rec s t ≈ pt → Σ (s ≈ pt) (λ _ → t ≈ pt)
vanish s t p with nf t in eq | sound p
... | pt | e = complete e , complete eq
... | v _ | ()
... | rec _ _ | ()

at-point : (t : Tm X) → Dec (t ≈ pt)
at-point t with nf t in eq
... | pt = yes (complete eq)
... | v x = no (λ p → bad (trans (sym eq) (sound p)))
  where
  bad : v x ≡ pt → ⊥
  bad ()
... | rec a b = no (λ p → bad (trans (sym eq) (sound p)))
  where
  bad : rec a b ≡ pt → ⊥
  bad ()

-- Two normal roots that are still applications can be compared
-- componentwise. We require nonvanishing on BOTH sides.
peel : {a b c d : Tm X} → (b ≈ pt → ⊥) → (d ≈ pt → ⊥) →
       rec a b ≈ rec c d → Σ (a ≈ c) (λ _ → b ≈ d)
peel {a = a} {b} {c} {d} left right eq =
  split (trans (sym (live a b left)) (trans (sound eq) (live c d right)))
  where
  live : (s t : Tm _) → (t ≈ pt → ⊥) → nf (rec s t) ≡ rec (nf s) (nf t)
  live s t ne with nf t in e
  ... | pt with ne (complete e)
  ...   | ()
  live s t ne | v _ = refl
  live s t ne | rec _ _ = refl

  first : ∀ {A : Set} {a b c d : Tm A} → rec a b ≡ rec c d → a ≡ c
  first refl = refl
  second : ∀ {A : Set} {a b c d : Tm A} → rec a b ≡ rec c d → b ≡ d
  second refl = refl

  split : rec (nf a) (nf b) ≡ rec (nf c) (nf d) → Σ (a ≈ c) (λ _ → b ≈ d)
  split p = complete (first p) , complete (second p)

Idem : (X → Tm X) → Set
Idem n = ∀ x → plug n (n x) ≈ n x

-- Contravariant term notation. p is the list for K → X in contexts,
-- j the list for X → K. The displayed composites substitute in terms.
record Split {X : Set} (n : X → Tm X) (K : Set) : Set where
  field
    p : X → Tm K
    j : K → Tm X
    pj : ∀ x → plug j (p x) ≈ n x
    jp : ∀ k → plug p (j k) ≈ v k

  fixed : ∀ k → plug n (j k) ≈ j k
  fixed k = chain (respect (λ x → flip (pj x)) (j k))
                   (chain (flip (as-eq (compose p j (j k)))) (along j (jp k)))

  sufficient : Idem n
  sufficient x = chain (along n (flip (pj x))) (chain (as-eq (compose j n (p x)))
    (chain (respect fixed (p x)) (pj x)))

-- Drop exactly the inputs sent to the constructor. This pruning
-- step is crucial: surviving variables need not be fixed literally.
module Prune {X : Set} (n : X → Tm X) where
  d : X → Tm X
  d x with at-point (n x)
  ... | yes _ = pt
  ... | no _ = v x

  dead : ∀ x → n x ≈ pt → d x ≈ pt
  dead x p with at-point (n x)
  ... | yes _ = same
  ... | no q with q p
  ...   | ()

  live : ∀ x → (n x ≈ pt → ⊥) → d x ≡ v x
  live x p with at-point (n x)
  ... | no _ = refl
  ... | yes q with p q
  ...   | ()

  after : ∀ x → plug n (d x) ≈ n x
  after x with at-point (n x)
  ... | yes p = flip p
  ... | no _ = same

  recover : ∀ t → plug n (plug d t) ≈ plug n t
  recover t = chain (as-eq (compose d n t)) (respect after t)

  zero : ∀ t → plug n t ≈ pt → plug d t ≈ pt
  zero (v x) p = dead x p
  zero pt _ = same
  zero (rec a b) p with vanish (plug n a) (plug n b) p
  ... | l , r = chain (both (zero a l) (zero b r)) (beta pt)

  unzero : ∀ t → plug d t ≈ pt → plug n t ≈ pt
  unzero t p = chain (flip (recover t)) (along n p)

  -- A retained coordinate is an actual variable after pruning the
  -- image of that coordinate, allowing redexes to disappear.
  Good : X → Set
  Good x = plug d (n x) ≈ v x

  decide : Equality X → ∀ x → Dec (Good x)
  decide eq x with nf (plug d (n x)) in e
  ... | pt = no (λ p → clash (trans (sym e) (sound p)))
    where
    clash : pt ≡ v x → ⊥
    clash ()
  ... | rec a b = no (λ p → clash (trans (sym e) (sound p)))
    where
    clash : rec a b ≡ v x → ⊥
    clash ()
  ... | v y with eq y x
  ...   | yes r = yes (complete (trans e (cong v r)))
  ...   | no r = no (λ p → r (inject (trans (sym e) (sound p))))
    where
    inject : ∀ {i j : X} → v i ≡ v j → i ≡ j
    inject refl = refl

  survives : ∀ x → Good x → n x ≈ pt → ⊥
  survives x f z = Probe.distinct x (chain (flip f) (along d z))

  module Build (eq : Equality X) where
    keep : X → Bool
    keep x with decide eq x
    ... | yes _ = true
    ... | no _ = false

    K = Σ X (λ x → keep x ≡ true)

    proof : ∀ x → keep x ≡ true → Good x
    proof x ok with decide eq x
    ... | yes p = p
    ... | no _ with ok
    ...   | ()

    pickAt : ∀ x b → keep x ≡ b → Tm K
    pickAt x true e = v (x , e)
    pickAt x false _ = pt

    pick : X → Tm K
    pick x = pickAt x (keep x) refl

    restore : K → Tm X
    restore k = n (fst k)

    at : ∀ (k : K) → pick (fst k) ≡ v k
    at (x , e) = step-at x (keep x) refl e
      where
      step-at : ∀ x b (h : keep x ≡ b) (p : b ≡ true) →
                pickAt x b h ≡ v (x , trans h p)
      step-at x true h refl = cong (λ z → v (x , z)) (go h)
        where
        go : ∀ {a b : Bool} (h : a ≡ b) → h ≡ trans h refl
        go refl = refl
      step-at _ false _ ()

    keep-good : ∀ x → Good x → keep x ≡ true
    keep-good x ok with decide eq x
    ... | yes _ = refl
    ... | no q with q ok
    ...   | ()

    picked : ∀ x → Good x → plug restore (pick x) ≈ n x
    picked x ok = as-eq (cong (plug restore) (at (x , keep-good x ok)))

    clean : ∀ x → plug pick (d x) ≈ pick x
    clean x with at-point (n x)
    ... | no _ = same
    ... | yes z = clean-at x (keep x) refl z
      where
      clean-at : ∀ x b (h : keep x ≡ b) → n x ≈ pt → pt ≈ pickAt x b h
      clean-at x false h q = same
      clean-at x true h q with survives x (proof x h) q
      ... | ()

    prune : ∀ t → plug pick (plug d t) ≈ plug pick t
    prune t = chain (as-eq (compose d pick t)) (respect clean t)

    reverse : ∀ k → plug pick (restore k) ≈ v k
    reverse k = chain (flip (prune (restore k)))
      (chain (along pick (proof (fst k) (snd k))) (as-eq (at k)))

    -- When x is sent to the point, none of its occurrences in a
    -- reindexed scrutinee can be used to block constructor beta.
    direct : ∀ t → plug d t ≈ pt → plug restore (plug pick t) ≈ pt
    direct t p = along restore (chain (flip (prune t)) (along pick p))

    -- If application of n preserves a term after pruning, every
    -- essential leaf can be reconstructed from the retained coordinates.
    module Complete (law : Idem n) where
      twice : ∀ t → plug n (plug n t) ≈ plug n t
      twice t = chain (as-eq (compose n n t)) (respect law t)

      goes : ∀ t → plug d t ≈ pt → plug d (plug n t) ≈ pt
      goes t z = zero (plug n t) (chain (twice t) (unzero t z))

      stays : ∀ t → (plug d t ≈ pt → ⊥) → plug d (plug n t) ≈ pt → ⊥
      stays t ne q = ne (zero t (chain (flip (twice t)) (unzero (plug n t) q)))

      recover-all : ∀ t → plug d (plug n t) ≈ plug d t →
                    plug restore (plug pick t) ≈ plug n t
      recover-all pt _ = same
      recover-all (v x) p with at-point (n x)
      ... | yes z = chain (direct (v x) (dead x z)) (flip z)
      ... | no ne = picked x p
      recover-all (rec a b) p with at-point (plug d b)
      ... | yes z = chain (both (recover-all a shorter) (direct b z))
        (flip (both same (unzero b z)))
        where
        shorten : ∀ {s t : Tm X} → t ≈ pt → rec s t ≈ s
        shorten p = chain (both same p) (beta _)
        shorter = chain (flip (shorten (goes b z))) (chain p (shorten z))
      ... | no ne = both (recover-all a (fst parts)) (recover-all b (snd parts))
        where parts = peel (stays b ne) ne p

      result : Split n K
      Split.p result x = plug pick (n x)
      Split.j result = restore
      Split.pj result x = chain (recover-all (n x) (along d (law x))) (law x)
      Split.jp result k = chain (flip (as-eq (compose n pick (restore k))))
        (chain (along pick (law (fst k))) (reverse k))

-- Decidable equality on the original names suffices. The returned
-- family of names K is a decidable subfamily, hence finite for finite X.
split : ∀ {n : X → Tm X} (eq : Equality X) → Idem n →
        Split n (Prune.Build.K n eq)
split {n = n} eq law = Prune.Build.Complete.result n eq law
