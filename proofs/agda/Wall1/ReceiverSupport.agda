{-# OPTIONS --safe --without-K #-}

module Wall1.ReceiverSupport where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊤; tt; ¬_; ⊥; ⊥-elim; _×_; _,_; _⊎_; inl; inr; cong; trans; sym; Injective)
open _×_ using (proj₁; proj₂)
import Wall1.SlotDelivery as D

absurd : {P : Set₁} → ⊥ → P
absurd ()

-- One carrier, two legal trials, one separating test and only those
-- substitutions through it. No quantification over payload types here.
module Local {A H : Set} (u v : A) (test : A → Bool)
             (yes : test u ≡ true) (no : test v ≡ false)
             (out : A → A → A) where
  choose : A → A → Bool → A
  choose x y true = x
  choose x y false = y

  clash : ¬ (true ≡ false)
  clash ()

  specialize : A → A → A → A
  specialize x y t = choose x y (test t)

  from-substitution :
    (∀ x y → out (specialize x y u) (specialize x y v) ≡ specialize x y (out u v)) →
    ∀ x y → out x y ≡ choose x y (test (out u v))
  from-substitution n x y = trans
    (cong (λ a → out a y) (sym (cong (choose x y) yes)))
    (trans (cong (out (specialize x y u)) (sym (cong (choose x y) no))) (n x y))

  -- This is naturality at just (u,v) under the maps
  -- t ↦ choose x y (test t). They send u to x and v to y.
  module Use (law : ∀ x y → out x y ≡ choose x y (test (out u v)))
             (d : D.Pair A → H → A) (h h′ : H)
             (left : d (v , out u v) h ≡ u)
             (right : d (v , out v v) h′ ≡ v)
             (same : d (v , v) h ≡ d (v , v) h′) where
    excluded : ¬ (test (out u v) ≡ false)
    excluded eq = clash (trans (sym yes) (trans (cong test conflict) no))
      where
      drop : ∀ x → out x v ≡ v
      drop x = trans (law x v) (cong (choose x v) eq)
      conflict : u ≡ v
      conflict = trans (sym left) (trans (cong (λ t → d (v , t) h) (drop u))
        (trans same (trans (sym (cong (λ t → d (v , t) h′) (drop v))) right)))

    index : test (out u v) ≡ true
    index with test (out u v) in e
    ... | true = refl
    ... | false = ⊥-elim (excluded e)

    forced : ∀ x y → out x y ≡ x
    forced x y = trans (law x y) (cong (choose x y) index)

-- An old variable and an arbitrary open context including the common
-- variable j. We allow all the other information available for execution
-- to vary with the input and have any type H A. No uniformity of the
-- decoder or bound on H is needed. Only the proposed new position is
-- assumed to be a substitution-uniform value in the given open context.
module Context (J : Set) (j : J) where
  I = ⊤ ⊎ J
  old shared : I
  old = inl tt
  shared = inr j
  module S = D.Slots I ⊤

  bind : {A : Set} → A → (J → A) → I → A
  bind x r (inl _) = x
  bind x r (inr k) = r k

  module Position (out : S.Program) (law : S.Uniform out) where
    view : (A : Set) → (I → A) → D.Pair A
    view A w = w shared , out A w tt

    -- This is stronger than existence of some readback on each image.
    -- The old projection is forced on EVERY assignment, including repeats.
    Delivers : Set₁
    Delivers = (A : Set) (w : I → A) → view A w ≡ (w shared , w old)

    by-index : S.select out tt ≡ old → Delivers
    by-index e A w = D.pair refl (trans (S.represented out law A w tt) (cong w e))

    other : ∀ k → S.select out tt ≡ inr k →
            ∀ A (w : I → A) → view A w ≡ (w shared , w (inr k))
    other k e A w = D.pair refl (trans (S.represented out law A w tt) (cong w e))

    -- Local version. The decoder may be defined just at one carrier.
    -- Two trials suffice, and we only compare the effects of the extra
    -- information on the possible fallback values of the new position.
    -- The comparison is of well-typed applications at those values.
    module Trials {A H : Set} (r : J → A) (x x′ : A) (ne : ¬ (x ≡ x′))
                  (d : D.Pair A → H → A) (h h′ : H)
                  (left : d (view A (bind x r)) h ≡ x)
                  (right : d (view A (bind x′ r)) h′ ≡ x′) where
      at : J → D.Pair A
      at k = r j , r k

      same-effect : (∀ k → d (at k) h ≡ d (at k) h′) → Delivers
      same-effect eq with S.select out tt in e
      ... | inl _ = by-index e
      ... | inr k = absurd (ne (trans (sym left)
        (trans (cong (λ v → d v h) (other k e A (bind x r)))
          (trans (eq k) (trans (cong (λ v → d v h′) (sym (other k e A (bind x′ r))))
                                right)))))

      equal : h ≡ h′ → Delivers
      equal p = same-effect (λ k → cong (d (at k)) p)

    module Replay (H : Set → Set) (aux : (A : Set) → (I → A) → H A)
                  (read : (A : Set) → D.Pair A → H A → A)
                  (exact : ∀ A w → read A (view A w) (aux A w) ≡ w old) where

      -- Fix all the remaining variables. If the other position is
      -- one of them then the auxiliary data alone have a left inverse
      -- for the old input, uniformly for every such environment.
      Split : Set₁
      Split = (A : Set) (r : J → A) →
        Σ (H A → A) (λ d → ∀ x → d (aux A (bind x r)) ≡ x)

      bypass : ∀ k → S.select out tt ≡ inr k → Split
      bypass k e A r = read A (r j , r k) , λ x →
        trans (cong (λ v → read A v (aux A (bind x r))) (sym (other k e A (bind x r))))
              (exact A (bind x r))

      -- The alternatives can overlap if the same input is retained twice.
      decide : ∀ {ℓ} {P : Set ℓ} → (Delivers → P) → (Split → P) → P
      decide yes no with S.select out tt in e
      ... | inl _ = yes (by-index e)
      ... | inr k = no (bypass k e)

      embeds : Split → ∀ A r → Injective (λ x → aux A (bind x r))
      embeds split A r {x} {x′} p = trans (sym (snd (split A r) x))
        (trans (cong (fst (split A r)) p) (snd (split A r) x′))

      -- Just one pair of admissible substitutions suffices. It tests all
      -- the OTHER executable resources jointly, including retained inputs.
      force : ∀ A (r : J → A) (x x′ : A) → ¬ (x ≡ x′) →
              aux A (bind x r) ≡ aux A (bind x′ r) → Delivers
      force A r x x′ ne equal =
        decide (λ ok → ok) (λ split → absurd (ne (embeds split A r {x} {x′} equal)))

      old≠shared : ¬ (old ≡ shared)
      old≠shared ()

      -- A single contraction on generic variables suffices for the test.
      -- In particular all tags natural into a constant type are harmless.
      generic : aux I (bind old inr) ≡ aux I (bind shared inr) → Delivers
      generic = force I inr old shared old≠shared

    module Tags (T : Set) (tag : (A : Set) → (I → A) → T)
                (stable : ∀ (A B : Set) (h : A → B) (w : I → A) →
                            tag B (λ i → h (w i)) ≡ tag A w)
                (read : (A : Set) → D.Pair A → T → A)
                (exact : ∀ A w → read A (view A w) (tag A w) ≡ w old) where
      module R = Replay (λ _ → T) tag read exact

      fixed : ∀ A w → tag A w ≡ tag I (λ i → i)
      fixed A w = stable I A w (λ i → i)

      delivers : Delivers
      delivers = R.generic (trans (fixed I _) (sym (fixed I _)))

    -- The local resource that a paid clause provides must be identified.
    -- If the second position itself is indispensable with all other
    -- variables still public, the alternative read through aux is excluded.
    -- Public projection of r k is the only extra operation used here.
    module Delete (H : Set → Set) (aux : (A : Set) → (I → A) → H A)
                  (read : (A : Set) → D.Pair A → H A → A)
                  (exact : ∀ A w → read A (view A w) (aux A w) ≡ w old) where
      module R = Replay H aux read exact

      WithoutPosition : Set₁
      WithoutPosition = (A : Set) (r : J → A) (h : H A) → A

      necessary : ((d : WithoutPosition) →
                  ((A : Set) (r : J → A) (x : A) → d A r (aux A (bind x r)) ≡ x) →
                  ⊥) → Delivers
      necessary essential = R.decide (λ ok → ok)
        (λ split → absurd (essential (λ A r → fst (split A r)) (λ A r → snd (split A r))))

-- Sharpness of the alternative. The visible output merely repeats the
-- common variable. A covariant payload field, even one introduced by an
-- already available operation, can carry the old input losslessly.
module Duplicate where
  module C = Context ⊤ tt
  open C
  s : ⊤ → I
  s _ = shared
  module P = Position (S.run s) (S.natural s)
  module R = P.Replay (λ A → A) (λ _ w → w old) (λ _ _ x → x) (λ _ _ → refl)

  copied : R.Split
  copied _ _ = (λ x → x) , (λ _ → refl)

  fails : P.Delivers → ⊥
  fails ok = R.old≠shared (sym (cong proj₂ (ok I (λ i → i))))
