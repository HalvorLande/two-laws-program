{-# OPTIONS --safe --without-K #-}

-- Do the facts of several viewpoints fit together? (message 055)
--
-- Any number of viewpoints, any number of choices. Three things can happen:
-- a choice is made and somebody sees the result; somebody tells somebody
-- else; somebody loses a record. A choice can be made again only when no
-- record of it is left anywhere. That is what undoing requires (part 2 of
-- Evaporation).
--
--   1. Whenever two viewpoints both hold a record of a choice, the records
--      agree.
--   2. Seeing is not enough for good: a result that was seen can be lost
--      and come out differently later. And then nobody can notice.
--   3. If one copy, held by anyone, is never touched, every later record
--      of that choice agrees with it.
--   4. If a choice could be made again while a record is left, two
--      viewpoints could meet and disagree.
--
-- Nothing here uses quantum theory. That undoing needs every copy is put
-- into the rule for `decide`.
module Opus.Meeting where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans)

data Record : Set where
  none : Record
  saw  : Bool → Record

saw-same : ∀ {x y} → saw x ≡ saw y → x ≡ y
saw-same refl = refl

none≢saw : ∀ {x} → ¬ (none ≡ saw x)
none≢saw ()

same? : (m n : Nat) → (m ≡ n) ⊎ ¬ (m ≡ n)
same? zero zero = inl refl
same? zero (suc n) = inr λ ()
same? (suc m) zero = inr λ ()
same? (suc m) (suc n) with same? m n
... | inl e = inl (cong suc e)
... | inr ne = inr λ { refl → ne refl }

-- Viewpoints and choices have numbers. A situation says who holds what.
Situation : Set
Situation = Nat → Nat → Record

write : Nat → Nat → Record → Situation → Situation
write v c x now w d with same? w v | same? d c
... | inl _ | inl _ = x
... | inl _ | inr _ = now w d
... | inr _ | _ = now w d

data Step (now : Situation) : Situation → Set where
  decide : ∀ v c x → (∀ w → now w c ≡ none) → Step now (write v c (saw x) now)
  tell   : ∀ v w c → Step now (write w c (now v c) now)
  lose   : ∀ v c → Step now (write v c none now)

data Later (now : Situation) : Situation → Set where
  here : Later now now
  then : ∀ {next end} → Later now next → Step next end → Later now end

blank : Situation
blank _ _ = none

------------------------------------------------------------------------
-- 1. Whoever can compare, agrees

Agree : Situation → Set
Agree now = ∀ v w c {x y} → now v c ≡ saw x → now w c ≡ saw y → x ≡ y

-- What an entry can be after writing.
entry : ∀ v c x now w d → (write v c x now w d ≡ now w d) ⊎ ((d ≡ c) × (write v c x now w d ≡ x))
entry v c x now w d with same? w v | same? d c
... | inl _ | inl e = inr (e , refl)
... | inl _ | inr _ = inl refl
... | inr _ | _ = inl refl

stays-agreed : ∀ {now next} → Agree now → Step now next → Agree next
stays-agreed {now} fits (decide v c z free) a b d {x} {y} p q
  with entry v c (saw z) now a d | entry v c (saw z) now b d
... | inl e | inl f = fits a b d (trans (sym e) p) (trans (sym f) q)
... | inl e | inr (refl , f) = ⊥-elim (none≢saw (trans (sym (free a)) (trans (sym e) p)))
... | inr (refl , e) | inl f = ⊥-elim (none≢saw (trans (sym (free b)) (trans (sym f) q)))
... | inr (_ , e) | inr (_ , f) = trans (sym (saw-same (trans (sym e) p))) (saw-same (trans (sym f) q))
stays-agreed {now} fits (tell v w c) a b d p q
  with entry w c (now v c) now a d | entry w c (now v c) now b d
... | inl e | inl f = fits a b d (trans (sym e) p) (trans (sym f) q)
... | inl e | inr (refl , f) = fits a v d (trans (sym e) p) (trans (sym f) q)
... | inr (refl , e) | inl f = fits v b d (trans (sym e) p) (trans (sym f) q)
... | inr (refl , e) | inr (_ , f) = fits v v d (trans (sym e) p) (trans (sym f) q)
stays-agreed {now} fits (lose v c) a b d p q
  with entry v c none now a d | entry v c none now b d
... | inl e | inl f = fits a b d (trans (sym e) p) (trans (sym f) q)
... | inl _ | inr (_ , f) = ⊥-elim (none≢saw (trans (sym f) q))
... | inr (_ , e) | _ = ⊥-elim (none≢saw (trans (sym e) p))

always-agree : ∀ {now end} → Agree now → Later now end → Agree end
always-agree fits here = fits
always-agree fits (then before step) = stays-agreed (always-agree fits before) step

meeting : ∀ {end} → Later blank end → Agree end
meeting = always-agree λ _ _ _ ()

------------------------------------------------------------------------
-- 2. Seen, lost, and decided differently

second-chance : Σ Situation λ first → Σ Situation λ last →
  Later blank first × (Later first last × ((first 0 0 ≡ saw true) × (last 0 0 ≡ saw false)))
second-chance = _ , _ , then here (decide 0 0 true λ _ → refl)
  , then (then here (lose 0 0)) (decide 0 0 false gone) , refl , refl
  where
  gone : ∀ w → write 0 0 none (write 0 0 (saw true) blank) w 0 ≡ none
  gone zero = refl
  gone (suc w) = refl

------------------------------------------------------------------------
-- 3. One copy that is never touched

data Untouched (v c : Nat) {now : Situation} : ∀ {end} → Later now end → Set where
  here : Untouched v c here
  then : ∀ {next end} {before : Later now next} {step : Step next end} →
         Untouched v c before → end v c ≡ next v c → Untouched v c (then before step)

still-there : ∀ {v c now end} {path : Later now end} → Untouched v c path → end v c ≡ now v c
still-there here = refl
still-there (then before same) = trans same (still-there before)

for-good : ∀ {now end x y} v w c → Agree now → now v c ≡ saw x → (path : Later now end) →
           Untouched v c path → end w c ≡ saw y → x ≡ y
for-good v w c fits had path untouched sees =
  always-agree fits path v w c (trans (still-there untouched) had) sees

------------------------------------------------------------------------
-- 4. Deciding again while a record is left would break the world apart

clash : Σ Situation λ now → (now 0 0 ≡ saw true) × ((write 1 0 (saw false) now 1 0 ≡ saw false) ×
                             ¬ Agree (write 1 0 (saw false) now))
clash = write 0 0 (saw true) blank , refl , refl , λ fits → different (fits 0 1 0 refl refl)
  where
  different : ¬ (true ≡ false)
  different ()
