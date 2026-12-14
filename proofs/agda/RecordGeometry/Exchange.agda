{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Exchange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ¬m<m)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl)

-- Paper 0: every rival and proper component is judged at the same history.
module Selection {H X : Type₀} (Admissible Sufficient : H → X → Type₀)
                 (Part Better : H → X → X → Type₀)
                 (reflexive : ∀ h x → Better h x x)
                 (transitive : ∀ h x y z → Better h x y → Better h y z → Better h x z) where
  Prime : H → X → Type₀
  Prime h x = ∀ y → Part h y x → Sufficient h y → ⊥

  Candidate : H → X → Type₀
  Candidate h x = Admissible h x × Sufficient h x × Prime h x

  Strict : H → X → X → Type₀
  Strict h y x = Better h y x × (Better h x y → ⊥)

  Eligible : H → X → Type₀
  Eligible h x = Candidate h x × (∀ y → Candidate h y → Strict h y x → ⊥)

  -- A post-state exchange is not automatically a rival at the predecessor.
  -- Give both the lift through primeness and the comparison separately.
  module Variation {State : Type₀} (post : H → X → State)
                   (Exchange Improves : State → State → Type₀)
                   (lift-rival : ∀ h x z → Candidate h x →
                     Exchange (post h x) z → Improves z (post h x) →
                     Σ[ y ∈ X ] (Candidate h y × (post h y ≡ z)))
                   (aligned : ∀ h x y → Candidate h x → Candidate h y →
                     Improves (post h y) (post h x) → Strict h y x) where
    equilibrium : ∀ h x → Eligible h x → ∀ z →
                  Exchange (post h x) z → Improves z (post h x) → ⊥
    equilibrium h x (cx , unbeaten) z ex better with lift-rival h x z cx ex better
    ... | y , cy , p = unbeaten y cy
      (aligned h x y cx cy (subst (λ w → Improves w (post h x)) (sym p) better))

module Ring where
  -- Exactly one public excitation. History and receipt costs are outside
  -- this energy account. No isolated physical implementation is assumed.
  data Site : Type₀ where A B C : Site
  data Dir : Type₀ where forward reverse : Dir

  move : Dir → Site → Site
  move forward A = B
  move forward B = C
  move forward C = A
  move reverse A = C
  move reverse B = A
  move reverse C = B

  opposite : Dir → Dir
  opposite forward = reverse
  opposite reverse = forward

  undo : ∀ d s → move (opposite d) (move d s) ≡ s
  undo forward A = refl
  undo forward B = refl
  undo forward C = refl
  undo reverse A = refl
  undo reverse B = refl
  undo reverse C = refl

  energy : Site → Site → ℕ
  energy A A = 1
  energy B B = 1
  energy C C = 1
  energy _ _ = 0

  total : Site → ℕ
  total s = energy s A + energy s B + energy s C

  one : ∀ s → total s ≡ 1
  one A = refl
  one B = refl
  one C = refl

  conserved : ∀ d s → total (move d s) ≡ total s
  conserved d s = one (move d s) ∙ sym (one s)

  moved : ∀ d s → move d s ≡ s → ⊥
  moved d s p = ¬m<m {m = 0} (0 , sym (occupied s) ∙
    cong (λ u → energy u s) (sym p) ∙ vacant d s)
    where
    occupied : ∀ s → energy s s ≡ 1
    occupied A = refl
    occupied B = refl
    occupied C = refl
    vacant : ∀ d s → energy (move d s) s ≡ 0
    vacant forward A = refl
    vacant forward B = refl
    vacant forward C = refl
    vacant reverse A = refl
    vacant reverse B = refl
    vacant reverse C = refl

  -- The protocol owes a handoff on each activation. The receipt retains
  -- the old history, direction and whether an optional copy was made.
  data History : Type₀ where
    start : Site → History
    log : History → Dir → Bool → History

  holder : History → Site
  holder (start s) = s
  holder (log h d _) = move d (holder h)

  depth : History → ℕ
  depth (start _) = 0
  depth (log h _ _) = suc (depth h)

  data Offer : Type₀ where
    idle copy : Offer
    pass bundle : Site → Dir → Offer

  source : History → Offer → Site
  source h (pass s _) = s
  source h (bundle s _) = s
  source h _ = holder h

  Admissible Sufficient : History → Offer → Type₀
  Admissible h x = source h x ≡ holder h

  -- Evaluate the handoff component of each proposal.
  post : History → Offer → Site
  post h (pass _ d) = move d (holder h)
  post h (bundle _ d) = move d (holder h)
  post h _ = holder h

  Sufficient h x = post h x ≡ holder h → ⊥

  Part : History → Offer → Offer → Type₀
  Part h y idle = ⊥
  Part h y copy = y ≡ idle
  Part h y (pass s d) = y ≡ idle
  Part h y (bundle s d) = (y ≡ pass s d) ⊎ ((y ≡ copy) ⊎ (y ≡ idle))

  -- Public directed protocol: a forward handoff files one receipt,
  -- a reverse handoff requires one additional countersignature.
  -- Equal discharge and no added capability, so compare burden alone.
  cost : Offer → ℕ
  cost idle = 0
  cost copy = 1
  cost (pass _ forward) = 1
  cost (pass _ reverse) = 2
  cost (bundle _ forward) = 2
  cost (bundle _ reverse) = 3

  open Selection Admissible Sufficient Part (λ h y x → cost y ≤ cost x)
    (λ _ _ → ≤-refl) (λ _ _ _ _ → ≤-trans) public

  both : ∀ h d → Candidate h (pass (holder h) d)
  both h d = refl , moved d (holder h) , λ y p ok → ok (cong (post h) p)

  padded : ∀ h d → Sufficient h (bundle (holder h) d)
  padded h d = moved d (holder h)

  not-prime : ∀ h s d → Prime h (bundle s d) → ⊥
  not-prime h s d prime = prime (pass s d) (inl refl) (moved d (holder h))

  best : History → Offer
  best h = pass (holder h) forward

  beats-reverse : ∀ h s → Strict h (best h) (pass s reverse)
  beats-reverse h s = (1 , refl) , ¬m<m {m = 1}

  lawful : ∀ h → Eligible h (best h)
  lawful h = both h forward , unbeaten
    where
    unbeaten : ∀ y → Candidate h y → Strict h y (best h) → ⊥
    unbeaten idle c _ = fst (snd c) refl
    unbeaten copy c _ = fst (snd c) refl
    unbeaten (pass _ forward) _ p = snd p ≤-refl
    unbeaten (pass s reverse) _ p = snd p (fst (beats-reverse h s))
    unbeaten (bundle s d) c _ = not-prime h s d (snd (snd c))

  unique : ∀ h x → Eligible h x → x ≡ best h
  unique h idle (c , _) = Empty.rec (fst (snd c) refl)
  unique h copy (c , _) = Empty.rec (fst (snd c) refl)
  unique h (pass s forward) (c , _) = cong (λ t → pass t forward) (fst c)
  unique h (pass s reverse) (_ , u) =
    Empty.rec (u (best h) (both h forward) (beats-reverse h s))
  unique h (bundle s d) (c , _) = Empty.rec (not-prime h s d (snd (snd c)))

  -- Actual occurrence is an extra assumption. This is the integrated run
  -- if the unique eligible continuation is taken at each activation.
  integrate : (h : History) (x : Offer) → Candidate h x → History
  integrate h idle c = Empty.rec (fst (snd c) refl)
  integrate h copy c = Empty.rec (fst (snd c) refl)
  integrate h (pass _ d) c = log h d false
  integrate h (bundle s d) c = Empty.rec (not-prime h s d (snd (snd c)))

  advance : History → History
  advance h = integrate h (best h) (both h forward)

  unique-step : ∀ h x (e : Eligible h x) → integrate h x (fst e) ≡ advance h
  unique-step h idle (c , _) = Empty.rec (fst (snd c) refl)
  unique-step h copy (c , _) = Empty.rec (fst (snd c) refl)
  unique-step h (pass s forward) _ = refl
  unique-step h (pass s reverse) (_ , u) =
    Empty.rec (u (best h) (both h forward) (beats-reverse h s))
  unique-step h (bundle s d) (c , _) = Empty.rec (not-prime h s d (snd (snd c)))

  previous : History → History
  previous (start s) = start s
  previous (log h _ _) = h

  retained : ∀ h → previous (advance h) ≡ h
  retained h = refl

  old-source-stale : ∀ h → Admissible (advance h) (best h) → ⊥
  old-source-stale h p = moved forward (holder h) (sym p)

  run : History → ℕ → History
  run h zero = h
  run h (suc n) = advance (run h n)

  current : ∀ h n → Eligible (run h n) (best (run h n)) ×
    (holder (run h (suc n)) ≡ move forward (holder (run h n)))
  current h n = lawful (run h n) , refl

  period : ∀ h → holder (run h 3) ≡ holder h
  period h with holder h
  ... | A = refl
  ... | B = refl
  ... | C = refl

  trail : ∀ h → run h 3 ≡ h → ⊥
  trail h p = ¬m<m {m = depth h} (2 , cong depth p)

  -- A specific admissible exchange can strictly increase the population
  -- of a designated target site after selection. This diagnostic is an
  -- external objective, not a thermodynamic interpretation of occupancy.
  module Test where
    Exchange Improves : Site → Site → Type₀
    Exchange s t = Σ[ d ∈ Dir ] move d s ≡ t
    Improves t s = (energy t A ≡ 1) × (energy s A ≡ 0)

    -- From A the winner reaches B. Returning to A would undo the duty.
    no-lift : Exchange (post (start A) (best (start A))) A × Improves A B ×
      (∀ y → Candidate (start A) y → post (start A) y ≡ A → ⊥)
    no-lift = (reverse , refl) , (refl , refl) , λ _ c → fst (snd c)

    -- From B the winner reaches C. The reverse rival reaches the better
    -- site A directly, yet loses on receipt cost.
    misaligned : Exchange (post (start B) (best (start B))) A × Improves A C ×
      Candidate (start B) (pass B reverse) ×
      (post (start B) (pass B reverse) ≡ A) ×
      Strict (start B) (best (start B)) (pass B reverse)
    misaligned = (forward , refl) , (refl , refl) , both (start B) reverse ,
                 refl , beats-reverse (start B) B

  -- A strict potential on projected configurations would rule this out.
  -- A potential on the entire expanding audit history is a different claim.
  no-descent : (_≺_ : Site → Site → Type₀) → (∀ s → s ≺ s → ⊥) →
    (∀ x y z → x ≺ y → y ≺ z → x ≺ z) →
    (∀ h → post h (best h) ≺ holder h) → ⊥
  no-descent _≺_ ir tr down = ir A
    (tr A C A (down (start C)) (tr C B A (down (start B)) (down (start A))))
