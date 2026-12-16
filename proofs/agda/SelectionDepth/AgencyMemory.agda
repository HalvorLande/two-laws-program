{-# OPTIONS --safe --without-K #-}

-- Paper 5. The public state required by future responses.
-- A deterministic intervention always receives an answer. It can
-- encode a refusal, a timeout, or a whole tuple of public effects.
-- The observation interface must be fixed before comparing systems.
module SelectionDepth.AgencyMemory where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)

private
  variable
    A B : Set

  sym : {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 2 _∙_
  _∙_ : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ p = p

  cong : (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  infixr 5 _++_
  _++_ : List A → List A → List A
  [] ++ v = v
  (x ∷ u) ++ v = x ∷ (u ++ v)

  assoc : (h u v : List A) → (h ++ u) ++ v ≡ h ++ (u ++ v)
  assoc [] u v = refl
  assoc (x ∷ h) u v = cong (x ∷_) (assoc h u v)

  end : (h : List A) → h ++ [] ≡ h
  end [] = refl
  end (x ∷ h) = cong (x ∷_) (end h)

data ⊥ : Set where

module Interface (Input Output : Set) where
  Word = List Input
  Profile = Word → Input → Output

  -- Pointwise equality avoids any assumption of function extensionality.
  infix 4 _≈_
  _≈_ : Profile → Profile → Set
  p ≈ q = ∀ u i → p u i ≡ q u i

  record Machine : Set₁ where
    field
      State : Set
      start : State
      reply : State → Input → Output
      step  : State → Input → State

    run : State → Word → State
    run s [] = s
    run s (i ∷ u) = run (step s i) u

    sequence : State → Word → List Output
    sequence s [] = []
    sequence s (i ∷ u) = reply s i ∷ sequence (step s i) u

    reached : Word → State
    reached = run start

    from : State → Profile
    from s u i = reply (run s u) i

    append : ∀ s h u → run s (h ++ u) ≡ run (run s h) u
    append s [] u = refl
    append s (i ∷ h) u = append (step s i) h u
  open Machine

  -- Required behavior F h i is the answer to i after history h.
  module Minimal (F : Profile) where
    after : Word → Profile
    after h u i = F (h ++ u) i

    infix 4 _∼_
    _∼_ : Word → Word → Set
    h ∼ k = after h ≈ after k

    right : ∀ h k → h ∼ k → ∀ v → (h ++ v) ∼ (k ++ v)
    right h k e v u i =
      cong (λ w → F w i) (assoc h v u) ∙ e (v ++ u) i ∙
      sym (cong (λ w → F w i) (assoc k v u))

    -- The executable representation uses profiles directly. Restrict
    -- to reachable profiles and count states up to pointwise agreement.
    canonical : Machine
    State canonical = Profile
    start canonical = F
    reply canonical p i = p [] i
    step canonical p i u j = p (i ∷ u) j

    respects : ∀ p q → p ≈ q → ∀ i → step canonical p i ≈ step canonical q i
    respects p q e i u j = e (i ∷ u) j

    compute : ∀ p h u i → run canonical p h u i ≡ p (h ++ u) i
    compute p [] u i = refl
    compute p (x ∷ h) u i = compute (step canonical p x) h u i

    represents : ∀ h → reached canonical h ≈ after h
    represents = compute F

    Exact : Machine → Set
    Exact M = ∀ h i → reply M (reached M h) i ≡ F h i

    sufficient : Exact canonical
    sufficient h i = represents h [] i ∙ cong (λ w → F w i) (end h)

    -- Equality as histories of future replies coincides with equality
    -- of reachable canonical states. Any other exact system may keep
    -- further distinctions.
    collapse : ∀ h k → h ∼ k → reached canonical h ≈ reached canonical k
    collapse h k e u i = represents h u i ∙ e u i ∙ sym (represents k u i)

    reflect : ∀ h k → reached canonical h ≈ reached canonical k → h ∼ k
    reflect h k e u i = sym (represents h u i) ∙ e u i ∙ represents k u i

    module Implementation (M : Machine) (exact : Exact M) where
      -- Each reached state determines the canonical profile. The map
      -- commutes with replies and transitions by computation.
      factor : ∀ h → from M (reached M h) ≈ after h
      factor h u i = sym (cong (λ s → reply M s i) (append M (start M) h u)) ∙
                     exact (h ++ u) i

      unique : (decode : State M → Profile) →
               (∀ h → decode (reached M h) ≈ after h) →
               ∀ h → decode (reached M h) ≈ from M (reached M h)
      unique decode represents′ h u i = represents′ h u i ∙ sym (factor h u i)

      necessary : ∀ h k → reached M h ≡ reached M k → h ∼ k
      necessary h k eq u i = sym (factor h u i) ∙
        cong (λ s → from M s u i) eq ∙ factor k u i

      -- Choosing any family of distinguishable histories gives an
      -- injection into the concrete memory of every exact machine.
      lower-bound : {I : Set} (hist : I → Word) →
                    (∀ x y → hist x ∼ hist y → x ≡ y) →
                    ∀ x y → reached M (hist x) ≡ reached M (hist y) → x ≡ y
      lower-bound hist separate x y eq =
        separate x y (necessary (hist x) (hist y) eq)

  -- A well-founded experiment can adapt the next request to an
  -- earlier answer and return any decision when it stops.
  data Experiment (Result : Set) : Set where
    stop : Result → Experiment Result
    ask  : Input → (Output → Experiment Result) → Experiment Result

  test : {Result : Set} (M : Machine) → State M → Experiment Result → Result
  test M s (stop r) = r
  test M s (ask i next) = test M (step M s i) (next (reply M s i))

  -- Two implementations of an arbitrary machine. The combined state
  -- is explicit in both. Only the partition across a local processor
  -- and a persistent host changes.
  module Placement (M : Machine) where
    private
      S = State M

    internal external : Machine
    State internal = Σ S (λ _ → ⊤)
    start internal = start M , tt
    reply internal z i = reply M (fst z) i
    step internal z i = step M (fst z) i , tt

    State external = Σ ⊤ (λ _ → S)
    start external = tt , start M
    reply external z i = reply M (snd z) i
    step external z i = tt , step M (snd z) i

    same-trace : ∀ s u →
                 sequence internal (s , tt) u ≡ sequence external (tt , s) u
    same-trace s [] = refl
    same-trace s (i ∷ u) = cong (reply M s i ∷_) (same-trace (step M s i) u)

    equal-observation : ∀ u →
        sequence internal (start internal) u ≡ sequence external (start external) u
    equal-observation = same-trace (start M)

    adaptive : ∀ {Result} s (e : Experiment Result) →
               test internal (s , tt) e ≡ test external (tt , s) e
    adaptive s (stop r) = refl
    adaptive s (ask i next) = adaptive (step M s i) (next (reply M s i))

    -- Any inference using solely the public trace function receives
    -- extensionally identical data. This includes all trial words,
    -- even if an experimenter can reset the *whole* system.
    cannot-locate : (decide : (Word → List Output) → Set) →
                    (∀ f g → (∀ u → f u ≡ g u) → decide f → decide g) →
                    decide (sequence internal (start internal)) →
                    (decide (sequence external (start external)) → ⊥) → ⊥
    cannot-locate decide ext yes no = no (ext _ _ equal-observation yes)

    -- A targeted reset is a genuinely larger interface. Resetting
    -- only the processor while leaving host memory untouched can
    -- separate the two whenever the remembered state matters.
    reset-local : State internal → State internal
    reset-local _ = start internal

    reset-worker : State external → State external
    reset-worker z = tt , snd z

    private
      hosted : ∀ s h → run external (tt , s) h ≡ (tt , run M s h)
      hosted s [] = refl
      hosted s (i ∷ h) = hosted (step M s i) h

    reset-separates : ∀ h u →
      (sequence internal (start internal) u ≡ sequence internal (reached M h , tt) u → ⊥) →
      (sequence internal (reset-local (reached internal h)) u ≡
       sequence external (reset-worker (reached external h)) u → ⊥)
    reset-separates h u different eq = different
      (eq ∙ cong (λ z → sequence external (reset-worker z) u) (hosted (start M) h) ∙
       sym (same-trace (reached M h) u))
