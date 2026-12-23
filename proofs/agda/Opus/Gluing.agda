{-# OPTIONS --safe --without-K #-}

-- When do facts sealed at different events fit into one history?
--
-- Setting: observables are assigned to spacetime regions, and observables
-- of spacelike separated regions commute. A fact lives in a small region
-- around an event. It has a test F and an escaped copy C, both made in
-- that region. The copy agrees with the test on the actual state and
-- commutes with everything in the event's causal future, so no later
-- viewpoint can touch it.
--
-- Result, for any finite number of facts, each pair being spacelike
-- separated or one lying in the other's future:
--   glue       testing the facts in order = reading the escaped copies;
--   reorder    every admissible order gives the same joint history;
--   exclusive  two different histories never interfere for any observable
--              that lies in the future of all the facts.
-- Hilbert space is not needed. Vectors form a set and observables are maps.
module Opus.Gluing where

open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

private
  variable
    a b : Level

  data ⊥ : Set where

  sym : {A : Set a} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 4 _∙_
  _∙_ : {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ q = q

  cong : {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

module Net
  (Point Region : Set)
  (_⟂_ : Region → Region → Set)              -- spacelike separated
  (_after_ : Region → Point → Set)           -- region inside the causal future of a point
  (V : Set) (Ω : V)                          -- vectors, and the actual state
  (_∈_ : (V → V) → Region → Set)             -- observable belongs to region
  (microcausal : ∀ {O O' f g} → O ⟂ O' → f ∈ O → g ∈ O' → ∀ v → f (g v) ≡ g (f v))
  where

  record Fact : Set₁ where
    field
      Out    : Set
      at     : Point
      region : Region
      F C    : Out → V → V
      F-here : ∀ j → F j ∈ region
      C-here : ∀ j → C j ∈ region
      lost   : ∀ j {O g} → O after at → g ∈ O → ∀ v → g (C j v) ≡ C j (g v)
      seal   : ∀ j → F j Ω ≡ C j Ω
  open Fact

  -- e' does not come before e.
  data _◁_ (e e' : Fact) : Set where
    apart : region e ⟂ region e' → e ◁ e'
    later : region e' after at e → e ◁ e'

  -- Anything made where e' happens commutes with e's escaped copy.
  clear : ∀ {e e'} → e ◁ e' → ∀ {g} → g ∈ region e' → ∀ j v → g (C e j v) ≡ C e j (g v)
  clear {e} (apart s) g∈ j v = sym (microcausal s (C-here e j) g∈ v)
  clear {e} (later l) g∈ j v = lost e j l g∈ v

  Step : Set₁
  Step = Σ Fact Out

  History : Set₁
  History = List Step                        -- latest first

  data Last (e : Fact) : History → Set₁ where
    []  : Last e []
    _∷_ : ∀ {s h} → fst s ◁ e → Last e h → Last e (s ∷ h)

  data Ordered : History → Set₁ where
    []  : Ordered []
    _∷_ : ∀ {s h} → Last (fst s) h → Ordered h → Ordered (s ∷ h)

  test copy : History → V → V
  test [] v = v
  test ((e , j) ∷ h) v = F e j (test h v)
  copy [] v = v
  copy ((e , j) ∷ h) v = C e j (copy h v)

  through : ∀ {e h g} → Last e h → g ∈ region e → ∀ v → g (copy h v) ≡ copy h (g v)
  through [] g∈ v = refl
  through {h = (e' , j) ∷ h} (c ∷ cs) g∈ v =
    clear c g∈ j (copy h v) ∙ cong (C e' j) (through cs g∈ v)

  -- Testing the facts one after another is the same as reading the copies.
  glue : ∀ {h} → Ordered h → test h Ω ≡ copy h Ω
  glue [] = refl
  glue {(e , j) ∷ h} (l ∷ o) =
    cong (F e j) (glue o)
    ∙ through l (F-here e j) Ω
    ∙ cong (copy h) (seal e j)
    ∙ sym (through l (C-here e j) Ω)

  -- The same facts and outcomes in another order.
  data _~_ : History → History → Set₁ where
    refl~  : ∀ {h} → h ~ h
    keep   : ∀ {s h h'} → h ~ h' → (s ∷ h) ~ (s ∷ h')
    swap   : ∀ {s t h} → fst s ◁ fst t → (s ∷ t ∷ h) ~ (t ∷ s ∷ h)
    swap'  : ∀ {s t h} → fst t ◁ fst s → (s ∷ t ∷ h) ~ (t ∷ s ∷ h)
    _then_ : ∀ {h h' h''} → h ~ h' → h' ~ h'' → h ~ h''

  copy-order : ∀ {h h'} → h ~ h' → ∀ v → copy h v ≡ copy h' v
  copy-order refl~ v = refl
  copy-order (keep {s = e , j} p) v = cong (C e j) (copy-order p v)
  copy-order (swap {s = e , j} {t = e' , k} {h} c) v =
    sym (clear c (C-here e' k) j (copy h v))
  copy-order (swap' {s = e , j} {t = e' , k} {h} c) v = clear c (C-here e j) k (copy h v)
  copy-order (p then q) v = copy-order p v ∙ copy-order q v

  -- The joint history does not depend on the order in which facts are listed.
  reorder : ∀ {h h'} → Ordered h → Ordered h' → h ~ h' → test h Ω ≡ test h' Ω
  reorder o o' p = glue o ∙ copy-order p Ω ∙ sym (glue o')

  -- Interference between two histories of the same facts.
  module Interference
    (Scalar : Set) (nil : Scalar)
    (⟪_,_⟫ : V → V → Scalar)
    (𝟘 : V) (⟪⟫-nil : ∀ u → ⟪ u , 𝟘 ⟫ ≡ nil)
    where

    record Exclusive (e : Fact) : Set where
      field
        symmetric  : ∀ j u v → ⟪ C e j u , v ⟫ ≡ ⟪ u , C e j v ⟫
        orthogonal : ∀ j k v → (j ≡ k → ⊥) → C e j (C e k v) ≡ 𝟘
    open Exclusive

    -- Two histories of the same facts that disagree about at least one of them.
    data Differ : History → History → Set₁ where
      here  : ∀ {e j k h h'} → Exclusive e → (j ≡ k → ⊥) → Differ ((e , j) ∷ h) ((e , k) ∷ h')
      there : ∀ {e j k h h'} → Differ h h' → Differ ((e , j) ∷ h) ((e , k) ∷ h')

    -- The disagreement can be read off the two copies.
    record Split (h h' : History) : Set₁ where
      field
        e      : Fact
        excl   : Exclusive e
        j k    : Out e
        differ : j ≡ k → ⊥
        u u'   : V
        left   : copy h Ω ≡ C e j u
        right  : copy h' Ω ≡ C e k u'

    record Fits (h h' : History) : Set₁ where
      field
        split : Split h h'
        front : ∀ {n} → Last n h → Split.e split ◁ n

    find : ∀ {h h'} → Ordered h → Differ h h' → Fits h h'
    find {(e , j) ∷ h} {(e , k) ∷ h'} _ (here x d) = record
      { split = record { e = e ; excl = x ; j = j ; k = k ; differ = d
                       ; u = copy h Ω ; u' = copy h' Ω ; left = refl ; right = refl }
      ; front = λ { (c ∷ _) → c } }
    find {(n , j) ∷ h} {(n , k) ∷ h'} (l ∷ o) (there d) = record
      { split = record { e = S.e ; excl = S.excl ; j = S.j ; k = S.k ; differ = S.differ
                       ; u = C n j S.u ; u' = C n k S.u'
                       ; left  = cong (C n j) S.left  ∙ clear c (C-here n j) S.j S.u
                       ; right = cong (C n k) S.right ∙ clear c (C-here n k) S.k S.u' }
      ; front = λ { (_ ∷ cs) → Fits.front r cs } }
      where
        r = find o d
        module S = Split (Fits.split r)
        c = Fits.front r l

    -- X is any observable in the future of every fact, and X sends 𝟘 to 𝟘.
    data AllBefore (O : Region) : History → Set₁ where
      []  : AllBefore O []
      _∷_ : ∀ {s h} → O after at (fst s) → AllBefore O h → AllBefore O (s ∷ h)

    past : ∀ {O h h'} → AllBefore O h → (o : Ordered h) (d : Differ h h')
         → O after at (Split.e (Fits.split (find o d)))
    past (p ∷ _)  (_ ∷ _) (here _ _) = p
    past (_ ∷ ps) (_ ∷ o) (there d)  = past ps o d

    exclusive : ∀ {h h' O X} → Ordered h → Ordered h' → Differ h h'
              → AllBefore O h → X ∈ O → X 𝟘 ≡ 𝟘
              → ⟪ test h Ω , X (test h' Ω) ⟫ ≡ nil
    exclusive {h' = h'} {X = X} o o' d before X∈ X𝟘 =
      cong (λ v → ⟪ v , X (test h' Ω) ⟫) (glue o ∙ S.left)
      ∙ cong (λ v → ⟪ C S.e S.j S.u , X v ⟫) (glue o' ∙ S.right)
      ∙ symmetric S.excl S.j S.u (X (C S.e S.k S.u'))
      ∙ cong (λ v → ⟪ S.u , v ⟫)
          ( sym (lost S.e S.j (past before o d) X∈ (C S.e S.k S.u'))
          ∙ cong X (orthogonal S.excl S.j S.k S.u' S.differ)
          ∙ X𝟘 )
      ∙ ⟪⟫-nil S.u
      where module S = Split (Fits.split (find o d))
