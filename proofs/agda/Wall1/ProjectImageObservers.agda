{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectImageObservers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.FunIndexBackend using (C; C-map; C-point; C-exact; C-agree)
open import Wall1.TransportJoin using (_≈_; same; via; back; forward; unique)
open import Wall1.TransportCongruence using (move; apps; ren; by-eq; respect; to-normal)
open import Wall1.FunIndexBackendClients using (Agree; sub)
open import Wall1.ConsumerSyntax using (Empty)
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectImage

-- Any output with an action of substitution on its equivalence
-- classes. Includes syntax up to conversion and ordinary constant
-- outputs. No quotients or function extensionality are needed.
record Output : Set₁ where
  infix 4 _∼_
  field
    Y : Set → Set
    _∼_ : ∀ {V} → Y V → Y V → Set
    unit : ∀ {V} {a : Y V} → a ∼ a
    rev : ∀ {V} {a b : Y V} → a ∼ b → b ∼ a
    chain : ∀ {V} {a b c : Y V} → a ∼ b → b ∼ c → a ∼ c
    map : ∀ {V W} → Sub V W → Y V → Y W
    congr : ∀ {V W} (σ : Sub V W) {a b} → a ∼ b → map σ a ∼ map σ b
    pointwise : ∀ {V W} {σ τ : Sub V W} → Agree σ τ → ∀ t → map σ t ∼ map τ t
    id-law : ∀ {V} (a : Y V) → map id-sub a ∼ a
    comp-law : ∀ {U V W} (τ : Sub V W) (σ : Sub U V) t →
               map τ (map σ t) ∼ map (τ ∘s σ) t

Syntax : Output
Syntax = record
  { Y = KTm
  ; _∼_ = _≈_
  ; unit = same
  ; rev = back
  ; chain = via
  ; map = subst
  ; congr = move
  ; pointwise = sub
  ; id-law = λ a → by-eq (subst-id a)
  ; comp-law = λ τ σ t → by-eq (subst-comp τ σ t)
  }

module Classify (O : Output) where
  open Output O
  private variable
    V W : Set
    a b : Image V

  record Observer : Set₁ where
    field
      run : ∀ {V} → Image V → Y V
      respects : ∀ {V} (a b : Image V) → a ≃ b → run a ∼ run b
      natural : ∀ {V W} (σ : Sub V W) a → map σ (run a) ∼ run (act σ a)
  open Observer public

  -- One generic observation. Every possible substitution is allowed.
  sample : Observer → Y Key
  sample h = run h generic

  -- The only condition on a proposed observation on the four
  -- formal variables is this one equation at the generic point.
  Admissible : Y Key → Set
  Admissible g = map close g ∼ map pin g

  required : ∀ h → Admissible (sample h)
  required h = chain (natural h close generic)
    (chain (respects h (act close generic) (act pin generic) equation)
           (rev (natural h pin generic)))

  factor : ∀ h (a : Image V) → map (fill a) (sample h) ∼ run h a
  factor h a = chain (natural h (fill a) generic)
    (respects h (act (fill a) generic) a (instantiate a))

  private
    sound : ∀ (a b : Image V) → carrier a ≈ carrier b → index a ≈ index b →
            left a ≈ left b → right a ≈ right b → Agree (fill a) (fill b)
    sound a b h _ _ _ A₀ = h
    sound a b _ k _ _ r₀ = k
    sound a b _ _ e _ x₀ = e
    sound a b _ _ _ q y₀ = q

    at-point : ∀ (a : Image V) → index a ≈ k-unit → Agree (fill a) (fill a ∘s close)
    at-point a h A₀ = same
    at-point a h r₀ = h
    at-point a h x₀ = same
    at-point a h y₀ = same

    blind : ∀ (a b : Image V) → carrier a ≈ carrier b → left a ≈ left b →
            Agree (fill a ∘s pin) (fill b ∘s pin)
    blind a b h _ A₀ = h
    blind a b _ _ r₀ = same
    blind a b _ e x₀ = e
    blind a b _ e y₀ = e

    erase : ∀ g → Admissible g → (a : Image V) → index a ≈ k-unit →
            map (fill a) g ∼ map (fill a ∘s pin) g
    erase g p a h = chain (pointwise (at-point a h) g)
      (chain (rev (comp-law (fill a) close g))
        (chain (congr (fill a) p) (comp-law (fill a) pin g)))

    descend : ∀ g → Admissible g → (a b : Image V) → a ≃ b →
              (left a ≈ left b) × ((index a ≈ k-unit) ⊎ (right a ≈ right b)) →
              map (fill a) g ∼ map (fill b) g
    descend g p a b (h , k , _) (e , inr q) = pointwise (sound a b h k e q) g
    descend g p a b (h , k , _) (e , inl q) = chain (erase g p a q)
      (chain (pointwise (blind a b h e) g) (rev (erase g p b (via (back k) q))))

  extend : ∀ g → Admissible g → Observer
  run (extend g p) a = map (fill a) g
  respects (extend g p) a b e = descend g p a b e (read {a = a} {b} e)
  natural (extend g p) σ a = chain (comp-law σ (fill a) g)
    (pointwise (square σ a) g)

  roundtrip : ∀ g (h : Admissible g) → sample (extend g h) ∼ g
  roundtrip g h = chain (pointwise {σ = fill generic} {τ = id-sub}
    (λ { A₀ → same ; r₀ → same ; x₀ → same ; y₀ → same }) g) (id-law g)

  unique-observer : ∀ h k → sample h ∼ sample k →
                    ∀ (a : Image V) → run h a ∼ run k a
  unique-observer h k e a = chain (rev (factor h a))
    (chain (congr (fill a) e) (factor k a))

-- The first coordinate is an external natural operation on this
-- image. It is independent of how membership was witnessed.
module Term = Classify Syntax

head : Term.Observer
Term.run head = left
Term.respects head a b e = first {a = a} {b} e
Term.natural head _ _ = same

-- The second coordinate fails precisely the one generic test.
tail-fails : Term.Admissible (k-var y₀) → Empty
tail-fails h with unique (λ ()) (λ ()) h
... | ()
