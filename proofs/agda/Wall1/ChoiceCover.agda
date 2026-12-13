{-# OPTIONS --safe --without-K #-}

module Wall1.ChoiceCover where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Wall1.HandoffRepresentation using (Scope; Responses; sym; cong; _∙_; module Test)

data Empty : Set where
data Either (A B : Set) : Set where
  first : A → Either A B
  second : B → Either A B

-- A client includes its parameter context. Substitutions affect these
-- parameters only. The later argument of the program stays open. The
-- equality on R already includes the adopted observations, so changing
-- that equality can change the result of this test.
module Public (C : Scope) (F : Responses C) where
  open Scope C
  open Responses F
  module H = Test C F

  record Client : Set where
    constructor program
    field
      base : Obj
      run : R base
  open Client
  private variable u v w : Client

  -- u can be obtained from v with a single allowed preparation.
  infix 4 _≼_
  _≼_ : Client → Client → Set
  u ≼ v = Σ (Hom (base u) (base v)) (λ f → run v [ f ] ≡ run u)

  self : (u : Client) → u ≼ u
  self u = id , unit (run u)

  via : u ≼ v → v ≼ w → u ≼ w
  via {w = w} (f , p) (g , q) = (g ∘ f) ,
    (action (run w) g f ∙ cong (_[ f ]) q ∙ p)

  -- Cover by an indexed menu, allowing overlaps. A compiler may pick
  -- a template for the requested *program*, before its future argument.
  Menu : {I : Set} → (I → Client) → Client → Set
  Menu {I} m u = Σ I (λ i → u ≼ m i)

  module Basis {I : Set} (m : I → Client) where
    record Shared (e : Client) : Set where
      field
        accepts : (i : I) → m i ≼ e
    open Shared

    Dom : I → Set
    Dom i = ∀ j → m j ≼ m i

    -- If the common evaluator belongs to this menu, one of its
    -- original templates already handles the entire menu.
    dominant : Shared u → Menu m u → Σ I Dom
    dominant s (i , p) = i , λ j → via (accepts s j) p

    converse : ∀ i → Dom i → Shared (m i)
    accepts (converse i d) = d

    all-instances : Shared u → Menu m v → v ≼ u
    all-instances s (i , p) = via p (accepts s i)

    -- Maximal classes cannot be removed, even in favor of different
    -- equivalent templates, if every new program must be covered by m.
    Maximal : I → Set
    Maximal i = ∀ j → m i ≼ m j → m j ≼ m i

    essential : ∀ i → Maximal i → m i ≼ u → Menu m u → u ≼ m i
    essential i maximal p (j , q) = via q (maximal j (via p q))

    -- If m is exhaustive, even a different representing structure
    -- must yield the dominant old template by its generic response.
    represented : (∀ u → Menu m u) → ∀ {Q} → H.Represents Q → Σ I Dom
    represented full r = dominant s (full e)
      where
      open H.Represents r
      e = program _ eval
      s : Shared e
      accepts s i = all (run (m i))

    -- Exact beta is enough for this obstruction. Eligibility and
    -- uniqueness are further tests for a universal representation.
    covers : (∀ u → Menu m u) → Shared v → H.Covers (run v)
    covers full s r = all-instances s (full (program _ r))

  module Pair (p q : Client) where
    Old : Client → Set
    Old x = Either (x ≼ p) (x ≼ q)

    necessary : p ≼ u → q ≼ u → Old u → Either (p ≼ q) (q ≼ p)
    necessary a b (first c) = second (via b c)
    necessary a b (second c) = first (via a c)

    record Common (x : Client) : Set where
      field
        holds : p ≼ x
        asks : q ≼ x
    open Common

    sufficient : Either (p ≼ q) (q ≼ p) → Σ Client (λ x → Σ (Old x) (λ _ → Common x))
    sufficient (first f) = q , second (self q) , record { holds = f ; asks = self q }
    sufficient (second f) = p , first (self p) , record { holds = self p ; asks = f }

    extra : (p ≼ q → Empty) → (q ≼ p → Empty) → Common u → Old u → Empty
    extra a b s o with necessary (holds s) (asks s) o
    ... | first f = a f
    ... | second f = b f

    -- Independent of how the client contexts are presented. Mutual
    -- specialization suffices here, even without strict inverse maps.
    recode : {p′ q′ : Client} → p ≼ p′ → q′ ≼ q → p′ ≼ q′ → p ≼ q
    recode x y z = via x (via z y)

  -- A common evaluator for projection to a stored value and projection
  -- to the future input would itself have to be mixed. A single
  -- separation at P distinguishes the two directions. "ignore" may
  -- still depend on all the earlier parameters.
  module Projections (P : Obj) (stored future : R P)
                     (constant : (X : Obj) → Hom X P → R X)
                     (ask : (X : Obj) → R X)
                     (holds : ∀ {X} (f : Hom X P) → stored [ f ] ≡ constant X f)
                     (later : ∀ {X} (f : Hom X P) → future [ f ] ≡ ask X)
                     (apart : ∀ f → constant P f ≡ ask P → Empty) where
    st = program P stored
    fu = program P future
    module T = Pair st fu

    fixed-cannot-ask : fu ≼ st → Empty
    fixed-cannot-ask (f , e) =
      apart f (sym (holds f) ∙ e ∙ sym (unit future) ∙ later id)

    ask-cannot-fix : st ≼ fu → Empty
    ask-cannot-fix (f , e) =
      apart id (sym (holds id) ∙ unit stored ∙ sym e ∙ later f)

    new-response : T.Common u → T.Old u → Empty
    new-response = T.extra ask-cannot-fix fixed-cannot-ask

-- Fix the public prefix projection, rather than naming a de Bruijn
-- position. Being executable before the late argument is invariant under
-- any commuting change of these records with an inverse. An exchange
-- forgetting which part was promised earlier need not preserve it.
module Prefix (C : Scope) where
  open Scope C
  private variable A B X Y Z : Obj

  Early : Hom X A → Hom X Z → Set
  Early {A = A} {Z = Z} p t = Σ (Hom A Z) (λ k → k ∘ p ≡ t)

  Same : Hom X A → Hom X Z → Set
  Same {X = X} p t = ∀ {Y} (u v : Hom Y X) → p ∘ u ≡ p ∘ v → t ∘ u ≡ t ∘ v

  compare : (p : Hom X A) (t : Hom X Z) → Early p t → Same p t
  compare p t (k , e) u v eq = sym (cong (_∘ u) e) ∙ assoc k p u ∙ cong (k ∘_) eq ∙
    sym (assoc k p v) ∙ cong (_∘ v) e

  reconstruct : (p : Hom X A) (s : Hom A X) (ps : p ∘ s ≡ id)
                (t : Hom X Z) → Same p t → Early p t
  reconstruct p s ps t h = (t ∘ s) ,
    (assoc t s p ∙ h (s ∘ p) id (sym (assoc p s p) ∙ cong (_∘ p) ps ∙
      left p ∙ sym (right p)) ∙ right t)

  -- Pull back the earlier preparation without naming the two programs.
  -- Applying the same result to a reverse square gives invariance.
  across : (p : Hom X A) (q : Hom Y B) (f : Hom Y X) (g : Hom B A)
           (eq : p ∘ f ≡ g ∘ q) (t : Hom X Z) → Early p t → Early q (t ∘ f)
  across p q f g eq t (k , e) = (k ∘ g) ,
    (assoc k g q ∙ cong (k ∘_) (sym eq) ∙ sym (assoc k p f) ∙ cong (_∘ f) e)

  -- Two trials that agree on the entire prefix but disagree on this
  -- output obstruct any such factorization. The output can itself be
  -- a checked observation of a linked program.
  delayed : (p : Hom X A) (t : Hom X Z) (u v : Hom Y X) →
            p ∘ u ≡ p ∘ v → (t ∘ u ≡ t ∘ v → Empty) → Early p t → Empty
  delayed p t u v e apart before = apart (compare p t before u v e)
