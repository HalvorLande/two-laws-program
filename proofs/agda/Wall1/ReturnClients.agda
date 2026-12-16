{-# OPTIONS --safe --without-K #-}

module Wall1.ReturnClients where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Wall1.HandoffRepresentation using (Scope; sym; cong; _∙_)
import Wall1.SuffixClients as Suffix

-- Work over the earlier parameters. A = (a : P(*)), T = (x : U, m : P(x)).
-- insert sends a to (*,a). Hom is a contextual operation in the adopted
-- quotient. None of the Agda function types here are requested as codes.
module Cost (S : Scope) (A T : Scope.Obj S) (insert : Scope.Hom S A T) where
  open Scope S
  module Old = Suffix.Clients S

  Return = Old.Decoder id insert

  -- An arm may have its own parameter telescope. The argument a is
  -- supplied separately and later. For example, the constant arm a ↦ b
  -- may have parameter b : P(*) while the identity arm needs none.
  record Arms : Set₁ where
    field
      Index : Set
      Params : Index → Obj
      run : ∀ {X} (j : Index) → Hom X (Params j) → Hom X A → Hom X A

  record Identity (F : Arms) : Set where
    open Arms F
    field
      arm : Index
      ready : Hom T (Params arm)
      acts : ∀ {X} (p : Hom X (Params arm)) (a : Hom X A) → run arm p a ≡ a

  -- C is the code at the point. The cost statement is for each fixed
  -- C, so it also preserves any external restriction on eligible codes.
  -- A point reader operates uniformly on generalized elements. In the
  -- context A.C this yields an ordinary arrow by using the projections.
  record PointCode (F : Arms) (C : Obj) : Set where
    open Arms F
    field
      tag : (j : Index) → Hom (Params j) C
      read : ∀ {X} → Hom X A → Hom X C → Hom X A
      pull : ∀ {X Y} (a : Hom X A) (c : Hom X C) (σ : Hom Y X) →
             read a c ∘ σ ≡ read (a ∘ σ) (c ∘ σ)
      beta : ∀ {X} (j : Index) (p : Hom X (Params j)) (a : Hom X A) →
             read a (tag j ∘ p) ≡ run j p a

  -- For E(z) take C = E(*) and Total = (x,m,c:E(x)). At inserts
  -- (*,a,c). Use sends ((x,m),c) to (x,m,E-use(c,x)). We need just
  -- these two ways into the evaluator context, with their structural
  -- laws. No assumption that all E(x)-values arise this way.
  record Display (C : Obj) : Set where
    field
      Total : Obj
      at : ∀ {X} → Hom X A → Hom X C → Hom X Total
      use : ∀ {X} → Hom X T → Hom X C → Hom X Total
      compute : ∀ {X} (a : Hom X A) (c : Hom X C) → use (insert ∘ a) c ≡ at a c
      stable : ∀ {X Y} (t : Hom X T) (c : Hom X C) (σ : Hom Y X) →
               use t c ∘ σ ≡ use (t ∘ σ) (c ∘ σ)

    at-stable : ∀ {X Y} (a : Hom X A) (c : Hom X C) (σ : Hom Y X) →
                at a c ∘ σ ≡ at (a ∘ σ) (c ∘ σ)
    at-stable a c σ = cong (_∘ σ) (sym (compute a c)) ∙
      stable (insert ∘ a) c σ ∙
      cong (λ t → use t (c ∘ σ)) (assoc insert a σ) ∙ compute (a ∘ σ) (c ∘ σ)

  record Shared (F : Arms) {C : Obj} (E : Display C) : Set where
    open Arms F
    open Display E
    field
      tag : (j : Index) → Hom (Params j) C
      eval : Hom Total A
      beta : ∀ {X} (j : Index) (p : Hom X (Params j)) (a : Hom X A) →
             eval ∘ at a (tag j ∘ p) ≡ run j p a

    -- In particular the open choice of arm and its parameters can be
    -- made before the late input arrives. The decoder sees only the tag.
    answer : ∀ {X} (j : Index) → Hom X (Params j) → Hom X T → Hom X A
    answer j p t = eval ∘ use t (tag j ∘ p)

    replay : ∀ {X Y} (j : Index) (p : Hom X (Params j)) (t : Hom X T)
             (σ : Hom Y X) → answer j p t ∘ σ ≡ answer j (p ∘ σ) (t ∘ σ)
    replay j p t σ = assoc eval (use t (tag j ∘ p)) σ ∙
      cong (eval ∘_) (stable t (tag j ∘ p) σ ∙ cong (use (t ∘ σ)) (assoc (tag j) p σ))

    point : ∀ {X} (j : Index) (p : Hom X (Params j)) (a : Hom X A) →
            answer j p (insert ∘ a) ≡ run j p a
    point j p a = cong (eval ∘_) (compute a (tag j ∘ p)) ∙ beta j p a

    restrict : PointCode F C
    PointCode.tag restrict = tag
    PointCode.read restrict a c = eval ∘ at a c
    PointCode.pull restrict a c σ = assoc eval (at a c) σ ∙ cong (eval ∘_) (at-stable a c σ)
    PointCode.beta restrict = beta

    -- Extract the generic computation. The identity arm need only be
    -- available in T. No chosen global element of P(*) is required.
    extract : Identity F → Return
    extract k = Old.decode (answer arm ready id)
      (replay arm ready id insert ∙
       cong (answer arm (ready ∘ insert)) (left insert ∙ sym (right insert)) ∙
       point arm (ready ∘ insert) id ∙ acts (ready ∘ insert) id)
      where open Identity k

  -- Context extension by an earlier type over T. This asks for the
  -- telescope T.C, with no small code for the combined context.
  record Extension (C : Obj) : Set where
    field
      Context : Obj
      old : Hom Context T
      new : Hom Context C
      pair : ∀ {X} → Hom X T → Hom X C → Hom X Context
      first : ∀ {X} (t : Hom X T) (c : Hom X C) → old ∘ pair t c ≡ t
      second : ∀ {X} (t : Hom X T) (c : Hom X C) → new ∘ pair t c ≡ c
      change : ∀ {X Y} (t : Hom X T) (c : Hom X C) (σ : Hom Y X) →
               pair t c ∘ σ ≡ pair (t ∘ σ) (c ∘ σ)

    -- Permit the prescribed Use operation on constant C, even when
    -- it changes a tag away from the point. Only its point beta enters
    -- the client contract. No eta law or uniqueness is needed.
    module Chosen
        (lift : ∀ {X} → Hom X T → Hom X C → Hom X C)
        (law : ∀ {X} (a : Hom X A) (c : Hom X C) → lift (insert ∘ a) c ≡ c)
        (along : ∀ {X Y} (t : Hom X T) (c : Hom X C) (σ : Hom Y X) →
                 lift t c ∘ σ ≡ lift (t ∘ σ) (c ∘ σ)) where

      constant : Display C
      Display.Total constant = Context
      Display.at constant a = pair (insert ∘ a)
      Display.use constant t c = pair t (lift t c)
      Display.compute constant a c = cong (pair (insert ∘ a)) (law a c)
      Display.stable constant t c σ =
        change t (lift t c) σ ∙ cong (pair (t ∘ σ)) (along t c σ)

      assemble : ∀ {F} → Return → PointCode F C → Shared F constant
      Shared.tag (assemble b P) = PointCode.tag P
      Shared.eval (assemble b P) = PointCode.read P (Old.Decoder.read b ∘ old) new
      Shared.beta (assemble b P) j p a = pull (back ∘ old) new s ∙
        cong (λ y → read y (new ∘ s)) recover ∙
        cong (read a) (second (insert ∘ a) c) ∙ beta j p a
        where
        open PointCode P
        open Old.Decoder b renaming (read to back)
        c = tag j ∘ p
        s = pair (insert ∘ a) c
        recover = assoc back old s ∙ cong (back ∘_) (first (insert ∘ a) c) ∙
          sym (assoc back insert a) ∙ cong (_∘ a) preserves ∙ left a

    -- In the absence of a prescribed operation, simply weaken the tag.
    open Chosen (λ _ c → c) (λ _ _ → refl) (λ _ _ _ → refl) public

  -- Thus varying E can never reduce the required point code. This
  -- equivalence concerns availability, not equality of off-point replies.
  Varying : Arms → Obj → Set
  Varying F C = Σ (Display C) (Shared F)

  split : ∀ {F C} → Identity F → Varying F C → Σ Return (λ _ → PointCode F C)
  split k (_ , s) = Shared.extract s k , Shared.restrict s

  combine : ∀ {F C} → Extension C → Σ Return (λ _ → PointCode F C) → Varying F C
  combine e (b , p) = Extension.constant e , Extension.assemble e b p

  -- Single arm. Use the ambient base for B and the Unit constructor
  -- for seed. No decoder for a choice of programs is being requested.
  module Single (B C : Obj) (forget : Hom T B) (seed : Hom B C) where
    one : Arms
    Arms.Index one = ⊤
    Arms.Params one _ = B
    Arms.run one _ _ a = a

    identity : Identity one
    Identity.arm identity = tt
    Identity.ready identity = forget
    Identity.acts identity _ _ = refl

    ignore : PointCode one C
    PointCode.tag ignore _ = seed
    PointCode.read ignore a _ = a
    PointCode.pull ignore _ _ _ = refl
    PointCode.beta ignore _ _ _ = refl

    necessary : Varying one C → Return
    necessary (_ , s) = Shared.extract s identity

    sufficient : Extension C → Return → Varying one C
    sufficient e b = combine e (b , ignore)
