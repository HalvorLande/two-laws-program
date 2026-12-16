{-# OPTIONS --safe --without-K #-}

module Wall1.ReturnSections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Wall1.HandoffRepresentation using (Scope; sym; cong; _∙_)
open import Wall1.PointSyntax using (Tm; v; pt; rec)
open import Wall1.SuffixSyntax using (leaf)

-- Use the same chosen return for every challenge on constant U. Work
-- first with equality in the adopted quotient of contextual programs.
-- Only the two projections g(z)=z and g(z)=x are needed for necessity.
-- Sufficiency covers even arbitrary external operations on the quotient.
module Open (S : Scope) (U : Scope.Obj S)
            (point : ∀ {X} → Scope.Hom S X U)
            (stable : ∀ {X Y} (σ : Scope.Hom S X Y) →
                      Scope._∘_ S point σ ≡ point) where
  open Scope S
  Read = ∀ {X} → Hom X U → Hom X U → Hom X U

  Eta = ∀ {X} (x : Hom X U) → x ≡ point

  module Test (d : Read) where
    record Two : Set where
      field
        varying : d id id ≡ point
        fixed : d id id ≡ id

    Sections = ∀ {X} (x : Hom X U) (g : Hom X U → Hom X U) →
               d x (g x) ≡ g point

    Commutes = ∀ {X} (x m : Hom X U) (k : Hom X U → Hom X U → Hom X U) →
               d x (k x m) ≡ k point (d x m)

    sections : Commutes → Sections
    sections h x g = h x x (λ z _ → g z)

    two : Sections → Two
    Two.varying (two h) = h id (λ z → z)
    Two.fixed (two h) = h id (λ _ → id)

    -- The very same argument at the generic context. Neither
    -- naturality of d in substitutions nor point beta is needed.
    force : Two → Eta
    force h x = sym (left x) ∙
      cong (_∘ x) (sym (Two.fixed h) ∙ Two.varying h) ∙ stable x

    enough : Eta → Commutes
    enough h x m k = h _ ∙ sym (h _)

-- Change the test to directed comparison on the admitted small
-- predicates. The explicit closure premise below concerns only
-- z ↦ Q(d(z,m)), for each m held in the prefix. This is a contextual
-- test. Neither Move nor any function space is submitted as a motive.
module Directed (U : Set) (star : U) (Code : Set) (El : Code → Set)
                (Small : (U → Code) → Set)
                (use : (Q : U → Code) → Small Q → El (Q star) → (z : U) → El (Q z))
                (compute : ∀ Q s q → use Q s q star ≡ q) where
  Move : U → U → Set
  Move x y = (Q : U → Code) → Small Q → El (Q x) → El (Q y)

  OpenReturn = (x : U) → Move x star

  Beta : OpenReturn → Set
  Beta r = ∀ Q s q → r star Q s q ≡ q

  record Reader : Set where
    field
      d : U → U → U
      beta : ∀ m → d star m ≡ m
      closed : ∀ m Q → Small Q → Small (λ z → Q (d z m))

    start : ∀ (Q : U → Code) {m n} → n ≡ m → El (Q m) → El (Q n)
    start Q refl q = q

    -- Every such reader admits the opposite comparison on a fixed
    -- parameter, by the old Use operation. Set m=x only afterwards.
    forward : ∀ x m → Move m (d x m)
    forward x m Q s q = use (λ z → Q (d z m)) (closed m Q s) (start Q (beta m) q) x

    Diagonal = (x : U) → Move (d x x) star

    single : ∀ x → Move (d x x) star → Move x star
    single x t Q s q = t Q s (forward x x Q s q)

    recover : Diagonal → OpenReturn
    recover xTest x = single x (xTest x)

    -- Point computation of the client is a separate test on its
    -- action on evidence. Account for the type change along beta.
    Point : Diagonal → Set
    Point t = ∀ Q s q → t star Q s (start Q (beta star) q) ≡ q

    computes : ∀ t → Point t → Beta (recover t)
    computes t ok Q s q = cong (t star Q s)
      (compute (λ z → Q (d z star)) (closed star Q s) (start Q (beta star) q)) ∙ ok Q s q

    requires : ∀ t → Beta (recover t) → Point t
    requires t ok Q s q = sym (cong (t star Q s)
      (compute (λ z → Q (d z star)) (closed star Q s) (start Q (beta star) q))) ∙ ok Q s q

    -- The converse uses that r is generic, hence can be instantiated
    -- at d(x,x). It requires no equality at the original x.
    test : OpenReturn → Diagonal
    test r x = r (d x x)

    test-beta : ∀ r → Beta r → Point (test r)
    test-beta r ok Q s q = step (beta star)
      where
      step : ∀ {m} (p : m ≡ star) → r m Q s (start Q p q) ≡ q
      step refl = ok Q s q

    -- For a Unit tree take d(z,m)=R(m,z), the licensed constant
    -- motive use. Calls can be nested arbitrarily. Follow the seed
    -- argument at each node, ignoring all scrutinee branches.
    module Trees {X : Set} where
      run : (X → U) → Tm X → U
      run ρ (v i) = ρ i
      run ρ pt = star
      run ρ (rec a b) = d (run ρ b) (run ρ a)

      client : Tm X → Set
      client t = (ρ : X → U) → Move (run ρ t) star

      supply : OpenReturn → ∀ t → client t
      supply r t ρ = r (run ρ t)

      climb : ∀ ρ t → Move (run ρ (leaf t)) (run ρ t)
      climb ρ (v _) Q s q = q
      climb ρ pt Q s q = q
      climb ρ (rec a b) Q s q =
        forward (run ρ b) (run ρ a) Q s (climb ρ a Q s q)

      force : ∀ t i → leaf t ≡ v i → client t → OpenReturn
      force t i eq h x Q s q = h ρ Q s (climb ρ t Q s (start Q (cong (run ρ) eq) q))
        where ρ : X → U
              ρ _ = x

  -- The actual constant-Unit instance, given the owner code with a
  -- choice of presentation. For El owner = U take both maps to be id.
  module Constant (owner : Code) (constant : Small (λ _ → owner))
                  (put : U → El owner) (get : El owner → U)
                  (round : ∀ m → get (put m) ≡ m) where
    R : U → U → U
    R m z = get (use (λ _ → owner) constant (put m) z)

    reader : (∀ m Q → Small Q → Small (λ z → Q (R m z))) → Reader
    Reader.d (reader h) z m = R m z
    Reader.beta (reader h) m = cong get (compute (λ _ → owner) constant (put m)) ∙ round m
    Reader.closed (reader h) = h

-- Independence of the two premises for the directed implication.
-- A small example just for this lemma. A permitted predicate carries
-- a forward map. The threshold predicate separates later from star.
module Sharp where
  data U : Set where star later : U
  data Empty : Set where
  data Code : Set where none unit : Code

  El : Code → Set
  El none = Empty
  El unit = U

  Small : (U → Code) → Set
  Small Q = El (Q star) → El (Q later)

  use : (Q : U → Code) → Small Q → El (Q star) → (z : U) → El (Q z)
  use Q s q star = q
  use Q s q later = s q

  module D = Directed U star Code El Small use (λ _ _ _ → refl)

  threshold : U → Code
  threshold star = none
  threshold later = unit

  impossible : D.OpenReturn → Empty
  impossible r = r later threshold (λ ()) star

  -- Sharpness of the tree criterion. When the seed leaf is star the
  -- client holds in this directed example, but open return still fails.
  module C = D.Constant unit (λ m → m) (λ m → m) (λ m → m) (λ _ → refl)

  keep : ∀ m z → C.R m z ≡ m
  keep _ star = refl
  keep _ later = refl

  reader : D.Reader
  reader = C.reader (λ m Q s q → q)

  module Trees {X : Set} where
    open D.Reader.Trees reader {X}

    seed : ∀ ρ t → run ρ t ≡ run ρ (leaf t)
    seed ρ (v _) = refl
    seed ρ pt = refl
    seed ρ (rec a b) = keep (run ρ a) (run ρ b) ∙ seed ρ a

    sufficient : ∀ t → leaf t ≡ pt → client t
    sufficient t eq ρ Q s q = move (seed ρ t ∙ cong (run ρ) eq) q
      where
      move : ∀ {a b} → a ≡ b → El (Q a) → El (Q b)
      move refl p = p

  -- Always answer star. This passes the diagonal test and admits
  -- all the required substitutions, but violates point beta.
  erase : U → U → U
  erase _ _ = star

  passes : ∀ x → D.Move (erase x x) star
  passes _ _ _ q = q

  closed : ∀ m Q → Small Q → Small (λ z → Q (erase z m))
  closed _ _ _ q = q

  wrong : (∀ m → erase star m ≡ m) → Empty
  wrong h with h later
  ... | ()

  -- Keep the payload only at the point. This passes beta and the
  -- diagonal test, but the omitted reindexing would reverse threshold.
  switch : U → U → U
  switch star m = m
  switch later _ = star

  beta : ∀ m → switch star m ≡ m
  beta _ = refl

  diagonal : ∀ x → D.Move (switch x x) star
  diagonal star _ _ q = q
  diagonal later _ _ q = q

  excluded : (∀ m Q → Small Q → Small (λ z → Q (switch z m))) → Empty
  excluded h = h later threshold (λ ()) star

