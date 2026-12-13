{-# OPTIONS --safe --without-K #-}

module Wall1.OriginCompetition where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; ⊥-elim; _⊎_; inl; inr; _×_; _,_)
import Wall1.ReverseOrder as R

-- The atoms are ports. Each registered edge acts by retyping the
-- same evidence. Permit x y grants its bare reverse. Fun grants
-- small simple arrows including forward replacement under an arrow.
-- This models one open input and no other source of atomic evidence.
module Graph {X : Set} (_↝_ : X → X → Set) where
  private
    variable x y z : X

  data Walk (Permit : X → X → Set) : X → X → Set where
    idle : Walk Permit x x
    go : x ↝ y → Walk Permit x y
    back : x ↝ y → Permit x y → Walk Permit y x
    join : Walk Permit x y → Walk Permit y z → Walk Permit x z

  data Ty : Set where
    atom : X → Ty
    _⇒_ : Ty → Ty → Ty

  private
    variable
      A B C D : Ty
      Γ : List Ty

  infixr 5 _⇒_

  -- Components of different registered steps may be taken in sequence.
  data Change : Ty → Ty → Set where
    hold : Change A A
    base : x ↝ y → Change (atom x) (atom y)
    domain : Change A B → Change (A ⇒ C) (B ⇒ C)
    range : Change C D → Change (A ⇒ C) (A ⇒ D)

  data Member : List Ty → Ty → Set where
    top : Member (A ∷ Γ) A
    pop : Member Γ A → Member (B ∷ Γ) A

  All None : X → X → Set
  All _ _ = ⊤
  None _ _ = ⊥

  module Language (Permit : X → X → Set) (Fun : Set) where
    data Prog : List Ty → Ty → Set where
      var : Member Γ A → Prog Γ A
      use : Change A B → Prog Γ A → Prog Γ B
      special : x ↝ y → Permit x y → Prog Γ (atom y) → Prog Γ (atom x)
      lam : Fun → Prog (A ∷ Γ) B → Prog Γ (A ⇒ B)
      app : Fun → Prog Γ (A ⇒ B) → Prog Γ A → Prog Γ B

    Port : X → X → Set
    Port x y = Prog (atom x ∷ []) (atom y)

    -- Arbitrary later evidence. No need to store an object function.
    replay : Walk Permit x y → Prog Γ (atom x) → Prog Γ (atom y)
    replay idle p = p
    replay (go e) p = use (base e) p
    replay (back e ok) p = special e ok p
    replay (join r s) p = replay s (replay r p)

    -- Negative predicate used once per reversed edge, at any graph.
    negative : Fun → x ↝ y → Prog Γ (atom y) → Prog Γ (atom x)
    negative f e p = app f (use (domain (base e)) (lam f (var top))) p

    compile : Fun → Walk All x y → Prog Γ (atom x) → Prog Γ (atom y)
    compile f idle p = p
    compile f (go e) p = use (base e) p
    compile f (back e _) p = negative f e p
    compile f (join r s) p = compile f s (compile f r p)

    -- Any one-input atomic program either used the arrow fragment
    -- or can be replayed using bare steps and the granted exceptions.
    audit : Port x y → Fun ⊎ Walk Permit x y
    audit (var top) = inr idle
    audit (var (pop ()))
    audit (use hold p) = audit p
    audit (use (base e) p) with audit p
    ... | inl f = inl f
    ... | inr r = inr (join r (go e))
    audit (special e ok p) with audit p
    ... | inl f = inl f
    ... | inr r = inr (join r (back e ok))
    audit (app f _ _) = inl f

    -- Conservativity at atomic ports, even for terms of unbounded
    -- intermediate arrow depth. Interpret atoms by undirected reach.
    module Sem (s : X) where
      V : Ty → Set
      V (atom t) = Walk All s t
      V (L ⇒ M) = V L → V M

      up : Change A B → V A → V B
      down : Change A B → V B → V A
      up hold u = u
      up (base e) u = join u (go e)
      up (domain q) u v = u (down q v)
      up (range q) u v = up q (u v)
      down hold u = u
      down (base e) u = join u (back e tt)
      down (domain q) u v = u (up q v)
      down (range q) u v = down q (u v)

      Env : List Ty → Set
      Env [] = ⊤
      Env (L ∷ Δ) = V L × Env Δ

      lookup : Member Γ A → Env Γ → V A
      lookup top (u , _) = u
      lookup (pop i) (_ , env) = lookup i env

      eval : Prog Γ A → Env Γ → V A
      eval (var i) env = lookup i env
      eval (use c t) env = up c (eval t env)
      eval (special e _ t) env = join (eval t env) (back e tt)
      eval (lam _ t) env u = eval t (u , env)
      eval (app _ t u) env = eval t env (eval u env)

    erase : Port x y → Walk All x y
    erase {x} t = Sem.eval x t (idle , tt)

    without-arrows : ¬ Fun → Port x y → Walk Permit x y
    without-arrows n t with audit t
    ... | inl f = ⊥-elim (n f)
    ... | inr r = r

  module Schema = Language All ⊥
  module Arrow = Language None ⊤

  to-schema : Arrow.Port x y → Schema.Port x y
  to-schema p = Schema.replay (Arrow.erase p) (Schema.var top)

  to-arrow : Schema.Port x y → Arrow.Port x y
  to-arrow p = Arrow.compile tt (Schema.erase p) (Arrow.var top)

-- Exact disjunctive obligation for the raw Unit example. A covers
-- just this pair. F supplies arrows.
module Unit {X : Set} (d a b : R.Tree X) where
  module G = Graph {R.Tree X} R._⇒_
  open G
  L = R.node R.rigid d (R.node R.call a b)
  U = R.node R.rigid d b
  edge : L R.⇒ U
  edge = R.under R.stay R.drop

  module Trial (A F : Set) where
    -- Even a single exception on this very pair suffices.
    Here : R.Tree X → R.Tree X → Set
    Here x y = A × (x ≡ L) × (y ≡ U)

    open Language Here F

    localize : ∀ {x y} → Walk Here x y → A ⊎ (x R.⇒ y)
    localize idle = inr R.stay
    localize (go e) = inr e
    localize (back _ (grant , _)) = inl grant
    localize (join r s) with localize r | localize s
    ... | inl g | _ = inl g
    ... | inr _ | inl g = inl g
    ... | inr p | inr q = inr (R.cut p q)

    necessary : Port U L → A ⊎ F
    necessary p with audit p
    ... | inl f = inr f
    ... | inr r with localize r
    ...   | inl g = inl g
    ...   | inr q = ⊥-elim (R.no-return q)

    sufficient : A ⊎ F → Port U L
    sufficient (inl g) = special edge (g , refl , refl) (var top)
    sufficient (inr f) = negative f edge (var top)
