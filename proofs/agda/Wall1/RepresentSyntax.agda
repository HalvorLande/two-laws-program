{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentSyntax where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectGraph as Q
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

-- The second argument is an old term, not a normal form. Each new
-- call carries a witness in the graph entirely over old comparison.
-- The head and its partial application are not separate expressions
-- in this grammar. A saturated call can itself be applied freely.
data Erase {V : Set} : KTm V → KTm V → Set where
  var : ∀ {i} → Erase (k-var i) (k-var i)
  sort : ∀ {n} → Erase (k-sort n) (k-sort n)
  point : Erase k-unit k-unit
  unit : Erase k-unit-ty k-unit-ty
  global : ∀ {n} → Old {V} (k-global n) → Erase (k-global n) (k-global n)
  pi : ∀ {a b t u} → Erase a b → Erase t u → Erase (k-pi a t) (k-pi b u)
  sig : ∀ {a b t u} → Erase a b → Erase t u → Erase (k-sigma a t) (k-sigma b u)
  lam : ∀ {a b t u} → Erase a b → Erase t u → Erase (k-lam a t) (k-lam b u)
  app : ∀ {a b t u} → Erase a b → Erase t u → Erase (k-app a t) (k-app b u)
  pair : ∀ {A B a b t u} → Erase A B → Erase a b → Erase t u →
         Erase (k-pair A a t) (k-pair B b u)
  first : ∀ {a b} → Erase a b → Erase (k-fst a) (k-fst b)
  second : ∀ {a b} → Erase a b → Erase (k-snd a) (k-snd b)
  project : ∀ {r i u a b} → Erase r i → Erase u a → Old b → Q.Result i a b →
            Erase (R r u) b

old : Erase t a → Old a
old var = tt
old sort = tt
old point = tt
old unit = tt
old (global h) = h
old (pi p q) = old p , old q
old (sig p q) = old p , old q
old (lam p q) = old p , old q
old (app p q) = old p , old q
old (pair p q h) = old p , old q , old h
old (first p) = old p
old (second p) = old p
old (project _ _ h _) = h

identity : Old t → Erase t t
identity {t = k-var _} _ = var
identity {t = k-sort _} _ = sort
identity {t = k-unit} _ = point
identity {t = k-unit-ty} _ = unit
identity {t = k-global n} h = global h
identity {t = k-pi _ _} (p , q) = pi (identity p) (identity q)
identity {t = k-sigma _ _} (p , q) = sig (identity p) (identity q)
identity {t = k-lam _ _} (p , q) = lam (identity p) (identity q)
identity {t = k-app _ _} (p , q) = app (identity p) (identity q)
identity {t = k-pair _ _ _} (p , q , h) = pair (identity p) (identity q) (identity h)
identity {t = k-fst _} p = first (identity p)
identity {t = k-snd _} p = second (identity p)

-- Different choices at all nested calls, including the hidden
-- carriers, give the same class of old terms.
functional : Erase t a → Erase t b → a ≈ b
functional var var = J.same
functional sort sort = J.same
functional point point = J.same
functional unit unit = J.same
functional (global _) (global _) = J.same
functional (pi p q) (pi h k) =
  J.via (G.respect K.pi₁ (functional p h)) (G.respect K.pi₂ (functional q k))
functional (sig p q) (sig h k) =
  J.via (G.respect K.sum₁ (functional p h)) (G.respect K.sum₂ (functional q k))
functional (lam p q) (lam h k) =
  J.via (G.respect K.lam₁ (functional p h)) (G.respect K.lam₂ (functional q k))
functional (app p q) (app h k) = G.apps (functional p h) (functional q k)
functional (pair p q e) (pair h k l) = J.via (G.respect K.pair₀ (functional p h))
  (J.via (G.respect K.pair₁ (functional q k)) (G.respect K.pair₂ (functional e l)))
functional (first p) (first q) = G.respect K.pr₁ (functional p q)
functional (second p) (second q) = G.respect K.pr₂ (functional p q)
functional (app (app (global ()) _) _) (project _ _ _ _)
functional (project _ _ _ _) (app (app (global ()) _) _)
functional (project p q _ e) (project h k _ l) =
  Q.functional (Q.transport (functional p h) (functional q k) J.same e) l

Certified : KTm V → Set
Certified t = Σ _ (Erase t)
