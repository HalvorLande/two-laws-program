{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentClients where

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
open import Wall1.RepresentSyntax

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

import Wall1.RepresentSub as S
import Wall1.RepresentSound as D
import Wall1.ProjectSub
import Wall1.ProjectLocal

-- Slotwise comparison of two arbitrary certified substitutions.
record Equal {V W : Set} (σ τ : Sub V W) : Set where
  constructor equal
  field
    left : ∀ i → Certified (σ i)
    right : ∀ i → Certified (τ i)
    meets : ∀ i → Join (σ i) (τ i)
open Equal

-- A replacement proof can copy a hole, erase it, or bind variables
-- above it. A whole replaced piece already has representatives on
-- both sides. The containing context can be ANY raw expression.
data Replace {V : Set} : KTm V → KTm V → Set where
  hole : ∀ {a b x y} → Erase a x → Erase b y → x ≈ y → Replace a b
  global : ∀ {n} → Replace (k-global n) (k-global n)
  sort : ∀ {n} → Replace (k-sort n) (k-sort n)
  point : Replace k-unit k-unit
  unit : Replace k-unit-ty k-unit-ty
  pi : ∀ {a b t u} → Replace a b → Replace t u → Replace (k-pi a t) (k-pi b u)
  sig : ∀ {a b t u} → Replace a b → Replace t u → Replace (k-sigma a t) (k-sigma b u)
  lam : ∀ {a b t u} → Replace a b → Replace t u → Replace (k-lam a t) (k-lam b u)
  app : ∀ {a b t u} → Replace a b → Replace t u → Replace (k-app a t) (k-app b u)
  pair : ∀ {A B a b t u} → Replace A B → Replace a b → Replace t u →
         Replace (k-pair A a t) (k-pair B b u)
  first : ∀ {a b} → Replace a b → Replace (k-fst a) (k-fst b)
  second : ∀ {a b} → Replace a b → Replace (k-snd a) (k-snd b)

private
  across : ∀ {σ τ : Sub V W} → Equal σ τ → ∀ i → Replace (σ i) (τ i)
  across h i with left h i | right h i
  ... | _ , p | _ , q = hole p q (D.reflect p q (meets h i))

  lift : ∀ {σ τ : Sub V W} → Equal σ τ → Equal (lift-sub σ) (lift-sub τ)
  left (lift h) bound = _ , var
  left (lift h) (free i) = _ , S.raising free (snd (left h i))
  right (lift h) bound = _ , var
  right (lift h) (free i) = _ , S.raising free (snd (right h i))
  meets (lift h) bound = same
  meets (lift h) (free i) = respect (Wall1.ProjectSub.ren free) (meets h i)

client : ∀ {σ τ : Sub V W} → Equal σ τ → (t : KTm V) → Replace (subst σ t) (subst τ t)
client h (k-var i) = across h i
client h (k-global _) = global
client h (k-sort _) = sort
client h k-unit = point
client h k-unit-ty = unit
client h (k-lam A t) = lam (client h A) (client (lift h) t)
client h (k-pi A t) = pi (client h A) (client (lift h) t)
client h (k-sigma A t) = sig (client h A) (client (lift h) t)
client h (k-app f a) = app (client h f) (client h a)
client h (k-pair A t u) = pair (client h A) (client h t) (client h u)
client h (k-fst t) = first (client h t)
client h (k-snd t) = second (client h t)

-- Neither a reserved head nor a partial R can be replaced by
-- a hole. This forces the unfilled spine in the final clause.
transfer : Replace t u → Erase t a → Σ _ λ b → Erase u b × (a ≈ b)
transfer (hole p q e) h = _ , q , J.via (functional h p) e
transfer global (global h) = _ , global h , J.same
transfer sort sort = _ , sort , J.same
transfer point point = _ , point , J.same
transfer unit unit = _ , unit , J.same
transfer (pi p q) (pi h k) with transfer p h | transfer q k
... | _ , l , e | _ , m , f = _ , pi l m , J.via (G.respect K.pi₁ e) (G.respect K.pi₂ f)
transfer (sig p q) (sig h k) with transfer p h | transfer q k
... | _ , l , e | _ , m , f = _ , sig l m , J.via (G.respect K.sum₁ e) (G.respect K.sum₂ f)
transfer (lam p q) (lam h k) with transfer p h | transfer q k
... | _ , l , e | _ , m , f = _ , lam l m , J.via (G.respect K.lam₁ e) (G.respect K.lam₂ f)
transfer (app p q) (app h k) with transfer p h | transfer q k
... | _ , l , e | _ , m , f = _ , app l m , G.apps e f
transfer (pair p q g) (pair h k d) with transfer p h | transfer q k | transfer g d
... | _ , l , e | _ , m , f | _ , n , j = _ , pair l m n ,
  J.via (G.respect K.pair₀ e) (J.via (G.respect K.pair₁ f) (G.respect K.pair₂ j))
transfer (first p) (first h) with transfer p h
... | _ , l , e = _ , first l , G.respect K.pr₁ e
transfer (second p) (second h) with transfer p h
... | _ , l , e = _ , second l , G.respect K.pr₂ e
transfer (app (hole (app (global ()) _) _ _) _) (project _ _ _ _)
transfer (app (app (hole (global ()) _ _) _) _) (project _ _ _ _)
transfer (app (app global p) q) (project h k o r) with transfer p h | transfer q k
... | _ , l , e | _ , m , f = _ , project l m o (Q.transport e f J.same r) , J.same

reverse : ∀ {σ τ : Sub V W} → Equal σ τ → Equal τ σ
reverse h = equal (right h) (left h) (λ i → back (meets h i))

-- A raw client need not admit an erasure before receiving its
-- inputs. It is enough that either one of its two instances does.
Contextual : Sub V W → Sub V W → Set
Contextual {V} σ τ = ∀ (t : KTm V) → Certified (subst σ t) →
                     Certified (subst τ t) × Join (subst σ t) (subst τ t)

sufficient : ∀ {σ τ : Sub V W} → Equal σ τ → Contextual σ τ
sufficient h t (_ , p) with transfer (client h t) p
... | _ , q , e = (_ , q) , D.agree p q e

necessary : ∀ {σ τ : Sub V W} → (∀ i → Certified (σ i)) → Contextual σ τ → Equal σ τ
necessary k h = equal k (λ i → fst (h (k-var i) (k i))) (λ i → snd (h (k-var i) (k i)))

-- Share any unrepresented syntax between the two instances.
-- For a comparison alone, slotwise common reducts always suffice.
raw : ∀ {σ τ : Sub V W} → (∀ i → Join (σ i) (τ i)) →
      ∀ t → Join (subst σ t) (subst τ t)
raw {σ = σ} {τ} h t = join _
  (Wall1.ProjectLocal.plug {σ = σ} {τ = λ i → Join.apex (h i)} (λ i → Join.left (h i)) t)
  (Wall1.ProjectLocal.plug {σ = τ} {τ = λ i → Join.apex (h i)} (λ i → Join.right (h i)) t)

-- Choosing representatives ahead of time therefore gives exactly
-- the same admissible instances, even for clients that inspect
-- their arguments with R. No such inspection is needed at variables.
replace-all : ∀ {σ τ : Sub V W} → S.Maps σ τ → Equal σ τ
replace-all h = equal (λ i → _ , h i)
  (λ i → _ , identity (old (h i))) (λ i → D.realize (h i))
