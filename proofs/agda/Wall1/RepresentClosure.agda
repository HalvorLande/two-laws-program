{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentClosure where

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

import Wall1.RepresentStrip as L
import Wall1.RepresentSub as S
import Wall1.RepresentSound as D
import Wall1.RepresentStep as E
import Wall1.FunIndexBackendClients as H
import Wall1.ProjectPaths as P
import Wall1.RepresentDependent as T
import Wall1.FunIndexClosedSyntax as F

-- Close the structural domain under the *old* conversion used in
-- the previous dependent rules. In particular, any raw expression
-- may now occur inside a subterm discarded by an old contraction.
data Represents {V : Set} (t a : KTm V) : Set where
  via : ∀ {u} → t ≈ u → Erase u a → Represents t a

base : Erase t a → Represents t a
base = via J.same

old-output : Represents t a → Old a
old-output (via _ h) = old h

convert : Represents t a → t ≈ u → Represents u a
convert (via h p) e = via (J.via (J.back e) h) p

-- Closing under old conversion is equivalent, up to the old
-- answer class, to first doing some forward old steps.
prepare : Represents t a →
          Σ _ λ u → L.OldSteps t u × (Σ _ λ b → Erase u b × (a ≈ b))
prepare (via (J.join _ l r) h) = _ , l , E.follow* h (O.embed r)

peak : Represents t a → P.Peak t
peak (via e p) = L.peak e (D.peak p)

realize : Represents t a → Join t a
realize (via e p) = L.left (J.back e) (D.realize p)

agree : Represents t a → Represents u b → a ≈ b → Join t u
agree (via e p) (via f q) h = L.change (J.back e) (J.back f) (D.agree p q h)

reflect : Represents t a → Represents u b → Join t u → a ≈ b
reflect (via e p) (via f q) h = D.reflect p q (L.change e f h)

unique : Represents t a → Represents t b → a ≈ b
unique h k = reflect h k same

follow : Represents t a → Steps t u → Σ _ λ b → Represents u b × (a ≈ b)
follow (via e h) p with L.simulate e p
... | _ , q , g with E.follow* h q
... | _ , k , f = _ , via g k , f

-- All slots, the body and the later assignment can independently
-- be given via conversion. Commit to no common normalization order.
Maps : Sub V W → Sub V W → Set
Maps σ τ = ∀ i → Represents (σ i) (τ i)

private
  target : ∀ {t a : KTm V} → Represents t a → KTm V
  target (via {u} _ _) = u

  sound : (p : Represents t a) → t ≈ target p
  sound (via e _) = e

  witness : (p : Represents t a) → Erase (target p) a
  witness (via _ h) = h

plug : ∀ {σ τ : Sub V W} {t a : KTm V} →
       Maps σ τ → Represents t a → Represents (subst σ t) (subst τ a)
plug {σ = σ} {τ} {t} h (via e p) = via
  (J.via (H.sub {f = σ} {g = λ i → target (h i)} (λ i → sound (h i)) t)
         (G.move (λ i → target (h i)) e))
  (S.plug (λ i → witness (h i)) p)

-- The same extension for a term, its dependent type and a typed
-- map. Arbitrary old term conversions are now admissible directly.
data Der {V : Set} (Γ : F.Context V) (t A : KTm V) : Set₁ where
  der : ∀ {a B} → Represents t a → Represents A B → F.Der Γ a B → Der Γ t A

include : ∀ {Γ} → T.Der Γ t A → Der Γ t A
include (T.der p q h) = der (base p) (base q) h

conversion : ∀ {Γ} → Der Γ t A → t ≈ u → A ≈ B → Der Γ u B
conversion (der p q h) e f = der (convert p e) (convert q f) h

preserve : ∀ {Γ} → Der Γ t A → Steps t u → Steps A B → Der Γ u B
preserve (der p q h) l r with follow p l | follow q r
... | _ , k , e | _ , m , f = der k m (F.conv (F.term h e) f)

cut : ∀ {σ τ : Sub V W} {Γ : F.Context V} {Δ : F.Context W} {t A : KTm V} →
      Maps σ τ → F.Maps Γ Δ τ → Der Γ t A → Der Δ (subst σ t) (subst σ A)
cut h k (der p q d) = der (plug h p) (plug h q) (F.cut d k)
