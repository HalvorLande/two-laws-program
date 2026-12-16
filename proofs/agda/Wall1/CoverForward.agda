{-# OPTIONS --safe --without-K #-}

-- Forward preservation for all complete public terms. Uniform
-- replacements of binary names may ignore, duplicate or permute
-- inputs. No well-formedness of the raw domain annotations is needed.
module Wall1.CoverForward where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ReflectFixed using (Public; extend)
open import Wall1.ReflectAssignment using (app-cong)
import Wall1.CompositionSyntax as C
import Wall1.ReflectFixed as P
import Wall1.SpecializeDiamond as S

private variable
  V : Set
  α : V → Nat
  n : Nat
  σ : Sub V V
  t : KTm V

data Choice {V : Set} (α : V → Nat) (x : V) : KTm V → Set where
  keep : Choice α x (k-var x)
  replace : ∀ {A B b} → α x ≡ 2 → Public (extend (extend α)) 0 b →
            Choice α x (k-lam A (k-lam B b))

Allowed : (V → Nat) → Sub V V → Set
Allowed α σ = ∀ x → Choice α x (σ x)

-- Weakening a two-argument body keeps its two parameters distinct.
up-choice : ∀ {x} → Choice α x t → Choice (extend α) (free x) (C.up t)
up-choice keep = keep
up-choice {α = α} (replace e b) = replace e (P.ren (lift-ren (lift-ren free)) stable b)
  where
  stable : ∀ i → extend (extend α) i ≡
    extend (extend (extend α)) (lift-ren (lift-ren free) i)
  stable bound = refl
  stable (free bound) = refl
  stable (free (free i)) = refl

lift : Allowed α σ → Allowed (extend α) (lift-sub σ)
lift h bound = keep
lift h (free x) = up-choice (h x)

-- A complete public argument may be substituted into a body, even
-- beneath another binder. The fresh name has remaining arity zero.
single : Public α 0 t → P.Fixed (extend α) α (C.one t)
single h bound = h
single h (free x) = P.name x

partial : ∀ {x : KTm V} {b} → Public α 0 x → Public (extend (extend α)) 0 b →
          Public (extend α) 0 (subst (lift-sub (C.one x)) b)
partial h b = P.forward (P.lift (single h)) b

complete : ∀ {x y : KTm V} {b} → Public α 0 x → Public α 0 y →
           Public (extend (extend α)) 0 b →
           Public α 0 (C.cut y (subst (lift-sub (C.one x)) b))
complete h k b = P.forward (single k) (partial h b)

Presented : (V → Nat) → KTm V → Set
Presented α t = Σ _ (λ u → Public α 0 u × (t S.≈ u))

-- A partially supplied image need not have public shape now. Require
-- only the result obtained after it receives every remaining input.
Ready : (V → Nat) → Nat → KTm V → Set
Ready α zero t = Presented α t
Ready α (suc n) t = ∀ {a} → Presented α a → Ready α n (k-app t a)

neutral : Public α n t → Ready α n t
neutral {n = zero} p = _ , p , S.same
neutral {α = α} {n = suc n} p (a , q , h) = change n (app-cong S.same h) (neutral (P.feed p q))
  where
  change : ∀ m {f g} → f S.≈ g → Ready α m g → Ready α m f
  change zero h (u , v , p) = u , v , S.via h p
  change (suc m) h a q = change m (app-cong h S.same) (a q)

binary : ∀ {A : KTm V} {B b} → Public (extend (extend α)) 0 b →
         Ready α 2 (k-lam A (k-lam B b))
binary h (x , p , r) (y , q , s) = _ , complete p q h ,
  S.via (app-cong (app-cong S.same r) s)
    (S.forward (S.step (S.app (S.beta (S.stay _) (S.stay x)) (S.stay y))
      (S.step (S.beta (S.stay _) (S.stay y)) S.stop)))

entry : ∀ {x} → Choice α x t → Ready α (α x) t
entry {x = x} keep = neutral (P.name x)
entry (replace e b) rewrite e = binary b

ready : Allowed α σ → Public α n t → Ready α n (subst σ t)
ready h P.level = neutral P.level
ready h P.unit = neutral P.unit
ready h P.star = neutral P.star
ready h (P.name x) = entry (h x)
ready h (P.feed p a) = ready h p (ready h a)
ready h (P.motive b) (x , p , r) (y , q , s) with ready (lift h) b
... | u , a , e = _ , P.feed (P.feed (P.motive a) p) q ,
  app-cong (app-cong (app-cong S.same (S.respect (S.lam S.unitTy) e)) r) s

forward : ∀ {V : Set} {α : V → Nat} {σ : Sub V V} {t} →
  Allowed α σ → Public α 0 t → Σ _ (λ u → Public α 0 u × (subst σ t S.≈ u))
forward h p = ready h p
