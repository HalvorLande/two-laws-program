{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentSound where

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

open import Wall1.RepresentStep using (follow*)
import Wall1.ProjectPaths as P
import Wall1.ProjectTrees as Tree

private
  parallel : {f : KTm V → KTm W → KTm Z} →
    (∀ {x y z} → Step x y → Step (f x z) (f y z)) →
    (∀ {x y z} → Step x y → Step (f z x) (f z y)) →
    ∀ {a b c d} → Join a b → Join c d → Join (f a c) (f b d)
  parallel l r (join _ p q) (join _ h k) = join _
    (append (inside l p) (inside r h)) (append (inside l q) (inside r k))

-- A certificate gives a common reduct with the proposed representative.
-- At a call, first obtain old arguments by induction. The old graph
-- can then be transported to these arguments and realized by actual steps.
realize : Erase t a → Join t a
realize var = same
realize sort = same
realize point = same
realize unit = same
realize (global _) = same
realize (app p q) = parallel ap₁ ap₂ (realize p) (realize q)
realize (pi p q) = parallel pi₁ pi₂ (realize p) (realize q)
realize (lam p q) = parallel lam₁ lam₂ (realize p) (realize q)
realize (sig p q) = parallel sum₁ sum₂ (realize p) (realize q)
realize (first p) = respect pr₁ (realize p)
realize (second p) = respect pr₂ (realize p)
realize (pair p q h) with realize p | realize q | realize h
... | join _ l i | join _ m j | join _ n k = join _
  (append (inside pair₀ l) (append (inside pair₁ m) (inside pair₂ n)))
  (append (inside pair₀ i) (append (inside pair₁ j) (inside pair₂ k)))
realize (project p q h e) with realize p | realize q
... | join _ l i | join _ m j with Q.realize
  (Q.transport (J.forward (O.sequence i (old p))) (J.forward (O.sequence j (old q))) J.same e)
... | join _ n k = join _
  (append (inside (λ s → ap₁ (ap₂ s)) l) (append (inside ap₂ m) n)) k

old-below : Old t → Steps t u → Old u
old-below h done = h
old-below h (more p ps) = old-below (snd (O.plain p h)) ps

reduce : Erase t a → Σ _ λ b → Old b × Steps t b × (a ≈ b)
reduce h with realize h
... | join _ p q = _ , old-below (old h) q , p , J.forward (O.sequence q (old h))

-- Exact comparison needs no normalization hypothesis or choice of
-- a preferred witness. Only the OLD representatives are splice points.
agree : Erase t a → Erase u b → a ≈ b → Join t u
agree p q e = P.sufficient (P.original (old p)) (realize p)
  (P.sufficient (P.original (old q)) (O.extend e) (back (realize q)))

reflect : Erase t a → Erase u b → Join t u → a ≈ b
reflect p q (join _ l r) with follow* p l | follow* q r
... | _ , h , e | _ , k , f = J.via e (J.via (functional h k) (J.back f))

peak : Erase t a → P.Peak t
peak h l r with follow* h l | follow* h r
... | _ , p , e | _ , q , f = agree p q (J.via (J.back e) f)

-- The earlier closed tree theorem is an instance, including leaves
-- admitted by the old syntax solely through conversion.
module Prefix (I : Set) where
  open Tree.Answers I
  cover : ∀ {t A} → Der t A → Certified t
  cover (base h _) = _ , identity h
  cover (call p q) with cover p | cover q
  ... | _ , h | _ , k = _ , project h k (old k)
    (Q.direct (reflect h point (forward (point-only p))) J.same)
