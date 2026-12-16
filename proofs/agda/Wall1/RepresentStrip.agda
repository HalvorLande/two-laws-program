{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentStrip where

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

import Wall1.ProjectPaths as P
import Wall1.SpecializeDiamond as S
import Wall1.RepresentStock as B
import Wall1.RepresentUnit as E
import Wall1.RepresentDomain as H
import Wall1.RepresentSound as D

OldSteps : KTm V → KTm V → Set
OldSteps = K.Steps K.plus-compute

-- Old steps treat R as inert. The surrounding terms may still be
-- completely arbitrary, including partial R and nonconfluent terms.
private
  lift : (f : KTm V → KTm V) → (∀ {a b} → Step a b → Steps (f a) (f b)) →
         ∀ {a b} → Steps a b → Steps (f a) (f b)
  lift f h done = done
  lift f h (more p ps) = append (h p) (lift f h ps)

  -- Perform the same deterministic development all along the mixed
  -- path. Its choice depends only on which old family moved first.
  cross : t J.⇛ a → Steps t u → Σ _ λ v → Steps a v × OldSteps u v
  cross {u = u} (J.ordinary p) q = S.dev u ,
    append (O.embed (J.sequential (S.triangle p))) (lift S.dev B.forward-step q) ,
    B.develops u
  cross {u = u} (J.publicβ p) q = E.dev u ,
    append (O.embed (J.exec (E.triangle p))) (lift E.dev E.forward-step q) ,
    E.develops u

-- The lower side is still old. This asymmetric conclusion is
-- stronger than local confluence and iterates without termination.
strip : OldSteps t a → Steps t u → Σ _ λ v → Steps a v × OldSteps u v
strip K.done q = _ , q , K.done
strip (K.more p ps) q with cross (J.embed p) q
... | _ , l , r with strip ps l
... | _ , m , n = _ , m , J.append r n

simulate : t ≈ a → Steps t u → Σ _ λ v → Steps a v × (u ≈ v)
simulate (J.join _ p q) h with strip p h
... | _ , l , r = _ , append (O.embed q) l , J.forward r

-- Old conversion transports JOINABILITY even when the raw clients
-- themselves contain no certified subexpression.
left : t ≈ a → Join t u → Join a u
left e (join _ p q) with simulate e p
... | _ , l , J.join _ m n = join _ (append l (O.embed n)) (append q (O.embed m))

change : t ≈ a → u ≈ b → Join t u → Join a b
change e f h = back (left f (back (left e h)))

peak : t ≈ a → P.Peak a → P.Peak t
peak e h p q with simulate e p | simulate e q
... | _ , l , f | _ , r , g = change (J.back f) (J.back g) (h l r)

-- Every success can be reproduced up to an OLD reduct, not just
-- a joined mixed term. This includes old non-normal answers.
outcome : t ≈ a → Steps t u → Old u → Σ _ λ v → Steps a v × Old v × (u ≈ v)
outcome (J.join _ p q) h k with strip p h
... | _ , l , r = _ , append (O.embed q) l , D.old-below k (O.embed r) , J.forward r

returns : t ≈ a → H.Returns t → H.Returns a
returns e (_ , h , q) with outcome e q h
... | _ , l , k , _ = _ , k , l
