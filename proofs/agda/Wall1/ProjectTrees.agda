{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectTrees where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.FunIndexBackend using (C; d; F; C-map)
import Wall1.ConsumerSyntax as K
open K using (use; Empty)

open import Wall1.ProjectStep
open import Wall1.CompositionSyntax using (up; here)
import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c x y t u : KTm V

import Wall1.FunIndexBackend as B
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
open J using (_≈_)
open import Wall1.ProjectOld
open import Wall1.ReflectBackend using (_×_)
private variable
  r s z v w A H M : KTm V

import Wall1.ProjectPaths as P
import Wall1.ProjectGraph as Q
open import Wall1.ProjectPeak using (point)

-- Old leaves may themselves have arbitrary untyped applications,
-- binders, annotations, and nonterminating computations.
data Tree {V : Set} : KTm V → Set where
  leaf : Old t → Tree t
  node : Tree a → Tree b → Tree (R a b)

private
  code-old : Tree (C A r x y) → Old (C A r x y)
  code-old (leaf h) = h

  closed : Tree t → Step t u → Tree u
  closed (leaf h) p = leaf (Agda.Builtin.Sigma.snd (plain p h))
  closed (node _ v) reset = v
  closed (node _ v) read with code-old v
  ... | ((_ , h) , _) = leaf h
  closed (node _ _) (ap₁ (ap₁ ()))
  closed (node h k) (ap₁ (ap₂ p)) = node (closed h p) k
  closed (node h k) (ap₂ p) = node h (closed k p)

reduce : Tree t → Steps t u → Tree u
reduce h done = h
reduce h (more p ps) = reduce (closed h p) ps

specialize : (σ : Sub V W) {t : KTm V} →
             (∀ i → Old (σ i)) → Tree t → Tree (subst σ t)
specialize σ {t} h (leaf p) = leaf (sub σ h t p)
specialize σ h (node p q) = node (specialize σ h p) (specialize σ h q)

-- At the point every reduction from R ⋆ u can be continued into
-- the cone of u. Even a read is then reproducible inside u.
private
  finish : Steps (R k-unit u) a → Join a u
  finish done = forward (once reset)
  finish (more reset ps) = back (forward ps)
  finish (more read ps) = back (forward (append point ps))
  finish (more (ap₁ (ap₁ ())) _)
  finish (more (ap₁ (ap₂ ())) _)
  finish (more (ap₂ p) ps) with finish ps
  ... | join _ q l = join _ q (more p l)

  ready : P.Peak u → P.Peak (R k-unit u)
  ready h p q = P.sufficient h (finish p) (back (finish q))

-- An exposed read under this grammar has two old arguments.
-- An exposed reset can have a completely arbitrary tree on the right.
private
  data Fired {V : Set} : KTm V → KTm V → Set where
    both : Old r → Old u → Fired {V} r u
    star : ∀ {u} → Fired {V} k-unit u

  inherit : Fired r u → Steps r s → Steps u v → Fired s v
  inherit (both h k) p q = both (stay h p) (stay k q)
    where
    stay : Old a → Steps a b → Old b
    stay h done = h
    stay h (more p ps) = stay (Agda.Builtin.Sigma.snd (plain p h)) ps
  inherit star done _ = star
  inherit star (more () _) _

  certified : Fired r u → P.Peak u → P.Peak (R r u)
  certified (both h k) _ = Q.peak h k
  certified star e = ready e

  data Tail {V : Set} (r u : KTm V) : KTm V → Set where
    still : Tail r u (R r u)
    ran : ∀ {a} → Fired r u → Steps (R r u) a → Tail r u a

  Split : KTm V → KTm V → KTm V → Set
  Split r u a = Σ _ λ s → Σ _ λ v → Steps r s × Steps u v × Tail s v a

  split : Tree u → Steps (R r u) a → Split r u a
  split _ done = _ , _ , done , done , still
  split _ (more reset ps) = _ , _ , done , done , ran star (more reset ps)
  split k (more read ps) with code-old k
  ... | h@(_ , ((_ , i) , _)) = _ , _ , done , done , ran (both i h) (more read ps)
  split _ (more (ap₁ (ap₁ ())) _)
  split k (more (ap₁ (ap₂ p)) ps) with split k ps
  ... | _ , _ , l , q , e = _ , _ , more p l , q , e
  split k (more (ap₂ p) ps) with split (closed k p) ps
  ... | _ , _ , l , q , e = _ , _ , l , more p q , e

  below-peak : P.Peak t → Steps t u → P.Peak u
  below-peak h p q k = h (append p q) (append p k)

  move-both : Steps r s → Steps u v → Steps (R r u) (R s v)
  move-both p q = append (inside (λ e → ap₁ (ap₂ e)) p) (inside ap₂ q)

  resume : P.Peak u → Tail r u a → Steps r s → Steps u v → Join a (R s v)
  resume _ still l k = forward (move-both l k)
  resume h (ran f p) l k = certified f h p (move-both l k)

  -- In the one difficult case both roots fired. The common
  -- argument reducts are still in the class where the root is safe.
  reconcile : P.Peak u → P.Peak v → Tail r u a → Tail s v b →
              Join r s → Join u v → Join a b
  reconcile h k still g (join _ l i) (join _ p q) with resume k g i q
  ... | join _ j w = join _ (append (move-both l p) w) j
  reconcile h k (ran f e) g (join _ l i) (join _ p q) =
    P.sufficient (certified (inherit f l p) (below-peak h p))
      (resume h (ran f e) l p) (back (resume k g i q))

peak : Tree t → P.Peak t
peak (leaf h) = P.original h
peak (node h k) p q with split k p | split k q
... | _ , _ , l , m , f | _ , _ , i , j , g =
  reconcile (below-peak (peak k) m) (below-peak (peak k) j) f g
            (peak h l i) (peak k m j)

-- No shape proof is required anywhere in this grammar. The
-- comparison is compatible with the only new construction.
via : Tree t → Join a t → Join t b → Join a b
via h = P.sufficient (peak h)

congruent : Join r s → Join u v → Join (R r u) (R s v)
congruent (join _ l i) (join _ p q) = join _ (move-both l p) (move-both i q)

-- The old small-object fragment closes the indices, even through
-- nested calls. A tree of such calls cannot create a new answer.
import Wall1.FunIndexClosed as O
import Wall1.FunIndexClosedSyntax as L
import Wall1.ProjectSub as U
import Wall1.ProjectTyped as T

module Answers (I : Set) where
  open O.Answers I using (point-steps; origin; steps; separate; decode; onto)
  Term = KTm (O.Name I)
  private variable
    f g i D : Term

  data Der : Term → Term → Set₁ where
    base : Old f → L.Der O.prefix f D → Der f D
    call : Der i k-unit-ty → Der f D → Der (R i f) D

  tree : Der f D → Tree f
  tree (base h _) = leaf h
  tree (call p q) = node (tree p) (tree q)

  point-only : Der f k-unit-ty → Steps f k-unit
  point-only (base _ h) = embed (point-steps h)
  point-only (call p q) =
    append (inside (λ s → ap₁ (ap₂ s)) (point-only p)) (more reset (point-only q))

  answer : Der f O.A → I
  answer (base _ h) = origin h
  answer (call _ q) = answer q

  return-to : (h : Der f O.A) → Steps f (O.label (answer h))
  return-to (base _ h) = embed (steps h)
  return-to (call p q) =
    append (inside (λ s → ap₁ (ap₂ s)) (point-only p)) (more reset (return-to q))

  later : (h : Der f O.A) (σ : Sub (O.Name I) W) → Steps (subst σ f) (σ (O.atom (answer h)))
  later h σ = U.along σ (return-to h)

  necessary : (p : Der f O.A) (q : Der g O.A) → Join f g → answer p ≡ answer q
  necessary p q e = separate (reflect tt tt
    (via (tree p) (back (forward (return-to p))) (via (tree q) e (forward (return-to q)))))

  sufficient : (p : Der f O.A) (q : Der g O.A) → answer p ≡ answer q → Join f g
  sufficient p q e = join _ (return-to p) (cast e (return-to q))
    where
    cast : ∀ {a b : I} {g : Term} → a ≡ b → Steps g (O.label b) → Steps g (O.label a)
    cast refl s = s

  attained : ∀ i → answer (base tt (decode i)) ≡ i
  attained = onto

-- Why the earlier conversion-closed typing judgment does not imply
-- a shape certificate, even for closed Unit and in the absence of R.
-- Its term conversion rule can insert an erased looping argument.
module Expansion (I : Set) where
  Term = KTm (O.Name I)
  self loop example : Term
  self = k-lam k-unit-ty (k-app here here)
  loop = k-app self self
  example = k-app (k-lam k-unit-ty k-unit) loop

  derivable : L.Der O.prefix example k-unit-ty
  derivable = L.term L.point (J.back (J.forward (K.more K.beta K.done)))

  in-tree : Tree example
  in-tree = leaf ((tt , tt) , (tt , tt , tt) , tt , tt , tt)

  settles : Steps example k-unit
  settles = once beta

  repeats : Step example example
  repeats = ap₂ beta

  private
    impossible : Step t t → SN t → Empty
    impossible p (acc h) = impossible p (h p)

  no-shape : ∀ {Γ A} → T.Der Γ example A → Empty
  no-shape h = impossible repeats (T.terminating h)
