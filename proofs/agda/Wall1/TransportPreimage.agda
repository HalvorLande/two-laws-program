{-# OPTIONS --safe --without-K #-}

module Wall1.TransportPreimage where

-- If a live tree becomes a tree again at an arbitrary argument,
-- that argument itself has a tree representative. A lost right
-- branch can only have been contracted at the point.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkTree using (Tree; hole; point; fork; _[_]; pat; op; eval; compose; Builds)
open import Wall1.ForkSyntax using (Live; left; right; root)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.TransportJoin
open import Wall1.TransportCongruence
open import Wall1.TransportIndex using (normalize; agrees; realizes; clean; reaches; plug-live; plug-ground; closing)
open import Wall1.GenericRight using (Right; right?)
open import Wall1.GenericImage using (fixed)
open import Wall1.SpecializeInspect using (Decision; yes; no)
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  t s : Tree
  x y z : KTm V

Steps : KTm V → KTm V → Set
Steps = K.Steps K.plus-compute

data Split {V : Set} (x y : KTm V) : KTm V → Set where
  cut : ∀ {z} → Steps x z → Steps y k-unit → Split x y z
  kept : ∀ {a b} → Steps x a → Steps y b → Split x y (op a b)

split : Steps (op x y) z → Split x y z
split K.done = kept K.done K.done
split (K.more (K.compute _) h) = cut h K.done
split (K.more (K.ap₁ (K.ap₁ (K.ap₁ ()))) _)
split (K.more (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ())))) _)
split (K.more (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ ())))) _)
split (K.more (K.ap₁ (K.ap₂ e)) h) with split h
... | cut p q = cut (K.more e p) q
... | kept p q = kept (K.more e p) q
split (K.more (K.ap₂ e) h) with split h
... | cut p q = cut p (K.more e q)
... | kept p q = kept p (K.more e q)

-- Exposing a tree argument takes one branch, even when the
-- surrounding expression has several copies of the argument.
extract : {x : KTm (Lift V)} → Live t → (s : Tree) → Steps (eval t x) (pat s) →
          Σ Tree (λ c → Steps x (pat c))
extract root s h = s , h
extract (left d) hole h with split h
... | cut p q = extract d hole p
extract (left d) point h with split h
... | cut p q = extract d point p
extract (left d) (fork a b) h with split h
... | cut p q = extract d (fork a b) p
... | kept p q = extract d a p
extract (right d) hole h with split h
... | cut p q = extract d point q
extract (right d) point h with split h
... | cut p q = extract d point q
extract (right d) (fork a b) h with split h
... | cut p q = extract d point q
... | kept p q = extract d b q

Factor : Tree → Tree → Set
Factor t s = Σ Tree λ c → normalize (t [ c ]) ≡ normalize s

required : (t s : Tree) (x : KTm (Lift V)) → eval t x ≈ pat s → Factor t s
required t s x e with classify t
... | ground h = point , agrees (t [ point ]) s
  (via (by-eq (cong pat (fixed h point))) (via (all h) e))
  where
  all : ∀ {u} → Builds point u → pat u ≈ eval u x
  all Wall1.ForkTree.copy = same
  all Wall1.ForkTree.const = same
  all (Wall1.ForkTree.node i j) = apps (apps same (all i)) (all j)
... | open-path d with extract d (normalize s)
  (to-normal (clean s) (via e (forward (reaches s (k-var bound)))))
... | c , p = c , agrees (t [ c ]) s
  (via (by-eq (sym (compose t c (k-var bound)))) (via (back (tree t (forward p))) e))

-- Either the target is ground or we can use the earlier right
-- factor decision on the two normalized trees without extra search.
decide : (t s : Tree) → Decision (Factor t s)
decide t s with classify s
... | ground h = yes (point , trans (closing t) (sym (N.collapse h)))
  where import Wall1.TransportIndex as N
... | open-path d with right? (normalize t) (normalize s)
... | no f = no (λ { (c , e) → reject c e f })
  where
  reject : ∀ c → normalize (t [ c ]) ≡ normalize s →
           (Right (normalize t) (normalize s) → K.Empty) → K.Empty
  reject c e k with classify c
  ... | ground h = N.live-head d (trans (sym e) (plug-ground t h))
    where import Wall1.TransportIndex as N
  ... | open-path h = k (normalize c , trans (sym (plug-live t h)) e)
... | yes (c , e) = yes (c , trans (outside t c)
  (trans (cong normalize e) (N.idempotent s)))
  where
  import Wall1.TransportIndex as N
  outside : ∀ t c → normalize (t [ c ]) ≡ normalize (normalize t [ c ])
  outside t c with classify c
  ... | ground h = trans (plug-ground t h) (sym (plug-ground (normalize t) h))
  ... | open-path h = trans (plug-live t h)
    (trans (cong (λ u → u [ normalize c ]) (sym (N.idempotent t)))
           (sym (plug-live (normalize t) h)))
